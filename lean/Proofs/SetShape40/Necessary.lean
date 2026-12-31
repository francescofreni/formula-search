import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape40

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t | b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {T, B} in G)) ∨ (¬(T ∈ An(Y) in G[bar A]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [0, 3])) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G))); from B: (({A} ⊥ {C} | {T, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({A} ⊥ {B} | {T} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [3] [0])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_1_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_1_2 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_1_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_1_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_1_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1_2.sets
    (GraphCond.viaWhole W_1_2_1 ![[0], [1], [2], [3]] (C_1_2_1.pruned D_1_2_1))) D_1_2

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.viaWhole W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))
    (GraphCond.via 0 W_1_2 ![[0], [1], [2], [3, 4]] H_1_2))) D_1

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)) D
/-!
## Necessity for Shape 40

We use only the binary instances of validity. In the formula, the inner
treatment and B have joint weight P(t',b). Multiplication by P(t) clears
the outer denominator. We use the resulting identity twice.

* Summing over the outer t leaves weights P(a) P(t',b). A zero of a
  conditional denominator then rules out any ancestral component that
  meets both blocks and connects to the outcome through a vertex outside
  the blocks. This adapts the boundary argument of SetShape10.
* Keeping t fixed and cutting its outgoing arrows gives independence
  of the two sides of the boundary, with t on the second side. In a
  reduced binding this extends to A and B ∪ {t}, forcing B to be empty.

The front-door test of SetShape17 then supplies the separation in the
graph with incoming arrows to t removed. Together these facts give the
fourth alternative of C_1, reached via W_1.
-/

-- Binary front-door test from SetShape17, specialized to the case with no B.
namespace FD
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
abbrev X (n : ℕ) := Fin n → Fin 2

def score (P : Law (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) (x : X n) :=
  ∑ z ∈ off Z x, cond P Z {t} z *
    ∑ u : Fin 2, cond P {t} ∅ (Function.update z t u) *
      cond P {y} (insert t Z) (Function.update z t u)

def Good (G : Graph (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) :=
  ∀ (M : Net G) x, score M.joint t y Z x = M.effect t y x

theorem total (hg : Acyclic G) (M : Net G) (x : X n) : marg M.joint ∅ x = 1 := by
  rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hg]

theorem margT (hg : Acyclic G) (M : Net G) (i : Fin n) (x : X n) :
    cond M.joint {i} ∅ x = marg M.joint {i} x := by
  rw [cond, union_empty, total hg, div_one]

theorem drop (hg : Acyclic G) (ht : t ∉ Z) (_hy : y ∉ Z)
    (hk : k ∉ Z) (kt : k ≠ t) (ky : k ≠ y)
    (hd : DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z))
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  intro M x
  rw [← hv M x,score,score,sum_off_insert hk]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let w := Function.update z t u
  have e (v : Fin 2) : Function.update (Function.update z k v) t u =
      Function.update w k v := Function.update_comm kt _ _ _
  have h₁ : k ∉ Z ∪ ({t} : Finset _) := by simp [hk,kt]
  have h₂ : k ∉ ({y} : Finset _) ∪ insert t Z := by simp [hk,kt,ky]
  have h₃ : k ∉ ({t} : Finset _) ∪ (∅ : Finset _) := by simp [kt]
  have chain (v : Fin 2) :
      cond M.joint (insert k Z) {t} (Function.update z k v) =
      cond M.joint Z {t} z * cond M.joint {k} (Z ∪ {t}) (Function.update z k v) := by
    rw [← singleton_union,condChain M,condEq _ h₁]
  simp only [e,condEq _ h₃, insert_comm t k, chain]
  rcases hd with d|d
  · have ec (v : Fin 2) : cond M.joint {k} (Z ∪ {t}) (Function.update z k v) =
        cond M.joint {k} (insert t Z) (Function.update w k v) := by
      rw [← e,union_comm,singleton_union,← singleton_union,markov hg M d.symm,markov hg M d.symm]
      exact (condEq _ (by simp [kt.symm,ht] : t ∉ ({k} : Finset _) ∪ Z) _ _).symm
    have combine (a : X n) :
        cond M.joint {k} (insert t Z) a * cond M.joint {y} (insert k (insert t Z)) a =
        cond M.joint (insert k {y}) (insert t Z) a := by
      simpa only [singleton_union, pair_comm k y] using (condChain M {k} {y} (insert t Z) a).symm
    simp only [ec, mul_assoc, mul_left_comm (cond M.joint {k} _ _) (cond M.joint {t} ∅ _),
      combine, ← mul_sum, sumCond M h₂]
    rfl
  · have ec (a : X n) : cond M.joint {y} (insert k (insert t Z)) a =
        cond M.joint {y} (insert t Z) a := by
      simpa only [singleton_union] using markov hg M d a
    simp only [ec,condEq _ h₂,← sum_mul,← chain,sumCond M h₁]
    rfl

def oneAt (t : Fin n) (x : X n) := Function.update x t 1

theorem pos (M : Net G) (S : Finset (Fin n)) (z : X n) : 0 < marg M.joint S z :=
  marg_pos (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) S (prod_pos (fun i _ => M.pos i z _))

theorem memOff {z w : X n} : z ∈ off Z w ↔ ∀ i ∉ Z, z i = w i := by simp [off]

theorem sumOne (ht : t ∉ Z) (f : X n → ℝ) :
    ∑ w ∈ off Z (oneAt t (nil _)), f w =
      ∑ z ∈ off Z (nil _), f (oneAt t z) := by
  symm
  apply sum_nbij' (oneAt t) (fun w => Function.update w t 0)
  · intro z hz
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [oneAt,h]
    simp only [oneAt,Function.update_of_ne h,(memOff.mp hz) _ hi]
  · intro w hw
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [nil,h]
    simp only [Function.update_of_ne h,(memOff.mp hw) _ hi,oneAt]
  · intro z hz
    have e : z t = 0 := (memOff.mp hz) t ht
    rw [oneAt, Function.update_idem,← e,Function.update_eq_self]
  · intro w hw
    have e : w t = 1 := ((memOff.mp hw) t ht).trans (Function.update_self _ _ _)
    rw [oneAt,Function.update_idem,← e,Function.update_eq_self]
  · exact fun _ _ => rfl

-- Clear the treatment marginal and the denominator of the diagonal term.
theorem equation (hg : Acyclic G) (ht : t ∉ Z)
    (hv : Good G t y Z) (M : Net G) :
    let x := nil (Fin n)
    let D := insert t Z
    ∑ z ∈ off Z x, (marg M.joint D (oneAt t z) * marg M.joint {t} x *
        marg M.joint (insert y D) z) / marg M.joint D z =
      marg M.joint {t} (oneAt t x) * M.effect t y (oneAt t x) -
        ∑ z ∈ off Z x, marg M.joint {t} (oneAt t x) *
          marg M.joint (insert y D) (oneAt t z) := by
  intro x D
  rw [eq_sub_iff_add_eq, ← hv,score,sumOne ht,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have ez : z t = 0 := (memOff.mp hz) t ht
  have e₀ : Function.update (oneAt t z) t 0 = z := by
    rw [oneAt,Function.update_idem,← ez,Function.update_eq_self]
  have e₁ : Function.update (oneAt t z) t 1 = oneAt t z := Function.update_idem _ _ _
  have p₀ : marg M.joint {t} z = marg M.joint {t} x :=
    marg_congr _ _ (by simpa using ez)
  have p₁ : marg M.joint {t} (oneAt t z) = marg M.joint {t} (oneAt t x) :=
    marg_congr _ _ (by simp [oneAt])
  rw [Fin.sum_univ_two,e₀,e₁,margT hg,margT hg]
  unfold cond D
  rw [union_comm Z,singleton_union,singleton_union,p₀,p₁]
  have p := massPos M {t} (oneAt t x)
  have q := massPos M (insert t Z) (oneAt t z)
  rw [← mul_assoc,mul_div_cancel₀ _ p, mul_add, ← mul_assoc,← mul_div_assoc,
    mul_left_comm, mul_div_cancel₀ _ q]

-- Vary one conditional table along a line. Polynomial continuation lets us
-- test the equation at a zero of one of its denominators.
theorem pole (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t Z) = 0)
    (hn : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t Z) z ≠ 0) :
    marg (line M N u) (insert t Z) (oneAt t (nil _)) * mass (line M N u) {t} *
      mass (line M N u) (insert y (insert t Z)) = 0 := by
  let D := insert t Z
  let x := nil (Fin n)
  let w := oneAt t x
  let E (s : ℝ) := marg (fun a : X n =>
    if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0) {y} w
  have ep : Poly E := by
    unfold E marg
    apply sumP _ (fun a s => if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0)
    intro a _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i a (a i)) (N.cpt i a (a i))) (fun _ _ => linear _ _)
    · exact const _
  let c (s : ℝ) := marg (line M N s) {t} w * E s -
    ∑ z ∈ off Z x, marg (line M N s) {t} w * marg (line M N s) (insert y D) (oneAt t z)
  have cp : Poly c :=
    ((margPoly M N {t} w).mul ep).sub (sumP _ (fun z s =>
      marg (line M N s) {t} w * marg (line M N s) (insert y D) (oneAt t z))
        (fun z _ => (margPoly M N _ _).mul (margPoly M N _ _)))
  have he (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : E s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]
  exact isolateRatio (show x ∈ off Z x by simp [off])
    (fun z s => marg (line M N s) D z)
    (fun z s => marg (line M N s) D (oneAt t z) * mass (line M N s) {t} *
      marg (line M N s) (insert y D) z)
    c u cp (fun _ => margPoly M N _ _)
    (fun _ => ((margPoly M N _ _).mul (massPoly M N _)).mul (margPoly M N _ _))
    (fun s hs he' => by unfold c; rw [he s hs he']; exact equation hg ht hv (along M N s hs he'))
    (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn

theorem margFix (M : Net G) (hk : k ∉ B) (z : X n) (u : Fin 2) :
    marg M.joint (insert k B) (Function.update z k u) =
    ∑ a ∈ univ.filter (fun a : X n => ∀ i ∈ insert k B, a i = z i),
      M.joint (Function.update a k u) := by
  unfold marg
  simp only [sum_filter,mem_insert,forall_eq_or_imp,Function.update_self]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun a => Function.update a k (z k)) (fun a => Function.update a k u)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]

-- At a sink a constant shift in its table shifts each conditional
-- probability of zero by exactly the same amount.
theorem shift (M : Net G) (ho : ∀ i, k ∉ G i) (r : ℝ) :
    ∃ (N : Net G) (u : ℝ),
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z) ∧
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) S z = marg M.joint S z) := by
  obtain ⟨a,_,ha⟩ := univ.exists_min_image (fun z => M.cpt k z 0) ⟨nil _,mem_univ _⟩
  let d := M.cpt k a 0 / 2
  have hd : 0 < d := half_pos (M.pos k a 0)
  have h (z) : 0 < M.cpt k z 0 - d ∧ M.cpt k z 0 - d < 1 := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    unfold d
    constructor <;> linarith only [M.pos k a 0,ha z (mem_univ _),M.pos k z 1,e]
  let N := toss M k (fun z => M.cpt k z 0 - d)
    (fun z w e => by rw [M.local_ _ _ _ e]) h
  let u := r / d
  have en (z : X n) : blend u (M.cpt k z (z k)) (N.cpt k z (z k)) =
      M.cpt k z (z k) - (if z k = 0 then r else -r) := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    have ud : u * d = r := div_mul_cancel₀ _ hd.ne'
    simp only [N,toss,ite_true,blend]
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (z k) with h'|h'
    · rw [h',ite_eq_left rfl, ite_eq_left rfl]; linarith
    · rw [h',ite_eq_right (by decide),ite_eq_right (by decide)]
      linarith only [ud,congrArg (fun s => u*s) e]
  have ep (z : X n) : line M N u z = M.joint z -
      (if z k = 0 then r else -r) *
        (M.joint (Function.update z k 0) + M.joint (Function.update z k 1)) := by
    let q := ∏ i ∈ univ.erase k, M.cpt i z (z i)
    have f (b : Fin 2) : M.joint (Function.update z k b) = M.cpt k z b * q := by
      have e (i) : M.cpt i (Function.update z k b) = M.cpt i z :=
        M.local_ _ _ _ fun j hj => Function.update_of_ne
          (show j ≠ k by rintro rfl; exact ho _ hj) _ _
      rw [decomp M k,e,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
    have eq : (∏ i ∈ univ.erase k, blend u (M.cpt i z (z i)) (N.cpt i z (z i))) = q := by
      apply prod_congr rfl
      intro i hi
      simp [N,toss,ne_of_mem_erase hi,blend]
      ring
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    rw [line,← mul_prod_erase _ _ (mem_univ k),eq,en,f,f,← add_mul,e,one_mul,
      decomp M k,sub_mul]
  have main (S : Finset (Fin n)) (hs : k ∉ S) (z : X n) :
      marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z := by
    rw [← sum_marg_insert M.joint hs z,Fin.sum_univ_two,margFix M hs,margFix M hs]
    unfold marg
    simp only [sum_filter,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ i ∈ insert k S, w i = z i
    · simp only [ite_eq_left hw,ep,hw k (mem_insert_self _ _)]
    · simp only [ite_eq_right hw,add_zero,mul_zero,sub_zero]
  refine ⟨N,u,main,?_⟩
  intro S hs z
  rw [← sum_marg_insert (line M N u) hs,Fin.sum_univ_two,main _ hs,main _ hs]
  have e := sum_marg_insert M.joint hs z
  rw [Fin.sum_univ_two] at e
  simp only [Function.update_self,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,
    show ∀ b : Fin 2, marg M.joint S (Function.update z k b) = marg M.joint S z from
      fun b => marg_congr _ _ fun i hi => Function.update_of_ne
        (show i ≠ k by rintro rfl; contradiction) _ _]
  linarith only [e]

-- One isolated zero contradicts the off-diagonal equation whenever
-- the outcome still depends on the selected sink.
theorem exclude (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y)
    (hb : k ∉ B) (he : insert t Z = insert k B)
    (M : Net G) (hc : cross M.joint B k y ≠ 0)
    (hd : ∀ z ∈ (off B (nil (Fin n))).erase (nil _), Different B k z M)
    (hm : k = t → cond M.joint {k} B (nil _) ≠ marg M.joint {k} (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {k} B x
  have er : r = marg M.joint (insert k B) x / marg M.joint B x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x k = 0 := rfl
  have h₀ : mass (line M N u) (insert t Z) = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert t Z) z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z k = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off B x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = k
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'
  have h₂ : marg (line M N u) (insert t Z) (oneAt t x) ≠ 0 := by
    apply h₁
    · refine memOff.mpr fun i hi => Function.update_of_ne ?_ _ _
      exact fun e => hi (e.symm ▸ mem_insert_self _ _)
    · intro e
      have := congrFun e t
      simp [oneAt,x,nil] at this
  have h₃ : mass (line M N u) {t} ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases e : k = t
    · subst t
      rw [← insert_empty_eq,hs _ (notMem_empty _),ite_eq_left zx,total hg,mul_one,insert_empty_eq]
      exact sub_ne_zero.mpr (Ne.symm (hm rfl))
    · rw [hu _ (by simp [e])]
      exact massPos _ _ _
  have hz := pole hg ht hv M N u h₀ (by
    intro z hz
    exact h₁ z (memOff.mpr fun i hi =>
      memOff.mp (mem_of_mem_erase hz) i (fun h => hi (mem_insert_of_mem h))) (ne_of_mem_erase hz))
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ h₃)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y k,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

-- Composition and contraction for singleton endpoints.
theorem unite {a b c : Fin n}
    (hg : Acyclic G) (h : DSep G {a} {b} Z) (e : DSep G {a} {c} Z) :
    DSep G {a} {b,c} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  have d : DSep G {i} {j} Z := by
    rcases mem_insert.mp hj with rfl|p
    · exact h
    · rwa [mem_singleton.mp p]
  have q := markov hg M d (nil (Fin n))
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem byCond {a b : Fin n} (hg : Acyclic G)
    (h : ∀ M : Net G, cond M.joint {a} (insert b Z) (nil _) =
        cond M.joint {a} Z (nil _)) : DSep G {a} {b} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  have q := h M
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem addCond {a b c : Fin n} (hg : Acyclic G)
    (h : DSep G {a} {b} Z)
    (e : DSep G {a} {c} Z ∨ DSep G {a} {c} (insert b Z)) :
    DSep G {a} {b} (insert c Z) := by
  rcases e with e|e
  · have s := unite hg h e
    apply byCond hg
    intro M
    have p := markov hg M s (nil _)
    have q := markov hg M e (nil _)
    simp only [insert_union,singleton_union] at p q
    exact p.trans q.symm
  · have d : DSep G {a} {c} Z := by
      apply byCond hg
      intro M
      have eq (x : X n) : cond M.joint {a} (insert b (insert c Z)) x =
          cond M.joint {a} Z x := by
        rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
      by_cases hb : b ∈ insert c Z
      · simpa only [insert_eq_of_mem hb] using eq (nil _)
      by_cases ba : b = a
      · subst b
        by_cases ha : a ∈ Z
        · simp [cond,ha,massPos M,div_self]
        exact (noSelf ha M (by
          have hh := markov hg M h (nil _)
          simp only [cond,singleton_union] at hh
          exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp hh))).elim
      have u := cond_total M.joint (v := a) hb (Ne.symm ba) (nil _) (fun _ => pos M _ _)
      have hb' := (not_or.mp (mt mem_insert.mpr hb)).2
      simp only [eq,condEq M.joint (show b ∉ ({a} : Finset _) ∪ Z by simp [ba,hb']),
        ← sum_mul,sum_cond_one M.joint hb _ (pos M _ _),one_mul] at u
      exact u
    apply byCond hg
    intro M
    rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
    exact (by simpa only [singleton_union] using (markov hg M d (nil _)).symm)

theorem subGood {H : Graph (Fin n)} (hs : H.Sub G) (hv : Good G t y Z) :
    Good H t y Z := fun M x => hv (M.lift hs) x

theorem barSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

theorem underSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem rootEffect (hg : Acyclic G) (h : G t = ∅) (M : Net G) (x : X n) :
    M.effect t y x = cond M.joint {y} {t} x := by
  have eq (S : Finset (Fin n)) : marg M.joint (insert t S) x =
      M.cpt t x (x t) * marg (M.doJoint {t} x) S x := by
    unfold marg
    rw [mul_sum]
    simp only [sum_filter, mem_insert, forall_eq_or_imp]
    refine sum_congr rfl fun w _ => ?_
    by_cases hs : ∀ i ∈ S, w i = x i
    · by_cases ht : w t = x t
      · have e := M.local_ t w x (by simp [h])
        simp only [ht,true_and,ite_true,Model.doJoint,mem_singleton,forall_eq,
          ← erase_eq,decomp M t w,e]
      · simp [ht,Model.doJoint]
    · simp [hs]
  have e := eq ∅
  rw [insert_empty_eq,marg_empty,M.sum_doJoint hg,mul_one] at e
  rw [cond,union_comm,singleton_union,eq,e,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  rfl

-- Other sink variables can be ignored in tests by making them independent.
theorem smaller (hg : Acyclic G) (rt : G t = ∅)
    (ht : t ∉ insert k Z) (hy : y ∉ insert k Z)
    (hk : k ∉ Z) (ho : ∀ i, k ∉ G i)
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  simp only [mem_insert,not_or] at ht hy
  let H := bar G {k}
  have hs : H.Sub G := barSub _ _
  have ha := acyclic_subgraph hg hs
  have hh : H t = ∅ := by simp [H,bar,ht.1,rt]
  have hd : Detached H k :=
    ⟨by simp [H,bar],fun j h => ho j (hs _ h)⟩
  have hv' := drop ha ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1)
    (.inl (sepDetached hd ht.1 ht.2 hk)) (subGood hs hv)
  intro M x
  let N : Net H := {
    cpt := (reset M k).cpt
    norm := (reset M k).norm
    pos := (reset M k).pos
    local_ := by
      intro i z w h
      by_cases e : i = k
      · simp [reset,toss,e]
      · exact (reset M k).local_ _ _ _ (by simpa [H,bar,e] using h) }
  have e (S : Finset (Fin n)) (hk : k ∉ S) (z : X n) :
      marg M.joint S z = marg N.joint S z :=
    (sameMarginSink hg ho M (reset M k) (fun i hi => by simp [reset,toss,hi]) S hk z).symm
  have c (U W : Finset (Fin n)) (hu : k ∉ U) (hw : k ∉ W) (z : X n) :
      cond M.joint U W z = cond N.joint U W z := by
    rw [cond,cond,e W hw,e _ (by simp [hu,hw])]
  rw [rootEffect hg rt, c {y} {t} (by simp [Ne.symm hy.1]) (by simp [Ne.symm ht.1]),
    ← rootEffect ha hh, ← hv' N]
  have kt : k ∉ ({t} : Finset _) := by simp [Ne.symm ht.1]
  simp only [score,c Z {t} hk kt,c {t} ∅ kt (notMem_empty _),
    c {y} (insert t Z) (by simp [Ne.symm hy.1]) (by simp [Ne.symm ht.1,hk])]

def Sinks (G : Graph (Fin n)) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j, i ∉ G j

-- If a second sink cannot distinguish the chosen sink's conditional
-- probabilities, delete that second sink and apply induction.
theorem sinkDrop (hg : Acyclic G) (rt : G t = ∅) (kt : k ≠ t) (ky : k ≠ y)
    (ho : ∀ i, k ∉ G i) (ht : t ∉ Z) (hy : y ∉ Z) (hk : k ∉ Z)
    (hs : Sinks G Z) (hv : Good G t y (insert k Z)) :
    DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z) := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ v ∈ Z, DSep G {k} {v} (insert t (Z.erase v))
    · obtain ⟨v,hvZ,hd⟩ := h
      have ne : v ≠ k := by rintro rfl; contradiction
      have e : insert v (insert k (Z.erase v)) = insert k Z := by rw [insert_comm,insert_erase hvZ]
      have g : Good G t y (insert k (Z.erase v)) :=
        smaller hg rt (by rw [e]; simp [Ne.symm kt,ht]) (by rw [e]; simp [Ne.symm ky,hy])
          (by simp [ne]) (hs v hvZ) (by rw [e]; exact hv)
      rcases ih _ (erase_ssubset hvZ) (fun h => ht (mem_of_mem_erase h))
        (fun h => hy (mem_of_mem_erase h)) (fun h => hk (mem_of_mem_erase h))
        (fun i hi => hs i (mem_of_mem_erase hi)) g with d|d
      · left
        simpa only [insert_erase hvZ] using (addCond hg d.symm (.inr hd)).symm
      · right
        simpa only [insert_comm v t,insert_erase hvZ] using (addCond hg d.symm (.inl hd)).symm
    by_cases h₁ : DSep G {t} {k} Z
    · exact .inl h₁
    right
    by_contra h₂
    have hb : k ∉ insert t Z := by simp [kt,hk]
    have full : ∀ v ∈ insert t Z, ¬ DSep G {k} {v} ((insert t Z).erase v) := by
      intro v he
      rcases mem_insert.mp he with rfl|he
      · rw [erase_insert ht]
        exact fun p => h₁ p.symm
      · have vt : v ≠ t := by rintro rfl; contradiction
        rw [erase_insert_of_ne vt.symm]
        exact fun p => h ⟨_,he,p⟩
    obtain ⟨M,hc,hd⟩ := separate (y := y) hg hb full (fun e => h₂ e.symm)
    exact exclude hg (by simp [Ne.symm kt,ht]) hv ho ky hb (insert_comm _ _ _) M hc hd
      (fun e => (kt e).elim)

theorem rootSep (hg : Acyclic G) (rt : G t = ∅) (ty : t ≠ y)
    (ht : t ∉ Z) (hy : y ∉ Z) (hs : Sinks G Z) (hv : Good G t y Z) :
    DSep G {t} {y} Z := by
  induction Z using Finset.induction_on with
  | empty =>
    apply DSep.symm
    apply byCond hg
    intro M
    rw [insert_empty_eq,← rootEffect hg rt,← hv M,score,off_empty,sum_singleton,
      show cond M.joint ∅ {t} (nil _) = 1 by rw [cond,empty_union,div_self (massPos M _ _)],one_mul]
    exact (cond_total _ (notMem_empty t) ty.symm _ (fun _ => pos M _ _)).symm
  | @insert k Z hk ih =>
    simp only [mem_insert,not_or] at ht hy
    have sk := hs k (mem_insert_self _ _)
    have s : Sinks G Z := fun i hi => hs i (mem_insert_of_mem hi)
    have d := sinkDrop hg rt (Ne.symm ht.1) (Ne.symm hy.1) sk ht.2 hy.2 hk s hv
    have a := ih ht.2 hy.2 s (drop hg ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1) d hv)
    rcases d with d|d
    · exact addCond hg a (.inl d)
    · exact (addCond hg a.symm (.inr d)).symm

theorem restore (S : Finset (Fin n)) (hs : S ⊆ Z)
    (h : DSep (under G S) {t} {y} Z) : DSep G {t} {y} Z := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert k S hk ih =>
    have eq : under G (insert k S) = under (under G S) {k} := by
      funext i
      ext j
      simp [under]
      tauto
    rw [eq] at h
    exact ih (fun i hi => hs (mem_insert_of_mem hi)) (uncutCond (hs (mem_insert_self _ _)) h)

end
end FD

open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

-- Ancestral moral graph and binding facts.
private def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

private theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

private theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
private theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
    (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (he : ∀ c ∈ ancestors G (X ∪ Y ∪ Z),
      ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j)) :
    DSep G X Y Z := by
  have step (A : Finset (Fin n)) (h : A = ancestors G (X ∪ Y ∪ Z))
      (i j : Fin n) (hi : i ∉ Z) (hj : j ∉ Z) (e : moralAdj G A i j) : P i ↔ P j := by
    subst A
    rcases e with ⟨iA,jA,hji|hij|⟨c,hc,hic,hjc⟩⟩
    · exact he i iA i (mem_insert_self _ _) hi j (mem_insert_of_mem hji) hj
    · exact he j jA i (mem_insert_of_mem hij) hi j (mem_insert_self _ _) hj
    · exact he c hc i (mem_insert_of_mem hic) hi j (mem_insert_of_mem hjc) hj
  have inv (U V : Finset (Fin n)) (h : U ∪ V = X ∪ Y)
      (k : ℕ) (i : Fin n)
      (hi : i ∈ (addNeighbours G (ancestors G (U ∪ V ∪ Z)) Z)^[k] (U \ Z)) :
      i ∉ Z ∧ ∃ u ∈ U, (P u ↔ P i) := by
    induction k generalizing i with
    | zero =>
      obtain ⟨hu,hz⟩ := mem_sdiff.mp hi
      exact ⟨hz, i, hu, Iff.rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply', addNeighbours,mem_union,mem_filter,mem_univ,
        true_and] at hi
      rcases hi with hi | ⟨hz,j,hj,he⟩
      · exact ih i hi
      obtain ⟨hjz,u,hu,hp⟩ := ih j hj
      exact ⟨hz,u,hu,hp.trans (step _ (by rw [h]) j i hjz hz he)⟩
  constructor
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv X Y rfl _ i hi
    exact hy i (mem_sdiff.mp hj).1 (hp.mp (hx u hu))
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv Y X (union_comm _ _) _ i hi
    exact hy u hu (hp.mpr (hx i (mem_sdiff.mp hj).1))

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := anc_iff_reaches.mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

private theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := by
    simpa only [Fintype.card_fin] using iterate_finset_fixed L (fun _ => subset_union_left) (X \ Z)
  have hx : X \ Z ⊆ R := by
    have hh (k : ℕ) : X \ Z ⊆ L^[k] (X \ Z) := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact hh n
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  refine ⟨fun i => i ∈ R,fun i h hz => hx (mem_sdiff.mpr ⟨h,hz⟩),
    fun i hi hz hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi,hz⟩),?_⟩
  intro c hc i hi _ j hj jz hir
  by_cases he : i = j
  · exact he ▸ hir
  rw [← hr]
  simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
  have hu : insert c (G c) ⊆ S :=
    insert_subset hc (fun _ e => paClosed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

variable {S U X Z : Finset (Fin n)} {v a : Fin n}
abbrev State (n : ℕ) := Fin n → Fin 2
private noncomputable def event (E : Finset (Fin n)) (x : State n) (P : State n → ℝ)
    (w : State n) := if w ∈ agree E x then P w else 0

private theorem ev_marg (P : State n → ℝ) (E Z : Finset (Fin n)) (x z : State n)
    (h : ∀ i ∈ E, z i = x i) :
    marg (event E x P) Z z = marg P (E ∪ Z) z := by
  rw [marg_eq_agree,marg_eq_agree]
  unfold event
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [mem_filter,mem_agree,mem_union,or_imp,forall_and]
  rw [and_comm]
  exact and_congr (forall₂_congr fun i hi => by rw [h i hi]) Iff.rfl

private theorem marg_free (F : State n → ℝ) (hv : v ∉ U) (z : State n) :
    marg F U z = ∑ w ∈ off (univ \ insert v U) z, ∑ b, F (Function.update w v b) := by
  rw [← sum_off_insert (by simp), show insert v (univ \ insert v U) = univ \ U by
    ext i; by_cases e : i = v <;> simp [e,hv]]
  unfold marg off
  simp

-- In the following expressions B includes the treatment. The copy in
-- the first marginal is held fixed while the other copy is summed out.
def wt (P : Law (Fin n)) (A : Finset (Fin n)) (t : Fin n) (x z : State n) :=
  marg P (insert t A) (Function.update z t (x t))

def score (P : Law (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) (x : State n) :=
  ∑ z ∈ off (A ∪ B) x, wt P A t x z * marg P B z * cond P {y} (A ∪ B) z

def ValidB (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (M : Net G) x, score M.joint t y A B x = marg M.joint {t} x * M.effect t y x

theorem start (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    ValidB G t y (R 2) (insert t (R 3)) := by
  intro M x
  obtain ⟨_,ta,tb,_⟩ := apart hr
  rw [← hv (fun _ => 2) M x]
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob]
  rw [score,union_insert,sum_off_insert (by simp [ta,tb]),mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have h : z t = x t := FD.memOff.mp hz t (by simp [ta,tb])
  have mt : marg M.joint {t} x = marg M.joint {t} z := marg_congr _ _ (by simp [h])
  have eq (f : State n → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  unfold off at eq
  rw [eq (fun w => cond M.joint {t} (R 3) w * cond M.joint {y} (insert t (R 2 ∪ R 3)) w)]
  simp only [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have b : marg M.joint (R 3) (Function.update z t u) = marg M.joint (R 3) z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _
  rw [wt,Function.update_idem,← h,Function.update_eq_self,mt]
  simp only [cond,union_comm (R 2) {t},singleton_union,union_empty,FD.total hg,div_one,b]
  rw [← mul_assoc (marg _ (R 3) _),mul_div_cancel₀ _ (massPos M _ _),
    ← mul_assoc (marg _ {t} _),mul_div_cancel₀ _ (massPos M _ _),mul_assoc]

theorem wt_const (P : Law (Fin n)) (x z : State n) (u : Fin 2)
    (va : v ∉ A) : wt P A t x (Function.update z v u) = wt P A t x z := by
  apply marg_congr
  intro i hi
  by_cases e : i = t
  · simp [e]
  rw [Function.update_of_ne e, Function.update_of_ne e,
    Function.update_of_ne (ne_of_mem_of_not_mem ((mem_insert.mp hi).resolve_left e) va)]

theorem sumWt (P : Law (Fin n)) (ta : t ∉ A) (x : State n) :
    ∑ z ∈ off A x, wt P A t x z = marg P {t} x := by
  rw [← sumMargSet P (show Disjoint A {t} by simp [ta]) x,union_comm,singleton_union]
  refine sum_congr rfl fun z hz => ?_
  rw [wt,← FD.memOff.mp hz t ta,Function.update_eq_self]

theorem sumProd (P Q : Law (Fin n)) (ta : t ∉ A) (ab : Disjoint A B) (x : State n) :
    ∑ z ∈ off (A ∪ B) x, wt P A t x z * marg Q B z =
      marg P {t} x * marg Q ∅ x := by
  rw [splitSum ab,← sumWt P ta x,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  have we (w) (hw : w ∈ off B z) : wt P A t x w = wt P A t x z := by
    apply marg_congr
    intro i hi
    by_cases e : i = t
    · simp [e]
    rw [Function.update_of_ne e,Function.update_of_ne e]
    exact FD.memOff.mp hw i (disjoint_left.mp ab ((mem_insert.mp hi).resolve_left e))
  have eq : marg Q ∅ x = marg Q ∅ z := by simp [marg_empty]
  rw [eq,← sumMargSet Q (disjoint_empty_right B) z,union_empty,mul_sum]
  exact sum_congr rfl fun w hw => by rw [we w hw]

def avg (M : Net G) (t : Fin n) (A B : Finset (Fin n))
    (x : State n) (g : State n → ℝ) :=
  ∑ z ∈ off (A ∪ B) x, wt M.joint A t x z * marg M.joint B z *
    (marg g (A ∪ B) z / marg M.joint (A ∪ B) z)

def Good (G : Graph (Fin n)) (t : Fin n) (A B X : Finset (Fin n)) :=
  ∀ (M : Net G) (x : State n) (E : Finset (Fin n)), E ⊆ X →
    avg M t A B x (event E x M.joint) =
      marg M.joint {t} x * marg (M.doJoint {t} x) E x

theorem singleAvg (M : Net G) (x : State n) (hy : y ∉ A ∪ B) :
    avg M t A B x (event {y} x M.joint) = score M.joint t y A B x := by
  apply sum_congr rfl
  intro z hz
  rw [ev_marg _ _ _ _ _ (by simpa using FD.memOff.mp hz y hy)]
  rfl

theorem good_start (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (hy : y ∉ A ∪ B) (hv : ValidB G t y A B) : Good G t A B {y} := by
  intro M x E he
  by_cases h : y ∈ E
  · rw [Subset.antisymm he (singleton_subset_iff.mpr h),singleAvg M x hy,hv]
    rfl
  have e : E = ∅ := eq_empty_of_forall_notMem fun i hi => h (mem_singleton.mp (he hi) ▸ hi)
  have ee : event E x M.joint = M.joint := by funext w; simp [event,e,mem_agree]
  rw [ee,e]
  simp only [avg,div_self (massPos M _ _),mul_one,sumProd _ _ ta ab,FD.total hg]
  rw [marg_empty _ x,M.sum_doJoint hg,mul_one]

/-- Replace one tested variable outside S by its parents. Set its table
to report the chosen parent event with probability 1/2 on the event and
1/4 off it. Subtract the identity for the other tested variables. -/
private theorem good_expand {X : Finset (Fin n)} (hg : Good G t A B X)
    (vt : v ∉ insert t (A ∪ B)) (vx : v ∈ X) (vg : v ∉ G v) :
    Good (under G {v}) t A B (X.erase v ∪ G v) := by
  classical
  intro M x E sub
  let C := E ∩ X.erase v
  let D := E ∩ G v
  have union : C ∪ D = E := by
    ext i
    have h (e : i ∈ E) := mem_union.mp (sub e)
    simp only [C,D,mem_union,mem_inter]; tauto
  have vc : v ∉ C := by simp [C]
  have vd : v ∉ D := by simp [D,vg]
  let val (w : State n) := if w ∈ agree D x then (1/2 : ℝ) else 1/4
  let N : Net G := {
    cpt := fun i w b => if i = v then
      (if b = x v then val w else (1-val w)) else M.cpt i w b
    local_ := by
      intro i w z e
      by_cases h : i = v
      · subst i
        have eq : w ∈ agree D x ↔ z ∈ agree D x := by
          simp only [mem_agree]
          exact forall₂_congr fun j hj => by rw [e _ (mem_inter.mp hj).2]
        simp only [val,eq,ite_true]
      simp only [ite_eq_right h,M.local_ i w z (fun _ hj => e _ (mem_sdiff.mp hj).1)]
    pos := by
      intro i w b
      unfold val
      split_ifs <;> norm_num
      exact M.pos _ _ _
    norm := by
      intro i w
      by_cases h : i = v
      · simp only [h,ite_true]
        have eq : ∀ a : Fin 2, ∑ b : Fin 2, (if b = a then val w else (1-val w)) = 1 := by
          intro a
          rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
            norm_num [Fin.sum_univ_succ]
        exact eq _
      simp [h,M.norm]
  }
  let f (w : State n) := ∏ j ∈ univ.erase v, M.cpt j w (w j)
  have fix (w : State n) (b : Fin 2) (i : Fin n) :
      M.cpt i (Function.update w v b) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (by simpa using (mem_sdiff.mp hj).2) _ _
  have keep (w : State n) (b : Fin 2) (i : Fin n) :
      N.cpt i (Function.update w v b) = N.cpt i w :=
    by
      by_cases e : i = v
      · subst i
        exact N.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj vg) _ _
      simp only [N,ite_eq_right e,fix]
  have jm (w : State n) (b : Fin 2) : M.joint (Function.update w v b) = M.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),fix,Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [fix,Function.update_of_ne (mem_erase.mp hj).1]
  have jn (w : State n) (b : Fin 2) : N.joint (Function.update w v b) = N.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),keep,Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    have e := (mem_erase.mp hj).1
    rw [keep,Function.update_of_ne e]
    simp [N,e]
  have same (Z : Finset (Fin n)) (hv : v ∉ Z) (z : State n) :
      marg N.joint Z z = marg M.joint Z z := by
    rw [marg_free _ hv,marg_free M.joint hv]
    simp only [jm,jn,← sum_mul,M.norm,N.norm]
  have ev (U : Finset (Fin n)) (hu : v ∉ U) (w : State n) (b : Fin 2) :
      Function.update w v b ∈ agree U x ↔ w ∈ agree U x := by
    simp only [mem_agree]
    exact forall₂_congr fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hu)]

  have trans (P Q : Law (Fin n)) (l : State n → ℝ)
      (pm : ∀ w b, P (Function.update w v b) = M.cpt v w b * l w)
      (qn : ∀ w b, Q (Function.update w v b) = N.cpt v w b * l w)
      (Z : Finset (Fin n)) (hv : v ∉ Z) (z : State n) :
      marg (event (insert v C) x Q) Z z =
        (marg (event E x P) Z z + marg (event C x P) Z z)/4 := by
    rw [marg_free _ hv,marg_free _ hv,marg_free _ hv,← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro w _
    have e (b : Fin 2) : Function.update w v b ∈ agree (insert v C) x ↔
        b = x v ∧ w ∈ agree C x := by
      rw [← ev C vc w b]; simp [mem_agree]
    have ec : w ∈ agree E x ↔ w ∈ agree C x ∧ w ∈ agree D x := by
      rw [← union]; simp [mem_agree,or_imp,forall_and]
    have ve : v ∉ E := by rw [← union]; simp [vc,vd]
    simp only [event,e,ev C vc,ev E ve,ec,pm,qn,ite_and]
    by_cases hc : w ∈ agree C x <;> by_cases hd : w ∈ agree D x <;>
      simp [hc,hd,← sum_mul,M.norm,N,val] <;> ring

  have ht : v ∉ ({t} : Finset (Fin n)) := fun e => vt (singleton_subset_iff.mpr (mem_insert_self t _) e)
  have one := hg N x (insert v C) (insert_subset vx (inter_subset_right.trans (erase_subset _ _)))
  have two := hg (M.lift (show (under G {v}).Sub G from fun _ _ e => (mem_sdiff.mp e).1))
      x C (inter_subset_right.trans (erase_subset _ _))

  change avg M t A B x (event C x M.joint) = marg M.joint {t} x * marg (M.doJoint {t} x) C x at two
  have vs : v ∉ A ∪ B := fun h => vt (mem_insert_of_mem h)
  have va : v ∉ insert t A := fun h => vt (insert_subset_insert _ subset_union_left h)
  have vb : v ∉ B := fun h => vs (mem_union_right _ h)
  have left : avg N t A B x (event (insert v C) x N.joint) =
      (avg M t A B x (event E x M.joint) + avg M t A B x (event C x M.joint))/4 := by
    unfold avg
    rw [← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro z _

    simp only [wt,same _ va,same _ vb,same _ vs,trans _ _ f jm jn _ vs]
    ring
  let l (w : State n) := if w t = x t then
    ∏ i ∈ (univ \ {t}).erase v, M.cpt i w (w i) else (0:ℝ)
  have mv : v ∈ (univ \ {t} : Finset (Fin n)) := mem_sdiff.mpr ⟨mem_univ _,ht⟩
  have tv : t ≠ v := (show v ≠ t by simpa using ht).symm
  have pm (w : State n) (b : Fin 2) :
      M.doJoint {t} x (Function.update w v b) = M.cpt v w b * l w := by
    simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne tv,l]
    split
    · rw [← mul_prod_erase _ _ mv,fix,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [fix,Function.update_of_ne (ne_of_mem_erase hi)]
    rw [mul_zero]
  have qn (w : State n) (b : Fin 2) :
      N.doJoint {t} x (Function.update w v b) = N.cpt v w b * l w := by
    simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne tv,l]
    split
    · rw [← mul_prod_erase _ _ mv,keep,Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [keep,Function.update_of_ne (ne_of_mem_erase hi)]
      simp [N,ne_of_mem_erase hi]
    rw [mul_zero]
  have right := trans _ _ l pm qn ∅ (notMem_empty _) x
  simp only [ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty] at right
  rw [left,right,same _ ht,two] at one
  linarith only [one]

private def Front (G : Graph (Fin n)) (U : Finset (Fin n)) (y : Fin n) :=
  U ∩ insert y ((ancestors G (insert y U) \ U).biUnion G)

/-- Repeatedly expand until all remaining tests lie in U. All the
tables in U retain their original parents. -/
private theorem good_front (hG : Acyclic G) (start : Good G t A B {y})
    (su : insert t (A ∪ B) ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U) :
    ∃ H : Graph (Fin n), Good H t A B (Front G U y) ∧ H.Sub G ∧ ∀ i ∈ U, H i = G i := by
  classical
  obtain ⟨r,hr⟩ := hG
  let X (P : Finset (Fin n)) := insert y (P.biUnion G) \ P
  suffices work : ∀ P : Finset (Fin n), Disjoint P U → Good (under G P) t A B (X P) →
      ∃ H : Graph (Fin n), Good H t A B (Front G U y) ∧ H.Sub G ∧ ∀ i ∈ U, H i = G i from
    work ∅ (by simp) (by simpa [X] using start)
  intro P
  induction hm : n - P.card using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    intro pu ok
    by_cases sub : X P ⊆ U
    · have anc : ancestors G (insert y U) ⊆ P ∪ U := by
        have aux (i) (h : i ∈ insert y (P.biUnion G)) : i ∈ P ∪ U :=
          mem_union.mpr (or_iff_not_imp_left.mpr fun n => sub (mem_sdiff.mpr ⟨h,n⟩))
        exact fun i hi => back_prop G _ (fun i => i ∈ P ∪ U)
          (fun j hj => (mem_insert.mp hj).elim (fun e => aux j (mem_insert.mpr (Or.inl e)))
            (mem_union_right _))
          (fun j hj k hk => (mem_union.mp hj).elim (fun m => aux k
            (mem_insert_of_mem (mem_biUnion.mpr ⟨j,m,hk⟩))) (fun m => mem_union_right _ (cl _ m hk))) i hi
      refine ⟨under G P,fun M x E he => ok M x E (he.trans ?_),
        fun _ _ e => (mem_sdiff.mp e).1,?_⟩
      · intro i hi
        obtain ⟨iu,h⟩ := mem_inter.mp hi
        refine mem_sdiff.mpr ⟨?_,disjoint_right.mp pu iu⟩
        rcases mem_insert.mp h with eq|h
        · exact mem_insert.mpr (Or.inl eq)
        obtain ⟨j,hj,e⟩ := mem_biUnion.mp h
        obtain ⟨ja,ju⟩ := mem_sdiff.mp hj
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,(mem_union.mp (anc ja)).resolve_right ju,e⟩)
      · intro i hi
        ext j
        exact mem_sdiff.trans (and_iff_left_of_imp (fun e => disjoint_right.mp pu (cl _ hi e)))
    obtain ⟨v,hv,nu⟩ := not_subset.mp sub
    have np := (mem_sdiff.mp hv).2
    have nv : v ∉ (under G P) v := fun e => lt_irrefl _ (hr v v (mem_sdiff.mp e).1)
    have hnxt := good_expand ok (fun h => nu (su h)) hv nv
    have smaller : n - (insert v P).card < k := by
      have h := card_le_univ (insert v P)
      rw [Fintype.card_fin,card_insert_of_notMem np] at h
      rw [card_insert_of_notMem np]; omega
    refine ih _ smaller (insert v P) rfl (disjoint_insert_left.mpr ⟨nu,pu⟩) ?_
    have g : under (under G P) {v} = under G (insert v P) := by
      funext j; ext k; simp [under]; tauto
    have e : (X P).erase v ∪ (under G P) v = X (insert v P) := by
      ext j
      have ne (h : j ∈ G v) : j ≠ v := by rintro rfl; exact lt_irrefl _ (hr _ _ h)
      simp only [X,under,mem_union,mem_erase,mem_sdiff,mem_insert,biUnion_insert]; tauto
    rwa [g,e] at hnxt

-- Averaging out the external treatment gives the independent product
-- of the two block marginals. The right side is polynomial in the tables.
def productScore (P : Law (Fin n)) (y : Fin n) (A B : Finset (Fin n)) (x : State n) :=
  ∑ z ∈ off (A ∪ B) x, marg P A z * marg P B z * cond P {y} (A ∪ B) z

def target (M : Net G) (t y : Fin n) (x : State n) :=
  ∑ u, marg M.joint {t} (Function.update x t u) * M.effect t y (Function.update x t u)

theorem average (ta : t ∉ A) (tb : t ∈ B) (hv : ValidB G t y A B)
    (M : Net G) (x : State n) : productScore M.joint y A B x = target M t y x := by
  have e (u : Fin 2) : off (A ∪ B) (Function.update x t u) = off (A ∪ B) x := by
    ext z
    simp only [FD.memOff]
    exact forall₂_congr fun i hi => by
      rw [Function.update_of_ne (show i ≠ t by rintro rfl; exact hi (mem_union_right _ tb))]
  simp only [target,← hv M,score,e,wt,Function.update_self]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul,← sum_mul,sum_marg_insert M.joint ta]

theorem targetPoly (M N : Net G) (t y : Fin n) (x : State n) :
    ∃ c, Poly c ∧ ∀ s (hs : 0 ≤ s) (he : s ≤ 1), c s = target (along M N s hs he) t y x := by
  let E (w : State n) (s : ℝ) := marg (fun a : State n =>
    if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0) {y} w
  have ep (w) : Poly (E w) := by
    unfold E marg
    apply sumP _ (fun a s => if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0)
    intro a _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i a (a i)) (N.cpt i a (a i))) (fun _ _ => linear _ _)
    · exact const _
  refine ⟨_,sumP univ (fun u s => marg (line M N s) {t} (Function.update x t u) *
    E (Function.update x t u) s) (fun _ _ => (margPoly M N _ _).mul (ep _)),?_⟩
  intro s hs he
  refine sum_congr rfl fun u _ => ?_
  have d (w) : E w s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]
  rw [d]
  rfl

theorem productPole (hv : ∀ (M : Net G) x, productScore M.joint y A B x = target M t y x)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (A ∪ B) = 0)
    (hn : ∀ z ∈ (off (A ∪ B) (nil (Fin n))).erase (nil _),
      marg (line M N u) (A ∪ B) z ≠ 0) :
    mass (line M N u) A * mass (line M N u) B *
      mass (line M N u) (insert y (A ∪ B)) = 0 := by
  let x := nil (Fin n)
  obtain ⟨c,cp,he⟩ := targetPoly M N t y x
  refine isolateRatio (show x ∈ off (A ∪ B) x by simp [off])
    (fun z s => marg (line M N s) (A ∪ B) z)
    (fun z s => marg (line M N s) A z * marg (line M N s) B z *
      marg (line M N s) (insert y (A ∪ B)) z)
    c u cp (fun _ => margPoly M N _ _)
    (fun _ => ((margPoly M N _ _).mul (margPoly M N _ _)).mul (margPoly M N _ _))
    ?_ (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn
  intro s hs he'
  rw [he s hs he',← hv]
  refine sum_congr rfl fun z _ => ?_
  rw [cond,singleton_union,← mul_div_assoc]
  rfl

def toggle (v : Fin n) (z : State n) : State n :=
  fun i => if i = v then flipBit (z i) else z i

theorem toggleLaw (M : Net G) (v : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (toggle v (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (toggle v z) (if i = v then flipBit u else u)
    local_ := by
      intro i z w e
      have h : M.cpt i (toggle v z) = M.cpt i (toggle v w) :=
        M.local_ _ _ _ fun j hj => by simp [toggle,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (toggle v z)
      by_cases e : i = v
      · rw [Fin.sum_univ_two] at h ⊢
        simpa [e,flipBit,add_comm] using h
      simpa [e] using h }
  refine ⟨N,fun S => ?_⟩
  have iv : Function.Involutive (toggle v) := by
    intro z
    funext i
    by_cases e : i = v <;> simp [toggle,e,flipBit_flipBit]
  let E : State n ≃ State n := ⟨toggle v,toggle v,iv,iv⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv E
  intro z
  have eq : E z = toggle v z := rfl
  rw [eq]
  have same (i) : toggle v z i = toggle v (nil _) i ↔ z i = 0 := by
    by_cases e : i = v
    · simp only [toggle,e,ite_true,nil]
      exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
    simp [toggle,e,nil]
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl

theorem gapModel (hg : Acyclic G) (vs : v ∉ S) {i : Fin n} (hi : i ∈ S)
    (ni : i ∉ U) (bad : ¬ DSep G {v} {i} (S.erase i)) :
    ∃ M : Net G, cond M.joint {v} S (nil _) ≠ cond M.joint {v} U (nil _) := by
  by_contra! he
  apply bad
  apply distinguish hg vs hi (z := toggle i (nil _)) (by simp [toggle,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := toggleLaw M i
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ / mass N.joint _ at e
  rw [hn,hn,hn,hn] at e
  rw [he M,cond,cond,e]
  have eq (W : Finset (Fin n)) (ni : i ∉ W) :
      marg M.joint W (nil _) = marg M.joint W (toggle i (nil _)) :=
    marg_congr _ _ fun j hj => by simp [toggle,ne_of_mem_of_not_mem hj ni]
  rw [eq U ni,eq _ (by simp [ni,ne_of_mem_of_not_mem hi vs])]

theorem genGap (G : Graph (Fin n)) (v : Fin n) (S U : Finset (Fin n)) :
    Generic G (fun M => cond M.joint {v} S (nil _) ≠ cond M.joint {v} U (nil _)) := by
  apply genLaw _ (fun P => mass P ({v} ∪ S) * mass P U - mass P ({v} ∪ U) * mass P S)
  · intro M
    rw [cond,cond,ne_eq,div_eq_div_iff (massPos M _ _) (massPos M _ _),ne_eq,sub_eq_zero]
    rfl
  · exact fun M N => ((massPoly M N _).mul (massPoly M N _)).sub
      ((massPoly M N _).mul (massPoly M N _))

-- Shift a sink table to make precisely one joint assignment have zero
-- mass. The two block marginals and the mass including y stay nonzero
-- there, contradicting the polynomial identity of productPole.
theorem sink_obstruction (hg : Acyclic G) (ha : A.Nonempty) (hb' : B.Nonempty)
    (ab : Disjoint A B) (hS : S = A ∪ B) (ys : y ∉ S)
    (hv : v ∈ S) (ho : ∀ i, v ∉ G i)
    (conn : ∀ i ∈ S, i ≠ v → ¬ DSep G {v} {i} ((S.erase v).erase i))
    (cy : ¬ DSep G {v} {y} (S.erase v))
    (obs : ∀ (M : Net G) x, productScore M.joint y A B x = target M t y x) :
    False := by
  let D := S.erase v
  let W := if v ∈ A then A else B
  have ky := ne_of_mem_of_not_mem hv ys
  have hb : v ∉ D := notMem_erase _ _
  have he : S = insert v D := (insert_erase hv).symm
  have full (i) (hi : i ∈ D) := conn _ (mem_of_mem_erase hi) (ne_of_mem_erase hi)
  have gap : ∃ M : Net G, cond M.joint {v} D (nil _) ≠ cond M.joint {v} (W.erase v) (nil _) := by
    have ex : ∃ i ∈ S, i ∉ W := by
      by_cases av : v ∈ A
      · obtain ⟨i,hi⟩ := hb'
        exact ⟨i,by rw [hS]; exact mem_union_right _ hi,by simpa [W,av] using disjoint_right.mp ab hi⟩
      obtain ⟨i,hi⟩ := ha
      exact ⟨i,by rw [hS]; exact mem_union_left _ hi,by simpa [W,av] using disjoint_left.mp ab hi⟩
    obtain ⟨i,hi,ni⟩ := ex
    have vw : v ∈ W := by
      unfold W
      split
      · assumption
      · next h => exact (mem_union.mp (hS ▸ hv : v ∈ A ∪ B)).resolve_left h
    have h : i ∈ D := mem_erase.mpr ⟨(ne_of_mem_of_not_mem vw ni).symm,hi⟩
    exact gapModel hg hb h (fun p => ni (mem_of_mem_erase p)) (full i h)
  obtain ⟨M₀,hc₀,hd₀⟩ := separate hg hb full cy
  have g : Generic G (fun M => cross M.joint D v y ≠ 0) :=
    genLaw _ (fun P => cross P D v y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany ((off D (nil (Fin n))).erase (nil _)) (Different (G := G) D v)
    (fun _ _ => genDiff _ _ _ _) (fun i hi => ⟨M₀,hd₀ i hi⟩)
  obtain ⟨M,⟨hc,hd⟩,hm⟩ := meet (genAnd g e.1) (genGap G v D (W.erase v)) ⟨M₀,hc₀,hd₀⟩ gap
  let x := nil (Fin n)
  let r := cond M.joint {v} D x
  have er : r = marg M.joint (insert v D) x / marg M.joint D x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (FD.pos _ _ _) (FD.pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := FD.shift M ho r
  have zx : x v = 0 := rfl
  have h₀ : mass (line M N u) S = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : State n) (hz : z ∈ off S x) (hn : z ≠ x) :
      marg (line M N u) S z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z v = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off D x).erase x := by
        refine mem_erase.mpr ⟨hn,FD.memOff.mpr fun i hi => ?_⟩
        by_cases p : i = v
        · subst i; exact e
        · exact FD.memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (FD.pos M _ _) (mul_pos hr (FD.pos M _ _))).ne'

  have nz (L : Finset (Fin n)) (hw : v ∈ L → L = W) : mass (line M N u) L ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases h : v ∈ L
    · have q : marg (line M N u) L x = marg M.joint L x - r * marg M.joint (L.erase v) x := by
        simpa only [insert_erase h,ite_eq_left zx] using hs _ (notMem_erase v L) x
      rw [q,ne_eq,sub_eq_zero]
      intro eq
      apply hm
      change r = _
      rw [← hw h,cond,singleton_union,insert_erase h,eq_div_iff (massPos M _ _)]
      exact eq.symm
    rw [hu _ h]
    exact massPos _ _ _
  have h₂ := nz A (fun h => by simp [W,h])
  have h₃ := nz B (fun h => by simp [W,disjoint_right.mp ab h])
  have hz := productPole obs M N u (by rw [← hS]; exact h₀) (by
    rw [← hS]
    intro z hz
    exact h₁ z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
  rw [← hS] at hz
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ h₃)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y v,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

private theorem swap_prod (P : Law (Fin n)) (x : State n) :
    productScore P y A B x = productScore P y B A x := by
  unfold productScore
  rw [union_comm]
  exact sum_congr rfl fun z _ => by rw [mul_comm (marg P A _)]

private theorem iso_score (hG : Acyclic G) (ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B) (W : Finset (Fin n))
    (iso : ∀ v ∈ A, v ∉ W → Detached G v)
    (M : Net G) (x : State n) :
    productScore M.joint y A B x = productScore M.joint y (A ∩ W) B x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A ⊆ W
    · rw [inter_eq_left.mpr h]
    obtain ⟨v,hv,nw⟩ := not_subset.mp h
    have eq : A.erase v ∩ W = A ∩ W := by
      ext i
      by_cases e : i = v <;> simp [e,nw]
    have vb := disjoint_left.mp ab hv
    have vy := ne_of_mem_of_not_mem hv ya
    rw [← eq,← ih _ (erase_ssubset hv) (fun h => ya (mem_of_mem_erase h))
        (ab.mono_left (erase_subset _ _)) (fun _ h => iso _ (mem_of_mem_erase h))]
    have sep := sepDetached (iso v hv nw) vy.symm
      (show y ∉ A.erase v ∪ B by simp [ya,yb]) (by simp [vb])
    have d (z) : cond M.joint {y} (A ∪ B) z = cond M.joint {y} (A.erase v ∪ B) z := by
      simpa only [singleton_union,← insert_union,insert_erase hv] using markov hG M sep z
    have b (w : State n) (u : Fin 2) :
        marg M.joint B (Function.update w v u) = marg M.joint B w :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi vb) _ _
    have p (z) : ∑ u : Fin 2, marg M.joint A (Function.update z v u) = marg M.joint (A.erase v) z :=
      by simpa only [insert_erase hv] using sum_marg_insert M.joint (notMem_erase v A) z
    have e : A ∪ B = insert v (A.erase v ∪ B) := by rw [← insert_union,insert_erase hv]
    unfold productScore
    rw [show off (A ∪ B) x = off (insert v (A.erase v ∪ B)) x by rw [← e],
      sum_off_insert (by simp [vb])]
    simp only [d,condEq _ (show v ∉ ({y} : Finset _) ∪ (A.erase v ∪ B) by simp [vy,vb]),
      b,← sum_mul,p]
/-- Connectivity of the families of the ancestral graph, joining a
parent's family to its child's when the parent is outside S. -/
private def Block (G : Graph (Fin n)) (S U : Finset (Fin n)) (x i : Fin n) :=
  ∀ P : Fin n → Prop, P x →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ S → (P j ↔ P c)) → P i

private def Touch (G : Graph (Fin n)) (S U : Finset (Fin n)) (x i : Fin n) :=
  ∃ c, Block G S U x c ∧ i ∈ insert c (G c)

variable {x c j : Fin n}

private theorem block_self : Block G S U x x := fun _ h _ => h

private theorem block_edge (hc : c ∈ U) (e : j ∈ G c) (nj : j ∉ S) :
    Block G S U x j ↔ Block G S U x c :=
  ⟨fun h P px cl => (cl _ hc _ e nj).mp (h P px cl),
    fun h P px cl => (cl _ hc _ e nj).mpr (h P px cl)⟩

private theorem block_in (xu : x ∈ U) (cl : ∀ i ∈ U, G i ⊆ U) (h : Block G S U x c) :
    c ∈ U := h (· ∈ U) xu (fun _ hc _ e _ => iff_of_true (cl _ hc e) hc)

private theorem block_same (h : Block G S U x c) : Block G S U c i ↔ Block G S U x i := by
  have sym : Block G S U c x := by
    intro P pc cl
    by_contra np
    exact h (fun i => ¬ P i) np (fun a ha b e nb => not_congr (cl _ ha _ e nb)) pc
  exact ⟨fun b P p l => b P (h P p l) l,fun b P p l => b P (sym P p l) l⟩

private theorem block_color {J : Graph (Fin n)} {Z : Finset (Fin n)}
    (zs : Z ⊆ S)
    (eq : ∀ i, Block G S U x i → J i = G i)
    (anc : ∀ i, Block G S U x i → i ∈ ancestors J ({v} ∪ {j} ∪ Z))
    (tv : Touch G S U x v) (tj : Touch G S U x j)
    (vz : v ∉ Z) (jz : j ∉ Z) : ¬ DSep J {v} {j} Z := by
  intro sep
  obtain ⟨P,pv,pj,step⟩ := moral_region J sep
  let Q (k) := ∀ u ∈ insert k (G k), u ∉ Z → P u
  have gen (k) (hk : Block G S U x k) (a) (e : a ∈ insert k (G k)) (na : a ∉ Z)
      (pa : P a) : Q k := by
    intro u hu nu
    rw [← eq _ hk] at e hu
    exact step k (anc _ hk) _ e na _ hu nu pa
  obtain ⟨b,hb,eb⟩ := tv
  obtain ⟨a,ha,ea⟩ := tj
  have qb := gen b hb _ eb vz (pv _ (mem_singleton_self _) vz)
  have qa : Q a := by
    refine ((block_same hb).mpr ha (fun k => Block G S U x k → Q k) (fun _ => qb) ?_) ha
    intro d hd u e ns
    have hl := block_edge (x := x) hd e ns
    have nz : u ∉ Z := fun h => ns (zs h)
    constructor
    · intro q l
      have lu := hl.mpr l
      exact gen _ l _ (mem_insert_of_mem e) nz (q lu _ (mem_insert_self _ _) nz)
    · intro q lu
      exact gen _ lu _ (mem_insert_self _ _) nz (q (hl.mp lu) _ (mem_insert_of_mem e) nz)
  exact pj _ (mem_singleton_self _) jz (qa _ ea jz)

/-- Keep only tables in the chosen component. Variables outside its
families become isolated and can be summed out. A last table in the
component then gives the sink required by the pole argument. -/
private theorem mono_block {H : Graph (Fin n)} {X : Finset (Fin n)}
    (hG : Acyclic G) (ta : t ∉ A) (tb : t ∈ B) (ab : Disjoint A B)
    (hs : S = A ∪ B) (hu : U = ancestors G S)
    (good : Good H t A B X) (eq : ∀ i ∈ U, H i = G i)
    (xx : x ∈ X) (xu : x ∈ U) (xs : x ∉ S)
    (ha : ∃ a ∈ A, Touch G S U x a) (hb : ∃ b ∈ B, Touch G S U x b) : False := by
  classical
  let L := Block G S U x
  let W := univ.filter (Touch G S U x)
  let J : Graph (Fin n) := fun c => if L c then G c else ∅
  let A' := A ∩ W
  let B' := B ∩ W
  let S' := A' ∪ B'
  have sub : S' ⊆ S := by
    rw [hs]
    exact union_subset_union inter_subset_left inter_subset_left
  have cl : ∀ i ∈ U, G i ⊆ U := by
    rw [hu]; exact fun _ hi _ hj => paClosed _ _ hi hj
  have lu (i) (h : L i) := block_in xu cl h
  have jl (i) (h : L i) : J i = G i := ite_eq_left h
  have js : J.Sub H := by
    intro i
    by_cases hi : L i
    · rw [jl i hi,eq i (lu i hi)]
    simp [J,hi]
  obtain ⟨r,hr⟩ := hG
  have ac : Acyclic J := ⟨r,fun i j e => hr _ _ (by
    by_cases hi : L i
    · rwa [jl i hi] at e
    simp [J,hi] at e)⟩
  have anc (i) (h : L i) : i ∈ ancestors J S' := by
    have ii := lu i h
    rw [hu] at ii
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp ii
    have first (d) (hd : L d) (ds : d ∈ S) : d ∈ ancestors J S' := by
      have dw : d ∈ W := mem_filter.mpr ⟨mem_univ _,d,hd,mem_insert_self _ _⟩
      apply ancSelf
      rw [hs] at ds
      simp only [S',A',B',mem_union,mem_inter] at ds ⊢
      tauto
    clear ii
    revert h
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun h => first _ h hk
    | @head i j e p ih =>
      intro h
      by_cases is : i ∈ S
      · exact first _ h is
      have ju : j ∈ U := by rw [hu]; exact anc_iff_reaches.mpr ⟨k,hk,p⟩
      have lj := (block_edge ju e is).mp h
      exact paClosed J _ (ih lj) (by rw [jl _ lj]; exact e)
  obtain ⟨v,hv,mx⟩ := (univ.filter L).exists_max_image r
    ⟨x,mem_filter.mpr ⟨mem_univ _,block_self⟩⟩
  have lv := (mem_filter.mp hv).2
  have sink (i) : v ∉ J i := by
    by_cases hi : L i
    · rw [jl i hi]
      exact fun e => (not_lt_of_ge (mx i (mem_filter.mpr ⟨mem_univ _,hi⟩))) (hr _ _ e)
    simp [J,hi]
  have vs : v ∈ S' := by
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp (anc _ lv)
    rcases p.cases_head with rfl | ⟨j,e,_⟩
    · exact hk
    exact (sink j e).elim
  have tv : Touch G S U x v := ⟨v,lv,mem_insert_self _ _⟩
  have nx : x ∉ S' := fun h => xs (sub h)
  have xa : x ∉ A := fun h => xs (by rw [hs]; simp [h])
  have xb : x ∉ B := fun h => xs (by rw [hs]; simp [h])
  have iso (i) (ni : i ∉ W) : J i = ∅ ∧ ∀ j, i ∉ J j := by
    have ne : ¬ Touch G S U x i := fun e => ni (mem_filter.mpr ⟨mem_univ _,e⟩)
    refine ⟨ite_eq_right (fun h => ne ⟨i,h,mem_insert_self _ _⟩),?_⟩
    intro j
    by_cases hj : L j
    · rw [jl j hj]
      exact fun e => ne ⟨j,hj,mem_insert_of_mem e⟩
    simp [J,hj]
  obtain ⟨a,ha,wa⟩ := ha
  obtain ⟨b,hb,wb⟩ := hb
  refine sink_obstruction (G := J) (A := A') (B := B') (t := t) (y := x) ac
    ⟨a,mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,wa⟩⟩⟩
    ⟨b,mem_inter.mpr ⟨hb,mem_filter.mpr ⟨mem_univ _,wb⟩⟩⟩
    (ab.mono inter_subset_left inter_subset_left)

    rfl nx vs sink ?_ ?_ ?_
  · intro j hj jv
    have jw : j ∈ W := (mem_union.mp hj).elim (fun h => (mem_inter.mp h).2)
      (fun h => (mem_inter.mp h).2)
    have js' : j ∈ S' := hj
    refine block_color ((erase_subset _ _).trans ((erase_subset _ _).trans sub))
      jl ?_ tv (mem_filter.mp jw).2 (by simp) (by simp)
    intro i hi
    rw [union_assoc,singleton_union j,insert_erase (mem_erase.mpr ⟨jv,js'⟩),
      singleton_union,insert_erase vs]
    exact anc i hi
  · refine block_color ((erase_subset _ _).trans sub) jl ?_ tv
      ⟨x,block_self,mem_insert_self _ _⟩ (by simp) (fun h => nx (mem_of_mem_erase h))
    intro i hi
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp (anc _ hi)
    apply anc_iff_reaches.mpr
    exact ⟨k,by
      by_cases e : k = v
      · simp [e]
      exact mem_union_right _ (mem_erase.mpr ⟨e,hk⟩),p⟩

  · have ok : ValidB J t x A B := by
      intro M z
      have e := good (M.lift js) z {x} (singleton_subset_iff.mpr xx)
      rw [singleAvg _ _ (by simp [xa,xb])] at e
      exact e
    intro M z
    have e := average ta tb ok M z
    rw [iso_score ac xa xb ab W (fun i _ => iso i),swap_prod,
      iso_score ac xb (fun h => xa (mem_inter.mp h).1) (ab.symm.mono_right inter_subset_left) W
        (fun i _ => iso i),swap_prod] at e
    exact e
private noncomputable def Side (G : Graph (Fin n)) (S U F A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact F.filter (fun x => x ∈ A ∨ (x ∉ S ∧ ∃ a ∈ A, Touch G S U x a))

private theorem side_mem {T : Finset (Fin n)} :
    x ∈ Side G S U T A ↔ x ∈ T ∧ (x ∈ A ∨ (x ∉ S ∧ ∃ a ∈ A, Touch G S U x a)) := by
  classical
  exact mem_filter

private theorem side_not (hs : S = insert t (A ∪ B)) (ta : t ∉ A)
    (ab : Disjoint A B) {T : Finset (Fin n)} :
    t ∉ Side G S U T A ∧ Disjoint (Side G S U T A) B := by
  constructor
  · intro h
    rcases (side_mem.mp h).2 with e|e
    · exact ta e
    exact e.1 (by simp [hs])
  refine disjoint_left.mpr fun i hi hb => ?_
  rcases (side_mem.mp hi).2 with e|e
  · exact disjoint_left.mp ab e hb
  exact e.1 (by simp [hs,hb])

private def Active (G : Graph (Fin n)) (S U X : Finset (Fin n)) (i : Fin n) :=
  ∃ x ∈ X, x ∉ S ∧ Block G S U x i

private theorem active_edge (hc : c ∈ U) (e : j ∈ G c) (nj : j ∉ S) :
    Active G S U X j ↔ Active G S U X c := by
  unfold Active
  exact exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => block_edge hc e nj

private theorem active_family (hc : c ∈ U) (e : j ∈ insert c (G c)) (nj : j ∉ S) :
    Active G S U X j ↔ Active G S U X c := by
  rcases mem_insert.mp e with rfl|e
  · rfl
  exact active_edge hc e nj

private theorem anc_subset (cl : ∀ i ∈ U, G i ⊆ U) (su : S ⊆ U) :
    ancestors G S ⊆ U := fun _ hi =>
  back_prop G S (· ∈ U) (fun _ h => su h) (fun i h _ e => cl i h e) _ hi

private theorem separates_full {H : Graph (Fin n)} {T : Finset (Fin n)}
    (hs : S = A ∪ B) (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (eq : ∀ i ∈ U, H i = G i) (ab : Disjoint A B)
    (tu : T ⊆ U)
    (mono : ∀ x ∈ T, x ∉ S → (∃ a ∈ A, Touch G S U x a) →
      (∃ b ∈ B, Touch G S U x b) → False)
    (other : Z ⊆ Side G S U T B) :
    DSep H (Side G S U T A) (B ∪ Z) A := by
  classical
  let X := Side G S U T A
  let P (i) := i ∈ A ∨ (i ∉ S ∧ Active G S U X i)
  have bs (i) (hi : i ∈ B) : i ∈ S := by simp [hs,hi]
  have sa (i) (hi : i ∈ A) : i ∈ S := by simp [hs,hi]
  have bad (i) (hi : i ∈ B) : ¬ P i := fun h => h.elim
    (fun ha => disjoint_left.mp ab ha hi) (fun h => h.1 (bs i hi))
  apply sep_coloring P
  · intro i hi
    rcases (side_mem.mp hi).2 with h|h
    · exact Or.inl h
    exact Or.inr ⟨h.1,i,hi,h.1,block_self⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact bad i h
    obtain ⟨it,hb|⟨ns,b,hb,e⟩⟩ := side_mem.mp (other h)
    · exact bad i hb
    intro hp
    obtain ⟨_,x,hx,nx,l⟩ := hp.resolve_left (fun ha => ns (sa i ha))
    obtain ⟨xt,q⟩ := side_mem.mp hx
    obtain ⟨d,ld,ed⟩ := e
    exact mono x xt nx ((q.resolve_left fun ha => nx (sa _ ha)).2)
      ⟨b,hb,d,(block_same l).mp ld,ed⟩
  have sub : ancestors H (X ∪ (B ∪ Z) ∪ A) ⊆ U := by
    apply anc_subset (fun i hi => by rw [eq _ hi]; exact cl _ hi)
    intro i hi
    simp only [mem_union] at hi
    rcases hi with (h|h|h)|h
    · exact tu (side_mem.mp h).1
    · exact su (bs _ h)
    · exact tu (side_mem.mp (other h)).1
    exact su (sa _ h)
  intro c hc
  have cu := sub hc
  rw [eq c cu]
  have one (j) (e : j ∈ insert c (G c)) (nj : j ∉ A) :
      P j ↔ Active G S U X c := by
    have na : j ∉ A := nj
    constructor
    · intro p
      obtain ⟨ns,q⟩ := p.resolve_left na
      exact (active_family cu e ns).mp q
    intro ac
    have ns : j ∉ S := by
      intro js
      rw [hs] at js
      have jb := (mem_union.mp js).resolve_left na
      obtain ⟨x,hx,nx,l⟩ := ac
      obtain ⟨xt,q⟩ := side_mem.mp hx
      exact mono x xt nx ((q.resolve_left fun ha => nx (sa _ ha)).2) ⟨j,jb,c,l,e⟩
    exact Or.inr ⟨ns,(active_family cu e ns).mpr ac⟩
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

/-- If a variable is connected to y given the rest of S, it either
belongs to the boundary or occurs in a family joined to the boundary
through variables outside S. -/
private theorem covered (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (ys : y ∉ S) (ha : a ∈ S) (conn : ¬ DSep G {y} {a} (S.erase a)) :
    a ∈ Front G U y ∨ ∃ x ∈ Front G U y, x ∉ S ∧ Touch G S U x a := by
  classical
  by_contra! hn
  let T := Front G U y
  let P (i) := i ∉ S ∧ (i ∉ U ∨ Active G S U T i)
  have front (i) (hi : i ∈ T) : P i ∨ i ∈ S := by
    by_cases h : i ∈ S
    · exact Or.inr h
    exact Or.inl ⟨h,Or.inr ⟨i,hi,h,block_self⟩⟩
  apply conn
  apply sep_coloring P
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    refine ⟨ys,or_iff_not_imp_left.mpr fun h => ?_⟩
    exact ⟨i,mem_inter.mpr ⟨not_not.mp h,mem_insert_self _ _⟩,ys,block_self⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => h.1 ha
  rw [union_assoc,singleton_union a,insert_erase ha,singleton_union]
  intro c hc
  by_cases cu : c ∈ U
  · have one (i) (e : i ∈ insert c (G c)) (ni : i ∉ S.erase a) :
        P i ↔ Active G S U T c := by
      have iu : i ∈ U := (insert_subset cu (cl c cu)) e
      constructor
      · intro p
        exact (active_family cu e p.1).mp (p.2.resolve_left (not_not.mpr iu))
      intro ac
      have ns : i ∉ S := by
        intro is
        have ia : i = a := by_contra fun h => ni (mem_erase.mpr ⟨h,is⟩)
        obtain ⟨x,hx,nx,l⟩ := ac
        exact hn.2 x hx nx ⟨c,l,ia ▸ e⟩
      exact ⟨ns,Or.inr ((active_family cu e ns).mpr ac)⟩
    exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm
  have cv : c ∈ ancestors G (insert y U) := by
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨j,insert_subset_insert _ su hj,p⟩
  have one (i) (e : i ∈ insert c (G c)) (ni : i ∉ S.erase a) : P i := by
    by_cases iu : i ∈ U
    case neg => exact ⟨fun h => iu (su h),Or.inl iu⟩
    have it : i ∈ T := mem_inter.mpr ⟨iu,mem_insert_of_mem (mem_biUnion.mpr
      ⟨c,mem_sdiff.mpr ⟨cv,cu⟩,(mem_insert.mp e).resolve_left (ne_of_mem_of_not_mem iu cu)⟩)⟩
    exact (front i it).resolve_right fun h => ni (mem_erase.mpr
      ⟨fun eq => hn.1 (eq ▸ it),h⟩)
  exact fun i hi ni j hj nj => iff_of_true (one i hi ni) (one j hj nj)

private def Covers (G : Graph (Fin n)) (S U X A : Finset (Fin n)) :=
  ∀ a ∈ A, a ∈ X ∨ ∃ x ∈ X, x ∉ S ∧ Touch G S U x a

private theorem cover_side (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (ys : y ∉ S) (sa : A ⊆ S)
    (conn : ∀ a ∈ A, ¬ DSep G {y} {a} (S.erase a)) :
    Covers G S U (Side G S U (Front G U y) A) A := by
  intro a ha
  rcases covered su cl ys (sa ha) (conn a ha) with h|⟨i,hi,ni,e⟩
  · exact Or.inl (side_mem.mpr ⟨h,Or.inl ha⟩)
  exact Or.inr ⟨i,side_mem.mpr ⟨hi,Or.inr ⟨ni,a,ha,e⟩⟩,ni,e⟩

private theorem sink_side (hs : S = A ∪ B) (su : S ⊆ U)
    (cl : ∀ i ∈ U, G i ⊆ U) (ab : Disjoint A B)
    (cov : Covers G S U X A) (xu : X ⊆ U)
    (mono : ∀ x ∈ X, x ∉ S → ∀ b ∈ B, ¬ Touch G S U x b)
    (ha : a ∈ A) (sink : ∀ c ∈ U, a ∉ G c)
    (link : ¬ DSep G B {a} (A \ {a})) : a ∈ X := by
  rcases cov a ha with h|⟨x,hx,nx,c,l,e⟩
  · exact h
  exfalso
  apply link
  apply DSep.symm
  have cu := block_in (xu hx) cl l
  have ac := (mem_insert.mp e).resolve_right (sink c cu)
  subst c
  let P (i) := i ∉ B ∧ Active G S U X i
  apply sep_coloring P
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨disjoint_left.mp ab ha,x,hx,nx,l⟩
  · exact fun i hi h => h.1 hi
  have eq : {a} ∪ B ∪ (A \ {a}) = S := by
    rw [hs]
    ext i
    by_cases h : i = a <;> simp [h,ha]
    tauto
  rw [eq]
  intro d hd
  have du := anc_subset cl su hd
  have one (i) (e : i ∈ insert d (G d)) (ni : i ∉ (A \ {a})) :
      P i ↔ Active G S U X d := by
    have aux (nb : i ∉ B) : Active G S U X i ↔ Active G S U X d := by
      by_cases ns : i ∈ S
      · have ia : i = a := by
          by_contra ne
          simp only [hs,mem_union] at ns
          simp only [mem_sdiff,mem_singleton] at ni
          tauto
        have id := (mem_insert.mp e).resolve_right (by rw [ia]; exact sink d du)
        rw [id]
      exact active_family du e ns
    constructor
    · exact fun p => (aux p.1).mp p.2
    intro ad
    have nb : i ∉ B := by
      obtain ⟨j,hj,nj,lj⟩ := ad
      exact fun ib => mono j hj nj i ib ⟨d,lj,e⟩
    exact ⟨nb,(aux nb).mpr ad⟩
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

private theorem transport_color {P : Fin n → Prop} (pt : t ∉ A) (xs : X ⊆ U)
    (cl : ∀ i ∈ U, G i ⊆ U) (cov : Covers G S U X A) (ts : t ∈ S)
    (step : ∀ c ∈ U, ∀ i ∈ insert c (G c), i ≠ t →
      ∀ j ∈ insert c (G c), j ≠ t → (P i ↔ P j))
    (onX : ∀ i ∈ X, P i) : ∀ i ∈ A, P i := by
  intro i hi
  rcases cov i hi with h|⟨x,hx,nx,c,l,e⟩
  · exact onX _ h
  let Q (c) := ∀ j ∈ insert c (G c), j ≠ t → P j
  have gen (c) (hc : c ∈ U) (i) (e : i ∈ insert c (G c)) (ne : i ≠ t)
      (pi : P i) : Q c := fun j hj nj => (step _ hc _ e ne _ hj nj).mp pi
  have qx : Q x := gen _ (xs hx) x (mem_insert_self _ _) (ne_of_mem_of_not_mem ts nx).symm (onX _ hx)
  have qc : Q c := by
    apply l Q qx
    intro d hd j ej nj
    have jt := (ne_of_mem_of_not_mem ts nj).symm
    exact ⟨fun q => gen _ hd _ (mem_insert_of_mem ej) jt (q _ (mem_insert_self _ _) jt),
      fun q => gen _ (cl _ hd ej) _ (mem_insert_self _ _) jt (q _ (mem_insert_of_mem ej) jt)⟩
  exact qc i e (ne_of_mem_of_not_mem hi pt)

private theorem smaller_sep {W : Finset (Fin n)} (h : DSep G X Z S)
    (ux : U ⊆ X) (wz : W ⊆ Z) (uw : Disjoint U W) :
    DSep G U W S := by
  obtain ⟨P,px,pz,e⟩ := moral_region _ h
  have ss : ancestors G (U ∪ W ∪ S) ⊆ ancestors G (X ∪ Z ∪ S) :=
    anc_subset (fun _ h => paClosed _ _ h)
      ((union_subset_union (union_subset_union ux wz) Subset.rfl).trans (ancSelf _ _))
  apply sep_coloring (fun i => if i ∈ S then i ∈ U else P i)
  · intro i hi
    split
    · exact hi
    · exact px _ (ux hi) (by assumption)
  · intro i hi
    split
    · exact disjoint_right.mp uw hi
    · exact pz _ (wz hi) (by assumption)
  intro c hc i hi ni j hj nj
  simp only [ni,nj,ite_false]
  exact ⟨e _ (ss hc) _ hi ni _ hj nj,e _ (ss hc) _ hj nj _ hi ni⟩

theorem action_sink (M : Net G) (sink : ∀ i, t ∉ G i) (nt : t ∉ A) (x : State n) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  rw [marg_free _ nt,marg_free M.joint nt]
  refine sum_congr rfl fun w _ => ?_
  let q := ∏ i ∈ univ.erase t, M.cpt i w (w i)
  have e (b : Fin 2) (i) : M.cpt i (Function.update w t b) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (sink i)) _ _
  have p (b : Fin 2) : (∏ i ∈ univ.erase t, M.cpt i (Function.update w t b)
      (Function.update w t b i)) = q :=
    prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
  have z (b : Fin 2) : M.joint (Function.update w t b) = M.cpt t w b * q := by
    rw [decomp M t,e,p,Function.update_self]
  simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_self,← erase_eq,p,z,
    ← sum_mul,M.norm,one_mul]
  simp

private theorem ev_zero (P : State n → ℝ) (x z : State n)
    (h : ¬ ∀ i ∈ X, i ∈ S → z i = x i) : marg (event X x P) S z = 0 := by
  rw [marg_eq_agree]
  apply sum_eq_zero
  intro w hw
  exact ite_eq_right fun h' => h fun i hi si =>
    (mem_agree.mp hw i si).symm.trans (mem_agree.mp h' i hi)

private theorem ev_product (hG : Acyclic G) (M : Net G) (x z : State n)
    (hS : S = A ∪ B) (ab : Disjoint X B) (ba : Disjoint Z A)
    (sx : DSep G X (B ∪ Z) (A)) (sz : DSep G Z A (B)) :
    marg (event (X ∪ Z) x M.joint) S z / marg M.joint S z =
      marg (event X x M.joint) (A) z / marg M.joint (A) z *
      (marg (event Z x M.joint) (B) z / marg M.joint (B) z) := by
  by_cases ha : ∀ i ∈ X, i ∈ A → z i = x i
  case neg =>
    rw [ev_zero M.joint x z ha,ev_zero (X := X ∪ Z) (S := S) M.joint x z
      (fun h => ha fun i hi m => h i (mem_union_left _ hi) (by
        rw [hS]; simp only [mem_union] at *; tauto)),zero_div,zero_div,zero_mul]
  by_cases hb : ∀ i ∈ Z, i ∈ B → z i = x i
  case neg =>
    rw [ev_zero M.joint x z hb,ev_zero (X := X ∪ Z) (S := S) M.joint x z
      (fun h => hb fun i hi m => h i (mem_union_right _ hi) (by
        rw [hS]; simp only [mem_union] at *; tauto)),zero_div,zero_div,mul_zero]
  let u (i : Fin n) := if i ∈ X ∪ Z then x i else z i
  have eu (i) (hi : i ∈ X ∪ Z) : u i = x i := ite_eq_left hi
  have us (i) (hi : i ∈ S) : u i = z i := by
    unfold u; split
    next h =>
      symm
      rw [hS] at hi
      rcases mem_union.mp h with h|h
      · apply ha _ h
        have := disjoint_left.mp ab h
        simp only [mem_union] at hi ⊢; tauto
      apply hb _ h
      have := disjoint_left.mp ba h
      simp only [mem_union] at hi ⊢; tauto
    rfl
  have ez (E D : Finset (Fin n)) (he : E ⊆ X ∪ Z) (hd : D ⊆ S) :
      marg (event E x M.joint) D z / marg M.joint D z = cond M.joint E D u := by
    have du (i) (hi : i ∈ D) := (us _ (hd hi)).symm
    rw [marg_congr _ _ du, marg_congr M.joint _ du, ev_marg _ _ _ _ _ (fun i hi => eu i (he hi))]
    rfl
  rw [ez _ _ Subset.rfl Subset.rfl,
    ez _ _ subset_union_left (by rw [hS]; exact subset_union_left),
    ez _ _ subset_union_right (by rw [hS]; exact subset_union_right)]
  rw [← markov hG M sx u,← markov hG M sz u,
    show B ∪ Z ∪ A = Z ∪ S by rw [hS]; ext; simp; tauto,
    show A ∪ B = S by rw [hS]]
  simp only [cond,union_assoc]
  rw [div_mul_div_cancel₀ (massPos M _ _)]

-- Since the first side is separated from t given A, the ratio of
-- event mass to marginal mass on this side can use the external t.
private theorem ev_first (hg : Acyclic G) (M : Net G) (x z : State n)
    (ta : t ∉ A) (tx : t ∉ X) (sx : DSep G X {t} A) :
    marg (event X x M.joint) A z / marg M.joint A z =
      wt (event X x M.joint) A t x z / wt M.joint A t x z := by
  let w := Function.update z t (x t)
  have wa (i) (hi : i ∈ A) : w i = z i := Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _
  unfold wt
  by_cases h : ∀ i ∈ X, i ∈ A → z i = x i
  case neg =>
    rw [ev_zero _ _ _ h,ev_zero (X := X) (S := insert t A) M.joint x w
      (fun e => h fun i hi ha => (wa _ ha).symm.trans (e _ hi (mem_insert_of_mem ha))),
      zero_div,zero_div]
  let u (i : Fin n) := if i ∈ X then x i else w i
  have ux (i) (hi : i ∈ X) : u i = x i := ite_eq_left hi
  have uw (i) (hi : i ∈ insert t A) : w i = u i := by
    unfold u
    split
    · next e =>
      have ia := (mem_insert.mp hi).resolve_left (ne_of_mem_of_not_mem e tx)
      exact (wa _ ia).trans (h _ e ia)
    rfl
  have zu (i) (hi : i ∈ A) : z i = u i := (wa _ hi).symm.trans (uw _ (mem_insert_of_mem hi))
  rw [marg_congr _ _ zu,marg_congr M.joint _ zu,marg_congr _ _ uw,marg_congr M.joint _ uw,
    ev_marg _ _ _ _ _ ux,ev_marg _ _ _ _ _ ux]
  simpa only [cond,singleton_union] using (markov hg M sx u).symm

private theorem boundary_eq (hg : Acyclic G) (good : Good G t A B U)
    (ta : t ∉ A) (tb : t ∈ B) (ab : Disjoint A B)
    (xs : X ⊆ U) (zs : Z ⊆ U) (zt : t ∉ Z)
    (xb : Disjoint X B) (za : Disjoint Z A)
    (sx : DSep G X (B ∪ Z) A) (sz : DSep G Z A B)
    (M : Net (under G {t})) (x : State n) :
    marg M.joint (X ∪ {t}) x * marg M.joint Z x =
      marg M.joint {t} x * marg M.joint (X ∪ Z) x := by
  let N := M.lift (FD.underSub _ _)
  have tx := disjoint_right.mp xb tb
  have st : DSep G X {t} A := smaller_sep sx Subset.rfl
    (singleton_subset_iff.mpr (mem_union_left _ tb)) (by simp [tx])
  have h := good N x (X ∪ Z) (union_subset xs zs)
  have q : avg N t A B x (event (X ∪ Z) x N.joint) =
      marg N.joint (X ∪ {t}) x * marg N.joint Z x := by
    have prod := sumProd (event X x N.joint) (event Z x N.joint) ta ab x
    rw [ev_marg _ _ _ _ _ (fun _ _ => rfl),ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty] at prod
    rw [← prod]
    refine sum_congr rfl fun z _ => ?_
    rw [ev_product hg N x z rfl xb za sx sz,ev_first hg N x z ta tx st,mul_mul_mul_comm,
      mul_div_cancel₀ _ (show wt N.joint A t x z ≠ 0 from massPos N _ _),
      mul_div_cancel₀ _ (massPos N _ _)]
  rw [q] at h
  exact h.trans (congrArg (marg M.joint {t} x * ·)
    (action_sink M (by simp [under]) (by simp [tx,zt]) x))

-- Taking Z empty in boundary_eq first gives independence from t.
-- Keeping one variable on each side then gives the remaining pairs.
private theorem independent (hg : Acyclic G) (good : Good G t A B U)
    (ta : t ∉ A) (tb : t ∈ B) (ab : Disjoint A B)
    (xs : X ⊆ U) (zs : Z ⊆ U) (zt : t ∉ Z)
    (xb : Disjoint X B) (za : Disjoint Z A) (xz : Disjoint X Z)
    (sx : DSep G X (B ∪ Z) A) (sz : DSep G Z A B) :
    DSep (under G {t}) X (insert t Z) ∅ := by
  have ac := acyclic_subgraph hg (FD.underSub G {t})
  apply complete ac
  intro i hi j hj M
  let x := nil (Fin n)
  have iu := singleton_subset_iff.mpr hi
  have iz := xb.mono_left iu
  have q (W : Finset (Fin n)) (hw : W ⊆ Z) :
      marg M.joint ({i} ∪ {t}) x * marg M.joint W x =
        marg M.joint {t} x * marg M.joint ({i} ∪ W) x :=
    boundary_eq hg good ta tb ab (iu.trans xs) (hw.trans zs) (fun h => zt (hw h)) iz
      (za.mono_left hw)
      (smaller_sep sx iu (union_subset_union Subset.rfl hw)
        (disjoint_union_right.mpr ⟨iz,xz.mono iu hw⟩))
      (smaller_sep sz hw Subset.rfl (za.mono_left hw)) M x
  have it := q ∅ (empty_subset _)
  rw [FD.total ac,mul_one,union_empty] at it
  rw [cross,insert_empty_eq,insert_empty_eq,sub_eq_zero]
  change marg M.joint (insert i {j}) x * marg M.joint ∅ x =
    marg M.joint {i} x * marg M.joint {j} x
  rw [FD.total ac,mul_one,← singleton_union]
  rcases mem_insert.mp hj with rfl|hj
  · rw [it,mul_comm]
  have p := q {j} (singleton_subset_iff.mpr hj)
  rw [it,mul_assoc] at p
  exact (mul_left_cancel₀ (massPos M _ _) p).symm

-- Here B again denotes just the original role. Each remaining variable
-- fails both tests used in the removal induction.
def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ a ∈ A, ¬ DSep G (insert t B) {a} (A \ {a}) ∧
    ¬ DSep G {y} {a} (insert t ((A \ {a}) ∪ B))) ∧
  (∀ b ∈ B, ¬ DSep G A {b} (insert t (B \ {b})) ∧
    ¬ DSep G {y} {b} (insert t (A ∪ (B \ {b}))))

/-- Color the boundary according to which summed set is touched.
Every ancestral sink other than t must be on its own side of the
boundary, since otherwise its separation from the other side would
permit removal. This lets the boundary separation color all families. -/
private theorem reduced_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hs : S = insert t (A ∪ B)) (hu : U = ancestors G S) (ys : y ∉ S)
    (good : Good G t A (insert t B) {y}) (red : Reduced G t y A B) :
    DSep (under G {t}) A (insert t B) ∅ := by
  classical
  have su : S ⊆ U := by rw [hu]; exact ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := by
    rw [hu]; exact fun _ hi _ hj => paClosed _ _ hi hj
  have ts : t ∈ S := by simp [hs]
  have sa : A ⊆ S := by rw [hs]; exact subset_union_left.trans (subset_insert _ _)
  have sb : B ⊆ S := by rw [hs]; exact subset_union_right.trans (subset_insert _ _)
  have hs' : S = insert t (B ∪ A) := by rw [hs,union_comm]
  let T := Front G U y
  let X := Side G S U T A
  let Z := Side G S U T B
  have tu : T ⊆ U := inter_subset_left
  have xu : X ⊆ U := fun _ h => tu (side_mem.mp h).1
  have zu : Z ⊆ U := fun _ h => tu (side_mem.mp h).1

  have hs0 : S = A ∪ insert t B := by rw [hs,union_insert]
  have ab0 : Disjoint A (insert t B) := disjoint_insert_right.mpr ⟨ta,ab⟩
  obtain ⟨H,hgood,sub,eh⟩ := good_front hG good (by rw [← hs0,insert_eq_of_mem ts]; exact su) cl
  have mono (x) (hx : x ∈ T) (nx : x ∉ S) :=
    mono_block hG ta (mem_insert_self t B) ab0 hs0 hu hgood eh hx (tu hx) nx
  have mx (x) (hx : x ∈ X) (nx : x ∉ S) (b) (hb : b ∈ insert t B) (h : Touch G S U x b) : False :=
    mono x (side_mem.mp hx).1 nx (((side_mem.mp hx).2.resolve_left fun e => nx (sa e)).2) ⟨b,hb,h⟩
  have mono' (x) (hx : x ∈ T) (nx : x ∉ S)
      (hb : ∃ b ∈ B, Touch G S U x b) (ha : ∃ a ∈ A, Touch G S U x a) : False := by
    obtain ⟨b,h,e⟩ := hb
    exact mono x hx nx ha ⟨b,mem_insert_of_mem h,e⟩
  have mz (x) (hx : x ∈ Z) (nx : x ∉ S) (a) (ha : a ∈ A) (h : Touch G S U x a) : False :=
    mono' x (side_mem.mp hx).1 nx (((side_mem.mp hx).2.resolve_left fun e => nx (sb e)).2) ⟨a,ha,h⟩
  obtain ⟨xt,xb⟩ := side_not (G := G) (U := U) (T := T) hs ta ab
  obtain ⟨zt,za⟩ := side_not (G := G) (U := U) (T := T) hs' tb ab.symm
  have xz : Disjoint X Z := by
    refine disjoint_left.mpr fun i hi hz => ?_
    rcases (side_mem.mp hz).2 with h|⟨ns,b,hb,e⟩
    · exact disjoint_left.mp xb hi h
    exact mx i hi ns b (mem_insert_of_mem hb) e

  have sz0 : Z ⊆ Side G S U T (insert t B) := by
    intro i hi
    obtain ⟨it,h|⟨ns,b,hb,e⟩⟩ := side_mem.mp hi
    · exact side_mem.mpr ⟨it,.inl (mem_insert_of_mem h)⟩
    exact side_mem.mpr ⟨it,.inr ⟨ns,b,mem_insert_of_mem hb,e⟩⟩
  have sx := separates_full hs0 su cl eh ab0 tu mono sz0
  have sz : DSep H Z A (insert t B) := by
    have e := separates_full (by rw [hs0,union_comm] : S = insert t B ∪ A)
      su cl eh ab0.symm tu (fun x h n b a => mono x h n a b) (empty_subset _)
    rw [union_empty] at e
    exact smaller_sep e sz0 Subset.rfl za
  obtain ⟨r,hr⟩ := hG
  let K := under H {t}
  have indep : DSep K X (insert t Z) ∅ := independent
    ⟨r,fun i j h => hr i j (sub _ h)⟩ hgood ta (mem_insert_self _ _) ab0
      (fun _ h => (side_mem.mp h).1) (fun _ h => (side_mem.mp h).1) zt
        (disjoint_insert_right.mpr ⟨xt,xb⟩) za xz sx sz
  have ca : Covers G S U X A := by
    apply cover_side su cl ys sa
    intro a ha
    have e : S.erase a = insert t ((A \ {a}) ∪ B) := by
      rw [hs]
      have at' := ne_of_mem_of_not_mem ha ta
      have nb := disjoint_left.mp ab ha
      ext i
      by_cases h : i = a <;> simp [h,at',nb]
    rw [e]; exact (red.1 _ ha).2
  have cb : Covers G S U Z B := by
    apply cover_side su cl ys sb
    intro b hb
    have e : S.erase b = insert t (A ∪ (B \ {b})) := by
      rw [hs]
      have bt := ne_of_mem_of_not_mem hb tb
      have na := disjoint_right.mp ab hb
      ext i
      by_cases h : i = b <;> simp [h,bt,na]
    rw [e]; exact (red.2 _ hb).2

  have cb0 : Covers G S U (insert t Z) (insert t B) := by
    intro b hb
    rcases mem_insert.mp hb with rfl|h
    · exact .inl (mem_insert_self _ _)
    rcases cb _ h with h|⟨i,hi,ni,e⟩
    · exact .inl (mem_insert_of_mem h)
    exact .inr ⟨i,mem_insert_of_mem hi,ni,e⟩
  let V := ancestors K (X ∪ insert t Z ∪ ∅)
  have tv : t ∈ V := ancSelf _ _ (by simp)
  have uv : U ⊆ V := by
    by_contra no
    obtain ⟨i,hi,ni⟩ := not_subset.mp no
    obtain ⟨a,ha,m⟩ := (U \ V).exists_max_image r ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩
    obtain ⟨au,na⟩ := mem_sdiff.mp ha

    have at' : a ≠ t := ne_of_mem_of_not_mem tv na |>.symm
    have sink (c) (cu : c ∈ U) (e : a ∈ G c) : False := by
      have nv : c ∉ V := fun h => na (paClosed K _ h
        (mem_sdiff.mpr ⟨by rw [eh c cu];exact e,by simp [at']⟩))
      exact (not_lt_of_ge (m c (mem_sdiff.mpr ⟨cu,nv⟩))) (hr _ _ e)
    have as : a ∈ S := by
      rw [hu] at au
      obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp au
      rcases p.cases_head with rfl | ⟨k,e,q⟩
      · exact hj
      exact (sink k (by rw [hu]; exact anc_iff_reaches.mpr ⟨j,hj,q⟩) e).elim
    apply na
    apply ancSelf
    rw [hs] at as
    rcases mem_insert.mp as with h|h
    · simp [h]
    apply mem_union_left
    rcases mem_union.mp h with h|h

    · exact mem_union_left _ (sink_side hs0 su cl ab0 ca xu mx h sink (red.1 _ h).1)
    apply mem_union_right
    apply sink_side (by rw [hs0,union_comm] : S = insert t B ∪ A) su cl ab0.symm cb0
      (insert_subset (su ts) zu) _ (mem_insert_of_mem h) sink
    · rw [← erase_eq,erase_insert_of_ne at'.symm,erase_eq]
      exact (red.2 _ h).1
    intro x hx nx
    exact mz x ((mem_insert.mp hx).resolve_left (fun e => nx (e.symm ▸ ts))) nx
  obtain ⟨P,px,pz,step⟩ := moral_region K indep
  have color0 (c) (hc : c ∈ U) (i) (hi : i ∈ insert c (under G {t} c))
      (j) (hj : j ∈ insert c (under G {t} c)) : P i ↔ P j := by
    have e : under G {t} c = K c := by simp only [K,under,eh _ hc]
    rw [e] at hi hj
    exact ⟨step _ (uv hc) _ hi (notMem_empty _) _ hj (notMem_empty _),
      step _ (uv hc) _ hj (notMem_empty _) _ hi (notMem_empty _)⟩
  have color (c) (hc : c ∈ U) (i) (hi : i ∈ insert c (G c)) (it : i ≠ t)
      (j) (hj : j ∈ insert c (G c)) (jt : j ≠ t) : P i ↔ P j :=
    color0 c hc i (by simpa [under,it] using hi) j (by simpa [under,jt] using hj)
  apply sep_coloring P
  · exact transport_color ta xu cl ca ts color (fun i h => px i h (notMem_empty _))
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact pz _ (mem_insert_self _ _) (notMem_empty _)
    exact transport_color tb zu cl cb ts (fun c h i hi ni j hj nj =>
      not_congr (color c h i hi ni j hj nj)) (fun i h => pz i (mem_insert_of_mem h)
      (notMem_empty _)) i hi
  rw [union_empty,← hs0]
  have ss : ancestors (under G {t}) S ⊆ U :=
    anc_subset (fun i hi => (FD.underSub G {t} i).trans (cl _ hi)) su
  exact fun c h i hi _ j hj _ => color0 c (ss h) i hi j hj

-- Single-coordinate elimination under the two removal tests needed here.
theorem eliminate (hg : Acyclic G) (M : Net G) (vs : v ∉ S) (vy : v ≠ y)
    (z w : State n) (U : Finset (Fin n)) (vu : v ∉ U)
    (h : (∀ b : Fin 2, cond M.joint {v} U (Function.update w v b) =
          cond M.joint {v} S (Function.update z v b)) ∨ DSep G {y} {v} S) :
    (∑ b : Fin 2, cond M.joint {v} U (Function.update w v b) *
      cond M.joint {y} (insert v S) (Function.update z v b)) =
      cond M.joint {y} S z := by
  rcases h with h|h
  · simp only [h]
    exact (cond_total M.joint vs vy.symm z (fun _ => FD.pos M _ _)).symm
  have e (a) : cond M.joint {y} (insert v S) a = cond M.joint {y} S a := by
    simpa only [singleton_union] using markov hg M h a
  simp only [e,condEq _ (show v ∉ ({y} : Finset _) ∪ S by simp [vy,vs]),← sum_mul,
    sum_cond_one M.joint vu w (FD.pos M _ _),one_mul]

theorem jointAdd (M : Net G) (vs : v ∉ S) (z : State n) (b : Fin 2) :
    marg M.joint (insert v S) (Function.update z v b) =
      marg M.joint S z * cond M.joint {v} S (Function.update z v b) := by
  have e : marg M.joint S (Function.update z v b) = marg M.joint S z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi vs) _ _
  rw [cond,singleton_union,e,mul_div_cancel₀ _ (massPos M _ _)]

theorem delA (hg : Acyclic G) (va : v ∉ A) (vb : v ∉ B) (vt : v ≠ t) (vy : v ≠ y)
    (ta : t ∉ A) (tb : t ∈ B)
    (h : DSep G B {v} A ∨ DSep G {y} {v} (A ∪ B))
    (hv : ValidB G t y (insert v A) B) : ValidB G t y A B := by
  intro M x
  have vs : v ∉ A ∪ B := by simp [va,vb]
  have vu : v ∉ insert t A := by simp [vt,va]
  rw [← hv M x,score,score,insert_union,sum_off_insert vs]
  refine sum_congr rfl fun z _ => ?_
  let w := Function.update z t (x t)
  have e (b : Fin 2) : wt M.joint (insert v A) t x (Function.update z v b) =
      wt M.joint A t x z * cond M.joint {v} (insert t A) (Function.update w v b) := by
    rw [wt,insert_comm t v,Function.update_comm vt,jointAdd M vu]; rfl
  have q (b : Fin 2) : marg M.joint B (Function.update z v b) = marg M.joint B z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi vb) _ _
  have d := eliminate hg M vs vy z w _ vu
  have p : (∀ b : Fin 2, cond M.joint {v} (insert t A) (Function.update w v b) =
          cond M.joint {v} (A ∪ B) (Function.update z v b)) ∨ DSep G {y} {v} (A ∪ B) := by
    refine h.imp_left fun s b => ?_
    have st := smaller_sep s.symm Subset.rfl (singleton_subset_iff.mpr tb)
      (show Disjoint {v} {t} by simp [vt])
    rw [← singleton_union,markov hg M st,union_comm A,markov hg M s.symm]
    unfold w
    rw [Function.update_comm vt.symm,condEq _ (by simp [ta,vt.symm])]
  have f (a b c d : ℝ) : a*b*c*d = a*c*(b*d) := by ring
  simp only [e,q,f (wt M.joint A t x z) _ (marg M.joint B z),← mul_sum,d p]

theorem delB (hg : Acyclic G) (va : v ∉ A) (vb : v ∉ B) (vy : v ≠ y)
    (h : DSep G A {v} B ∨ DSep G {y} {v} (A ∪ B))
    (hv : ValidB G t y A (insert v B)) : ValidB G t y A B := by
  intro M x
  have vs : v ∉ A ∪ B := by simp [va,vb]
  rw [← hv M x,score,score,union_insert,sum_off_insert vs]
  refine sum_congr rfl fun z _ => ?_
  have d := eliminate hg M vs vy z z _ vb
    (h.imp_left fun s b => (markov hg M s.symm _).symm)
  simp only [wt_const _ _ _ _ va,jointAdd M vb,← mul_assoc (wt M.joint A t x z)
    (marg M.joint B z),mul_assoc (wt M.joint A t x z * marg M.joint B z),← mul_sum,d]

private theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]

private theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    (remove R i v 2).card + (remove R i v 3).card < (R 2).card + (R 3).card := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change (Function.update R 2 (R 2 \ {v}) 2).card +
      (Function.update R 2 (R 2 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_right (card_erase_lt_of_mem hv) _
  · change v ∈ R 3 at hv
    change (Function.update R 3 (R 3 \ {v}) 2).card +
      (Function.update R 3 (R 3 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hv) _

private theorem dropA_rule (hr : Binding R t y) (v : Fin n) (hv : v ∈ R 2)
    (hd : DSep G (insert t (R 3)) {v} (R 2 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3))) :
    (D 0).HoldsSets G (isolateRole R 0 v) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _

  simp only [D, Matrix.cons_val_zero, Crit.HoldsSets]
  simp [Mut.graphSets,roleUnion,h0,h1,h2,h3,h4]
  rcases hd with h|h
  · right
    exact ⟨smaller_sep h (singleton_subset_iff.mpr (mem_insert_self t _)) Subset.rfl
      (by simp [(ne_of_mem_of_not_mem hv (apart hr).2.1).symm]),h⟩
  exact .inl h

private theorem dropB_rule (hr : Binding R t y) (v : Fin n)
    (hd : DSep G (R 2) {v} (insert t (R 3 \ {v})) ∨ DSep G {y} {v} (insert t (R 2 ∪ (R 3 \ {v})))) :
    (D 1).HoldsSets G (isolateRole R 1 v) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _

  simp [D,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,h1,h2,h3,h4]
  exact hd.imp_right Or.inl

-- With no remaining B variables this is the usual front-door functional.
private theorem toFD (hg : Acyclic G) (ta : t ∉ A) (hv : ValidB G t y A {t}) :
    FD.Good G t y A := by
  intro M x
  apply mul_left_cancel₀ (massPos M {t} x)
  rw [← hv M x,score,union_comm A,singleton_union,sum_off_insert ta,FD.score,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have h : z t = x t := FD.memOff.mp hz t ta
  have mt : marg M.joint {t} x = marg M.joint {t} z := marg_congr _ _ (by simp [h])
  rw [mt,← mul_assoc,cond,union_comm A,singleton_union,
    mul_div_cancel₀ _ (massPos M _ _),mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [FD.margT hg,wt,Function.update_idem,← h,Function.update_eq_self,mul_assoc]

private theorem reduced_case (hg : Acyclic G) (hr : Binding R t y)
    (hv : ValidB G t y (R 2) (insert t (R 3))) (red : Reduced G t y (R 2) (R 3)) :
    H n G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ys : y ∉ insert t (R 2 ∪ R 3) := by simp [ty.symm,ya,yb]
  have g := good_start hg ta (disjoint_insert_right.mpr ⟨ta,ab⟩)
    (by rw [union_insert]; exact ys) hv
  have sep := reduced_sep hg ta tb ab rfl rfl ys g red
  have empty : R 3 = ∅ := by
    apply eq_empty_of_forall_notMem
    intro b hb
    apply (red.2 _ hb).1
    apply uncutCond (mem_insert_self t _)
    have p := sepMove sep (mem_insert_of_mem hb)
    rw [union_empty,erase_insert_of_ne (ne_of_mem_of_not_mem hb tb).symm,erase_eq] at p
    exact p
  rw [empty,insert_empty_eq] at sep hv
  have hfd := toFD hg ta hv
  have barsep : DSep (bar G {t}) {t} {y} (R 2) := by
    let J := under (bar G {t}) (R 2)
    have hs : J.Sub G := fun i => (FD.underSub _ _ i).trans (FD.barSub _ _ i)
    have sink : FD.Sinks J (R 2) := fun _ hi _ e => (mem_sdiff.mp e).2 hi
    exact FD.restore (R 2) Subset.rfl (FD.rootSep (acyclic_subgraph hg hs) (by simp [under,bar])
      ty ta ya sink (FD.subGood hs hfd))
  have w : W_1.HoldsSets G R := by
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,empty] using
      sepEmpty G (R 2) {t}
  have c : C_1.HoldsSets G R := by
    simp only [C_1,Crit.HoldsSets]
    right; right; right; left
    simpa [Mut.graphSets,roleUnion,hr.treatment,hr.outcome,empty] using
      And.intro sep.symm (And.intro (sepEmpty G (R 2) {t}) barsep)
  apply GraphCond.Pruned.base
  right
  refine ⟨w,?_⟩
  rw [regroup_id]
  apply GraphCond.Pruned.base
  exact .inl c

theorem reduce_necessary (hg : Acyclic G) (hr : Binding R t y)
    (hv : ValidB G t y (R 2) (insert t (R 3))) : H n G R := by
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
    by_cases ha : ∃ v ∈ R 2, DSep G (insert t (R 3)) {v} (R 2 \ {v}) ∨
        DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3))
    · obtain ⟨v,hin,hd⟩ := ha
      apply GraphCond.Pruned.step R 0 v hin (dropA_rule hr v hin hd)
      refine ih _ ((size_remove 0 v hin).trans_eq hm) (removed hr 0 v) ?_ rfl
      change ValidB G t y (Function.update R 2 (R 2 \ {v}) 2)
        (insert t (Function.update R 2 (R 2 \ {v}) 3))
      rw [Function.update_self,Function.update_of_ne (by decide)]
      have vt := ne_of_mem_of_not_mem hin ta
      apply delA hg (by simp : v ∉ R 2 \ {v}) (by simp [vt,disjoint_left.mp ab hin])
        vt (ne_of_mem_of_not_mem hin ya) (by simp [ta]) (mem_insert_self _ _)
      · rwa [union_insert]
      rwa [← erase_eq,insert_erase hin]
    by_cases hb : ∃ v ∈ R 3, DSep G (R 2) {v} (insert t (R 3 \ {v})) ∨
        DSep G {y} {v} (insert t (R 2 ∪ (R 3 \ {v})))
    · obtain ⟨v,hin,hd⟩ := hb
      apply GraphCond.Pruned.step R 1 v hin (dropB_rule hr v hd)
      refine ih _ ((size_remove 1 v hin).trans_eq hm) (removed hr 1 v) ?_ rfl
      change ValidB G t y (Function.update R 3 (R 3 \ {v}) 2)
        (insert t (Function.update R 3 (R 3 \ {v}) 3))
      rw [Function.update_self,Function.update_of_ne (by decide)]
      have vt := ne_of_mem_of_not_mem hin tb
      apply delB hg (disjoint_right.mp ab hin) (by simp [vt] : v ∉ insert t (R 3 \ {v}))
        (ne_of_mem_of_not_mem hin yb)
      · rwa [union_insert]
      rwa [insert_comm,← erase_eq,insert_erase hin]
    exact reduced_case hg hr hv ⟨fun v h => not_or.mp (fun d => ha ⟨v,h,d⟩),
      fun v h => not_or.mp (fun d => hb ⟨v,h,d⟩)⟩

theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  exact reduce_necessary hg hr (start hg hr hv)

end

end IdTheory.Discovered.Shape40

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape40.F IdTheory.Discovered.Shape40.H :=
  IdTheory.Discovered.Shape40.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape40.F IdTheory.Discovered.Shape40.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape40.necessary

#print axioms IdTheory.Discovered.Shape40.necessary
