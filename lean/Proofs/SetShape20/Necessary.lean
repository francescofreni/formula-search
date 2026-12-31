import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape20

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_1 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.or (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.dsep ⟨[0], []⟩ [0] [1] [2]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); ((({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.via 0 W_1 ![[0], [1], [2], [3, 4]] (C_1.pruned D_1))) D
/-
Proof outline. Remove one variable at a time using the Markov property.
On a binding where no removal applies, the witnesses in Boundary show
that T cannot cause any member of B, and that T and A are separated
given B after cutting the edges out of T.

Cutting the edges into T gives a front-door formula with A ∪ B as the
summed set. The binary tests in FD give the separation in this graph.
When T and B are dependent we also need a separation after cutting the
edges out of T. In that graph we can sum out A, and the binary tests
in Inverse give the result for B. Combining the two separations gives
the second disjunct of C. When T and B are independent the fifth
disjunct already applies.
-/
open IdTheory.SetTools

noncomputable section

set_option maxHeartbeats 200000
set_option maxRecDepth 4000

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

def inner (P : (∀ i, V i) → ℝ) (t y : ι) (Z : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ u, cond P {t} ∅ (Function.update x t u) *
    cond P {y} (insert t Z) (Function.update x t u)

def actual (P : (∀ i, V i) → ℝ) (t y : ι) (A B : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A (insert t B) z * (cond P B ∅ z * inner P t y (A ∪ B) z)

theorem inner_congr {P : (∀ i, V i) → ℝ} {t y : ι} {Z : Finset ι}
    {x w : ∀ i, V i} (h : ∀ i ∈ insert y Z, x i = w i) :
    inner P t y Z x = inner P t y Z w := by
  apply sum_congr rfl
  intro u _
  congr 1
  · apply cond_congr
    intro i hi
    have it : i = t := mem_singleton.mp (by simpa only [union_empty] using hi)
    subst i
    simp
  · apply cond_congr
    intro i hi
    by_cases e : i = t
    · subst i; simp
    · simp only [Function.update_of_ne e]
      exact h i (by simpa [e, union_comm, insert_comm] using hi)

-- Both alternatives in D for A remove one variable from the outer
-- conditional and the inner outcome conditional.
theorem dropA (hg : Acyclic G) (M : Model G V)
    {A B : Finset ι} {k t y : ι}
    (hk : k ∉ A ∪ B) (kt : k ≠ t) (ky : k ≠ y) (ht : t ∉ A ∪ B)
    (hd : DSep G {t} {k} (A ∪ B) ∨
      DSep G {y} {k} (insert t (A ∪ B))) (x : ∀ i, V i) :
    actual M.joint t y (insert k A) B x = actual M.joint t y A B x := by
  rw [actual, actual, insert_union, sum_off_insert hk]
  refine sum_congr rfl fun z _ => ?_
  have kb : k ∉ B := fun e => hk (mem_union_right _ e)
  have h₁ : k ∉ B ∪ ({t} : Finset ι) := by simp [kb,kt]
  have h₂ : k ∉ ({y} : Finset ι) ∪ insert t (A ∪ B) := by simp [hk,kt,ky]
  have h₃ : k ∉ ({t} : Finset ι) ∪ (∅ : Finset ι) := by simp [kt]
  have h₄ : k ∉ A ∪ insert t B := by simpa only [union_insert] using (show k ∉ insert t (A ∪ B) by simp [hk,kt])
  have h₅ : t ∉ ({k} : Finset ι) ∪ (A ∪ B) := by simp [kt.symm,ht]
  have chain (v : V k) :
      cond M.joint (insert k A) (insert t B) (Function.update z k v) =
        cond M.joint A (insert t B) z *
          cond M.joint {k} (insert t (A ∪ B)) (Function.update z k v) := by
    have e : A ∪ insert t B = insert t (A ∪ B) := union_insert t A B
    rw [← singleton_union, condChain M, e, condEq _ h₄]
  simp only [inner, mul_sum, condEq _ (show k ∉ B ∪ (∅ : Finset ι) by simp [kb])]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let w := Function.update z t u
  have e (v : V k) : Function.update (Function.update z k v) t u =
      Function.update w k v := Function.update_comm kt _ _ _
  simp only [e, condEq _ h₃, insert_comm t k]
  rcases hd with d | d
  · have drop (a : ∀ i, V i) :
        cond M.joint {k} (insert t (A ∪ B)) a =
          cond M.joint {k} (A ∪ B) a := by
      simpa only [singleton_union] using markov hg M d.symm a
    have ec (v : V k) :
        cond M.joint {k} (insert t (A ∪ B)) (Function.update z k v) =
          cond M.joint {k} (insert t (A ∪ B)) (Function.update w k v) := by
      rw [drop, drop]
      rw [← e, condEq _ h₅]
    have combineY (a : ∀ i, V i) :
        cond M.joint {k} (insert t (A ∪ B)) a *
          cond M.joint {y} (insert k (insert t (A ∪ B))) a =
            cond M.joint (insert k {y}) (insert t (A ∪ B)) a := by
      simpa only [singleton_union, pair_comm k y] using
        (condChain M {k} {y} (insert t (A ∪ B)) a).symm
    simp only [chain, ec, mul_assoc,
      mul_left_comm (cond M.joint {k} _ _) (cond M.joint B _ _),
      mul_left_comm (cond M.joint {k} _ _) (cond M.joint {t} ∅ _),
      combineY, ← mul_sum, sumCond M h₂]
    rfl
  · have ec (a : ∀ i, V i) :
        cond M.joint {y} (insert k (insert t (A ∪ B))) a =
          cond M.joint {y} (insert t (A ∪ B)) a := by
      simpa only [singleton_union] using markov hg M d a
    simp only [ec, condEq _ h₂, ← sum_mul, sumCond M h₄]
    rfl

theorem move_weight (hg : Acyclic G) (M : Model G V)
    {A B S : Finset ι} {t : ι} (h : DSep G {t} S B) (x : ∀ i, V i) :
    cond M.joint (A ∪ S) (insert t B) x * cond M.joint B ∅ x =
      cond M.joint A (insert t (B ∪ S)) x * cond M.joint (B ∪ S) ∅ x := by
  have hS : cond M.joint S (insert t B) x = cond M.joint S B x := by
    simpa only [singleton_union] using markov hg M h.symm x
  have e : S ∪ insert t B = insert t (B ∪ S) := by
    rw [union_insert, union_comm S B]
  rw [condChain M S A, hS, e, union_comm B S, condChain M B S ∅, union_empty]
  ring

-- This is the probability identity used by the via step, for any part S.
theorem regroup_value (hg : Acyclic G) (M : Model G V)
    {A B S : Finset ι} {t y : ι} (h : DSep G {t} S B) (x : ∀ i, V i) :
    actual M.joint t y (A ∪ S) B x = actual M.joint t y A (B ∪ S) x := by
  have e : (A ∪ S) ∪ B = A ∪ (B ∪ S) := by
    ext i; simp only [mem_union]; tauto
  unfold actual
  rw [e]
  apply sum_congr rfl
  intro z _
  rw [← mul_assoc, ← mul_assoc, move_weight hg M h]

theorem inner_drop (hg : Acyclic G) (M : Model G V)
    {Z : Finset ι} {k t y : ι} (hk : k ∉ Z) (kt : k ≠ t) (ky : k ≠ y)
    (d : DSep G {y} {k} (insert t Z)) (z : ∀ i, V i) (v : V k) :
    inner M.joint t y (insert k Z) (Function.update z k v) =
      inner M.joint t y Z z := by
  have he (a : ∀ i, V i) :
      cond M.joint {y} (insert k (insert t Z)) a =
        cond M.joint {y} (insert t Z) a := by
    simpa only [singleton_union] using markov hg M d a
  simp only [inner, insert_comm t k, he, Function.update_comm kt,
    condEq _ (show k ∉ ({t} : Finset ι) ∪ ∅ by simp [kt]),
    condEq _ (show k ∉ ({y} : Finset ι) ∪ insert t Z by simp [hk,kt,ky])]

theorem dropB_ignored (hg : Acyclic G) (M : Model G V)
    {A B : Finset ι} {k t y : ι}
    (hk : k ∉ A ∪ B) (kt : k ≠ t) (ky : k ≠ y)
    (dA : DSep G A {k} (insert t B))
    (dY : DSep G {y} {k} (insert t (A ∪ B))) (x : ∀ i, V i) :
    actual M.joint t y A (insert k B) x = actual M.joint t y A B x := by
  rw [actual, actual, union_insert, sum_off_insert hk]
  refine sum_congr rfl fun z _ => ?_
  have he (a : ∀ i, V i) :
      cond M.joint A (insert k (insert t B)) a = cond M.joint A (insert t B) a := by
    simpa only [singleton_union] using markov hg M dA a
  have h₁ : k ∉ A ∪ insert t B := by simp only [union_insert]; simp [hk,kt]
  have h₂ : k ∉ B ∪ (∅ : Finset ι) := by
    simpa using fun e => hk (mem_union_right A e)
  simp only [insert_comm t k, he, condEq _ h₁, inner_drop hg M hk kt ky dY,
    ← mul_sum, ← sum_mul, sumCond M h₂]

theorem dropB (hg : Acyclic G) (M : Model G V)
    {A B : Finset ι} {k t y : ι}
    (hk : k ∉ A ∪ B) (kt : k ≠ t) (ky : k ≠ y) (ht : t ∉ A ∪ B)
    (hd : (DSep G A {k} (insert t B) ∧ DSep G {y} {k} (insert t (A ∪ B))) ∨
      (DSep G {t} {k} (A ∪ B) ∧ DSep G {t} {k} B) ∨
      (DSep G {t} {k} B ∧ DSep G {y} {k} (insert t (A ∪ B))))
    (x : ∀ i, V i) :
    actual M.joint t y A (insert k B) x = actual M.joint t y A B x := by
  rcases hd with ⟨dA,dY⟩ | ⟨dAB,dB⟩ | ⟨dB,dY⟩
  · exact dropB_ignored hg M hk kt ky dA dY x
  · have hm := regroup_value hg M (A := A) (B := B) (y := y) dB x
    simp only [union_singleton] at hm
    rw [← hm]
    exact dropA hg M hk kt ky ht (Or.inl dAB) x
  · have hm := regroup_value hg M (A := A) (B := B) (y := y) dB x
    simp only [union_singleton] at hm
    rw [← hm]
    exact dropA hg M hk kt ky ht (Or.inr dY) x

theorem sumOff_invariant {t : ι} (S : Finset ι) (ht : t ∉ S)
    (f : (∀ i, V i) → ℝ)
    (hf : ∀ (z : ∀ i, V i) (u : V t), f (Function.update z t u) = f z) :
    ∀ (x : ∀ i, V i) (u : V t),
      (∑ z ∈ off S (Function.update x t u), f z) = ∑ z ∈ off S x, f z := by
  induction S using Finset.induction_on generalizing f with
  | empty => simpa only [off_empty,sum_singleton] using hf
  | @insert k S hk ih =>
    intro x u
    have kt : k ≠ t := by rintro rfl; exact ht (mem_insert_self _ _)
    rw [sum_off_insert hk,sum_off_insert hk]
    apply ih (fun h => ht (mem_insert_of_mem h))
    intro z v
    apply sum_congr rfl
    intro w _
    rw [Function.update_comm kt.symm]
    exact hf _ _

theorem actual_invariant (hg : Acyclic G) (M : Model G V)
    {A B : Finset ι} {t y : ι} (ht : t ∉ A ∪ B) (ty : t ≠ y)
    (h : DSep G A {t} B) (x : ∀ i, V i) (u : V t) :
    actual M.joint t y A B (Function.update x t u) = actual M.joint t y A B x := by
  have he (z : ∀ i, V i) : cond M.joint A (insert t B) z = cond M.joint A B z := by
    simpa only [singleton_union] using markov hg M h z
  simp only [actual,he]
  apply sumOff_invariant _ ht
  intro z v
  have tb : t ∉ B := fun e => ht (mem_union_right _ e)
  rw [condEq _ ht, condEq _ (show t ∉ B ∪ (∅ : Finset ι) by simp [tb])]
  congr 2
  apply inner_congr
  intro i hi
  exact Function.update_of_ne (by rintro rfl; simp [ty,ht] at hi) _ _

end Probability

section Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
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

variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem readF (hr : Binding R t y) (P : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    (F.bindSets R).eval P x = actual P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob]
  unfold actual
  refine sum_congr rfl fun z _ => ?_
  have eq (f : (∀ i, V i) → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  exact congrArg _ (congrArg _ (eq (fun w => cond P {t} ∅ w *
    cond P {y} (insert t (R 2 ∪ R 3)) w)))

theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
      DSep G {t} {v} ((R 2 \ {v}) ∪ R 3) ∨
        DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
  have h0 : isolateRole R 0 v 0 = {t} := (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
      (DSep G (R 2) {v} (insert t (R 3 \ {v})) ∧
        DSep G {y} {v} (insert t (R 2 ∪ (R 3 \ {v})))) ∨
      (DSep G {t} {v} (R 2 ∪ (R 3 \ {v})) ∧ DSep G {t} {v} (R 3 \ {v})) ∨
      (DSep G {t} {v} (R 3 \ {v}) ∧
        DSep G {y} {v} (insert t (R 2 ∪ (R 3 \ {v})))) := by
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem removal_preserves (hg : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := apart hr
  rw [readF hr,readF (removed hr i v)]
  rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i) with rfl | rfl
  · change v ∈ R 2 at hv
    have e := dropA hg M (A := R 2 \ {v}) (B := R 3)
      (by simp [disjoint_left.mp ab hv]) (ne_of_mem_of_not_mem hv ta)
      (ne_of_mem_of_not_mem hv ya) (by simp [ta,tb]) ((dropA_iff G hr v).mp hd) x
    rw [← erase_eq,insert_erase hv,erase_eq] at e
    simpa [remove] using e
  · change v ∈ R 3 at hv
    have e := dropB hg M (A := R 2) (B := R 3 \ {v})
      (by simp [disjoint_right.mp ab hv]) (ne_of_mem_of_not_mem hv tb)
      (ne_of_mem_of_not_mem hv yb) (by simp [ta,tb]) ((dropB_iff G hr v).mp hd) x
    rw [← erase_eq,insert_erase hv,erase_eq] at e
    simpa [remove] using e

theorem removeValid (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  intro card M x
  rw [← removal_preserves hg hr i v hin hd, hv card M x]

end Bindings

-- The only remaining graph-theoretic obligation is the case in which
-- no variable can be removed. This lemma performs the full induction
-- over the total size of the two sets, using only the proved identities.
theorem necessary_of_terminal
    (terminal : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y →
        (∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ →
          ¬ (D i).HoldsSets G (isolateRole R i v)) →
        (C.HoldsSets G R ∨
          GraphCond.via 0 W_1 ![[0],[1],[2],[3,4]] (C_1.pruned D_1) n G R)) :
    Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hd : ∃ (i : Fin 2) (v : Fin n),
      v ∈ R i.succ.succ ∧ (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := hd
      apply GraphCond.Pruned.step R i v hin hd
      have lt : ((remove R i v) 2).card + ((remove R i v) 3).card < m := by
        rcases ((show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i) with rfl | rfl
        · change v ∈ R 2 at hin
          have e := card_erase_lt_of_mem hin
          simpa [remove,← erase_eq,← hm] using Nat.add_lt_add_right e (R 3).card
        · change v ∈ R 3 at hin
          have e := card_erase_lt_of_mem hin
          simpa [remove,← erase_eq,← hm] using Nat.add_lt_add_left e (R 2).card
      exact ih _ lt (remove R i v) (removed hr i v)
        (removeValid hg hr hv i v hin hd) rfl
    · apply GraphCond.Pruned.base
      exact terminal n G hg R t y hr hv (fun i v hin hd' => hd ⟨i,v,hin,hd'⟩)

end

-- Binary front-door tests, copied from the accepted SetShape17 proof.
namespace FD

open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000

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

theorem flipLaw (M : Net G) (t : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (flipAt t (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (flipAt t z) (if i = t then u else flipBit u)
    local_ := by
      intro i z w e
      have h : M.cpt i (flipAt t z) = M.cpt i (flipAt t w) :=
        M.local_ _ _ _ fun j hj => by simp [flipAt,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (flipAt t z)
      by_cases e : i = t
      · simpa [e] using h
      rw [Fin.sum_univ_two] at h ⊢
      simpa [e,flipBit,add_comm] using h }
  refine ⟨N,fun S => ?_⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (flipEquiv t)
  intro z
  have eq : flipEquiv t z = flipAt t z := rfl
  rw [eq]
  have same (i) : flipAt t z i = flipAt t (nil _) i ↔ z i = 0 := by
    by_cases e : i = t
    · simp [e,flipAt,nil]
    simp only [flipAt,e,ite_false,nil]
    exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl

theorem differs (hg : Acyclic G) (ht : t ∉ Z) (hk : k ∈ Z)
    (h : ¬ DSep G {t} {k} (Z.erase k)) :
    ∃ M : Net G, cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _) := by
  by_contra! he
  have kt : k ≠ t := by rintro rfl; contradiction
  apply h
  apply distinguish hg ht hk (z := flipAt t (nil _)) (by simp [kt,flipAt,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := flipLaw M t
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ at e
  rw [hn,hn,hn] at e
  rw [he M,cond,e]
  exact marg_congr _ _ (by simp [flipAt,nil])

theorem genMarg (G : Graph (Fin n)) (Z : Finset (Fin n)) (t : Fin n) :
    Generic G (fun M => cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _)) := by
  apply genLaw _ (fun p => mass p ({t} ∪ Z) - mass p {t} * mass p Z)
  · intro M
    rw [cond, ne_eq,div_eq_iff (massPos M _ _),ne_eq,sub_eq_zero]
    rfl
  · exact fun M N => (massPoly M N _).sub ((massPoly M N _).mul (massPoly M N _))

theorem constantCond (hg : Acyclic G) (ht : t ∉ Z)
    (h : ∀ (M : Net G) (x : X n), cond M.joint {t} Z x = cond M.joint {t} ∅ x) :
    DSep G {t} Z ∅ := by
  apply complete hg
  intro i hi v hv M
  obtain rfl := mem_singleton.mp hi
  let x := nil (Fin n)
  have iv : i ≠ v := by rintro rfl; contradiction
  have d : Disjoint (Z.erase v) ({v} : Finset _) := by simp
  have d' : Disjoint (Z.erase v) (insert i {v}) := by simp [ht]
  have e := sumMargSet M.joint d x
  have a := sumMargSet M.joint d' x
  have ev : Z.erase v ∪ {v} = Z := by rw [union_comm,singleton_union,insert_erase hv]
  rw [union_insert,ev] at a
  rw [ev] at e
  have b : marg M.joint (insert i {v}) x =
      marg M.joint {i} x * marg M.joint {v} x := by
    rw [← a,← e,mul_sum]
    apply sum_congr rfl
    intro z hz
    have p := h M z
    rw [margT hg,cond,singleton_union,div_eq_iff (massPos M _ _)] at p
    rw [p]
    congr 1
    exact marg_congr _ _ (fun j hj => memOff.mp hz _ (by rw [mem_singleton.mp hj]; simp [ht]))
  rw [cross,insert_empty_eq,insert_empty_eq]
  change marg _ _ x * marg _ ∅ x - marg _ _ x * marg _ _ x = 0
  rw [total hg,b,mul_one,sub_self]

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

-- Hold every use of the treatment fixed at its observed value.
def freeze (M : Net G) (t : Fin n) (x : X n) : Net (under G {t}) where
  cpt i z := M.cpt i (Function.update z t (x t))
  local_ i z w e := M.local_ _ _ _ fun j hj => by
    by_cases h : j = t
    · simp [h]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
      exact e j (mem_sdiff.mpr ⟨hj,by simp [h]⟩)
  pos := fun _ _ _ => M.pos _ _ _
  norm := fun _ _ => M.norm _ _

theorem frozen (hg : Acyclic G) (h : DSep (under G {t}) {t} {y} Z)
    (M : Net G) (x : X n) :
    cond M.joint {y} (insert t Z) x = cond (freeze M t x).joint {y} Z x := by
  have e (S : Finset (Fin n)) (ht : t ∈ S) :
      marg M.joint S x = marg (freeze M t x).joint S x := by
    unfold marg
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    · next p =>
      have eq : Function.update z t (x t) = z := by rw [← p t ht,Function.update_eq_self]
      simp only [Model.joint,freeze,eq]
    · rfl
  have d := markov (acyclic_subgraph hg (underSub _ _)) (freeze M t x) h.symm x
  rw [singleton_union] at d
  rw [← d,cond,cond,e _ (by simp),e _ (by simp)]

theorem combine (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z)
    (h : DSep (under G {t}) {t} {y} Z) (p : DSep (bar G {t}) {t} {y} Z) :
    DSep G {t} {y} Z := by
  apply DSep.symm
  apply byCond hg
  intro M
  let N : Net (bar G {t}) := {
    cpt := (reset M t).cpt
    pos := (reset M t).pos
    norm := (reset M t).norm
    local_ := by
      intro i z w e
      by_cases k : i = t
      · simp [reset,toss,k]
      · exact (reset M t).local_ _ _ _ (by simpa [bar,k] using e) }
  have a := acyclic_subgraph hg (underSub G {t})
  have s (x : X n) : cond M.joint {y} (insert t Z) x = cond N.joint {y} Z x := by
    have q := markov (acyclic_subgraph hg (barSub _ _)) N p.symm x
    rw [singleton_union] at q
    rw [← q]
    change _ = cond (reset M t).joint {y} (insert t Z) x
    rw [frozen hg h,frozen hg h]
    have same := sameMarginSink a (t := t) (by simp [under]) (freeze (reset M t) t x)
      (freeze M t x) (fun i hi => by simp [freeze,reset,toss,hi])
    rw [cond,cond,same _ (by simp [ty,ht]),same _ ht]
  rw [s,cond_total M.joint ht ty.symm _ (fun _ => pos M _ _)]
  simp only [s,condEq N.joint (show t ∉ ({y} : Finset _) ∪ Z by simp [ht,ty]),← sum_mul,
    sum_cond_one M.joint ht _ (pos M _ _),one_mul]

end
end FD

noncomputable section
section Separation
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G K : Graph ι} {X Y Z U V : Finset ι}

theorem sep_restrict (hk : K.Sub G) (hu : U ⊆ X) (hv : V ⊆ Y)
    (h : DSep G X Y Z) : DSep K U V Z := by
  have dir {X Y U V : Finset ι} (hu : U ⊆ X) (hv : V ⊆ Y)
      (h : DSepDir G X Y Z) : DSepDir K U V Z := by
    have ha : ancestors K (U ∪ V ∪ Z) ⊆ ancestors G (X ∪ Y ∪ Z) := by
      intro i hi
      obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hi
      exact anc_iff_reaches.mpr ⟨w,(union_subset_union (union_subset_union hu hv) Subset.rfl) hw,
        reaches_sub hk p⟩
    have adj {i j : ι} (h : moralAdj K (ancestors K (U ∪ V ∪ Z)) i j) :
        moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j := by
      refine ⟨ha h.1,ha h.2.1,?_⟩
      rcases h.2.2 with e|e|⟨c,hc,e,f⟩
      · exact .inl (hk _ e)
      · exact .inr (.inl (hk _ e))
      · exact .inr (.inr ⟨c,ha hc,hk _ e,hk _ f⟩)
    have it (k : ℕ) : (addNeighbours K (ancestors K (U ∪ V ∪ Z)) Z)^[k] (U \ Z) ⊆
        (addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z)^[k] (X \ Z) := by
      induction k with
      | zero => exact (fun _ h => mem_sdiff.mpr ⟨hu (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩)
      | succ k ih =>
        rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
        intro i hi
        rcases mem_union.mp hi with hi|hi
        · exact mem_union_left _ (ih hi)
        · obtain ⟨hiZ,j,hj,e⟩ := (mem_filter.mp hi).2
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hiZ,j,ih hj,adj e⟩)
    exact h.mono (it _) ((fun _ h => mem_sdiff.mpr ⟨hv (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩))
  exact ⟨dir hu hv h.1,dir hv hu h.2⟩

end Separation

section IndependentB
open IdTheory.SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem independentB_frontdoor (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hb : DSep G {t} (R 3) ∅) :
    FD.Good G t y (R 2 ∪ R 3) := by
  intro M x
  rw [← hv (fun _ => 2) M x,readF hr]
  unfold actual FD.score inner
  apply sum_congr rfl
  intro z _
  have h := markov hg M hb.symm z
  rw [union_empty] at h
  rw [← h]
  have c := condChain M (R 3) (R 2) {t} z
  rw [union_comm (R 3) {t},singleton_union] at c
  rw [c]
  ring

end IndependentB
end

theorem sep_weak_union_cond {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {X Y Z W : Finset ι}
    (h : DSep G X (Y ∪ W) Z) : DSep G X Y (W ∪ Z) := by
  constructor
  · apply sepMoveDir h.1
    · simp only [union_assoc]
    · exact Subset.rfl
    · exact subset_union_left
    · exact subset_union_right
  · apply sepMoveDir h.2
    · ext i; simp only [mem_union]; tauto
    · exact subset_union_left
    · exact Subset.rfl
    · exact subset_union_right

noncomputable section
section PreTreatmentBaseline
open IdTheory.SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem sep_root_of_not_ancestor {B : Finset (Fin n)} (hg : Acyclic G)
    (rt : G t = ∅) (hn : t ∉ ancestors G B) : DSep G {t} B ∅ := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  have common (q : Fin n) (qi : Reaches G q i) (qj : Reaches G q j) : False := by
    have eq : q = i := root_source rt qi
    exact hn (anc_iff_reaches.mpr ⟨j,hj,eq ▸ qj⟩)
  have d : DSep G {i} {j} ∅ :=
    ⟨sep_dir_empty_of_no_common_source G i j common,
      sep_dir_empty_of_no_common_source G j i (fun q qj qi => common q qi qj)⟩
  have q := markov hg M d (nil _)
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

-- In the branch with no causal path from t to B, a valid formula must
-- block t and y given the whole boundary after randomizing t alone.
theorem randomized_treatment_separation (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hn : t ∉ ancestors G (R 3)) :
    DSep (bar G {t}) {t} {y} (R 2 ∪ R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,_⟩ := apart hr
  let K := bar G {t}
  have sub : K.Sub G := FD.barSub _ _
  have hK := acyclic_subgraph hg sub
  have rt : K t = ∅ := by simp [K,bar]
  have hnK : t ∉ ancestors K (R 3) := by
    intro h
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp h
    exact hn (anc_iff_reaches.mpr ⟨b,hb,reaches_sub sub p⟩)
  have hb : DSep K {t} (R 3) ∅ := sep_root_of_not_ancestor hK rt hnK
  have v : SetFormula.ValidAll K (F.bindSets R) t y := fun card => (hv card).anti sub

  let Z := R 2 ∪ R 3
  let J := under K Z
  have hs : J.Sub K := FD.underSub _ _
  have sink : FD.Sinks J Z := fun _ hi _ e => (mem_sdiff.mp e).2 hi
  exact FD.restore Z Subset.rfl
    (FD.rootSep (acyclic_subgraph hK hs) (by simp [under,bar]) ty
      (by simp [ta,tb]) (by simp [ya,yb]) sink
      (FD.subGood hs (independentB_frontdoor hK hr v hb)))

end PreTreatmentBaseline
end

noncomputable section
section NullEffectBranches
open IdTheory.SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem no_cause_of_effect_invariance (hg : Acyclic G) (ty : t ≠ y)
    (h : ∀ (M : Net G) (x : Fin n → Fin 2) (u : Fin 2),
      M.effect t y (Function.update x t u) = M.effect t y x) :
    t ∉ ancestors G {y} := by
  intro bad
  have path : Reaches G t y := by simpa using anc_iff_reaches.mp bad
  let M := signalModel G t
  let x₁ : Fin n → Fin 2 := fun _ => 1
  let x₀ := Function.update x₁ t 0
  have same : M.effect t y x₀ = M.effect t y x₁ := h M x₁ 0
  have response (z : Fin n → Fin 2) :
      M.effect t y z = (1 + bitSign (z y) *
        atTreatment G t (z t) (scoreAt t y)) / 2 := by
    have e : M.doJoint {t} z = doAt G t (z t) :=
      M.doJoint_congr {t} (fun i hi => by rw [mem_singleton.mp hi])
    rw [Model.effect,e]
    exact do_single G t hg (z t) y ty.symm z
  have r₀ : M.effect t y x₀ = 1 / 2 := by
    rw [response]
    simp [x₀,x₁,ty.symm,firstMoment_zero G hg]
  have r₁ : M.effect t y x₁ = (1 + atTreatment G t 1 (scoreAt t y)) / 2 := by
    rw [response]
    simp [x₁,bitSign]
  have positive := firstMoment_pos G hg t y path
  linarith only [same,r₀,r₁,positive]

theorem no_cause_independentA (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : DSep G (R 2) {t} (R 3)) : t ∉ ancestors G {y} := by
  obtain ⟨ty,ta,tb,_,_,_⟩ := apart hr
  apply no_cause_of_effect_invariance hg ty
  intro M x u
  rw [← hv (fun _ => 2) M _,← hv (fun _ => 2) M _,readF hr,readF hr]
  exact actual_invariant hg M (by simp [ta,tb]) ty h x u

end NullEffectBranches
end

noncomputable section
section BaselineBottleneck

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y b : Fin n} {L : Finset (Fin n)}

-- Moral-family coloring, copied from the accepted set proofs.
theorem sep_partition {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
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
      exact ⟨hz,i,hu,Iff.rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply',addNeighbours,mem_union,mem_filter,mem_univ,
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

-- All families lie on one side of L once the bottleneck b is conditioned on.
theorem bottleneck_sep {X Y Z : Finset (Fin n)}
    (hb : b ∈ Z) (hX : X ⊆ L) (hY : ∀ i ∈ Y, i ∉ L)
    (closed : ∀ c ∈ L, G c ⊆ L)
    (crossing : ∀ c, c ∉ L → ∀ i ∈ G c, i ∈ L → i = b) :
    DSep G X Y Z := by
  apply sep_partition (fun i => i ∈ L) hX hY
  intro c _ i hi iz j hj jz
  by_cases hc : c ∈ L
  · have all (k) (hk : k ∈ insert c (G c)) : k ∈ L :=
      (mem_insert.mp hk).elim (fun h => h ▸ hc) (fun h => closed c hc h)
    exact iff_of_true (all i hi) (all j hj)
  · have none (k) (hk : k ∈ insert c (G c)) (kz : k ∉ Z) : k ∉ L := by
      rcases mem_insert.mp hk with rfl | hk
      · exact hc
      · intro kl
        exact kz ((crossing c hc k hk kl) ▸ hb)
    exact iff_of_false (none i hi iz) (none j hj jz)

-- In such a graph all members of A on the upstream side are removable.
-- The remaining A is independent of t given B, so validity forces a null effect.
theorem bottleneck_no_cause (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hb : b ∈ R 3) (ht : t ∈ L) (hy : y ∉ L)
    (closed : ∀ c ∈ L, G c ⊆ L)
    (crossing : ∀ c, c ∉ L → ∀ i ∈ G c, i ∈ L → i = b) :
    t ∉ ancestors G {y} := by
  classical
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases ha : ∃ a ∈ R 2, a ∈ L
    · obtain ⟨a,ha,al⟩ := ha
      have hd : (D 0).HoldsSets G (isolateRole R 0 a) := by
        apply (dropA_iff G hr a).mpr
        apply Or.inr
        apply DSep.symm
        exact bottleneck_sep (mem_insert_of_mem (mem_union_right _ hb))
          (singleton_subset_iff.mpr al) (by simpa) closed crossing
      have lt : ((remove R 0 a) 2).card < m := by
        simpa [remove,← erase_eq,← hm] using card_erase_lt_of_mem ha
      exact ih _ lt (removed hr 0 a) (removeValid hg hr hv 0 a ha hd)
        (by simpa [remove] using hb) rfl
    · apply no_cause_independentA hg hr hv
      apply DSep.symm
      exact bottleneck_sep hb (singleton_subset_iff.mpr ht)
        (fun a ha' al => ha ⟨a,ha',al⟩) closed crossing

-- Keep every upstream edge and only b as an upstream parent of downstream nodes.
def throughBaseline (G : Graph (Fin n)) (b : Fin n) : Graph (Fin n) :=
  fun c => if c ∈ ancestors G {b} then G c
    else (G c).filter (fun i => i ∉ ancestors G {b} ∨ i = b)

theorem throughBaseline_sub : (throughBaseline G b).Sub G := by
  intro c
  unfold throughBaseline
  split
  · exact Subset.rfl
  · exact filter_subset _ _

theorem throughBaseline_to {i : Fin n} (hi : i ∈ ancestors G {b}) :
    ∀ {j}, Reaches G j i → Reaches (throughBaseline G b) j i := by
  intro j p
  induction p with
  | refl => exact .refl
  | @tail k l p e ih =>
    exact (ih (paClosed G {b} hi e)).tail (by simp [throughBaseline,hi,e])

theorem throughBaseline_from (hg : Acyclic G) {i : Fin n}
    (p : Reaches G b i) : Reaches (throughBaseline G b) b i := by
  induction p with
  | refl => exact .refl
  | @tail k l p e ih =>
    apply ih.tail
    by_cases hl : l ∈ ancestors G {b}
    · simp [throughBaseline,hl,e]
    · have hk : k ∉ ancestors G {b} ∨ k = b := by
        by_cases kb : k = b
        · exact .inr kb
        · apply Or.inl
          intro kl
          have q : Reaches G k b := by simpa using anc_iff_reaches.mp kl
          exact reaches_asymm_of_ne hg p kb q
      simp [throughBaseline,hl,e,hk]

theorem no_baseline_on_causal_path (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hb : b ∈ R 3) (pt : Reaches G t b) : ¬ Reaches G b y := by
  intro py
  let K := throughBaseline G b
  let L := ancestors G {b}
  have sub : K.Sub G := throughBaseline_sub
  have hK := acyclic_subgraph hg sub
  have valid : SetFormula.ValidAll K (F.bindSets R) t y := fun card => (hv card).anti sub
  have ht : t ∈ L := anc_iff_reaches.mpr ⟨b,mem_singleton_self _,pt⟩
  have by' : b ≠ y := ne_of_mem_of_not_mem hb (apart hr).2.2.2.2.1
  have hy : y ∉ L := by
    intro h
    have q : Reaches G y b := by simpa [L] using anc_iff_reaches.mp h
    exact reaches_asymm_of_ne hg py by'.symm q
  have closed : ∀ c ∈ L, K c ⊆ L := by
    intro c hc i hi
    have e : i ∈ G c := sub c hi
    exact paClosed G {b} hc e
  have crossing : ∀ c, c ∉ L → ∀ i ∈ K c, i ∈ L → i = b := by
    intro c hc i hi il
    have h : i ∈ G c ∧ (i ∉ L ∨ i = b) := by
      simpa [K,throughBaseline,L,hc] using hi
    exact h.2.resolve_left (not_not.mpr il)
  have hn := bottleneck_no_cause hK hr valid hb ht hy closed crossing
  apply hn
  apply anc_iff_reaches.mpr
  refine ⟨y,mem_singleton_self _,?_⟩
  exact (throughBaseline_to (ancSelf G {b} (mem_singleton_self b)) pt).trans
    (throughBaseline_from hg py)

end BaselineBottleneck
end

namespace Inverse
open IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section

variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {B : Finset (Fin n)}

def score (P : Law (Fin n)) (t y : Fin n) (B : Finset (Fin n))
    (x : Fin n → Fin 2) : ℝ :=
  ∑ z ∈ off (insert t B) x,
    (marg P B z * marg P {t} z * marg P (insert y (insert t B)) z) /
      marg P (insert t B) z

def Good (G : Graph (Fin n)) (t y : Fin n) (B : Finset (Fin n)) : Prop :=
  ∀ (M : Net G) x, score M.joint t y B x = M.effect t y x

theorem read (hg : Acyclic G) (ht : t ∉ B) (M : Net G) (x : Fin n → Fin 2) :
    actual M.joint t y ∅ B x = score M.joint t y B x := by
  have he (z : Fin n → Fin 2) : cond M.joint ∅ (insert t B) z = 1 := by
    rw [cond,empty_union,div_self (massPos M _ _)]
  rw [actual,score,sum_off_insert ht]
  simp only [empty_union,he,one_mul,inner,mul_sum]
  refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => ?_
  rw [FD.margT hg,cond,union_empty,FD.total hg,div_one,cond,singleton_union]
  have eb : marg M.joint B (Function.update z t u) = marg M.joint B z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact ht hi) _ _
  rw [eb]
  ring

theorem pole {q : Fin n} (_hg : Acyclic G)
    (hv : ∀ (M : Net G) x, score M.joint t y B x = M.effect q y x)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t B) = 0)
    (hn : ∀ z ∈ (off (insert t B) (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t B) z ≠ 0) :
    mass (line M N u) B * mass (line M N u) {t} *
      mass (line M N u) (insert y (insert t B)) = 0 := by
  let x := nil (Fin n)
  let E (s : ℝ) := marg (fun a : Fin n → Fin 2 =>
    if ∀ i ∈ ({q} : Finset _), a i = x i then
      ∏ i ∈ univ \ {q}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0) {y} x
  have ep : Poly E := by
    unfold E marg
    apply sumP _ (fun a s => if ∀ i ∈ ({q} : Finset _), a i = x i then
      ∏ i ∈ univ \ {q}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0)
    intro a _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i a (a i)) (N.cpt i a (a i)))
        (fun _ _ => linear _ _)
    · exact const _
  have ee (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) :
      E s = (along M N s hs he).effect q y x := by
    unfold E Model.effect
    congr 1
    funext a
    simp only [Model.doJoint,along,mem_singleton,forall_eq]
  exact isolateRatio (show x ∈ off (insert t B) x by simp [off])
    (fun z s => marg (line M N s) (insert t B) z)
    (fun z s => marg (line M N s) B z * marg (line M N s) {t} z *
      marg (line M N s) (insert y (insert t B)) z)
    E u ep (fun _ => margPoly M N _ _) (fun _ =>
      ((margPoly M N _ _).mul (margPoly M N _ _)).mul (margPoly M N _ _))
    (fun s hs he => (hv (along M N s hs he) x).trans (ee s hs he).symm)
    (fun s hs he z _ => massPos (along M N s hs he) _ z) hu hn

theorem exclude {q : Fin n} (hg : Acyclic G) (ht : t ∉ B) (ty : t ≠ y)
    (hv : ∀ (M : Net G) x, score M.joint t y B x = M.effect q y x)
    (ho : ∀ i, t ∉ G i) (M : Net G)
    (hc : cross M.joint B t y ≠ 0)
    (hd : ∀ z ∈ (off B (nil (Fin n))).erase (nil _), Different B t z M)
    (hm : cond M.joint {t} B (nil _) ≠ marg M.joint {t} (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {t} B x
  have er : r = marg M.joint (insert t B) x / marg M.joint B x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (FD.pos _ _ _) (FD.pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := FD.shift M ho r
  have h₀ : mass (line M N u) (insert t B) = 0 := by
    change marg _ _ x = _
    rw [hs _ ht,ite_eq_left (show x t = 0 from rfl),er,
      div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : Fin n → Fin 2) (hz : z ∈ off (insert t B) x) (hn : z ≠ x) :
      marg (line M N u) (insert t B) z ≠ 0 := by
    rw [hs _ ht]
    by_cases e : z t = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off B x).erase x := by
        refine mem_erase.mpr ⟨hn,FD.memOff.mpr fun i hi => ?_⟩
        by_cases p : i = t
        · subst i; exact e
        · exact FD.memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (FD.pos M _ _) (mul_pos hr (FD.pos M _ _))).ne'
  have hb : mass (line M N u) B ≠ 0 := by
    change marg _ _ x ≠ 0
    rw [hu _ ht]
    exact massPos _ _ _
  have hT : mass (line M N u) {t} ≠ 0 := by
    change marg _ _ x ≠ 0
    rw [← insert_empty_eq,hs _ (notMem_empty _),ite_eq_left (show x t = 0 from rfl),
      FD.total hg,mul_one,insert_empty_eq]
    exact sub_ne_zero.mpr (Ne.symm hm)
  have hz := pole hg hv M N u h₀ (fun z hz =>
    h₁ z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hb hT)
  change marg _ _ x = 0 at hy
  rw [insert_comm y t,hs _ (by simp [ty,ht]),ite_eq_left (show x t = 0 from rfl),
    er,sub_eq_zero,div_mul_eq_mul_div,eq_div_iff (massPos M _ _)] at hy
  apply hc
  rw [cross]
  apply sub_eq_zero.mpr
  simpa only [mass,x,insert_comm] using hy

theorem sinkT {q : Fin n} (hg : Acyclic G) (ht : t ∉ B) (ty : t ≠ y)
    (ho : ∀ i, t ∉ G i)
    (hv : ∀ (M : Net G) x, score M.joint t y B x = M.effect q y x)
    (full : ∀ v ∈ B, ¬ DSep G {t} {v} (B.erase v)) (ne : B.Nonempty) :
    DSep G {t} {y} B := by
  by_contra bad
  obtain ⟨v,hvB⟩ := ne
  let S := (off B (nil (Fin n))).erase (nil _)
  obtain ⟨M,hc,hd⟩ := separate hg ht full bad
  have g : Generic G (fun M => cross M.joint B t y ≠ 0) :=
    genLaw _ (fun P => cross P B t y) (fun _ => Iff.rfl) (fun M N => crossPoly M N _ _ _)
  have e := genMany S (Different (G := G) B t) (fun _ _ => genDiff _ _ _ _)
    (fun i hi => ⟨M,hd i hi⟩)
  obtain ⟨N,⟨c,d⟩,p⟩ := meet (genAnd g e.1) (FD.genMarg G B t) ⟨M,hc,hd⟩
    (FD.differs hg ht hvB (full v hvB))
  exact exclude hg ht ty hv ho N c d p

end
end Inverse

-- Adapt the family witnesses from SetShape18. Here the two marginal
-- factors can be witnessed by *different* assignments.
namespace Boundary
open IdTheory.SetTools
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

private theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reaches G i j := by
  rw [anc_iff_reaches]
  simp

private theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reaches G s v) :
    Reaches (under G S) s v ∨ ∃ u ∈ S, Reaches G s u ∧ Reaches G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

end Sets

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

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private abbrev State (n : ℕ) := Fin n → Fin 4

-- Use a likely assignment for each marginal. Either conditional
-- may require an unlikely table entry, provided that its conditioning
-- event also requires such an entry. A single summand then gives a
-- positive lower bound, while every interventional term is small.
private theorem rare_obstruction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₀ wB w₁ w₂ : State n)
    (hcopy : w₀ t = w₂ t)
    (hB : ∀ i ∈ R 3, wB i = w₁ i)
    (hA : ∀ i ∈ R 2 ∪ R 3, w₂ i = w₁ i)
    (h₀ : ∀ i, good i w₀ (w₀ i)) (hb : ∀ i, good i wB (wB i))
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : good p w₁ (w₁ p) ∨ ∀ x, (∀ i ∈ insert t (R 3), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : good q w₂ (w₂ q) ∨ ∀ x, (∀ i ∈ insert t (R 2 ∪ R 3), x i = w₂ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos (mul_pos hl hl) hl) hl) (mul_pos (mul_pos hn hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 4) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 3)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 4 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun i x v => f i x v / d i x
    local_ := by
      intro i x x' h
      simp only [d, f, hlocal i x x' h]
    pos := fun i x v => div_pos (fp i x v) (dp i x)
    norm := by
      intro i x
      rw [← sum_div]
      exact div_self (dp i x).ne'
  }
  have hi (i x) : M.cpt i x (x i) ≤ 1 :=
    (div_le_one (dp i x)).mpr ((fle _ _ _).trans (dlo i x))
  have low (i x) (h : good i x (x i)) : 1 / 4 ≤ M.cpt i x (x i) := by
    change _ ≤ f i x _ / d i x
    rw [show f i x (x i) = 1 from ite_eq_left h]
    exact one_div_le_one_div_of_le (dp _ _) (dhi _ _)
  have upper (x : State n) (S : Finset (Fin n)) (h : ¬ ∀ i ∈ S, good i x (x i)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e := by
    obtain ⟨i, hin⟩ := not_forall.mp h
    obtain ⟨hiS,hbad⟩ := not_imp.mp hin
    rw [← mul_prod_erase _ _ hiS]
    apply le_trans (mul_le_of_le_one_right (M.pos i x _).le
      (prod_le_one₀ (fun j _ => (M.pos j x _).le) (fun j _ => hi j x)))
    change f i x _ / d i x ≤ e
    rw [show f i x (x i) = e from ite_eq_right hbad]
    exact div_le_self ep.le (dlo i x)
  have lower (x : State n) (k : Fin n) (h : ∀ i, i ≠ k → good i x (x i)) :
      e * L ≤ M.joint x := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have lo₀ (w₀ : State n) (h₀ : ∀ i, good i w₀ (w₀ i)) : L ≤ M.joint w₀ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₀ (h₀ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨hty,_,_,hya,hyb,_⟩ := apart hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ R 2) := hz i (ne_of_mem_of_not_mem h hya)
  have zB (i) (h : i ∈ R 3) := hz i (ne_of_mem_of_not_mem h hyb)
  have zT (i) (h : i ∈ insert t (R 3)) : z i = w₁ i := by
    rcases mem_insert.mp h with rfl | h
    · exact ht
    · exact zB _ h

  have zS (i) (h : i ∈ R 2 ∪ R 3) : z i = w₁ i :=
    (mem_union.mp h).elim (zA i) (zB i)
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w ((hh t (by simp)).trans ht)
        ((hw y (by simp)).trans hy) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (z : State n) (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)

  have bound (z : State n) (U W : Finset (Fin n)) (w : State n) (k : Fin n)
      (hw : ∀ i ∈ U ∪ W, w i = z i) (hk : ∀ i, i ≠ k → good i w (w i))
      (hc : good k w (w k) ∨ ∀ x, (∀ i ∈ W, x i = z i) → (∀ i, good i x (x i)) → False) :
      L / N ≤ cond M.joint U W z := by
    rw [cond,div_le_div_iff₀ hn (positive_margin M _ _)]
    rcases hc with h|h
    · have low' : L ≤ M.joint w := by
        rw [show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
        refine prod_le_prod₀ (by intros; norm_num) fun i _ => low i w ?_
        by_cases e : i = k
        · exact e.symm ▸ h
        exact hk i e
      have hu : marg M.joint W z ≤ N := by
        rw [marg_eq_agree]
        calc
          _ ≤ ∑ _w ∈ agree W z, (1:ℝ) := sum_le_sum fun x _ =>
            prod_le_one₀ (fun i _ => (M.pos _ _ _).le) (fun i _ => hi i x)
          _ ≤ ∑ _w : State n, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; norm_num)
          _ = _ := by simp [N]
      exact mul_le_mul (low'.trans (lm z _ _ hw)) hu (positive_margin _ _ _).le (positive_margin _ _ _).le
    have hu := up M.joint W z fun x hx => upper x univ fun g => h x hx (fun i => g i (mem_univ _))
    calc
      _ ≤ L * (N * e) := mul_le_mul_of_nonneg_left hu hl.le
      _ = (e * L) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lower w k hk).trans (lm z _ _ hw)) hn.le
  have l₁ : L / N ≤ cond M.joint (R 2) (insert t (R 3)) z := by
    refine bound z _ _ w₁ p ?_ h₁ (c₁.imp_right ?_)
    · intro i hi
      exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (fun h => (zT i h).symm)
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (zT _ hi)
  let z' := Function.update z t (w₂ t)
  have ez (i) (hi : i ∈ insert t (R 2 ∪ R 3)) : z' i = w₂ i := by
    by_cases e : i = t
    · simp [z',e]
    have his := (mem_insert.mp hi).resolve_left e
    rw [show z' i = z i from Function.update_of_ne e _ _,zS i his,hA i his]
  have l₂ : L / N ≤ cond M.joint {y} (insert t (R 2 ∪ R 3)) z' := by
    refine bound z' _ _ w₂ q ?_ h₂ (c₂.imp_right ?_)
    · intro i hi
      rcases mem_union.mp hi with h|h
      · obtain rfl := mem_singleton.mp h
        exact (Eq.trans (Function.update_of_ne hty.symm _ _) hy).symm
      exact (ez i h).symm
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (ez _ hi)

  have lt' : L ≤ marg M.joint {t} z' := by
    refine (lo₀ w₀ h₀).trans (lm z' _ _ ?_)
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact hcopy.trans (ez _ (mem_insert_self _ _)).symm
  have lb' : L ≤ marg M.joint (R 3) z :=
    (lo₀ wB hb).trans (lm z _ _ (fun i hi => (hB i hi).trans (zB i hi).symm))
  have hval := hv (fun _ => 4) M z
  rw [readF hr, actual] at hval
  have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
    (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
  have nnI (w : State n) : 0 ≤ inner M.joint t y (R 2 ∪ R 3) w :=
    sum_nonneg fun u _ => mul_nonneg (nn _ _ _) (nn _ _ _)
  have ll : L * (L / N) ≤ inner M.joint t y (R 2 ∪ R 3) z := by
    unfold inner
    apply le_trans _ (single_le_sum (fun u _ => mul_nonneg (nn _ _ _) (nn _ _ _))
      (mem_univ (w₂ t)))
    change _ ≤ cond M.joint {t} ∅ z' * _
    rw [cond, union_empty, show marg M.joint ∅ z' = 1 by
      rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG], div_one]
    exact mul_le_mul lt' l₂ (div_pos hl hn).le (positive_margin _ _ _).le
  have bad : L / N * (L * (L * (L / N))) ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    apply le_trans _ (single_le_sum (fun w _ => mul_nonneg (nn _ _ _)
      (mul_nonneg (nn _ _ _) (nnI w))) (show z ∈ off (R 2 ∪ R 3) z by simp [off]))
    have lB : L ≤ cond M.joint (R 3) ∅ z := by
      rw [cond, union_empty, show marg M.joint ∅ z = 1 by
        rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG], div_one]
      exact lb'
    exact mul_le_mul l₁ (mul_le_mul lB ll (mul_pos hl (div_pos hl hn)).le (nn _ _ _))
      (mul_pos hl (mul_pos hl (div_pos hl hn))).le (nn _ _ _)
  rw [← mul_div_assoc,← mul_div_assoc,div_mul_div_comm,div_le_iff₀ (mul_pos hn hn)] at bad
  linarith only [small,bad]

private theorem reach_cut_last {Z : Finset (Fin n)} {u v : Fin n}
    (p : Reaches G u v) : Reaches (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr (anc_iff_reaches.mpr ⟨i,hi,hui⟩)

private def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := anc_iff_reaches.mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- The treatment component in the ancestors of t and B, avoiding B.
private def Linked (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, P t → (∀ c ∈ ancestors G (insert t B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

private theorem link_step {c i j : Fin n} (hc : c ∈ ancestors G (insert t B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Linked G t B i) : Linked G t B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

private theorem link_self (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :
    Linked G t B t := fun _ ht _ => ht

-- Components of the moral graph on the ancestors of A and B, avoiding B.
-- We mark the components meeting A.
private def Active (G : Graph (Fin n)) (A B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, (∀ a ∈ A, P a) → (∀ c ∈ ancestors G (A ∪ B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

private theorem active_step {c i j : Fin n} (hc : c ∈ ancestors G (A ∪ B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Active G A B i) : Active G A B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

private theorem active_of_mem {i : Fin n} (hi : i ∈ A) : Active G A B i :=
  fun _ h _ => h _ hi

-- Each good family (other than the default value 3) must agree with
-- one of three assignments, including all its parents.
private def Fits (G : Graph (Fin n)) (w : State n) (i : Fin n) (x : State n) (v : Fin 4) :=
  v = w i ∧ ∀ j ∈ G i, x j = w j

private theorem family {w x : State n} {i : Fin n} (h : Fits G w i x (x i))
    (j : Fin n) (hj : j ∈ insert i (G i)) : x j = w j := by
  rcases mem_insert.mp hj with rfl|hj
  · exact h.1
  exact h.2 _ hj

private theorem fits_local {i : Fin n} {x x' : State n} (h : ∀ j ∈ G i, x j = x' j)
    (v : Fin 4) (w : State n) : Fits G w i x v = Fits G w i x' v := by
  unfold Fits
  congr 1
  exact propext (forall₂_congr fun j hj => by rw [h j hj])

private theorem no_linked_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (hl : Linked G t (R 3) u)
    (ha : Active G (R 2) (insert t (R 3)) u) (hu : u ∉ insert t (R 3))
    (hy : u ∈ ancestors (under G (insert t (R 3))) {y}) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let B := R 3
  let X := insert t B
  let w₀ : State n := fun i => if i ∈ B then 1 else 0
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i = t then 0 else 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ Fits G w₀ i x v ∨ (i ≠ u ∧ (Fits G w₁ i x v ∨ Fits G w₂ i x v))
  have val (x : State n) (i : Fin n) (hi : i ∉ X) (he : x i = 1)
      (hg : good i x (x i)) : i ≠ u ∧ ∀ j ∈ G i, j ∉ X → x j = 1 := by
    rcases hg with hd|h|⟨hne,h|h⟩
    · rw [he] at hd; contradiction
    · have e := h.1
      simp [he,w₀,show i ∉ B from fun k => hi (mem_insert_of_mem k)] at e
    · exact ⟨hne,fun j hj _ => h.2 j hj⟩
    · exact ⟨hne,fun j hj nj => (h.2 j hj).trans (ite_eq_right
        (show j ≠ t from fun e => nj (mem_insert.mpr (Or.inl e))))⟩
  have clean (x : State n) (hx : ∀ i, good i x (x i)) (S : Finset (Fin n))
      (h : ∀ i ∈ S, x i ≠ 3) : ∀ i ∈ ancestors G S, x i ≠ 3 := by
    apply back_prop _ _ _ h
    intro i hi j hj
    rcases hx i with hd|h|⟨_,h|h⟩
    · exact (hi hd).elim
    · rw [h.2 _ hj]; unfold w₀; split <;> decide
    · rw [h.2 _ hj]; decide
    · rw [h.2 _ hj]; unfold w₂; split <;> decide
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) w₀ w₀ w₁ w₂
    (by simp [w₀,w₂,B,htB]) (fun _ h => ite_eq_left h)
    (fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi (by simp [htA,htB] : t ∉ R 2 ∪ R 3)))
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) u u
    (fun _ h => Or.inr (Or.inr ⟨h,Or.inl ⟨rfl,fun _ _ => rfl⟩⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,Or.inr ⟨rfl,fun _ _ => rfl⟩⟩)) ?_ ?_ ?_
  · intro i x x' h
    funext v
    simp only [good,fits_local h]
  · right; intro x h hx
    have nd := clean x hx X (fun i hi => by rw [h i hi]; decide)
    refine (val x u hu (hl (fun i => x i = 1) (h _ (mem_insert_self _ _)) ?_) (hx u)).1 rfl
    intro c hc i hi ib j hj jb
    rcases hx c with hd|h0|⟨_,h1|h2⟩
    · exact (nd c hc hd).elim
    · rw [family h0 _ hi,family h0 _ hj]; simp [w₀,B,ib,jb]
    · rw [family h1 _ hi,family h1 _ hj]
    · have ne (k) (hk : k ∈ insert c (G c)) : k ≠ t := by
        rintro rfl
        have eq := (h _ (mem_insert_self _ _)).symm.trans (family h2 _ hk)
        simp [w₁,w₂] at eq
      rw [family h2 _ hi,family h2 _ hj]
      simp [w₂,ne i hi,ne j hj]
  · right; intro x h hx
    have nd := clean x hx (R 2 ∪ X) (by
      intro i hi
      rw [show R 2 ∪ X = insert t (R 2 ∪ R 3) by rw [union_insert]] at hi
      rw [h i hi]; unfold w₂; split <;> decide)
    have seed (i) (hi : i ∈ R 2) : x i = 1 :=
      (h i (mem_insert_of_mem (mem_union_left _ hi))).trans
        (ite_eq_right (ne_of_mem_of_not_mem hi htA))
    refine (val x u hu (ha (fun i => x i = 1) seed ?_) (hx u)).1 rfl
    intro c hc i hi ib j hj jb
    simp only [mem_insert,not_or] at ib jb
    rcases hx c with hd|h0|⟨_,h1|h2⟩
    · exact (nd c hc hd).elim
    · rw [family h0 _ hi,family h0 _ hj]; simp [w₀,B,ib,jb]
    · rw [family h1 _ hi,family h1 _ hj]
    · rw [family h2 _ hi,family h2 _ hj]; simp [w₂,ib,jb]
  · intro x _ hxy hx
    have hs : ∀ i ∈ ancestors (under G X) {y}, i ∉ X ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨by simp [X,B,hty.symm,hyB],hxy.trans (ite_eq_right hty.symm)⟩
      intro i hi j hj
      obtain ⟨e,nj⟩ := mem_sdiff.mp hj
      exact ⟨nj,(val x i hi.1 hi.2 (hx i (fun h => hi.1 (mem_insert.mpr (Or.inl h))))).2 _ e nj⟩
    exact (val x u hu (hs _ hy).2 (hx u (fun h => hu (mem_insert.mpr (Or.inl h))))).1 rfl

-- Start in a family containing t, and continue off the observed set Z
-- in its ancestral moral graph.
private def Touch (G : Graph (Fin n)) (t : Fin n) (Z : Finset (Fin n)) (i : Fin n) :=
  ∃ c ∈ ancestors G Z, t ∈ insert c (G c) ∧
    ∃ p ∈ insert c (G c), p ∉ Z ∧
      ∀ P, P p → ClosedOn G Z P → P i

private theorem touch_seed {Z : Finset (Fin n)} {c i : Fin n}
    (hc : c ∈ ancestors G Z) (ht : t ∈ insert c (G c))
    (hi : i ∈ insert c (G c)) (ni : i ∉ Z) : Touch G t Z i :=
  ⟨c,hc,ht,i,hi,ni,fun _ h _ => h⟩

private theorem touch_step {Z : Finset (Fin n)} {c i j : Fin n}
    (hc : c ∈ ancestors G Z) (hi : i ∈ insert c (G c)) (ni : i ∉ Z)
    (hj : j ∈ insert c (G c)) (nj : j ∉ Z)
    (h : Touch G t Z i) : Touch G t Z j := by
  obtain ⟨k,hk,ht,p,hp,np,l⟩ := h
  exact ⟨k,hk,ht,p,hp,np,fun P hP cl => (cl c hc i hi ni j hj nj).mp (l P hP cl)⟩

private theorem active_closed (G : Graph (Fin n)) (S : Finset (Fin n)) (t : Fin n) :
    ClosedOn G (insert t S) (Active G S {t}) := by
  intro c hc i hi ni j hj nj
  have h : c ∈ ancestors G (S ∪ {t}) := by rwa [union_singleton]
  have it : i ∉ ({t} : Finset _) := fun e => ni (by simp [mem_singleton.mp e])
  have jt : j ∉ ({t} : Finset _) := fun e => nj (by simp [mem_singleton.mp e])
  exact ⟨active_step h hi it hj jt,active_step h hj jt hi it⟩

-- When the two contacts are in one component, the treatment value
-- read by the outcome is chosen to differ from the intervention.
private theorem no_touch (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (ha : Active G (R 2 ∪ R 3) {t} u)
    (hy : Reaches (under G (insert t (R 2 ∪ R 3))) u y)
    (h : Touch G t (insert t (R 2 ∪ R 3)) u) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let A := R 2
  let B := R 3
  let X := insert t B
  let Z := insert t (A ∪ B)
  obtain ⟨c,hc,tc,p,pc,np,link⟩ := h
  have ap : Active G (A ∪ B) {t} p := by
    by_contra hn
    exact link (fun i => ¬ Active G (A ∪ B) {t} i) hn
      (fun d hd i hi ni j hj nj => not_congr (active_closed G (A ∪ B) t d hd i hi ni j hj nj)) ha
  let w₀ : State n := fun _ => 0
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i = t then 0 else if i ∈ A ∪ B then 1 else 2
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ Fits G w₀ i x v ∨ Fits G w₁ i x v ∨
      (i ≠ u ∧ Fits G w₂ i x v)
  have z0 (i) (_hi : i ∉ Z) : w₀ i = 0 := rfl
  have z2 (i) (hi : i ∉ Z) : w₂ i = 2 := by
    simp [Z,not_or] at hi
    simp [w₂,hi]
  have only2 (x : State n) (i : Fin n) (hg : good i x (x i)) (e : x i = 2) :
      i ≠ u ∧ Fits G w₂ i x (x i) := by
    rcases hg with h|h|h|h
    · rw [e] at h; contradiction
    · have he := e.symm.trans h.1
      simp [w₀] at he
    · have he : (2 : Fin 4) = 1 := e.symm.trans h.1
      contradiction
    · exact h
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) w₀ w₁ w₁ w₂
    (by simp [w₀,w₂]) (fun _ _ => rfl)
    (fun i hi => by
      have ne := ne_of_mem_of_not_mem hi (by simp [htA,htB] : t ∉ R 2 ∪ R 3)
      simp only [w₂,w₁,ite_eq_right ne,ite_eq_left (show i ∈ A ∪ B from hi)])
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))
    (fun _ => Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))) p u
    (fun _ e => Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)))
    (fun _ e => Or.inr (Or.inr (Or.inr ⟨e,rfl,fun _ _ => rfl⟩))) ?_ ?_ ?_
  · intro i x x' h
    funext v
    simp only [good,fits_local h]
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)))
  · right; intro x h hx
    have xt : x t = 0 := (h t (mem_insert_self _ _)).trans (by simp [w₂])
    have nd : ∀ i ∈ ancestors G Z, x i ≠ 3 := by
      apply back_prop
      · intro i hi; rw [h i hi]; unfold w₂; split_ifs <;> decide
      intro i hi j hj
      rcases hx i with hd|h0|h1|h2
      · exact (hi hd).elim
      · rw [h0.2 _ hj]; decide
      · rw [h1.2 _ hj]; decide
      · rw [h2.2.2 _ hj]; unfold w₂; split_ifs <;> decide
    have nz : x p ≠ 0 := by
      apply ap (fun i => x i ≠ 0)
      · intro a ha
        rw [h a (mem_insert_of_mem ha)]
        have ne := ne_of_mem_of_not_mem ha (by simp [A,B,htA,htB] : t ∉ A ∪ B)
        simp only [w₂,ite_eq_right ne,ite_eq_left ha]; decide
      intro d hd i hi ni j hj nj
      rw [union_singleton] at hd
      simp only [mem_singleton] at ni nj
      rcases hx d with hd'|h0|h1|h2
      · exact (nd d hd hd').elim
      · rw [family h0 _ hi,family h0 _ hj]
      · rw [family h1 _ hi,family h1 _ hj]
      · rw [family h2.2 _ hi,family h2.2 _ hj]
        simp only [w₂,ite_eq_right ni,ite_eq_right nj]; split_ifs <;> decide
    have xp : x p = 2 := by
      rcases hx c with hd|h0|h1|h2
      · exact (nd c hc hd).elim
      · exact (nz ((family h0 _ pc).trans (z0 p np))).elim
      · have e : (0 : Fin 4) = 1 := xt.symm.trans (family h1 _ tc)
        contradiction
      · exact (family h2.2 _ pc).trans (z2 p np)
    have cl : ClosedOn G Z (fun i => x i = 2) := by
      intro d hd i hi ni j hj nj
      change x i = 2 ↔ x j = 2
      rcases hx d with hd'|h0|h1|h2
      · exact (nd d hd hd').elim
      · rw [family h0 _ hi,family h0 _ hj]
      · rw [family h1 _ hi,family h1 _ hj]
      · rw [family h2.2 _ hi,family h2.2 _ hj,z2 i ni,z2 j nj]
    exact (only2 x u (hx u) (link _ xp cl)).1 rfl
  · intro x hxt hxy hx
    have step : ∀ i ∈ ancestors (under G Z) {y}, i ∉ Z ∧ x i = 2 := by
      apply back_prop
      · intro i hi
        have e : i = y := mem_singleton.mp hi
        subst i
        have n : y ∉ Z := by simp [Z,A,B,hty.symm,hyA,hyB]
        exact ⟨n,hxy.trans (z2 _ n)⟩
      intro i hi j hj
      have it : i ≠ t := fun h => hi.1 (mem_insert.mpr (Or.inl h))
      obtain ⟨e,nj⟩ := mem_sdiff.mp hj
      exact ⟨nj,((only2 x i (hx i it) hi.2).2.2 j e).trans (z2 j nj)⟩
    obtain ⟨nu,xu⟩ := step u ((mem_ancestors_singleton_iff _ _ _).mpr hy)
    exact (only2 x u (hx u (fun h => nu (mem_insert.mpr (Or.inl h)))) xu).1 rfl

private theorem sink_contact {a v : Fin n} (ha : a ∈ A) (hv : v ∉ A)
    (sink : ∀ c ∈ ancestors G (insert v A), a ∉ G c)
    (h : ¬ DSep G {v} {a} (A \ {a})) :
    ∃ u, u ∉ A ∧ u ∈ ancestors G A ∧ Reaches (under G A) u v ∧
      ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P u := by
  classical
  let W (i : Fin n) := ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P i
  let P (i : Fin n) := i = a ∨ (i ∈ ancestors G A ∧ W i)
  by_contra hn
  have neg (i) (ia : i ∉ A) (p : Reaches (under G A) i v) : ¬ P i := by
    rintro (rfl|⟨hi,hw⟩)
    · exact ia ha
    exact hn ⟨i,ia,hi,p,hw⟩
  have hu : {a} ∪ {v} ∪ (A \ {a}) = insert v A := by
    rw [union_comm {a},union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase ha]
  apply h
  apply DSep.symm
  refine sep_partition P (fun _ hi => Or.inl (mem_singleton.mp hi)) ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact neg _ hv .refl
  rw [hu]
  intro c hc i hi ia j hj ja
  by_cases ce : c = a
  · subst c
    have yes (i) (hi : i ∈ insert a (G a)) (ia : i ∉ A \ {a}) : P i := by
      by_cases e : i = a
      · exact Or.inl e
      have hia : i ∉ A := fun hh => ia (mem_sdiff.mpr ⟨hh,by simp [e]⟩)
      have he := (mem_insert.mp hi).resolve_left e
      exact Or.inr ⟨paClosed G _ (ancSelf _ _ ha) he,
        fun _ _ hp => hp i he hia⟩
    exact iff_of_true (yes _ hi ia) (yes _ hj ja)
  have ne (i) (hi : i ∈ insert c (G c)) (ia : i ∉ A \ {a}) : i ≠ a ∧ i ∉ A := by
    have e : i ≠ a := by
      rintro rfl
      exact (mem_insert.mp hi).elim (Ne.symm ce) (sink _ hc)
    exact ⟨e, fun h => ia (mem_sdiff.mpr ⟨h,by simp [e]⟩)⟩
  obtain ⟨ei,ni⟩ := ne _ hi ia
  obtain ⟨ej,nj⟩ := ne _ hj ja
  by_cases hl : c ∈ ancestors G A
  · have hs : insert c (G c) ⊆ ancestors G A :=
      insert_subset hl (fun _ he => paClosed G _ hl he)
    simp only [P,ei,ej,hs hi,hs hj,true_and,false_or]
    exact ⟨fun ii Q hq q => (hq c hl i hi ni j hj nj).mp (ii Q hq q),
      fun jj Q hq q => (hq c hl i hi ni j hj nj).mpr (jj Q hq q)⟩
  · have hp : Reaches (under G A) c v := by
      obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp hc
      rcases mem_insert.mp hz with rfl | hz
      · exact (reach_cut_last p).resolve_right hl
      · exact (hl (anc_iff_reaches.mpr ⟨z,hz,p⟩)).elim
    have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ¬ P k := by
      apply neg k nk
      rcases mem_insert.mp hk with rfl | hk
      · exact hp
      · exact hp.head (mem_sdiff.mpr ⟨hk,nk⟩)
    exact iff_of_false (no _ hi ni) (no _ hj nj)

private theorem eraseA {a : Fin n} (ab : Disjoint A B) (ha : a ∈ A) :
    (A \ {a}) ∪ B = (A ∪ B) \ {a} := by
  have h := disjoint_left.mp ab ha
  ext i
  by_cases e : i = a <;> simp [e,h]

private theorem eraseB {b : Fin n} (ab : Disjoint A B) (hb : b ∈ B) :
    A ∪ (B \ {b}) = (A ∪ B) \ {b} := by
  rw [union_comm, eraseA ab.symm hb, union_comm B A]

private theorem anc_trans {i j : Fin n} (p : Reaches G i j) (h : j ∈ ancestors G A) :
    i ∈ ancestors G A := by
  obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨k,hk,p.trans q⟩

private theorem anc_sub {i : Fin n} (h : i ∈ ancestors G A) (ab : A ⊆ B) :
    i ∈ ancestors G B := by
  obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨j,ab hj,q⟩

private theorem linked_separation {H : Graph (Fin n)} (sub : H.Sub G)
    (_htB : t ∉ B) (_htA : t ∉ A) (_hab : Disjoint A B)
    (hn : ∀ i, Linked G t B i → i ∉ ancestors (under H B) A) :
    DSep H A {t} B := by
  classical
  let L := ancestors G (insert t B)
  have hA (i) (hi : i ∈ A) : ¬ Linked G t B i :=
    fun h => hn i h (ancSelf _ _ hi)
  apply DSep.symm
  apply sep_partition (Linked G t B) _ hA
  · intro c hc i hi ib j hj jb
    by_cases h : c ∈ L
    · have hs : insert c (H c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
      exact ⟨link_step h (hs hi) ib (hs hj) jb,link_step h (hs hj) jb (hs hi) ib⟩
    have hc' : c ∈ ancestors (under H B) A := by
      obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
      have neg (hv : v ∈ insert t B) : False :=
        h (anc_iff_reaches.mpr ⟨v,hv,reaches_sub sub p⟩)
      simp only [mem_union,mem_singleton] at hv
      rcases hv with (rfl|hv)|hv
      · exact (neg (mem_insert_self _ _)).elim
      · rcases reach_cut_last (Z := B) p with q | q
        · exact anc_iff_reaches.mpr ⟨v,hv,q⟩
        obtain ⟨b,hb,hcb⟩ := anc_iff_reaches.mp q
        exact (h (anc_iff_reaches.mpr
          ⟨b,mem_insert_of_mem hb,reaches_sub sub hcb⟩)).elim
      · exact (neg (mem_insert_of_mem hv)).elim
    have neg (k) (hk : k ∈ insert c (H c)) (kb : k ∉ B) : ¬ Linked G t B k := by
      intro hl
      apply hn k hl
      rcases mem_insert.mp hk with rfl | hk
      · exact hc'
      exact paClosed _ _ hc' (mem_sdiff.mpr ⟨hk,kb⟩)
    exact iff_of_false (neg _ hi ib) (neg _ hj jb)

  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact link_self _ _ _

private theorem desc_sink (hG : Acyclic G) (htB : t ∉ B) (h : t ∈ ancestors G B) :
    ∃ b ∈ B, Reaches G t b ∧ ∀ c ∈ ancestors G (insert t B), b ∉ G c := by
  classical
  obtain ⟨r,hr⟩ := hG
  let K := B.filter (Reaches G t)
  obtain ⟨b,hb,hmax⟩ := K.exists_max_image r (by
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp h
    exact ⟨b,mem_filter.mpr ⟨hb,p⟩⟩)
  obtain ⟨hb,p⟩ := mem_filter.mp hb
  refine ⟨b,hb,p,?_⟩
  intro c hc he
  obtain ⟨d,hd,q⟩ := anc_iff_reaches.mp hc
  have hlt := (hr c b he).trans_le (rank_le_reaches hr q)
  rcases mem_insert.mp hd with rfl | hd
  · exact (not_lt_of_ge (rank_le_reaches hr p)) hlt
  · exact (not_lt_of_ge (hmax d (mem_filter.mpr ⟨hd,(p.tail he).trans q⟩))) hlt

private theorem sink_parent {b : Fin n} (hb : b ∈ B) (ht : t ∉ B)
    (hs : ∀ c ∈ ancestors G (insert t B), b ∉ G c)
    (h : ¬ DSep G {t} {b} (B \ {b})) :
    ∃ p ∈ G b, p ∉ B ∧ Linked G t B p := by
  classical
  have hu : {t} ∪ {b} ∪ (B \ {b}) = insert t B := by
    rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase hb]
  by_contra hn
  apply h
  apply sep_partition (fun i => i ∉ B ∧ Linked G t B i)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht,link_self _ _ _⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun hi => hi.1 hb
  · rw [hu]
    intro c hc i hi ib j hj jb
    have step (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
        (jb : j ∉ B \ {b}) (ip : i ∉ B ∧ Linked G t B i) : j ∉ B ∧ Linked G t B j := by
      by_cases he : j = b
      · subst j
        rcases mem_insert.mp hj with rfl | hj
        · rcases mem_insert.mp hi with rfl | hi
          · exact (ip.1 hb).elim
          exact (hn ⟨_,hi,ip⟩).elim
        exact (hs _ hc hj).elim
      · have nb : j ∉ B := fun h => jb (mem_sdiff.mpr ⟨h,by simp [he]⟩)
        exact ⟨nb,link_step hc hi ip.1 hj nb ip.2⟩
    exact ⟨step i j hi hj jb,step j i hj hi ib⟩

private theorem sink_separation {b : Fin n} (hb : b ∈ B) (ht : t ∉ B)
    (hs : ∀ c ∈ ancestors G (insert t B), b ∉ G c)
    (hp : ∃ p ∈ G b, p ∉ B ∧ Linked G t B p)
    (hba : b ∉ ancestors G A)
    (hn : ∀ i, Linked G t B i → i ∉ ancestors (under G (insert t B)) A) :
    DSep G A {b} (insert t (B \ {b})) := by
  classical
  let L := ancestors G (insert t B)
  let Z := insert t (B \ {b})
  let P (i : Fin n) := i = b ∨ (i ∉ B ∧ Linked G t B i)
  have hbt : b ≠ t := ne_of_mem_of_not_mem hb ht
  have hu : {b} ∪ A ∪ Z = insert t B ∪ A := by
    ext i
    simp only [Z,mem_union,mem_insert,mem_sdiff,mem_singleton]
    have hh : i = b → i ∈ B := fun e => e ▸ hb
    tauto
  have hA (i) (hi : i ∈ A) : ¬ P i := by
    rintro (rfl | ⟨_,h⟩)
    · exact hba (ancSelf _ _ hi)
    exact hn _ h (ancSelf _ _ hi)
  apply DSep.symm
  refine sep_partition P (fun i hi => Or.inl (mem_singleton.mp hi)) hA ?_
  rw [hu]
  intro c hc i hi ib j hj jb
  by_cases hl : c ∈ L
  · by_cases hcb : c = b
    · subst c
      obtain ⟨p,hp,nb,lo⟩ := hp
      have all (i) (hi : i ∈ insert b (G b)) (hz : i ∉ Z) : P i := by
        by_cases e : i = b
        · exact Or.inl e
        have ni : i ∉ B := fun h => hz (mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simp [e]⟩))
        exact Or.inr ⟨ni,link_step hl (mem_insert_of_mem hp) nb hi ni lo⟩
      exact iff_of_true (all _ hi ib) (all _ hj jb)
    · have ne (i) (hi : i ∈ insert c (G c)) (hz : i ∉ Z) : i ≠ b ∧ i ∉ B := by
        have e : i ≠ b := by
          rintro rfl
          exact (mem_insert.mp hi).elim (Ne.symm hcb) (hs c hl)
        exact ⟨e,fun h => hz (mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simp [e]⟩))⟩
      obtain ⟨ei,ni⟩ := ne _ hi ib
      obtain ⟨ej,nj⟩ := ne _ hj jb
      simp only [P,ei,ej,ni,nj,not_false_eq_true,true_and,false_or]
      exact ⟨link_step hl hi ni hj nj,link_step hl hj nj hi ni⟩
  · obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    have ha := (mem_union.mp hv).resolve_left (fun h =>
      hl (anc_iff_reaches.mpr ⟨v,h,p⟩))
    have pc := (reach_cut_last (Z := insert t B) p).resolve_right hl
    have neg (i) (hi : i ∈ insert c (G c)) (hz : i ∉ Z) : ¬ P i := by
      rintro (rfl | ⟨nb,h⟩)
      · apply hba
        apply anc_iff_reaches.mpr
        refine ⟨v,ha,?_⟩
        rcases mem_insert.mp hi with rfl|he
        · exact p
        · exact p.head he
      · apply hn _ h
        apply anc_iff_reaches.mpr
        refine ⟨v,ha,?_⟩
        rcases mem_insert.mp hi with rfl | hi
        · exact pc
        · exact pc.head (mem_sdiff.mpr ⟨hi,fun h => (mem_insert.mp h).elim
            (fun e => hz (mem_insert.mpr (Or.inl e))) nb⟩)
    exact iff_of_false (neg _ hi ib) (neg _ hj jb)

private theorem touch_closed (G : Graph (Fin n)) (t : Fin n) (Z : Finset (Fin n)) :
    ClosedOn G Z (Touch G t Z) := by
  intro c hc i hi ni j hj nj
  exact ⟨touch_step hc hi ni hj nj, touch_step hc hj nj hi ni⟩

private theorem touch_or_self_closed (G : Graph (Fin n)) (t : Fin n)
    (S : Finset (Fin n)) :
    ClosedOn G S (fun i => i = t ∨ Touch G t (insert t S) i) := by
  intro c hc i hi ni j hj nj
  have hc' : c ∈ ancestors G (insert t S) := anc_sub hc (subset_insert _ _)
  have go (i j : Fin n) (hi : i ∈ insert c (G c)) (ni : i ∉ S)
      (hj : j ∈ insert c (G c)) (nj : j ∉ S)
      (h : i = t ∨ Touch G t (insert t S) i) :
      j = t ∨ Touch G t (insert t S) j := by
    by_cases jt : j = t
    · exact Or.inl jt
    right
    rcases h with rfl | h
    · exact touch_seed hc' hi hj (by simp [jt,nj])
    by_cases it : i = t
    · exact touch_seed hc' (it ▸ hi) hj (by simp [jt,nj])
    exact touch_step hc' hi (by simp [it,ni]) hj (by simp [jt,nj]) h
  exact ⟨go i j hi ni hj nj,go j i hj nj hi ni⟩

private theorem touch_of_path (hG : Acyclic G) {S : Finset (Fin n)}
    {p : Fin n} (h : Reaches (under G S) p t) :
    p = t ∨ Touch G t (insert t S) p := by
  obtain ⟨r,hr⟩ := hG
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head p i he path ih =>
    obtain ⟨he,np⟩ := mem_sdiff.mp he
    have rank := (hr i p he).trans_le
      (rank_le_reaches hr (reaches_sub (fun _ _ h => (mem_sdiff.mp h).1) path))
    have pt : p ≠ t := ne_of_apply_ne r (ne_of_lt rank)
    have hc : i ∈ ancestors G (insert t S) := anc_iff_reaches.mpr
      ⟨t,mem_insert_self _ _,reaches_sub (fun _ _ h => (mem_sdiff.mp h).1) path⟩
    right
    rcases ih with rfl | ih
    · exact touch_seed hc (mem_insert_self _ _) (mem_insert_of_mem he) (by simp [pt,np])
    by_cases it : i = t
    · exact touch_seed hc (it ▸ mem_insert_self i (G i))
        (mem_insert_of_mem he) (by simp [pt,np])
    have ni : i ∉ S := by
      rcases path.cases_head with e | ⟨j,e,_⟩
      · exact (it e).elim
      exact (mem_sdiff.mp e).2
    exact touch_step hc (mem_insert_self _ _) (by simp [it,ni])
      (mem_insert_of_mem he) (by simp [pt,np]) ih

-- This applies equally to variables in either summed role.
private theorem sink_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {a : Fin n} (ha : a ∈ R 2 ∪ R 3)
    (sy : ∀ c ∈ ancestors G (insert y (insert t (R 2 ∪ R 3))), a ∉ G c)
    (ht : ¬ DSep G {t} {a} ((R 2 ∪ R 3) \ {a}))
    (hy : ¬ DSep G {y} {a} (insert t ((R 2 ∪ R 3) \ {a}))) : False := by
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := apart hr
  let S := R 2 ∪ R 3
  let Z := insert t S
  have hat : a ≠ t := ne_of_mem_of_not_mem ha (by simp [ta,tb])
  have eZ : insert t (S \ {a}) = Z \ {a} := by
    ext j
    by_cases e : j = a <;> simp [Z,e,hat]
  rw [eZ] at hy
  obtain ⟨p,_,_,pt,pc⟩ := sink_contact ha (by simp [ta,tb])
    (fun c hc => sy c (anc_sub hc (subset_insert y Z))) ht
  obtain ⟨u,nu,_,uy,uc⟩ := sink_contact (mem_insert_of_mem ha)
    (by simp [ya,yb,(apart hr).1.symm]) sy hy
  let P (i : Fin n) := i = t ∨ Touch G t Z i
  have clP : ClosedOn G S P := touch_or_self_closed G t S
  have pp : P p := touch_of_path hG pt
  have parents (k : Fin n) (hk : k ∈ G a) (nk : k ∉ S) : P k := by
    by_contra hn
    apply pc (fun j => ¬ P j)
      (fun c hc i hi ni j hj nj => not_congr (clP c hc i hi ni j hj nj)) ?_ pp
    intro j hj nj h
    exact hn ((clP a (ancSelf _ _ ha) j (mem_insert_of_mem hj) nj
      k (mem_insert_of_mem hk) nk).mp h)
  have tu : Touch G t Z u := by
    apply uc _ (touch_closed G t Z)
    intro k hk nk
    exact (parents k hk (fun h => nk (mem_insert_of_mem h))).resolve_left
      (fun e => nk (mem_insert.mpr (Or.inl e)))

  have au : Active G S {t} u := by
    apply uc _ (active_closed G S t)
    intro k hk nk
    exact active_step (ancSelf _ _ (mem_union_left _ ha))
      (mem_insert_self _ _) (by simp [hat]) (mem_insert_of_mem hk)
      (fun h => nk (by simp [mem_singleton.mp h])) (active_of_mem ha)
  exact no_touch hG hr hv au uy tu

private def dropB (G : Graph (Fin n)) (t y v : Fin n) (A B : Finset (Fin n)) :=
  (DSep G A {v} (insert t B) ∧ DSep G {y} {v} (insert t (A ∪ B))) ∨
  (DSep G {t} {v} (A ∪ B) ∧ DSep G {t} {v} B) ∨
  (DSep G {t} {v} B ∧ DSep G {y} {v} (insert t (A ∪ B)))

private def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G {t} {v} ((A \ {v}) ∪ B) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ dropB G t y v A (B \ {v}))

-- Maximal summed variables outside the relevant ancestors have contacts
-- on both sides of their own family. Those contacts violate no_touch.
private theorem reduced_ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    ∀ i ∈ R 2 ∪ R 3, i ∈ ancestors G (insert t (insert y (R 3))) := by
  classical
  obtain ⟨r,rank⟩ := hG
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := apart hr
  let S := R 2 ∪ R 3
  let Z := insert t S
  let E := insert t (insert y (R 3))
  let K := S.filter fun i => i ∉ ancestors G E
  intro i hi
  by_contra hn
  obtain ⟨a,hk,hm⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp hk
  have nb : a ∉ R 3 := fun h => ha' (ancSelf _ _
    (mem_insert_of_mem (mem_insert_of_mem h)))
  have haA := (mem_union.mp ha).resolve_right nb
  have hat : a ≠ t := ne_of_mem_of_not_mem ha (by simp [S,ta,tb])
  have sink (v) (he : v ∈ E) : ∀ c ∈ ancestors G (insert v S), a ∉ G c := by
    intro c hc e
    obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp hc
    have q : Reaches G a z := p.head e
    rcases mem_insert.mp hz with rfl|hz
    · exact ha' (anc_trans q (ancSelf _ _ he))
    exact (not_lt_of_ge (hm z (mem_filter.mpr ⟨hz, fun h => ha' (anc_trans q h)⟩)))
      ((rank c a e).trans_le (rank_le_reaches rank p))
  obtain ⟨ht,hy⟩ := red.1 _ haA
  rw [eraseA ab haA] at ht hy
  have sy : ∀ c ∈ ancestors G (insert y Z), a ∉ G c := by
    intro c hc he
    obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp hc
    rcases mem_insert.mp hj with rfl | hj
    · exact ha' (anc_trans (q.head he) (ancSelf _ _ (by simp [E])))
    exact sink t (by simp [E]) c (anc_iff_reaches.mpr ⟨j,hj,q⟩) he

  exact sink_test ⟨r,rank⟩ hr hv ha sy ht hy

-- Every relevant family is either an ancestor of t or B, or has a
-- path to y avoiding both t and B.
private theorem family_partition (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    {c : Fin n} (hc : c ∈ ancestors G (insert t (insert y (R 2 ∪ R 3)))) :
    c ∈ ancestors G (insert t (R 3)) ∨
      Reaches (under G (insert t (R 3))) c y := by
  let X := insert t (R 3)
  have aux (p : Reaches G c y) :
      c ∈ ancestors G X ∨ Reaches (under G X) c y := by
    rcases reach_under_or_through X p with h | ⟨v,hv',cv,_⟩
    · exact Or.inr h
    exact Or.inl (anc_trans cv (ancSelf _ _ hv'))
  obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp hc
  rcases mem_insert.mp hv' with he | hv'
  · subst v
    exact Or.inl (anc_iff_reaches.mpr ⟨t,mem_insert_self _ _,p⟩)
  rcases mem_insert.mp hv' with rfl | hs
  · exact aux p
  obtain ⟨u,hu,q⟩ := anc_iff_reaches.mp
    (anc_trans p (reduced_ancestry hG hr hv red _ hs))
  by_cases e : u = y
  · subst u
    exact aux q
  have hx : u ∈ X := by simpa [X,e] using hu
  exact Or.inl (anc_trans q (ancSelf _ _ hx))

private theorem no_linked_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    {a : Fin n} (ha : a ∈ R 2) (hl : Linked G t (R 3) a) : False := by
  obtain ⟨hty,ta,tb,ya,yb,ab⟩ := apart hr
  let S := R 2 ∪ R 3
  let X := insert t (R 3)
  let P (i : Fin n) := Linked G t (R 3) i ∧ Active G (R 2) X i
  have pa : P a := ⟨hl,active_of_mem ha⟩
  have py : ¬ P y := fun ⟨l,h⟩ => no_linked_source hG hr hv l h
    (by simp [X,hty.symm,yb] : y ∉ X) (ancSelf _ _ (mem_singleton_self _))
  apply (red.1 a ha).2
  rw [eraseA ab ha]
  apply DSep.symm
  refine sep_partition P (fun i h => (mem_singleton.mp h).symm ▸ pa)
    (fun i h => (mem_singleton.mp h).symm ▸ py) ?_
  have hu : {a} ∪ {y} ∪ insert t (S \ {a}) = insert t (insert y S) := by
    ext j
    have hh : j = a → j ∈ S := fun e => e ▸ mem_union_left _ ha
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]
    tauto
  rw [hu]
  intro c hc i hi ni j hj nj
  have go (i j : Fin n) (hi : i ∈ insert c (G c)) (ni : i ∉ insert t (S \ {a}))
      (hj : j ∈ insert c (G c)) (nj : j ∉ insert t (S \ {a})) (pi : P i) : P j := by
    have free (k) (nk : k ∉ insert t (S \ {a})) : k ∉ X := by
      intro h
      rcases mem_insert.mp h with e | h
      · exact nk (mem_insert.mpr (Or.inl e))
      exact nk (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_union_right _ h,by
        simp [ne_of_mem_of_not_mem h (disjoint_left.mp ab ha)]⟩))
    rcases family_partition hG hr hv red hc with ct | p
    · exact ⟨link_step ct hi (fun h => free _ ni (mem_insert_of_mem h))
        hj (fun h => free _ nj (mem_insert_of_mem h)) pi.1,
        active_step (anc_sub ct subset_union_right)
          hi (free _ ni) hj (free _ nj) pi.2⟩
    exfalso
    apply no_linked_source hG hr hv pi.1 pi.2 (free _ ni)
    apply (mem_ancestors_singleton_iff _ _ _).mpr
    rcases mem_insert.mp hi with rfl | hi
    · exact p
    exact p.head (mem_sdiff.mpr ⟨hi,free _ ni⟩)
  exact ⟨go i j hi ni hj nj,go j i hj nj hi ni⟩

-- Exclude the treatment component by backward induction from A.
-- The only special case is a treatment parent, which is either cut or
-- creates a causal path to the outcome.
private theorem no_inputs (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    {J : Graph (Fin n)} (sub : J.Sub G)
    (cut : t ∈ ancestors G {y} → ∀ i, t ∉ J i) :
    ∀ i, Linked G t (R 3) i → i ∉ ancestors (under J (R 3)) (R 2) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let X := insert t (R 3)
  have go : ∀ k ∈ ancestors (under J (R 3)) (R 2),
      k ∈ ancestors G (R 2 ∪ X) ∧ k ∉ X ∧
      Active G (R 2) X k ∧ ¬ Linked G t (R 3) k := by
    apply back_prop
    · exact fun _ h => ⟨ancSelf _ _ (mem_union_left _ h),
        by simp [X,ne_of_mem_of_not_mem h ta,disjoint_left.mp ab h],
        active_of_mem h,no_linked_A hG hr hv red h⟩
    intro k hk j hj
    obtain ⟨e,nj⟩ := mem_sdiff.mp hj
    have ej := sub k e
    have hc : k ∈ ancestors G (insert t (insert y (R 2 ∪ R 3))) :=
      anc_sub hk.1 (by
        intro i hi
        simp only [X,mem_union,mem_insert] at hi ⊢
        tauto)
    have jt : j ≠ t := by
      rintro rfl
      rcases family_partition hG hr hv red hc with h | p
      · exact hk.2.2.2 (link_step h (mem_insert_of_mem ej) tb (mem_insert_self _ _)
          (fun h => hk.2.1 (mem_insert_of_mem h)) (link_self _ _ _))
      apply cut ((mem_ancestors_singleton_iff _ _ _).mpr
        ((reaches_sub (fun _ _ h => (mem_sdiff.mp h).1) p).head ej)) k e
    have jx : j ∉ X := by simp [X,jt,nj]
    have act := active_step hk.1 (mem_insert_self _ _) hk.2.1
      (mem_insert_of_mem ej) jx hk.2.2.1
    refine ⟨paClosed _ _ hk.1 ej,jx,act,?_⟩
    intro l
    rcases family_partition hG hr hv red hc with h | p
    · exact hk.2.2.2 (link_step h (mem_insert_of_mem ej) nj (mem_insert_self _ _)
        (fun h => hk.2.1 (mem_insert_of_mem h)) l)
    exact no_linked_source hG hr hv l act jx
      ((mem_ancestors_singleton_iff _ _ _).mpr (p.head (mem_sdiff.mpr ⟨ej,jx⟩)))
  exact fun i l h => (go i h).2.2.2 l

private theorem treatment_separation (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    DSep (under G {t}) {t} (R 2) (R 3) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have sub : (under G {t}).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  exact (linked_separation sub tb ta ab
    (no_inputs hG hr hv red sub (fun _ i => by simp [under]))).symm

-- If b is separated from A given t, and from t given A, the common
-- conditional distribution of b does not depend on t.
private theorem intersect_t {b : Fin n} (hg : Acyclic G)
    (bt : b ≠ t) (ta : t ∉ A) (tb : t ∉ B)
    (d : DSep G A {b} (insert t B)) (e : DSep G {t} {b} (A ∪ B)) :
    DSep G {t} {b} B := by
  apply DSep.symm
  apply FD.byCond hg
  intro M
  have eq (z : FD.X n) : cond M.joint {b} (insert t B) z =
      cond M.joint {b} (A ∪ B) z := by
    rw [← markov hg M d.symm, union_insert, ← singleton_union, markov hg M e.symm]
  rw [eq,cond_total M.joint tb bt _ (fun _ => FD.pos M _ _)]
  simp only [eq,condEq M.joint (show t ∉ ({b} : Finset _) ∪ (A ∪ B) by
    simp [bt.symm,ta,tb]),← sum_mul,sum_cond_one M.joint tb _ (FD.pos M _ _),one_mul]

private theorem terminal_B_drop (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) {b : Fin n} (hb : b ∈ R 3)
    (hs : ∀ c ∈ ancestors G (insert t (insert y (R 2 ∪ R 3))), b ∉ G c) :
    dropB G t y b (R 2) (R 3 \ {b}) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let S := A ∪ B
  let Z := insert t S
  have hbs : b ∈ S := mem_union_right _ hb
  have bt : b ≠ t := ne_of_mem_of_not_mem hb tb
  have tS : t ∉ S := by simp [S,A,B,ta,tb]
  have yZ : y ∉ Z := by simp [Z,S,A,B,ty.symm,ya,yb]
  have sinkt : ∀ c ∈ ancestors G (insert t S), b ∉ G c := by
    intro c hc
    exact hs c (anc_sub hc (insert_subset_insert _ (subset_insert y S)))
  have sinky : ∀ c ∈ ancestors G (insert y Z), b ∉ G c := by
    simpa only [Z,insert_comm y t] using hs
  have sinkB : ∀ c ∈ ancestors G (insert t B), b ∉ G c := by
    intro c hc
    exact sinkt c (anc_sub hc (insert_subset_insert _ subset_union_right))
  have ba : b ∉ ancestors G A := by
    intro h
    obtain ⟨a,ha,q⟩ := anc_iff_reaches.mp h
    rcases q.cases_head with rfl | ⟨c,e,p⟩
    · exact disjoint_left.mp ab ha hb
    exact hs c (anc_iff_reaches.mpr
      ⟨a,mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ ha)),p⟩) e
  have test : DSep G {t} {b} (A ∪ (B \ {b})) ∨
      DSep G {y} {b} (insert t (A ∪ (B \ {b}))) := by
    rw [eraseB ab hb]
    exact or_iff_not_imp_left.mpr fun nt => Classical.byContradiction
      (fun ny => sink_test hG hr hv hbs sinky nt ny)
  by_cases dt : DSep G {t} {b} (B \ {b})
  · exact test.elim (fun d => .inr (.inl ⟨d,dt⟩)) (fun d => .inr (.inr ⟨dt,d⟩))
  · have cut : ∀ i, Linked G t B i →
        i ∉ ancestors (under G (insert t B)) A := by
      have eq : under G (insert t B) = under (under G {t}) B := by
        funext i
        ext j
        simp [under]
        tauto
      rw [eq]
      exact no_inputs hG hr hv red
        (show (under G {t}).Sub G from fun _ _ h => (mem_sdiff.mp h).1)
        (fun _ i => by simp [under])
    have d := sink_separation hb tb sinkB (sink_parent hb tb sinkB dt) ba cut
    exact .inl ⟨d,test.resolve_left fun h =>
      dt (intersect_t hG bt ta (fun ht => tb (mem_sdiff.mp ht).1) d h)⟩

private theorem reduced_B_nondescendant (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : t ∉ ancestors G (R 3) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  intro h
  obtain ⟨b,hb,p,hs⟩ := desc_sink hG tb h
  apply red.2 b hb
  apply terminal_B_drop hG hr hv red hb
  intro c hc e
  obtain ⟨v,hv',cv⟩ := anc_iff_reaches.mp hc
  have ca : c ∈ ancestors G (insert t (insert y (R 3))) := by
    apply anc_trans cv
    rcases mem_insert.mp hv' with rfl | hv'
    · exact ancSelf _ _ (mem_insert_self _ _)
    rcases mem_insert.mp hv' with rfl | hv'
    · exact ancSelf _ _ (mem_insert_of_mem (mem_insert_self _ _))
    exact reduced_ancestry hG hr hv red v hv'
  obtain ⟨v,hv',q⟩ := anc_iff_reaches.mp ca
  by_cases eq : v = y
  · subst v
    exact no_baseline_on_causal_path hG hr hv hb p (q.head e)
  exact hs c (anc_iff_reaches.mpr ⟨v,by simpa [eq] using hv',q⟩) e

open IdTheory.SetTools.Binary

-- At a sink treatment, eliminate irrelevant members of B before using
-- the binary pole test. Restore them by conditional independence.
private theorem baseline_test {Z : Finset (Fin n)} (hg : Acyclic G)
    (ty : t ≠ y) (ht : t ∉ Z) (hy : y ∉ Z)
    (ho : ∀ i, t ∉ G i) (hv : Inverse.Good G t y Z) :
    (∀ (M : Net G) (x : FD.X n), cond M.joint {t} Z x = cond M.joint {t} ∅ x) ∨
    DSep G {t} {y} Z := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ k ∈ Z, DSep G {t} {k} (Z.erase k)
    · obtain ⟨k,hk,hd⟩ := h
      have ht' : t ∉ Z.erase k := fun h => ht (mem_of_mem_erase h)
      have hy' : y ∉ Z.erase k := fun h => hy (mem_of_mem_erase h)
      have g : Inverse.Good G t y (Z.erase k) := by
        intro M x
        rw [← Inverse.read hg ht', ← hv M x, ← Inverse.read hg ht]
        have del := Shape20.dropB hg M (A := ∅) (B := Z.erase k) (k := k)
          (by simp) (ne_of_mem_of_not_mem hk ht) (ne_of_mem_of_not_mem hk hy)
          (by simpa using ht')
          (.inr (.inl ⟨by simpa using hd,hd⟩)) x
        rw [insert_erase hk] at del
        exact del.symm
      rcases ih _ (erase_ssubset hk) ht' hy' g with p|p
      · left
        intro M x
        have a := markov hg M hd x
        rw [singleton_union,insert_erase hk] at a
        exact a.trans (p M x)
      · right
        simpa only [insert_erase hk] using FD.addCond hg p (.inl hd)
    by_cases he : Z.Nonempty
    · exact .inr (Inverse.sinkT (q := t) hg ht ty ho hv (fun i hi hi' => h ⟨i,hi,hi'⟩) he)
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact .inl (fun _ _ => rfl)

-- In the graph with outgoing treatment edges cut, all of A may be
-- eliminated using the first alternative of its removal rule.
private theorem empty_value (hg : Acyclic G) (ab : Disjoint A B)
    (ta : t ∉ A) (tb : t ∉ B) (ya : y ∉ A)
    (d : DSep G {t} A B) (M : Net G) (x : FD.X n) :
    actual M.joint t y A B x = Inverse.score M.joint t y B x := by
  induction A using Finset.induction_on with
  | empty => exact Inverse.read hg tb M x
  | @insert a A ha ih =>
    obtain ⟨hb,ab⟩ := disjoint_insert_left.mp ab
    simp only [mem_insert,not_or] at ta ya
    have dv : DSep G {t} {a} (A ∪ B) :=
      sep_weak_union_cond (show DSep G {t} ({a} ∪ A) B by rwa [singleton_union])
    rw [dropA hg M (by simp [ha,hb]) (Ne.symm ta.1) (Ne.symm ya.1) (by simp [ta.2,tb]) (.inl dv)]
    exact ih ab ta.2 ya.2 (sep_restrict (fun _ => Subset.rfl) Subset.rfl (subset_insert _ _) d)

private theorem compose_given (hg : Acyclic G) {X Y Z W : Finset (Fin n)}
    (h : DSep G X Y W) (e : DSep G X Z W) : DSep G X (Y ∪ Z) W := by
  apply complete hg
  intro i hi j hj M
  have d : DSep G {i} {j} W := by
    rcases mem_union.mp hj with hj|hj
    · exact sep_restrict (fun _ => Subset.rfl) (singleton_subset_iff.mpr hi)
        (singleton_subset_iff.mpr hj) h
    · exact sep_restrict (fun _ => Subset.rfl) (singleton_subset_iff.mpr hi)
        (singleton_subset_iff.mpr hj) e
  have q := markov hg M d (nil _)
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

private theorem reduced_criterion (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : C.HoldsSets G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have pre := reduced_B_nondescendant hg hr hv red
  have da := treatment_separation hg hr hv red
  have barSep := randomized_treatment_separation hg hr hv pre
  by_cases h : DSep G {t} (R 3) ∅
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    simpa [Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
      using And.intro h (And.intro da.symm barSep)
  let K := under G {t}
  have sub : K.Sub G := FD.underSub _ _
  have hk := acyclic_subgraph hg sub
  have valid : SetFormula.ValidAll K (F.bindSets R) t y := fun card => (hv card).anti sub
  have inv : Inverse.Good K t y (R 3) := by
    intro M x
    rw [← empty_value hk ab ta tb ya da,← valid (fun _ => 2) M x,readF hr]
  have dy : DSep K {t} {y} (R 3) := by
    rcases baseline_test hk ty tb yb (by simp [K,under]) inv with u|u
    · exact (h (uncutTreatment hg (by simpa using pre) (FD.constantCond hk tb u))).elim
    · exact u
  have sy : DSep K {t} {y} (R 2 ∪ R 3) :=
    sep_weak_union_cond (compose_given hk dy da)
  have cy := FD.combine hg ty (by simp [ta,tb]) sy barSep
  apply Or.inr
  apply Or.inl
  simpa [Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,K] using
    (show DSep G {y} {t} (R 2 ∪ R 3) ∧ t ∉ ancestors G (R 3) ∧
      DSep (under G {t}) {t} {y} (R 3) from ⟨cy.symm,pre,dy⟩)

end Obstacles
end
end Boundary

theorem necessary : Formula.SetNecessary F H := by
  apply necessary_of_terminal
  intro n G hg R t y hr hv red
  left
  apply Boundary.reduced_criterion hg hr hv
  constructor
  · intro v hv'
    exact not_or.mp (fun d => red 0 v hv' ((dropA_iff G hr v).mpr d))
  · intro v hv' d
    exact red 1 v hv' ((dropB_iff G hr v).mpr d)

end IdTheory.Discovered.Shape20

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape20.F IdTheory.Discovered.Shape20.H :=
  IdTheory.Discovered.Shape20.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape20.F IdTheory.Discovered.Shape20.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape20.necessary

#print axioms IdTheory.Discovered.Shape20.necessary
