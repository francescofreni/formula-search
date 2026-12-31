import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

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
-- The auxiliary shape and its proof for sets, adapted from SetShape18.
-- Its conditions here carry the prefix of the first step.
private def F18 : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3}))))))
section GraphLemmas
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {t y : ι} {X D : Finset ι}

-- Iteration of an expanding operation reaches a fixed point in at most
-- as many steps as there are vertices.
private theorem iter_closed (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) : f (f^[Fintype.card ι] S) ⊆ f^[Fintype.card ι] S := by
  suffices h : ∀ n : ℕ, ∀ U : Finset ι, Fintype.card ι ≤ n + U.card →
      f (f^[n] U) ⊆ f^[n] U from h _ S (by omega)
  intro n
  induction n with
  | zero =>
    intro U h
    change f U ⊆ U
    by_contra he
    have := card_lt_card (show U ⊂ f U from ⟨hf U, he⟩)
    have := card_le_univ (f U)
    omega
  | succ n ih =>
    intro U h
    rw [Function.iterate_succ_apply]
    by_cases he : f U ⊆ U
    · have eq := Subset.antisymm he (hf U)
      rw [eq, Function.iterate_fixed eq]
      exact he
    · have := card_lt_card (show U ⊂ f U from ⟨hf U, he⟩)
      exact ih (f U) (by omega)

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_start (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

private theorem anc_start (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  iter_start (addParents G) (fun _ => subset_union_left) S _

private theorem anc_par {i j : ι} (hi : i ∈ ancestors G X) (hj : j ∈ G i) :
    j ∈ ancestors G X :=
  iter_closed (addParents G) (fun _ => subset_union_left) X
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩))

private theorem anc_ind {P : ι → Prop} (start : ∀ i ∈ X, P i)
    (step : ∀ i j, P i → j ∈ G i → P j) {k : ι} (hk : k ∈ ancestors G X) :
    P k := by
  unfold ancestors at hk
  generalize Fintype.card ι = n at hk
  induction n generalizing k with
  | zero => exact start k hk
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hk
    rcases mem_union.mp hk with h | h
    · exact ih h
    obtain ⟨i, hi, hp⟩ := (mem_filter.mp h).2
    exact step i k (ih hi) hp

private theorem anc_sub (h : H.Sub G) (S : Finset ι) :
    ancestors H S ⊆ ancestors G S := by
  intro i hi
  exact anc_ind (P := fun j => j ∈ ancestors G S) (fun _ hj => anc_start G _ hj)
    (fun j _ hj hp => anc_par hj (h j hp)) hi

omit [Fintype ι] in
private theorem bar_sub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

private def reached (G : Graph ι) (A D S : Finset ι) :=
  (addNeighbours G A D)^[Fintype.card ι] (S \ D)

private theorem reach_start {A S : Finset ι} {i : ι} (h : i ∈ S) (hd : i ∉ D) :
    i ∈ reached G A D S :=
  iter_start (addNeighbours G A D) (fun _ => subset_union_left) (S \ D)
    (Fintype.card ι) (mem_sdiff.mpr ⟨h, hd⟩)

private theorem reach_step {A S : Finset ι} {i j : ι} (h : i ∈ reached G A D S)
    (hd : j ∉ D) (he : moralAdj G A i j) : j ∈ reached G A D S := by
  apply iter_closed (addNeighbours G A D) (fun _ => subset_union_left) (S \ D)
  unfold addNeighbours
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ j, hd, i, h, he⟩)

private theorem reach_ind {A S : Finset ι} {P : ι → Prop}
    (start : ∀ i ∈ S, i ∉ D → P i)
    (step : ∀ i j, P i → j ∉ D → moralAdj G A i j → P j)
    {k : ι} (hk : k ∈ reached G A D S) : P k := by
  unfold reached at hk
  generalize Fintype.card ι = n at hk
  induction n generalizing k with
  | zero =>
    change k ∈ S \ D at hk
    exact start k (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hk
    unfold addNeighbours at hk
    rcases mem_union.mp hk with h | h
    · exact ih h
    obtain ⟨hd, i, hi, he⟩ := (mem_filter.mp h).2
    exact step i k (ih hi) hd he

omit [Fintype ι] [DecidableEq ι] in
private theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ U V, U ⊆ V → f U ⊆ g V) {U V : Finset ι} (hUV : U ⊆ V) (k : ℕ) :
    (f^[k]) U ⊆ (g^[k]) V := by
  induction k with
  | zero => exact hUV
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using h _ _ ih

private theorem addParents_subset {G H : Graph ι} (hGH : G.Sub H)
    {U V : Finset ι} (hUV : U ⊆ V) : addParents G U ⊆ addParents H V := by
  intro i hi
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi ⊢
  rcases hi with hi | ⟨j, hj, hij⟩
  · exact Or.inl (hUV hi)
  · exact Or.inr ⟨j, hUV hj, hGH j hij⟩

private theorem dsepDir_restrict {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z X' Y' Z' : Finset ι} (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (ha : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) (h : DSepDir H X Y Z) :
    DSepDir G X' Y' Z' := by
  have hanc : ancestors G (X' ∪ Y' ∪ Z') ⊆ ancestors H (X ∪ Y ∪ Z) :=
    iterate_subset (fun _ _ => addParents_subset hGH) ha _
  have hdiff (U V : Finset ι) (hUV : U ⊆ V) : U \ Z' ⊆ V \ Z :=
    fun _ hi => mem_sdiff.mpr ⟨hUV (mem_sdiff.mp hi).1, fun h => (mem_sdiff.mp hi).2 (hz h)⟩
  have hstep (U V : Finset ι) (hUV : U ⊆ V) :
      addNeighbours G (ancestors G (X' ∪ Y' ∪ Z')) Z' U ⊆
        addNeighbours H (ancestors H (X ∪ Y ∪ Z)) Z V := by
    intro j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨hjz, i, hi, hia, hja, he⟩
    · exact Or.inl (hUV hj)
    · refine Or.inr ⟨fun hj => hjz (hz hj), i, hUV hi, hanc hia, hanc hja, ?_⟩
      rcases he with he | he | ⟨c, hc, hi, hj⟩
      · exact Or.inl (hGH i he)
      · exact Or.inr (Or.inl (hGH j he))
      · exact Or.inr (Or.inr ⟨c, hanc hc, hGH c hi, hGH c hj⟩)
  exact h.mono (iterate_subset hstep (hdiff _ _ hx) _) (hdiff _ _ hy)

private theorem dsep_restrict {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z X' Y' Z' : Finset ι} (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (ha : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) (h : DSep H X Y Z) :
    DSep G X' Y' Z' :=
  ⟨dsepDir_restrict hGH hx hy hz ha h.1,
    dsepDir_restrict hGH hy hx hz (by simpa only [union_comm Y' X', union_comm Y X] using ha) h.2⟩

private theorem dsep_bar_of_dsep {G : Graph ι} {X Y Z : Finset ι}
    (h : DSep G X Y Z) (S : Finset ι) : DSep (bar G S) X Y Z :=
  dsep_restrict (bar_sub G S) Subset.rfl Subset.rfl Subset.rfl Subset.rfl h


-- In the ancestral moral graph, cutting the incoming edges of Z
-- isolates each of its members if none is ancestral to U or K.
private theorem isolated {Z U K : Finset ι}
    (hu : Disjoint Z (ancestors G U)) (hk : Disjoint Z (ancestors G K)) :
    DSep (bar G Z) U Z K := by
  let J := bar G Z
  let A := ancestors J (U ∪ Z ∪ K)
  have root {i} (hi : i ∈ Z) : J i = ∅ := by simp [J, bar, hi]
  have noc {c} (hc : c ∈ A) {i} (hi : i ∈ Z) : i ∉ J c := by
    have part : c ∈ Z ∨ c ∈ ancestors G U ∨ c ∈ ancestors G K := by
      refine anc_ind (G := J) (X := U ∪ Z ∪ K)
        (P := fun v => v ∈ Z ∨ v ∈ ancestors G U ∨ v ∈ ancestors G K) ?_ ?_ hc
      · intro v hv
        rcases mem_union.mp hv with h | h
        · rcases mem_union.mp h with h | h
          · exact .inr (.inl (anc_start G _ h))
          · exact .inl h
        · exact .inr (.inr (anc_start G _ h))
      · rintro v w (hv | hv | hv) hp
        · rw [root hv] at hp
          exact (notMem_empty w hp).elim
        · exact .inr (.inl (anc_par hv (bar_sub G Z v hp)))
        · exact .inr (.inr (anc_par hv (bar_sub G Z v hp)))
    intro he
    rcases part with h | h | h
    · rw [root h] at he
      exact notMem_empty _ he
    · exact disjoint_left.mp hu hi (anc_par h (bar_sub G Z c he))
    · exact disjoint_left.mp hk hi (anc_par h (bar_sub G Z c he))
  have left {i j} (h : moralAdj J A i j) : i ∉ Z := by
    rintro hi
    rcases h with ⟨_, hj, hp | hp | ⟨c, hc, hp, _⟩⟩
    · rw [root hi] at hp
      exact notMem_empty _ hp
    · exact noc hj hi hp
    · exact noc hc hi hp
  have right {i j} (h : moralAdj J A i j) : j ∉ Z := by
    rintro hj
    rcases h with ⟨hi, _, hp | hp | ⟨c, hc, _, hp⟩⟩
    · exact noc hi hj hp
    · rw [root hj] at hp
      exact notMem_empty _ hp
    · exact noc hc hj hp
  constructor
  · change Disjoint (reached J A K U) (Z \ K)
    apply disjoint_left.mpr
    intro k hr hm
    exact reach_ind (P := fun v => v ∉ Z)
      (fun _ hv _ hz => disjoint_left.mp hu hz (anc_start G _ hv))
      (fun _ _ _ _ he => right he) hr (mem_sdiff.mp hm).1
  · unfold DSepDir
    rw [union_comm Z U]
    change Disjoint (reached J A K Z) (U \ K)
    apply disjoint_left.mpr
    intro k hr hm
    have hz : k ∈ Z := reach_ind (P := fun v => v ∈ Z)
      (fun _ hv _ => hv) (fun _ _ hv _ he => (left he hv).elim) hr
    exact disjoint_left.mp hu hz (anc_start G _ (mem_sdiff.mp hm).1)

private theorem dsep_bar_of_not_ancestor {U : Finset ι}
    (h : t ∉ ancestors G U) : DSep (bar G {t}) U {t} ∅ :=
  isolated (disjoint_singleton_left.mpr h) (by simp)

private theorem through {A : Finset ι} (hta : t ∉ A)
    (h : t ∉ ancestors (under G A) {y}) :
    t ∉ ancestors (bar G A) {y} := by
  intro ht
  have aux : t ∈ A ∨ t ∈ ancestors (under G A) {y} := by
    refine anc_ind (P := fun i => i ∈ A ∨ i ∈ ancestors (under G A) {y}) ?_ ?_ ht
    · exact fun _ hi => Or.inr (anc_start _ _ hi)
    · intro i j hi hj
      by_cases e : j ∈ A
      · exact Or.inl e
      rcases hi with hi | hi
      · simp [bar, hi] at hj
      · exact Or.inr (anc_par hi (mem_sdiff.mpr ⟨bar_sub G A i hj, e⟩))
  exact aux.elim hta h

private theorem bar_aux (hx : t ∉ X) (hd : t ∉ ancestors G D) :
    t ∉ ancestors (bar G X) (X ∪ D) := by
  intro ht
  have aux : t ∈ X ∨ t ∈ ancestors G D := by
    refine anc_ind (P := fun i => i ∈ X ∨ i ∈ ancestors G D) ?_ ?_ ht
    · intro i hi
      exact (mem_union.mp hi).imp_right (fun e => anc_start G D e)
    · intro i j hi hj
      rcases hi with hi | hi
      · simp [bar, hi] at hj
      · exact Or.inr (anc_par hi (bar_sub G X i hj))
  exact aux.elim hx hd

private theorem drop_sep (hx : t ∉ X) (hy : t ∉ ancestors (bar G X) {y})
    (hd : t ∉ ancestors G D) :
    DSep (bar (bar G X) ({t} \ ancestors (bar G X) D)) {y} {t} (X ∪ D) := by
  have noD : t ∉ ancestors (bar G X) D := fun e => hd (anc_sub (bar_sub G X) D e)
  rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr noD)]
  exact isolated (disjoint_singleton_left.mpr hy)
    (disjoint_singleton_left.mpr (bar_aux hx hd))

-- Follow parents of T. Each ancestor is either ancestral to the controls,
-- or reachable from T without crossing a control in the moral graph.
private theorem no_reverse {S : Finset ι} (ht : t ∉ D) (hS : Disjoint S (ancestors G D))
    (hs : DSep (under G {t}) {t} S D) : Disjoint S (ancestors G {t}) := by
  let H := under G {t}
  let A := ancestors H ({t} ∪ S ∪ D)
  let R := reached H A D {t}
  have base : t ∈ A ∧ t ∈ R :=
    ⟨anc_start H _ (by simp), reach_start (mem_singleton_self t) ht⟩
  apply disjoint_left.mpr
  intro a has han
  have ha := disjoint_left.mp hS has
  have part : a ∈ ancestors G D ∨ (a ∈ A ∧ a ∈ R) := by
    refine anc_ind (P := fun i => i ∈ ancestors G D ∨ (i ∈ A ∧ i ∈ R)) ?_ ?_ han
    · intro i hi
      rw [mem_singleton.mp hi]
      exact Or.inr base
    · intro i j hi hj
      rcases hi with hi | ⟨hi, hr⟩
      · exact Or.inl (anc_par hi hj)
      by_cases jt : j = t
      · rw [jt]
        exact Or.inr base
      by_cases jd : j ∈ D
      · exact Or.inl (anc_start G _ jd)
      have hp : j ∈ H i := mem_sdiff.mpr ⟨hj, by simpa using jt⟩
      have hm : j ∈ A := anc_par hi hp
      exact Or.inr ⟨hm, reach_step hr jd ⟨hi, hm, Or.inl hp⟩⟩
  have dis : Disjoint R (S \ D) := hs.1
  exact disjoint_left.mp dis (part.resolve_left ha).2
    (mem_sdiff.mpr ⟨has, fun e => ha (anc_start G D e)⟩)

-- Transfer a separation by tracing paths in the two moral graphs. Only
-- edges with an unconditioned parent can contribute to such a path.
private theorem transfer_sep {X X' Y K K' : Finset ι}
    (h : DSep G X Y K) (hk : K ⊆ K')
    (start : ∀ i ∈ X', i ∉ K' →
      i ∈ reached G (ancestors G (X ∪ Y ∪ K)) K X)
    (edge : ∀ c ∈ ancestors H (X' ∪ Y ∪ K'), ∀ i ∈ H c, i ∉ K' →
      c ∈ ancestors G (X ∪ Y ∪ K) ∧ i ∈ G c) :
    DSep H X' Y K' := by
  let L := ancestors G (X ∪ Y ∪ K)
  let N := ancestors H (X' ∪ Y ∪ K')
  let R := reached G L K X
  have close {i j} (hi : i ∈ R) (ni : i ∉ K') (nj : j ∉ K')
      (e : moralAdj H N i j) : j ∈ R := by
    refine reach_step hi (fun z => nj (hk z)) ?_
    rcases e with ⟨ai, aj, p | p | ⟨c, ac, pi, pj⟩⟩
    · obtain ⟨a, q⟩ := edge i ai j p nj
      exact ⟨a, anc_par a q, .inl q⟩
    · obtain ⟨a, q⟩ := edge j aj i p ni
      exact ⟨anc_par a q, a, .inr (.inl q)⟩
    · obtain ⟨a, qi⟩ := edge c ac i pi ni
      have qj := (edge c ac j pj nj).2
      exact ⟨anc_par a qi, anc_par a qj, .inr (.inr ⟨c, a, qi, qj⟩)⟩
  have avoid (i) (hi : i ∈ Y) (ni : i ∉ K') : i ∉ R :=
    fun hr => disjoint_left.mp h.1 hr (mem_sdiff.mpr ⟨hi, fun z => ni (hk z)⟩)
  constructor
  · change Disjoint (reached H N K' X') (Y \ K')
    apply disjoint_left.mpr
    intro i hi hm
    have p : i ∈ R ∧ i ∉ K' := reach_ind (P := fun j => j ∈ R ∧ j ∉ K')
      (fun j hj nj => ⟨start j hj nj, nj⟩)
      (fun _ _ h nj e => ⟨close h.1 h.2 nj e, nj⟩) hi
    exact avoid i (mem_sdiff.mp hm).1 p.2 p.1
  · unfold DSepDir
    rw [union_comm Y X']
    change Disjoint (reached H N K' Y) (X' \ K')
    apply disjoint_left.mpr
    intro i hi hm
    have p : i ∉ R ∧ i ∉ K' := by
      refine reach_ind (P := fun j => j ∉ R ∧ j ∉ K')
        (fun j hj nj => ⟨avoid j hj nj, nj⟩) ?_ hi
      rintro j k ⟨hj, nj⟩ nk ⟨aj, ak, e⟩
      refine ⟨fun hr => hj (close hr nk nj ⟨ak, aj, ?_⟩), nk⟩
      rcases e with e | e | ⟨c, a, p, q⟩
      · exact .inr (.inl e)
      · exact .inl e
      · exact .inr (.inr ⟨c, a, q, p⟩)
    exact p.1 (start i (mem_sdiff.mp hm).1 p.2)

-- Take the ancestors of t, stopping at the first control on each
-- backwards path. The new controls Z are all strictly earlier than t.
private theorem extra_controls {B : Finset ι} (hG : Acyclic G)
    (hn : t ∉ ancestors G B) :
    ∃ Z : Finset ι, Z ⊆ ancestors (bar G B) {t} ∧ Disjoint Z ({t} ∪ B) ∧
      t ∉ ancestors G (Z ∪ B) ∧ (∀ i ∈ insert t Z, G i ⊆ Z ∪ B) := by
  let U := ancestors (bar G B) {t}
  let Z := U \ ({t} ∪ B)
  obtain ⟨r, hr⟩ := hG
  have ht : t ∉ B := fun h => hn (anc_start G B h)
  have rank (i) (hi : i ∈ U) : i = t ∨ r i < r t := by
    refine anc_ind (P := fun j => j = t ∨ r j < r t)
      (fun j hj => .inl (mem_singleton.mp hj)) ?_ hi
    intro j k hj hk
    have e := hr j k (bar_sub G B j hk)
    exact .inr (hj.elim (fun he => he ▸ e) (fun h => lt_trans e h))
  refine ⟨Z, sdiff_subset, disjoint_sdiff.symm, ?_, ?_⟩
  · intro ha
    have p : r t < r t ∨ t ∈ ancestors G B := by
      refine anc_ind (P := fun i => r i < r t ∨ i ∈ ancestors G B) ?_ ?_ ha
      · intro i hi
        rcases mem_union.mp hi with hi | hi
        · obtain ⟨hu, ne⟩ := mem_sdiff.mp hi
          exact .inl ((rank i hu).resolve_left fun e => ne (mem_union_left _ (mem_singleton.mpr e)))
        · exact .inr (anc_start G B hi)
      · intro i j hi hj
        exact hi.imp (lt_trans (hr i j hj)) (fun h => anc_par h hj)
    exact p.elim (lt_irrefl _) hn
  · intro i hi j hj
    have hu : i ∈ U ∧ i ∉ B := by
      rcases mem_insert.mp hi with rfl | h
      · exact ⟨anc_start _ _ (mem_singleton_self _), ht⟩
      · exact ⟨(mem_sdiff.mp h).1, fun e => (mem_sdiff.mp h).2 (mem_union_right _ e)⟩
    have hji := hr i j hj
    have hlt : r j < r t :=
      (rank i hu.1).elim (fun he => he ▸ hji) (fun h => lt_trans hji h)
    by_cases hb : j ∈ B
    · exact mem_union_right _ hb
    refine mem_union_left _ (mem_sdiff.mpr ⟨anc_par hu.1 (by simpa [bar, hu.2] using hj), ?_⟩)
    exact fun h => (mem_union.mp h).elim (fun e => (ne_of_lt hlt) (congrArg r (mem_singleton.mp e))) hb

-- Every added control is reachable from t in the graph with outgoing
-- edges of t removed, without passing through B. Conditioning on t in G
-- blocks every moral edge that would use one of those outgoing edges.
private theorem back_controls {A B Z : Finset ι}
    (ht : t ∉ B) (hab : Disjoint A B)
    (hs : DSep (under G {t}) {t} A B)
    (hz : Z ⊆ ancestors (bar G B) {t}) (hzb : Disjoint Z B) :
    Disjoint Z A ∧ DSep G A Z ({t} ∪ B) ∧ DSep (under G {t}) {t} A (Z ∪ B) := by
  let J := under G {t}
  let L := ancestors J ({t} ∪ A ∪ B)
  let R := reached J L B {t}
  have base : t ∈ L ∧ t ∈ R :=
    ⟨anc_start J _ (by simp), reach_start (mem_singleton_self t) ht⟩
  have up {i j} (hi : i ∈ L) (hp : j ∈ G i) : j ∈ L := by
    by_cases e : j = t
    · exact e.symm ▸ base.1
    exact anc_par hi (mem_sdiff.mpr ⟨hp, mt mem_singleton.mp e⟩)
  have control (i) (hi : i ∈ Z) : i ∈ L ∧ i ∈ R := by
    have p : i ∈ L ∧ (i ∉ B → i ∈ R) := by
      refine anc_ind (P := fun k => k ∈ L ∧ (k ∉ B → k ∈ R)) ?_ ?_ (hz hi)
      · intro k hk
        rw [mem_singleton.mp hk]
        exact ⟨base.1, fun _ => base.2⟩
      · rintro k j ⟨hk, hr⟩ hp
        have nk : k ∉ B := by
          intro h
          simp [bar, h] at hp
        have h' := bar_sub G B k hp
        have hj := up hk h'
        refine ⟨hj, fun nj => ?_⟩
        by_cases e : j = t
        · exact e.symm ▸ base.2
        exact reach_step (hr nk) nj ⟨hk, hj, .inl (mem_sdiff.mpr ⟨h', mt mem_singleton.mp e⟩)⟩
    exact ⟨p.1, p.2 (disjoint_left.mp hzb hi)⟩
  have ha : A ⊆ L := fun _ h => anc_start J _ (mem_union_left _ (mem_union_right _ h))
  have hb : B ⊆ L := fun _ h => anc_start J _ (mem_union_right _ h)
  have htz : ({t} : Finset ι) ⊆ L := singleton_subset_iff.mpr base.1
  have hzl : Z ⊆ L := fun i hi => (control i hi).1
  refine ⟨disjoint_left.mpr ?_, DSep.symm ?_, ?_⟩
  · intro i hi ai
    exact disjoint_left.mp hs.1 (control i hi).2 (mem_sdiff.mpr ⟨ai, disjoint_left.mp hab ai⟩)
  · refine transfer_sep hs subset_union_right (fun i hi _ => (control i hi).2) ?_
    intro c hc i hi ni
    have sub : Z ∪ A ∪ ({t} ∪ B) ⊆ L :=
      union_subset (union_subset hzl ha) (union_subset htz hb)
    exact ⟨anc_ind (P := fun j => j ∈ L) (fun _ h => sub h) (fun _ _ => up) hc,
      mem_sdiff.mpr ⟨hi, fun e => ni (mem_union_left _ e)⟩⟩
  · refine transfer_sep hs subset_union_right
      (fun i hi _ => reach_start hi (by rw [mem_singleton.mp hi]; exact ht)) ?_
    intro c hc i hi _
    have sub : {t} ∪ A ∪ (Z ∪ B) ⊆ L :=
      union_subset (union_subset htz ha) (union_subset hzl hb)
    exact ⟨anc_ind (P := fun j => j ∈ L) (fun _ h => sub h)
      (fun _ _ h p => anc_par h p) hc, hi⟩

-- Restoring the incoming edges of t can add ancestors to the moral
-- graph. All new vertices, and all parents of t, are conditioned on.
private theorem restore_incoming {A B Z Y : Finset ι}
    (hp : ∀ i ∈ insert t Z, G i ⊆ Z ∪ B)
    (hs : DSep (bar G {t}) {t} Y (A ∪ B)) :
    DSep G {t} Y (A ∪ (Z ∪ B)) := by
  let J := bar G {t}
  let L := ancestors J ({t} ∪ Y ∪ (A ∪ B))
  have hb : B ⊆ L := fun _ h => anc_start J _ (mem_union_right _ (mem_union_right _ h))
  have keep {c i} (nc : c ∉ insert t Z) (hi : i ∈ G c) : i ∈ J c := by
    have ne : c ≠ t := fun e => nc (mem_insert.mpr (.inl e))
    simpa [J, bar, ne] using hi
  have cover (c) (hc : c ∈ ancestors G ({t} ∪ Y ∪ (A ∪ (Z ∪ B)))) :
      c ∈ L ∨ c ∈ insert t Z := by
    refine anc_ind (P := fun i => i ∈ L ∨ i ∈ insert t Z) ?_ ?_ hc
    · intro i hi
      by_cases hz : i ∈ Z
      · exact .inr (mem_insert_of_mem hz)
      apply Or.inl
      apply anc_start
      simp only [mem_union] at hi ⊢
      tauto
    · intro i j hj he
      by_cases h : i ∈ insert t Z
      · exact (mem_union.mp (hp i h he)).elim (fun e => .inr (mem_insert_of_mem e))
          (fun e => .inl (hb e))
      exact .inl (anc_par (hj.resolve_right h) (keep h he))
  have sub : A ∪ B ⊆ A ∪ (Z ∪ B) := union_subset_union Subset.rfl subset_union_right
  refine transfer_sep hs sub (fun i hi ni => reach_start hi (fun h => ni (sub h))) ?_
  intro c hc i hi ni
  have nc : c ∉ insert t Z := fun e => ni (mem_union_right _ (hp c e hi))
  exact ⟨(cover c hc).resolve_right nc, keep nc hi⟩

end GraphLemmas

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Sum over S first, keeping the assignment outside S fixed. -/
private theorem split_sum {S U : Finset ι} (h : Disjoint S U)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (S ∪ U) x, f z =
      ∑ w ∈ off U x, ∑ z ∈ off S w, f z := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, sum_off_insert (by simp [hi, h.1] : i ∉ S ∪ U), ih h.2]
    exact sum_congr rfl fun w _ => (sum_off_insert hi w f).symm

private theorem sum_margin (P : (∀ j, V j) → ℝ) {S U : Finset ι}
    (h : Disjoint S U) (x : ∀ j, V j) :
    ∑ z ∈ off S x, marg P (S ∪ U) z = marg P U x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert P (show i ∉ S ∪ U by simp [hi, h.1])]
    exact ih h.2

private theorem agree {S U : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (h : Disjoint S U) : ∀ i ∈ U, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i fun hs => disjoint_left.mp h hs hi

private theorem normal (P : (∀ j, V j) → ℝ) {S U : Finset ι}
    (h : Disjoint S U) (x : ∀ j, V j) (hp : 0 < marg P U x) :
    ∑ z ∈ off S x, cond P S U z = 1 := by
  calc
    _ = ∑ z ∈ off S x, marg P (S ∪ U) z / marg P U x := by
      refine sum_congr rfl fun z hz => ?_
      rw [cond, marg_congr P U (agree hz h)]
    _ = 1 := by rw [← sum_div, sum_margin P h, div_self hp.ne']

private theorem chain (P : (∀ j, V j) → ℝ) (S U K : Finset ι)
    (z : ∀ j, V j) (hp : 0 < marg P (S ∪ K) z) :
    cond P S K z * cond P U (S ∪ K) z = cond P (U ∪ S) K z := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg P K z), mul_div_mul_left _ _ hp.ne']

private theorem total (P : (∀ j, V j) → ℝ) {S U K : Finset ι}
    (hsu : Disjoint S U) (hsk : Disjoint S K) (x : ∀ j, V j)
    (hp : ∀ z ∈ off S x, 0 < marg P (S ∪ K) z) :
    ∑ z ∈ off S x, cond P S K z * cond P U (S ∪ K) z = cond P U K x := by
  calc
    _ = ∑ z ∈ off S x, marg P (S ∪ (U ∪ K)) z / marg P K x := by
      refine sum_congr rfl fun z hz => ?_
      rw [chain P S U K z (hp z hz), cond, union_comm U S, union_assoc,
        marg_congr P K (agree hz hsk)]
    _ = _ := by rw [← sum_div, sum_margin P (disjoint_union_right.mpr ⟨hsu,hsk⟩), cond]

variable {G : Graph ι} (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)

private theorem positive (K : Finset ι) (z : ∀ j, V j) :
    0 < marg M.joint K z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos ∅ K z

private theorem obsChain (S U K : Finset ι) (z : ∀ j, V j) :
    cond M.joint S K z * cond M.joint U (S ∪ K) z = cond M.joint (U ∪ S) K z :=
  chain _ _ _ _ _ (positive M _ _)

include dc hG

private theorem observe {U S K : Finset ι} (hus : Disjoint U S)
    (huk : Disjoint U K) (hsk : Disjoint S K) (h : DSep G U S K)
    (z : ∀ i, V i) :
    cond M.joint U (S ∪ K) z = cond M.joint U K z := by
  have e := dc.rule1 G hG M ∅ U S K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hus huk hsk (by simpa using h)
  simpa only [M.doJoint_empty] using e

private theorem exchange {U T K : Finset ι} (hut : Disjoint U T)
    (huk : Disjoint U K) (htk : Disjoint T K) (h : DSep (under G T) U T K)
    (z : ∀ i, V i) :
    cond M.joint U (T ∪ K) z = cond (M.doJoint T z) U K z := by
  have e := dc.rule2 G hG M ∅ U T K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hut huk htk (by simpa using h)
  simpa only [M.doJoint_empty, empty_union] using e

private theorem ignoreAction {U T K : Finset ι} (hut : Disjoint U T)
    (huk : Disjoint U K) (htk : Disjoint T K)
    (h : DSep (bar G (T \ ancestors G K)) U T K)
    (z : ∀ i, V i) :
    cond (M.doJoint T z) U K z = cond M.joint U K z := by
  have e := dc.rule3 G hG M ∅ U T K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hut huk htk (by simpa only [bar_empty, empty_union] using h)
  simpa only [M.doJoint_empty, empty_union] using e

private theorem unaffected {U : Finset ι} {t : ι} (h : t ∉ ancestors G U)
    (z : ∀ j, V j) :
    cond (M.doJoint {t} z) U ∅ z = cond M.joint U ∅ z := by
  apply ignoreAction dc hG M _ (by simp) (by simp)
  · simpa using dsep_bar_of_not_ancestor h
  · exact disjoint_singleton_right.mpr fun ht => h (anc_start G U ht)

end Probability

section Elimination

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

private noncomputable def weight (T A B : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond M.joint B ∅ z * cond M.joint A (T ∪ B) z

private noncomputable def value (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M T A B z * cond M.joint Y (A ∪ B) z

private theorem weight_const {T A B Z : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off Z x) (hzt : Disjoint Z T) (hza : Disjoint Z A)
    (hzb : Disjoint Z B) : weight M T A B z = weight M T A B x := by
  unfold weight
  rw [cond_congr M.joint B ∅ (agree hz (by simpa using hzb)),
      cond_congr M.joint A (T ∪ B) (agree hz
        (disjoint_union_right.mpr ⟨hza, disjoint_union_right.mpr ⟨hzt, hzb⟩⟩))]

/-- If the extra weight is the conditional of Z given A and B, use
total probability. If the outcome ignores Z, use normalization instead. -/
private theorem contract {T Y A B A' B' Z K : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y)
    (hza : Disjoint Z A) (hzb : Disjoint Z B) (hzk : Disjoint Z K)
    (hu : A' ∪ B' = Z ∪ (A ∪ B))
    (hw : ∀ z, weight M T A' B' z = weight M T A B z * cond M.joint Z K z)
    (h : (∀ z, cond M.joint Z K z = cond M.joint Z (A ∪ B) z) ∨
         (∀ z, cond M.joint Y (Z ∪ (A ∪ B)) z = cond M.joint Y (A ∪ B) z))
    (x : ∀ j, V j) : value M T Y A' B' x = value M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza, hzb⟩
  unfold value
  rw [hu, split_sum hzab]
  refine sum_congr rfl fun w _ => ?_
  calc
    _ = weight M T A B w * ∑ z ∈ off Z w,
        cond M.joint Z K z * cond M.joint Y (Z ∪ (A ∪ B)) z := by
      rw [mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [hw, weight_const M hz hzt hza hzb, mul_assoc]
    _ = _ := by
      congr 1
      rcases h with hc | hy
      · simp only [hc]
        exact total M.joint hzy hzab w fun _ _ => positive M _ _
      · have he (z) (hz : z ∈ off Z w) :
            cond M.joint Y (Z ∪ (A ∪ B)) z = cond M.joint Y (A ∪ B) w :=
          (hy z).trans (cond_congr _ _ _ (agree hz (disjoint_union_right.mpr ⟨hzy,hzab⟩)))
        conv_rhs => rw [← one_mul (cond M.joint Y (A ∪ B) w),
          ← normal M.joint hzk w (positive M _ _), sum_mul]
        exact sum_congr rfl fun z hz => by rw [he z hz]

private theorem expandA (T A B Z : Finset ι) (z : ∀ j, V j) :
    weight M T (Z ∪ A) B z =
      weight M T A B z * cond M.joint Z (T ∪ (A ∪ B)) z := by
  unfold weight
  rw [mul_assoc, union_left_comm T A B, obsChain]

private theorem expandB (T A B Z : Finset ι)
    (ha : ∀ z, cond M.joint A (Z ∪ (T ∪ B)) z = cond M.joint A (T ∪ B) z)
    (z : ∀ j, V j) :
    weight M T A (Z ∪ B) z = weight M T A B z * cond M.joint Z B z := by
  have e := obsChain M B Z ∅ z
  rw [union_empty] at e
  unfold weight
  rw [union_left_comm T Z B, ha, ← e, mul_right_comm]

private theorem moveB (T A B Z : Finset ι)
    (hc : ∀ z, cond M.joint Z (T ∪ B) z = cond M.joint Z B z)
    (Y : Finset ι) (x : ∀ j, V j) :
    value M T Y A (Z ∪ B) x = value M T Y (Z ∪ A) B x := by
  unfold value
  rw [union_left_comm A Z B, union_assoc Z A B]
  refine sum_congr rfl fun z _ => ?_
  congr 1
  have e := obsChain M B Z ∅ z
  rw [union_empty] at e
  unfold weight
  rw [union_left_comm T Z B, ← e, ← hc, mul_assoc, obsChain, union_comm A Z]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem dropA {T Y A B Z : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (ht : Disjoint T (A ∪ B)) (hy : Disjoint Y (A ∪ B))
    (hd : DSep G T Z (A ∪ B) ∨ DSep G Y Z (A ∪ B))
    (x : ∀ j, V j) : value M T Y (Z ∪ A) B x = value M T Y A B x := by
  have hz := disjoint_union_right.mpr ⟨hza,hzb⟩
  refine contract M hzt hzy hza hzb (disjoint_union_right.mpr ⟨hzt,hz⟩)
    (union_assoc Z A B) (expandA M T A B Z) ?_ x
  exact hd.imp (fun h => observe dc hG M hzt hz ht h.symm)
    (fun h => observe dc hG M hzy.symm hy hz h)

private theorem dropB {T Y A B Z : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hy : Disjoint Y (A ∪ B))
    (hd : (DSep G A Z B ∧ DSep G A Z (T ∪ B)) ∨
          (DSep G A Z (T ∪ B) ∧ DSep G Y Z (A ∪ B)) ∨
          (DSep G T Z (A ∪ B) ∧ DSep G T Z B) ∨
          (DSep G T Z B ∧ DSep G Y Z (A ∪ B)))
    (x : ∀ j, V j) : value M T Y A (Z ∪ B) x = value M T Y A B x := by
  have first (ha : DSep G A Z (T ∪ B)) (h : DSep G A Z B ∨ DSep G Y Z (A ∪ B)) :
      value M T Y A (Z ∪ B) x = value M T Y A B x := by
    have ea := observe dc hG M hza.symm (disjoint_union_right.mpr ⟨hta.symm,hab⟩)
      (disjoint_union_right.mpr ⟨hzt,hzb⟩) ha
    refine contract M hzt hzy hza hzb hzb (union_left_comm A Z B)
      (expandB M T A B Z ea) ?_ x
    exact h.imp (fun hs z => (observe dc hG M hza hzb hab hs.symm z).symm)
      (fun hs => observe dc hG M hzy.symm hy (disjoint_union_right.mpr ⟨hza,hzb⟩) hs)
  have second (ht : DSep G T Z B) (h : DSep G T Z (A ∪ B) ∨ DSep G Y Z (A ∪ B)) :
      value M T Y A (Z ∪ B) x = value M T Y A B x := by
    rw [moveB M T A B Z (observe dc hG M hzt hzb htb ht.symm)]
    exact dropA M dc hG hzt hzy hza hzb (disjoint_union_right.mpr ⟨hta,htb⟩) hy h x
  rcases hd with ⟨h,ha⟩ | ⟨ha,h⟩ | ⟨h,ht⟩ | ⟨ht,h⟩
  · exact first ha (.inl h)
  · exact first ha (.inr h)
  · exact second ht (.inl h)
  · exact second ht (.inr h)

end Elimination

section Identification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

/-- Combine the first two factors into the joint on A and B, then
marginalize in the law under X. This includes X empty. -/
private theorem combineSum {f : (∀ j, V j) → ℝ} {X T Y A B : Finset ι}
    (hx : Disjoint (A ∪ B) X) (hy : Disjoint (A ∪ B) Y)
    (hb : ∀ z, cond M.joint B ∅ z = cond (M.doJoint X z) B ∅ z)
    (ha : ∀ z, cond M.joint A (T ∪ B) z = cond (M.doJoint X z) A B z)
    (ho : ∀ z, f z = cond (M.doJoint X z) Y (A ∪ B) z)
    (x : ∀ j, V j) :
    ∑ z ∈ off (A ∪ B) x, weight M T A B z * f z = cond (M.doJoint X x) Y ∅ x := by
  have fixX (z) (hz : z ∈ off (A ∪ B) x) :
      M.doJoint X z = M.doJoint X x := M.doJoint_congr X (agree hz hx)
  have ht := total (M.doJoint X x) hy (disjoint_empty_right _) x
    (fun z hz => by rw [← fixX z hz]; exact M.marg_doJoint_pos _ _ _)
  rw [union_empty] at ht
  rw [← ht]
  refine sum_congr rfl fun z hz => ?_
  have hc := chain (M.doJoint X z) B A ∅ z (M.marg_doJoint_pos _ _ _)
  rw [union_empty] at hc
  unfold weight
  rw [hb, ha, ho, hc, fixX z hz]

private theorem combine {X T Y A B : Finset ι}
    (hx : Disjoint (A ∪ B) X) (hy : Disjoint (A ∪ B) Y)
    (hb : ∀ z, cond M.joint B ∅ z = cond (M.doJoint X z) B ∅ z)
    (ha : ∀ z, cond M.joint A (T ∪ B) z = cond (M.doJoint X z) A B z)
    (ho : ∀ z, cond M.joint Y (A ∪ B) z = cond (M.doJoint X z) Y (A ∪ B) z)
    (x : ∀ j, V j) :
    value M T Y A B x = cond (M.doJoint X x) Y ∅ x := by
  exact combineSum M hx hy hb ha ho x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem noEffect {t y : ι} {A B : Finset ι}
    (hy : Disjoint {y} (A ∪ B)) (hn : t ∉ ancestors G {y})
    (ha : ∀ z, cond M.joint A ({t} ∪ B) z = cond M.joint A B z)
    (x : ∀ j, V j) :
    value M {t} {y} A B x = M.effect t y x := by
  rw [M.effect_eq_cond hG, unaffected dc hG M hn, ← M.doJoint_empty x]
  apply combine M (disjoint_empty_right _) hy.symm
  · intro z; rw [M.doJoint_empty]
  · intro z; rw [M.doJoint_empty, ha]
  · intro z; rw [M.doJoint_empty]

private theorem adjust {t y : ι} {A B : Finset ι}
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hab : Disjoint A B) (hy : Disjoint {y} (A ∪ B))
    (hn : t ∉ ancestors G B) (ha : DSep (under G {t}) {t} A B)
    (ho : DSep G {t} {y} (A ∪ B)) (x : ∀ j, V j) :
    value M {t} {y} A B x = M.effect t y x := by
  have ht := disjoint_union_right.mpr ⟨hta,htb⟩
  rw [M.effect_eq_cond hG]
  exact combine M ht.symm hy.symm (fun z => (unaffected dc hG M hn z).symm)
    (exchange dc hG M hta.symm hab htb ha.symm)
    (fun z => (ignoreAction dc hG M hty.symm hy ht (dsep_bar_of_dsep ho.symm _) z).symm) x

/-- After conditioning on T and A, B can be discarded. Then T can
also be discarded. Average over T to get the result given A and B. -/
private theorem outcome_eq {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (ho : DSep G T Y A) (hb : DSep G B Y (T ∪ A)) (x : ∀ j, V j) :
    cond M.joint Y (A ∪ B) x = cond M.joint Y A x := by
  have ht := disjoint_union_right.mpr ⟨hta,htb⟩
  have he (z) (hz : z ∈ off T x) :
      cond M.joint Y (T ∪ (A ∪ B)) z = cond M.joint Y A x := by
    rw [union_comm A B, union_left_comm T B A,
      observe dc hG M hyb (disjoint_union_right.mpr ⟨hty.symm,hya⟩)
        (disjoint_union_right.mpr ⟨htb.symm,hab.symm⟩) hb.symm,
      observe dc hG M hty.symm hya hta ho.symm]
    exact cond_congr _ _ _ (agree hz (disjoint_union_right.mpr ⟨hty,hta⟩))
  rw [← total M.joint hty ht x (fun _ _ => positive M _ _)]
  conv_rhs => rw [← one_mul (cond M.joint Y A x), ← normal M.joint ht x (positive M _ _), sum_mul]
  exact sum_congr rfl fun z hz => by rw [he z hz]

private theorem adjustWithoutB {t y : ι} {A B : Finset ι}
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (ha : DSep (under G {t}) {t} A ∅) (ho : DSep G {t} {y} A)
    (hb : DSep G B (A ∪ {y}) {t}) (x : ∀ j, V j) :
    value M {t} {y} A B x = M.effect t y x := by
  have hba : DSep G B A {t} := by
    refine dsep_restrict (fun _ => Subset.rfl) Subset.rfl subset_union_left Subset.rfl ?_ hb
    intro i hi
    simp only [mem_union] at hi ⊢
    tauto
  have hby : DSep G B {y} ({t} ∪ A) := by
    refine dsep_restrict (fun _ => Subset.rfl) Subset.rfl subset_union_right subset_union_left ?_ hb
    intro i hi
    simp only [mem_union] at hi ⊢
    tauto
  have ea (z) : cond M.joint A (B ∪ ({t} ∪ ∅)) z = cond M.joint A ({t} ∪ ∅) z := by
    rw [union_empty]
    exact observe dc hG M hab hta.symm htb.symm hba.symm z
  have ey (z) : cond M.joint {y} (B ∪ (A ∪ ∅)) z = cond M.joint {y} (A ∪ ∅) z := by
    rw [union_empty, union_comm B A]
    exact outcome_eq M dc hG hty hta htb hya hyb hab ho hby z
  have e := contract M htb.symm hyb.symm hab.symm (disjoint_empty_right _)
    (disjoint_empty_right _) (union_left_comm A B ∅)
    (expandB M {t} A ∅ B ea) (.inr ey) x
  rw [union_empty] at e
  rw [e]
  exact adjust M dc hG hty hta (by simp) (by simp)
    (by simpa using hya) (by simp) ha (by simpa using ho) x

end Identification

section Bindings
private def F7 : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2, 3}))))

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem evalValue (M : Model G V) (R : Fin 4 → Finset (Fin n)) (x : ∀ j, V j) :
    (F7.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F7, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, value, off, weight]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (cond _ (R 2) _ _)]

private theorem baseCase (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C_1_1.HoldsSets G R) (M : Model G V) (x : ∀ i, V i) :
    (F7.bindSets R).eval M.joint x = M.effect t y x := by
  have hty := hr.disjoint 0 1 (by decide)
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rw [hr.treatment, hr.outcome] at hty
  rw [hr.treatment] at hta htb
  rw [hr.outcome] at hya hyb
  have hy := disjoint_union_right.mpr ⟨hya,hyb⟩
  rw [evalValue, hr.treatment, hr.outcome]
  simp only [C_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hr.treatment, hr.outcome, mem_singleton, exists_eq_left] at hc
  rcases hc with ⟨hn,hs⟩ | ⟨hn,hs⟩ | ⟨_,hn,ha,ho⟩ | ⟨_,_,ha,ho,hb⟩
  · exact noEffect M dc hG hy hn (observe dc hG M hta.symm hab htb hs.symm) x
  · have e := dropA M dc hG hta.symm hya.symm (disjoint_empty_right _) hab
      (by simpa using htb) (by simpa using hyb) (.inr (by simpa using hs)) x
    rw [union_empty] at e
    rw [e]
    apply noEffect M dc hG (by simpa using hyb) hn
    intro z
    simp only [cond, empty_union, div_self (positive M _ z).ne']
  · exact adjust M dc hG hty hta htb hab hy hn ha ho x
  · exact adjustWithoutB M dc hG hty hta htb hya hyb hab ha ho hb x

private theorem removeBinding (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne h]
  refine ⟨?_, ?_, fun a b h => (hr.disjoint a b h).mono (sub a) (sub b)⟩
  · rw [remove, Function.update_of_ne ((by decide : ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ) i), hr.treatment]
  · rw [remove, Function.update_of_ne ((by decide : ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ) i), hr.outcome]

set_option maxHeartbeats 1000000 in
private theorem removeValue (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_1_1 i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F7.bindSets R).eval M.joint x = (F7.bindSets (remove R i v)).eval M.joint x := by
  rw [evalValue, evalValue]
  have ht := hr.disjoint 0 2 (by decide)
  have ht' := hr.disjoint 0 3 (by decide)
  have hy := hr.disjoint 1 2 (by decide)
  have hy' := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · change v ∈ R 2 at hv
    have hv' := singleton_subset_iff.mpr hv
    change value M (R 0) (R 1) (R 2) (R 3) x =
      value M (R 0) (R 1) (R 2 \ {v}) (R 3) x
    have e := dropA M dc hG (disjoint_of_subset_left hv' ht.symm)
      (disjoint_of_subset_left hv' hy.symm) (disjoint_sdiff (t := R 2))
      (disjoint_of_subset_left hv' hab)
      (disjoint_union_right.mpr ⟨disjoint_of_subset_right sdiff_subset ht,ht'⟩)
      (disjoint_union_right.mpr ⟨disjoint_of_subset_right sdiff_subset hy,hy'⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D_1_1, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd
  · change v ∈ R 3 at hv
    have hv' := singleton_subset_iff.mpr hv
    change value M (R 0) (R 1) (R 2) (R 3) x =
      value M (R 0) (R 1) (R 2) (R 3 \ {v}) x
    have e := dropB M dc hG (disjoint_of_subset_left hv' ht'.symm)
      (disjoint_of_subset_left hv' hy'.symm) (disjoint_of_subset_left hv' hab.symm)
      (disjoint_sdiff (t := R 3)) ht (disjoint_of_subset_right sdiff_subset ht')
      (disjoint_of_subset_right sdiff_subset hab)
      (disjoint_union_right.mpr ⟨hy, disjoint_of_subset_right sdiff_subset hy'⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D_1_1, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

end Bindings

private theorem sufficient7 : Formula.SetSufficient F7 (C_1_1.pruned D_1_1) := by
  intro dc n G hG R t y hr hc card M x
  change Crit.Pruned C_1_1 D_1_1 G R at hc
  induction hc with
  | base R h => exact baseCase (dc n card) hG hr h M x
  | step R i v hv hd _ ih =>
    exact (removeValue (dc n card) hG hr i v hv hd M x).trans (ih (removeBinding hr i v))

section Nested

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

-- U is the full set of variables summed in the outer sum.
private noncomputable def meanY (T Y U B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off T x, cond M.joint T B z * cond M.joint Y (T ∪ U) z

private noncomputable def nested (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M T A B z * meanY M T Y (A ∪ B) B z

-- A sum over T depends only on the remaining arguments of the summand.
private theorem sum_agree (T S : Finset ι) {x w : ∀ j, V j}
    (he : ∀ i ∈ S, x i = w i) (f : (∀ j, V j) → ℝ)
    (hf : ∀ z u, (∀ i ∈ T ∪ S, z i = u i) → f z = f u) :
    ∑ z ∈ off T x, f z = ∑ z ∈ off T w, f z := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
    rw [off_empty, off_empty, sum_singleton, sum_singleton]
    exact hf x w (by simpa using he)
  | @insert i T hi ih =>
    rw [sum_off_insert hi, sum_off_insert hi]
    refine ih _ (fun z u h => sum_congr rfl fun v _ => hf _ _ ?_)
    intro j hj
    by_cases hji : j = i
    · subst j
      simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact h j (by simpa only [insert_union, mem_insert, hji, false_or] using hj)

-- Reorder the two sums. The weight for Z must be independent of the
-- copied treatment and must become P(Z | T,U) after refactorization.
private theorem averageZ {T Y U B B' Z K : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hzu : Disjoint Z U)
    (hzb : Disjoint Z B) (htk : Disjoint T K)
    (h : ∀ z, cond M.joint Z K z * cond M.joint T B' z =
      cond M.joint T B z * cond M.joint Z (T ∪ U) z) (x : ∀ j, V j) :
    ∑ w ∈ off Z x, cond M.joint Z K w * meanY M T Y (Z ∪ U) B' w =
      meanY M T Y U B x := by
  calc
    _ = ∑ z ∈ off (T ∪ Z) x, cond M.joint T B z *
          (cond M.joint Z (T ∪ U) z * cond M.joint Y (Z ∪ (T ∪ U)) z) := by
      rw [split_sum hzt.symm]
      refine sum_congr rfl fun w _ => ?_
      rw [meanY, mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [← cond_congr M.joint Z K (agree hz (disjoint_union_right.mpr ⟨hzt.symm,htk⟩)),
        ← mul_assoc, h, mul_assoc, union_left_comm T Z U]
    _ = _ := by
      rw [union_comm T Z, split_sum hzt, meanY]
      refine sum_congr rfl fun w _ => ?_
      rw [← total M.joint hzy (disjoint_union_right.mpr ⟨hzt,hzu⟩) w
        (fun _ _ => positive M _ _), mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [cond_congr M.joint T B (agree hz (disjoint_union_right.mpr ⟨hzt,hzb⟩))]

private theorem reduceNested {T Y A B A' B' Z K : Finset ι}
    (hzt : Disjoint Z T) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hu : A' ∪ B' = Z ∪ (A ∪ B))
    (hw : ∀ z, weight M T A' B' z = weight M T A B z * cond M.joint Z K z)
    (hm : ∀ w, ∑ z ∈ off Z w, cond M.joint Z K z * meanY M T Y (Z ∪ (A ∪ B)) B' z =
      meanY M T Y (A ∪ B) B w)
    (x : ∀ j, V j) : nested M T Y A' B' x = nested M T Y A B x := by
  unfold nested
  rw [hu, split_sum (disjoint_union_right.mpr ⟨hza,hzb⟩)]
  refine sum_congr rfl fun w _ => ?_
  rw [← hm w, mul_sum]
  exact sum_congr rfl fun z hz => by rw [hw, weight_const M hz hzt hza hzb, mul_assoc]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem pruneA {T Y A B Z : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (ht : Disjoint T (A ∪ B)) (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hd : DSep G T Z (A ∪ B) ∨ DSep G Y Z (T ∪ (A ∪ B)))
    (x : ∀ j, V j) : nested M T Y (Z ∪ A) B x = nested M T Y A B x := by
  have hz := disjoint_union_right.mpr ⟨hza,hzb⟩
  have hzk := disjoint_union_right.mpr ⟨hzt,hz⟩
  rcases hd with hd | hd
  · have e := observe dc hG M hzt hz ht hd.symm
    have hw (z) : weight M T (Z ∪ A) B z =
        weight M T A B z * cond M.joint Z (A ∪ B) z := by
      rw [expandA, e]
    refine reduceNested M hzt hza hzb (union_assoc Z A B) hw
      (averageZ M hzt hzy hz hzb ht ?_) x
    intro z
    rw [e, mul_comm]
  · have e := observe dc hG M hzy.symm hy hzk hd
    refine reduceNested M hzt hza hzb (union_assoc Z A B) (expandA M T A B Z) ?_ x
    intro w
    have fixed (z) (hz' : z ∈ off Z w) :
        meanY M T Y (Z ∪ (A ∪ B)) B z = meanY M T Y (A ∪ B) B w := by
      unfold meanY
      simp only [union_left_comm T Z (A ∪ B), e]
      refine sum_agree T (Y ∪ (A ∪ B)) (agree hz' (disjoint_union_right.mpr ⟨hzy,hz⟩))
        _ ?_
      intro u v huv
      have subT : T ∪ B ⊆ T ∪ (Y ∪ (A ∪ B)) := by
        intro i hi
        simp only [mem_union] at hi ⊢
        tauto
      have subY : Y ∪ (T ∪ (A ∪ B)) ⊆ T ∪ (Y ∪ (A ∪ B)) := by
        rw [union_left_comm Y T]
      rw [cond_congr M.joint T B (fun i hi => huv i (subT hi)),
        cond_congr M.joint Y (T ∪ (A ∪ B)) (fun i hi => huv i (subY hi))]
    conv_rhs => rw [← one_mul (meanY M T Y (A ∪ B) B w),
      ← normal M.joint hzk w (positive M _ _), sum_mul]
    exact sum_congr rfl fun z hz' => by rw [fixed z hz']

-- If T ignores Z given B, Z can be moved from B into A, including
-- in the inner sum. The remaining tests are exactly those for A.
private theorem shiftZ {T Y A B Z : Finset ι}
    (hzt : Disjoint Z T) (hzb : Disjoint Z B) (htb : Disjoint T B)
    (hs : DSep G T Z B) (x : ∀ j, V j) :
    nested M T Y A (Z ∪ B) x = nested M T Y (Z ∪ A) B x := by
  have hc := observe dc hG M hzt hzb htb hs.symm
  have ht := observe dc hG M hzt.symm htb hzb hs
  unfold nested
  rw [union_left_comm A Z B, union_assoc Z A B]
  refine sum_congr rfl fun z _ => ?_
  have e := obsChain M B Z ∅ z
  rw [union_empty] at e
  unfold weight meanY
  rw [union_left_comm T Z B, ← e, ← hc, mul_assoc (cond M.joint B ∅ z), obsChain, union_comm A Z]
  simp only [ht]

private theorem pruneB {T Y A B Z : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hd : DSep G A Z (T ∪ B) ∨
          (DSep G T Z (A ∪ B) ∧ DSep G T Z B) ∨
          (DSep G T Z B ∧ DSep G Y Z (T ∪ (A ∪ B))))
    (x : ∀ j, V j) : nested M T Y A (Z ∪ B) x = nested M T Y A B x := by
  rcases hd with ha | hs
  · have htb' := disjoint_union_right.mpr ⟨hzt,hzb⟩
    have hab' := disjoint_union_right.mpr ⟨hta.symm,hab⟩
    have ea := observe dc hG M hza.symm hab' htb' ha
    have ez := observe dc hG M hza htb' hab' ha.symm
    refine reduceNested M hzt hza hzb (union_left_comm A Z B)
      (expandB M T A B Z ea)
      (averageZ M hzt hzy (disjoint_union_right.mpr ⟨hza,hzb⟩) hzb htb ?_) x
    intro z
    rw [union_left_comm T A B, ez, obsChain, obsChain, union_comm T Z]
  · have ht : DSep G T Z B := hs.elim And.right And.left
    rw [shiftZ M dc hG hzt hzb htb ht]
    exact pruneA M dc hG hzt hzy hza hzb (disjoint_union_right.mpr ⟨hta,htb⟩) hy
      (hs.imp And.left And.right) x

end Nested

section FrontDoor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable (dc : DoCalculus ι V) (hG : Acyclic G)
variable {t y : ι} {A B : Finset ι}
include dc hG

-- Identify Y under intervention on A by averaging over observed T.
private theorem inner_identifies
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (had : Disjoint A (ancestors G B))
    (hs : DSep (under G {t}) {t} A B) (hs' : DSep (under G A) A {y} ({t} ∪ B))
    (x : ∀ j, V j) :
    meanY M {t} {y} (A ∪ B) B x = cond (M.doJoint A x) {y} B x := by
  have hno := no_reverse (disjoint_singleton_left.mp htb) had hs
  have ht := ignoreAction dc hG M hta htb hab
    (by rw [sdiff_eq_self_of_disjoint had]; exact isolated hno had)
  have he := exchange dc hG M hya (disjoint_union_right.mpr ⟨hty.symm,hyb⟩)
    (disjoint_union_right.mpr ⟨hta.symm,hab⟩) hs'.symm
  have fixA (z) (hz : z ∈ off {t} x) :
      M.doJoint A z = M.doJoint A x := M.doJoint_congr A (agree hz hta)
  rw [meanY, ← total (M.doJoint A x) hty htb x
    (fun z hz => by rw [← fixA z hz]; exact M.marg_doJoint_pos _ _ _)]
  refine sum_congr rfl fun z hz => ?_
  rw [union_left_comm ({t} : Finset ι) A B, he, ← fixA z hz, ht]

-- Exchange observations of all of A for actions, then remove do(t).
private theorem mediated
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hpath : t ∉ ancestors (under G A) {y}) (htd : t ∉ ancestors G B)
    (hs : DSep (under G A) A {y} ({t} ∪ B)) (x : ∀ j, V j) :
    cond (M.doJoint {t} x) {y} (A ∪ B) x = cond (M.doJoint A x) {y} B x := by
  have sub : (under (bar G {t}) A).Sub (under G A) := by
    intro i j hj
    exact mem_sdiff.mpr ⟨bar_sub G _ i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  have sep : DSep (under (bar G {t}) A) {y} A ({t} ∪ B) :=
    dsep_restrict sub Subset.rfl Subset.rfl Subset.rfl Subset.rfl hs.symm
  have hn := disjoint_singleton_left.mp hta
  rw [dc.rule2 G hG M {t} {y} A B x x (fun _ _ => rfl) hty hta htb hya hyb hab sep,
    union_comm ({t} : Finset ι) A]
  exact dc.rule3 G hG M A {y} {t} B x x (fun _ _ => rfl)
    hya.symm hta.symm hab hty.symm hyb htb (drop_sep hn (through hn hpath) htd)

private theorem front
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hpath : t ∉ ancestors (under G A) {y}) (htd : t ∉ ancestors G B)
    (had : Disjoint A (ancestors G B))
    (hs : DSep (under G {t}) {t} A B) (hs' : DSep (under G A) A {y} ({t} ∪ B))
    (x : ∀ j, V j) : nested M {t} {y} A B x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  exact combineSum M (disjoint_union_right.mpr ⟨hta,htb⟩).symm
    (disjoint_union_right.mpr ⟨hya,hyb⟩).symm
    (fun z => (unaffected dc hG M htd z).symm) (exchange dc hG M hta.symm hab htb hs.symm)
    (fun z => (inner_identifies M dc hG hty hta htb hya hyb hab had hs hs' z).trans
      (mediated M dc hG hty hta htb hya hyb hab hpath htd hs' z).symm) x

-- With A empty, the treatment average is just P(Y | B).
private theorem nestedNoEffect
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hn : t ∉ ancestors G {y}) (hs : DSep G A {t} B ∨ DSep G A {y} (B ∪ {t}))
    (x : ∀ j, V j) : nested M {t} {y} A B x = M.effect t y x := by
  have h := pruneA M dc hG hta.symm hya.symm (disjoint_empty_right _) hab
    (by simpa only [empty_union] using htb)
    (by simpa only [empty_union] using disjoint_union_right.mpr ⟨hty.symm,hyb⟩)
    (by
      rw [empty_union, union_comm ({t} : Finset ι) B]
      exact hs.imp DSep.symm DSep.symm) x
  rw [union_empty] at h
  rw [h]
  have e : nested M {t} {y} ∅ B x = value M {t} {y} ∅ B x := by
    simp only [nested, value, empty_union, meanY]
    exact sum_congr rfl fun z _ => congrArg (weight M {t} ∅ B z * ·)
      (total M.joint hty htb z fun _ _ => positive M _ _)
  rw [e]
  apply noEffect M dc hG (by simpa using hyb) hn
  intro z
  simp only [cond, empty_union, div_self (positive M _ z).ne']

-- When A and B are separated given T, remove the entire set B.
private theorem discardControls
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hsb : DSep G A B {t}) (x : ∀ j, V j) :
    nested M {t} {y} A B x = nested M {t} {y} A ∅ x := by
  have h := pruneB M dc hG htb.symm hyb.symm hab.symm (disjoint_empty_right _)
    hta (by simp) (by simp)
    (by simpa only [union_empty] using disjoint_union_right.mpr ⟨hty.symm,hya⟩)
    (.inl (by simpa using hsb)) x
  rw [union_empty] at h
  exact h

-- When the outcome ignores T given A and B, the inner sum is constant
-- apart from the normalized weights P(T | B).
private theorem collapseMean {T Y : Finset ι}
    (hty : Disjoint T Y) (ht : Disjoint T (A ∪ B)) (hy : Disjoint Y (A ∪ B))
    (hw : DSep G Y T (A ∪ B)) (x : ∀ j, V j) :
    nested M T Y A B x = value M T Y A B x := by
  have htb := (disjoint_union_right.mp ht).2
  have e := observe dc hG M hty.symm hy ht hw
  rw [nested, value]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  rw [meanY]
  conv_rhs => rw [← one_mul (cond M.joint Y (A ∪ B) w),
    ← normal M.joint htb w (positive M _ _), sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [e, cond_congr M.joint Y (A ∪ B) (agree hz (disjoint_union_right.mpr ⟨hty,ht⟩))]

-- Enlarge B temporarily by Z. The separation of A and Z given T,B
-- preserves the nested sum. If y belongs to Z, the same separation
-- already gives the no-effect case.
private theorem barredOutcome
    (hty : Disjoint ({t} : Finset ι) {y}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (hn : t ∉ ancestors G B) (hs : DSep (under G {t}) {t} A B)
    (ho : DSep (bar G {t}) {t} {y} (A ∪ B)) (x : ∀ j, V j) :
    nested M {t} {y} A B x = M.effect t y x := by
  obtain ⟨Z, hz, hd, hn', hp⟩ := extra_controls hG hn
  obtain ⟨hzt, hzb⟩ := disjoint_union_right.mp hd
  obtain ⟨hza, haz, hs'⟩ := back_controls (disjoint_singleton_left.mp htb) hab hs hz hzb
  by_cases h : y ∈ Z
  · have sy : ({y} : Finset ι) ⊆ Z := singleton_subset_iff.mpr h
    have ny : t ∉ ancestors G {y} := fun ht =>
      hn' (iterate_subset (fun _ _ => addParents_subset (G := G) (H := G)
        (fun _ => Subset.rfl)) (sy.trans subset_union_left) _ ht)
    apply nestedNoEffect M dc hG hty hta htb hya hyb hab ny
    right
    rw [union_comm B {t}]
    exact dsep_restrict (fun _ => Subset.rfl) Subset.rfl sy Subset.rfl
      (union_subset_union (union_subset_union Subset.rfl sy) Subset.rfl) haz
  have hyz : Disjoint {y} Z := disjoint_singleton_left.mpr h
  have ht := disjoint_union_right.mpr ⟨hzt.symm,htb⟩
  have hy := disjoint_union_right.mpr ⟨hya,disjoint_union_right.mpr ⟨hyz,hyb⟩⟩
  have e := pruneB M dc hG hzt hyz.symm hza hzb hta htb hab
    (disjoint_union_right.mpr ⟨hty.symm,disjoint_union_right.mpr ⟨hya,hyb⟩⟩)
    (.inl haz) x
  have sep := restore_incoming hp ho
  rw [← e, collapseMean M dc hG hty (disjoint_union_right.mpr ⟨hta,ht⟩) hy sep.symm]
  exact adjust M dc hG hty hta ht (disjoint_union_right.mpr ⟨hza.symm,hab⟩)
    hy hn' hs' sep x

end FrontDoor

section FinalBindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem evalNested (M : Model G V) (R : Fin 4 → Finset (Fin n)) (x : ∀ j, V j) :
    (F18.bindSets R).eval M.joint x = nested M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F18, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, nested, meanY, off, weight]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (cond _ (R 2) _ _)]

private theorem directCase (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C_1.HoldsSets G R) (M : Model G V) (x : ∀ i, V i) :
    (F18.bindSets R).eval M.joint x = M.effect t y x := by
  have hty := hr.disjoint 0 1 (by decide)
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rw [hr.treatment, hr.outcome] at hty
  rw [hr.treatment] at hta htb
  rw [hr.outcome] at hya hyb
  rw [evalNested, hr.treatment, hr.outcome]
  simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hr.treatment, hr.outcome, mem_singleton, exists_eq_left] at hc
  rcases hc with ⟨hn,hs⟩ | ⟨hp,hs,hs',hsb⟩ | ⟨hp,htd,had,hs,hs'⟩ |
    ⟨hs,hsb,ho⟩ | ⟨hn,hs,ho⟩
  · exact nestedNoEffect M dc hG hty hta htb hya hyb hab hn hs x
  · rw [discardControls M dc hG hty hta htb hya hyb hab hsb]
    exact front M dc hG hty hta (by simp) hya (by simp) (by simp)
      hp (by simp) (by simp) hs (by simpa using hs') x
  · have ha : Disjoint (R 2) (ancestors G (R 3)) :=
      disjoint_left.mpr fun i hi hi' => had ⟨i,hi,hi'⟩
    exact front M dc hG hty hta htb hya hyb hab hp htd ha hs hs' x
  · rw [discardControls M dc hG hty hta htb hya hyb hab hsb]
    exact barredOutcome M dc hG hty hta (by simp) hya (by simp) (by simp)
      (by simp) hs (by simpa using ho) x
  · exact barredOutcome M dc hG hty hta htb hya hyb hab hn hs ho x

-- W_1_1 makes the outcome constant throughout the inner treatment sum.
private theorem viaValue (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_1_1.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F18.bindSets R).eval M.joint x = (F7.bindSets R).eval M.joint x := by
  have hty := hr.disjoint 0 1 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have ht := disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),htb⟩
  have hy := disjoint_union_right.mpr
    ⟨hr.disjoint 1 2 (by decide),hr.disjoint 1 3 (by decide)⟩
  simp only [W_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [evalNested, evalValue]
  exact collapseMean M dc hG hty ht hy hw x

private theorem sameRoles (R : Fin 4 → Finset (Fin n)) :
    regroup (k := 4) (l := 4) ![[0], [1], [2], [3]] R = R := by
  have e : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] := by
    decide
  funext i
  rw [regroup, e i]
  simp [roleUnion]

set_option maxHeartbeats 1000000 in
private theorem removeNested (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_1 i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F18.bindSets R).eval M.joint x = (F18.bindSets (remove R i v)).eval M.joint x := by
  rw [evalNested, evalNested]
  have hyt := hr.disjoint 1 0 (by decide)
  have ht := hr.disjoint 0 2 (by decide)
  have ht' := hr.disjoint 0 3 (by decide)
  have hy := hr.disjoint 1 2 (by decide)
  have hy' := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · change v ∈ R 2 at hv
    have hv' := singleton_subset_iff.mpr hv
    change nested M (R 0) (R 1) (R 2) (R 3) x =
      nested M (R 0) (R 1) (R 2 \ {v}) (R 3) x
    have e := pruneA M dc hG (disjoint_of_subset_left hv' ht.symm)
      (disjoint_of_subset_left hv' hy.symm) (disjoint_sdiff (t := R 2))
      (disjoint_of_subset_left hv' hab)
      (disjoint_union_right.mpr ⟨disjoint_of_subset_right sdiff_subset ht,ht'⟩)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr
        ⟨disjoint_of_subset_right sdiff_subset hy,hy'⟩⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D_1, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd
  · change v ∈ R 3 at hv
    have hv' := singleton_subset_iff.mpr hv
    change nested M (R 0) (R 1) (R 2) (R 3) x =
      nested M (R 0) (R 1) (R 2) (R 3 \ {v}) x
    have e := pruneB M dc hG (disjoint_of_subset_left hv' ht'.symm)
      (disjoint_of_subset_left hv' hy'.symm) (disjoint_of_subset_left hv' hab.symm)
      (disjoint_sdiff (t := R 3)) ht (disjoint_of_subset_right sdiff_subset ht')
      (disjoint_of_subset_right sdiff_subset hab)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr
        ⟨hy, disjoint_of_subset_right sdiff_subset hy'⟩⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D_1, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

end FinalBindings

private theorem sufficient2 : Formula.SetSufficient F18 H_1_2 := by
  intro dc n G hG R t y hr hc card M x
  unfold H_1_2 at hc
  induction hc with
  | base R h =>
    rcases h with h | ⟨hw, h7⟩
    · exact directCase (dc n card) hG hr h M x
    · rw [sameRoles] at h7
      exact (viaValue (dc n card) hG hr hw M x).trans
        (sufficient7 dc n G hG R t y hr h7 card M x)
  | step R i v hv hd _ ih =>
    exact (removeNested (dc n card) hG hr i v hv hd M x).trans (ih (removeBinding hr i v))

section Regrouping

variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n} {S : Finset (Fin n)}

-- Step 2 moves the entire chosen part of A into B.
private def moved (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    Fin 4 → Finset (Fin n) :=
  regroup (k := 5) (l := 4) ![[0], [1], [2], [3, 4]] (isolateSet R 0 S)

private theorem movedRoles (R : Fin 4 → Finset (Fin n)) (S : Finset (Fin n)) :
    moved R S 0 = R 0 ∧ moved R S 1 = R 1 ∧
    moved R S 2 = R 2 \ S ∧ moved R S 3 = R 3 ∪ S := by
  let Q := isolateSet R 0 S
  change roleUnion Q [0] = R 0 ∧ roleUnion Q [1] = R 1 ∧
    roleUnion Q [2] = R 2 \ S ∧ roleUnion Q [3, 4] = R 3 ∪ S
  simp only [roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
    biUnion_empty, union_empty]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem movedBinding (hr : Binding R t y) (hs : S ⊆ R 2) :
    Binding (moved R S) t y := by
  obtain ⟨e0, e1, e2, e3⟩ := movedRoles R S
  have sub (i : Fin 4) (hi : i ≠ 3) : moved R S i ⊆ R i := by
    rcases (by decide : ∀ j : Fin 4, j ≠ 3 → j = 0 ∨ j = 1 ∨ j = 2) i hi with
      rfl | rfl | rfl
    · rw [e0]
    · rw [e1]
    · rw [e2]
      exact sdiff_subset
  have last (i : Fin 4) (hi : i ≠ 3) : Disjoint (moved R S i) (moved R S 3) := by
    rw [e3, disjoint_union_right]
    refine ⟨disjoint_of_subset_left (sub i hi) (hr.disjoint i 3 hi), ?_⟩
    by_cases h : i = 2
    · rw [h, e2]
      exact disjoint_sdiff.symm
    · exact (hr.disjoint i 2 h).mono (sub i hi) hs
  refine ⟨e0.trans hr.treatment, e1.trans hr.outcome, ?_⟩
  intro i j hij
  by_cases hi : i = 3
  · subst i
    exact (last j hij.symm).symm
  by_cases hj : j = 3
  · subst j
    exact last i hi
  exact (hr.disjoint i j hij).mono (sub i hi) (sub j hj)

private theorem movedValue {G : Graph (Fin n)} {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G) (hr : Binding R t y)
    (hs : S ⊆ R 2) (hw : W_1_2.HoldsSets G (isolateSet R 0 S))
    (M : Model G V) (x : ∀ j, V j) :
    (F18.bindSets R).eval M.joint x = (F18.bindSets (moved R S)).eval M.joint x := by
  simp only [W_1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  change DSep G (R 0) S (R 3) at hw
  obtain ⟨e0, e1, e2, e3⟩ := movedRoles R S
  rw [evalNested, evalNested, e0, e1, e2, e3, union_comm (R 3) S,
    shiftZ M dc hG (disjoint_of_subset_left hs (hr.disjoint 2 0 (by decide)))
      (disjoint_of_subset_left hs (hr.disjoint 2 3 (by decide)))
      (hr.disjoint 0 3 (by decide)) hw, union_sdiff_of_subset hs]

end Regrouping

private theorem sufficient18 : Formula.SetSufficient F18 H_1 := by
  intro dc n G hG R t y hr hc card M x
  unfold H_1 at hc
  induction hc with
  | base R h =>
    rcases h with h | h | ⟨S, hs, hw, h2⟩
    · exact directCase (dc n card) hG hr h M x
    · exact sufficient2 dc n G hG R t y hr (GraphCond.Pruned.base R (.inr h)) card M x
    · change S ⊆ R 2 at hs
      exact (movedValue (dc n card) hG hr hs hw M x).trans
        (sufficient2 dc n G hG (moved R S) t y (movedBinding hr hs) h2 card M x)
  | step R i v hv hd _ ih =>
    exact (removeNested (dc n card) hG hr i v hv hd M x).trans (ih (removeBinding hr i v))

section Shape40Graph

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {A T Y B Z : Finset ι} {t y : ι}

-- Weak union makes the two longer alternatives for removing a
-- variable of B instances of the first alternative.
private theorem weakUnion (h : DSep G (T ∪ A) Z B) : DSep G A Z (T ∪ B) := by
  refine dsep_restrict (fun _ => Subset.rfl) subset_union_right Subset.rfl
    subset_union_right ?_ h
  intro i hi
  simp only [mem_union] at hi ⊢
  tauto

-- Every ancestor of A is reachable from A if nothing is conditioned on.
private theorem independent_not_ancestor (hs : DSep G {t} A ∅) :
    t ∉ ancestors G A := by
  let L := ancestors G (A ∪ {t} ∪ ∅)
  intro ht
  have hr : t ∈ L ∧ t ∈ reached G L ∅ A := by
    refine anc_ind (P := fun i => i ∈ L ∧ i ∈ reached G L ∅ A) ?_ ?_ ht
    · intro i hi
      exact ⟨anc_start _ _ (mem_union_left _ (mem_union_left _ hi)),
        reach_start hi (notMem_empty i)⟩
    · rintro i j ⟨hi, hr⟩ e
      have hj : j ∈ L := anc_par hi e
      exact ⟨hj, reach_step hr (notMem_empty _) ⟨hi, hj, .inl e⟩⟩
  exact disjoint_left.mp hs.2 hr.2 (by simp)

-- A path cut by barring A has an initial segment ending in A.
private theorem no_anc_via (hn : t ∉ ancestors (bar G A) {y})
    (hs : DSep G {t} A ∅) : t ∉ ancestors G {y} := by
  intro ht
  have h : t ∈ ancestors (bar G A) {y} ∨ t ∈ ancestors G A := by
    refine anc_ind (P := fun i => i ∈ ancestors (bar G A) {y} ∨ i ∈ ancestors G A)
      (fun _ hi => .inl (anc_start _ _ hi)) ?_ ht
    rintro i j (hi | hi) e
    · by_cases ha : i ∈ A
      · exact .inr (anc_par (anc_start G _ ha) e)
      · exact .inl (anc_par hi (by simpa [bar, ha] using e))
    · exact .inr (anc_par hi e)
  exact h.elim hn (independent_not_ancestor hs)

-- Since y is outside A, a path to y surviving the cut of outgoing
-- edges at A also survives the cut of incoming edges there.
private theorem under_of_bar (hya : Disjoint {y} A)
    (hn : t ∉ ancestors (bar G A) {y}) : t ∉ ancestors (under G A) {y} := by
  intro ht
  have h : t ∉ A ∧ t ∈ ancestors (bar G A) {y} := by
    refine anc_ind (P := fun i => i ∉ A ∧ i ∈ ancestors (bar G A) {y})
      (fun _ hi => ⟨disjoint_left.mp hya hi, anc_start _ _ hi⟩) ?_ ht
    rintro i j ⟨hi,ha⟩ e
    obtain ⟨hp,hj⟩ := mem_sdiff.mp e
    exact ⟨hj, anc_par ha (by simpa [bar, hi] using hp)⟩
  exact hn h.2

end Shape40Graph

section JointAverage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {T Y A B X Z : Finset ι}

-- X consists of the copied treatment and B. Only the outer
-- conditional of A reads the original treatment value.
private noncomputable def jointAvg (T Y A X : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ w ∈ off A x, cond M.joint A T w * meanY M X Y A ∅ w

private theorem expand40 (hab : Disjoint A B) (htb : Disjoint T B)
    (x : ∀ j, V j) :
    (∑ w ∈ off (A ∪ B) x, cond M.joint A T w *
      (cond M.joint B ∅ w * meanY M T Y (A ∪ B) B w)) =
      jointAvg M T Y A (T ∪ B) x := by
  rw [union_comm A B, split_sum hab.symm, jointAvg]
  refine sum_congr rfl fun w _ => ?_
  rw [meanY, split_sum htb, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [cond_congr M.joint A T (agree hz (disjoint_union_right.mpr ⟨hab.symm,htb.symm⟩))]
  congr 1
  rw [meanY, mul_sum]
  refine sum_congr rfl fun u hu => ?_
  have e := obsChain M B T ∅ u
  rw [union_empty] at e
  rw [← cond_congr M.joint B ∅ (agree hu (by simpa using htb)), ← mul_assoc, e,
    union_assoc T B A, union_comm B A]

-- When the average is over T alone it is precisely the auxiliary
-- formula with an empty control set.
private theorem noControls (T Y A : Finset ι) (x : ∀ j, V j) :
    jointAvg M T Y A T x = nested M T Y A ∅ x := by
  simp only [jointAvg, nested, weight, union_empty]
  refine sum_congr rfl fun z _ => ?_
  have e : cond M.joint ∅ ∅ z = 1 := by
    rw [cond, union_empty, div_self (positive M _ _).ne']
  rw [e, one_mul]

private theorem noMediator (T : Finset ι) (hxy : Disjoint X Y) (x : ∀ j, V j) :
    jointAvg M T Y ∅ X x = cond M.joint Y ∅ x := by
  have e : cond M.joint ∅ T x = 1 := by
    rw [cond, empty_union, div_self (positive M _ _).ne']
  rw [jointAvg, off_empty, sum_singleton, e, one_mul, meanY]
  exact total M.joint hxy (disjoint_empty_right _) x (fun _ _ => positive M _ _)


variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- Split the weight of A into two conditionals. If Y ignores Z, its
-- average is fixed across Z. Otherwise the weight of Z given A,T
-- can be evaluated as the weight given A and all of X.
private theorem removeFromA
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A)
    (hzx : Disjoint Z X) (hta : Disjoint T A) (hxa : Disjoint X A)
    (hy : Disjoint Y (X ∪ A))
    (hd : DSep G Y Z (X ∪ A) ∨ (DSep G T Z A ∧ DSep G X Z A))
    (x : ∀ j, V j) :
    jointAvg M T Y (Z ∪ A) X x = jointAvg M T Y A X x := by
  have avg (w : ∀ j, V j) :
      ∑ z ∈ off Z w, cond M.joint Z (A ∪ T) z * meanY M X Y (Z ∪ A) ∅ z =
        meanY M X Y A ∅ w := by
    rcases hd with hd | ⟨ht,hx⟩
    · have e := observe dc hG M hzy.symm hy (disjoint_union_right.mpr ⟨hzx,hza⟩) hd
      have fixed (z) (hz : z ∈ off Z w) :
          meanY M X Y (Z ∪ A) ∅ z = meanY M X Y A ∅ w := by
        simp only [meanY, union_left_comm X Z A, e]
        refine sum_agree X (Y ∪ A) (agree hz (disjoint_union_right.mpr ⟨hzy,hza⟩)) _ ?_
        intro u v huv
        have sub : Y ∪ (X ∪ A) ⊆ X ∪ (Y ∪ A) := by rw [union_left_comm Y X]
        rw [cond_congr M.joint X ∅ (fun i hi => huv i (mem_union_left _ (by simpa using hi))),
          cond_congr M.joint Y (X ∪ A) (fun i hi => huv i (sub hi))]
      conv_rhs => rw [← one_mul (meanY M X Y A ∅ w),
        ← normal M.joint (disjoint_union_right.mpr ⟨hza,hzt⟩) w (positive M _ _), sum_mul]
      exact sum_congr rfl fun z hz => by rw [fixed z hz]
    · have et := observe dc hG M hzt hza hta ht.symm
      have ex := observe dc hG M hzx hza hxa hx.symm
      simp only [union_comm A T, et]
      refine averageZ M hzx hzy hza (disjoint_empty_right _) hxa ?_ w
      intro z
      rw [ex, mul_comm]
  unfold jointAvg
  rw [split_sum hza]
  refine sum_congr rfl fun w _ => ?_
  rw [← avg w, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [← obsChain M A Z T, cond_congr M.joint A T (agree hz
    (disjoint_union_right.mpr ⟨hza,hzt⟩)), mul_assoc]

-- In the joint treatment-control average, the conditional weight of
-- an extra control Z is P(Z | X). It can either be extended to
-- P(Z | X,A) to apply total probability, or summed out directly.
private theorem removeFromB (T : Finset ι)
    (hzx : Disjoint Z X) (hzy : Disjoint Z Y) (hza : Disjoint Z A)
    (hax : Disjoint A X) (hy : Disjoint Y (X ∪ A))
    (hd : DSep G A Z X ∨ DSep G Y Z (X ∪ A))
    (x : ∀ j, V j) :
    jointAvg M T Y A (Z ∪ X) x = jointAvg M T Y A X x := by
  have hzk := disjoint_union_right.mpr ⟨hzx,hza⟩
  have avg (w : ∀ j, V j) :
      ∑ z ∈ off Z w, cond M.joint Z X z * cond M.joint Y (Z ∪ (X ∪ A)) z =
        cond M.joint Y (X ∪ A) w := by
    rcases hd with hd | hd
    · have e (z) : cond M.joint Z (X ∪ A) z = cond M.joint Z X z := by
        rw [union_comm X A]
        exact observe dc hG M hza hzx hax hd.symm z
      have h := total M.joint hzy hzk w (fun _ _ => positive M _ _)
      simpa only [e] using h
    · have e := observe dc hG M hzy.symm hy hzk hd
      conv_rhs => rw [← one_mul (cond M.joint Y (X ∪ A) w),
        ← normal M.joint hzx w (positive M _ _), sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [e, cond_congr M.joint Y (X ∪ A)
        (agree hz (disjoint_union_right.mpr ⟨hzy,hzk⟩))]
  unfold jointAvg
  refine sum_congr rfl fun u _ => congrArg (cond M.joint A T u * ·) ?_
  unfold meanY
  rw [split_sum hzx, union_assoc Z X A]
  refine sum_congr rfl fun w _ => ?_
  rw [← avg w, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e := obsChain M X Z ∅ z
  rw [union_empty] at e
  rw [← e, cond_congr M.joint X ∅ (agree hz (by simpa using hzx)), mul_assoc]

end JointAverage


section Shape40Removals

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
variable {T Y A B Z : Finset ι}
include dc hG

private theorem prune40A
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hta : Disjoint T A) (hab : Disjoint A B) (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hd : DSep G Y Z (T ∪ (A ∪ B)) ∨ (DSep G T Z A ∧ DSep G (T ∪ B) Z A))
    (x : ∀ j, V j) :
    jointAvg M T Y (Z ∪ A) (T ∪ B) x = jointAvg M T Y A (T ∪ B) x := by
  rw [union_comm A B, ← union_assoc T B A] at hy hd
  exact removeFromA M dc hG hzt hzy hza (disjoint_union_right.mpr ⟨hzt,hzb⟩)
    hta (disjoint_union_left.mpr ⟨hta,hab.symm⟩) hy hd x

private theorem prune40B
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hta : Disjoint T A) (hab : Disjoint A B) (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hd : DSep G A Z (T ∪ B) ∨ DSep G Y Z (T ∪ (A ∪ B)) ∨
      (DSep G T Z B ∧ DSep G (T ∪ A) Z B) ∨
      (DSep G (T ∪ A) Z B ∧ DSep G (T ∪ (Y ∪ A)) Z B))
    (x : ∀ j, V j) :
    jointAvg M T Y A (T ∪ (Z ∪ B)) x = jointAvg M T Y A (T ∪ B) x := by
  rw [union_left_comm T Z B]
  rw [union_comm A B, ← union_assoc T B A] at hy hd
  refine removeFromB M dc hG T (disjoint_union_right.mpr ⟨hzt,hzb⟩) hzy hza
    (disjoint_union_right.mpr ⟨hta.symm,hab⟩) hy ?_ x
  rcases hd with h | h | ⟨_,h⟩ | ⟨h,_⟩
  · exact .inl h
  · exact .inr h
  · exact .inl (weakUnion h)
  · exact .inl (weakUnion h)

end Shape40Removals

section Shape40Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {t y : Fin n} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem eval40 (M : Model G V) (hr : Binding R t y) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      jointAvg M (R 0) (R 1) (R 2) (R 0 ∪ R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  exact expand40 M (hr.disjoint 2 3 (by decide)) (hr.disjoint 0 3 (by decide)) x

-- Under W_1 the two outer A weights agree at each assignment.
private theorem via40 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hw : W_1.HoldsSets G R) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F18.bindSets R).eval M.joint x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have e := observe dc hG M (hr.disjoint 2 3 (by decide)) (hr.disjoint 2 0 (by decide))
    (hr.disjoint 3 0 (by decide)) hw
  simp only [F, F18, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, union_comm (R 0) (R 3), e]

private theorem direct40 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C.HoldsSets G R) (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  have hty := hr.disjoint 0 1 (by decide)
  have hta := hr.disjoint 0 2 (by decide)
  have htb := hr.disjoint 0 3 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hyb := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rw [hr.treatment, hr.outcome] at hty
  rw [hr.treatment] at hta htb
  rw [hr.outcome] at hya hyb
  rw [eval40 M hr, hr.treatment, hr.outcome]
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hr.treatment, hr.outcome, mem_singleton, exists_eq_left] at hc
  rcases hc with ⟨hn,hs⟩ | ⟨hn,hb,hs⟩
  · -- Remove all of A and average over the joint law of T and B.
    have hy := disjoint_union_right.mpr ⟨hty.symm,hyb⟩
    have e := removeFromA M dc hG hta.symm hya.symm (disjoint_empty_right _)
      (disjoint_union_right.mpr ⟨hta.symm,hab⟩) (by simp) (by simp)
      (by simpa only [union_empty] using hy) (.inl (by simpa using hs.symm)) x
    rw [union_empty] at e
    rw [e, noMediator M _ hy.symm, M.effect_eq_cond hG, unaffected dc hG M hn]
  · -- Either separation lets us remove all of B.
    have e := removeFromB M dc hG {t} htb.symm hyb.symm hab.symm hta.symm
      (disjoint_union_right.mpr ⟨hty.symm,hya⟩)
      (hb.imp_right (fun h => by rw [union_comm]; exact h)) x
    rw [union_comm ({t} : Finset (Fin n)) (R 3), e, noControls]
    rcases hs with hi | ⟨hl,hr'⟩
    · exact nestedNoEffect M dc hG hty hta (by simp) hya (by simp) (by simp)
        (no_anc_via hn hi) (.inl hi.symm) x
    · exact front M dc hG hty hta (by simp) hya (by simp) (by simp)
        (under_of_bar hya hn) (by simp) (by simp) hl (by simpa using hr') x

set_option maxHeartbeats 1000000 in
private theorem remove40 (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval40 M hr, eval40 M (removeBinding hr i v)]
  have hyt := hr.disjoint 1 0 (by decide)
  have ht := hr.disjoint 0 2 (by decide)
  have ht' := hr.disjoint 0 3 (by decide)
  have hy := hr.disjoint 1 2 (by decide)
  have hy' := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
  · change v ∈ R 2 at hv
    have hv' := singleton_subset_iff.mpr hv
    change jointAvg M (R 0) (R 1) (R 2) (R 0 ∪ R 3) x =
      jointAvg M (R 0) (R 1) (R 2 \ {v}) (R 0 ∪ R 3) x
    have e := prune40A M dc hG (disjoint_of_subset_left hv' ht.symm)
      (disjoint_of_subset_left hv' hy.symm) (disjoint_sdiff (t := R 2))
      (disjoint_of_subset_left hv' hab)
      (disjoint_of_subset_right sdiff_subset ht) (disjoint_of_subset_left sdiff_subset hab)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr
        ⟨disjoint_of_subset_right sdiff_subset hy,hy'⟩⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd
  · change v ∈ R 3 at hv
    have hv' := singleton_subset_iff.mpr hv
    change jointAvg M (R 0) (R 1) (R 2) (R 0 ∪ R 3) x =
      jointAvg M (R 0) (R 1) (R 2) (R 0 ∪ (R 3 \ {v})) x
    have e := prune40B M dc hG (disjoint_of_subset_left hv' ht'.symm)
      (disjoint_of_subset_left hv' hy'.symm) (disjoint_of_subset_left hv' hab.symm)
      (disjoint_sdiff (t := R 3)) ht
      (disjoint_of_subset_right sdiff_subset hab)
      (disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr
        ⟨hy, disjoint_of_subset_right sdiff_subset hy'⟩⟩)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset hv']
    · simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

end Shape40Bindings

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  unfold H at hc
  induction hc with
  | base R h =>
    rcases h with h | ⟨hw,h18⟩
    · exact direct40 (dc n card) hG hr h M x
    · rw [sameRoles] at h18
      exact (via40 (dc n card) hG hr hw M x).trans
        (sufficient18 dc n G hG R t y hr h18 card M x)
  | step R i v hv hd _ ih =>
    exact (remove40 (dc n card) hG hr i v hv hd M x).trans
      (ih (removeBinding hr i v))

end IdTheory.Discovered.Shape40

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape40.F IdTheory.Discovered.Shape40.H :=
  IdTheory.Discovered.Shape40.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape40.F IdTheory.Discovered.Shape40.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape40.sufficient

#print axioms IdTheory.Discovered.Shape40.sufficient
