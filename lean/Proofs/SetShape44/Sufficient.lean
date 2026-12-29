import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape44

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (((({T} ⊥ {B} | {A} in G) ∨ ({T} ⊥ {Y} | {A, B} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ (({Y} ⊥ {A} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {} in G))))) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[bar T; under B]) ∧ ({T} ⊥ {Y} | {B} in G[bar T,B]) ∧ (({A} ⊥ {B} | {} in G) ∨ ({A} ⊥ {Y} | {B} in G[bar B])) ∧ ({B} ⊥ {T, A} | {} in G[bar B]) ∧ ({B} ⊥ {Y} | {T, A} in G[under B]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] []))) (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.or (.dsep ⟨[], []⟩ [1] [2] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [])))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[0], [3]⟩ [3] [1] [0]) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] [3]) (.and (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[3], []⟩ [2] [1] [3])) (.and (.dsep ⟨[3], []⟩ [3] [0, 2] []) (.dsep ⟨[], [3]⟩ [3] [1] [0, 2]))))))))

/-- When a variable `C` may be removed, from A: ((({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {T, A} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G))); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [3] [4] [0, 2])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2])))))), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: (({T} ⊥ {A} | {} in G) ∧ ({A} ⊥ {T} | {B} in G)). -/
def W_1 : Crit 4 := (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [0] [3]))

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to P(y | a, d, do(b)) averaged over P(a | B) P(B | t): (({Y} ⊥ {C} | {A, B, D, T} in G) ∧ ({Y} ⊥ {B} | {A, D, T} in G[under B]) ∧ ({B} ⊥ {A, T} | {} in G[bar B]) ∧ ({T} ⊥ {B, D} | {A} in G[bar B])). -/
def W_2 : Crit 6 := (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 5, 0]) (.and (.dsep ⟨[], [3]⟩ [1] [3] [2, 5, 0]) (.and (.dsep ⟨[3], []⟩ [3] [2, 0] []) (.dsep ⟨[3], []⟩ [0] [3, 5] [2]))))

/-- Its criterion: false. -/
def C_2 : Crit 6 := .ff

/-- Its removals: (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (({E} ⊥ {D} | {A, B, C} in G) ∧ ({E} ⊥ {B} | {A, C} in G[under B]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ ((¬(E ∈ An(A) in G) ∧ ¬(E ∈ An(C) in G)) ∧ ({Y} ⊥ {E} | {A, B, C} in G[bar B,E]))); (({Y} ⊥ {E} | {A, B, C} in G[bar B]) ∨ (¬(A ∈ An(A) in G) ∧ ({E} ⊥ {T} | {B, C} in G) ∧ ({E} ⊥ {B} | {C} in G[under B]))); false. -/
def D_2 : Fin 4 → Crit 7 := ![(.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.dsep ⟨[], []⟩ [6] [5] [2, 3, 4]) (.dsep ⟨[], [3]⟩ [6] [3] [2, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.and (.not (.anc ⟨[], []⟩ 6 2)) (.not (.anc ⟨[], []⟩ 6 4))) (.dsep ⟨[3, 6], []⟩ [1] [6] [2, 3, 4]))), (.or (.dsep ⟨[3], []⟩ [1] [6] [2, 3, 4]) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.dsep ⟨[], []⟩ [6] [0] [3, 4]) (.dsep ⟨[], [3]⟩ [6] [3] [4])))), .ff]

/-- A step to the effect: P(y | b, d, do(t)) averaged over P(b, d | t): (¬(A ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G[bar B]) ∧ ({Y} ⊥ {B} | {C, T} in G[bar T; under B]) ∧ ({T} ⊥ {Y} | {B, C} in G[bar T,B])). -/
def W_2_1 : Crit 6 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[3], []⟩ 0 4)) (.and (.dsep ⟨[0], [3]⟩ [1] [3] [4, 0]) (.dsep ⟨[0, 3], []⟩ [0] [1] [3, 4]))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_2_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ ({C} ⊥ {T} | {A, B} in G[under T])); (({Y} ⊥ {C} | {A, B, T} in G[bar T]) ∨ ({C} ⊥ {T} | {A, B} in G[under T])). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], [0]⟩ [4] [0] [2, 3])), (.or (.dsep ⟨[0], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], [0]⟩ [4] [0] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 6 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.viaWhole W_2_1 ![[0], [1], [3], [4]] (C_2_1.pruned D_2_1))) D_2

/-- A step to P(y | a, b) averaged over P(a | B) P(B | t): (({Y} ⊥ {C} | {A, B, T} in G) ∧ (({T} ⊥ {B} | {A} in G) ∨ ({T} ⊥ {Y} | {A, B} in G))). -/
def W_3 : Crit 5 := (.and (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]) (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))

/-- Its criterion: false. -/
def C_3 : Crit 5 := .ff

/-- Its removals: (({Y} ⊥ {D} | {A, B} in G) ∨ ({D} ⊥ {C} | {A, B} in G)); (({Y} ⊥ {D} | {A, B} in G) ∨ (({A} ⊥ {C, D} | {B} in G) ∧ ({D} ⊥ {T} | {B} in G))); false. -/
def D_3 : Fin 3 → Crit 6 := ![(.or (.dsep ⟨[], []⟩ [1] [5] [2, 3]) (.dsep ⟨[], []⟩ [5] [4] [2, 3])), (.or (.dsep ⟨[], []⟩ [1] [5] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [4, 5] [3]) (.dsep ⟨[], []⟩ [5] [0] [3]))), .ff]

/-- A step to Σ_{a} P(a | t) P(y | a): ({A} ⊥ {T} | {C} in G). -/
def W_3_1 : Crit 5 := (.dsep ⟨[], []⟩ [2] [0] [4])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_3_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_3_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 5 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.viaWhole W_3_1 ![[0], [1], [2, 3]] (C_3_1.pruned D_3_1))) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.viaTwo 1 1 W_2 ![[0], [1], [2], [3], [5], [3, 4, 5]] H_2)
    (GraphCond.via 1 W_3 ![[0], [1], [2], [3], [3, 4]] H_3)))) D
namespace Front

def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- The two closures in DSep use this finite bound on inflationary iteration.
omit [DecidableEq ι] in
private theorem iter_closed (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s)
    (s : Finset ι) :
    f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s := by
  have aux : ∀ k : ℕ, f (f^[k] s) = f^[k] s ∨ k < (f (f^[k] s)).card := by
    intro k
    by_cases he : f (f^[k] s) = f^[k] s
    · exact Or.inl he
    right
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf (f^[k] s), Ne.symm he⟩)
    suffices k ≤ (f^[k] s).card from lt_of_le_of_lt this hlt
    clear hlt
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at he ⊢
      have hn : f (f^[k] s) ≠ f^[k] s := fun h => he (congrArg f h)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn)
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm hn⟩)))
  exact (aux _).resolve_right (not_lt.mpr (card_le_univ _))

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_seed (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s)
    (s : Finset ι) (k : ℕ) : s ⊆ f^[k] s := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

variable {G : Graph ι} {S A Z X Y : Finset ι} {i j : ι}

private theorem anc_seed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  iter_seed (addParents G) (fun _ => subset_union_left) S _

private theorem anc_parent (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S := by
  have h : addParents G (ancestors G S) = ancestors G S :=
    iter_closed _ (fun _ => subset_union_left) _
  rw [← h]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem anc_ind (P : ι → Prop) (hs : ∀ i ∈ S, P i)
    (hp : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact ih _ hi
    obtain ⟨_, j, hj, hij⟩ := mem_filter.mp hi
    exact hp _ (ih _ hj) i hij

private def reach (G : Graph ι) (A Z X : Finset ι) : Finset ι :=
  (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)

private theorem reach_seed (G : Graph ι) (A Z X : Finset ι) :
    X \ Z ⊆ reach G A Z X :=
  iter_seed (addNeighbours G A Z) (fun _ => subset_union_left) _ _

private theorem reach_step (hi : i ∈ reach G A Z X) (hj : j ∉ Z)
    (h : moralAdj G A i j) : j ∈ reach G A Z X := by
  have he : addNeighbours G A Z (reach G A Z X) = reach G A Z X :=
    iter_closed _ (fun _ => subset_union_left) _
  rw [← he]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, h⟩)

private theorem reach_ind (P : ι → Prop) (hs : ∀ i ∈ X \ Z, P i)
    (hp : ∀ i, P i → ∀ j, j ∉ Z → moralAdj G A i j → P j) :
    ∀ i ∈ reach G A Z X, P i := by
  unfold reach
  generalize Fintype.card ι = k
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact ih _ hi
    obtain ⟨_, hz, j, hj, hji⟩ := mem_filter.mp hi
    exact hp _ (ih _ hj) i hz hji

omit [Fintype ι] [DecidableEq ι] in
private theorem adj_symm (h : moralAdj G A i j) : moralAdj G A j i := by
  refine ⟨h.2.1, h.1, ?_⟩
  rcases h.2.2 with h | h | ⟨c, hc, hi, hj⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr ⟨c, hc, hj, hi⟩)

-- A partition with no crossing moral edge away from Z proves both directions.
private theorem cut_sep (P : ι → Prop) (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (step : ∀ i, P i → ∀ j, j ∉ Z →
      moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → P j) : DSep G X Y Z := by
  constructor
  · apply disjoint_left.mpr
    intro i hi hi'
    exact hy i (mem_sdiff.mp hi').1
      (reach_ind P (fun k hk => hx k (mem_sdiff.mp hk).1) step i hi)
  · unfold DSepDir
    rw [union_comm Y X]
    apply disjoint_left.mpr
    intro i hi hi'
    have h := reach_ind (G := G) (A := ancestors G (X ∪ Y ∪ Z)) (Z := Z) (X := Y)
      (fun k => k ∉ Z ∧ ¬ P k)
      (fun k hk => ⟨(mem_sdiff.mp hk).2, hy k (mem_sdiff.mp hk).1⟩)
      (fun k hk l hl ha => ⟨hl, fun hp => hk.2 (step l hp k hk.1 (adj_symm ha))⟩) i hi
    exact h.2 (hx i (mem_sdiff.mp hi').1)

-- Enlarge the outcome by nodes in a parent-closed set L on the far side of the cut.
private theorem extend_sep {t : ι} {L U : Finset ι}
    (ht : t ∉ Z) (hy : Disjoint Y Z) (h : DSep G {t} Y Z)
    (sub : U ⊆ L) (closed : ∀ i ∈ L, ∀ j ∈ G i, j ∈ L)
    (far : ∀ i ∈ ancestors G ({t} ∪ Y ∪ Z),
      i ∈ reach G (ancestors G ({t} ∪ Y ∪ Z)) Z {t} → i ∉ L) :
    DSep G {t} (U ∪ Y) Z := by
  let D := ancestors G ({t} ∪ Y ∪ Z)
  let E := ancestors G ({t} ∪ (U ∪ Y) ∪ Z)
  let R := reach G D Z {t}
  have he : ∀ i ∈ E, i ∈ D ∨ i ∈ L := by
    apply anc_ind
    · intro i hi
      simp only [mem_union, mem_singleton] at hi
      rcases hi with ((hi | hi | hi) | hi)
      · exact Or.inl (anc_seed _ _ (by simp [hi]))
      · exact Or.inr (sub hi)
      · exact Or.inl (anc_seed _ _ (by simp [hi]))
      · exact Or.inl (anc_seed _ _ (by simp [hi]))
    · rintro i (hi|hi) j hj
      · exact Or.inl (anc_parent hi hj)
      · exact Or.inr (closed _ hi _ hj)
  apply cut_sep (fun i => i ∈ D ∧ i ∈ R)
  · intro i hi
    exact ⟨anc_seed _ _ (mem_union_left _ (mem_union_left _ hi)),
      reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hi, by rwa [mem_singleton.mp hi]⟩)⟩
  · rintro i hi ⟨hiD, hiR⟩
    rcases mem_union.mp hi with hi | hi
    · exact far _ hiD hiR (sub hi)
    · exact disjoint_left.mp h.1 hiR (mem_sdiff.mpr ⟨hi, disjoint_left.mp hy hi⟩)
  · rintro i ⟨hiD, hiR⟩ j hj ⟨_, hjE, hij⟩
    have keep : ∀ k ∈ E, i ∈ G k → k ∈ D := fun k hk hik =>
      (he k hk).resolve_right fun hkL => far _ hiD hiR (closed _ hkL i hik)
    have ha : moralAdj G D i j := by
      rcases hij with hij | hij | ⟨k, hk, hik, hjk⟩
      · exact ⟨hiD, anc_parent hiD hij, Or.inl hij⟩
      · exact ⟨hiD, keep _ hjE hij, Or.inr (Or.inl hij)⟩
      · have hkD := keep _ hk hik
        exact ⟨hiD, anc_parent hkD hjk, Or.inr (Or.inr ⟨k, hkD, hik, hjk⟩)⟩
    exact ⟨ha.2.1, reach_step hiR hj ha⟩

-- In the graph without outgoing edges from t, take the nodes that are
-- connected to t in the ancestral moral graph and rank strictly below t.
-- This set contains the parents of t and stays closed under parents
-- when we restore the outgoing edges and remove the incoming edges.
private theorem parents_sep {t : ι} (hG : Acyclic G) (ht : t ∉ Z)
    (hy : Disjoint Y Z) (hu : DSep (under G {t}) {t} Z ∅)
    (hb : DSep (bar G {t}) {t} Y Z) :
    Disjoint (G t) Z ∧ DSep (bar G {t}) {t} (G t ∪ Y) Z := by
  let K := under G {t}
  let H := bar G {t}
  let D := ancestors K ({t} ∪ Z ∪ ∅)
  let R := reach K D ∅ {t}
  obtain ⟨r, hr⟩ := hG
  let L := (D ∩ R).filter fun i => r i < r t
  have hz : ∀ i ∈ Z, i ∈ D ∧ i ∉ R := by
    intro i hi
    exact ⟨anc_seed _ _ (by simp [hi]), fun h =>
      disjoint_left.mp hu.1 h (mem_sdiff.mpr ⟨hi, notMem_empty _⟩)⟩
  have up : ∀ i ∈ D ∩ R, r i ≤ r t → ∀ j ∈ G i, j ∈ L := by
    intro i hi hle j hj
    obtain ⟨hiD, hiR⟩ := mem_inter.mp hi
    have hlt := lt_of_lt_of_le (hr _ _ hj) hle
    have hjt : j ≠ t := fun e => hlt.ne (congrArg r e)
    have hjK : j ∈ K i := mem_sdiff.mpr ⟨hj, by simpa⟩
    have hjD := anc_parent hiD hjK
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hjD,
      reach_step hiR (notMem_empty _) ⟨hiD, hjD, Or.inl hjK⟩⟩, hlt⟩
  have sub : G t ⊆ L := by
    have htd : t ∈ D := anc_seed _ _ (by simp)
    have htr : t ∈ R := reach_seed _ _ _ _ (by simp)
    exact fun i hi => up t (mem_inter.mpr ⟨htd, htr⟩) le_rfl i hi
  have closed : ∀ i ∈ L, ∀ j ∈ H i, j ∈ L := by
    intro i hi j hj
    obtain ⟨hi', hlt⟩ := mem_filter.mp hi
    have hit : i ≠ t := fun e => hlt.ne (congrArg r e)
    exact up _ hi' hlt.le j (by simpa [H, bar, hit] using hj)
  refine ⟨disjoint_left.mpr (fun i hi hiZ =>
    (hz _ hiZ).2 (mem_inter.mp (mem_filter.mp (sub hi)).1).2), ?_⟩
  apply extend_sep ht hy hb sub closed
  let A := ancestors H ({t} ∪ Y ∪ Z)
  let B := reach H A Z {t}
  -- A node reached from t in H, other than t, lies on the Z side in K.
  -- Propagate this invariant from children to parents in the ancestral set.
  have safe : ∀ i ∈ A, i ∈ A ∧ (i ∈ B → i ≠ t → i ∈ D ∧ i ∉ R) := by
    apply anc_ind
    · intro i hi
      refine ⟨anc_seed _ _ hi, fun hiB hit => ?_⟩
      rcases mem_union.mp hi with hi | hi
      · rcases mem_union.mp hi with hi | hi
        · exact (hit (mem_singleton.mp hi)).elim
        · exact (disjoint_left.mp hb.1 hiB (mem_sdiff.mpr
            ⟨hi, disjoint_left.mp hy hi⟩)).elim
      · exact hz _ hi
    · rintro i ⟨hiA, ih⟩ j hj
      have hjA := anc_parent hiA hj
      refine ⟨hjA, fun hjB hjt => ?_⟩
      have hit : i ≠ t := by
        rintro rfl
        simp [H, bar] at hj
      have hi : i ∈ D ∧ i ∉ R := by
        by_cases hiZ : i ∈ Z
        · exact hz _ hiZ
        · exact ih (reach_step hjB hiZ ⟨hjA, hiA, Or.inr (Or.inl hj)⟩) hit
      have hjK : j ∈ K i := by simpa [K, under, H, bar, hit, hjt] using hj
      have hjD := anc_parent hi.1 hjK
      exact ⟨hjD, fun h => hi.2 (reach_step h (notMem_empty _)
        ⟨hjD, hi.1, Or.inr (Or.inl hjK)⟩)⟩
  intro i hiA hiB hiL
  obtain ⟨hi, hlt⟩ := mem_filter.mp hiL
  have hit : i ≠ t := fun e => hlt.ne (congrArg r e)
  exact ((safe _ hiA).2 hiB hit).2 (mem_inter.mp hi).2

end GraphFacts

section Probabilities

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t : ι} {U W Y Z : Finset ι}

private theorem off_eq {z x : ∀ j, V j} (hz : z ∈ off U x) :
    ∀ i ∉ U, z i = x i := (mem_filter.mp hz).2

private theorem sum_off_one (t : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {t} x, f z = ∑ s : V t, f (Function.update x t s) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty t) x f

private theorem sum_off_marg (f : (∀ j, V j) → ℝ) (h : Disjoint U Z) (x : ∀ j, V j) :
    ∑ z ∈ off U x, marg f (U ∪ Z) z = marg f Z x := by
  induction U using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [sum_off_insert hi, insert_union]
    have hi' : i ∉ S ∪ Z := by simp [hi, h.1]
    simp only [sum_marg_insert f hi']
    exact ih h.2

private theorem sum_off_cond (f : (∀ j, V j) → ℝ) (h : Disjoint U (Y ∪ Z))
    (x : ∀ j, V j) :
    ∑ z ∈ off U x, cond f (U ∪ Y) Z z = cond f Y Z x := by
  unfold cond
  rw [← sum_off_marg f h x, sum_div]
  refine sum_congr rfl fun z hz => ?_
  have e : marg f Z z = marg f Z x :=
    marg_congr _ _ fun i hi => off_eq hz i
      (fun hi' => disjoint_left.mp h hi' (mem_union_right _ hi))
  rw [e, union_assoc]

private theorem total_off (f : (∀ j, V j) → ℝ) (h : Disjoint U (Y ∪ Z))
    (x : ∀ j, V j) (hp : ∀ z ∈ off U x, 0 < marg f (U ∪ Z) z) :
    ∑ z ∈ off U x, cond f U Z z * cond f Y (U ∪ Z) z = cond f Y Z x := by
  rw [← sum_off_cond f h x]
  refine sum_congr rfl fun z hz => ?_
  unfold cond
  rw [div_mul_div_comm, mul_comm (marg f Z z), mul_div_mul_left _ _ (hp z hz).ne',
    ← union_assoc, union_comm Y U]

private theorem pos_joint (M : Model G V) (S : Finset ι) (x : ∀ j, V j) :
    0 < marg M.joint S x := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S x

private theorem cond_empty_eq (M : Model G V) (hG : Acyclic G) (S : Finset ι)
    (x : ∀ j, V j) : cond M.joint S ∅ x = marg M.joint S x := by
  have hs := M.sum_doJoint hG ∅ x
  rw [M.doJoint_empty] at hs
  rw [cond, union_empty, marg_empty, hs, div_one]

private theorem obs_indep (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (h : DSep G {t} Y Z) (x : ∀ j, V j) :
    cond M.joint Y (insert t Z) x = cond M.joint Y Z x := by
  simpa only [M.doJoint_empty, singleton_union] using
    dc.rule1 G hG M ∅ Y {t} Z x x (by simp) (by simp) (by simp) (by simp)
      (by simpa) hyz (by simpa) (by simpa using h.symm)

private theorem exchange (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htz : t ∉ Z) (h : DSep (under G {t}) {t} Z ∅) (x : ∀ j, V j) :
    cond M.joint Z {t} x = cond (M.doJoint {t} x) Z ∅ x := by
  simpa only [M.doJoint_empty, union_empty, empty_union] using
    dc.rule2 G hG M ∅ Z {t} ∅ x x (by simp) (by simp) (by simp) (by simp)
      (by simpa) (by simp) (by simp) (by simpa using h.symm)

-- Once the parents are fixed, the treatment table factors out of the margin.
private theorem factor_marg (M : Model G V) (h : G t ⊆ W) (x : ∀ j, V j) :
    marg M.joint (insert t W) x =
      M.cpt t x (x t) * marg (M.doJoint {t} x) W x := by
  unfold marg
  have e : (univ.filter (fun z : ∀ j, V j => ∀ i ∈ insert t W, z i = x i)) =
      (univ.filter (fun z : ∀ j, V j => ∀ i ∈ W, z i = x i)).filter
        (fun z => ∀ i ∈ ({t} : Finset ι), z i = x i) := by
    ext z
    simp [and_comm]
  rw [e, sum_filter, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  unfold Model.doJoint
  split_ifs with ht
  · have hc := M.local_ t z x fun j hj => (mem_filter.mp hz).2 j (h hj)
    unfold Model.joint
    rw [← prod_sdiff (singleton_subset_iff.mpr (mem_univ t)), prod_singleton,
      hc, ht _ (mem_singleton_self _), mul_comm]
  · rw [mul_zero]

-- Freeze only the input to the treatment table. This gives a positive
-- randomized treatment and leaves every treatment intervention unchanged.
private def randomize (M : Model G V) (t : ι) (base : ∀ j, V j) :
    Model (bar G {t}) V where
  cpt i x := M.cpt i (if i = t then base else x)
  local_ i x x' hx := by
    by_cases hi : i = t
    · simp [hi]
    · simp only [ite_eq_right hi]
      apply M.local_
      simpa [bar, hi] using hx
  pos i _ v := M.pos i _ v
  norm i _ := M.norm i _

private theorem randomize_do (M : Model G V) (t : ι) (base x : ∀ j, V j) :
    (randomize M t base).doJoint {t} x = M.doJoint {t} x := by
  funext w
  unfold Model.doJoint
  split_ifs
  · refine prod_congr rfl fun i hi => ?_
    have hi' : i ≠ t := by simpa using (mem_sdiff.mp hi).2
    simp [randomize, hi']
  · rfl

private theorem randomize_cond (M : Model G V) (t : ι) (base x : ∀ j, V j)
    (W Z : Finset ι) :
    cond (randomize M t base).joint W (insert t Z) x =
      cond (M.doJoint {t} x) W Z x := by
  let N := randomize M t base
  have ht : bar G {t} t = ∅ := by simp [bar]
  rw [cond, union_insert, factor_marg N (by rw [ht]; exact empty_subset (W ∪ Z)),
    factor_marg N (by rw [ht]; exact empty_subset Z),
    mul_div_mul_left _ _ (N.pos t x (x t)).ne', randomize_do, cond]

private theorem stable_cond (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htw : t ∉ W) (htz : t ∉ Z) (hwz : Disjoint W Z)
    (h : DSep (bar G {t}) {t} W Z) (x z : ∀ j, V j)
    (he : ∀ i ∈ W ∪ Z, z i = x i) :
    cond (M.doJoint {t} z) W Z z = cond (M.doJoint {t} x) W Z x := by
  have hb : Acyclic (bar G {t}) := by
    obtain ⟨r, hr⟩ := hG
    refine ⟨r, fun i j hj => hr i j ?_⟩
    unfold bar at hj
    split_ifs at hj
    · exact (notMem_empty _ hj).elim
    · exact hj
  rw [← randomize_cond M t x z, ← randomize_cond M t x x,
    obs_indep dc _ hb htw htz hwz h z, obs_indep dc _ hb htw htz hwz h x]
  exact cond_congr _ _ _ he

-- Exchange gives the denominator of the observational conditional,
-- and factor_marg gives its numerator.
private theorem weighted_cond (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htz : t ∉ Z) (hu : DSep (under G {t}) {t} Z ∅)
    (hw : G t ⊆ W) (x : ∀ j, V j) :
    cond M.joint {t} ∅ x * cond M.joint W (insert t Z) x =
      M.cpt t x (x t) * cond (M.doJoint {t} x) W Z x := by
  have e := exchange dc M hG htz hu x
  rw [cond, union_comm Z, singleton_union, cond, union_empty, marg_empty,
    M.sum_doJoint hG, div_one] at e
  have denom := (div_eq_iff (pos_joint M {t} x).ne').mp e
  rw [cond_empty_eq M hG, cond, union_insert, factor_marg M
    (Subset.trans hw (subset_union_left (s₂ := Z))), denom, cond, ← mul_div_assoc,
    mul_comm (marg (M.doJoint {t} x) Z x), ← mul_div_assoc,
    mul_div_mul_left _ _ (pos_joint M {t} x).ne']

private theorem update_off (ht : t ∉ U) (x : ∀ j, V j) (s : V t)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off U x, f (Function.update z t s) =
      ∑ z ∈ off U (Function.update x t s), f z := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    have hit : i ≠ t := fun h => ht (mem_insert.mpr (Or.inl h.symm))
    have htS : t ∉ S := fun h => ht (mem_insert_of_mem h)
    rw [sum_off_insert hi, sum_off_insert hi]
    simp only [Function.update_comm hit]
    exact ih htS (fun z => ∑ u : V i, f (Function.update z i u))

private noncomputable def avg (P : (∀ j, V j) → ℝ) (t : ι) (Y Z : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {t} x, cond P {t} ∅ z * cond P Y (insert t Z) z

private theorem avg_marg (P : (∀ j, V j) → ℝ) (ht : t ∉ U)
    (h : Disjoint U (Y ∪ Z)) (x : ∀ j, V j) :
    ∑ z ∈ off U x, avg P t (U ∪ Y) Z z = avg P t Y Z x := by
  simp only [avg, sum_off_one]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [update_off ht x s (fun z => cond P {t} ∅ z * cond P (U ∪ Y) (insert t Z) z)]
  have hd : Disjoint U (Y ∪ insert t Z) := by
    rw [union_insert, disjoint_insert_right]
    exact ⟨ht, h⟩
  rw [← sum_off_cond P hd (Function.update x t s), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e : cond P {t} ∅ z = cond P {t} ∅ (Function.update x t s) := by
    apply cond_congr
    intro i hi
    simp only [union_empty, mem_singleton] at hi
    subst i
    exact off_eq hz _ ht
  rw [e]

-- Under observational separation, the average just returns the ordinary conditional.
private theorem avg_obs (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (h : DSep G {t} Y Z) (x : ∀ j, V j) :
    avg M.joint t Y Z x = cond M.joint Y (insert t Z) x := by
  have ind := obs_indep dc M hG hty htz hyz h
  have he : ∀ s : V t, cond M.joint Y Z (Function.update x t s) =
      cond M.joint Y Z x := by
    intro s
    exact cond_congr _ _ _ fun i hi => Function.update_of_ne
      (by rintro rfl; simp [hty, htz] at hi) _ _
  simp only [avg, sum_off_one, ind, he]
  rw [← sum_mul, sum_cond_one M.joint (notMem_empty t) x (pos_joint M ∅ x), one_mul]

-- For an outcome set containing all parents we can sum the table weights directly.
private theorem avg_full (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htw : t ∉ W) (htz : t ∉ Z) (hwz : Disjoint W Z) (hw : G t ⊆ W)
    (hu : DSep (under G {t}) {t} Z ∅) (hb : DSep (bar G {t}) {t} W Z)
    (x : ∀ j, V j) :
    avg M.joint t W Z x = cond (M.doJoint {t} x) W Z x := by
  have ht : t ∉ W ∪ Z := by simp [htw, htz]
  have he : ∀ s : V t, cond (M.doJoint {t} (Function.update x t s)) W Z
      (Function.update x t s) = cond (M.doJoint {t} x) W Z x := by
    intro s
    apply stable_cond dc M hG htw htz hwz hb
    exact fun i hi => Function.update_of_ne (by rintro rfl; exact ht hi) _ _
  have hc : ∀ s : V t, M.cpt t (Function.update x t s) = M.cpt t x := by
    intro s
    exact M.local_ _ _ _ fun i hi => Function.update_of_ne
      (by rintro rfl; exact htw (hw hi)) _ _
  simp only [avg, sum_off_one, weighted_cond dc M hG htz hu hw, he, hc,
    Function.update_self]
  rw [← sum_mul, M.norm, one_mul]

-- Sum out precisely the parents outside Y, since Y can itself contain parents.
private theorem avg_do (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (hu : DSep (under G {t}) {t} Z ∅) (hb : DSep (bar G {t}) {t} Y Z)
    (x : ∀ j, V j) :
    avg M.joint t Y Z x = cond (M.doJoint {t} x) Y Z x := by
  obtain ⟨hp, hs⟩ := parents_sep hG htz hyz hu hb
  have ht : t ∉ G t := by
    obtain ⟨r, hr⟩ := hG
    exact fun h => lt_irrefl _ (hr _ _ h)
  let L := G t \ Y
  have htl : t ∉ L := fun h => ht (mem_sdiff.mp h).1
  have hd : Disjoint L (Y ∪ Z) := disjoint_union_right.mpr
    ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset hp⟩
  rw [← avg_marg M.joint htl hd x, ← sum_off_cond _ hd x]
  refine sum_congr rfl fun z hz => ?_
  have e : M.doJoint {t} x = M.doJoint {t} z := by
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi]
    exact (off_eq hz _ htl).symm
  rw [e, show L ∪ Y = G t ∪ Y from sdiff_union_self_eq_union]
  exact avg_full dc M hG (by simp [ht, hty]) htz (disjoint_union_left.mpr ⟨hp, hyz⟩)
    subset_union_left hu hs z

private theorem identify_sum (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (h : (DSep G {t} Y Z ∧ DSep (under G {t}) {t} Y ∅) ∨
      (DSep (under G {t}) {t} Z ∅ ∧ DSep (bar G {t}) {t} Y Z))
    (x : ∀ j, V j) :
    ∑ z ∈ off Z x, cond M.joint Z {t} z * avg M.joint t Y Z z =
      cond (M.doJoint {t} x) Y ∅ x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← exchange dc M hG hty h2 x]
    have hd : Disjoint Z (Y ∪ {t}) :=
      disjoint_union_right.mpr ⟨hyz.symm, disjoint_singleton_right.mpr htz⟩
    rw [← total_off M.joint hd x (fun z _ => pos_joint M _ z)]
    simp only [avg_obs dc M hG hty htz hyz h1, union_singleton]
  · have he : ∀ z ∈ off Z x, M.doJoint {t} z = M.doJoint {t} x := by
      intro z hz
      apply M.doJoint_congr
      intro i hi
      rw [mem_singleton.mp hi]
      exact off_eq hz _ htz
    have hd : Disjoint Z (Y ∪ ∅) := by simpa using hyz.symm
    have hp : ∀ z ∈ off Z x, 0 < marg (M.doJoint {t} x) (Z ∪ ∅) z := by
      intro z hz
      rw [← he _ hz]
      exact M.marg_doJoint_pos _ _ _
    rw [← total_off _ hd x hp]
    refine sum_congr rfl fun z hz => ?_
    rw [exchange dc M hG htz h1 z, avg_do dc M hG hty htz hyz h1 h2 z,
      he _ hz, union_empty]

-- Combine the two outer factors before considering the criterion or a removal.
private theorem chain_sets (M : Model G V) (A B W : Finset ι) (x : ∀ j, V j) :
    cond M.joint A (B ∪ W) x * cond M.joint B W x =
      cond M.joint (A ∪ B) W x := by
  unfold cond
  rw [union_assoc, div_mul_div_cancel₀ (pos_joint M (B ∪ W) x).ne']

private theorem chain_insert (M : Model G V) (v : ι) (A W : Finset ι)
    (x : ∀ j, V j) :
    cond M.joint {v} W x * cond M.joint A (insert v W) x =
      cond M.joint (insert v A) W x := by
  rw [mul_comm]
  simpa only [singleton_union, union_singleton] using chain_sets M A {v} W x

-- If v is independent of treatment given Z, its conditional weight is
-- the same for the outer treatment and each copy in the inner average.
private theorem avg_chain (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    {v : ι} (htv : t ≠ v) (htz : t ∉ Z) (hvz : v ∉ Z)
    (h : DSep G {t} {v} Z) (Y : Finset ι) (x : ∀ j, V j) :
    cond M.joint {v} (insert t Z) x * avg M.joint t Y (insert v Z) x =
      avg M.joint t (insert v Y) Z x := by
  have hind := obs_indep dc M hG (by simpa using htv : t ∉ ({v} : Finset ι))
    htz (disjoint_singleton_left.mpr hvz) h
  unfold avg
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e : cond M.joint {v} Z z = cond M.joint {v} Z x := by
    apply cond_congr
    intro i hi
    exact off_eq hz i (by
      intro hit
      rw [mem_singleton.mp hit] at hi
      simp [htv, htz] at hi)
  rw [hind x, ← e, ← hind z, insert_comm t v, mul_left_comm, chain_insert]

-- For the second removal condition the outcome ignores v at every
-- value of the inner treatment.
private theorem avg_ignore (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    {v : ι} (htv : t ≠ v) (hty : t ∉ Y) (hvy : v ∉ Y) (hvz : v ∉ Z)
    (hyz : Disjoint Y Z) (h : DSep G Y {v} (insert t Z))
    (x : ∀ j, V j) (u : V v) :
    avg M.joint t Y (insert v Z) (Function.update x v u) = avg M.joint t Y Z x := by
  have hv : v ∉ insert t Z := by simp [htv.symm, hvz]
  have hind := obs_indep dc M hG hvy hv (disjoint_insert_right.mpr ⟨hty, hyz⟩) h.symm
  simp only [avg, sum_off_one, insert_comm t v, hind, Function.update_comm htv.symm]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  · apply cond_congr
    intro i hi
    simp only [union_empty, mem_singleton] at hi
    subst i
    exact Function.update_of_ne htv _ _
  · apply cond_congr
    intro i hi
    exact Function.update_of_ne (by rintro rfl; simp [hvy, htv.symm, hvz] at hi) _ _

private noncomputable def value (M : Model G V) (t : ι) (Y Z : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off Z x, cond M.joint Z {t} z * avg M.joint t Y Z z

private theorem value_insert (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    {v : ι} (hty : t ∉ Y) (htv : t ≠ v) (htz : t ∉ Z) (hvy : v ∉ Y)
    (hvz : v ∉ Z) (hyz : Disjoint Y Z)
    (h : DSep G {t} {v} Z ∨ DSep G Y {v} (insert t Z)) (x : ∀ j, V j) :
    value M t Y (insert v Z) x = value M t Y Z x := by
  unfold value
  rw [sum_off_insert hvz]
  refine sum_congr rfl fun z _ => ?_
  have e : ∀ u : V v, cond M.joint Z {t} (Function.update z v u) =
      cond M.joint Z {t} z := fun u =>
    cond_congr _ _ _ fun i hi => Function.update_of_ne
      (by rintro rfl; simp [hvz, htv.symm] at hi) _ _
  have factor : ∀ w : ∀ j, V j, cond M.joint (insert v Z) {t} w =
      cond M.joint Z {t} w * cond M.joint {v} (insert t Z) w := by
    intro w
    rw [mul_comm]
    simpa only [union_singleton, singleton_union] using (chain_sets M {v} Z {t} w).symm
  simp only [factor, e, mul_assoc, ← mul_sum]
  rcases h with h | h
  · simp only [avg_chain dc M hG htv htz hvz h]
    have hd : Disjoint ({v} : Finset ι) (Y ∪ Z) := by simp [hvy, hvz]
    simpa only [sum_off_one, singleton_union] using congrArg
      (fun a => cond M.joint Z {t} z * a)
      (avg_marg M.joint (t := t) (by simpa using htv : t ∉ ({v} : Finset ι)) hd z)
  · simp only [avg_ignore dc M hG htv hty hvy hvz hyz h, ← sum_mul]
    rw [sum_cond_one M.joint (by simp [htv.symm, hvz] : v ∉ insert t Z) z
      (pos_joint M _ z), one_mul]

end Probabilities

section Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem eval_binding {V : Fin n → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (M : Model G V) (hR : Binding R t y) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M t {y} (R 2 ∪ R 3) x := by
  have pair : ∀ z : ∀ j, V j, cond M.joint (R 2) (insert t (R 3)) z *
      cond M.joint (R 3) {t} z = cond M.joint (R 2 ∪ R 3) {t} z := by
    intro z
    simpa only [union_singleton] using chain_sets M (R 2) (R 3) {t} z
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hR.treatment, hR.outcome, singleton_union, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, ← mul_assoc, pair]
  rfl

private theorem binding_disjoint (hR : Binding R t y) :
    t ∉ ({y} : Finset (Fin n)) ∧ t ∉ R 2 ∪ R 3 ∧
      Disjoint ({y} : Finset (Fin n)) (R 2 ∪ R 3) := by
  rw [← disjoint_singleton_left, ← disjoint_singleton_left, ← hR.treatment,
    ← hR.outcome, disjoint_union_right, disjoint_union_right]
  exact ⟨hR.disjoint 0 1 (by decide), ⟨hR.disjoint 0 2 (by decide),
    hR.disjoint 0 3 (by decide)⟩, hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩

private theorem binding_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub : ∀ j, remove R i v j ⊆ R j := by
    intro j
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne hj]
  refine ⟨?_, ?_, fun j k hjk => disjoint_of_subset_left (sub j)
    (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))⟩
  · rw [remove, Function.update_of_ne, hR.treatment]
    exact fun h => (by have := congrArg Fin.val h; simp at this)
  · rw [remove, Function.update_of_ne, hR.outcome]
    exact fun h => (by have := congrArg Fin.val h; simp at this)

-- The role sets were disjoint, so precisely v was lost from their union.
private theorem union_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) :
    R 2 ∪ R 3 = insert v (remove R i v 2 ∪ remove R i v 3) ∧
      v ∉ remove R i v 2 ∪ remove R i v 3 := by
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · change v ∈ R 2 at hv
    change R 2 ∪ R 3 = insert v ((R 2 \ {v}) ∪ R 3) ∧ v ∉ (R 2 \ {v}) ∪ R 3
    have h3 := disjoint_left.mp (hR.disjoint 2 3 (by decide)) hv
    rw [sdiff_singleton_eq_erase, ← insert_union, insert_erase hv]
    simp [h3]
  · change v ∈ R 3 at hv
    change R 2 ∪ R 3 = insert v (R 2 ∪ (R 3 \ {v})) ∧ v ∉ R 2 ∪ (R 3 \ {v})
    have h2 := disjoint_left.mp (hR.disjoint 3 2 (by decide)) hv
    rw [sdiff_singleton_eq_erase, ← union_insert, insert_erase hv]
    simp [h2]

private theorem drop_sep (i : Fin 2) (v : Fin n)
    (hr : Binding (remove R i v) t y) (hd : (D i).HoldsSets G (isolateRole R i v)) :
    DSep G {t} {v} (remove R i v 2 ∪ remove R i v 3) ∨
    DSep G {y} {v} (insert t (remove R i v 2 ∪ remove R i v 3)) := by
  have same : ∀ j : Fin 2, D j = D 0 := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [same i] at hd
  change (Crit.or (.dsep ⟨[], []⟩ [0] [4] [2, 3])
    (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])).HoldsSets G (isolateRole R i v) at hd
  simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hd
  rw [← singleton_union, ← hr.treatment, ← hr.outcome]
  exact hd

end Bindings

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hp
  change Crit.Pruned C D G R at hp
  induction hp with
  | base R hc =>
    intro card M x
    obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
    simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
      under_empty, hR.treatment, hR.outcome] at hc
    rw [eval_binding M hR, M.effect_eq_cond hG]
    exact identify_sum (dc n card) M hG hty htz hyz hc x
  | step R i v hv hd _ ih =>
    intro card M x
    have hr := binding_remove hR i v
    obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
    obtain ⟨he, hvz⟩ := union_remove hR i v hv
    rw [he, mem_insert, not_or] at htz
    rw [he, disjoint_insert_right] at hyz
    rw [← ih hr card M x, eval_binding M hR, eval_binding M hr, he]
    exact value_insert (dc n card) M hG hty htz.1 htz.2 hyz.1 hvz hyz.2 (drop_sep i v hr hd) x

end Front

namespace Adjust

def F : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) (.prob 1 {2})))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- When a variable `B` may be removed, from A: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]
section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

/-- Sum out the coordinates of A one at a time, keeping the values on S. -/
private theorem sum_marg_set (f : (∀ j, V j) → ℝ) {A S : Finset ι}
    (h : Disjoint A S) (x : ∀ j, V j) :
    ∑ z ∈ off A x, marg f (A ∪ S) z = marg f S x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert v A hv ih =>
    obtain ⟨hvS, hAS⟩ := disjoint_insert_left.mp h
    have hv' : v ∉ A ∪ S := by simp [hv, hvS]
    rw [sum_off_insert hv, insert_union]
    simp only [sum_marg_insert f hv']
    exact ih hAS

private theorem fixed_off {A S : Finset ι} (h : Disjoint A S)
    {z x : ∀ j, V j} (hz : z ∈ off A x) :
    ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

private theorem marg_ne (S : Finset ι) (x : ∀ j, V j) :
    marg M.joint S x ≠ 0 := by
  rw [← M.doJoint_empty x]
  exact (M.marg_doJoint_pos ∅ S x).ne'

private theorem chain (A Y W : Finset ι) (z : ∀ j, V j) :
    cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint (A ∪ Y) W z := by
  unfold cond
  rw [union_assoc, union_left_comm Y A W, div_mul_div_comm,
    mul_comm (marg M.joint W z), mul_div_mul_left _ _ (marg_ne M _ _)]

private theorem sum_cond_set {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint (A ∪ Y) W z = cond M.joint Y W x := by
  unfold cond
  rw [union_assoc, ← sum_marg_set M.joint (disjoint_union_right.mpr ⟨hAY, hAW⟩) x,
    Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [marg_congr M.joint W (fixed_off hAW hz)]

private theorem total {A Y W : Finset ι}
    (hAY : Disjoint A Y) (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  simp only [chain]
  exact sum_cond_set M hAY hAW x

private theorem weights_one {A W : Finset ι} (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z = 1 := by
  simpa [cond, div_self (marg_ne M W x)] using
    sum_cond_set M (disjoint_empty_right A) hAW x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem obs_rule1 {Y Z W : Finset ι} (hYZ : Disjoint Y Z)
    (hYW : Disjoint Y W) (hZW : Disjoint Z W) (hs : DSep G Y Z W)
    (x : ∀ j, V j) :
    cond M.joint Y (Z ∪ W) x = cond M.joint Y W x := by
  have h := dc.rule1 G hG M ∅ Y Z W x x (fun _ _ => rfl)
    (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    hYZ hYW hZW (by simpa using hs)
  simpa only [Model.doJoint_empty] using h

/-- Either independence allows averaging over A given T and W, even
though the outcome factor conditions only on A and W. -/
private theorem average {T Y A W : Finset ι}
    (hTA : Disjoint T A) (hYA : Disjoint Y A) (hTW : Disjoint T W)
    (hYW : Disjoint Y W) (hAW : Disjoint A W)
    (hs : DSep G T A W ∨ DSep G Y A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A (T ∪ W) z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  rcases hs with ht | hy
  · simp only [obs_rule1 M dc hG hTA.symm hAW hTW ht.symm]
    exact total M hYA.symm hAW x
  · have hone := weights_one M (disjoint_union_right.mpr ⟨hTA.symm, hAW⟩) x
    calc
      _ = ∑ z ∈ off A x, cond M.joint A (T ∪ W) z * cond M.joint Y W x := by
        refine sum_congr rfl fun z hz => ?_
        rw [obs_rule1 M dc hG hYA hYW hAW hy z,
          cond_congr M.joint Y W (fixed_off (disjoint_union_right.mpr ⟨hYA.symm, hAW⟩) hz)]
      _ = _ := by rw [← Finset.sum_mul, hone, one_mul]

private noncomputable def adjust (T Y A : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off A x, cond M.joint A T z * cond M.joint Y A z

omit dc hG in
private theorem split_off {A : Finset ι} {v : ι} (hv : v ∉ A) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off ({v} ∪ A) x, f z = ∑ z ∈ off A x, ∑ w ∈ off {v} z, f w := by
  have one (z : ∀ j, V j) :
      ∑ w ∈ off {v} z, f w = ∑ u : V v, f (Function.update z v u) := by
    simpa [off_empty] using sum_off_insert (notMem_empty v) z f
  rw [singleton_union, sum_off_insert hv]
  simp only [one]

/-- Factor out P(A | T) and average the two remaining factors over v. -/
private theorem adjust_remove {T Y A : Finset ι} {v : ι}
    (hv : v ∉ A) (ht : Disjoint T ({v} ∪ A)) (hy : Disjoint Y ({v} ∪ A))
    (hs : DSep G T {v} A ∨ DSep G Y {v} A) (x : ∀ j, V j) :
    adjust M T Y ({v} ∪ A) x = adjust M T Y A x := by
  obtain ⟨htv, hta⟩ := disjoint_union_right.mp ht
  obtain ⟨hyv, hya⟩ := disjoint_union_right.mp hy
  have hva : Disjoint {v} A := disjoint_singleton_left.mpr hv
  unfold adjust
  rw [split_off hv]
  refine sum_congr rfl fun z _ => ?_
  rw [← average M dc hG htv hyv hta hya hva hs z, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e := cond_congr M.joint A T (fixed_off (disjoint_union_right.mpr ⟨hva, htv.symm⟩) hw)
  rw [← e, union_comm T A, ← mul_assoc, chain, union_comm A {v}]

private theorem adjust_base {t y : ι} {A : Finset ι} (hty : Disjoint ({t} : Finset ι) {y})
    (hta : Disjoint {t} A) (hya : Disjoint {y} A)
    (hc : (DSep (bar G {t}) {t} {y} ∅ ∧ DSep G {t} A ∅) ∨
          (DSep (bar G {t}) {t} {y} ∅ ∧ DSep G A {y} ∅) ∨
          (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {t} {y} A)) (x : ∀ j, V j) :
    adjust M {t} {y} A x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  have drop (hb : DSep (bar G {t}) {t} {y} ∅)
      (hs : DSep G {t} A ∅ ∨ DSep G {y} A ∅) :
      adjust M {t} {y} A x = cond (M.doJoint {t} x) {y} ∅ x := by
    have h3 := dc.rule3 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hty.symm (by simp) (by simp) (by simpa using hb.symm)
    have hav := average M dc hG hta hya (disjoint_empty_right _) (disjoint_empty_right _)
      (disjoint_empty_right _) hs x
    simp only [empty_union, Model.doJoint_empty] at h3
    simpa only [adjust, union_empty] using hav.trans h3.symm
  rcases hc with ⟨hb, ht⟩ | ⟨hb, hy⟩ | ⟨hu, hs⟩
  · exact drop hb (.inl ht)
  · exact drop hb (.inr hy.symm)
  · have h2 := dc.rule2 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hty.symm (by simp) (by simp) (by simpa using hu.symm)
    simp only [empty_union, union_empty, Model.doJoint_empty] at h2
    have hall := total M hya.symm hta.symm x
    rw [union_comm A {t}] at hall
    simp only [obs_rule1 M dc hG hty.symm hya hta hs.symm] at hall
    exact hall.trans h2

end Probability

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hb hp card M x
  simp only [F, Formula.bindSets, singleton_biUnion]
  change adjust M (R 0) (R 1) (R 2) x = M.effect t y x
  change Crit.Pruned C D G R at hp
  induction hp with
  | base R hc =>
    have hty := hb.disjoint 0 1 (by decide)
    have hta := hb.disjoint 0 2 (by decide)
    have hya := hb.disjoint 1 2 (by decide)
    simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
    simp only [hb.treatment, hb.outcome] at hty hta hya hc ⊢
    exact adjust_base M (dc n card) hG hty hta hya hc x
  | step R i v hv hd _ ih =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change v ∈ R 2 at hv
    let S := remove R 0 v
    have e0 : S 0 = R 0 := rfl
    have e1 : S 1 = R 1 := rfl
    have e2 : S 2 = R 2 \ {v} := rfl
    have sub (j : Fin 3) : S j ⊆ R j := by
      by_cases hj : j = 2
      · subst j
        rw [e2]
        exact sdiff_subset
      · change Function.update R 2 (R 2 \ {v}) j ⊆ R j
        rw [Function.update_of_ne hj]
    have hb' : Binding S t y :=
      ⟨e0.trans hb.treatment, e1.trans hb.outcome, fun j k hjk =>
        disjoint_of_subset_left (sub j)
          (disjoint_of_subset_right (sub k) (hb.disjoint j k hjk))⟩
    have hs : DSep G (R 0) {v} (S 2) ∨ DSep G (R 1) {v} (S 2) := by
      simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    have eu : {v} ∪ S 2 = R 2 := by
      rw [e2, sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
    have hv' : v ∉ S 2 := by simp [e2]
    have ht : Disjoint (R 0) ({v} ∪ S 2) := eu.symm ▸ hb.disjoint 0 2 (by decide)
    have hy : Disjoint (R 1) ({v} ∪ S 2) := eu.symm ▸ hb.disjoint 1 2 (by decide)
    rw [← eu, adjust_remove M (dc n card) hG hv' ht hy hs x]
    exact ih hb'

end Adjust

section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}

-- Iterating an extensive operation on a finite set reaches a fixed point.
private theorem closure_fixed (f : Finset ι → Finset ι)
    (hf : ∀ S, S ⊆ f S) (S : Finset ι) :
    f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S := by
  have grow : ∀ k : ℕ, f (f^[k] S) ≠ f^[k] S → k < (f (f^[k] S)).card := by
    intro k
    induction k with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _)
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have prev : f (f^[k] S) ≠ f^[k] S := by
        intro he
        exact h (congrArg f he)
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih prev))
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
  by_contra h
  exact (not_lt_of_ge (card_le_univ _)) (grow _ h)

omit [Fintype ι] [DecidableEq ι] in
private theorem iterate_invariant (f : Finset ι → Finset ι)
    (P : Finset ι → Prop) (step : ∀ S, P S → P (f S))
    {S : Finset ι} (start : P S) (k : ℕ) : P (f^[k] S) := by
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

-- After cutting incoming edges to t, it is isolated in the ancestral
-- moral graph whenever it is not an ancestor of y.
private theorem separated_of_nonancestor {t y : ι} (hty : t ≠ y)
    (hna : t ∉ ancestors G {y}) : DSep (bar G {t}) {t} {y} ∅ := by
  let A := ancestors G {y}
  let H := bar G {t}
  let U := ancestors H {t, y}
  have hy : y ∈ A :=
    iterate_invariant (addParents G) (fun S => y ∈ S)
      (fun _ h => mem_union_left _ h) (mem_singleton_self y) _
  have closed : addParents G A = A :=
    closure_fixed (addParents G) (fun _ _ h => mem_union_left _ h) _
  have parent : ∀ {i j}, i ∈ A → j ∈ H i → j ∈ A := by
    intro i j hi hj
    have hi' : i ≠ t := fun e => hna (e ▸ hi)
    have hj' : j ∈ G i := by simpa [H, bar, hi'] using hj
    exact closed ▸ (show j ∈ addParents G A from
      mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj'⟩))
  have root : H t = ∅ := by simp [H, bar]
  have sub : U ⊆ insert t A := by
    apply iterate_invariant (addParents H) (fun S => S ⊆ insert t A)
    · intro S hS j hj
      rcases mem_union.mp hj with h | h
      · exact hS h
      obtain ⟨_, i, hi, hp⟩ := mem_filter.mp h
      rcases mem_insert.mp (hS hi) with rfl | hi'
      · simp [root] at hp
      exact mem_insert_of_mem (parent hi' hp)
    · simp [hy]
  have out : ∀ i ∈ U, t ∉ H i := by
    intro i hi ht
    rcases mem_insert.mp (sub hi) with rfl | hi'
    · simp [root] at ht
    exact hna (parent hi' ht)
  have iso : ∀ i j, moralAdj H U i j → i ≠ t ∧ j ≠ t := by
    rintro i j ⟨hi, hj, h⟩
    constructor
    · rintro rfl
      rcases h with h | h | ⟨c, hc, ht, _⟩
      · simp [root] at h
      · exact out _ hj h
      · exact out c hc ht
    · rintro rfl
      rcases h with h | h | ⟨c, hc, _, ht⟩
      · exact out _ hi h
      · simp [root] at h
      · exact out c hc ht
  have avoid : ∀ (i j : ι), i ≠ j → (i = t ∨ j = t) →
      j ∉ (addNeighbours H U ∅)^[Fintype.card ι] {i} := by
    intro i j hij h
    rcases h with rfl | rfl
    · have fix : addNeighbours H U ∅ {i} = {i} := by
        ext k
        simp [addNeighbours]
        exact fun e => ((iso i k e).1 rfl).elim
      rw [Function.iterate_fixed fix]
      exact fun e => hij (mem_singleton.mp e).symm
    · apply iterate_invariant (addNeighbours H U ∅) (fun S => j ∉ S)
      · intro S hS hj
        rcases mem_union.mp hj with h | h
        · exact hS h
        obtain ⟨_, _, k, _, e⟩ := mem_filter.mp h
        exact (iso k j e).2 rfl
      · simp [Ne.symm hij]
  unfold DSep DSepDir
  simp only [union_empty, sdiff_empty, singleton_union, disjoint_singleton_right]
  rw [show ({y, t} : Finset ι) = {t, y} by ext; simp [or_comm]]
  exact ⟨avoid t y hty (.inl rfl), avoid y t hty.symm (.inr rfl)⟩

end GraphFacts

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K W T Y A B : Finset ι}

-- Split an assignment sum into successive sums over two disjoint blocks.
private lemma sum_off_union (h : Disjoint A B) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ q ∈ off A x, ∑ z ∈ off B q, f z := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp only [union_empty, off_empty, Finset.sum_singleton]
  | @insert i B hi ih =>
    obtain ⟨hiA, hab⟩ := disjoint_insert_right.mp h
    rw [union_insert, sum_off_insert (by simp [hi, hiA] : i ∉ A ∪ B), ih hab]
    simp only [sum_off_insert hi]

private lemma off_agree {z x : ∀ j, V j} (hz : z ∈ off W x) (h : Disjoint W K) :
    ∀ i ∈ K, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp h.symm hi)

private lemma sum_marg_union (f : (∀ j, V j) → ℝ) (h : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, marg f (W ∪ K) z = marg f K x := by
  induction W using Finset.induction_on with
  | empty => simp only [empty_union, off_empty, Finset.sum_singleton]
  | @insert i W hi ih =>
    obtain ⟨hiK, hw⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f (by simp [hi, hiK] : i ∉ W ∪ K)]
    exact ih hw

-- Intervene on X, observe K, and evaluate the event S.
private def pr (X S K : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) S K z

private lemma pr_const (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    {z x : ∀ j, V j} (hz : z ∈ off W x) :
    pr M X S K z = pr M X S K x := by
  unfold pr
  rw [M.doJoint_congr X (off_agree hz hx)]
  exact cond_congr _ _ _ (off_agree hz (disjoint_union_right.mpr ⟨hs, hk⟩))

private lemma pr_empty (X K : Finset ι) (z : ∀ j, V j) : pr M X ∅ K z = 1 := by
  rw [pr, cond, empty_union, div_self (M.marg_doJoint_pos X K z).ne']

private lemma pr_chain (X W S K : Finset ι) (z : ∀ j, V j) :
    pr M X W K z * pr M X S (W ∪ K) z = pr M X (W ∪ S) K z := by
  unfold pr cond
  rw [union_left_comm S W K, union_assoc W S K, div_mul_div_comm,
    mul_comm (marg _ K z), mul_div_mul_left _ _ (M.marg_doJoint_pos X (W ∪ K) z).ne']

private lemma pr_marg (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    ∑ z ∈ off W x, pr M X (W ∪ S) K z = pr M X S K x := by
  unfold pr cond
  rw [union_assoc W S K, ← sum_marg_union (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hs, hk⟩) x, Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (off_agree hz hx), marg_congr _ K (off_agree hz hk)]

private lemma pr_total (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K)
    (x : ∀ j, V j) :
    pr M X S K x = ∑ z ∈ off W x, pr M X W K z * pr M X S (W ∪ K) z := by
  simp only [pr_chain, pr_marg M hx hs hk]

private lemma pr_norm (hx : Disjoint W X) (hk : Disjoint W K) (x : ∀ j, V j) :
    ∑ z ∈ off W x, pr M X W K z = 1 := by
  simpa only [union_empty, pr_empty] using pr_marg M hx (disjoint_empty_right W) hk x

variable {C' D' E : Finset ι}

-- D-separation remains true on shrinking the endpoints and moving
-- some of them into the conditioning set.
omit [Fintype ι] [DecidableEq ι] in
private lemma iter_subset {f g : Finset ι → Finset ι}
    (h : ∀ S R, S ⊆ R → f S ⊆ g R) (h₀ : X ⊆ Y) (n : ℕ) :
    f^[n] X ⊆ g^[n] Y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

private lemma dir_small (h : DSepDir G X Y K) (ha : A ⊆ X) (hb : B ⊆ Y)
    (hk : K ⊆ W) (hw : W ⊆ X ∪ Y ∪ K) : DSepDir G A B W := by
  have sub : A ∪ B ∪ W ⊆ X ∪ Y ∪ K :=
    union_subset (Subset.trans (union_subset_union ha hb) subset_union_left) hw
  have anc : ancestors G (A ∪ B ∪ W) ⊆ ancestors G (X ∪ Y ∪ K) := by
    apply iter_subset _ sub
    intro S R hs j hj
    rcases mem_union.mp hj with m | m
    · exact mem_union_left _ (hs m)
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp m
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hs hi, he⟩)
  refine disjoint_of_subset_right (sdiff_subset_sdiff hb hk)
    (disjoint_of_subset_left ?_ h)
  apply iter_subset _ (sdiff_subset_sdiff ha hk)
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hs hj)
  obtain ⟨_, hz, i, hi, hiA, hjA, he⟩ := mem_filter.mp hj
  refine mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, fun m => hz (hk m), i, hs hi, anc hiA, anc hjA, ?_⟩)
  rcases he with he | he | ⟨c, hc, hi', hj'⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr ⟨c, anc hc, hi', hj'⟩)

private lemma smaller (h : DSep G X Y K) (ha : A ⊆ X) (hb : B ⊆ Y)
    (hk : K ⊆ W) (hw : W ⊆ X ∪ Y ∪ K) : DSep G A B W :=
  ⟨dir_small h.1 ha hb hk hw, dir_small h.2 hb ha hk (by rwa [union_comm Y X])⟩

private lemma partLeft (h : DSep G (A ∪ B) Y K) : DSep G A Y K :=
  smaller h subset_union_left Subset.rfl Subset.rfl subset_union_right

private lemma partRight (h : DSep G (A ∪ B) Y K) : DSep G B Y K :=
  smaller h subset_union_right Subset.rfl Subset.rfl subset_union_right

private lemma weak (h : DSep G (A ∪ B) Y K) : DSep G A Y (B ∪ K) :=
  smaller h subset_union_left Subset.rfl subset_union_right
    (union_subset_union (Subset.trans subset_union_right subset_union_left) Subset.rfl)

-- Conditional averaging as an operator on functions of the assignment.
private def av (S : Finset ι) (g f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off S x, g z * f z

private lemma tot (hx : Disjoint W X) (hs : Disjoint W S) (hk : Disjoint W K) :
    av W (pr M X W K) (pr M X S (W ∪ K)) = pr M X S K :=
  funext fun x => (pr_total M hx hs hk x).symm

private lemma tot0 (hx : Disjoint W X) (hs : Disjoint W S) :
    av W (pr M X W ∅) (pr M X S W) = pr M X S ∅ := by
  simpa only [union_empty] using tot M hx hs (disjoint_empty_right _)

private lemma kill (hk : Disjoint W K) (h : Disjoint W (X ∪ S ∪ A)) :
    av W (pr M ∅ W K) (pr M X S A) = pr M X S A := by
  obtain ⟨h', ha⟩ := disjoint_union_right.mp h
  obtain ⟨hx, hs⟩ := disjoint_union_right.mp h'
  funext x
  rw [av, ← one_mul (pr M X S A x), ← pr_norm M (disjoint_empty_right _) hk x, sum_mul]
  exact sum_congr rfl fun z hz => congrArg _ (pr_const M hx hs ha hz)

private lemma flatten (h : Disjoint B (X ∪ A ∪ K))
    (g f : (∀ j, V j) → ℝ) (x : ∀ j, V j) :
    av A (pr M X A K) (av B g f) x =
      ∑ z ∈ off (A ∪ B) x, pr M X A K z * (g z * f z) := by
  obtain ⟨h', hk⟩ := disjoint_union_right.mp h
  obtain ⟨hx, ha⟩ := disjoint_union_right.mp h'
  rw [sum_off_union ha.symm]
  unfold av
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [pr_const M hx ha hk hz]

private lemma swapAv (hab : Disjoint A B) (hak : Disjoint A K) (hbw : Disjoint B W)
    (f : (∀ j, V j) → ℝ) :
    av A (pr M ∅ A W) (av B (pr M ∅ B K) f) =
    av B (pr M ∅ B K) (av A (pr M ∅ A W) f) := by
  funext x
  rw [flatten M (by simpa only [empty_union, disjoint_union_right] using And.intro hab.symm hbw),
      flatten M (by simpa only [empty_union, disjoint_union_right] using And.intro hab hak),
      union_comm A B]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma splitAv (hab : Disjoint A B) (hbk : Disjoint B K)
    (f : (∀ j, V j) → ℝ) :
    av (A ∪ B) (pr M ∅ (A ∪ B) K) f =
    av A (pr M ∅ A K) (av B (pr M ∅ B (A ∪ K)) f) := by
  funext x
  rw [flatten M (by simpa only [empty_union, disjoint_union_right] using And.intro hab.symm hbk)]
  simp only [av, ← mul_assoc, pr_chain]

private lemma reverseAv (hab : Disjoint A B) (hak : Disjoint A K) (hbk : Disjoint B K)
    (f : (∀ j, V j) → ℝ) :
    av A (pr M ∅ A K) (av B (pr M ∅ B (A ∪ K)) f) =
    av B (pr M ∅ B K) (av A (pr M ∅ A (B ∪ K)) f) := by
  rw [← splitAv M hab hbk, ← splitAv M hab.symm hak, union_comm]

private def expr (T Y A B : Finset ι) :=
  av B (pr M ∅ B T) (av A (pr M ∅ A B)
    (av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B)))))

private lemma obs (A K : Finset ι) : pr M ∅ A K = cond M.joint A K := by
  funext x
  rw [pr, M.doJoint_empty]

private lemma eval_expr {R : Fin 4 → Finset ι} (hab : Disjoint (R 2) (R 3))
    (hat : Disjoint (R 2) (R 0)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = expr M (R 0) (R 1) (R 2) (R 3) x := by
  rw [expr, flatten M (by simpa only [empty_union, disjoint_union_right] using And.intro hab hat),
    union_comm (R 3) (R 2)]
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob, av, obs, off]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private lemma dropO (h : DSep G S W K) (hsw : Disjoint S W) (hs : Disjoint S K)
    (hw : Disjoint W K) : pr M ∅ S (W ∪ K) = pr M ∅ S K := by
  funext z
  exact dc.rule1 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw (by simpa using h)

private lemma indep (h : DSep G S W ∅) (hsw : Disjoint S W) :
    pr M ∅ S W = pr M ∅ S ∅ := by
  simpa only [union_empty] using dropO M dc hG h hsw (by simp) (by simp)

private lemma exchangeO (h : DSep (under G W) S W K) (hsw : Disjoint S W)
    (hs : Disjoint S K) (hw : Disjoint W K) : pr M ∅ S (W ∪ K) = pr M W S K := by
  funext z
  simpa only [pr, empty_union] using dc.rule2 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw (by simpa using h)

private lemma exch (h : DSep (under G W) S W ∅) (hsw : Disjoint S W) :
    pr M ∅ S W = pr M W S ∅ := by
  simpa only [union_empty] using exchangeO M dc hG h hsw (by simp) (by simp)

private lemma dismiss (h : DSep (bar G W) S W ∅) (hsw : Disjoint S W) :
    pr M W S ∅ = pr M ∅ S ∅ := by
  funext z
  simpa only [pr, empty_union] using dc.rule3 G hG M ∅ S W ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw (by simp) (by simp) (by simpa using h)

private lemma given (h : DSep (bar G X) S W (X ∪ K)) (hsw : Disjoint S W)
    (hs : Disjoint S K) (hw : Disjoint W K) (hxs : Disjoint X S)
    (hxw : Disjoint X W) (hxk : Disjoint X K) :
    pr M X S (W ∪ K) = pr M X S K := by
  funext z
  exact dc.rule1 G hG M X S W K z z (fun _ _ => rfl) hxs hxw hxk hsw hs hw h

private lemma given0 (h : DSep (bar G X) S W X) (hsw : Disjoint S W)
    (hxs : Disjoint X S) (hxw : Disjoint X W) :
    pr M X S W = pr M X S ∅ := by
  simpa only [union_empty] using given M dc hG (K := ∅) (by simpa using h)
    hsw (by simp) (by simp) hxs hxw (by simp)

-- Invariance of the joint law implies invariance of the conditional.
private lemma stableT (h : DSep (bar G B) B (T ∪ A) ∅) (hbt : Disjoint B T)
    (hba : Disjoint B A) : pr M B T A = pr M ∅ T A := by
  have both := dismiss M dc hG h.symm (disjoint_union_right.mpr ⟨hbt,hba⟩).symm
  have one := dismiss M dc hG (partRight h.symm) hba.symm
  funext z
  have eq (U : Finset ι) (e : pr M B U ∅ = pr M ∅ U ∅) :
      marg (M.doJoint B z) U z = marg (M.doJoint ∅ z) U z := by
    simpa only [pr, cond, union_empty, marg_empty, M.sum_doJoint hG, div_one]
      using congrFun e z
  rw [pr, pr, cond, cond, eq _ both, eq _ one]

-- Exchange B under do(T), then remove the action on T under do(B).
private lemma mediate
    (h2 : DSep (under (bar G T) B) Y B (T ∪ K))
    (h3 : DSep (bar G (T ∪ B)) T Y (B ∪ K))
    (hn : Disjoint T (ancestors (bar G B) K))
    (hty : Disjoint T Y) (htb : Disjoint T B) (htk : Disjoint T K)
    (hyb : Disjoint Y B) (hyk : Disjoint Y K) (hbk : Disjoint B K) :
    pr M T Y (B ∪ K) = pr M B Y K := by
  have cut : bar (bar G B) T = bar G (T ∪ B) := by
    funext i
    by_cases hi : i ∈ T <;> simp [bar, hi]
  funext z
  have l := dc.rule2 G hG M T Y B K z z (fun _ _ => rfl)
    hty htb htk hyb hyk hbk h2
  have r := dc.rule3 G hG M B Y T K z z (fun _ _ => rfl)
    hyb.symm htb.symm hbk hty.symm hyk htk
    (by rw [sdiff_eq_self_of_disjoint hn, cut]; exact h3.symm)
  rw [union_comm B T] at r
  exact l.trans r

omit dc hG
/-- Randomize treatment using a fixed row of its original table. -/
private noncomputable def randomized (t : Finset ι) (x : ∀ i, V i) : Model (bar G t) V where
  cpt i w := if i ∈ t then M.cpt i x else M.cpt i w
  local_ i w w' e := by
    by_cases h : i ∈ t
    · simp [h]
    · simp only [ite_eq_right h]
      exact M.local_ i w w' (by simpa [bar,h] using e)
  pos i w v := by split <;> exact M.pos _ _ _
  norm i w := by split <;> exact M.norm _ _

private theorem randomized_do (t : Finset ι) (x z : ∀ i, V i) :
    (randomized M t x).doJoint t z = M.doJoint t z := by
  funext w
  unfold Model.doJoint
  split
  · apply prod_congr rfl
    intro i hi
    have hit : i ∉ t := by simpa using (mem_sdiff.mp hi).2
    simp [randomized,hit]
  · rfl

/- In the randomized model Rule 3 removes the intervention even
when S contains descendants of the randomized roots. -/
include dc hG in
private theorem constant_do {t U : Finset ι}
    (htu : Disjoint t U) (hts : Disjoint t S) (hus : Disjoint U S)
    (hs : DSep (bar G t) t U S) {x z : ∀ i, V i} (hz : z ∈ off t x) :
    pr M t U S z = pr M t U S x := by
  let K := bar G t
  let N := randomized M t x
  have hk : Acyclic K := by
    obtain ⟨r,hr⟩ := hG
    refine ⟨r,fun i j hj => hr i j ?_⟩
    by_cases hi : i ∈ t <;> simp [K,bar,hi] at hj
    exact hj
  have cut : bar K (t \ ancestors K S) = K := by
    funext i
    by_cases hi : i ∈ t <;> simp [K,bar,hi]
  have eq : pr M t U S = pr N ∅ U S := by
    funext w
    have e := dc.rule3 K hk N ∅ U t S w w (fun _ _ => rfl)
      (by simp) (by simp) (by simp) htu.symm hus hts (by
        rw [bar_empty,cut,empty_union]
        exact hs.symm)
    rw [empty_union,show N.doJoint t w = M.doJoint t w from randomized_do M t x w] at e
    exact e
  rw [eq]
  exact pr_const N (disjoint_empty_right _) htu hts hz

include dc hG

-- The two B-weights agree, or the averaged function is constant on B.
private lemma outer (hty : Disjoint T Y) (htb : Disjoint T B) (htk : Disjoint T K)
    (hyb : Disjoint Y B) (hyk : Disjoint Y K) (hbk : Disjoint B K)
    (hn : Disjoint T (ancestors (bar G B) K))
    (h2 : DSep (under (bar G T) B) Y B (T ∪ K))
    (h3 : DSep (bar G (T ∪ B)) T Y (B ∪ K))
    (halt : DSep (under G T) B T K ∨ DSep (bar G B) Y B K) :
    av B (pr M ∅ B (T ∪ K)) (pr M B Y K) = pr M T Y K := by
  have e := mediate M dc hG h2 h3 hn hty htb htk hyb hyk hbk
  have main := tot M htb.symm hyb.symm hbk
  rw [e] at main
  rcases halt with h | h
  · rw [exchangeO M dc hG h htb.symm hbk htk, main]
  · have c (X S : Finset ι) (hx : Disjoint B X) (hs : Disjoint B S) :
        av B (pr M X B S) (pr M B Y K) = pr M B Y K := by
      funext x
      rw [av, ← one_mul (pr M B Y K x), ← pr_norm M hx hs x, sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [constant_do M dc hG hyb.symm hbk hyk h.symm hz]
    rw [← main, c ∅ _ (by simp) (disjoint_union_right.mpr ⟨htb.symm, hbk⟩),
      c T _ htb.symm hbk]

private lemma outerB (hty : Disjoint T Y) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (h2 : DSep (under (bar G T) B) Y B T) (h3 : DSep (bar G (T ∪ B)) T Y B)
    (halt : DSep (under G T) B T ∅ ∨ DSep (bar G B) Y B ∅) :
    av B (pr M ∅ B T) (pr M B Y ∅) = pr M T Y ∅ := by
  simpa only [union_empty] using outer M dc hG (K := ∅) hty htb (by simp) hyb
    (by simp) (by simp) (by simp) (by simpa using h2) (by simpa using h3) halt

omit dc hG in
private lemma ignoreO (hwk : Disjoint W K) (hws : Disjoint W S) (hwa : Disjoint W A) :
    av W (pr M ∅ W K) (pr M ∅ S A) = pr M ∅ S A := by
  exact kill M hwk (by rw [empty_union]; exact disjoint_union_right.mpr ⟨hws,hwa⟩)

omit [Fintype ι] dc hG in
private lemma dj (h : Disjoint X A) (g : Disjoint X B) :
    Disjoint X (A ∪ B) := disjoint_union_right.mpr ⟨h,g⟩

omit [Fintype ι] dc hG in
private lemma jd (h : Disjoint A X) (g : Disjoint B X) :
    Disjoint (A ∪ B) X := disjoint_union_left.mpr ⟨h,g⟩

-- The inner treatment average reduces to the ordinary outcome given A and B.
private lemma reduce (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G T B A ∨ DSep G T Y (A ∪ B)) :
    expr M T Y A B = Adjust.adjust M T Y B := by
  have inner : av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B))) = pr M ∅ Y (A ∪ B) := by
    rcases h with h | h
    · have w := dropO M dc hG h htb hta hab.symm
      rw [union_comm B A] at w
      rw [← w, tot M (by simp) hty (dj hta htb)]
    · rw [dropO M dc hG h.symm hty.symm (dj hya hyb) (dj hta htb),
        ignoreO M hta hty (dj hta htb)]
  rw [expr, inner, tot M (by simp) hya.symm hab, obs, obs]
  rfl

private lemma viaA (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G Y B (T ∪ A)) (halt : DSep G Y A ∅ ∨ DSep G A B ∅ ∨ DSep G T B ∅) :
    expr M T Y A B = pr M ∅ Y ∅ := by
  rw [expr, show T ∪ (A ∪ B) = B ∪ (T ∪ A) by ac_rfl,
    dropO M dc hG hs hyb (dj hty.symm hya) (dj htb.symm hab.symm),
    tot M (by simp) hty hta]
  have endA := tot0 M (disjoint_empty_right _) hya.symm
  have endB := ignoreO M htb.symm hyb.symm (disjoint_empty_right _)
  rcases halt with h | h | h
  · rw [indep M dc hG h hya, ignoreO M hab hya.symm (by simp), endB]
  · rw [indep M dc hG h hab, endA, endB]
  · have rev := reverseAv M hab.symm (disjoint_empty_right _) (disjoint_empty_right _)
      (pr M ∅ Y A)
    simp only [union_empty] at rev
    rw [indep M dc hG h.symm htb.symm, rev, ignoreO M hab.symm hyb.symm hab.symm, endA]

private lemma directMed (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h1 : DSep (under G T) T B ∅)
    (h2 : DSep (under (bar G T) B) B Y T)
    (h3 : DSep (bar G (T ∪ B)) T Y B)
    (h4 : DSep G A B ∅ ∨ DSep (bar G B) A Y B)
    (h5 : DSep (bar G B) B (T ∪ A) ∅)
    (h6 : DSep (under G B) B Y (T ∪ A)) :
    expr M T Y A B = pr M T Y ∅ := by
  have mid : av A (pr M ∅ A B) (pr M B Y A) = pr M B Y ∅ := by
    rcases h4 with h | h
    · rw [indep M dc hG h hab, ← dismiss M dc hG (partRight h5.symm) hab, tot0 M hab hya.symm]
    · rw [given0 M dc hG h.symm hya hyb.symm hab.symm,
        kill M hab (by rw [union_empty]; exact dj hab hya.symm)]
  rw [expr, show T ∪ (A ∪ B) = B ∪ (T ∪ A) by ac_rfl,
    exchangeO M dc hG h6.symm hyb (dj hty.symm hya) (dj htb.symm hab.symm),
    ← stableT M dc hG h5 htb.symm hab.symm, tot M htb hty hta, mid,
    outerB M dc hG hty htb hyb h2.symm h3 (.inl h1.symm)]

private lemma viaFront {R : Fin 4 → Finset ι}
    (hta : Disjoint (R 0) (R 2)) (htb : Disjoint (R 0) (R 3))
    (hab : Disjoint (R 2) (R 3)) (hw : W_1.HoldsSets G R) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (Front.F.bindSets R).eval M.joint x := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  simp only [F, Front.F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, ← obs,
    indep M dc hG hw.1 hta, dropO M dc hG hw.2 hta.symm hab htb]

private lemma direct {R : Fin 4 → Finset ι} {t y : ι}
    (et : R 0 = {t}) (ey : R 1 = {y})
    (hty : Disjoint (R 0) (R 1)) (hta : Disjoint (R 0) (R 2)) (htb : Disjoint (R 0) (R 3))
    (hya : Disjoint (R 1) (R 2)) (hyb : Disjoint (R 1) (R 3)) (hab : Disjoint (R 2) (R 3))
    (hc : C.HoldsSets G R) (x : ∀ j, V j) :
    expr M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, et, ey] at hc
  simp only [et,ey] at hty hta htb hya hyb ⊢
  have red := reduce M dc hG hty hta htb hya hyb hab
  have adj := Adjust.adjust_base M dc hG hty htb hyb
  have goal : M.effect t y x = pr M {t} {y} ∅ x := M.effect_eq_cond hG t y x
  rcases hc with ⟨hna, h⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3,h4,h5,h6⟩
  · have hn := separated_of_nonancestor (show t ≠ y by simpa using hty)
      (G := G) (fun m => hna ⟨t,mem_singleton_self _,m⟩)
    rcases h with ⟨h, ht | hy⟩ | ⟨h, halt⟩
    · rw [red h]
      exact adj (.inl ⟨hn, ht⟩) x
    · rw [red h]
      exact adj (.inr (.inl ⟨hn, hy.symm⟩)) x
    · rw [goal, dismiss M dc hG hn.symm hty.symm, viaA M dc hG hty hta htb hya hyb hab h halt]
  · rw [red (.inr h3)]
    exact adj (.inr (.inr ⟨h1,h2⟩)) x
  · rw [goal, directMed M dc hG hty hta htb hya hyb hab h1 h2 h3 h4 h5 h6]

-- Here A denotes the entire first block, K is the part D of the
-- second block, and C' is the part ignored by the outcome.
private lemma splitInner
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (htc : Disjoint T C') (htk : Disjoint T K) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyc : Disjoint Y C') (hyk : Disjoint Y K)
    (hab : Disjoint A B) (hac : Disjoint A C') (hak : Disjoint A K)
    (hbc : Disjoint B C') (hbk : Disjoint B K) (hck : Disjoint C' K)
    (hc : DSep G Y C' (T ∪ (A ∪ (B ∪ K))))
    (hb : DSep (under G B) Y B (T ∪ (K ∪ A)))
    (hs : DSep (bar G B) B (T ∪ A) ∅)
    (ht : DSep (bar G B) T (B ∪ K) A) :
    av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ ((B ∪ K) ∪ C')))) =
      pr M B Y (A ∪ K) := by
  have eq := dropO M dc hG hc hyc (dj hty.symm (dj hya (dj hyb hyk)))
    (dj htc.symm (dj hac.symm (dj hbc.symm hck)))
  have turn := exchangeO M dc hG hb hyb (dj hty.symm (dj hyk hya))
    (dj htb.symm (dj hbk hab.symm))
  rw [union_comm B K] at ht
  have w := given M dc hG (weak ht.symm).symm htk hta hak.symm htb.symm hbk hab.symm
  rw [show T ∪ (A ∪ ((B ∪ K) ∪ C')) = C' ∪ (T ∪ (A ∪ (B ∪ K))) by ac_rfl, eq,
    show T ∪ (A ∪ (B ∪ K)) = B ∪ (T ∪ (K ∪ A)) by ac_rfl, turn,
    ← stableT M dc hG hs htb.symm hab.symm, ← w, tot M htb hty (dj htk hta),
    union_comm K A]

-- After moving the variable C' to the innermost average, its
-- conditional weight either matches the conditioning set of Y or
-- the outcome factor ignores C'.
private lemma clean (hyc : Disjoint Y C') (hys : Disjoint Y S)
    (hcs : Disjoint C' S) (hck : Disjoint C' K)
    (h : pr M ∅ C' K = pr M ∅ C' S ∨ DSep G Y C' S) :
    av C' (pr M ∅ C' K) (pr M ∅ Y (C' ∪ S)) = pr M ∅ Y S := by
  rcases h with h | h
  · rw [h, tot M (by simp) hyc.symm hcs]
  · rw [dropO M dc hG h hyc hys hcs, ignoreO M hck hyc.symm hcs]

-- When T does not read C', commute the two averages.
private lemma passT (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (htc : Disjoint T C') (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hyc : Disjoint Y C') (hac : Disjoint A C') (hbc : Disjoint B C')
    (h : DSep G T C' (A ∪ B) ∨ DSep G Y C' (T ∪ (A ∪ B))) :
    av C' (pr M ∅ C' (A ∪ B))
      (av T (pr M ∅ T A) (pr M ∅ Y (C' ∪ (T ∪ (A ∪ B))))) =
    av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B))) := by
  have hc := dj hac.symm hbc.symm
  have ht := dj hta htb
  rw [swapAv M htc.symm hac.symm ht,
    clean M dc hG hyc (dj hty.symm (dj hya hyb)) (dj htc.symm hc) hc]
  exact h.imp_left fun hs => (dropO M dc hG hs.symm htc.symm hc ht).symm

private lemma removeA (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (htc : Disjoint T C') (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hyc : Disjoint Y C') (hab : Disjoint A B) (hac : Disjoint A C') (hbc : Disjoint B C')
    (hd : (DSep G B C' A ∧ DSep G B C' (T ∪ A)) ∨
      (DSep G B C' A ∧ DSep G Y C' (T ∪ (A ∪ B))) ∨
      (DSep G T C' A ∧ DSep G T C' (A ∪ B)) ∨
      (DSep G T C' A ∧ DSep G Y C' (T ∪ (A ∪ B))) ∨
      (DSep G T C' (A ∪ B) ∧ DSep G (T ∪ (Y ∪ B)) C' A)) :
    expr M T Y (A ∪ C') B = expr M T Y A B := by
  have alt : (DSep G B C' A ∧ (DSep G B C' (T ∪ A) ∨ DSep G Y C' (T ∪ (A ∪ B)))) ∨
      (DSep G T C' A ∧ (DSep G T C' (A ∪ B) ∨ DSep G Y C' (T ∪ (A ∪ B)))) := by
    rcases hd with ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩ | ⟨p,q⟩
    · exact .inl ⟨p,.inl q⟩
    · exact .inl ⟨p,.inr q⟩
    · exact .inr ⟨p,.inl q⟩
    · exact .inr ⟨p,.inr q⟩
    · exact .inr ⟨partLeft q,.inl p⟩
  rw [expr, expr, splitAv M hac hbc.symm,
    show T ∪ (A ∪ C' ∪ B) = C' ∪ (T ∪ (A ∪ B)) by ac_rfl,
    union_comm A C']
  rcases alt with ⟨h,h'⟩ | ⟨h,h'⟩
  · have e := dropO M dc hG h.symm hbc.symm hac.symm hab.symm
    rw [union_comm B A] at e
    have hc := dj htc.symm hac.symm
    rw [e, reverseAv M htc.symm hac.symm hta,
      clean M dc hG hyc (dj hty.symm (dj hya hyb)) (dj htc.symm (dj hac.symm hbc.symm)) hc]
    apply Or.imp_left _ h'
    intro s
    have eq := dropO M dc hG s.symm hbc.symm hc (dj htb.symm hab.symm)
    rw [show B ∪ (T ∪ A) = T ∪ (A ∪ B) by ac_rfl] at eq
    exact eq.symm
  · rw [dropO M dc hG h htc hta hac.symm,
      passT M dc hG hty hta htb htc hya hyb hyc hac hbc h']

private lemma removeB (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (htc : Disjoint T C') (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hyc : Disjoint Y C') (hab : Disjoint A B) (hac : Disjoint A C') (hbc : Disjoint B C')
    (hd : (DSep G A C' B ∧ DSep G Y C' (T ∪ (A ∪ B))) ∨
      (DSep G T C' (A ∪ B) ∧ DSep G T C' B) ∨
      (DSep G T C' B ∧ DSep G Y C' (T ∪ (A ∪ B))) ∨
      (DSep G A C' B ∧ DSep G T C' B ∧ DSep G (T ∪ A) C' B) ∨
      (DSep G T C' B ∧ DSep G (T ∪ A) C' B ∧ DSep G (T ∪ (Y ∪ A)) C' B)) :
    expr M T Y A (B ∪ C') = expr M T Y A B := by
  have alt : (DSep G A C' B ∧ DSep G Y C' (T ∪ (A ∪ B))) ∨
      (DSep G T C' B ∧ (DSep G T C' (A ∪ B) ∨ DSep G Y C' (T ∪ (A ∪ B)))) := by
    rcases hd with h | ⟨p,q⟩ | ⟨p,q⟩ | ⟨_,p,q⟩ | ⟨p,q,_⟩
    · exact .inl h
    · exact .inr ⟨q,.inl p⟩
    · exact .inr ⟨p,.inr q⟩
    · exact .inr ⟨p,.inl (weak q)⟩
    · exact .inr ⟨p,.inl (weak q)⟩
  rw [expr, expr, splitAv M hbc htc.symm,
    show T ∪ (A ∪ (B ∪ C')) = C' ∪ (T ∪ (A ∪ B)) by ac_rfl,
    union_comm B C', union_comm B T]
  rcases alt with ⟨ha,hy⟩ | ⟨ht,h⟩
  · have hc := dj htc.symm hbc.symm
    -- The outer treatment is fixed in C' given T and B, so normalize
    -- its weight before evaluating the inner treatment average.
    have eq : av C' (pr M ∅ C' (T ∪ B))
        (av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B)))) =
        av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B))) := by
      funext x
      let f := av T (pr M ∅ T A) (pr M ∅ Y (T ∪ (A ∪ B)))
      have fixed (z : ∀ j, V j) (hz : z ∈ off C' x) : f z = f x := by
        let put (q u : ∀ j, V j) := fun i => if i ∈ T then u i else q i
        have mem (q u : ∀ j, V j) : put q u ∈ off T q :=
          mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩
        have inv (q r u : ∀ j, V j) (hu : u ∈ off T q) : put q (put r u) = u := by
          funext i
          by_cases hi : i ∈ T
          · simp [put, hi]
          simp [put, hi, (mem_filter.mp hu).2 i hi]
        unfold f av
        refine Finset.sum_nbij' (put x) (put z) (fun u _ => mem x u) (fun u _ => mem z u)
          (inv z x) (inv x z) ?_
        intro u hu
        have hu' : u ∈ off C' (put x u) := by
          refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
          by_cases hit : i ∈ T
          · simp [put, hit]
          rw [(mem_filter.mp hu).2 i hit, (mem_filter.mp hz).2 i hi]
          exact (ite_eq_right hit).symm
        rw [pr_const M (disjoint_empty_right _) htc.symm hac.symm hu',
          pr_const M (disjoint_empty_right _) hyc.symm
            (dj htc.symm (dj hac.symm hbc.symm)) hu']
      change av C' (pr M ∅ C' (T ∪ B)) f x = f x
      rw [av, ← one_mul (f x), ← pr_norm M (disjoint_empty_right _) hc x, sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [fixed z hz]
    rw [dropO M dc hG ha hac hab hbc.symm,
      dropO M dc hG hy hyc (dj hty.symm (dj hya hyb)) (dj htc.symm (dj hac.symm hbc.symm)),
      swapAv M hac.symm hbc.symm (dj hta.symm hab), eq]
  · rw [dropO M dc hG ht.symm htc.symm hbc.symm htb,
      reverseAv M hac.symm hbc.symm hab,
      passT M dc hG hty hta htb htc hya hyb hyc hac hbc h]

end

section Bindings

variable {k n : ℕ} {G : Graph (Fin n)} {t y : Fin n}

-- Isolating a subset preserves disjointness, including when either
-- of the new pieces is empty.
private lemma bindSplit {R : Fin (k+2) → Finset (Fin n)} (hr : Binding R t y)
    (i : Fin k) {U : Finset (Fin n)} (hu : U ⊆ R i.succ.succ) :
    Binding (isolateSet R i U) t y := by
  let Q := Function.update R i.succ.succ (R i.succ.succ \ U)
  have sub (a : Fin (k+2)) : Q a ⊆ R a := by
    by_cases h : a = i.succ.succ
    · subst a
      rw [show Q i.succ.succ = R i.succ.succ \ U by simp [Q]]
      exact sdiff_subset
    · simp [Q, h]
  have apart (a : Fin (k+2)) : Disjoint (Q a) U := by
    by_cases h : a = i.succ.succ
    · subst a
      simp only [Q, Function.update_self]
      exact sdiff_disjoint
    · exact disjoint_of_subset_left (sub a) (disjoint_of_subset_right hu (hr.disjoint _ _ h))
  let Z := isolateSet R i U
  have old (a : Fin (k+2)) : Z a.castSucc = Q a := Fin.snoc_castSucc _ _ _
  have last : Z (Fin.last (k+2)) = U := Fin.snoc_last _ _
  refine ⟨?_, ?_, ?_⟩
  · change Z (0 : Fin (k+2)).castSucc = _
    rw [old]
    exact (Function.update_of_ne (show (0 : Fin (k+2)) ≠ i.succ.succ by intro h; have := congrArg Fin.val h; simp at this)
      _ _).trans hr.treatment
  · change Z (1 : Fin (k+2)).castSucc = _
    rw [old]
    exact (Function.update_of_ne (show (1 : Fin (k+2)) ≠ i.succ.succ by intro h; have := congrArg Fin.val h; simp at this)
      _ _).trans hr.outcome
  · change ∀ a b : Fin ((k+2)+1), a ≠ b → Disjoint (Z a) (Z b)
    intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases
    · exact fun h => (h rfl).elim
    · intro _
      rw [last, old]
      exact (apart _).symm
    · intro _
      rw [old, last]
      exact apart _
    · intro h
      rw [old, old]
      exact disjoint_of_subset_left (sub _) (disjoint_of_subset_right (sub _)
        (hr.disjoint _ _ fun e => h (congrArg Fin.castSucc e)))

private lemma regroup4 (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  funext j
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide +revert
  rcases h with rfl|rfl|rfl|rfl <;> simp [regroup, roleUnion]

private lemma bindThree {Q : Fin 3 → Finset (Fin n)}
    (ht : Q 0 = {t}) (hy : Q 1 = {y}) (hty : Disjoint (Q 0) (Q 1))
    (hts : Disjoint (Q 0) (Q 2)) (hys : Disjoint (Q 1) (Q 2)) :
    Binding Q t y := by
  refine ⟨ht, hy, ?_⟩
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  intro i j h
  rcases cases3 i with rfl|rfl|rfl <;> rcases cases3 j with rfl|rfl|rfl <;>
    first | exact (h rfl).elim | exact hty | exact hts | exact hys |
      exact hty.symm | exact hts.symm | exact hys.symm

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

set_option maxHeartbeats 1200000 in
private lemma removeEq {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hr' := Front.binding_remove hr i v
  rw [eval_expr M (hr.disjoint 2 3 (by decide)) (hr.disjoint 2 0 (by decide)),
      eval_expr M (hr'.disjoint 2 3 (by decide)) (hr'.disjoint 2 0 (by decide))]
  have hi := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases hi with rfl | rfl
  · have hq : Binding (isolateRole R 0 v) t y :=
      bindSplit hr 0 (singleton_subset_iff.mpr hv)
    have d := hq.disjoint
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have eq := removeA M dc hG
      (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 1 2 (by decide)) (d 1 3 (by decide)) (d 1 4 (by decide))
      (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide)) hd
    change expr M (R 0) (R 1) ((R 2 \ {v}) ∪ {v}) (R 3) =
      expr M (R 0) (R 1) (R 2 \ {v}) (R 3) at eq
    rw [sdiff_union_of_subset (singleton_subset_iff.mpr (show v ∈ R 2 from hv))] at eq
    exact congrFun eq x
  · have hq : Binding (isolateRole R 1 v) t y :=
      bindSplit hr 1 (singleton_subset_iff.mpr hv)
    have d := hq.disjoint
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have eq := removeB M dc hG
      (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 1 2 (by decide)) (d 1 3 (by decide)) (d 1 4 (by decide))
      (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide)) hd
    change expr M (R 0) (R 1) (R 2) ((R 3 \ {v}) ∪ {v}) =
      expr M (R 0) (R 1) (R 2) (R 3 \ {v}) at eq
    rw [sdiff_union_of_subset (singleton_subset_iff.mpr (show v ∈ R 3 from hv))] at eq
    exact congrFun eq x

end Bindings

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K W T Y A B L E U : Finset ι}

-- L is the original second block. It stays fixed while the two parts
-- X and K read by the outcome shrink. In the observational case X is empty.
private def stage (T Y A X K L : Finset ι) :=
  av L (pr M ∅ L T) (av A (pr M ∅ A L) (pr M X Y (A ∪ K)))

private lemma noAverage (K : Finset ι) (f : (∀ j, V j) → ℝ) :
    av ∅ (pr M ∅ ∅ K) f = f := by
  funext z
  simp only [av, off_empty, sum_singleton, pr_empty, one_mul]

private lemma trim (hs : S ⊆ L) (ht : Disjoint T L) (hy : Disjoint Y L)
    (hx : X ⊆ S) (hk : K ⊆ S) :
    av L (pr M ∅ L T) (pr M X Y K) = av S (pr M ∅ S T) (pr M X Y K) := by
  have d : Disjoint (L \ S) S := sdiff_disjoint
  have dt := disjoint_of_subset_left (sdiff_subset (s := L) (t := S)) ht.symm
  have dy := disjoint_of_subset_left (sdiff_subset (s := L) (t := S)) hy.symm
  have e := splitAv M d.symm dt (pr M X Y K)
  rw [union_comm S (L \ S), sdiff_union_of_subset hs,
    kill M (dj d dt) (dj (dj (disjoint_of_subset_right hx d) dy)
      (disjoint_of_subset_right hk d))] at e
  exact e

private lemma emptyStage (hx : X ⊆ L) (hk : K ⊆ L) (ht : Disjoint T L) (hy : Disjoint Y L) :
    stage M T Y ∅ X K L = av (X ∪ K) (pr M ∅ (X ∪ K) T) (pr M X Y K) := by
  rw [stage, noAverage, empty_union]
  exact trim M (union_subset hx hk) ht hy subset_union_left subset_union_right

private lemma empty_of_noAnc (h : ¬ ∃ i ∈ A, i ∈ ancestors G A) : A = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr (fun i hi => h ⟨i, hi, Front.anc_seed G A hi⟩)

omit [Fintype ι] in
private lemma bar_sub (G : Graph ι) (X : Finset ι) : (bar G X).Sub G := by
  intro i
  by_cases h : i ∈ X <;> simp [bar, h]

private lemma cut_dir {J : Graph ι} (sub : J.Sub G) (h : DSepDir G X Y K) :
    DSepDir J X Y K := by
  have anc : ancestors J (X ∪ Y ∪ K) ⊆ ancestors G (X ∪ Y ∪ K) := by
    apply iter_subset _ Subset.rfl
    intro S R hs j hj
    rcases mem_union.mp hj with m | m
    · exact mem_union_left _ (hs m)
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp m
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hs hi, sub i he⟩)
  refine disjoint_of_subset_left ?_ h
  apply iter_subset _ Subset.rfl
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hs hj)
  obtain ⟨_, hz, i, hi, hiA, hjA, he⟩ := mem_filter.mp hj
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hz, i, hs hi, anc hiA, anc hjA, ?_⟩)
  rcases he with he | he | ⟨c, hc, hi', hj'⟩
  · exact Or.inl (sub i he)
  · exact Or.inr (Or.inl (sub j he))
  · exact Or.inr (Or.inr ⟨c, anc hc, sub c hi', sub c hj'⟩)

private lemma noAncUnion (B : Finset ι)
    (ha : ¬ ∃ i ∈ E, i ∈ ancestors G A) (hk : ¬ ∃ i ∈ E, i ∈ ancestors G K) :
    Disjoint E (ancestors (bar G B) (A ∪ K)) := by
  have sub : ancestors (bar G B) (A ∪ K) ⊆ ancestors G A ∪ ancestors G K := by
    have s := union_subset_union (Front.anc_seed G A) (Front.anc_seed G K)
    intro i hi
    refine Front.anc_ind (G := bar G B) (S := A ∪ K)
      (fun j => j ∈ ancestors G A ∪ ancestors G K) (fun _ hm => s hm) ?_ i hi
    intro j hj l hl
    rcases mem_union.mp hj with m | m
    · exact mem_union_left _ (Front.anc_parent m (bar_sub G B j hl))
    · exact mem_union_right _ (Front.anc_parent m (bar_sub G B j hl))
  exact disjoint_of_subset_right sub (dj
    (disjoint_left.mpr fun i hi m => ha ⟨i,hi,m⟩)
    (disjoint_left.mpr fun i hi m => hk ⟨i,hi,m⟩))

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- The right endpoint L may contain some of the conditioning variables.
private lemma dropOverlap (h : DSep G E L K) (hel : Disjoint E L) (hek : Disjoint E K) :
    pr M ∅ E (L ∪ K) = pr M ∅ E K := by
  have d := smaller h (A := E) (B := L \ K) Subset.rfl sdiff_subset
    (W := K) Subset.rfl subset_union_right
  have e := dropO M dc hG d (disjoint_of_subset_right sdiff_subset hel) hek sdiff_disjoint
  rwa [sdiff_union_self_eq_union] at e

private lemma thin (h : DSep G E L (A ∪ S)) (hs : S ⊆ L)
    (hel : Disjoint E L) (hea : Disjoint E A) :
    pr M ∅ E (A ∪ L) = pr M ∅ E (A ∪ S) := by
  have e := dropOverlap M dc hG h hel (dj hea (disjoint_of_subset_right hs hel))
  rwa [union_left_comm, union_eq_left.mpr hs] at e

private lemma stageA (hxk : Disjoint X K) (hx : X ⊆ L) (hk : K ⊆ L) (hy : Disjoint Y L)
    (hya : Disjoint Y A) (hye : Disjoint Y E)
    (hal : Disjoint A L) (hel : Disjoint E L) (hae : Disjoint A E)
    (h : DSep (bar G X) Y E (X ∪ (A ∪ K)) ∨ pr M ∅ E (A ∪ L) = pr M X E (A ∪ K)) :
    stage M T Y (A ∪ E) X K L = stage M T Y A X K L := by
  have he := dj hae.symm (disjoint_of_subset_right hk hel)
  have hex := disjoint_of_subset_right hx hel
  rw [stage, stage, splitAv M hae hel, show A ∪ E ∪ K = E ∪ (A ∪ K) by ac_rfl]
  rcases h with h | h
  · have hxa := (disjoint_of_subset_right hx hal).symm
    rw [given M dc hG h hye (dj hya (disjoint_of_subset_right hk hy)) he
      (disjoint_of_subset_right hx hy).symm hex.symm (dj hxa hxk),
      kill M (dj hae.symm hel) (dj (dj hex hye.symm) he)]
  · rw [h, tot M hex hye.symm he]

private lemma removeAction
    (hby : Disjoint B Y) (hbe : Disjoint B E) (hba : Disjoint B A) (hbk : Disjoint B K)
    (hye : Disjoint Y E) (hya : Disjoint Y A) (hyk : Disjoint Y K)
    (hea : Disjoint E A) (hek : Disjoint E K)
    (hd : DSep (bar G B) Y E (A ∪ (B ∪ K)) ∨
      ((¬ ∃ i ∈ E, i ∈ ancestors G A) ∧ (¬ ∃ i ∈ E, i ∈ ancestors G K)) ∧
        DSep (bar G (B ∪ E)) Y E (A ∪ (B ∪ K))) :
    pr M (B ∪ E) Y (A ∪ K) = pr M B Y (A ∪ K) := by
  rw [union_left_comm A B K] at hd
  funext z
  refine dc.rule3 G hG M B Y E (A ∪ K) z z (fun _ _ => rfl)
    hby hbe (dj hba hbk) hye (dj hya hyk) (dj hea hek) ?_
  rcases hd with h | ⟨⟨ha,hk⟩,h⟩
  · exact ⟨cut_dir (bar_sub _ _) h.1, cut_dir (bar_sub _ _) h.2⟩
  · have cut : bar (bar G B) E = bar G (B ∪ E) := by
      funext i
      by_cases hi : i ∈ E <;> simp [bar,hi]
    rwa [sdiff_eq_self_of_disjoint (noAncUnion B ha hk), cut]

private lemma stageK (hb : B ⊆ L) (hk : K ⊆ L) (he : E ⊆ L)
    (ht : Disjoint T L) (hy : Disjoint Y L) (hal : Disjoint A L) (hya : Disjoint Y A)
    (hbk : Disjoint B K) (hbe : Disjoint B E) (hke : Disjoint K E)
    (hd : DSep (bar G B) Y E (A ∪ (B ∪ K)) ∨
      (¬ ∃ i ∈ A, i ∈ ancestors G A) ∧ DSep G E T (B ∪ K) ∧ DSep (under G B) E B K) :
    stage M T Y A B (K ∪ E) L = stage M T Y A B K L := by
  have hye := disjoint_of_subset_right he hy
  have hyk := disjoint_of_subset_right hk hy
  have hyb := disjoint_of_subset_right hb hy
  rcases hd with h | ⟨ha,h1,h2⟩
  · rw [union_left_comm A B K] at h
    rw [stage, stage, show A ∪ (K ∪ E) = E ∪ (A ∪ K) by ac_rfl,
      given M dc hG h hye (dj hya hyk) (dj (disjoint_of_subset_right he hal).symm hke.symm)
        hyb.symm hbe (dj (disjoint_of_subset_right hb hal).symm hbk)]
  · have het := (disjoint_of_subset_right he ht).symm
    have htk := disjoint_of_subset_right (union_subset hb hk) ht
    rw [empty_of_noAnc ha, emptyStage M hb (union_subset hk he) ht hy, emptyStage M hb hk ht hy,
      ← union_assoc B K E, splitAv M (jd hbe hke) het,
      union_comm (B ∪ K) T, dropO M dc hG h1 het (dj hbe.symm hke.symm) htk,
      exchangeO M dc hG h2 hbe.symm hke.symm hbk, union_comm K E,
      tot M hbe.symm hye.symm hke.symm]

private lemma stageObsK (hk : K ⊆ L) (he : E ⊆ L) (ht : Disjoint T L)
    (hy : Disjoint Y L) (hal : Disjoint A L) (hya : Disjoint Y A) (hke : Disjoint K E)
    (hd : DSep G Y E (A ∪ K) ∨ (DSep G A (L ∪ E) K ∧ DSep G E T K)) :
    stage M T Y A ∅ (K ∪ E) L = stage M T Y A ∅ K L := by
  have hye := disjoint_of_subset_right he hy
  have hyk := disjoint_of_subset_right hk hy
  have hak := disjoint_of_subset_right hk hal
  have hae := disjoint_of_subset_right he hal
  rw [stage, stage, show A ∪ (K ∪ E) = E ∪ (A ∪ K) by ac_rfl]
  rcases hd with h | ⟨h1,h2⟩
  · rw [dropO M dc hG h hye (dj hya hyk) (dj hae.symm hke.symm)]
  · have w := dropOverlap M dc hG (partLeft h1.symm).symm hal hak
    rw [union_eq_left.mpr hk] at w
    have het := (disjoint_of_subset_right he ht).symm
    have htk := disjoint_of_subset_right hk ht
    have wa := dropO M dc hG (partRight h1.symm).symm hae hak hke.symm
    have left : av A (pr M ∅ A K) (pr M ∅ Y (A ∪ (E ∪ K))) = pr M ∅ Y (E ∪ K) := by
      rw [← wa, tot M (by simp) hya.symm (dj hae hak)]
    rw [w, union_left_comm E A K, left, tot M (by simp) hya.symm hak,
      trim M (union_subset he hk) ht hy (empty_subset _) Subset.rfl,
      trim M hk ht hy (empty_subset _) Subset.rfl, union_comm E K,
      splitAv M hke het, union_comm K T, dropO M dc hG h2 het hke.symm htk,
      union_comm K E, tot M (by simp) hye.symm hke.symm]

private lemma stageFinish (hk : K ⊆ L) (ht : Disjoint T L) (hy : Disjoint Y L)
    (hat : Disjoint A T) (hal : Disjoint A L) (hya : Disjoint Y A)
    (h : DSep G A T L) :
    stage M T Y A ∅ K L = Adjust.adjust M T Y (A ∪ K) := by
  have wa := dropO M dc hG h hat hal ht
  rw [union_comm T L] at wa
  rw [stage, ← wa, ← splitAv M hal.symm hat,
    trim M (union_subset subset_union_right (Subset.trans hk subset_union_left))
      (dj ht hat.symm) (dj hy hya) (empty_subset _) Subset.rfl, obs, obs]
  rfl

private lemma stageStart (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (htu : Disjoint T U) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyu : Disjoint Y U) (hab : Disjoint A B)
    (hau : Disjoint A U) (hbu : Disjoint B U)
    (hc : DSep G Y U (A ∪ (B ∪ T)))
    (h : DSep G T B A ∨ DSep G T Y (A ∪ B)) :
    expr M T Y A (B ∪ U) = stage M T Y A ∅ B (B ∪ U) := by
  rw [show A ∪ (B ∪ T) = T ∪ (A ∪ B) by ac_rfl] at hc
  rw [expr, stage, show T ∪ (A ∪ (B ∪ U)) = U ∪ (T ∪ (A ∪ B)) by ac_rfl,
    dropO M dc hG hc hyu (dj hty.symm (dj hya hyb)) (dj htu.symm (dj hau.symm hbu.symm)),
    clean M dc hG hty.symm (dj hya hyb) (dj hta htb) hta]
  rcases h with h | h
  · left
    rw [union_comm A B, dropO M dc hG h htb hta hab.symm]
  · exact .inr h.symm

-- Last stage under do(T), with the union S of all remaining variables.
private def lastAvg (T Y S : Finset ι) :=
  av S (pr M ∅ S T) (pr M T Y S)

private lemma lastErase (hty : Disjoint T Y) (hts : Disjoint T S) (hte : Disjoint T E)
    (hys : Disjoint Y S) (hye : Disjoint Y E) (hse : Disjoint S E)
    (h : DSep (bar G T) Y E (S ∪ T) ∨ DSep (under G T) E T S) :
    lastAvg M T Y (S ∪ E) = lastAvg M T Y S := by
  rw [lastAvg, lastAvg, splitAv M hse hte.symm, union_comm S T, union_comm S E]
  rw [union_comm S T] at h
  rcases h with h | h
  · rw [given M dc hG h hye hys hse.symm hty hte hts,
      kill M (dj hte.symm hse.symm) (dj (dj hte.symm hye.symm) hse.symm)]
  · rw [exchangeO M dc hG h hte.symm hse.symm hts, tot M hte.symm hye.symm hse.symm]

end

section Stages

variable {ι : Type} {T Y A L S : Finset ι}

private structure Layout (T Y A L : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tl : Disjoint T L
  ya : Disjoint Y A
  yl : Disjoint Y L
  al : Disjoint A L

private lemma Layout.left (p : Layout T Y A L) (h : S ⊆ A) : Layout T Y S L :=
  ⟨p.ty, disjoint_of_subset_right h p.ta, p.tl, disjoint_of_subset_right h p.ya, p.yl,
    disjoint_of_subset_left h p.al⟩

private lemma Layout.right (p : Layout T Y A L) (h : S ⊆ L) : Layout T Y A S :=
  ⟨p.ty, p.ta, disjoint_of_subset_right h p.tl, p.ya, disjoint_of_subset_right h p.yl,
    disjoint_of_subset_right h p.al⟩

private lemma Layout.parts {B K : Finset ι} (p : Layout T Y A L)
    (hb : B ⊆ L) (hk : K ⊆ L) (hbk : Disjoint B K) : Layout T Y B K :=
  ⟨p.ty, disjoint_of_subset_right hb p.tl, disjoint_of_subset_right hk p.tl,
    disjoint_of_subset_right hb p.yl, disjoint_of_subset_right hk p.yl, hbk⟩

variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

set_option maxHeartbeats 1000000 in
private lemma lastProof {R : Fin 4 → Finset (Fin n)}
    (p : Layout (R 0) (R 1) (R 2) (R 3))
    (h : (C_2_1.pruned D_2_1) n G R) :
    lastAvg M (R 0) (R 1) (R 2 ∪ R 3) = pr M (R 0) (R 1) ∅ := by
  change Crit.Pruned C_2_1 D_2_1 G R at h
  induction h with
  | base R h =>
    simp only [C_2_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
      biUnion_empty, bar_empty, under_empty] at h
    rw [empty_of_noAnc h.1, empty_of_noAnc h.2, union_empty, lastAvg, noAverage]
  | step R i v hv hd _ ih =>
    have same : ∀ j : Fin 2, D_2_1 j = D_2_1 0 := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
    rw [same i] at hd
    simp [D_2_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    have d : DSep (bar G (R 0)) (R 1) {v} ((remove R i v 2 ∪ remove R i v 3) ∪ R 0) ∨
        DSep (under G (R 0)) {v} (R 0) (remove R i v 2 ∪ remove R i v 3) := by
      rw [union_assoc]
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> exact hd
    have r : Layout (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact p.left sdiff_subset
      · exact p.right sdiff_subset
    have sub : {v} ⊆ R 2 ∪ R 3 := by
      apply singleton_subset_iff.mpr
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact mem_union_left _ hv
      · exact mem_union_right _ hv
    have e : (remove R i v 2 ∪ remove R i v 3) ∪ {v} = R 2 ∪ R 3 := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · change (R 2 \ {v}) ∪ R 3 ∪ {v} = _
        rw [union_right_comm, sdiff_union_of_subset (singleton_subset_iff.mpr (show v ∈ R 2 from hv))]
      · change R 2 ∪ (R 3 \ {v}) ∪ {v} = _
        rw [union_assoc, sdiff_union_of_subset (singleton_subset_iff.mpr (show v ∈ R 3 from hv))]
    have dis : Disjoint (remove R i v 2 ∪ remove R i v 3) {v} := by
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact jd sdiff_disjoint (disjoint_of_subset_right (singleton_subset_iff.mpr hv) p.al.symm)
      · exact jd (disjoint_of_subset_right (singleton_subset_iff.mpr hv) p.al) sdiff_disjoint
    rw [← e, lastErase M dc hG p.ty (dj r.ta r.tl)
      (disjoint_of_subset_right sub (dj p.ta p.tl)) (dj r.ya r.yl)
      (disjoint_of_subset_right sub (dj p.ya p.yl)) dis d]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;> exact ih r

set_option maxHeartbeats 1200000 in
private lemma medBase {R : Fin 6 → Finset (Fin n)}
    (p : Layout (R 0) (R 1) (R 2) (R 5))
    (hb : R 3 ⊆ R 5) (hk : R 4 ⊆ R 5) (hbk : Disjoint (R 3) (R 4))
    (hw : W_2_1.HoldsSets G R)
    (hf : (C_2_1.pruned D_2_1) n G (regroup ![[0], [1], [3], [4]] R)) :
    stage M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) = pr M (R 0) (R 1) ∅ := by
  simp only [W_2_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  obtain ⟨ha, hn, h2, h3⟩ := hw
  have q := p.parts hb hk hbk
  rw [union_comm (R 4) (R 0)] at h2
  have e := mediate M dc hG h2 h3
    (disjoint_left.mpr fun i hi m => hn ⟨i,hi,m⟩) q.ty q.ta q.tl q.ya q.yl hbk
  rw [empty_of_noAnc ha, emptyStage M hb hk p.tl p.yl, ← e]
  have hq : Layout (regroup ![[0], [1], [3], [4]] R 0)
      (regroup ![[0], [1], [3], [4]] R 1)
      (regroup ![[0], [1], [3], [4]] R 2)
      (regroup ![[0], [1], [3], [4]] R 3) := by
    simpa [regroup, roleUnion] using q
  have f := lastProof M dc hG hq hf
  simp [regroup, roleUnion] at f
  exact f

set_option maxHeartbeats 2000000 in
private lemma medProof {R : Fin 6 → Finset (Fin n)}
    (p : Layout (R 0) (R 1) (R 2) (R 5))
    (hb : R 3 ⊆ R 5) (hk : R 4 ⊆ R 5) (hbk : Disjoint (R 3) (R 4))
    (h : H_2 n G R) :
    stage M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) = pr M (R 0) (R 1) ∅ := by
  unfold H_2 at h
  induction h with
  | base R h =>
    rcases h with h | ⟨hw,hf⟩
    · exact False.elim (show False from h)
    · exact medBase M dc hG p hb hk hbk hw hf
  | step R i v hv hd _ ih =>
    have q := p.parts hb hk hbk
    have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases4 i with rfl|rfl|rfl|rfl
    · have he : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
      have r := p.left (show R 2 \ {v} ⊆ R 2 from sdiff_subset)
      have el := disjoint_of_subset_left he p.al
      have ea : Disjoint (R 2 \ {v}) {v} := sdiff_disjoint
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      refine Eq.trans ?_ (ih r hb hk hbk)
      have a : DSep (bar G (R 3)) (R 1) {v} (R 3 ∪ ((R 2 \ {v}) ∪ R 4)) ∨
          pr M ∅ {v} ((R 2 \ {v}) ∪ R 5) = pr M (R 3) {v} ((R 2 \ {v}) ∪ R 4) := by
        rcases hd with h | ⟨h1,h2⟩
        · left
          rw [union_left_comm]
          exact h
        · right
          have h1' : DSep G {v} (R 5) ((R 2 \ {v}) ∪ (R 3 ∪ R 4)) := h1
          rw [thin M dc hG h1' (union_subset hb hk) el ea.symm, union_left_comm,
            exchangeO M dc hG (S := {v}) (W := R 3) (K := (R 2 \ {v}) ∪ R 4)
              h2 (disjoint_of_subset_right hb el) (dj ea.symm (disjoint_of_subset_right hk el))
              (dj (disjoint_of_subset_right hb r.al).symm hbk)]
      have e := stageA M dc hG (T := R 0) hbk hb hk p.yl r.ya
        (disjoint_of_subset_right he p.ya) r.al el ea a
      rw [sdiff_union_of_subset he] at e
      exact e
    · have he : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
      have hsub : R 3 \ {v} ⊆ R 3 := sdiff_subset
      have hbk' := disjoint_of_subset_left hsub hbk
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, -not_exists] at hd
      refine Eq.trans ?_ (ih p (Subset.trans hsub hb) hk hbk')
      have e := removeAction M dc hG (disjoint_of_subset_left hsub q.ya.symm)
        (show Disjoint (R 3 \ {v}) {v} from sdiff_disjoint)
        (disjoint_of_subset_left (Subset.trans hsub hb) p.al.symm) hbk'
        (disjoint_of_subset_right he q.ya) p.ya q.yl
        (disjoint_of_subset_left (Subset.trans he hb) p.al.symm)
        (disjoint_of_subset_left he hbk) hd
      rw [sdiff_union_of_subset he] at e
      change stage M (R 0) (R 1) (R 2) (R 3) (R 4) (R 5) =
        stage M (R 0) (R 1) (R 2) (R 3 \ {v}) (R 4) (R 5)
      rw [stage, stage, e]
    · have he : {v} ⊆ R 4 := singleton_subset_iff.mpr hv
      have hsub : R 4 \ {v} ⊆ R 4 := sdiff_subset
      have hbk' := disjoint_of_subset_right hsub hbk
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, -not_exists] at hd
      refine Eq.trans ?_ (ih p hb (Subset.trans hsub hk) hbk')
      have e := stageK M dc hG hb (Subset.trans hsub hk) (Subset.trans he hk)
        p.tl p.yl p.al p.ya hbk' (disjoint_of_subset_right he hbk) sdiff_disjoint hd
      rw [sdiff_union_of_subset he] at e
      exact e
    · exact False.elim (show False from hd)

omit dc in
set_option maxHeartbeats 1200000 in
private lemma obsProof (allDC : DoCalculusAll) {R : Fin 5 → Finset (Fin n)}
    (ht : R 0 = {t}) (hy : R 1 = {y}) (p : Layout (R 0) (R 1) (R 2) (R 4))
    (hk : R 3 ⊆ R 4) (h : H_3 n G R) (card : Fin n → ℕ)
    (N : Model G fun i => Fin (card i)) (x : ∀ i, Fin (card i)) :
    stage N (R 0) (R 1) (R 2) ∅ (R 3) (R 4) x = N.effect t y x := by
  have rules := allDC n card
  unfold H_3 at h
  induction h with
  | base R h =>
    rcases h with h | ⟨hw,hf⟩
    · exact False.elim (show False from h)
    simp [W_3_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hw
    rw [stageFinish N rules hG hk p.tl p.yl p.ta.symm p.al p.ya hw]
    let Q := regroup ![[0], [1], [2, 3]] R
    have tq : Q 0 = R 0 := by simp [Q, regroup, roleUnion]
    have yq : Q 1 = R 1 := by simp [Q, regroup, roleUnion]
    have sq : Q 2 = R 2 ∪ R 3 := by simp [Q, regroup, roleUnion]
    have b : Binding Q t y := by
      apply bindThree (tq.trans ht) (yq.trans hy)
      · rw [tq, yq]
        exact p.ty
      · rw [tq, sq]
        exact dj p.ta (disjoint_of_subset_right hk p.tl)
      · rw [yq, sq]
        exact dj p.ya (disjoint_of_subset_right hk p.yl)
    have e := Adjust.sufficient allDC n G hG Q t y b hf card N x
    simp only [Adjust.F, Formula.bindSets, singleton_biUnion, tq, yq, sq] at e
    exact e
  | step R i v hv hd _ ih =>
    have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases cases3 i with rfl|rfl|rfl
    · have he : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
      have r := p.left (show R 2 \ {v} ⊆ R 2 from sdiff_subset)
      have el := disjoint_of_subset_left he p.al
      have ea : Disjoint (R 2 \ {v}) {v} := sdiff_disjoint
      simp [D_3, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      have a : DSep (bar G ∅) (R 1) {v} (∅ ∪ ((R 2 \ {v}) ∪ R 3)) ∨
          pr N ∅ {v} ((R 2 \ {v}) ∪ R 4) = pr N ∅ {v} ((R 2 \ {v}) ∪ R 3) := by
        rw [bar_empty, empty_union]
        rcases hd with h|h
        · exact .inl h
        · exact .inr (thin N rules hG h hk el ea.symm)
      have e := stageA N rules hG (T := R 0) (disjoint_empty_left _) (empty_subset _) hk
        p.yl r.ya (disjoint_of_subset_right he p.ya) r.al el ea a
      rw [sdiff_union_of_subset he] at e
      rw [e]
      exact ih ht hy r hk
    · have he : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
      have hsub : R 3 \ {v} ⊆ R 3 := sdiff_subset
      simp [D_3, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      have e := stageObsK N rules hG (Subset.trans hsub hk) (Subset.trans he hk)
        p.tl p.yl p.al p.ya sdiff_disjoint hd
      rw [sdiff_union_of_subset he] at e
      rw [e]
      exact ih ht hy p (Subset.trans hsub hk)
    · exact False.elim (show False from hd)

set_option maxHeartbeats 1400000 in
private lemma viaMed {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (hw : W_2.HoldsSets G R)
    (hf : H_2 n G (regroup ![[0], [1], [2], [3], [5], [3, 4, 5]] R))
    (x : ∀ i, V i) :
    expr M (R 0) (R 1) (R 2) ((R 3 ∪ R 5) ∪ R 4) x = M.effect t y x := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  obtain ⟨hc,hb,hs,ht⟩ := hw
  rw [show R 2 ∪ (R 3 ∪ (R 5 ∪ R 0)) = R 0 ∪ (R 2 ∪ (R 3 ∪ R 5)) by ac_rfl] at hc
  rw [show R 2 ∪ (R 5 ∪ R 0) = R 0 ∪ (R 5 ∪ R 2) by ac_rfl] at hb
  rw [union_comm (R 2) (R 0)] at hs
  have d := hr.disjoint
  have e := splitInner M dc hG
    (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide))
    (d 0 4 (by decide)) (d 0 5 (by decide)) (d 1 2 (by decide))
    (d 1 3 (by decide)) (d 1 4 (by decide)) (d 1 5 (by decide))
    (d 2 3 (by decide)) (d 2 4 (by decide)) (d 2 5 (by decide))
    (d 3 4 (by decide)) (d 3 5 (by decide)) (d 4 5 (by decide)) hc hb hs ht
  let Q := regroup ![[0], [1], [2], [3], [5], [3, 4, 5]] R
  have p : Layout (Q 0) (Q 1) (Q 2) (Q 5) := by
    simp [Q, regroup, roleUnion]
    exact ⟨d 0 1 (by decide), d 0 2 (by decide),
      dj (d 0 3 (by decide)) (dj (d 0 4 (by decide)) (d 0 5 (by decide))),
      d 1 2 (by decide), dj (d 1 3 (by decide)) (dj (d 1 4 (by decide)) (d 1 5 (by decide))),
      dj (d 2 3 (by decide)) (dj (d 2 4 (by decide)) (d 2 5 (by decide)))⟩
  have sub : Q 3 ⊆ Q 5 := by
    simp only [Q, regroup, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty, Matrix.cons_val]
    exact subset_union_left
  have sub' : Q 4 ⊆ Q 5 := by
    simp [Q, regroup, roleUnion]
    exact Subset.trans subset_union_right subset_union_right
  have hbk : Disjoint (Q 3) (Q 4) := by
    simpa [Q, regroup, roleUnion] using d 3 5 (by decide)
  have f := medProof M dc hG p sub sub' hbk hf
  simp [Q, regroup, roleUnion] at f
  rw [show R 3 ∪ (R 4 ∪ R 5) = (R 3 ∪ R 5) ∪ R 4 by ac_rfl, stage] at f
  rw [expr, e, f, hr.treatment, hr.outcome, M.effect_eq_cond hG]
  rfl

omit dc in
set_option maxHeartbeats 1100000 in
private lemma viaObs (allDC : DoCalculusAll) {R : Fin 5 → Finset (Fin n)}
    (hr : Binding R t y) (hw : W_3.HoldsSets G R)
    (hf : H_3 n G (regroup ![[0], [1], [2], [3], [3, 4]] R))
    (card : Fin n → ℕ) (N : Model G fun i => Fin (card i)) (x : ∀ i, Fin (card i)) :
    expr N (R 0) (R 1) (R 2) (R 3 ∪ R 4) x = N.effect t y x := by
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  have d := hr.disjoint
  rw [stageStart N (allDC n card) hG
    (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
    (d 1 2 (by decide)) (d 1 3 (by decide)) (d 1 4 (by decide))
    (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide)) hw.1 hw.2]
  let Q := regroup ![[0], [1], [2], [3], [3, 4]] R
  have p : Layout (Q 0) (Q 1) (Q 2) (Q 4) := by
    simp [Q, regroup, roleUnion]
    exact ⟨d 0 1 (by decide), d 0 2 (by decide), dj (d 0 3 (by decide)) (d 0 4 (by decide)),
      d 1 2 (by decide), dj (d 1 3 (by decide)) (d 1 4 (by decide)),
      dj (d 2 3 (by decide)) (d 2 4 (by decide))⟩
  have sub : Q 3 ⊆ Q 4 := by simp [Q, regroup, roleUnion]
  have qt : Q 0 = {t} := by simp [Q, regroup, roleUnion, hr.treatment]
  have qy : Q 1 = {y} := by simp [Q, regroup, roleUnion, hr.outcome]
  have e := obsProof hG allDC qt qy p sub hf card N x
  simpa [Q, regroup, roleUnion] using e

end Stages

set_option maxHeartbeats 1800000 in
theorem sufficient : Formula.SetSufficient F H := by
  intro allDC n G hG R t y hr hp card M x
  have dc := allDC n card
  unfold H at hp
  induction hp with
  | step R i v hv hd _ ih =>
    exact (removeEq M dc hG hr i v hv hd x).trans (ih (Front.binding_remove hr i v))
  | base R h =>
    have hty := hr.disjoint 0 1 (by decide)
    have hta := hr.disjoint 0 2 (by decide)
    have htb := hr.disjoint 0 3 (by decide)
    have hya := hr.disjoint 1 2 (by decide)
    have hyb := hr.disjoint 1 3 (by decide)
    have hab := hr.disjoint 2 3 (by decide)
    rcases h with hc | ⟨hw,hf⟩ | ⟨U,hu,K,hk,hw,hf⟩ | ⟨U,hu,hw,hf⟩
    · rw [eval_expr M hab hta.symm]
      exact direct M dc hG hr.treatment hr.outcome hty hta htb hya hyb hab hc x
    · rw [regroup4] at hf
      rw [viaFront M dc hG hta htb hab hw]
      exact Front.sufficient allDC n G hG R t y hr hf card M x
    · have hq := bindSplit hr 1 hu
      have hz := bindSplit hq 1 hk
      have e := viaMed M dc hG hz hw hf x
      change expr M (R 0) (R 1) (R 2) ((((R 3 \ U) \ K) ∪ K) ∪ U) x = _ at e
      rw [sdiff_union_of_subset (show K ⊆ R 3 \ U from hk),
        sdiff_union_of_subset (show U ⊆ R 3 from hu)] at e
      rw [eval_expr M hab hta.symm]
      exact e
    · have e := viaObs hG allDC (bindSplit hr 1 hu) hw hf card M x
      change expr M (R 0) (R 1) (R 2) ((R 3 \ U) ∪ U) x = _ at e
      rw [sdiff_union_of_subset (show U ⊆ R 3 from hu)] at e
      rw [eval_expr M hab hta.symm]
      exact e

end IdTheory.Discovered.Shape44

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape44.F IdTheory.Discovered.Shape44.H :=
  IdTheory.Discovered.Shape44.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape44.F IdTheory.Discovered.Shape44.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape44.sufficient

#print axioms IdTheory.Discovered.Shape44.sufficient
