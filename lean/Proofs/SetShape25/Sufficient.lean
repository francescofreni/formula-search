import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetJoint

namespace IdTheory.Discovered.Shape25

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {Y} | {T} in G) ∨ ({B} ⊥ {T} | {A} in G))) ∨ (({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G))) ∨ (({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]) ∧ ({B} ⊥ {T} | {} in G[bar T,A]) ∧ ({T} ⊥ {A} | {} in G[bar A]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [1] [0]) (.dsep ⟨[], []⟩ [3] [0] [2]))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [3] [0]) (.and (.dsep ⟨[0, 2], []⟩ [3] [0] []) (.dsep ⟨[2], []⟩ [0] [2] [])))))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); from B: (({Y} ⊥ {C} | {T, B} in G) ∨ ({T, A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))]

/-- A step to Σ_{a, b} P(a | t) P(y | a, b, t) [Σ_{t'} P(b | a, t') P(t')]: true. -/
def W_1 : Crit 4 := .tt

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_1_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.and (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4])))))))

/-- Its criterion: true. -/
def C_1_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_1_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4]))))

/-- Its criterion: true. -/
def C_1_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to Σ_{a, b} P(a | t) P(y | a, b, t) [Σ_{t'} P(b | a, t') P(t')]: ({C} ⊥ {T} | {A} in G). -/
def W_1_3 : Crit 5 := (.dsep ⟨[], []⟩ [4] [0] [2])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C_1_3 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_1_3_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.and (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4])))))))

/-- Its criterion: true. -/
def C_1_3_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_3_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_1_3_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4]))))

/-- Its criterion: true. -/
def C_1_3_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_3_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1_3.sets
    (GraphCond.or (GraphCond.via 0 W_1_3_1 ![[0], [1], [2], [3]] (C_1_3_1.pruned D_1_3_1))
    (GraphCond.via 0 W_1_3_2 ![[0], [1], [2], [3]] (C_1_3_2.pruned D_1_3_2)))) D_1_3

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.via 0 W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))
    (GraphCond.or (GraphCond.via 0 W_1_2 ![[0], [1], [2], [3]] (C_1_2.pruned D_1_2))
    (GraphCond.via 0 W_1_3 ![[0], [1], [2], [3, 4]] H_1_3)))) D_1

/-- When a variable may leave the role B: (({C} ⊥ {T} | {B, A} in G) ∨ ({C} ⊥ {A} | {B, T} in G)). -/
def O_1 : Crit 5 := (.or (.dsep ⟨[], []⟩ [4] [0] [3, 2]) (.dsep ⟨[], []⟩ [4] [2] [3, 0]))

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A]) ∧ ({Y} ⊥ {T} | {B} in G[under T])). -/
def W_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.and (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [3])))))))

/-- Its criterion: true. -/
def C_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T]) ∧ ({Y} ⊥ {T} | {B} in G[under T])). -/
def W_3 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [3]))))

/-- Its criterion: true. -/
def C_3 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- When parts of two roles may leave together: ({C} ⊥ {A, B} | {T} in G). -/
def WJ : Crit 6 := (.dsep ⟨[], []⟩ [4] [2, 3] [0])

/-- When a variable may leave the role D: (({E} ⊥ {A, T} | {C, B, D} in G) ∨ (({E} ⊥ {C} | {A, B, T, D} in G) ∧ ({E} ⊥ {Y} | {B, T, D} in G))). -/
def OJ : Crit 7 := (.or (.dsep ⟨[], []⟩ [6] [2, 0] [4, 3, 5]) (.and (.dsep ⟨[], []⟩ [6] [4] [2, 3, 0, 5]) (.dsep ⟨[], []⟩ [6] [1] [3, 0, 5])))

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.PrunedJoint
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaEmptied 1 O_1 W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.or (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2))
    (GraphCond.via 0 W_3 ![[0], [1], [2], [3]] (C_3.pruned D_3))))) D 0 1 WJ 3 OJ
-- Adapted from the set sufficiency proof for Shape 24. We use its
-- derivation for the step that also conditions Y on A, and reuse its
-- intervention and marginalization lemmas for the direct cases.
private def F24 : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

section GraphLemmas

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G H : Graph ι}
  {X Y Z : Finset ι} {T A B : Finset ι}

omit [Fintype ι] [DecidableEq ι] in
private lemma iter_subset {f g : Finset ι → Finset ι}
    (h : ∀ S R, S ⊆ R → f S ⊆ g R) (h₀ : X ⊆ Y) (n : ℕ) :
    f^[n] X ⊆ g^[n] Y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

omit [Fintype ι] [DecidableEq ι] in
private lemma iter_bound {f : Finset ι → Finset ι}
    (h : ∀ S, S ⊆ Y → f S ⊆ Y) (h₀ : X ⊆ Y) (n : ℕ) :
    f^[n] X ⊆ Y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

private lemma par_ext (G : Graph ι) (S : Finset ι) : S ⊆ addParents G S :=
  fun _ hi => mem_union_left _ hi

private lemma par_mem {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ G i) :
    j ∈ addParents G S :=
  mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

-- Both ancestor closure and reachability in a moral graph stabilize
-- after at most one iteration per vertex.
omit [DecidableEq ι] in
private lemma iter_closed (f : Finset ι → Finset ι) (hf : ∀ R, R ⊆ f R) (X : Finset ι) :
    X ⊆ f^[Fintype.card ι] X ∧ f (f^[Fintype.card ι] X) = f^[Fintype.card ι] X := by
  constructor
  · induction Fintype.card ι with
    | zero => exact Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (hf _)
  have growth (n : ℕ) : let R := f^[n] X; f R = R ∨ n ≤ R.card := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with he | hn
      · exact Or.inl (congrArg f he)
      by_cases he : f (f^[n] X) = f^[n] X
      · exact Or.inl (congrArg f he)
      exact Or.inr (Nat.lt_of_le_of_lt hn (card_lt_card
        ⟨hf _, fun hs => he (Subset.antisymm hs (hf _))⟩))
  rcases growth (Fintype.card ι) with h | h
  · exact h
  by_contra hn
  let L := f^[Fintype.card ι] X
  have lt := card_lt_card (show L ⊂ f L from
    ⟨hf _, fun hs => hn (Subset.antisymm hs (hf _))⟩)
  exact (Nat.not_lt_of_ge (card_le_univ _)) (Nat.lt_of_le_of_lt h lt)

private lemma anc_self (G : Graph ι) (X : Finset ι) : X ⊆ ancestors G X :=
  (iter_closed (addParents G) (par_ext G) X).1

private lemma anc_closed (G : Graph ι) (X : Finset ι) :
    ∀ i ∈ ancestors G X, G i ⊆ ancestors G X := by
  have fix : addParents G (ancestors G X) = ancestors G X :=
    (iter_closed (addParents G) (par_ext G) X).2
  intro i hi j hj
  exact fix ▸ (par_mem hi hj : j ∈ addParents G (ancestors G X))

private lemma anc_sub (hG : H.Sub G) (h : X ⊆ Y) :
    ancestors H X ⊆ ancestors G Y := by
  apply iter_subset _ h
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact par_ext _ _ (hs hj)
  obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
  exact par_mem (hs hi) (hG i he)

private lemma dir_sub (hG : H.Sub G) (h : DSepDir G X Y Z) : DSepDir H X Y Z := by
  have ha := anc_sub hG (Subset.rfl : X ∪ Y ∪ Z ⊆ X ∪ Y ∪ Z)
  apply Finset.disjoint_of_subset_left _ h
  apply iter_subset _ Subset.rfl
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hs hj)
  obtain ⟨_, hz, i, hi, hiA, hjA, he⟩ := mem_filter.mp hj
  refine mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, hz, i, hs hi, ha hiA, ha hjA, ?_⟩)
  rcases he with he | he | ⟨c, hc, hi', hj'⟩
  · exact Or.inl (hG _ he)
  · exact Or.inr (Or.inl (hG _ he))
  · exact Or.inr (Or.inr ⟨c, ha hc, hG c hi', hG c hj'⟩)

private lemma sep_sub (hG : H.Sub G) (h : DSep G X Y Z) : DSep H X Y Z :=
  ⟨dir_sub hG h.1, dir_sub hG h.2⟩

-- Unconditional separation puts every ancestor of X outside Y.
private lemma anc_disjoint (h : DSep G X Y ∅) : Disjoint (ancestors G X) Y := by
  have hd := h.1
  simp only [DSepDir, sdiff_empty, union_empty] at hd
  let D := ancestors G (X ∪ Y)
  have hx : X ⊆ D := Subset.trans subset_union_left (anc_self _ _)
  have step (S : Finset ι) (hs : S ⊆ D) : addParents G S ⊆ D := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    exact anc_closed _ _ _ (hs hi) he
  apply Finset.disjoint_of_subset_left _ hd
  unfold ancestors
  change (addParents G)^[Fintype.card ι] X ⊆ (addNeighbours G D ∅)^[Fintype.card ι] X
  generalize Fintype.card ι = n
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact mem_union_left _ (ih hj)
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    have hiD := iter_bound step hx n hi
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, notMem_empty _, i, ih hi, hiD, anc_closed _ _ _ hiD he, Or.inl he⟩)

-- The vertices in Z become roots. If a parent-closed set avoids Z,
-- its moral graph cannot connect to the new roots.
private lemma sep_root {U : Finset ι} (hX : X ⊆ U) (hd : Disjoint U Z)
    (hc : ∀ i ∈ U, G i ⊆ U) : DSep (bar G Z) X Z ∅ := by
  let K := bar G Z
  let E := ancestors K (X ∪ Z)
  have hp (i : ι) (hi : i ∈ U ∪ Z) : K i ⊆ U := by
    by_cases he : i ∈ Z
    · simp [K, bar, he]
    simpa [K, bar, he] using hc i ((mem_union.mp hi).resolve_right he)
  have ha : E ⊆ U ∪ Z := by
    apply iter_bound _ (union_subset_union hX Subset.rfl)
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    exact mem_union_left _ (hp i (hs hi) he)
  have adj (i j : ι) (h : moralAdj K E i j) : i ∈ U ∧ j ∈ U := by
    have he (u v : ι) (hu : u ∈ E) (hv : v ∈ K u) : u ∈ U ∧ v ∈ U := by
      refine ⟨(mem_union.mp (ha hu)).resolve_right ?_, hp u (ha hu) hv⟩
      intro huz
      simp [K, bar, huz] at hv
    rcases h with ⟨hi, hj, h | h | ⟨c, hca, hi', hj'⟩⟩
    · exact he i j hi h
    · exact (he j i hj h).symm
    · exact ⟨hp c (ha hca) hi', hp c (ha hca) hj'⟩
  simp only [DSep, DSepDir, union_empty, sdiff_empty]
  constructor
  · apply Finset.disjoint_of_subset_left _ hd
    apply iter_bound _ hX
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, _, i, _, he⟩ := mem_filter.mp hj
    exact (adj i j he).2
  · rw [union_comm Z X]
    apply Finset.disjoint_of_subset_left _ (Finset.disjoint_of_subset_right hX hd.symm)
    apply iter_bound _ Subset.rfl
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, _, i, hi, he⟩ := mem_filter.mp hj
    exact (disjoint_left.mp hd (adj i j he).1 (hs hi)).elim

private lemma sep_reverse (h : DSep (under G T) T A ∅) :
    DSep (bar G A) T A ∅ := by
  have ht : T ⊆ ancestors (under G T) T := anc_self _ _
  refine sep_root ht (anc_disjoint h) ?_
  intro i hi j hj
  by_cases hjt : j ∈ T
  · exact ht hjt
  exact anc_closed (under G T) T i hi (mem_sdiff.mpr ⟨hj, hjt⟩)

private lemma sep_pair (ha : DSep G T A ∅)
    (hb : DSep (bar G (A ∪ T)) T B ∅) : DSep (bar G T) (A ∪ B) T ∅ := by
  let U := ancestors G A
  let W := ancestors (bar G (A ∪ T)) B
  have hu : Disjoint U T := anc_disjoint ha.symm
  have hw : Disjoint W T := anc_disjoint hb.symm
  have hau : A ⊆ U := anc_self _ _
  have hbw : B ⊆ W := anc_self _ _
  refine sep_root (union_subset_union hau hbw) (disjoint_union_left.mpr ⟨hu, hw⟩) ?_
  intro i hi j hj
  by_cases hiu : i ∈ U
  · exact mem_union_left _ (anc_closed G A i hiu hj)
  have hiw := (mem_union.mp hi).resolve_left hiu
  have ine : i ∉ A ∪ T := fun h =>
    (mem_union.mp h).elim (fun h' => hiu (hau h')) (disjoint_left.mp hw hiw)
  exact mem_union_right _ (anc_closed (bar G (A ∪ T)) B i hiw (by simpa [bar, ine] using hj))

-- Conditioning on any set of parentless vertices preserves separation.
private lemma dir_given_root (ha : ∀ i ∈ A, G i = ∅) (h : DSepDir G X Y ∅) :
    DSepDir G X Y A := by
  let U := ancestors G (X ∪ Y)
  let E := ancestors G (X ∪ Y ∪ A)
  have he : E ⊆ U ∪ A := by
    apply iter_bound _ (union_subset_union (anc_self _ _) Subset.rfl)
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, hij⟩ := mem_filter.mp hj
    rcases mem_union.mp (hs hi) with hiU | hiA
    · exact mem_union_left _ (anc_closed _ _ i hiU hij)
    simp [ha i hiA] at hij
  have adj (i j : ι) (hi : i ∉ A) (hj : j ∉ A)
      (e : moralAdj G E i j) : moralAdj G U i j := by
    refine ⟨(mem_union.mp (he e.1)).resolve_right hi,
      (mem_union.mp (he e.2.1)).resolve_right hj, ?_⟩
    rcases e.2.2 with e | e | ⟨c, hc, hi', hj'⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    rcases mem_union.mp (he hc) with hcU | hcA
    · exact Or.inr (Or.inr ⟨c, hcU, hi', hj'⟩)
    simp [ha c hcA] at hi'
  have hr (n : ℕ) : (addNeighbours G E A)^[n] (X \ A) ⊆
      ((addNeighbours G U ∅)^[n] X) \ A := by
    induction n with
    | zero => exact Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨hm, hn⟩ := mem_sdiff.mp (ih hj)
        exact mem_sdiff.mpr ⟨mem_union_left _ hm, hn⟩
      obtain ⟨_, hj', i, hi, e⟩ := mem_filter.mp hj
      obtain ⟨hm, hn⟩ := mem_sdiff.mp (ih hi)
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, notMem_empty _, i, hm, adj i j hn hj' e⟩), hj'⟩
  simp only [DSepDir, sdiff_empty, union_empty] at h
  exact Finset.disjoint_of_subset_left (Subset.trans (hr _) sdiff_subset)
    (Finset.disjoint_of_subset_right sdiff_subset h)

private lemma sep_given_root (ha : ∀ i ∈ A, G i = ∅) (h : DSep G X Y ∅) :
    DSep G X Y A := ⟨dir_given_root ha h.1, dir_given_root ha h.2⟩

end GraphLemmas

section AncestorAdjustment
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {X Y Z U T A B S : Finset ι}

-- A cut in the ancestral moral graph certifies both directions of separation.
private lemma cut_iff : DSep G X Y Z ↔ ∃ L : Finset ι,
    X \ Z ⊆ L ∧ Disjoint L (Y \ Z) ∧
    ∀ i j, i ∉ Z → j ∉ Z → moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j →
      i ∈ L → j ∈ L := by
  let E := ancestors G (X ∪ Y ∪ Z)
  let f := addNeighbours G E Z
  have extf (R : Finset ι) : R ⊆ f R := subset_union_left
  constructor
  · intro h
    let L := f^[Fintype.card ι] (X \ Z)
    have fix : f L = L := (iter_closed f extf (X \ Z)).2
    refine ⟨L,(iter_closed f extf _).1,h.1,?_⟩
    intro i j _ hj e hi
    rw [← fix]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, e⟩)
  · rintro ⟨L,hx,hy,step⟩
    simp only [DSep, DSepDir, union_comm Y X]
    constructor
    · apply disjoint_of_subset_left (show f^[Fintype.card ι] (X \ Z) ⊆ L \ Z from ?_)
        (disjoint_of_subset_left sdiff_subset hy)
      apply iter_bound _ (fun i hi => mem_sdiff.mpr ⟨hx hi,(mem_sdiff.mp hi).2⟩)
      intro R hr j hj
      rcases mem_union.mp hj with h | h
      · exact hr h
      obtain ⟨_,hj,i,hi,e⟩ := mem_filter.mp h
      obtain ⟨hil,hiz⟩ := mem_sdiff.mp (hr hi)
      exact mem_sdiff.mpr ⟨step i j hiz hj e hil,hj⟩
    · have dis : Disjoint ((univ \ L) \ Z) (X \ Z) :=
        disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (mem_sdiff.mp hi).1).2 (hx hj)
      apply disjoint_of_subset_left _ dis
      apply iter_bound _ (fun i hi => mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨mem_univ _,disjoint_left.mp hy.symm hi⟩,(mem_sdiff.mp hi).2⟩)
      intro R hr j hj
      rcases mem_union.mp hj with h | h
      · exact hr h
      obtain ⟨_,hj,i,hi,hiE,hjE,e⟩ := mem_filter.mp h
      obtain ⟨hil,hiz⟩ := mem_sdiff.mp (hr hi)
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,fun h =>
        (mem_sdiff.mp hil).2 (step j i hj hiz ⟨hjE,hiE,?_⟩ h)⟩,hj⟩
      rcases e with e | e | ⟨c,hc,hi',hj'⟩
      · exact Or.inr (Or.inl e)
      · exact Or.inl e
      · exact Or.inr (Or.inr ⟨c,hc,hj',hi'⟩)

private lemma anc_bound {D : Finset ι} (hs : X ⊆ D) (hc : ∀ i ∈ D, G i ⊆ D) :
    ancestors G X ⊆ D := by
  apply iter_bound _ hs
  intro R hr j hj
  rcases mem_union.mp hj with h | h
  · exact hr h
  obtain ⟨_,i,hi,he⟩ := mem_filter.mp h
  exact hc i (hr hi) he

-- The strict ancestors of a singleton treatment are parent-closed.
private lemma strict_parents (hg : Acyclic G) {t : ι} (ht : T = {t}) :
    ∀ i ∈ ancestors G T, G i ⊆ ancestors G T \ T := by
  subst T
  obtain ⟨r,hr⟩ := hg
  have bound : ancestors G {t} ⊆ univ.filter (fun i => r i ≤ r t) := by
    apply anc_bound
    · simp
    intro i hi j hj
    exact mem_filter.mpr ⟨mem_univ _, (hr i j hj).le.trans (mem_filter.mp hi).2⟩
  intro i hi j hj
  refine mem_sdiff.mpr ⟨anc_closed G _ i hi hj, ?_⟩
  rintro he
  obtain rfl := mem_singleton.mp he
  exact (Nat.not_lt_of_ge (mem_filter.mp (bound hi)).2) (hr i _ hj)

-- With T conditioned, its outgoing edges cannot be used. Every strict
-- ancestor lies on the T side of the cut if the conditioning S avoids
-- the ancestors of T.
private lemma anc_given (hs : Disjoint (ancestors G T) S) (has : Disjoint A S)
    (h : DSep (under G T) T A S) :
    Disjoint (ancestors G T \ T) A ∧ DSep G (ancestors G T \ T) A (T ∪ S) := by
  obtain ⟨L,hx,hy,step⟩ := cut_iff.mp h
  let E := ancestors (under G T) (T ∪ A ∪ S)
  have start : T ∪ A ∪ S ⊆ E := anc_self _ _
  have tE : T ⊆ E := (subset_union_left.trans subset_union_left).trans start
  have closed (i : ι) (hi : i ∈ E) : G i ⊆ E := by
    intro j hj
    by_cases ht : j ∈ T
    · exact tE ht
    exact anc_closed (under G T) _ i hi (mem_sdiff.mpr ⟨hj,ht⟩)
  have sub : ancestors G T ⊆ E := anc_bound tE closed
  have tl : T ⊆ L := fun i hi => hx (mem_sdiff.mpr
    ⟨hi,disjoint_left.mp hs (anc_self G T hi)⟩)
  have reach : ancestors G T ⊆ L ∩ ancestors G T := by
    apply anc_bound (subset_inter tl (anc_self _ _))
    intro i hi j hj
    obtain ⟨hiL,hiA⟩ := mem_inter.mp hi
    have hjA := anc_closed G T i hiA hj
    refine mem_inter.mpr ⟨?_,hjA⟩
    by_cases ht : j ∈ T
    · exact tl ht
    exact step i j (disjoint_left.mp hs hiA) (disjoint_left.mp hs hjA)
      ⟨sub hiA,sub hjA,Or.inl (mem_sdiff.mpr ⟨hj,ht⟩)⟩ hiL
  have ul : ancestors G T \ T ⊆ L := fun _ hi => (mem_inter.mp (reach (mem_sdiff.mp hi).1)).1
  rw [sdiff_eq_self_of_disjoint has] at hy
  refine ⟨disjoint_of_subset_left ul hy, cut_iff.mpr
    ⟨L,sdiff_subset.trans ul,disjoint_of_subset_right sdiff_subset hy,?_⟩⟩
  have he : ancestors G ((ancestors G T \ T) ∪ A ∪ (T ∪ S)) ⊆ E := by
    apply anc_bound _ closed
    exact union_subset (union_subset (sdiff_subset.trans sub)
      (subset_union_right.trans subset_union_left |>.trans start))
      (union_subset tE (subset_union_right.trans start))
  rintro i j hi hj ⟨hiE,hjE,e⟩ hil
  obtain ⟨hit,his⟩ := notMem_union.mp hi
  obtain ⟨hjt,hjs⟩ := notMem_union.mp hj
  refine step i j his hjs ⟨he hiE,he hjE,?_⟩ hil
  rcases e with e | e | ⟨c,hc,hi',hj'⟩
  · exact Or.inl (mem_sdiff.mpr ⟨e,hjt⟩)
  · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨e,hit⟩))
  · exact Or.inr (Or.inr ⟨c,he hc,mem_sdiff.mpr ⟨hi',hit⟩,mem_sdiff.mpr ⟨hj',hjt⟩⟩)

-- Once all parents of T are conditioned on, the treatment is isolated
-- in the graph with its outgoing edges cut.
private lemma under_given (hp : ∀ i ∈ T ∪ U, G i ⊆ U) (htx : Disjoint T X) :
    DSep (under G T) T X U := by
  refine cut_iff.mpr ⟨T,sdiff_subset,disjoint_of_subset_right sdiff_subset htx,?_⟩
  rintro i j _ hj ⟨_,_,e⟩ hi
  rcases e with e | e | ⟨c,_,e,_⟩
  · exact (hj (hp i (mem_union_left _ hi) (mem_sdiff.mp e).1)).elim
  · exact ((mem_sdiff.mp e).2 hi).elim
  · exact ((mem_sdiff.mp e).2 hi).elim

-- Conditioning on a parent-closed U containing the parents of T
-- blocks the restored incoming edges and any additional moral edges.
private lemma bar_given (hp : ∀ i ∈ T ∪ U, G i ⊆ U)
    (h : DSep (bar G T) T B A) : DSep G T (B \ U) (U ∪ A) := by
  obtain ⟨L,hx,hy,step⟩ := cut_iff.mp h
  let E := ancestors (bar G T) (T ∪ B ∪ A)
  have start : T ∪ B ∪ A ⊆ E := anc_self _ _
  have he : ancestors G (T ∪ (B \ U) ∪ (U ∪ A)) ⊆ E ∪ U := by
    apply anc_bound
    · intro i hi
      rcases mem_union.mp hi with h | h
      · rcases mem_union.mp h with h | h
        · exact mem_union_left _ (start (mem_union_left _ (mem_union_left _ h)))
        exact mem_union_left _ (start (mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1)))
      rcases mem_union.mp h with h | h
      · exact mem_union_right _ h
      exact mem_union_left _ (start (mem_union_right _ h))
    intro i hi j hj
    by_cases ht : i ∈ T ∪ U
    · exact mem_union_right _ (hp i ht hj)
    obtain ⟨hit,hiu⟩ := notMem_union.mp ht
    exact mem_union_left _ (anc_closed (bar G T) _ i ((mem_union.mp hi).resolve_right hiu)
      (by simpa [bar,hit] using hj))
  refine cut_iff.mpr ⟨L,?_,disjoint_of_subset_right ?_ hy,?_⟩
  · intro i hi
    exact hx (mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1,fun ha =>
      (mem_sdiff.mp hi).2 (mem_union_right _ ha)⟩)
  · intro i hi
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hi).1).1,fun ha =>
      (mem_sdiff.mp hi).2 (mem_union_right _ ha)⟩
  rintro i j hi hj ⟨hiE,hjE,e⟩ hil
  obtain ⟨hiu,hia⟩ := notMem_union.mp hi
  obtain ⟨hju,hja⟩ := notMem_union.mp hj
  refine step i j hia hja ⟨(mem_union.mp (he hiE)).resolve_right hiu,
    (mem_union.mp (he hjE)).resolve_right hju,?_⟩ hil
  have edge {k l : ι} (hkl : k ∈ G l) (hk : k ∉ U) : k ∈ bar G T l ∧ l ∉ U := by
    have hn : l ∉ T ∪ U := fun h => hk (hp l h hkl)
    obtain ⟨hlt,hlu⟩ := notMem_union.mp hn
    exact ⟨by simpa [bar,hlt] using hkl,hlu⟩
  rcases e with e | e | ⟨c,hc,hi',hj'⟩
  · exact Or.inl (edge e hju).1
  · exact Or.inr (Or.inl (edge e hiu).1)
  · exact Or.inr (Or.inr ⟨c,(mem_union.mp (he hc)).resolve_right (edge hi' hiu).2,
      (edge hi' hiu).1,(edge hj' hju).1⟩)

end AncestorAdjustment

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

private def avg (T A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off T x, pr M ∅ B (T ∪ A) z * pr M ∅ T ∅ z

private def expr (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, pr M ∅ A T z *
    (pr M ∅ Y (T ∪ (A ∪ B)) z * avg M T A B z)

-- Swap the block W and the copy of the treatment, then marginalize W.
private lemma avg_marg (hwt : Disjoint W T) (hwa : Disjoint W A)
    (hwb : Disjoint W B) (x : ∀ j, V j) :
    ∑ z ∈ off W x, avg M T A (W ∪ B) z = avg M T A B x := by
  unfold avg
  rw [← sum_off_union hwt, union_comm W T, sum_off_union hwt.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← pr_marg M (disjoint_empty_right W) hwb
    (disjoint_union_right.mpr ⟨hwt, hwa⟩) q, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [pr_const M (disjoint_empty_right W) hwt (disjoint_empty_right W) hz]

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
private lemma obs_drop (hsw : Disjoint S W) (hs : Disjoint S K) (hw : Disjoint W K)
    (h : DSep G S W K) (z : ∀ j, V j) :
    pr M ∅ S (W ∪ K) z = pr M ∅ S K z := by
  exact dc.rule1 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw
    (by simpa only [bar_empty, empty_union] using h)

include dc hG in
private lemma obs_do (hsw : Disjoint S W) (hs : Disjoint S K) (hw : Disjoint W K)
    (h : DSep (under G W) S W K) (z : ∀ j, V j) :
    pr M ∅ S (W ∪ K) z = pr M W S K z := by
  have e := dc.rule2 G hG M ∅ S W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw hs hw
    (by simpa only [bar_empty, empty_union] using h)
  simpa only [pr, empty_union] using e

include dc hG in
private lemma do_drop (hsw : Disjoint S W) (h : DSep (bar G W) S W ∅)
    (z : ∀ j, V j) : pr M W S ∅ z = pr M ∅ S ∅ z := by
  have e := dc.rule3 G hG M ∅ S W ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hsw (by simp) (by simp)
    (by simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using h)
  simpa only [pr, empty_union] using e

private lemma avg_empty (T A : Finset ι) (x : ∀ j, V j) : avg M T A ∅ x = 1 := by
  simp only [avg, pr_empty, one_mul]
  exact pr_norm M (disjoint_empty_right _) (disjoint_empty_right _) _

-- Changing variables outside the blocks T,A,B leaves the average fixed.
private lemma avg_const (hwt : Disjoint W T) (hwa : Disjoint W A)
    (hwb : Disjoint W B) {z x : ∀ j, V j} (hz : z ∈ off W x) :
    avg M T A B z = avg M T A B x := by
  let put (q u : ∀ j, V j) := fun i => if i ∈ T then u i else q i
  have mem (q u : ∀ j, V j) : put q u ∈ off T q :=
    mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩
  have inv (q r u : ∀ j, V j) (hu : u ∈ off T q) : put q (put r u) = u := by
    funext i
    by_cases hi : i ∈ T
    · simp [put, hi]
    simp [put, hi, (mem_filter.mp hu).2 i hi]
  unfold avg
  refine Finset.sum_nbij' (put x) (put z) (fun u _ => mem x u) (fun u _ => mem z u)
    (inv z x) (inv x z) ?_
  intro u hu
  have hu' : u ∈ off W (put x u) := by
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    by_cases hit : i ∈ T
    · simp [put, hit]
    rw [(mem_filter.mp hu).2 i hit, (mem_filter.mp hz).2 i hi]
    exact (ite_eq_right hit).symm
  rw [pr_const M (disjoint_empty_right W) hwb (disjoint_union_right.mpr ⟨hwt, hwa⟩) hu',
    pr_const M (disjoint_empty_right W) hwt (disjoint_empty_right W) hu']

include dc hG in
private lemma stable (hwt : Disjoint W T) (hwk : Disjoint W K) (htk : Disjoint T K)
    (h : DSep G T W K) {z x : ∀ j, V j} (hz : z ∈ off T x) :
    pr M ∅ W (T ∪ K) z = pr M ∅ W (T ∪ K) x := by
  rw [obs_drop M dc hG hwt hwk htk h.symm, obs_drop M dc hG hwt hwk htk h.symm]
  exact pr_const M (disjoint_empty_right _) hwt.symm htk hz

-- A common summation step for the two roles. If the added block W
-- contributes its conditional distribution given T,A,B, integrate it out.
private lemma integrate {A' B' : Finset ι}
    (hwt : Disjoint W T) (hwy : Disjoint W Y) (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hu : A' ∪ B' = W ∪ (A ∪ B))
    (hw : ∀ z, pr M ∅ A' T z * avg M T A' B' z =
      pr M ∅ W (T ∪ (A ∪ B)) z * (pr M ∅ A T z * avg M T A B z))
    (x : ∀ j, V j) : expr M T Y A' B' x = expr M T Y A B x := by
  have hd := disjoint_union_right.mpr ⟨hwa, hwb⟩
  unfold expr
  rw [hu, union_comm W (A ∪ B), sum_off_union hd.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [pr_total M (disjoint_empty_right W) hwy (disjoint_union_right.mpr ⟨hwt, hd⟩) q,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [union_comm (A ∪ B) W, union_left_comm T W (A ∪ B),
    mul_left_comm (pr M ∅ A' T z), hw,
    pr_const M (disjoint_empty_right W) hwa hwt hz, avg_const M hwt hwa hwb hz]
  ring

-- If W is in B and Y ignores it, marginalize the inner mixture directly.
include dc hG in
private lemma drop_ignored (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (h : DSep G Y W (T ∪ (A ∪ B))) (x : ∀ j, V j) :
    expr M T Y A (W ∪ B) x = expr M T Y A B x := by
  have hd := disjoint_union_right.mpr ⟨hwa, hwb⟩
  have hk := disjoint_union_right.mpr ⟨hwt, hd⟩
  have hy := disjoint_union_right.mpr ⟨hyt, disjoint_union_right.mpr ⟨hya, hyb⟩⟩
  unfold expr
  rw [union_left_comm A W B, union_comm W (A ∪ B), sum_off_union hd.symm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← avg_marg M hwt hwa hwb q, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [union_comm (A ∪ B) W, union_left_comm T W (A ∪ B),
    obs_drop M dc hG hwy.symm hy hk h, pr_const M (disjoint_empty_right W) hwy hk hz,
    pr_const M (disjoint_empty_right W) hwa hwt hz]

include dc hG in
private lemma drop_B (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (h : DSep G T W (A ∪ B) ∨ DSep G Y W (T ∪ (A ∪ B))) (x : ∀ j, V j) :
    expr M T Y A (W ∪ B) x = expr M T Y A B x := by
  rcases h with h | h
  · refine integrate M hwt hwy hwa hwb (union_left_comm A W B) ?_ x
    intro z
    have e : avg M T A (W ∪ B) z =
        pr M ∅ W (T ∪ (A ∪ B)) z * avg M T A B z := by
      unfold avg
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [union_comm W B, ← pr_chain M ∅ B W (T ∪ A),
        union_left_comm B T A, union_comm B A,
        stable M dc hG hwt (disjoint_union_right.mpr ⟨hwa, hwb⟩)
          (disjoint_union_right.mpr ⟨hta, htb⟩) h hq]
      ring
    rw [e, mul_left_comm]
  · exact drop_ignored M dc hG hwt hwy hwa hwb hyt hya hyb h x

-- Under independence from T given A, W has the same conditional
-- distribution at the treatment and at its copy. Move it from A to B.
include dc hG in
private lemma move_to_B (hwt : Disjoint W T) (hwa : Disjoint W A) (hta : Disjoint T A)
    (h : DSep G T W A) (x : ∀ j, V j) :
    expr M T Y (W ∪ A) B x = expr M T Y A (W ∪ B) x := by
  unfold expr
  rw [union_assoc W A B, union_left_comm W A B]
  refine Finset.sum_congr rfl fun z _ => ?_
  have e : avg M T A (W ∪ B) z = pr M ∅ W (T ∪ A) z * avg M T (W ∪ A) B z := by
    unfold avg
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← pr_chain M ∅ W B (T ∪ A), union_left_comm W T A,
      stable M dc hG hwt hwa hta h hq, mul_assoc]
  rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T]
  ring

include dc hG in
private lemma drop_A (hwt : Disjoint W T) (hwy : Disjoint W Y)
    (hwa : Disjoint W A) (hwb : Disjoint W B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G B W (T ∪ A) ∨
       (DSep G T W A ∧ DSep G T W (A ∪ B)) ∨
       (DSep G T W A ∧ DSep G Y W (T ∪ (A ∪ B)))) (x : ∀ j, V j) :
    expr M T Y (W ∪ A) B x = expr M T Y A B x := by
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · have hb := disjoint_union_right.mpr ⟨htb.symm, hab.symm⟩
    have hw := disjoint_union_right.mpr ⟨hwt, hwa⟩
    refine integrate M hwt hwy hwa hwb (union_assoc W A B) ?_ x
    intro z
    have e : avg M T (W ∪ A) B z = avg M T A B z := by
      unfold avg
      simp only [union_left_comm T W A, obs_drop M dc hG hwb.symm hb hw h]
    rw [e, union_comm W A, ← pr_chain M ∅ A W T, union_comm A T,
      ← obs_drop M dc hG hwb hw hb h.symm z, union_left_comm B T A, union_comm B A]
    ring
  · rw [move_to_B M dc hG hwt hwa hta h]
    exact drop_B M dc hG hwt hwy hwa hwb hta htb hyt hya hyb (Or.inl h') x
  · rw [move_to_B M dc hG hwt hwa hta h]
    exact drop_B M dc hG hwt hwy hwa hwb hta htb hyt hya hyb (Or.inr h') x

-- In the first branch the entire B block can be removed.
include dc hG in
private lemma observed_branch (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hy : DSep (under G T) T Y ∅)
    (h : DSep G B T A ∨ DSep G B Y (T ∪ A)) (x : ∀ j, V j) :
    expr M T Y A B x = pr M T Y ∅ x := by
  have hh : DSep G T B (A ∪ ∅) ∨ DSep G Y B (T ∪ (A ∪ ∅)) := by
    rw [union_empty]
    exact h.imp DSep.symm DSep.symm
  have e := drop_B M dc hG htb.symm hyb.symm hab.symm (disjoint_empty_right _)
    hta (disjoint_empty_right _) hty.symm hya (disjoint_empty_right _) hh x
  rw [union_empty] at e
  rw [e, ← obs_do M dc hG hty.symm (disjoint_empty_right _) (disjoint_empty_right _) hy.symm,
    union_empty, pr_total M (disjoint_empty_right A) hya.symm hta.symm]
  simp only [expr, union_empty, avg_empty, mul_one, union_comm T A]

-- With T and A independent, the pair has its observational distribution.
include dc hG in
private lemma independent_weight (hta : Disjoint T A) (htb : Disjoint T B)
    (ha : DSep G T A ∅) (hb : DSep (bar G (A ∪ T)) T B ∅) (z : ∀ j, V j) :
    pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z := by
  have ht := disjoint_union_right.mpr ⟨hta, htb⟩
  rw [do_drop M dc hG ht.symm (sep_pair ha hb),
    pr_total M (disjoint_empty_right T) ht (disjoint_empty_right T),
    avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hc := stable M dc hG hta.symm (disjoint_empty_right _) (disjoint_empty_right _) ha hq
  rw [union_empty] at hc
  rw [union_empty, ← pr_chain M ∅ A B T, hc, union_comm A T]
  ring

include dc hG in
private lemma mediated_weight (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (ha : DSep (under G T) T A ∅)
    (hb : DSep (bar G (A ∪ T)) T B ∅)
    (hab' : DSep (under G A) A B T) (z : ∀ j, V j) :
    pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z := by
  have hA : pr M ∅ A T z = pr M T A ∅ z := by
    simpa only [union_empty] using obs_do M dc hG hta.symm
      (disjoint_empty_right _) (disjoint_empty_right _) ha.symm z
  have hsub : (under (bar G T) A).Sub (under G A) := by
    intro i
    by_cases hi : i ∈ T <;> simp [under, bar, hi]
  have hAB : pr M T B A z = pr M (T ∪ A) B ∅ z := by
    have e := dc.rule2 G hG M T B A ∅ z z (fun _ _ => rfl)
      htb hta (by simp) hab.symm (by simp) (by simp)
      (by simpa only [union_empty] using sep_sub hsub hab'.symm)
    simpa only [pr, union_empty] using e
  have hB : pr M (T ∪ A) B ∅ z = pr M A B ∅ z := by
    have ebar : bar (bar G A) T = bar G (A ∪ T) := by
      funext i
      by_cases hi : i ∈ T <;> simp [bar, hi]
    have e := dc.rule3 G hG M A B T ∅ z z (fun _ _ => rfl)
      hab hta.symm (by simp) htb.symm (by simp) (by simp) (by
        rw [ancestors_empty, sdiff_empty, ebar, union_empty]
        exact sep_given_root (fun i hi => by simp [bar, hi]) hb.symm)
    simpa only [pr, union_comm A T] using e
  rw [← pr_chain M T A B ∅, union_empty, hA, hAB, hB]
  congr 1
  rw [pr_total M hta htb (disjoint_empty_right _)]
  unfold avg
  refine Finset.sum_congr rfl fun q _ => ?_
  have hc := obs_do M dc hG hab.symm htb.symm hta.symm hab'.symm q
  rw [union_comm A T] at hc
  rw [do_drop M dc hG hta (sep_reverse ha), union_empty, ← hc, mul_comm]

include dc hG in
private lemma adjusted_branch (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hy : DSep (under G T) T Y (A ∪ B))
    (hb : DSep (bar G (A ∪ T)) T B ∅)
    (h : DSep G T A ∅ ∨
      (DSep (under G T) T A ∅ ∧ DSep (under G A) A B T))
    (x : ∀ j, V j) : expr M T Y A B x = pr M T Y ∅ x := by
  have ht := disjoint_union_right.mpr ⟨hta, htb⟩
  have hy' := disjoint_union_right.mpr ⟨hya, hyb⟩
  rw [pr_total M ht.symm hy'.symm (disjoint_empty_right _)]
  unfold expr
  refine Finset.sum_congr rfl fun z _ => ?_
  have weight : pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z := by
    rcases h with ha | ⟨ha, hab'⟩
    · exact independent_weight M dc hG hta htb ha hb z
    · exact mediated_weight M dc hG hta htb hab ha hb hab' z
  rw [weight, union_empty, obs_do M dc hG hty.symm hy' ht hy.symm]
  ring

private lemma eval_expr (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F24.bindSets R).eval M.joint x = expr M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F24, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, expr, avg, pr,
    Model.doJoint_empty, off]

end

section Bindings

variable {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private lemma remove_binding (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    rw [remove, Function.update_of_ne hj]
  constructor
  · rw [remove, Function.update_of_ne ((show ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ by decide) i)]
    exact hr.treatment
  · rw [remove, Function.update_of_ne ((show ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ by decide) i)]
    exact hr.outcome
  · intro a b hab
    exact Finset.disjoint_of_subset_left (sub a)
      (Finset.disjoint_of_subset_right (sub b) (hr.disjoint a b hab))

private lemma remove_eval {G : Graph (Fin n)} {V : Fin n → Type}
    [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) {i : Fin 2} {v : Fin n} (hv : v ∈ R i.succ.succ)
    (hd : (D_1 i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    (F24.bindSets R).eval M.joint x = (F24.bindSets (remove R i v)).eval M.joint x := by
  have hw (j : Fin 4) : Disjoint {v} (remove R i v j) := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact disjoint_sdiff
    rw [remove, Function.update_of_ne hj]
    exact Finset.disjoint_of_subset_left (singleton_subset_iff.mpr hv)
      (hr.disjoint _ _ (Ne.symm hj))
  have hs := (remove_binding hr i v).disjoint
  have hu : {v} ∪ remove R i v i.succ.succ = R i.succ.succ := by
    rw [remove, Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  rw [eval_expr, eval_expr]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D_1, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    have e := drop_A M dc hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide)) hd x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D_1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := drop_B M dc hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) hd x
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

end Bindings

private theorem sufficient24 : Formula.SetSufficient F24 (C_1.pruned D_1) := by
  intro dc n G hG R t y hr hc card M x
  change Crit.Pruned C_1 D_1 G R at hc
  induction hc with
  | base R hc =>
    simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
    have hty := hr.disjoint 0 1 (by decide)
    have hta := hr.disjoint 0 2 (by decide)
    have htb := hr.disjoint 0 3 (by decide)
    have hya := hr.disjoint 1 2 (by decide)
    have hyb := hr.disjoint 1 3 (by decide)
    have hab := hr.disjoint 2 3 (by decide)
    rw [eval_expr, M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
    rcases hc with ⟨hy, h⟩ | ⟨hy, hb, h⟩
    · exact observed_branch M (dc n card) hG hty hta htb hya hyb hab hy h x
    · exact adjusted_branch M (dc n card) hG hty hta htb hya hyb hab hy hb h x
  | step R i v hv hd _ ih =>
    rw [remove_eval M (dc n card) hG hr hv hd x]
    exact ih (remove_binding hr i v)

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K W T Y A B E U : Finset ι}

-- Observational independence, expressed as an equality of conditionals.
private def CI (X W K : Finset ι) : Prop :=
  ∀ z, pr M ∅ X (W ∪ K) z = pr M ∅ X K z

private lemma bayes (S W K : Finset ι) (z : ∀ i, V i) :
    pr M ∅ S K z * pr M ∅ W (S ∪ K) z =
    pr M ∅ W K z * pr M ∅ S (W ∪ K) z := by
  rw [pr_chain, pr_chain, union_comm S W]

private lemma ci_sym (h : CI M S W K) : CI M W S K := by
  intro z
  have hp : 0 < pr M ∅ S K z :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  apply mul_left_cancel₀ hp.ne'
  rw [bayes, h, mul_comm]

private lemma ci_reduce (h : CI M S (X ∪ W) K)
    (hs : Disjoint X S) (hw : Disjoint X W) (hk : Disjoint X K) :
    CI M S W K := by
  intro z
  rw [pr_total M (disjoint_empty_right _) hs (disjoint_union_right.mpr ⟨hw,hk⟩)]
  calc
    _ = ∑ q ∈ off X z, pr M ∅ X (W ∪ K) q * pr M ∅ S K z := by
      refine sum_congr rfl fun q hq => ?_
      rw [← union_assoc X W K, h q, pr_const M (disjoint_empty_right X) hs hk hq]
    _ = _ := by rw [← sum_mul, pr_norm M (disjoint_empty_right _)
                  (disjoint_union_right.mpr ⟨hw,hk⟩), one_mul]

private lemma ci_extend (h : CI M S (X ∪ W) K)
    (hs : Disjoint X S) (hw : Disjoint X W) (hk : Disjoint X K) :
    CI M S X (W ∪ K) := by
  intro z
  rw [← union_assoc X W K, h z, ci_reduce M h hs hw hk z]

private lemma ci_join (h : CI M S X (W ∪ K)) (h' : CI M S W K) :
    CI M S (X ∪ W) K := by
  intro z
  rw [union_assoc, h z, h' z]

-- K is the conditioning set for Y. All other factors are the same in
-- both formulas and during the successive removals.
private def value (T Y A B K : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, pr M ∅ A T z * (pr M ∅ Y K z * avg M T A B z)

private lemma eval_value (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      value M (R 0) (R 1) (R 2) (R 3) (R 0 ∪ R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, value, avg, pr,
    Model.doJoint_empty, off]

private lemma ignore_B (het : Disjoint E T) (hey : Disjoint E Y)
    (hea : Disjoint E A) (heb : Disjoint E B) (hek : Disjoint E K)
    (h : CI M Y E K) (x : ∀ j, V j) :
    value M T Y A (E ∪ B) (E ∪ K) x = value M T Y A B K x := by
  unfold value
  rw [union_left_comm A E B, union_comm E (A ∪ B),
    sum_off_union (disjoint_union_right.mpr ⟨hea,heb⟩).symm]
  refine sum_congr rfl fun q _ => ?_
  rw [← avg_marg M het hea heb q, mul_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [h z, pr_const M (disjoint_empty_right _) hey hek hz,
    pr_const M (disjoint_empty_right _) hea het hz]

-- The added factor in B depends only on S and the previous B. This
-- applies also when S is empty (ordinary removal).
private lemma integrate_B (het : Disjoint E T) (hey : Disjoint E Y)
    (hea : Disjoint E A) (hes : Disjoint E S) (heb : Disjoint E B)
    (hat : Disjoint A T) (has : Disjoint A S) (hab : Disjoint A B)
    (hts : Disjoint T S) (htb : Disjoint T B)
    (h : CI M E (A ∪ T) (S ∪ B)) (x : ∀ j, V j) :
    value M T Y (S ∪ A) (E ∪ B) (E ∪ (S ∪ (T ∪ B))) x =
    value M T Y (S ∪ A) B (S ∪ (T ∪ B)) x := by
  have hau := disjoint_union_right.mpr ⟨hes,hea⟩
  have hk := disjoint_union_right.mpr ⟨hes,disjoint_union_right.mpr ⟨het,heb⟩⟩
  have he := ci_reduce M h hea.symm hat (disjoint_union_right.mpr ⟨has,hab⟩)
  have eq (z : ∀ j, V j) : avg M T (S ∪ A) (E ∪ B) z =
      pr M ∅ E (S ∪ (T ∪ B)) z * avg M T (S ∪ A) B z := by
    unfold avg
    rw [mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [union_comm E B, ← pr_chain M ∅ B E,
      show B ∪ (T ∪ (S ∪ A)) = (A ∪ T) ∪ (S ∪ B) by ac_rfl,
      h q, union_left_comm S T B, he z,
      pr_const M (disjoint_empty_right _) het.symm
        (disjoint_union_right.mpr ⟨hts,htb⟩) hq]
    ring
  unfold value
  rw [union_left_comm (S ∪ A) E B, union_comm E ((S ∪ A) ∪ B),
    sum_off_union (disjoint_union_right.mpr ⟨hau,heb⟩).symm]
  refine sum_congr rfl fun q _ => ?_
  rw [pr_total M (disjoint_empty_right _) hey hk q, sum_mul, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [eq, pr_const M (disjoint_empty_right _) hau het hz, avg_const M het hau heb hz]
  ring

-- Reset only the coordinates of the copied treatment.
private def resetT (T : Finset ι) (x q : ∀ i, V i) : ∀ i, V i :=
  fun i => if i ∈ T then q i else x i

private lemma reset_mem (T : Finset ι) (x q : ∀ i, V i) :
    resetT T x q ∈ off T x :=
  mem_filter.mpr ⟨mem_univ _, fun _ hi => ite_eq_right hi⟩

private lemma reset_off {x z : ∀ i, V i} (hz : z ∈ off S x)
    (T : Finset ι) (q : ∀ i, V i) : resetT T z q ∈ off S (resetT T x q) := by
  refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
  simp only [resetT, (mem_filter.mp hz).2 i hi]

private lemma avg_reset (T A B : Finset ι) (z x : ∀ i, V i) :
    avg M T A B z =
    ∑ q ∈ off T x, pr M ∅ B (T ∪ A) (resetT T z q) * pr M ∅ T ∅ q := by
  have inv (u v q : ∀ i, V i) (hq : q ∈ off T u) :
      resetT T u (resetT T v q) = q := by
    funext i
    by_cases hi : i ∈ T <;> simp [resetT, hi]
    exact ((mem_filter.mp hq).2 i hi).symm
  symm
  unfold avg
  refine sum_nbij' (resetT T z) (resetT T x) (fun q _ => reset_mem _ _ _)
    (fun q _ => reset_mem _ _ _) (inv x z) (inv z x) ?_
  intro q _
  congr 1
  simp only [pr, Model.doJoint_empty]
  apply cond_congr
  rw [union_empty]
  intro i hi
  simp [resetT, hi]

-- S is the portion of the first summed role that we want to add to the
-- conditioning set of Y. For each fixed treatment copy, as S varies,
-- the weight is proportional to its actual conditional distribution.
private def Balanced (T A S B : Finset ι) : Prop :=
  CI M S A (T ∪ B) ∧
  ∀ x q : ∀ i, V i, ∃ r : ℝ, ∀ z ∈ off S x,
    pr M ∅ (S ∪ A) T z * pr M ∅ B (T ∪ (S ∪ A)) (resetT T z q) =
      pr M ∅ S (T ∪ B) z * r

private lemma balanced_avg (h : Balanced M T A S B) (x : ∀ i, V i) :
    ∃ r : ℝ, ∀ z ∈ off S x, pr M ∅ (S ∪ A) T z * avg M T (S ∪ A) B z =
      pr M ∅ S (T ∪ B) z * r := by
  let f (q : ∀ i, V i) := Classical.choose (h.2 x q)
  refine ⟨∑ q ∈ off T x, f q * pr M ∅ T ∅ q, fun z hz => ?_⟩
  rw [avg_reset M T (S ∪ A) B z x, mul_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, Classical.choose_spec (h.2 x q) z hz, mul_assoc]

private lemma add_condition (hst : Disjoint S T) (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (h : Balanced M T A S B) (x : ∀ i, V i) :
    value M T Y (S ∪ A) B (T ∪ B) x =
    value M T Y (S ∪ A) B (S ∪ (T ∪ B)) x := by
  have hk := disjoint_union_right.mpr ⟨hst,hsb⟩
  unfold value
  rw [union_assoc S A B, union_comm S (A ∪ B),
    sum_off_union (disjoint_union_right.mpr ⟨hsa,hsb⟩).symm,
    sum_off_union (disjoint_union_right.mpr ⟨hsa,hsb⟩).symm]
  refine sum_congr rfl fun q _ => ?_
  obtain ⟨r, hr⟩ := balanced_avg M h q
  trans pr M ∅ Y (T ∪ B) q * r
  · conv_rhs => rw [← one_mul (pr M ∅ Y (T ∪ B) q), ← pr_norm M (disjoint_empty_right _) hk q]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [pr_const M (disjoint_empty_right _) hsy hk hz, mul_left_comm, hr z hz]
    ring
  · rw [pr_total M (disjoint_empty_right _) hsy hk q, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [mul_left_comm (pr M ∅ (S ∪ A) T z), hr z hz]
    ring

private lemma balance_start (hst : Disjoint S T) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hat : Disjoint A T) (hab : Disjoint A B) (hbt : Disjoint B T)
    (h : CI M S (A ∪ B) T) : Balanced M T A S B := by
  have h1 := ci_extend M h hsa.symm hab hat
  rw [union_comm A B] at h
  have h2 := ci_extend M h hsb.symm hab.symm hbt
  have h3 := ci_reduce M h hsb.symm hab.symm hbt
  rw [union_comm B A] at h
  have h4 := ci_reduce M h hsa.symm hab hat
  rw [union_comm B T] at h1
  unfold CI at h4
  rw [union_comm B T] at h4
  rw [union_comm A T] at h2
  have h5 := ci_sym M h2
  refine ⟨h1, fun x q => ⟨pr M ∅ A T x * pr M ∅ B (T ∪ A) (resetT T x q), ?_⟩⟩
  intro z hz
  rw [union_comm S A, ← pr_chain M ∅ A S T, h3 z,
    show T ∪ (A ∪ S) = S ∪ (T ∪ A) by ac_rfl, h5 _, h4 z,
    pr_const M (disjoint_empty_right _) hsa hst hz,
    pr_const M (disjoint_empty_right _) hsb (disjoint_union_right.mpr ⟨hst,hsa⟩)
      (reset_off hz T q)]
  ring

-- First alternative. E's conditional distribution is identical at the
-- two treatment values. The chain rule updates the distribution of S.
private lemma balance_I (het : Disjoint E T) (hea : Disjoint E A)
    (hes : Disjoint E S)
    (hst : Disjoint S T) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hat : Disjoint A T) (hab : Disjoint A B) (htb : Disjoint T B)
    (h : Balanced M T A S B) (e : CI M E (A ∪ T) (S ∪ B)) :
    Balanced M T A S (E ∪ B) := by
  have h1 := ci_extend M e hea.symm hat (disjoint_union_right.mpr ⟨hsa.symm,hab⟩)
  have h2 := ci_reduce M e hea.symm hat (disjoint_union_right.mpr ⟨hsa.symm,hab⟩)
  rw [union_left_comm T S B] at h1
  have h3 := ci_join M (ci_sym M h1) (ci_sym M h.1)
  rw [union_comm E S] at h3
  have h4 := ci_extend M h3 hsa hes.symm (disjoint_union_right.mpr ⟨hst,hsb⟩)
  unfold Balanced
  rw [union_left_comm T E B]
  refine ⟨ci_sym M h4, ?_⟩
  intro x q
  obtain ⟨r, hr⟩ := h.2 x q
  refine ⟨pr M ∅ E (T ∪ B) x * r, fun z hz => ?_⟩
  have he : pr M ∅ E (B ∪ (T ∪ (S ∪ A))) (resetT T z q) =
      pr M ∅ E (S ∪ (T ∪ B)) z := by
    rw [show B ∪ (T ∪ (S ∪ A)) = (A ∪ T) ∪ (S ∪ B) by ac_rfl,
      e _, union_left_comm S T B, h2 z,
      pr_const M (disjoint_empty_right _) het.symm
        (disjoint_union_right.mpr ⟨hst.symm,htb⟩) (reset_mem T z q)]
  rw [union_comm E B, ← pr_chain M ∅ B E, he, ← mul_assoc, hr z hz,
    mul_right_comm, bayes, pr_const M (disjoint_empty_right _) hes.symm
      (disjoint_union_right.mpr ⟨hst,hsb⟩) hz]
  ring

-- Second alternative. E is independent of S after conditioning on A.
-- Contraction with the first invariant gives the same fact without A.
private lemma balance_II (hea : Disjoint E A) (hes : Disjoint E S)
    (hst : Disjoint S T) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hat : Disjoint A T) (hab : Disjoint A B)
    (h : Balanced M T A S B) (e : CI M E S (A ∪ (T ∪ B))) :
    Balanced M T A S (E ∪ B) := by
  have h1 := ci_join M (ci_sym M e) h.1
  rw [union_comm E A] at h1
  have h2 := ci_extend M h1 hsa.symm hea.symm (disjoint_union_right.mpr ⟨hat,hab⟩)
  have h3 := ci_reduce M h1 hsa.symm hea.symm (disjoint_union_right.mpr ⟨hat,hab⟩)
  unfold Balanced
  rw [union_left_comm T E B]
  refine ⟨h2, ?_⟩
  intro x q
  obtain ⟨r, hr⟩ := h.2 x q
  refine ⟨r * pr M ∅ E (A ∪ (T ∪ B)) (resetT T x q), fun z hz => ?_⟩
  rw [union_comm E B, ← pr_chain M ∅ B E,
    show B ∪ (T ∪ (S ∪ A)) = S ∪ (A ∪ (T ∪ B)) by ac_rfl, e _, h3 z,
    pr_const M (disjoint_empty_right _) hes.symm
      (disjoint_union_right.mpr ⟨hsa,disjoint_union_right.mpr ⟨hst,hsb⟩⟩) (reset_off hz T q),
    ← mul_assoc, hr z hz, mul_assoc]

variable (dc : DoCalculus ι V) (hG : Acyclic G)

-- Either B ignores S, or S has the same distribution at both
-- treatment values and may be marginalized inside the average.
include dc hG in
private lemma remove_A (hst : Disjoint S T) (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hat : Disjoint A T)
    (h : CI M B S (T ∪ A) ∨ DSep G T S A) (x : ∀ i, V i) :
    value M T Y (S ∪ A) B (T ∪ B) x = value M T Y A B (T ∪ B) x := by
  have hw := disjoint_union_right.mpr ⟨hst,hsa⟩
  have hk := disjoint_union_right.mpr ⟨hst,hsb⟩
  unfold value
  rw [union_assoc S A B, union_comm S (A ∪ B),
    sum_off_union (disjoint_union_right.mpr ⟨hsa,hsb⟩).symm]
  refine sum_congr rfl fun q _ => ?_
  rcases h with h|h
  · have eq (z : ∀ i, V i) : avg M T (S ∪ A) B z = avg M T A B z := by
      unfold avg
      unfold CI at h
      simp only [union_left_comm T S A, h]
    conv_rhs => rw [← one_mul (pr M ∅ A T q), ← pr_norm M (disjoint_empty_right _) hw q]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [eq, union_comm S A, ← pr_chain M ∅ A S T, union_comm A T,
      pr_const M (disjoint_empty_right _) hsa hst hz, avg_const M hst hsa hsb hz,
      pr_const M (disjoint_empty_right _) hsy hk hz]
    ring
  · have eq (z : ∀ i, V i) :
        avg M T A (S ∪ B) z = pr M ∅ S (T ∪ A) z * avg M T (S ∪ A) B z := by
      unfold avg
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      rw [← pr_chain M ∅ S B (T ∪ A), union_left_comm S T A,
        stable M dc hG hst hsa hat.symm h hu, mul_assoc]
    rw [← avg_marg M hst hsa hsb q, mul_sum, mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [eq, union_comm S A, ← pr_chain M ∅ A S T, union_comm A T,
      pr_const M (disjoint_empty_right _) hsa hst hz,
      pr_const M (disjoint_empty_right _) hsy hk hz]
    ring

include dc hG in
private lemma remove_B (het : Disjoint E T) (hey : Disjoint E Y)
    (hea : Disjoint E A) (heb : Disjoint E B)
    (hta : Disjoint T A) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G Y E (T ∪ B) ∨ DSep G (T ∪ A) E B) (x : ∀ j, V j) :
    value M T Y A (E ∪ B) (T ∪ (E ∪ B)) x =
    value M T Y A B (T ∪ B) x := by
  rw [union_left_comm T E B]
  rcases h with h|h
  · have hk := disjoint_union_right.mpr ⟨het,heb⟩
    exact ignore_B M het hey hea heb hk (obs_drop M dc hG hey.symm
      (disjoint_union_right.mpr ⟨hyt,hyb⟩) hk h) x
  · rw [union_comm T A] at h
    have he : CI M E (A ∪ T) B := obs_drop M dc hG
      (disjoint_union_right.mpr ⟨hea,het⟩) heb (disjoint_union_left.mpr ⟨hab,htb⟩) h.symm
    simpa only [empty_union] using integrate_B M het hey hea (disjoint_empty_right _) heb
      hta.symm (disjoint_empty_right _) hab (disjoint_empty_right _) htb
      (by rwa [empty_union]) x

-- Since the outcome factor depends only on T and B, marginalize A
-- from the joint weight of the two summed roles.
private lemma only_B (hat : Disjoint A T) (hay : Disjoint A Y)
    (hab : Disjoint A B) (X K : Finset ι) (hax : Disjoint A X) (hak : Disjoint A K)
    (hw : ∀ z, pr M X (A ∪ B) K z = pr M ∅ A T z * avg M T A B z)
    (x : ∀ i, V i) :
    value M T Y A B (T ∪ B) x =
      ∑ z ∈ off B x, pr M X B K z * pr M ∅ Y (T ∪ B) z := by
  unfold value
  rw [union_comm A B, sum_off_union hab.symm]
  refine sum_congr rfl fun q _ => ?_
  rw [← pr_marg M hax hab hak q, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [hw, pr_const M (disjoint_empty_right _) hay
    (disjoint_union_right.mpr ⟨hat,hab⟩) hz]
  ring

include dc hG in
private lemma direct (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hy : DSep (under G T) T Y ∅)
    (h : DSep G B Y T ∨ DSep G B T A) (x : ∀ i, V i) :
    value M T Y A B (T ∪ B) x = pr M T Y ∅ x := by
  rw [← obs_do M dc hG hty.symm (disjoint_empty_right _) (disjoint_empty_right _) hy.symm,
    union_empty]
  rcases h with h|h
  · have he := remove_B M dc hG htb.symm hyb.symm hab.symm (disjoint_empty_right _)
      hta (disjoint_empty_right _) hty.symm (disjoint_empty_right _) (disjoint_empty_right _)
      (.inl (by rw [union_empty]; exact h.symm)) x
    rw [union_empty, union_empty] at he
    rw [he]
    simp only [value, union_empty, avg_empty, mul_one]
    conv_rhs => rw [← one_mul (pr M ∅ Y T x), ← pr_norm M (disjoint_empty_right _) hta.symm x]
    rw [sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [pr_const M (disjoint_empty_right _) hya.symm hta.symm hz]
  · have hw (z : ∀ i, V i) :
        pr M ∅ (A ∪ B) T z = pr M ∅ A T z * avg M T A B z := by
      rw [← pr_chain M ∅ A B, union_comm A T, avg]
      congr 1
      conv_lhs => rw [← mul_one (pr M ∅ B (T ∪ A) z),
        ← pr_norm M (disjoint_empty_right T) (disjoint_empty_right _) z]
      rw [mul_sum]
      refine sum_congr rfl fun q hq => ?_
      rw [stable M dc hG htb.symm hab.symm hta h.symm hq]
    rw [only_B M hta.symm hya.symm hab ∅ T (disjoint_empty_right _) hta.symm hw x,
      pr_total M (disjoint_empty_right _) hyb.symm htb.symm x, union_comm B T]

include dc hG in
private lemma adjusted (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hy : DSep (under G T) T Y B)
    (hw : ∀ z, pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z)
    (x : ∀ i, V i) : value M T Y A B (T ∪ B) x = pr M T Y ∅ x := by
  rw [only_B M hta.symm hya.symm hab T ∅ hta.symm (disjoint_empty_right _) hw x,
    pr_total M htb.symm hyb.symm (disjoint_empty_right _) x, union_empty]
  exact sum_congr rfl fun z _ => congrArg (pr M T B ∅ z * ·)
    (obs_do M dc hG hty.symm hyb htb hy.symm z)

include dc hG in
private lemma adjusted_simple (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hy : DSep (under G T) T Y B) (hb : DSep (bar G T) T B ∅)
    (h : DSep G A T ∅ ∨ DSep G A B T) (x : ∀ i, V i) :
    value M T Y A B (T ∪ B) x = pr M T Y ∅ x := by
  rcases h with ha | ha
  · have sub : (bar G (A ∪ T)).Sub (bar G T) := by
      intro i
      by_cases ht : i ∈ T <;> by_cases hx : i ∈ A <;> simp [bar,ht,hx]
    exact adjusted M dc hG hty hta htb hya hyb hab hy
      (independent_weight M dc hG hta htb ha.symm (sep_sub sub hb)) x
  · have hi : CI M B A (T ∪ ∅) := by
      rw [union_empty]
      exact obs_drop M dc hG hab.symm htb.symm hta.symm ha.symm
    have e := remove_A M dc hG hta.symm hya.symm (disjoint_empty_right _) hab
      (disjoint_empty_left _) (.inl hi) x
    rw [union_empty] at e
    rw [e]
    refine adjusted M dc hG hty (disjoint_empty_right _) htb (disjoint_empty_right _)
      hyb (disjoint_empty_left _) hy ?_ x
    intro z
    rw [empty_union, pr_empty, one_mul, do_drop M dc hG htb.symm hb.symm,
      pr_total M (disjoint_empty_right T) htb (disjoint_empty_right _), avg, union_empty]
    exact sum_congr rfl fun _ _ => mul_comm _ _

-- The joint rule starts with S independent of the two remaining
-- roles given T, and the ordinary first removal rule applies.
include dc hG in
private lemma joint_start (hst : Disjoint S T) (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hat : Disjoint A T) (hab : Disjoint A B) (hbt : Disjoint B T)
    (h : DSep G S (A ∪ B) T) (x : ∀ i, V i) :
    Balanced M T A S B ∧
    value M T Y (S ∪ A) B (T ∪ B) x = value M T Y A B (T ∪ B) x := by
  have hc : CI M S (A ∪ B) T := obs_drop M dc hG
    (disjoint_union_right.mpr ⟨hsa,hsb⟩) hst (disjoint_union_left.mpr ⟨hat,hbt⟩) h
  refine ⟨balance_start M hst hsa hsb hat hab hbt hc, ?_⟩
  rw [union_comm A B] at hc
  have he := ci_extend M hc hsb.symm hab.symm hbt
  rw [union_comm A T] at he
  exact remove_A M dc hG hst hsy hsa hsb hat (.inl (ci_sym M he)) x

-- Add one variable E to the currently retained B. In case I insert S
-- into the outcome conditional, integrate E and undo the insertion.
-- In case II the outcome already ignores E.
include dc hG in
private lemma joint_step (het : Disjoint E T) (hey : Disjoint E Y)
    (hea : Disjoint E A) (hes : Disjoint E S) (heb : Disjoint E B)
    (hst : Disjoint S T) (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hat : Disjoint A T) (hab : Disjoint A B) (htb : Disjoint T B)
    (hyt : Disjoint Y T) (hyb : Disjoint Y B)
    (h : Balanced M T A S B)
    (e : DSep G E (A ∪ T) (S ∪ B) ∨
      (DSep G E S (A ∪ (T ∪ B)) ∧ DSep G E Y (T ∪ B))) (x : ∀ i, V i) :
    Balanced M T A S (E ∪ B) ∧
    value M T Y (S ∪ A) (E ∪ B) (T ∪ (E ∪ B)) x =
      value M T Y (S ∪ A) B (T ∪ B) x := by
  have hk := disjoint_union_right.mpr ⟨het,heb⟩
  have hs := disjoint_union_right.mpr ⟨hst,hsb⟩
  have ha := disjoint_union_right.mpr ⟨hsa.symm,hab⟩
  rcases e with e|⟨e,ey⟩
  · have he : CI M E (A ∪ T) (S ∪ B) :=
      obs_drop M dc hG (disjoint_union_right.mpr ⟨hea,het⟩)
        (disjoint_union_right.mpr ⟨hes,heb⟩)
        (disjoint_union_left.mpr ⟨ha,disjoint_union_right.mpr ⟨hst.symm,htb⟩⟩) e
    have h' := balance_I M het hea hes hst hsa hsb hat hab htb h he
    refine ⟨h', ?_⟩
    rw [add_condition M hst hsy hsa (disjoint_union_right.mpr ⟨hes.symm,hsb⟩) h' x,
      add_condition M hst hsy hsa hsb h x,
      show S ∪ (T ∪ (E ∪ B)) = E ∪ (S ∪ (T ∪ B)) by ac_rfl]
    exact integrate_B M het hey hea hes heb hat hsa.symm hab hst.symm htb he x
  · have he : CI M E S (A ∪ (T ∪ B)) := obs_drop M dc hG hes
      (disjoint_union_right.mpr ⟨hea,hk⟩) (disjoint_union_right.mpr ⟨hsa,hs⟩) e
    refine ⟨balance_II M hea hes hst hsa hsb hat hab h he, ?_⟩
    rw [union_left_comm T E B]
    exact ignore_B M het hey (disjoint_union_right.mpr ⟨hes,hea⟩) heb hk
      (obs_drop M dc hG hey.symm (disjoint_union_right.mpr ⟨hyt,hyb⟩) hk ey.symm) x

-- Emptying the second role for the step to the simpler formula
-- is the same induction for the weights, with S the whole first role.
include dc hG in
private lemma via_step (het : Disjoint E T) (hes : Disjoint E S) (heb : Disjoint E B)
    (hst : Disjoint S T) (hsb : Disjoint S B) (htb : Disjoint T B)
    (h : Balanced M T ∅ S B)
    (e : DSep G E T (B ∪ S) ∨ DSep G E S (B ∪ T)) :
    Balanced M T ∅ S (E ∪ B) := by
  rcases e with e|e
  · rw [union_comm B S] at e
    have he : CI M E T (S ∪ B) := obs_drop M dc hG het
      (disjoint_union_right.mpr ⟨hes,heb⟩) (disjoint_union_right.mpr ⟨hst.symm,htb⟩) e
    exact balance_I M het (disjoint_empty_right _) hes hst (disjoint_empty_right _)
      hsb (disjoint_empty_left _) (disjoint_empty_left _) htb h (by rwa [empty_union])
  · rw [union_comm B T] at e
    have he : CI M E S (T ∪ B) := obs_drop M dc hG hes
      (disjoint_union_right.mpr ⟨het,heb⟩) (disjoint_union_right.mpr ⟨hst,hsb⟩) e
    exact balance_II M (disjoint_empty_right _) hes hst (disjoint_empty_right _)
      hsb (disjoint_empty_left _) (disjoint_empty_left _) h (by rwa [empty_union])

end

-- Disjointness and the two singleton roles survive splitting and trimming.
section Split
variable {n k : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {R : Fin (k + 2) → Finset (Fin n)}

private theorem trim_bind {Q : Fin (k + 1 + 2) → Finset (Fin n)} (h : Binding Q t y) :
    Binding (k := k) (fun i => Q i.castSucc) t y := by
  refine ⟨?_, ?_, fun i j hij => h.disjoint _ _ ((Fin.castSucc_injective _).ne hij)⟩
  · exact h.treatment
  · exact h.outcome

private theorem split_bind (h : Binding R t y) {i : Fin k} {S : Finset (Fin n)}
    (hs : S ⊆ R i.succ.succ) : Binding (k := k+1) (isolateSet R i S) t y := by
  let j := i.succ.succ
  let r := Function.update R j (R j \ S)
  have sub (a) : r a ⊆ R a := by
    by_cases e : a = j
    · subst a
      simp only [r, Function.update_self]
      exact sdiff_subset
    · rw [show r a = R a from Function.update_of_ne e _ _]
  have sep (a) : Disjoint (r a) S := by
    by_cases e : a = j
    · subst a
      simp only [r, Function.update_self]
      exact sdiff_disjoint
    · exact disjoint_of_subset_left (sub a) (disjoint_of_subset_right hs (h.disjoint _ _ e))
  let q : Fin (k+2+1) → Finset (Fin n) := Fin.snoc (α := fun _ => Finset (Fin n)) r S
  have old (a) : q (Fin.castSucc a) = r a := Fin.snoc_castSucc _ _ _
  have last : q (Fin.last (k+2)) = S := Fin.snoc_last _ _
  refine ⟨?_, ?_, ?_⟩
  · change q (Fin.castSucc (0 : Fin (k+2))) = _
    rw [old, show r 0 = R 0 from Function.update_of_ne (Fin.succ_ne_zero _).symm _ _, h.treatment]
  · change q (Fin.castSucc (1 : Fin (k+2))) = _
    rw [old, show r 1 = R 1 from Function.update_of_ne (Fin.succ_succ_ne_one i).symm _ _, h.outcome]
  · change ∀ a b, a ≠ b → Disjoint (q a) (q b)
    intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases
    · exact fun hne => (hne rfl).elim
    · rw [last, old]
      exact fun _ => (sep _).symm
    · rw [old, last]
      exact fun _ => sep _
    · rw [old, old]
      intro hne
      exact disjoint_of_subset_left (sub _) (disjoint_of_subset_right (sub _)
        (h.disjoint _ _ (fun e => hne (congrArg Fin.castSucc e))))

private theorem iso_bind (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (k := k+1) (isolateRole R i v) t y :=
  split_bind h (singleton_subset_iff.mpr hv)

private theorem rem_bind (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (remove R i v) t y := by
  have hq := trim_bind (iso_bind h hv)
  simpa only [isolateRole, Fin.snoc_castSucc] using hq

private lemma removed_disj (hr : Binding R t y) {i : Fin k} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (j : Fin (k+2)) : Disjoint {v} (remove R i v j) := by
  by_cases hj : j = i.succ.succ
  · subst j
    rw [remove, Function.update_self]
    exact disjoint_sdiff
  rw [remove, Function.update_of_ne hj]
  exact Finset.disjoint_of_subset_left (singleton_subset_iff.mpr hv)
    (hr.disjoint _ _ (Ne.symm hj))

private lemma restore {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    {v} ∪ remove R i v i.succ.succ = R i.succ.succ := by
  rw [remove, Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]

end Split

section Reductions
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 4 → Finset (Fin n)}
include dc hG

private lemma remove_value (hr : Binding R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hw := removed_disj hr hv
  have hs := (rem_bind hr hv).disjoint
  have hu := restore hv
  rw [eval_value, eval_value]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    have e := remove_A M dc hG (hw 0) (hw 1) (hw 2) (hw 3) (hs 2 0 (by decide))
      (hd.imp (fun h => obs_drop M dc hG (hw 3).symm
        (disjoint_union_right.mpr ⟨hs 3 0 (by decide), hs 3 2 (by decide)⟩)
        (disjoint_union_right.mpr ⟨hw 0,hw 2⟩) h) id) x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := remove_B M dc hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 3 (by decide)) (hs 2 3 (by decide)) hd x
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

private lemma via_balance (hr : Binding R t y) (h : Emptied O_1 1 n G R) :
    Balanced M (R 0) ∅ (R 2) (R 3) := by
  induction h with
  | done R h =>
    change R 3 = ∅ at h
    rw [h]
    constructor
    · intro z
      rw [empty_union]
    · intro x q
      refine ⟨1, fun z _ => ?_⟩
      rw [union_empty, pr_empty, union_empty]
  | step R v hv he _ ih =>
    simp only [O_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at he
    have hw := removed_disj hr hv
    have hr' := rem_bind hr hv
    have hs := hr'.disjoint
    have e := via_step M dc hG (hw 0) (hw 2) (hw 3)
      (hs 2 0 (by decide)) (hs 2 3 (by decide)) (hs 0 3 (by decide)) (ih hr') he
    have hu := restore hv
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

private lemma via_value (hr : Binding R t y) (h : Emptied O_1 1 n G R)
    (x : ∀ j, V j) : (F.bindSets R).eval M.joint x = (F24.bindSets R).eval M.joint x := by
  rw [eval_value, eval_expr]
  have e := add_condition M (hr.disjoint 2 0 (by decide)) (hr.disjoint 2 1 (by decide))
    (disjoint_empty_right _) (hr.disjoint 2 3 (by decide)) (via_balance M dc hG hr h) x
  rw [union_empty, union_left_comm (R 2) (R 0) (R 3)] at e
  exact e

-- Q 4 and Q 5 are the parts leaving together. Restore the members
-- of Q 5 in reverse removal order, preserving both the conditional
-- weight on Q 4 and the value with the two parts removed.
private lemma joint_reduction {Q : Fin 6 → Finset (Fin n)}
    (hr : Binding Q t y) (hw : DSep G (Q 4) (Q 2 ∪ Q 3) (Q 0))
    (h : Emptied OJ 3 n G Q) (x : ∀ i, V i) :
    Balanced M (Q 0) (Q 2) (Q 4) (Q 3 ∪ Q 5) ∧
    value M (Q 0) (Q 1) (Q 4 ∪ Q 2) (Q 3 ∪ Q 5) (Q 0 ∪ (Q 3 ∪ Q 5)) x =
    value M (Q 0) (Q 1) (Q 2) (Q 3) (Q 0 ∪ Q 3) x := by
  induction h with
  | done Q h =>
    change Q 5 = ∅ at h
    rw [h, union_empty]
    have d := hr.disjoint
    exact joint_start M dc hG (d 4 0 (by decide)) (d 4 1 (by decide)) (d 4 2 (by decide))
      (d 4 3 (by decide)) (d 2 0 (by decide)) (d 2 3 (by decide)) (d 3 0 (by decide)) hw x
  | step Q v hv he _ ih =>
    simp only [OJ, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at he
    let P := remove Q 3 v
    have he' : DSep G {v} (P 2 ∪ P 0) (P 4 ∪ (P 3 ∪ P 5)) ∨
        (DSep G {v} (P 4) (P 2 ∪ (P 0 ∪ (P 3 ∪ P 5))) ∧
         DSep G {v} (P 1) (P 0 ∪ (P 3 ∪ P 5))) := by
      rw [union_left_comm (P 0) (P 3) (P 5)]
      exact he
    have hr' := rem_bind hr hv
    have d := hr'.disjoint
    have u := removed_disj hr hv
    have db (j : Fin 6) (h3 : j ≠ 3) (h5 : j ≠ 5) : Disjoint (P j) (P 3 ∪ P 5) :=
      disjoint_union_right.mpr ⟨d j 3 h3,d j 5 h5⟩
    obtain ⟨bal,eq⟩ := ih hr' hw
    have e := joint_step M dc hG (u 0) (u 1) (u 2) (u 4)
      (disjoint_union_right.mpr ⟨u 3,u 5⟩)
      (d 4 0 (by decide)) (d 4 1 (by decide)) (d 4 2 (by decide))
      (db 4 (by decide) (by decide)) (d 2 0 (by decide))
      (db 2 (by decide) (by decide)) (db 0 (by decide) (by decide))
      (d 1 0 (by decide)) (db 1 (by decide) (by decide)) bal he' x
    have hu : {v} ∪ P 5 = Q 5 := restore hv
    have eu : {v} ∪ (P 3 ∪ P 5) = Q 3 ∪ Q 5 := by
      rw [union_left_comm, hu]
      rfl
    rw [eu] at e
    exact ⟨e.1,e.2.trans eq⟩

private lemma joint_value (hr : Binding R t y) {S U : Finset (Fin n)}
    (hs : S ⊆ R 2) (hu : U ⊆ R 3)
    (hw : WJ.HoldsSets G (isolateTwo R 0 1 S U))
    (he : Emptied OJ 3 n G (isolateTwo R 0 1 S U)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x =
    (F.bindSets (fun l => isolateTwo R 0 1 S U l.castSucc.castSucc)).eval M.joint x := by
  have hq : Binding (isolateTwo R 0 1 S U) t y :=
    split_bind (i := (1 : Fin 2).castSucc) (split_bind (i := 0) hr hs) hu
  simp only [WJ, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have e := (joint_reduction M dc hG hq hw he x).2
  change value M (R 0) (R 1) (S ∪ (R 2 \ S)) ((R 3 \ U) ∪ U)
      (R 0 ∪ ((R 3 \ U) ∪ U)) x =
    value M (R 0) (R 1) (R 2 \ S) (R 3 \ U) (R 0 ∪ (R 3 \ U)) x at e
  rw [union_sdiff_of_subset hs, union_comm (R 3 \ U) U, union_sdiff_of_subset hu] at e
  rw [eval_value, eval_value]
  exact e

end Reductions

private lemma regroup_same {n : ℕ} (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have e : (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) = fun i => [i] := by
    funext i
    have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases4 i with rfl | rfl | rfl | rfl <;> rfl
  rw [e]
  funext i
  simp [regroup, roleUnion]

section SplitWeights

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
    {T A B S : Finset ι}

omit [Fintype ι] in
private lemma bar_le (G : Graph ι) (A : Finset ι) : (bar G A).Sub G := by
  intro i
  by_cases hi : i ∈ A <;> simp [bar, hi]

include dc hG

-- S is the part split off from the first role. Neither S nor T has
-- an ancestor in A. Their joint law is unchanged by intervening on A.
private lemma treatment_given_split (hts : Disjoint T S)
    (has : Disjoint A (ancestors G S)) (hat : Disjoint A (ancestors G T))
    (hst : DSep G S T ∅) (z : ∀ i, V i) :
    pr M A T S z = pr M ∅ T ∅ z := by
  have hsa : Disjoint S A := disjoint_of_subset_left (anc_self G S) has.symm
  have hta : Disjoint T A := disjoint_of_subset_left (anc_self G T) hat.symm
  have hs : DSep (bar G A) S A ∅ := sep_root (anc_self G S) has.symm (anc_closed G S)
  have hst' : DSep (bar G A) (S ∪ T) A ∅ := by
    refine sep_root (union_subset_union (anc_self G S) (anc_self G T))
      (disjoint_union_left.mpr ⟨has.symm, hat.symm⟩) ?_
    intro i hi j hj
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (anc_closed G S i hi hj)
    · exact mem_union_right _ (anc_closed G T i hi hj)
  have hp : 0 < pr M A S ∅ z :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  have hts' := obs_drop M dc hG hts (disjoint_empty_right _)
    (disjoint_empty_right _) hst.symm z
  apply mul_left_cancel₀ hp.ne'
  have e := pr_chain M A S T ∅ z
  rw [union_empty] at e
  rw [e, do_drop M dc hG (disjoint_union_left.mpr ⟨hsa,hta⟩) hst',
    do_drop M dc hG hsa hs, ← pr_chain M ∅ S T ∅, hts']

-- The conditional law of B under do(T), given A and S, is the
-- observational mixture over the copy of T. Exchange A, delete the
-- intervention on T, then expand over T under do(A).
private lemma split_avg (hta : Disjoint T A) (htb : Disjoint T B)
    (hts : Disjoint T S) (hab : Disjoint A B) (has : Disjoint A S) (hbs : Disjoint B S)
    (hst : DSep G S T ∅)
    (hsa : Disjoint A (ancestors G S)) (hta' : Disjoint A (ancestors G T))
    (hba : DSep (under (bar G T) A) B A (T ∪ S))
    (hbt : DSep (bar G (A ∪ T)) B T (A ∪ S))
    (hba' : DSep (under G A) B A (T ∪ S)) (z : ∀ i, V i) :
    pr M T B (A ∪ S) z = avg M T (A ∪ S) B z := by
  have e₂ : pr M T B (A ∪ S) z = pr M (T ∪ A) B S z :=
    dc.rule2 G hG M T B A S z z (fun _ _ => rfl) htb hta hts hab.symm hbs has hba
  have e₃ : pr M (A ∪ T) B S z = pr M A B S z := by
    have hd : Disjoint T (ancestors (bar G A) S) :=
      disjoint_of_subset_right (anc_sub (bar_le G A) Subset.rfl) (anc_disjoint hst).symm
    have hb : bar (bar G A) T = bar G (A ∪ T) := by
      funext i
      by_cases hi : i ∈ T <;> simp [bar, hi]
    exact dc.rule3 G hG M A B T S z z (fun _ _ => rfl)
      hab hta.symm has htb.symm hbs hts (by rwa [sdiff_eq_self_of_disjoint hd, hb])
  rw [e₂, union_comm T A, e₃, pr_total M hta htb hts z, avg]
  refine sum_congr rfl fun q _ => ?_
  rw [treatment_given_split M dc hG hts hsa hta' hst,
    ← obs_do M dc hG hab.symm (disjoint_union_right.mpr ⟨htb.symm,hbs⟩)
      (disjoint_union_right.mpr ⟨hta.symm,has⟩) hba',
    union_left_comm A T S, mul_comm]

private lemma split_weight (hta : Disjoint T A) (htb : Disjoint T B)
    (hts : Disjoint T S) (hab : Disjoint A B) (has : Disjoint A S) (hbs : Disjoint B S)
    (hst : DSep G S T ∅)
    (hsa : Disjoint A (ancestors G S)) (hta' : Disjoint A (ancestors G T))
    (hat : DSep (under G T) A T S)
    (hba : DSep (under (bar G T) A) B A (T ∪ S))
    (hbt : DSep (bar G (A ∪ T)) B T (A ∪ S))
    (hba' : DSep (under G A) B A (T ∪ S)) (z : ∀ i, V i) :
    pr M T ((A ∪ S) ∪ B) ∅ z = pr M ∅ (A ∪ S) T z * avg M T (A ∪ S) B z := by
  have hs : pr M T S ∅ z = pr M ∅ S T z := by
    rw [do_drop M dc hG hts.symm (sep_sub (bar_le G T) hst)]
    simpa only [union_empty] using (obs_drop M dc hG hts.symm
      (disjoint_empty_right _) (disjoint_empty_right _) hst z).symm
  have he : pr M T (A ∪ S) ∅ z = pr M ∅ (A ∪ S) T z := by
    rw [union_comm A S, ← pr_chain M T S A ∅, ← pr_chain M ∅ S A T, union_empty,
      hs, union_comm S T, obs_do M dc hG hta.symm has hts hat]
  rw [← pr_chain M T (A ∪ S) B ∅, union_empty, he,
    split_avg M dc hG hta htb hts hab has hbs hst hsa hta' hba hbt hba']

end SplitWeights

section ExtendedWeights

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
    {T U A B S : Finset ι}
include dc hG

-- First put the full set U of strict ancestors in the second role.
-- Given A and U the B factor is constant in the copied treatment.
-- The remaining mixture is simply the marginal of U.
private lemma extended_weight (hta : Disjoint T A) (htb : Disjoint T B)
    (htu : Disjoint T U) (hua : Disjoint U A) (hub : Disjoint U B)
    (hab : Disjoint A B) (hp : ∀ i ∈ T ∪ U, G i ⊆ U)
    (hi : CI M U A T) (hb : DSep G T B (U ∪ A)) (z : ∀ i, V i) :
    pr M T (A ∪ (U ∪ B)) ∅ z = pr M ∅ A T z * avg M T A (U ∪ B) z := by
  have ht := disjoint_union_right.mpr ⟨htu,hta⟩
  have ht' := disjoint_union_right.mpr ⟨hta,htb⟩
  have hu := disjoint_union_right.mpr ⟨hua,hub⟩
  have hbu := disjoint_union_right.mpr ⟨hub.symm,hab.symm⟩
  have e : avg M T A (U ∪ B) z =
      pr M ∅ U ∅ z * pr M ∅ B (T ∪ (U ∪ A)) z := by
    rw [pr_total M (disjoint_empty_right _) htu (disjoint_empty_right _), sum_mul, avg]
    refine sum_congr rfl fun q hq => ?_
    rw [← pr_chain M ∅ U B, union_left_comm U T A,
      stable M dc hG htb.symm hbu ht hb hq, union_comm T A, hi q, union_empty]
    ring
  have hd : DSep (bar G T) U T ∅ :=
    sep_root Subset.rfl htu.symm (fun i hi => hp i (mem_union_right _ hi))
  rw [e, union_left_comm A U B, ← pr_chain M T U (A ∪ B), union_empty,
    do_drop M dc hG htu.symm hd,
    ← obs_do M dc hG ht'.symm hu.symm htu (under_given hp ht').symm,
    ← pr_chain M ∅ A B, union_comm T U, ci_sym M hi z,
    show A ∪ (U ∪ T) = T ∪ (U ∪ A) by ac_rfl]
  ring

-- U may overlap B. Augment B by exactly the missing ancestors, then
-- marginalize that difference on both sides of the weight identity.
private lemma ancestor_weight (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (htu : Disjoint T U) (hua : Disjoint U A)
    (hp : ∀ i ∈ T ∪ U, G i ⊆ U) (hi : CI M U A T)
    (hb : DSep (bar G T) T B A) (z : ∀ i, V i) :
    pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z := by
  have hwt := disjoint_of_subset_left (sdiff_subset : U \ B ⊆ U) htu.symm
  have hwa := disjoint_of_subset_left (sdiff_subset : U \ B ⊆ U) hua
  have hwb : Disjoint (U \ B) B := sdiff_disjoint
  have eq : (U \ B) ∪ B = U ∪ (B \ U) := by
    rw [sdiff_union_self_eq_union, union_comm U (B \ U), sdiff_union_self_eq_union, union_comm]
  rw [← pr_marg M hwt (disjoint_union_right.mpr ⟨hwa,hwb⟩) (disjoint_empty_right _) z,
    ← avg_marg M hwt hwa hwb z, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [← pr_const M (disjoint_empty_right _) hwa hwt hq]
  rw [union_left_comm (U \ B) A B, eq]
  exact extended_weight M dc hG hta (disjoint_of_subset_right sdiff_subset htb)
    htu hua disjoint_sdiff (disjoint_of_subset_right sdiff_subset hab) hp hi (bar_given hp hb) q

private lemma split_ancestor_weight {t : ι} (ht : T = {t})
    (hta : Disjoint T A) (htb : Disjoint T B) (hts : Disjoint T S)
    (hab : Disjoint A B) (has : Disjoint A S) (hbs : Disjoint B S)
    (hst : DSep G S T ∅) (hat : DSep (under G T) A T S)
    (hbt : DSep (bar G T) B T (A ∪ S)) (z : ∀ i, V i) :
    pr M T ((A ∪ S) ∪ B) ∅ z = pr M ∅ (A ∪ S) T z * avg M T (A ∪ S) B z := by
  let U := ancestors G T \ T
  have htu : Disjoint T U := disjoint_sdiff
  have hsub : (under G T).Sub G := fun _ => sdiff_subset
  have hp : ∀ i ∈ T ∪ U, G i ⊆ U := by
    unfold U
    rw [union_sdiff_of_subset (anc_self G T)]
    exact strict_parents hG ht
  obtain ⟨hua,ha⟩ := anc_given (anc_disjoint hst.symm) has hat.symm
  obtain ⟨hus,hs⟩ := anc_given (disjoint_empty_right _) (disjoint_empty_right _)
    (sep_sub hsub hst.symm)
  rw [union_empty] at hs
  have hi : CI M U (A ∪ S) T := by
    apply ci_join
    · rw [union_comm S T]
      exact obs_drop M dc hG hua (disjoint_union_right.mpr ⟨htu.symm,hus⟩)
        (disjoint_union_right.mpr ⟨hta.symm,has⟩) ha
    exact obs_drop M dc hG hus htu.symm hts.symm hs
  exact ancestor_weight M dc hG (disjoint_union_right.mpr ⟨hta,hts⟩) htb
    (disjoint_union_left.mpr ⟨hab,hbs.symm⟩) htu (disjoint_union_right.mpr ⟨hua,hus⟩)
    hp hi hbt.symm z

end ExtendedWeights

section EffectSteps

variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 4 → Finset (Fin n)}
include dc hG

-- Both versions of the split give the same weight on the original A,B.
-- The last separation P specifies which conditioning set to use for Y.
private lemma bound_weight (hr : Binding R t y) {S : Finset (Fin n)} (hs : S ⊆ R 2)
    {P : Prop}
    (hw :
      (DSep G S (R 0) ∅ ∧
        ((¬ ∃ i ∈ R 2 \ S, i ∈ ancestors G S) ∧
         (¬ ∃ i ∈ R 2 \ S, i ∈ ancestors G (R 0))) ∧
        DSep (under G (R 0)) (R 2 \ S) (R 0) S ∧
        DSep (under (bar G (R 0)) (R 2 \ S)) (R 3) (R 2 \ S) (R 0 ∪ S) ∧
        DSep (bar G ((R 2 \ S) ∪ R 0)) (R 3) (R 0) ((R 2 \ S) ∪ S) ∧
        DSep (under G (R 2 \ S)) (R 3) (R 2 \ S) (R 0 ∪ S) ∧ P) ∨
      (DSep G S (R 0) ∅ ∧ DSep (under G (R 0)) (R 2 \ S) (R 0) S ∧
        DSep (bar G (R 0)) (R 3) (R 0) ((R 2 \ S) ∪ S) ∧ P)) :
    P ∧ ∀ z, pr M (R 0) (R 2 ∪ R 3) ∅ z =
      pr M ∅ (R 2) (R 0) z * avg M (R 0) (R 2) (R 3) z := by
  have d := (split_bind (i := 0) hr hs).disjoint
  rcases hw with ⟨hst,hna,hat,hba,hbt,hba',hy⟩ | ⟨hst,hat,hbt,hy⟩
  · refine ⟨hy, fun z => ?_⟩
    have e := split_weight M dc hG (T := R 0) (A := R 2 \ S) (B := R 3) (S := S)
      (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide))
      hst (disjoint_left.mpr fun i hi he => hna.1 ⟨i,hi,he⟩)
      (disjoint_left.mpr fun i hi he => hna.2 ⟨i,hi,he⟩) hat hba hbt hba' z
    rwa [union_comm (R 2 \ S) S, union_sdiff_of_subset hs] at e
  · refine ⟨hy, fun z => ?_⟩
    have e := split_ancestor_weight M dc hG (A := R 2 \ S) (B := R 3) (S := S)
      hr.treatment (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide)) hst hat hbt z
    rwa [union_comm (R 2 \ S) S, union_sdiff_of_subset hs] at e

private lemma effect25 (hr : Binding R t y) {S : Finset (Fin n)} (hs : S ⊆ R 2)
    (hw : W_2.HoldsSets G (isolateSet R 0 S) ∨ W_3.HoldsSets G (isolateSet R 0 S)) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  simp only [W_2, W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  obtain ⟨hy,weight⟩ := bound_weight M dc hG hr hs hw
  have d := hr.disjoint
  rw [eval_value, M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
  exact adjusted M dc hG (d 0 1 (by decide)) (d 0 2 (by decide)) (d 0 3 (by decide))
    (d 1 2 (by decide)) (d 1 3 (by decide)) (d 2 3 (by decide)) hy.symm
    weight x

private lemma effect24 (hr : Binding R t y) {S : Finset (Fin n)} (hs : S ⊆ R 2)
    (hw : W_1_1.HoldsSets G (isolateSet R 0 S) ∨ W_1_2.HoldsSets G (isolateSet R 0 S)) (x : ∀ i, V i) :
    (F24.bindSets R).eval M.joint x = M.effect t y x := by
  simp only [W_1_1, W_1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  obtain ⟨hy,weight⟩ := bound_weight M dc hG hr hs hw
  change DSep (under G (R 0)) (R 1) (R 0) ((R 2 \ S) ∪ (R 3 ∪ S)) at hy
  rw [union_comm (R 3) S, ← union_assoc, union_comm (R 2 \ S) S,
    union_sdiff_of_subset hs] at hy
  have d := hr.disjoint
  have ht := disjoint_union_right.mpr ⟨d 0 2 (by decide), d 0 3 (by decide)⟩
  have hy' := disjoint_union_right.mpr ⟨d 1 2 (by decide), d 1 3 (by decide)⟩
  rw [eval_expr, M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
  change expr M (R 0) (R 1) (R 2) (R 3) x = pr M (R 0) (R 1) ∅ x
  rw [pr_total M ht.symm hy'.symm (disjoint_empty_right _), expr]
  refine sum_congr rfl fun z _ => ?_
  rw [weight, union_empty,
    obs_do M dc hG (d 1 0 (by decide)) hy' ht hy]
  ring

end EffectSteps

section FurtherSteps

variable {n : ℕ} {t y : Fin n}

-- In this regrouping the last role of Q joins B. Write the moved
-- part first so the result matches the chain rule in move_to_B.
private lemma regroup_move (Q : Fin 5 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3, 4]] Q =
      fun i : Fin 4 => if i = 3 then Q 4 ∪ Q 3 else Q i.castSucc := by
  have hu : ∀ i : Fin 4, (![[0], [1], [2], [3, 4]] : Fin 4 → List (Fin 5)) i =
      if i = 3 then [3, 4] else [i.castSucc] := by decide
  funext i
  rw [regroup, hu]
  by_cases h : i = 3 <;> simp [roleUnion, h, union_comm]

private lemma move_binding {Q : Fin 5 → Finset (Fin n)} (hq : Binding Q t y) :
    Binding (regroup ![[0], [1], [2], [3, 4]] Q) t y := by
  rw [regroup_move]
  refine ⟨hq.treatment, hq.outcome, ?_⟩
  intro i j hij
  have ne : ∀ k : Fin 4, k.castSucc ≠ (4 : Fin 5) := by decide
  have d := hq.disjoint _ _ ((Fin.castSucc_injective _).ne hij)
  by_cases hi : i = 3
  · subst i
    rw [ite_eq_left rfl, ite_eq_right (Ne.symm hij)]
    exact disjoint_union_left.mpr ⟨hq.disjoint _ _ (ne j).symm, d⟩
  rw [ite_eq_right hi]
  by_cases hj : j = 3
  · subst j
    rw [ite_eq_left rfl]
    exact disjoint_union_right.mpr ⟨hq.disjoint _ _ (ne i), d⟩
  rw [ite_eq_right hj]
  exact d

-- Apply the removal proof for Shape 24 around any of its base cases.
private theorem prune24 {c : GraphCond 4} (h : Formula.SetSufficient F24 c) :
    Formula.SetSufficient F24 (GraphCond.Pruned c D_1) := by
  intro dc n G hG R t y hr hc card M x
  induction hc with
  | base R hc => exact h dc n G hG R t y hr hc card M x
  | step R i v hv hd _ ih =>
    rw [remove_eval M (dc n card) hG hr hv hd x]
    exact ih (remove_binding hr i v)

private theorem after_move : Formula.SetSufficient F24 H_1_3 := by
  unfold H_1_3
  apply prune24
  intro dc n G hG R t y hr hc card M x
  rcases hc with hc | ⟨S,hs,hw,_⟩ | ⟨S,hs,hw,_⟩
  · exact sufficient24 dc n G hG R t y hr (.base R hc) card M x
  · exact effect24 M (dc n card) hG hr hs (.inl hw) x
  · exact effect24 M (dc n card) hG hr hs (.inr hw) x

private theorem full24 : Formula.SetSufficient F24 H_1 := by
  unfold H_1
  apply prune24
  intro dc n G hG R t y hr hc card M x
  rcases hc with hc | ⟨S,hs,hw,_⟩ | ⟨S,hs,hw,_⟩ | ⟨S,hs,hw,hnext⟩
  · exact sufficient24 dc n G hG R t y hr (.base R hc) card M x
  · exact effect24 M (dc n card) hG hr hs (.inl hw) x
  · exact effect24 M (dc n card) hG hr hs (.inr hw) x
  · have hq := split_bind (i := 0) hr hs
    have e := after_move dc n G hG _ t y (move_binding hq) hnext card M x
    rw [regroup_move, eval_expr] at e
    change expr M (R 0) (R 1) (R 2 \ S) (S ∪ R 3) x = M.effect t y x at e
    simp only [W_1_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
    have m := move_to_B M (dc n card) hG (W := S) (T := R 0) (A := R 2 \ S)
      (Y := R 1) (B := R 3) (hq.disjoint 4 0 (by decide)) disjoint_sdiff
      (hq.disjoint 0 2 (by decide)) hw.symm x
    change S ⊆ R 2 at hs
    rw [union_sdiff_of_subset hs] at m
    rw [eval_expr, m, e]

end FurtherSteps

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | ⟨_,he,hc⟩ | ⟨S,hs,hw,_⟩ | ⟨S,hs,hw,_⟩
    · change C.HoldsSets G R at hc
      simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
      have hty := hr.disjoint 0 1 (by decide)
      have hta := hr.disjoint 0 2 (by decide)
      have htb := hr.disjoint 0 3 (by decide)
      have hya := hr.disjoint 1 2 (by decide)
      have hyb := hr.disjoint 1 3 (by decide)
      have hab := hr.disjoint 2 3 (by decide)
      rw [eval_value, M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
      rcases hc with ⟨hy,h⟩ | ⟨hy,hb,h⟩ | ⟨hy,ha,hab',hb,_⟩
      · exact direct M (dc n card) hG hty hta htb hya hyb hab hy h x
      · exact adjusted_simple M (dc n card) hG hty hta htb hya hyb hab hy hb h x
      · rw [union_comm (R 0) (R 2)] at hb
        exact adjusted M (dc n card) hG hty hta htb hya hyb hab hy
          (mediated_weight M (dc n card) hG hta htb hab ha hb.symm hab') x
    · rw [regroup_same] at hc
      rw [via_value M (dc n card) hG hr he x]
      exact full24 dc n G hG R t y hr hc card M x
    · exact effect25 M (dc n card) hG hr hs (.inl hw) x
    · exact effect25 M (dc n card) hG hr hs (.inr hw) x
  | step R i v hv hd _ ih =>
    rw [remove_value M (dc n card) hG hr hv hd x]
    exact ih (rem_bind hr hv)
  | joint R S U hs hu hw he _ ih =>
    have hq : Binding (isolateTwo R 0 1 S U) t y :=
      split_bind (i := (1 : Fin 2).castSucc) (split_bind (i := 0) hr hs) hu
    rw [joint_value M (dc n card) hG hr hs hu hw he x]
    exact ih (trim_bind (trim_bind hq))


end IdTheory.Discovered.Shape25

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape25.F IdTheory.Discovered.Shape25.H :=
  IdTheory.Discovered.Shape25.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape25.F IdTheory.Discovered.Shape25.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape25.sufficient

#print axioms IdTheory.Discovered.Shape25.sufficient
