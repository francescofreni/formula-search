import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape24

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.and (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4])))))))

/-- Its criterion: true. -/
def C_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4]))))

/-- Its criterion: true. -/
def C_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to Σ_{a, b} P(a | t) P(y | a, b, t) [Σ_{t'} P(b | a, t') P(t')]: ({C} ⊥ {T} | {A} in G). -/
def W_3 : Crit 5 := (.dsep ⟨[], []⟩ [4] [0] [2])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C_3 : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_3 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_3_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.and (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4])))))))

/-- Its criterion: true. -/
def C_3_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T]) ∧ ({Y} ⊥ {T} | {A, B, C} in G[under T])). -/
def W_3_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3, 4]))))

/-- Its criterion: true. -/
def C_3_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_3_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_3 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_3.sets
    (GraphCond.or (GraphCond.via 0 W_3_1 ![[0], [1], [2], [3]] (C_3_1.pruned D_3_1))
    (GraphCond.via 0 W_3_2 ![[0], [1], [2], [3]] (C_3_2.pruned D_3_2)))) D_3

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.via 0 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.or (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2))
    (GraphCond.via 0 W_3 ![[0], [1], [2], [3, 4]] H_3)))) D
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

private lemma anc_self (G : Graph ι) (X : Finset ι) : X ⊆ ancestors G X := by
  unfold ancestors
  induction Fintype.card ι with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (par_ext _ _)

private lemma anc_closed (G : Graph ι) (X : Finset ι) :
    ∀ i ∈ ancestors G X, G i ⊆ ancestors G X := by
  have growth (n : ℕ) : let S := (addParents G)^[n] X;
    addParents G S = S ∨ n ≤ S.card := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inl (congrArg (addParents G) h)
      by_cases he : addParents G ((addParents G)^[n] X) = (addParents G)^[n] X
      · exact Or.inl (congrArg (addParents G) he)
      exact Or.inr (Nat.lt_of_le_of_lt h (card_lt_card
        ⟨par_ext _ _, fun hsub => he (Subset.antisymm hsub (par_ext _ _))⟩))
  have fix : addParents G (ancestors G X) = ancestors G X := by
    rcases growth (Fintype.card ι) with h | h
    · exact h
    by_contra hn
    have lt := card_lt_card (show ancestors G X ⊂ addParents G (ancestors G X) from
      ⟨par_ext _ _, fun hs => hn (Subset.antisymm hs (par_ext _ _))⟩)
    exact (Nat.not_lt_of_ge (card_le_univ _)) (Nat.lt_of_le_of_lt h lt)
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
    (F.bindSets R).eval M.joint x = expr M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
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
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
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
  · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    have e := drop_A M dc hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) (hs 2 3 (by decide)) hd x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := drop_B M dc hG (hw 0) (hw 1) (hw 2) (hw 3)
      (hs 0 2 (by decide)) (hs 0 3 (by decide)) (hs 1 0 (by decide))
      (hs 1 2 (by decide)) (hs 1 3 (by decide)) hd x
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

end Bindings

private theorem criterion_sufficient : Formula.SetSufficient F C.sets := by
  intro dc n G hG R t y hr hc card M x
  change C.HoldsSets G R at hc
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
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

section ConditionalStep

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
  {T Y A B W : Finset ι}

-- W is the part split off from A. The intervention on the remaining A
-- preserves the joint law of W and T, and hence the law of T given W.
include dc hG in
private lemma treatment_given_split (htw : Disjoint T W) (hta : Disjoint T A)
    (hwa : Disjoint W A) (hwt : DSep G W T ∅)
    (hnw : Disjoint (ancestors G W) A) (hnt : Disjoint (ancestors G T) A)
    (z : ∀ j, V j) : pr M A T W z = pr M ∅ T ∅ z := by
  have hjoint : DSep (bar G A) (W ∪ T) A ∅ := by
    refine sep_root (union_subset_union (anc_self G W) (anc_self G T))
      (disjoint_union_left.mpr ⟨hnw, hnt⟩) ?_
    intro i hi j hj
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (anc_closed G W i hi hj)
    · exact mem_union_right _ (anc_closed G T i hi hj)
  have hw := sep_root (anc_self G W) hnw (anc_closed G W)
  have hpos : 0 < pr M A W ∅ z :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  apply mul_left_cancel₀ hpos.ne'
  have hT := obs_drop M dc hG htw (disjoint_empty_right _) (disjoint_empty_right _) hwt.symm z
  rw [union_empty] at hT
  have e := pr_chain M A W T ∅ z
  rw [union_empty, do_drop M dc hG hwa hw,
    do_drop M dc hG (disjoint_union_left.mpr ⟨hwa, hta⟩) hjoint] at e
  rw [do_drop M dc hG hwa hw, e, ← pr_chain M ∅ W T ∅, union_empty, hT]

-- Given W, exchange observing A for intervening on A, then delete the
-- intervention on T. Average over T under the intervention on A.
include dc hG in
private lemma split_average (hta : Disjoint T A) (htb : Disjoint T B)
    (htw : Disjoint T W) (hab : Disjoint A B) (haw : Disjoint A W) (hbw : Disjoint B W)
    (hwt : DSep G W T ∅)
    (hnw : Disjoint (ancestors G W) A) (hnt : Disjoint (ancestors G T) A)
    (hex : DSep (under (bar G T) A) B A (T ∪ W))
    (hdel : DSep (bar G (A ∪ T)) B T (A ∪ W))
    (hobs : DSep (under G A) B A (T ∪ W))
    (z : ∀ j, V j) : pr M T B (A ∪ W) z = avg M T (A ∪ W) B z := by
  have hbar : bar (bar G A) T = bar G (A ∪ T) := by
    funext i
    by_cases hi : i ∈ T <;> simp [bar, hi]
  have hsub : (bar G A).Sub G := by
    intro i
    by_cases hi : i ∈ A <;> simp [bar, hi]
  have hdiff : T \ ancestors (bar G A) W = T :=
    sdiff_eq_self_of_disjoint
      (Finset.disjoint_of_subset_right (anc_sub hsub Subset.rfl) (anc_disjoint hwt).symm)
  have e1 : pr M T B (A ∪ W) z = pr M (T ∪ A) B W z :=
    dc.rule2 G hG M T B A W z z (fun _ _ => rfl) htb hta htw hab.symm hbw haw hex
  have e2 : pr M (A ∪ T) B W z = pr M A B W z :=
    dc.rule3 G hG M A B T W z z (fun _ _ => rfl) hab hta.symm haw htb.symm hbw htw
      (by rw [hdiff, hbar]; exact hdel)
  rw [e1, union_comm T A, e2, pr_total M hta htb htw]
  unfold avg
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [treatment_given_split M dc hG htw hta haw.symm hwt hnw hnt,
    ← obs_do M dc hG hab.symm (disjoint_union_right.mpr ⟨htb.symm, hbw⟩)
      (disjoint_union_right.mpr ⟨hta.symm, haw⟩) hobs,
    union_left_comm A T W, mul_comm]

-- Factor the law of A,W,B under do(T) and use Rule 2 for the outcome.
include dc hG in
private lemma split_effect (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (htw : Disjoint T W)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hyw : Disjoint Y W)
    (hab : Disjoint A B) (haw : Disjoint A W) (hbw : Disjoint B W)
    (hwt : DSep G W T ∅)
    (hnw : Disjoint (ancestors G W) A) (hnt : Disjoint (ancestors G T) A)
    (ha : DSep (under G T) A T W)
    (hex : DSep (under (bar G T) A) B A (T ∪ W))
    (hdel : DSep (bar G (A ∪ T)) B T (A ∪ W))
    (hobs : DSep (under G A) B A (T ∪ W))
    (hy : DSep (under G T) Y T (A ∪ (B ∪ W)))
    (x : ∀ j, V j) : expr M T Y (A ∪ W) B x = pr M T Y ∅ x := by
  have ht := disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hta, htw⟩, htb⟩
  have hy' := disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hya, hyw⟩, hyb⟩
  rw [union_comm B W, ← union_assoc] at hy
  rw [pr_total M ht.symm hy'.symm (disjoint_empty_right _)]
  unfold expr
  refine Finset.sum_congr rfl fun z _ => ?_
  have eW : pr M ∅ W T z = pr M T W ∅ z := by
    have hsub : (under G T).Sub G := fun _ => sdiff_subset
    simpa only [union_empty] using obs_do M dc hG htw.symm
      (disjoint_empty_right _) (disjoint_empty_right _) (sep_sub hsub hwt) z
  have eA : pr M T (A ∪ W) ∅ z = pr M ∅ (A ∪ W) T z := by
    rw [union_comm A W, ← pr_chain M T W A ∅, union_empty,
      ← pr_chain M ∅ W A T, union_comm W T, eW, obs_do M dc hG hta.symm haw htw ha]
  rw [union_empty, ← pr_chain M T (A ∪ W) B ∅, union_empty, eA,
    split_average M dc hG hta htb htw hab haw hbw hwt hnw hnt hex hdel hobs,
    obs_do M dc hG hty.symm hy' ht hy]
  ring

end ConditionalStep

private theorem via_effect : Formula.SetSufficient F
    (GraphCond.via 0 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1)) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨S, hs, hw, _⟩ := hc
  change S ⊆ R 2 at hs
  have sub : R 2 \ S ⊆ R 2 := sdiff_subset
  have hta := hr.disjoint 0 2 (by decide)
  have hya := hr.disjoint 1 2 (by decide)
  have hba := hr.disjoint 3 2 (by decide)
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  obtain ⟨hwt, ⟨hnw, hnt⟩, ha, hex, hdel, hobs, hy⟩ := hw
  have e := split_effect M (dc n card) hG (hr.disjoint 0 1 (by decide))
    (Finset.disjoint_of_subset_right sub hta) (hr.disjoint 0 3 (by decide))
    (Finset.disjoint_of_subset_right hs hta)
    (Finset.disjoint_of_subset_right sub hya) (hr.disjoint 1 3 (by decide))
    (Finset.disjoint_of_subset_right hs hya)
    (Finset.disjoint_of_subset_left sub hba.symm) disjoint_sdiff.symm
    (Finset.disjoint_of_subset_right hs hba) hwt
    (disjoint_left.mpr fun i hi hi' => hnw ⟨i, hi', hi⟩)
    (disjoint_left.mpr fun i hi hi' => hnt ⟨i, hi', hi⟩)
    ha hex hdel hobs hy x
  rw [union_comm (R 2 \ S) S, union_sdiff_of_subset hs] at e
  rw [eval_expr, M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
  exact e

-- Adapt the parent extension and treatment averaging argument of Shape17.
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

private theorem anc_parent (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S := anc_closed G S i hi hj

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

-- Contract X ⟂ Z and X ⟂ Y | Z in the same graph. In the larger
-- ancestral graph, the region reachable from X while avoiding Z stays
-- inside the smaller ancestral graph, up to and including its boundary.
private lemma sep_contract (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (hz : DSep G X Z ∅) (hy : DSep G X Y Z) : DSep G X (Y ∪ Z) ∅ := by
  let D := ancestors G (X ∪ Y ∪ Z)
  let E := ancestors G (X ∪ Z ∪ ∅)
  let R := reach G D Z X
  let Q := reach G E ∅ X
  have zE (k : ι) (hk : k ∈ Z) : k ∈ E :=
    anc_self _ _ (mem_union_left _ (mem_union_right _ hk))
  have farZ (k : ι) (hk : k ∈ Z) (hq : k ∈ Q) : False :=
    disjoint_left.mp hz.1 hq (mem_sdiff.mpr ⟨hk, notMem_empty _⟩)
  have farY (k : ι) (hk : k ∈ Y) (hr : k ∈ R) : False :=
    disjoint_left.mp hy.1 hr (mem_sdiff.mpr ⟨hk, disjoint_left.mp hyz hk⟩)
  have keep : ∀ k ∈ D, k ∈ D ∧ (k ∈ R → k ∈ E) := by
    apply anc_ind
    · intro k hk
      refine ⟨anc_self _ _ hk, fun hr => ?_⟩
      rcases mem_union.mp hk with hk | hk
      · rcases mem_union.mp hk with hk | hk
        · exact anc_self _ _ (mem_union_left _ (mem_union_left _ hk))
        · exact (farY _ hk hr).elim
      · exact zE _ hk
    · rintro k ⟨hk, ih⟩ j hj
      have hjD := anc_parent hk hj
      refine ⟨hjD, fun hr => ?_⟩
      have hkE : k ∈ E := by
        by_cases h : k ∈ Z
        · exact zE _ h
        exact ih (reach_step hr h ⟨hjD, hk, Or.inr (Or.inl hj)⟩)
      exact anc_parent hkE hj
  apply cut_sep (fun i => i ∈ R ∧ i ∈ Q)
  · intro k hk
    exact ⟨reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hk, disjoint_left.mp hxz hk⟩),
      reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hk, notMem_empty _⟩)⟩
  · rintro k hk ⟨hr, hq⟩
    exact (mem_union.mp hk).elim (fun h => farY k h hr) (fun h => farZ k h hq)
  · rintro i ⟨hr, hq⟩ j _ ha
    rw [union_empty, ← union_assoc] at ha
    have hiE := (keep i ha.1).2 hr
    have child (k : ι) (hk : k ∈ D) (hik : i ∈ G k) : k ∈ E := by
      by_cases h : k ∈ Z
      · exact zE _ h
      exact (keep k hk).2 (reach_step hr h ⟨ha.1, hk, Or.inr (Or.inl hik)⟩)
    have he : moralAdj G E i j := by
      rcases ha.2.2 with h | h | ⟨k, hk, hi, hj⟩
      · exact ⟨hiE, anc_parent hiE h, Or.inl h⟩
      · exact ⟨hiE, child _ ha.2.1 h, Or.inr (Or.inl h)⟩
      · have hkE := child _ hk hi
        exact ⟨hiE, anc_parent hkE hj, Or.inr (Or.inr ⟨k, hkE, hi, hj⟩)⟩
    have hjQ := reach_step hq (notMem_empty _) he
    exact ⟨reach_step hr (fun h => farZ _ h hjQ) ha, hjQ⟩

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
      · exact Or.inl (anc_self _ _ (by simp [hi]))
      · exact Or.inr (sub hi)
      · exact Or.inl (anc_self _ _ (by simp [hi]))
      · exact Or.inl (anc_self _ _ (by simp [hi]))
    · rintro i (hi|hi) j hj
      · exact Or.inl (anc_parent hi hj)
      · exact Or.inr (closed _ hi _ hj)
  apply cut_sep (fun i => i ∈ D ∧ i ∈ R)
  · intro i hi
    exact ⟨anc_self _ _ (mem_union_left _ (mem_union_left _ hi)),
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
    exact ⟨anc_self _ _ (by simp [hi]), fun h =>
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
    have htd : t ∈ D := anc_self _ _ (by simp)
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
      refine ⟨anc_self _ _ hi, fun hiB hit => ?_⟩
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

private theorem sum_off_one (t : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {t} x, f z = ∑ s : V t, f (Function.update x t s) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty t) x f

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

-- For an outcome set containing all parents we can sum the table weights directly.
private theorem avg_full (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htw : t ∉ W) (htz : t ∉ Z) (hwz : Disjoint W Z) (hw : G t ⊆ W)
    (hu : DSep (under G {t}) {t} Z ∅) (hb : DSep (bar G {t}) {t} W Z)
    (x : ∀ j, V j) :
    avg M {t} Z W x = pr M {t} W Z x := by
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
  simp only [avg, pr, Model.doJoint_empty, singleton_union, sum_off_one,
    mul_comm (cond M.joint W _ _) (cond M.joint {t} ∅ _),
    weighted_cond dc M hG htz hu hw, he, hc,
    Function.update_self]
  rw [← sum_mul, M.norm, one_mul]

-- Marginalize just the treatment parents outside the B block.
private theorem avg_do (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (hu : DSep (under G {t}) {t} Z ∅) (hb : DSep (bar G {t}) {t} Y Z)
    (x : ∀ j, V j) :
    avg M {t} Z Y x = pr M {t} Y Z x := by
  obtain ⟨hp, hs⟩ := parents_sep hG htz hyz hu hb
  have ht : t ∉ G t := by
    obtain ⟨r, hr⟩ := hG
    exact fun h => lt_irrefl _ (hr _ _ h)
  let L := G t \ Y
  have hlt : Disjoint L {t} := disjoint_singleton_right.mpr fun h => ht (mem_sdiff.mp h).1
  have hlz := Finset.disjoint_of_subset_left (sdiff_subset : L ⊆ G t) hp
  have hly : Disjoint L Y := sdiff_disjoint
  rw [← avg_marg M hlt hlz hly, ← pr_marg M hlt hly hlz,
    show L ∪ Y = G t ∪ Y from sdiff_union_self_eq_union]
  exact Finset.sum_congr rfl fun z _ => avg_full dc M hG (by simp [ht, hty]) htz
    (disjoint_union_left.mpr ⟨hp, hyz⟩) subset_union_left hu hs z

-- Z is the original A block, including the part split off in W_2.
private lemma average_effect (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    {B : Finset ι} (hty : Disjoint {t} Y) (htz : Disjoint {t} Z)
    (htb : Disjoint {t} B) (hyz : Disjoint Y Z) (hyb : Disjoint Y B) (hzb : Disjoint Z B)
    (hu : DSep (under G {t}) {t} Z ∅) (hb : DSep (bar G {t}) B {t} Z)
    (hy : DSep (under G {t}) Y {t} (Z ∪ B))
    (x : ∀ j, V j) : expr M {t} Y Z B x = pr M {t} Y ∅ x := by
  have ht := disjoint_union_right.mpr ⟨htz, htb⟩
  have hy' := disjoint_union_right.mpr ⟨hyz, hyb⟩
  rw [pr_total M ht.symm hy'.symm (disjoint_empty_right _)]
  unfold expr
  refine Finset.sum_congr rfl fun z _ => ?_
  have hz : pr M ∅ Z {t} z = pr M {t} Z ∅ z := by
    simpa only [union_empty] using obs_do M dc hG htz.symm
      (disjoint_empty_right _) (disjoint_empty_right _) hu.symm z
  rw [union_empty, ← pr_chain M {t} Z B ∅, union_empty, hz,
    avg_do dc M hG (disjoint_singleton_left.mp htb) (disjoint_singleton_left.mp htz)
      hzb.symm hu hb.symm, obs_do M dc hG hty.symm hy' ht hy]
  ring

end Probabilities

private theorem via_average : Formula.SetSufficient F
    (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨S, hs, hw, _⟩ := hc
  change S ⊆ R 2 at hs
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  change DSep G S (R 0) ∅ ∧ DSep (under G (R 0)) (R 2 \ S) (R 0) S ∧
    DSep (bar G (R 0)) (R 3) (R 0) ((R 2 \ S) ∪ S) ∧
    DSep (under G (R 0)) (R 1) (R 0) ((R 2 \ S) ∪ (R 3 ∪ S)) at hw
  obtain ⟨hsT, ha, hb, hy⟩ := hw
  have htS := Finset.disjoint_of_subset_right hs (hr.disjoint 0 2 (by decide))
  have sub : (under G (R 0)).Sub G := fun _ => sdiff_subset
  have hu := sep_contract htS disjoint_sdiff.symm (sep_sub sub hsT.symm) ha.symm
  rw [union_comm (R 3) S, ← union_assoc] at hy
  rw [union_comm (R 2 \ S) S, union_sdiff_of_subset hs] at hu hb hy
  rw [eval_expr, M.effect_eq_cond hG, ← hr.outcome]
  have ht := hr.disjoint 0
  rw [hr.treatment] at hu hb hy ht ⊢
  exact average_effect (dc n card) M hG (ht 1 (by decide)) (ht 2 (by decide)) (ht 3 (by decide))
    (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide)) (hr.disjoint 2 3 (by decide))
    hu hb hy x

-- The same removal rules and basic criterion occur at both levels of H.
private theorem pruned_or {c : GraphCond 4} (h : Formula.SetSufficient F c) :
    Formula.SetSufficient F (GraphCond.Pruned (GraphCond.or C.sets c) D) := by
  intro dc n G hG R t y hr hc card M x
  induction hc with
  | base R hc =>
    rcases hc with hC | hc
    · exact criterion_sufficient dc n G hG R t y hr hC card M x
    · exact h dc n G hG R t y hr hc card M x
  | step R i v hv hd _ ih =>
    rw [remove_eval M (dc n card) hG hr hv hd x]
    exact ih (remove_binding hr i v)

private theorem second_sufficient : Formula.SetSufficient F H_3 :=
  by
    apply pruned_or
    intro dc n G hG R t y hr hc
    rcases hc with h | h
    · exact via_effect dc n G hG R t y hr h
    · exact via_average dc n G hG R t y hr h

section Regroup

variable {n : ℕ} {R R' : Fin 4 → Finset (Fin n)} {t y : Fin n} {S : Finset (Fin n)}

private lemma moved_binding (hr : Binding R t y) (hs : S ⊆ R 2)
    (h0 : R' 0 = R 0) (h1 : R' 1 = R 1)
    (h2 : R' 2 = R 2 \ S) (h3 : R' 3 = R 3 ∪ S) :
    Binding R' t y := by
  have sub (i : Fin 4) (hi : i ≠ 3) : R' i ⊆ R i := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · rw [h0]
    · rw [h1]
    · rw [h2]
      exact sdiff_subset
  have last (i : Fin 4) (hi : i ≠ 3) : Disjoint (R' i) (R' 3) := by
    rw [h3]
    refine disjoint_union_right.mpr
      ⟨Finset.disjoint_of_subset_left (sub i hi) (hr.disjoint i 3 hi), ?_⟩
    by_cases he : i = 2
    · rw [he, h2]
      exact disjoint_sdiff.symm
    exact Finset.disjoint_of_subset_left (sub i hi)
      (Finset.disjoint_of_subset_right hs (hr.disjoint i 2 he))
  refine ⟨h0.trans hr.treatment, h1.trans hr.outcome, ?_⟩
  intro i j hij
  by_cases hi : i = 3
  · subst i
    exact (last j hij.symm).symm
  by_cases hj : j = 3
  · subst j
    exact last i hi
  exact Finset.disjoint_of_subset_left (sub i hi)
    (Finset.disjoint_of_subset_right (sub j hj) (hr.disjoint i j hij))

end Regroup

private theorem via_move : Formula.SetSufficient F
    (GraphCond.via 0 W_3 ![[0], [1], [2], [3, 4]] H_3) := by
  intro dc n G hG R t y hr hc card M x
  obtain ⟨S, hs, hw, hc⟩ := hc
  change S ⊆ R 2 at hs
  let Q := isolateSet R 0 S
  let R' : Fin 4 → Finset (Fin n) := regroup ![[0], [1], [2], [3, 4]] Q
  have single (i : Fin 5) : roleUnion Q [i] = Q i := by
    simp only [roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty]
  have h0 : R' 0 = R 0 := single 0
  have h1 : R' 1 = R 1 := single 1
  have h2 : R' 2 = R 2 \ S := single 2
  have h3 : R' 3 = R 3 ∪ S := by
    change roleUnion Q [3, 4] = Q 3 ∪ Q 4
    simp only [roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
      biUnion_empty, union_empty]
  have hr' := moved_binding hr hs h0 h1 h2 h3
  have e := second_sufficient dc n G hG R' t y hr' hc card M x
  simp only [W_3, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  change DSep G S (R 0) (R 2 \ S) at hw
  have hta := hr.disjoint 0 2 (by decide)
  have m := move_to_B M (dc n card) hG (Y := R 1) (B := R 3)
    (Finset.disjoint_of_subset_left hs hta.symm) disjoint_sdiff
    (Finset.disjoint_of_subset_right sdiff_subset hta) hw.symm x
  rw [union_sdiff_of_subset hs, union_comm S (R 3)] at m
  rw [eval_expr, h0, h1, h2, h3] at e
  rw [eval_expr, m, e]

theorem sufficient : Formula.SetSufficient F H := by
  apply pruned_or
  intro dc n G hG R t y hr hc
  rcases hc with h | h | h
  · exact via_effect dc n G hG R t y hr h
  · exact via_average dc n G hG R t y hr h
  · exact via_move dc n G hG R t y hr h

end IdTheory.Discovered.Shape24

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape24.F IdTheory.Discovered.Shape24.H :=
  IdTheory.Discovered.Shape24.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape24.F IdTheory.Discovered.Shape24.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape24.sufficient

#print axioms IdTheory.Discovered.Shape24.sufficient
