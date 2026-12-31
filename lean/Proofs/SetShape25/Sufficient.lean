import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart

namespace IdTheory.Discovered.Shape25

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: (¬(B ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {} in G[under T])). -/
def C : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 3 3)) (.dsep ⟨[], [0]⟩ [0] [1] []))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); from B: (({Y} ⊥ {C} | {B, T} in G) ∨ (for some part D of A: (({C} ⊥ {A, T} | {B, D} in G) ∧ ({D} ⊥ {A} | {B, T} in G)) and B can be emptied one variable E at a time by (({E} ⊥ {T} | {A, B, D} in G) ∨ ({E} ⊥ {D} | {A, B, T} in G)))). -/
def D : Fin 2 → GraphCond 5 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [3] [4] [0, 2]) : Crit 5))
    (Crit.sets ((.dsep ⟨[], []⟩ [0] [4] [2]) : Crit 5))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [1] [4] [3, 0]) : Crit 5))
    (GraphCond.someEmptied 0 (.and (.dsep ⟨[], []⟩ [4] [2, 0] [3, 5]) (.dsep ⟨[], []⟩ [5] [2] [3, 0])) 1 (.or (.dsep ⟨[], []⟩ [6] [0] [2, 3, 5]) (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0]))))]

/-- A step to P(y | b, do(t)) averaged with the weights of the formula: ({T} ⊥ {Y} | {B} in G[under T]). -/
def W_1 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [3])

/-- Its criterion: (¬(B ∈ An(B) in G) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G)))). -/
def C_1 : Crit 4 := (.or (.not (.anc ⟨[], []⟩ 3 3)) (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0]))))

/-- Its removals: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {B, T} in G[bar T]) ∨ (for some part D of A: (({C} ⊥ {A, T} | {B, D} in G) ∧ ({D} ⊥ {A} | {B, T} in G) ∧ ({C} ⊥ {T} | {B, D} in G[under T]) ∧ ({D} ⊥ {T} | {B} in G[under T])) and B can be emptied one variable E at a time by (({E} ⊥ {T} | {A, B, D} in G) ∨ ({E} ⊥ {D} | {A, B, T} in G)))). -/
def D_1 : Fin 2 → GraphCond 5 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[], []⟩ [3] [4] [0, 2]) : Crit 5))
    (Crit.sets ((.dsep ⟨[], []⟩ [0] [4] [2]) : Crit 5))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[0], []⟩ [1] [4] [3, 0]) : Crit 5))
    (GraphCond.someEmptied 0 (.and (.dsep ⟨[], []⟩ [4] [2, 0] [3, 5]) (.and (.dsep ⟨[], []⟩ [5] [2] [3, 0]) (.and (.dsep ⟨[], [0]⟩ [4] [0] [3, 5]) (.dsep ⟨[], [0]⟩ [5] [0] [3])))) 1 (.or (.dsep ⟨[], []⟩ [6] [0] [2, 3, 5]) (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0]))))]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ (¬(A ∈ An(C) in G) ∧ ¬(A ∈ An(T) in G)) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({B} ⊥ {T} | {A, C} in G[bar A,T]) ∧ ({B} ⊥ {A} | {T, C} in G[under A])). -/
def W_1_1 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 2 4)) (.not (.anc ⟨[], []⟩ 2 0))) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [3] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [3] [0] [2, 4]) (.dsep ⟨[], [2]⟩ [3] [2] [0, 4]))))))

/-- Its criterion: true. -/
def C_1_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (({C} ⊥ {T} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({B} ⊥ {T} | {A, C} in G[bar T])). -/
def W_1_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [4] [0] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.dsep ⟨[0], []⟩ [3] [0] [2, 4])))

/-- Its criterion: true. -/
def C_1_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.PrunedBy
  (GraphCond.or C_1.sets
    (GraphCond.or (GraphCond.via 0 W_1_1 ![[0], [1], [2], [3]] (C_1_1.pruned D_1_1))
    (GraphCond.via 0 W_1_2 ![[0], [1], [2], [3]] (C_1_2.pruned D_1_2)))) D_1

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.PrunedBy
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)) D
-- Ancestor and probability lemmas from the earlier set proof.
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
  (M : Model G V) {X S K W T Y A B E : Finset ι}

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

private lemma ci_join (h : CI M S X (W ∪ K)) (h' : CI M S W K) :
    CI M S (X ∪ W) K := by
  intro z
  rw [union_assoc, h z, h' z]

-- X is the intervention in the outcome factor and K is the fixed
-- part of its conditioning set.  The weights are always observational.
private def value (X T Y A B K : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, pr M ∅ A T z * (pr M X Y (B ∪ K) z * avg M T A B z)

private lemma eval_value (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x =
      value M ∅ (R 0) (R 1) (R 2) (R 3) (R 0) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, value, avg, pr,
    Model.doJoint_empty, off, union_comm (R 3) (R 0)]

private lemma ignore_B (het : Disjoint E T) (hey : Disjoint E Y)
    (hea : Disjoint E A) (heb : Disjoint E B) (hek : Disjoint E K)
    (hex : Disjoint E X) (h : ∀ z, pr M X Y (E ∪ (B ∪ K)) z = pr M X Y (B ∪ K) z) (x : ∀ j, V j) :
    value M X T Y A (E ∪ B) K x = value M X T Y A B K x := by
  unfold value
  rw [union_left_comm A E B, union_comm E (A ∪ B),
    sum_off_union (disjoint_union_right.mpr ⟨hea,heb⟩).symm]
  refine sum_congr rfl fun q _ => ?_
  rw [← avg_marg M het hea heb q, mul_sum, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [union_assoc E B K, h z, pr_const M hex hey (disjoint_union_right.mpr ⟨heb,hek⟩) hz,
    pr_const M (disjoint_empty_right _) hea het hz]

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


-- Either B ignores S, or S has the same distribution at both
-- treatment values and may be marginalized inside the average.
include dc hG in
private lemma remove_A (hst : Disjoint S T) (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hat : Disjoint A T) (hsx : Disjoint S X) (hsk : Disjoint S K)
    (h : CI M B S (T ∪ A) ∨ DSep G T S A) (x : ∀ i, V i) :
    value M X T Y (S ∪ A) B K x = value M X T Y A B K x := by
  have hw := disjoint_union_right.mpr ⟨hst,hsa⟩
  have hk := disjoint_union_right.mpr ⟨hsb,hsk⟩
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
      pr_const M hsx hsy hk hz]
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
      pr_const M hsx hsy hk hz]
    ring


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
private lemma bound_weight (hr : Binding R t y) {S : Finset (Fin n)} (hs : S ⊆ R 2)
    (hw :
      (DSep G S (R 0) ∅ ∧
        ((¬ ∃ i ∈ R 2 \ S, i ∈ ancestors G S) ∧
         (¬ ∃ i ∈ R 2 \ S, i ∈ ancestors G (R 0))) ∧
        DSep (under G (R 0)) (R 2 \ S) (R 0) S ∧
        DSep (under (bar G (R 0)) (R 2 \ S)) (R 3) (R 2 \ S) (R 0 ∪ S) ∧
        DSep (bar G ((R 2 \ S) ∪ R 0)) (R 3) (R 0) ((R 2 \ S) ∪ S) ∧
        DSep (under G (R 2 \ S)) (R 3) (R 2 \ S) (R 0 ∪ S)) ∨
      (DSep G S (R 0) ∅ ∧ DSep (under G (R 0)) (R 2 \ S) (R 0) S ∧
        DSep (bar G (R 0)) (R 3) (R 0) ((R 2 \ S) ∪ S))) :
    ∀ z, pr M (R 0) (R 2 ∪ R 3) ∅ z =
      pr M ∅ (R 2) (R 0) z * avg M (R 0) (R 2) (R 3) z := by
  have d := (split_bind (i := 0) hr hs).disjoint
  rcases hw with ⟨hst,hna,hat,hba,hbt,hba'⟩ | ⟨hst,hat,hbt⟩
  · intro z
    have e := split_weight M dc hG (T := R 0) (A := R 2 \ S) (B := R 3) (S := S)
      (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide))
      hst (disjoint_left.mpr fun i hi he => hna.1 ⟨i,hi,he⟩)
      (disjoint_left.mpr fun i hi he => hna.2 ⟨i,hi,he⟩) hat hba hbt hba' z
    rwa [union_comm (R 2 \ S) S, union_sdiff_of_subset hs] at e
  · intro z
    have e := split_ancestor_weight M dc hG (A := R 2 \ S) (B := R 3) (S := S)
      hr.treatment (d 0 2 (by decide)) (d 0 3 (by decide)) (d 0 4 (by decide))
      (d 2 3 (by decide)) (d 2 4 (by decide)) (d 3 4 (by decide)) hst hat hbt z
    rwa [union_comm (R 2 \ S) S, union_sdiff_of_subset hs] at e

end EffectSteps

section Balance
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S K T Y A B E : Finset ι}
  (dc : DoCalculus ι V) (hG : Acyclic G)

-- Keep the remaining A in the conditioning set until all of B has
-- been restored. For fixed values of T and its copy, the weight as a
-- function of S is proportional to the observational law of S given A,B,T.
private def Balanced (T A S B : Finset ι) : Prop :=
  ∀ x q : ∀ i, V i, ∃ r : ℝ, ∀ z ∈ off S x,
    pr M ∅ (S ∪ A) T z * pr M ∅ B (T ∪ (S ∪ A)) (resetT T z q) =
      pr M ∅ S (A ∪ (B ∪ T)) z * r

private lemma balance_empty (hsa : Disjoint S A) (hst : Disjoint S T) :
    Balanced M T A S ∅ := by
  intro x q
  refine ⟨pr M ∅ A T x, fun z hz => ?_⟩
  rw [pr_empty, mul_one, empty_union, union_comm S A, ← pr_chain M ∅ A S,
    pr_const M (disjoint_empty_right _) hsa hst hz, mul_comm]

include dc hG in
private lemma balance_step (het : Disjoint E T) (hea : Disjoint E A)
    (hes : Disjoint E S) (heb : Disjoint E B)
    (hst : Disjoint S T) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hat : Disjoint A T) (hbt : Disjoint B T)
    (h : Balanced M T A S B)
    (he : DSep G E T (A ∪ (B ∪ S)) ∨ DSep G E S (A ∪ (B ∪ T))) :
    Balanced M T A S (E ∪ B) := by
  intro x q
  obtain ⟨r, hr⟩ := h x q
  have hs := disjoint_union_right.mpr ⟨hsa,disjoint_union_right.mpr ⟨hsb,hst⟩⟩
  have hk : A ∪ ((E ∪ B) ∪ T) = E ∪ (A ∪ (B ∪ T)) := by ac_rfl
  rcases he with he | he
  · -- E ignores the treatment copy. Bayes' rule updates the law of S.
    refine ⟨pr M ∅ E (A ∪ (B ∪ T)) x * r, fun z hz => ?_⟩
    have e : pr M ∅ E (B ∪ (T ∪ (S ∪ A))) (resetT T z q) =
        pr M ∅ E (S ∪ (A ∪ (B ∪ T))) z := by
      rw [show B ∪ (T ∪ (S ∪ A)) = T ∪ (A ∪ (B ∪ S)) by ac_rfl,
        show S ∪ (A ∪ (B ∪ T)) = T ∪ (A ∪ (B ∪ S)) by ac_rfl]
      exact stable M dc hG het
        (disjoint_union_right.mpr ⟨hea, disjoint_union_right.mpr ⟨heb,hes⟩⟩)
        (disjoint_union_right.mpr ⟨hat.symm, disjoint_union_right.mpr ⟨hbt.symm,hst.symm⟩⟩)
        he.symm (reset_mem T z q)
    rw [hk, union_comm E B, ← pr_chain M ∅ B E, e, ← mul_assoc, hr z hz,
      mul_right_comm, bayes, pr_const M (disjoint_empty_right _) hes.symm hs hz]
    ring
  · -- E ignores S, so only the proportionality constant changes.
    have e : CI M E S (A ∪ (B ∪ T)) := obs_drop M dc hG hes
      (disjoint_union_right.mpr ⟨hea, disjoint_union_right.mpr ⟨heb,het⟩⟩) hs he
    refine ⟨r * pr M ∅ E (A ∪ (B ∪ T)) (resetT T x q), fun z hz => ?_⟩
    rw [hk, union_comm E B, ← pr_chain M ∅ B E,
      show B ∪ (T ∪ (S ∪ A)) = S ∪ (A ∪ (B ∪ T)) by ac_rfl,
      e _, ci_sym M e z, pr_const M (disjoint_empty_right _) hes.symm hs (reset_off hz T q),
      ← mul_assoc, hr z hz, mul_assoc]

-- Sum the proportionality constants over the treatment copy and use
-- the final independence of S and A to drop A from the conditional.
private lemma balanced_avg (h : Balanced M T A S B) (ha : CI M S A (B ∪ T))
    (x : ∀ i, V i) :
    ∃ r : ℝ, ∀ z ∈ off S x, pr M ∅ (S ∪ A) T z * avg M T (S ∪ A) B z =
      pr M ∅ S (B ∪ T) z * r := by
  let f (q : ∀ i, V i) := Classical.choose (h x q)
  refine ⟨∑ q ∈ off T x, f q * pr M ∅ T ∅ q, fun z hz => ?_⟩
  rw [avg_reset M T (S ∪ A) B z x, mul_sum, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_assoc, Classical.choose_spec (h x q) z hz, ha z, mul_assoc]

-- Marginalize S from the joint law of S and E, then average Y over E.
private lemma total_pair (hsx : Disjoint S X) (hsy : Disjoint S Y)
    (hsk : Disjoint S K) (hes : Disjoint E S) (hex : Disjoint E X)
    (hey : Disjoint E Y) (hek : Disjoint E K) (x : ∀ i, V i) :
    (∑ z ∈ off (S ∪ E) x, pr M X S K z * pr M X E (S ∪ K) z *
      pr M X Y (E ∪ K) z) = pr M X Y K x := by
  simp only [pr_chain]
  rw [union_comm S E, sum_off_union hes, pr_total M hex hey hek x]
  refine sum_congr rfl fun q _ => ?_
  rw [← pr_marg M hsx hes.symm hsk q, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [union_comm E S, pr_const M hsx hsy (disjoint_union_right.mpr ⟨hes.symm,hsk⟩) hz]

-- Under the two displayed law equalities, S and E together have the
-- conditional distribution needed to integrate E out of the outcome.
private lemma integrate_pair (hsy : Disjoint S Y)
    (hsa : Disjoint S A) (hsb : Disjoint S B) (hsx : Disjoint S X) (hsk : Disjoint S K)
    (het : Disjoint E T) (hey : Disjoint E Y) (hea : Disjoint E A)
    (hes : Disjoint E S) (heb : Disjoint E B) (hex : Disjoint E X) (hek : Disjoint E K)
    (h : Balanced M T A S B) (ha : CI M S A (B ∪ T))
    (hs : ∀ z, pr M ∅ S (B ∪ T) z = pr M X S (B ∪ K) z)
    (he : ∀ z, avg M T (S ∪ A) (E ∪ B) z =
      pr M X E (S ∪ (B ∪ K)) z * avg M T (S ∪ A) B z)
    (x : ∀ i, V i) :
    value M X T Y (S ∪ A) (E ∪ B) K x = value M X T Y (S ∪ A) B K x := by
  have ds := disjoint_union_right.mpr ⟨hsa,hsb⟩
  have de := disjoint_union_right.mpr ⟨hea,heb⟩
  have dk := disjoint_union_right.mpr ⟨hsb,hsk⟩
  unfold value
  rw [show (S ∪ A) ∪ (E ∪ B) = (A ∪ B) ∪ (S ∪ E) by ac_rfl,
    show (S ∪ A) ∪ B = (A ∪ B) ∪ S by ac_rfl,
    sum_off_union (disjoint_union_right.mpr ⟨ds.symm,de.symm⟩), sum_off_union ds.symm]
  refine sum_congr rfl fun q _ => ?_
  obtain ⟨r,hr⟩ := balanced_avg M h ha q
  trans pr M X Y (B ∪ K) q * r
  · rw [← total_pair M hsx hsy dk hes hex hey (disjoint_union_right.mpr ⟨heb,hek⟩) q,
      sum_mul, sum_off_union hes.symm, sum_off_union hes.symm]
    refine sum_congr rfl fun u hu => sum_congr rfl fun z hz => ?_
    have dea := disjoint_union_right.mpr ⟨hes,hea⟩
    rw [he, union_assoc E B K, pr_const M (disjoint_empty_right _) dea het hz,
      avg_const M het dea heb hz, pr_const M hex hes (disjoint_union_right.mpr ⟨heb,hek⟩) hz,
      ← hs u, mul_right_comm _ _ r, mul_right_comm (pr M ∅ S _ u) _ r, ← hr u hu]
    ring
  · conv_lhs => rw [← one_mul (pr M X Y (B ∪ K) q), ← pr_norm M hsx dk q]
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [pr_const M hsx hsy dk hz, mul_left_comm (pr M ∅ (S ∪ A) T z),
      hr z hz, hs z]
    ring

end Balance

-- The two removal criteria use the same order condition on the rest of B.
private def orderRule : Crit 7 :=
  .or (.dsep ⟨[], []⟩ [6] [0] [2, 3, 5]) (.dsep ⟨[], []⟩ [6] [5] [2, 3, 0])

section Part
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {Q : Fin 6 → Finset (Fin n)}
include dc hG

private lemma balance_order (hq : Binding Q t y) (h : Emptied orderRule 1 n G Q) :
    Balanced M (Q 0) (Q 2) (Q 5) (Q 3) := by
  induction h with
  | done R h =>
    change R 3 = ∅ at h
    rw [h]
    exact balance_empty M (hq.disjoint 5 2 (by decide)) (hq.disjoint 5 0 (by decide))
  | step R v hv he _ ih =>
    simp only [orderRule, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at he
    have hw := removed_disj hq hv
    have hr := rem_bind hq hv
    have d := hr.disjoint
    have e := balance_step M dc hG (hw 0) (hw 2) (hw 5) (hw 3)
      (d 5 0 (by decide)) (d 5 2 (by decide)) (d 5 3 (by decide))
      (d 2 0 (by decide)) (d 3 0 (by decide)) (ih hr) he
    have hu := restore hv
    change {v} ∪ remove R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

-- In Q the variable being removed is role 4, and role 5 is the part of A
-- used to integrate it. The two extra exchanges are needed only under do(T).
private lemma part_value (hq : Binding Q t y) (ho : Emptied orderRule 1 n G Q)
    (hc : DSep G (Q 4) (Q 2 ∪ Q 0) (Q 3 ∪ Q 5))
    (hd : DSep G (Q 5) (Q 2) (Q 3 ∪ Q 0))
    {X K : Finset (Fin n)}
    (mode : (X = ∅ ∧ K = Q 0) ∨
      (X = Q 0 ∧ K = ∅ ∧ DSep (under G (Q 0)) (Q 4) (Q 0) (Q 3 ∪ Q 5) ∧
        DSep (under G (Q 0)) (Q 5) (Q 0) (Q 3)))
    (x : ∀ i, V i) :
    value M X (Q 0) (Q 1) (Q 5 ∪ Q 2) (Q 4 ∪ Q 3) K x =
    value M X (Q 0) (Q 1) (Q 5 ∪ Q 2) (Q 3) K x := by
  have d := hq.disjoint
  have d40 := d 4 0 (by decide)
  have d50 := d 5 0 (by decide)
  have d435 := disjoint_union_right.mpr ⟨d 4 3 (by decide),d 4 5 (by decide)⟩
  have d235 := disjoint_union_right.mpr ⟨d 2 3 (by decide),d 2 5 (by decide)⟩
  have d035 := disjoint_union_right.mpr ⟨d 0 3 (by decide),d 0 5 (by decide)⟩
  have ec : CI M (Q 4) (Q 2 ∪ Q 0) (Q 3 ∪ Q 5) := obs_drop M dc hG
    (disjoint_union_right.mpr ⟨d 4 2 (by decide),d40⟩) d435
    (disjoint_union_left.mpr ⟨d235,d035⟩) hc
  have ed : CI M (Q 5) (Q 2) (Q 3 ∪ Q 0) := obs_drop M dc hG (d 5 2 (by decide))
    (disjoint_union_right.mpr ⟨d 5 3 (by decide),d50⟩)
    (disjoint_union_right.mpr ⟨d 2 3 (by decide),d 2 0 (by decide)⟩) hd
  have es := ci_reduce M ec (d 2 4 (by decide)) (d 2 0 (by decide)) d235
  have disj (i) (hi : Disjoint (Q i) (Q 0)) : Disjoint (Q i) X ∧ Disjoint (Q i) K := by
    rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl,_⟩ <;> simp [hi]
  have ex (z : ∀ i, V i) :
      pr M X (Q 4) (Q 5 ∪ (Q 3 ∪ K)) z = pr M ∅ (Q 4) (Q 3 ∪ Q 5) z := by
    rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl,hc',_⟩
    · rw [show Q 5 ∪ (Q 3 ∪ Q 0) = Q 0 ∪ (Q 3 ∪ Q 5) by ac_rfl, es z]
    · rw [union_empty, union_comm (Q 5) (Q 3), ← obs_do M dc hG d40 d435 d035 hc', es z]
  refine integrate_pair M (d 5 1 (by decide)) (d 5 2 (by decide)) (d 5 3 (by decide))
    (disj 5 d50).1 (disj 5 d50).2 d40 (d 4 1 (by decide)) (d 4 2 (by decide))
    (d 4 5 (by decide)) (d 4 3 (by decide)) (disj 4 d40).1 (disj 4 d40).2
    (balance_order M dc hG hq ho) ed ?_ ?_ x
  · intro z
    rcases mode with ⟨rfl,rfl⟩ | ⟨rfl,rfl,_,hd'⟩
    · rfl
    rw [union_empty, union_comm (Q 3) (Q 0)]
    exact obs_do M dc hG d50 (d 5 3 (by decide)) (d 0 3 (by decide)) hd' z
  · intro z
    rw [ex]
    unfold avg
    rw [mul_sum]
    refine sum_congr rfl fun q hq' => ?_
    rw [union_comm (Q 4) (Q 3), ← pr_chain M ∅ (Q 3) (Q 4),
      show Q 3 ∪ (Q 0 ∪ (Q 5 ∪ Q 2)) = (Q 2 ∪ Q 0) ∪ (Q 3 ∪ Q 5) by ac_rfl,
      ec q, pr_const M (disjoint_empty_right _) d40.symm d035 hq']
    ring

end Part

section Removals
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 4 → Finset (Fin n)} {Q : Fin 5 → Finset (Fin n)}
    {X K : Finset (Fin n)}
include dc hG

private lemma drop_B_value (hq : Binding Q t y)
    (hd : (X = ∅ ∧ K = Q 0 ∧ D 1 n G Q) ∨ (X = Q 0 ∧ K = ∅ ∧ D_1 1 n G Q))
    (x : ∀ j, V j) :
    value M X (Q 0) (Q 1) (Q 2) (Q 4 ∪ Q 3) K x =
    value M X (Q 0) (Q 1) (Q 2) (Q 3) K x := by
  have d := hq.disjoint
  have d40 := d 4 0 (by decide)
  have d41 := d 4 1 (by decide)
  have d42 := d 4 2 (by decide)
  have d43 := d 4 3 (by decide)
  have restoreA (S : Finset (Fin n)) (hs : S ⊆ Q 2) :
      isolateSet Q 0 S 5 ∪ isolateSet Q 0 S 2 = Q 2 := union_sdiff_of_subset hs
  rcases hd with ⟨rfl,rfl,h⟩ | ⟨rfl,rfl,h⟩
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or, Crit.sets,
      GraphCond.someEmptied, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at h
    rcases h with h | ⟨S,hs,⟨hc,hd⟩,ho⟩
    · exact ignore_B M d40 d41 d42 d43 d40 (disjoint_empty_right _)
        (obs_drop M dc hG d41.symm (disjoint_union_right.mpr ⟨d 1 3 (by decide),d 1 0 (by decide)⟩)
          (disjoint_union_right.mpr ⟨d43,d40⟩) h) x
    · have e := part_value M dc hG (split_bind (i := 0) hq hs) ho hc hd
        (X := ∅) (K := Q 0) (.inl ⟨rfl,rfl⟩) x
      rw [restoreA S hs] at e
      exact e
  · simp only [D_1, Matrix.cons_val_one, Matrix.cons_val_zero, GraphCond.or, Crit.sets,
      GraphCond.someEmptied, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at h
    rcases h with h | ⟨S,hs,⟨hc,hd,he,hs'⟩,ho⟩
    · refine ignore_B M d40 d41 d42 d43 (disjoint_empty_right _) d40 ?_ x
      intro z
      rw [union_empty]
      exact dc.rule1 G hG M (Q 0) (Q 1) (Q 4) (Q 3) z z (fun _ _ => rfl)
        (d 0 1 (by decide)) d40.symm (d 0 3 (by decide)) d41.symm (d 1 3 (by decide))
        d43 (by rwa [union_comm])
    · have e := part_value M dc hG (split_bind (i := 0) hq hs) ho hc hd
        (X := Q 0) (K := ∅) (.inr ⟨rfl,rfl,he,hs'⟩) x
      rw [restoreA S hs] at e
      exact e

private lemma remove_value (hr : Binding R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ)
    (hd : (X = ∅ ∧ K = R 0 ∧ D i n G (isolateRole R i v)) ∨
      (X = R 0 ∧ K = ∅ ∧ D_1 i n G (isolateRole R i v)))
    (x : ∀ j, V j) :
    value M X (R 0) (R 1) (R 2) (R 3) K x =
      value M X (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) K x := by
  have hu := restore hv
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · have hw := removed_disj hr hv
    have hs := (rem_bind hr hv).disjoint
    have hxk : Disjoint {v} X ∧ Disjoint {v} K := by
      have hv0 : Disjoint {v} (R 0) := hw 0
      rcases hd with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,_⟩
      · exact ⟨disjoint_empty_right _,hv0⟩
      · exact ⟨hv0,disjoint_empty_right _⟩
    have h := hd.imp (fun a => a.2.2) (fun a => a.2.2)
    simp only [D, D_1, Matrix.cons_val_zero, or_self, GraphCond.or, Crit.sets, Crit.HoldsSets, Mut.graphSets,
      roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at h
    have e := remove_A M dc hG (hw 0) (hw 1) (hw 2) (hw 3) (hs 2 0 (by decide))
      hxk.1 hxk.2 (h.imp (fun h' => obs_drop M dc hG (hw 3).symm
        (disjoint_union_right.mpr ⟨hs 3 0 (by decide), hs 3 2 (by decide)⟩)
        (disjoint_union_right.mpr ⟨hw 0,hw 2⟩) h') id) x
    change {v} ∪ remove R 0 v 2 = R 2 at hu
    rw [hu] at e
    exact e
  · have ht : isolateRole R 1 v 0 = R 0 := rfl
    rw [← ht] at hd
    have e := drop_B_value M dc hG (iso_bind hr hv) (X := X) (K := K) hd x
    change isolateRole R 1 v 4 ∪ isolateRole R 1 v 3 = R 3 at hu
    rw [hu] at e
    exact e

end Removals

section Identification
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X K T Y A B : Finset ι}
  (dc : DoCalculus ι V) (hG : Acyclic G)

private lemma no_B (h : ¬ ∃ i ∈ B, i ∈ ancestors G B) : B = ∅ := by
  exact eq_empty_iff_forall_notMem.mpr fun i hi => h ⟨i,hi,anc_self G B hi⟩

private lemma empty_value (hat : Disjoint A T) (hay : Disjoint A Y)
    (hax : Disjoint A X) (hak : Disjoint A K) (x : ∀ i, V i) :
    value M X T Y A ∅ K x = pr M X Y K x := by
  simp only [value, union_empty, empty_union, avg_empty, mul_one]
  conv_rhs => rw [← one_mul (pr M X Y K x), ← pr_norm M (disjoint_empty_right _) hat x]
  rw [sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [pr_const M hax hay hak hz]

-- Once the weights agree with the joint law under do(T), sum out
-- A and use total probability over B in the same interventional law.
private lemma weight_value (hat : Disjoint A T) (hay : Disjoint A Y)
    (hab : Disjoint A B) (hbt : Disjoint B T) (hby : Disjoint B Y)
    (hw : ∀ z, pr M T (A ∪ B) ∅ z = pr M ∅ A T z * avg M T A B z)
    (x : ∀ i, V i) : value M T T Y A B ∅ x = pr M T Y ∅ x := by
  unfold value
  rw [union_comm A B, sum_off_union hab.symm,
    pr_total M hbt hby (disjoint_empty_right _) x, union_empty]
  refine sum_congr rfl fun q _ => ?_
  rw [← pr_marg M hat hab (disjoint_empty_right _) q, sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [hw, pr_const M hat hay hab hz]
  ring

include dc hG in
private lemma simple_value (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hb : DSep (bar G T) T B ∅)
    (h : DSep G A T ∅ ∨ DSep G A B T) (x : ∀ i, V i) :
    value M T T Y A B ∅ x = pr M T Y ∅ x := by
  rcases h with ha | ha
  · have sub : (bar G (A ∪ T)).Sub (bar G T) := by
      intro i
      by_cases ht : i ∈ T <;> by_cases hx : i ∈ A <;> simp [bar,ht,hx]
    exact weight_value M hta.symm hya.symm hab htb.symm hyb.symm
      (independent_weight M dc hG hta htb ha.symm (sep_sub sub hb)) x
  · have hi : CI M B A (T ∪ ∅) := by
      rw [union_empty]
      exact obs_drop M dc hG hab.symm htb.symm hta.symm ha.symm
    have e := remove_A M dc hG hta.symm hya.symm (disjoint_empty_right _) hab
      (disjoint_empty_left _) hta.symm (disjoint_empty_right _) (.inl hi) x
    rw [union_empty] at e
    rw [e]
    refine weight_value M (disjoint_empty_left _) (disjoint_empty_left _)
      (disjoint_empty_left _) htb.symm hyb.symm ?_ x
    intro z
    rw [empty_union, pr_empty, one_mul, do_drop M dc hG htb.symm hb.symm,
      pr_total M (disjoint_empty_right T) htb (disjoint_empty_right _), avg, union_empty]
    exact sum_congr rfl fun _ _ => mul_comm _ _

include dc hG in
private lemma exchange_value (hty : Disjoint T Y) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (h : DSep (under G T) T Y B) (A : Finset ι) (x : ∀ i, V i) :
    value M ∅ T Y A B T x = value M T T Y A B ∅ x := by
  unfold value
  rw [union_empty, union_comm B T]
  refine sum_congr rfl fun z _ => ?_
  rw [obs_do M dc hG hty.symm hyb htb h.symm]

end Identification

section Outcome
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    {R : Fin 4 → Finset (Fin n)}
include dc hG

private lemma split_effect (hr : Binding R t y) {S : Finset (Fin n)} (hs : S ⊆ R 2)
    (hw : W_1_1.HoldsSets G (isolateSet R 0 S) ∨ W_1_2.HoldsSets G (isolateSet R 0 S))
    (x : ∀ i, V i) :
    value M (R 0) (R 0) (R 1) (R 2) (R 3) ∅ x = pr M (R 0) (R 1) ∅ x := by
  simp only [W_1_1, W_1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have d := hr.disjoint
  exact weight_value M (d 2 0 (by decide)) (d 2 1 (by decide)) (d 2 3 (by decide))
    (d 3 0 (by decide)) (d 3 1 (by decide)) (bound_weight M dc hG hr hs hw) x

-- The treatment in the outcome factor has already been exchanged.
-- No separation involving the original B is needed after pruning.
private lemma outcome_effect (hr : Binding R t y) (hc : H_1 n G R) (x : ∀ i, V i) :
    value M (R 0) (R 0) (R 1) (R 2) (R 3) ∅ x = M.effect t y x := by
  unfold H_1 at hc
  induction hc with
  | base R hc =>
    rw [M.effect_eq_cond hG, ← hr.treatment, ← hr.outcome]
    change _ = pr M (R 0) (R 1) ∅ x
    have d := hr.disjoint
    rcases hc with hc | ⟨S,hs,hw,_⟩ | ⟨S,hs,hw,_⟩
    · simp only [Crit.sets, C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
      rcases hc with h | ⟨hb,ha⟩
      · rw [no_B h]
        exact empty_value M (d 2 0 (by decide)) (d 2 1 (by decide)) (d 2 0 (by decide))
          (disjoint_empty_right _) x
      · exact simple_value M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
          (d 1 2 (by decide)) (d 1 3 (by decide)) (d 2 3 (by decide)) hb ha x
    · exact split_effect M dc hG hr hs (.inl hw) x
    · exact split_effect M dc hG hr hs (.inr hw) x
  | step R i v hv hd _ ih =>
    have hr' := rem_bind hr hv
    have ht := hr.treatment.trans hr'.treatment.symm
    rw [remove_value M dc hG hr hv (.inr ⟨rfl,rfl,hd⟩) x, ht]
    exact ih hr'

end Outcome

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  unfold H at hc
  induction hc with
  | base R hc =>
    rw [eval_value]
    have d := hr.disjoint
    rcases hc with hc | ⟨hw,hc⟩
    · simp only [Crit.sets, C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
      rw [no_B hc.1, empty_value M (d 2 0 (by decide)) (d 2 1 (by decide))
        (disjoint_empty_right _) (d 2 0 (by decide)), M.effect_eq_cond hG,
        ← hr.treatment, ← hr.outcome]
      simpa only [pr, union_empty] using obs_do M (dc n card) hG (d 1 0 (by decide))
        (disjoint_empty_right _) (disjoint_empty_right _) hc.2.symm x
    · simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty] at hw
      rw [regroup_same] at hc
      rw [exchange_value M (dc n card) hG (d 0 1 (by decide)) (d 0 3 (by decide))
        (d 1 3 (by decide)) hw]
      exact outcome_effect M (dc n card) hG hr hc x
  | step R i v hv hd _ ih =>
    have hr' := rem_bind hr hv
    have ht := hr.treatment.trans hr'.treatment.symm
    rw [eval_value, remove_value M (dc n card) hG hr hv (.inl ⟨rfl,rfl,hd⟩) x, ht,
      ← eval_value]
    exact ih hr'

end IdTheory.Discovered.Shape25

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape25.F IdTheory.Discovered.Shape25.H :=
  IdTheory.Discovered.Shape25.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape25.F IdTheory.Discovered.Shape25.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape25.sufficient

#print axioms IdTheory.Discovered.Shape25.sufficient
