import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape52

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t | a, b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((({Y} ⊥ {T} | {A} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {} in G)) ∧ (({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G))) ∨ (({T} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2])))) (.and (.dsep ⟨[], []⟩ [0] [2] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))

/-- When a variable `C` may be removed, from A: ((({T} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({Y} ⊥ {C} | {T, A} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({B} ⊥ {C} | {T, A} in G) ∧ ({T} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G) ∧ ({T, Y} ⊥ {C} | {A} in G)) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G) ∧ ({Y} ⊥ {C} | {T, A} in G))); from B: (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2])) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.and (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2]))) (.or (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 1] [4] [2]))) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2]))))))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [2, 3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): (({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G)). -/
def W_1 : Crit 4 := (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2]))

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- A step to the effect: (({T} ⊥ {C} | {} in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({T} ⊥ {Y} | {A, C} in G[bar T]) ∧ ({T} ⊥ {A, C} | {B} in G)). -/
def W_2 : Crit 5 := (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [0] [1] [2, 4]) (.dsep ⟨[], []⟩ [0] [2, 4] [3]))))

/-- Its criterion: true. -/
def C_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2]] (C_1.pruned D_1))
    (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
/- Summing over B first gives the copied treatment weight
   ∑ b, P(b) P(t' | a,b). Under W_1 it equals P(t' | a), and under
   T ⟂ A | B it equals P(t'). The latter weight is used in both
   the front-door branch of C and the split of A in W_2. -/

-- Ancestral sets and moral separation, adapted from SetShape20.
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {A X Y Z S : Finset ι} {i j : ι}

/- The two closures used in moralization stabilize after at most |ι| steps. -/
private lemma saturated (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s) (s : Finset ι) :
    f (f^[Fintype.card ι] s) ⊆ f^[Fintype.card ι] s := by
  have bound (k : ℕ) (hne : f (f^[k] s) ≠ f^[k] s) : k < (f (f^[k] s)).card := by
    induction k with
    | zero =>
      exact lt_of_le_of_lt (Nat.zero_le _) (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm hne⟩))
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hne ⊢
      have prev := ih (fun e => hne (by rw [e, e]))
      exact lt_of_le_of_lt prev (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm hne⟩))
  by_cases h : f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s
  · exact h.subset
  · exact ((card_le_univ _).not_gt (bound _ h)).elim

private lemma seed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hi => mem_union_left _ (ih hi)

private lemma parentAnc (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  apply saturated (addParents G) (fun _ _ h => mem_union_left _ h) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private lemma ancInd {P : ι → Prop} (start : ∀ i ∈ S, P i)
    (step : ∀ i j, P i → j ∈ G i → P j) : ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with old | new
    · exact ih j old
    · obtain ⟨_, i, hi, hij⟩ := mem_filter.mp new
      exact step i j (ih i hi) hij

private lemma ancMono (hg : G.Sub H) (hs : X ⊆ Y) : ancestors G X ⊆ ancestors H Y :=
  fun _ hi => ancInd (G := G) (S := X) (P := fun i => i ∈ ancestors H Y)
    (fun _ h => seed H Y (hs h)) (fun i _ h e => parentAnc h (hg i e)) _ hi

omit [Fintype ι] in
private lemma cutSub (G : Graph ι) (X : Finset ι) : (bar G X).Sub G := by
  intro i
  unfold bar
  split <;> simp

private def reachSet (G : Graph ι) (A Z S : Finset ι) :=
  (addNeighbours G A Z)^[Fintype.card ι] S

private lemma reachStart (G : Graph ι) (A Z S : Finset ι) : S ⊆ reachSet G A Z S := by
  unfold reachSet
  generalize Fintype.card ι = k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hi => mem_union_left _ (ih hi)

private lemma reachStep (hi : i ∈ reachSet G A Z S) (hz : j ∉ Z) (e : moralAdj G A i j) :
    j ∈ reachSet G A Z S := by
  apply saturated (addNeighbours G A Z) (fun _ _ h => mem_union_left _ h) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hz, i, hi, e⟩)

private lemma reachInd {P : ι → Prop} (start : ∀ i ∈ S, P i)
    (step : ∀ i j, P i → j ∉ Z → moralAdj G A i j → P j) :
    ∀ i ∈ reachSet G A Z S, P i := by
  unfold reachSet
  generalize Fintype.card ι = k
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with old | new
    · exact ih j old
    · obtain ⟨_, hz, i, hi, hij⟩ := mem_filter.mp new
      exact step i j (ih i hi) hz hij

private lemma dirShrink {U V W : Finset ι} (d : DSepDir G X Y Z) (hg : H.Sub G)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hz : Z ⊆ W) (hw : W ⊆ X ∪ Y ∪ Z) :
    DSepDir H U V W := by
  have ha := ancMono hg (union_subset
    (show U ∪ V ⊆ X ∪ Y ∪ Z from fun k h =>
      mem_union_left _ ((mem_union.mp h).elim
        (fun e => mem_union_left _ (hu e)) (fun e => mem_union_right _ (hv e)))) hw)
  let R := reachSet G (ancestors G (X ∪ Y ∪ Z)) Z (X \ Z)
  apply disjoint_left.mpr
  intro k hk he
  have hr : k ∈ R := by
    refine reachInd (G := H) (A := ancestors H (U ∪ V ∪ W)) (Z := W)
      (S := U \ W) (P := fun l => l ∈ R) ?_ ?_ k hk
    · intro l hl
      obtain ⟨hl, hn⟩ := mem_sdiff.mp hl
      exact reachStart _ _ _ _ (mem_sdiff.mpr ⟨hu hl, fun h => hn (hz h)⟩)
    · rintro l m hl hm ⟨al, am, e⟩
      refine reachStep hl (fun h => hm (hz h)) ⟨ha al, ha am, ?_⟩
      rcases e with e | e | ⟨c, ac, p, q⟩
      · exact .inl (hg _ e)
      · exact .inr (.inl (hg _ e))
      · exact .inr (.inr ⟨c, ha ac, hg _ p, hg _ q⟩)
  obtain ⟨hy, hn⟩ := mem_sdiff.mp he
  exact disjoint_left.mp d hr (mem_sdiff.mpr ⟨hv hy, fun h => hn (hz h)⟩)

private lemma sepShrink {U V W : Finset ι} (d : DSep G X Y Z) (hg : H.Sub G)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hz : Z ⊆ W) (hw : W ⊆ X ∪ Y ∪ Z) :
    DSep H U V W :=
  ⟨dirShrink d.1 hg hu hv hz hw,
    dirShrink d.2 hg hv hu hz (by rw [union_comm Y X]; exact hw)⟩

private lemma sepDelete (d : DSep G X Y Z) (hg : H.Sub G) : DSep H X Y Z :=
  sepShrink d hg Subset.rfl Subset.rfl Subset.rfl (fun _ h => mem_union_right _ h)

private lemma notAncUnion (hx : i ∉ ancestors G X) (hy : i ∉ ancestors G Y) :
    i ∉ ancestors G (X ∪ Y) := by
  intro h
  have both : ∀ k ∈ ancestors G (X ∪ Y), k ∈ ancestors G X ∨ k ∈ ancestors G Y := by
    apply ancInd
    · exact fun _ hk => (mem_union.mp hk).imp (fun e => seed _ _ e) (fun e => seed _ _ e)
    · exact fun _ _ ha e => ha.imp (fun h => parentAnc h e) (fun h => parentAnc h e)
  exact (both i h).elim hx hy

private lemma barredAnc (hi : i ∉ X) : i ∉ ancestors (bar G X) X := by
  intro h
  apply hi
  refine ancInd (G := bar G X) (S := X) (P := fun k => k ∈ X) (fun _ e => e) ?_ i h
  intro a b ha he
  simp [bar, ha] at he

/- A path to Y from a node outside the ancestors of Z can be followed
   backwards in the moral graph without hitting Z. -/
private lemma sepNoAnc (d : DSep G X Y Z) (hj : Disjoint Y Z)
    (hz : Disjoint X (ancestors G Z)) : Disjoint X (ancestors G Y) := by
  let A := ancestors G (Y ∪ X ∪ Z)
  let R := reachSet G A Z (Y \ Z)
  have cover : ∀ k ∈ ancestors G Y, k ∈ ancestors G Z ∨ (k ∈ A ∧ k ∈ R) := by
    apply ancInd
    · intro k hk
      exact Or.inr ⟨seed G _ (mem_union_left _ (mem_union_left _ hk)),
        reachStart _ _ _ _ (mem_sdiff.mpr ⟨hk, disjoint_left.mp hj hk⟩)⟩
    · intro a b ha hb
      rcases ha with ha | ⟨ha, hr⟩
      · exact Or.inl (parentAnc ha hb)
      by_cases h : b ∈ Z
      · exact Or.inl (seed G _ h)
      have hba := parentAnc ha hb
      exact Or.inr ⟨hba, reachStep hr h ⟨ha, hba, .inl hb⟩⟩
  apply disjoint_left.mpr
  intro i hi he
  have hn := disjoint_left.mp hz hi
  have hr := ((cover i he).resolve_left hn).2
  exact disjoint_left.mp d.2 hr (mem_sdiff.mpr ⟨hi, fun h => hn (seed G Z h)⟩)

private lemma underNoAnc (d : DSep (under G Y) X Y Z) (hj : Disjoint Y Z)
    (hz : Disjoint X (ancestors G Z)) : Disjoint X (ancestors G Y) := by
  have sub : (under G Y).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hn := sepNoAnc d hj (Finset.disjoint_of_subset_right (ancMono sub Subset.rfl) hz)
  apply Finset.disjoint_of_subset_right _ hn
  intro i h
  refine ancInd (G := G) (S := Y) (P := fun k => k ∈ ancestors (under G Y) Y)
    (fun _ hk => seed _ _ hk) ?_ i h
  intro a b ha he
  by_cases hb : b ∈ Y
  · exact seed _ _ hb
  · exact parentAnc ha (mem_sdiff.mpr ⟨he, hb⟩)

/- Each node of the newly intervened set X is isolated in the
   ancestral moral graph. -/
private lemma isolate (hy : Disjoint X (ancestors G Y)) (hz : Disjoint X (ancestors G Z)) :
    DSep (bar G X) Y X Z := by
  let H := bar G X
  let A := ancestors H (Y ∪ X ∪ Z)
  have root : ∀ i ∈ X, H i = ∅ := fun i hi => by simp [H, bar, hi]
  have cover : ∀ k ∈ A, k ∈ X ∨ k ∈ ancestors G (Y ∪ Z) := by
    apply ancInd
    · intro k hk
      rcases mem_union.mp hk with h | h
      · exact (mem_union.mp h).elim (fun e => Or.inr (seed _ _ (mem_union_left _ e))) Or.inl
      · exact Or.inr (seed _ _ (mem_union_right _ h))
    · rintro a b (ha | ha) he
      · simp [root a ha] at he
      · exact Or.inr (parentAnc ha (cutSub G X _ he))
  have leaf (k : ι) (hk : k ∈ A) (i : ι) (hi : i ∈ X) : i ∉ H k := by
    intro he
    rcases cover k hk with h | ha
    · simp [root k h] at he
    · exact notAncUnion (disjoint_left.mp hy hi) (disjoint_left.mp hz hi)
        (parentAnc ha (cutSub G X _ he))
  constructor
  · apply disjoint_left.mpr
    intro k hk he
    have nk : k ∉ X := by
      refine reachInd (G := H) (A := A) (Z := Z) (S := Y \ Z)
        (P := fun a => a ∉ X) ?_ ?_ k hk
      · intro l hl h
        exact disjoint_left.mp hy h (seed _ _ (mem_sdiff.mp hl).1)
      · rintro a b _ _ ⟨ha, _, e⟩ hb
        rcases e with e | e | ⟨c, hc, _, e⟩
        · exact leaf _ ha b hb e
        · simp [root b hb] at e
        · exact leaf _ hc b hb e
    exact nk (mem_sdiff.mp he).1
  · unfold DSepDir
    rw [union_comm X Y]
    apply disjoint_left.mpr
    intro k hk he
    have ek : k ∈ X := by
      refine reachInd (G := H) (A := A) (Z := Z) (S := X \ Z)
        (P := fun a => a ∈ X) ?_ ?_ k hk
      · exact fun _ hl => (mem_sdiff.mp hl).1
      · rintro a b ha _ ⟨_, hb, e⟩
        rcases e with e | e | ⟨c, hc, e, _⟩
        · simp [root a ha] at e
        · exact (leaf _ hb a ha e).elim
        · exact (leaf _ hc a ha e).elim
    exact disjoint_left.mp hy ek (seed _ _ (mem_sdiff.mp he).1)

/- A closed side of the moral graph suffices for both directions. -/
private lemma sepPartition (P : ι → Prop) (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (step : ∀ i j, i ∉ Z → j ∉ Z →
      moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → P i → P j) :
    DSep G X Y Z := by
  let D := ancestors G (X ∪ Y ∪ Z)
  constructor
  · apply disjoint_left.mpr
    intro k hk he
    apply hy k (mem_sdiff.mp he).1
    have h : k ∉ Z ∧ P k := by
      refine reachInd (G := G) (A := D) (Z := Z) (S := X \ Z)
        (P := fun i => i ∉ Z ∧ P i) ?_ ?_ k hk
      · exact fun i hi => ⟨(mem_sdiff.mp hi).2, hx i (mem_sdiff.mp hi).1⟩
      · exact fun i j hi hj e => ⟨hj, step i j hi.1 hj e hi.2⟩
    exact h.2
  · unfold DSepDir
    rw [union_comm Y X]
    apply disjoint_left.mpr
    intro k hk he
    have h : k ∉ Z ∧ ¬ P k := by
      refine reachInd (G := G) (A := D) (Z := Z) (S := Y \ Z)
        (P := fun i => i ∉ Z ∧ ¬ P i) ?_ ?_ k hk
      · exact fun i hi => ⟨(mem_sdiff.mp hi).2, hy i (mem_sdiff.mp hi).1⟩
      · rintro i j hi hj ⟨ai, aj, e⟩
        refine ⟨hj, fun p => hi.2 (step j i hj hi.1 ⟨aj, ai, ?_⟩ p)⟩
        rcases e with e | e | ⟨c, hc, u, v⟩
        · exact .inr (.inl e)
        · exact .inl e
        · exact .inr (.inr ⟨c, hc, v, u⟩)
    exact h.2 (hx k (mem_sdiff.mp he).1)

/- If X and Z have no common ancestor, separation given Z rules out
   any common ancestor of X and Y as well. -/
private lemma separateAncestors (d : DSep G X Y Z)
    (hz : Disjoint (ancestors G X) (ancestors G Z)) :
    Disjoint (ancestors G X) (ancestors G Y) := by
  let D := ancestors G (X ∪ Y ∪ Z)
  let R := reachSet G D Z (X \ Z)
  have left : ∀ i ∈ ancestors G X, i ∈ D ∧ i ∈ R := by
    have walk : ∀ i ∈ ancestors G X, i ∈ ancestors G Z ∨ (i ∈ D ∧ i ∈ R) := by
      apply ancInd
      · intro i hi
        by_cases h : i ∈ Z
        · exact Or.inl (seed _ _ h)
        · exact Or.inr ⟨seed G _ (mem_union_left _ (mem_union_left _ hi)),
            reachStart _ _ _ _ (mem_sdiff.mpr ⟨hi, h⟩)⟩
      · rintro i j (hi | ⟨ai, ri⟩) e
        · exact Or.inl (parentAnc hi e)
        by_cases hj : j ∈ Z
        · exact Or.inl (seed _ _ hj)
        · exact Or.inr ⟨parentAnc ai e, reachStep ri hj ⟨ai, parentAnc ai e, .inl e⟩⟩
    exact fun i hi => (walk i hi).resolve_left (disjoint_left.mp hz hi)
  have right : ∀ i ∈ ancestors G Y, i ∈ ancestors G Z ∨ (i ∈ D ∧ i ∉ Z ∧ i ∉ R) := by
    apply ancInd
    · intro i hi
      by_cases h : i ∈ Z
      · exact Or.inl (seed _ _ h)
      · exact Or.inr ⟨seed G _ (mem_union_left _ (mem_union_right _ hi)), h,
          fun r => disjoint_left.mp d.1 r (mem_sdiff.mpr ⟨hi, h⟩)⟩
    · rintro i j (hi | ⟨ai, ni, ri⟩) e
      · exact Or.inl (parentAnc hi e)
      by_cases hj : j ∈ Z
      · exact Or.inl (seed _ _ hj)
      · exact Or.inr ⟨parentAnc ai e, hj, fun r =>
          ri (reachStep r ni ⟨parentAnc ai e, ai, .inr (.inl e)⟩)⟩
  exact disjoint_left.mpr fun i hi hy =>
    ((right i hy).resolve_left (disjoint_left.mp hz hi)).2.2 (left i hi).2

/-- The strict ancestors of the treatment in the graph with its outgoing
    arrows removed. -/
private def prior (G : Graph ι) (X : Finset ι) := ancestors (under G X) X \ X

private lemma priorSep (h : Disjoint (ancestors (under G X) X) (ancestors (under G X) Y)) :
    DSep G (prior G X) Y X := by
  let U := ancestors (under G X) X
  let V := ancestors (under G X) Y
  let D := ancestors G (prior G X ∪ Y ∪ X)
  have cover : ∀ i ∈ D, i ∈ U ∨ i ∈ V := by
    apply ancInd
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · rcases mem_union.mp hi with hi | hi
        · exact Or.inl (mem_sdiff.mp hi).1
        · exact Or.inr (seed _ _ hi)
      · exact Or.inl (seed _ _ hi)
    · intro i j hi e
      by_cases hj : j ∈ X
      · exact Or.inl (seed _ _ hj)
      · have ej : j ∈ under G X i := mem_sdiff.mpr ⟨e, hj⟩
        exact hi.imp (fun a => parentAnc a ej) (fun a => parentAnc a ej)
  have down (i j : ι) (ni : i ∉ X) (aj : j ∈ D) (e : i ∈ G j) (pi : i ∈ U) :
      j ∈ U :=
    (cover j aj).resolve_right fun v => disjoint_left.mp h pi
      (parentAnc v (mem_sdiff.mpr ⟨e, ni⟩))
  refine sepPartition (fun i => i ∈ U) (fun _ hi => (mem_sdiff.mp hi).1)
    (fun _ hi => disjoint_left.mp h.symm (seed _ _ hi)) ?_
  rintro i j ni nj ⟨_, aj, e⟩ pi
  rcases e with e | e | ⟨c, ac, p, q⟩
  · exact parentAnc pi (mem_sdiff.mpr ⟨e, nj⟩)
  · exact down i j ni aj e pi
  · exact parentAnc (down i c ni ac p pi) (mem_sdiff.mpr ⟨q, nj⟩)

private lemma priorClosed (hG : Acyclic G) (sing : ∃ t, X = {t}) :
    ∀ i ∈ ancestors (under G X) X, G i ⊆ prior G X := by
  obtain ⟨t, rfl⟩ := sing
  obtain ⟨r, hr⟩ := hG
  have le : ∀ i ∈ ancestors (under G {t}) {t}, r i ≤ r t := by
    apply ancInd
    · intro i hi
      rw [mem_singleton.mp hi]
    · exact fun i j hi e => le_trans (hr i j (mem_sdiff.mp e).1).le hi
  intro i hi j e
  have nj : j ∉ ({t} : Finset ι) := by
    intro h
    have lt := lt_of_lt_of_le (hr i j e) (le i hi)
    rw [mem_singleton.mp h] at lt
    exact lt_irrefl _ lt
  exact mem_sdiff.mpr ⟨parentAnc hi (mem_sdiff.mpr ⟨e, nj⟩), nj⟩

/- Conditioning on the strict ancestors blocks the incoming edges of X.
   All remaining moral edges outside that conditioning set already occur
   in the ancestral moral graph for the separation in bar G X. -/
private lemma restoreIncoming {E : Finset ι}
    (he : Disjoint Y E)
    (px : ∀ i ∈ X, G i ⊆ Z) (pz : ∀ i ∈ Z, G i ⊆ Z)
    (d : DSep (bar G X) X Y E) :
    DSep G X (Y \ Z) (Z ∪ E) := by
  let D := ancestors (bar G X) (X ∪ Y ∪ E)
  let L := ancestors G (X ∪ (Y \ Z) ∪ (Z ∪ E))
  let R := reachSet (bar G X) D E (X \ E)
  have cover : ∀ i ∈ L, i ∈ Z ∨ i ∈ D := by
    apply ancInd
    · intro i hi
      rcases mem_union.mp hi with h | h
      · rcases mem_union.mp h with h | h
        · exact Or.inr (seed _ _ (mem_union_left _ (mem_union_left _ h)))
        · exact Or.inr (seed _ _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mp h).1)))
      · exact (mem_union.mp h).imp_right fun e => seed _ _ (mem_union_right _ e)
    · rintro i j (hi | hi) e
      · exact Or.inl (pz i hi e)
      by_cases h : i ∈ X
      · exact Or.inl (px i h e)
      · exact Or.inr (parentAnc hi (by simpa [bar, h] using e))
  have edge (i j : ι) (ni : i ∉ Z) (e : i ∈ G j) : i ∈ bar G X j := by
    have hj : j ∉ X := fun h => ni (px _ h e)
    simpa [bar, hj] using e
  refine sepPartition (fun i => i ∈ E ∨ i ∈ R) ?_ ?_ ?_
  · intro i hi
    by_cases h : i ∈ E
    · exact Or.inl h
    · exact Or.inr (reachStart _ _ _ _ (mem_sdiff.mpr ⟨hi, h⟩))
  · intro i hi h
    have yi := (mem_sdiff.mp hi).1
    have ni := disjoint_left.mp he yi
    exact disjoint_left.mp d.1 (h.resolve_left ni) (mem_sdiff.mpr ⟨yi, ni⟩)
  · rintro i j ni nj ⟨ai, aj, e⟩ hi
    have zi : i ∉ Z := fun h => ni (mem_union_left _ h)
    have zj : j ∉ Z := fun h => nj (mem_union_left _ h)
    refine Or.inr (reachStep (hi.resolve_left fun h => ni (mem_union_right _ h))
      (fun h => nj (mem_union_right _ h)) ⟨(cover _ ai).resolve_left zi,
        (cover _ aj).resolve_left zj, ?_⟩)
    rcases e with e | e | ⟨c, ac, p, q⟩
    · exact .inl (edge j i zj e)
    · exact .inr (.inl (edge i j zi e))
    · have nc : c ∉ Z := fun h => zi (pz c h p)
      exact .inr (.inr ⟨c, (cover _ ac).resolve_left nc, edge i c zi p, edge j c zj q⟩)

end GraphFacts

-- Sums over assignments and averages, adapted from SetShape28.
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {A B U X Y Z T S : Finset ι}
variable {f g : (∀ i, V i) → ℝ}

/- Sums and dependence on coordinates. -/
/-- Sum over all values on A, leaving the other coordinates fixed. -/
private def sm (A : Finset ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :=
  ∑ z ∈ off A x, f z

/-- Changing values within A cannot change the value of f. -/
private def Free (A : Finset ι) (f : (∀ i, V i) → ℝ) : Prop :=
  ∀ x z, (∀ i ∉ A, z i = x i) → f z = f x

private lemma sm_empty (f : (∀ i, V i) → ℝ) : sm ∅ f = f := by
  funext x
  simp [sm, off_empty]

private lemma sm_union (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm (A ∪ B) f = sm A (sm B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => rw [union_empty, sm_empty]
  | @insert b B hb ih =>
    obtain ⟨ha, h⟩ := disjoint_insert_right.mp h
    rw [union_insert]
    funext x
    have e := congrFun (ih h (fun z => ∑ u : V b, f (Function.update z b u))) x
    simpa only [sm, sum_off_insert hb, sum_off_insert (show b ∉ A ∪ B by simp [ha, hb])]
      using e

private lemma sm_comm (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm A (sm B f) = sm B (sm A f) := by
  rw [← sm_union h, union_comm, sm_union h.symm]

private lemma Free.sm {A B : Finset ι} (hf : Free A f) (h : Disjoint A B) :
    Free A (sm B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => rwa [sm_empty]
  | @insert b B hb ih =>
    obtain ⟨_, h⟩ := disjoint_insert_right.mp h
    have aux : Free A (fun z => ∑ u : V b, f (Function.update z b u)) := by
      intro x z e
      refine sum_congr rfl fun u _ => hf _ _ ?_
      intro i hi
      by_cases he : i = b
      · subst i; simp
      · simp only [Function.update_of_ne he, e i hi]
    intro x z e
    simpa only [sm, sum_off_insert hb] using ih aux h x z e

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private lemma Free.mul (hf : Free A f) (hg : Free A g) : Free A (f * g) := by
  intro x z e
  simp only [Pi.mul_apply, hf x z e, hg x z e]

private lemma sm_mul (hf : Free A f) (g : (∀ i, V i) → ℝ) :
    sm A (f * g) = f * sm A g := by
  funext x
  simp only [sm, Pi.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [hf x z (mem_filter.mp hz).2]

private lemma sm_marg (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm A (marg f (A ∪ B)) = marg f B := by
  induction A using Finset.induction_on with
  | empty => rw [empty_union, sm_empty]
  | @insert a A ha ih =>
    obtain ⟨hb, h⟩ := disjoint_insert_left.mp h
    funext x
    rw [← ih h]
    simp only [sm, insert_union, sum_off_insert ha,
      sum_marg_insert f (show a ∉ A ∪ B by simp [ha, hb])]

/- Conditional kernels and their averages. -/
private def p (X Y U : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond (M.doJoint X z) Y U z

private lemma p_obs (Y U : Finset ι) (z : ∀ i, V i) :
    p M ∅ Y U z = cond M.joint Y U z := by rw [p, M.doJoint_empty]

private lemma pf (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    Free A (p M X Y U) := by
  intro x z e
  unfold p
  rw [M.doJoint_congr X (x0' := x) fun i hi => e i (disjoint_left.mp hx.symm hi)]
  apply cond_congr
  exact fun i hi => e i (disjoint_left.mp (disjoint_union_right.mpr ⟨hy,hu⟩).symm hi)

private lemma chain (X T Y U : Finset ι) :
    p M X T U * p M X Y (T ∪ U) = p M X (T ∪ Y) U := by
  funext x
  simp only [Pi.mul_apply, p, cond]
  rw [div_mul_div_comm, mul_comm (marg _ U x),
    mul_div_mul_left _ _ (M.marg_doJoint_pos X (T ∪ U) x).ne',
    union_left_comm Y T, union_assoc]

private lemma sm_p (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    sm A (p M X (A ∪ Y) U) = p M X Y U := by
  funext x
  have h := congrFun (sm_marg (disjoint_union_right.mpr ⟨hy,hu⟩) (M.doJoint X x)) x
  simp only [p, cond, union_assoc, sm] at h ⊢
  rw [← h, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  have e := (mem_filter.mp hz).2
  rw [M.doJoint_congr X (x0' := x) fun i hi => e i (disjoint_left.mp hx.symm hi),
    marg_congr _ U (z' := x) fun i hi => e i (disjoint_left.mp hu.symm hi)]

private lemma p_empty (X U : Finset ι) : p M X ∅ U = 1 := by
  funext z
  simp only [p, cond, empty_union, Pi.one_apply, div_self (M.marg_doJoint_pos X U z).ne']

private lemma sm_one (hx : Disjoint A X) (hu : Disjoint A U) :
    sm A (p M X A U) = 1 := by
  simpa only [union_empty, p_empty] using sm_p M hx (Y := ∅) (by simp) hu

private lemma total (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    sm A (p M X A U * p M X Y (A ∪ U)) = p M X Y U := by
  rw [chain, sm_p M hx hy hu]

/-- Average f over A with observational weights P(A | U). -/
private def av (A U : Finset ι) (f : (∀ i, V i) → ℝ) := sm A (p M ∅ A U * f)

private lemma av_free (ha : Disjoint Z A) (hu : Disjoint Z U) (hf : Free Z f) :
    Free Z (av M A U f) :=
  ((pf M (by simp) ha hu).mul hf).sm ha

private lemma av_const (hu : Disjoint A U) (hf : Free A f) : av M A U f = f := by
  rw [av, mul_comm, sm_mul hf, sm_one M (by simp) hu, mul_one]

private lemma av_total (hy : Disjoint A Y) (hu : Disjoint A U) :
    av M A U (p M ∅ Y (A ∪ U)) = p M ∅ Y U :=
  total M (by simp) hy hu

private lemma av_mul (hf : Free A f) (U : Finset ι) (g : (∀ i, V i) → ℝ) :
    av M A U (f * g) = f * av M A U g := by
  rw [av, av, mul_left_comm, sm_mul hf]

private lemma av_split (hab : Disjoint A B) (hbu : Disjoint B U)
    (f : (∀ i, V i) → ℝ) :
    av M (A ∪ B) U f = av M A U (av M B (A ∪ U) f) := by
  unfold av
  rw [← sm_mul (pf M (by simp) hab.symm hbu), ← mul_assoc, chain, sm_union hab]

private lemma av_comm (hab : Disjoint A B) (hbu : Disjoint B U) (haz : Disjoint A Z)
    (f : (∀ i, V i) → ℝ) :
    av M A U (av M B Z f) = av M B Z (av M A U f) := by
  unfold av
  rw [← sm_mul (pf M (by simp) hab.symm hbu), ← sm_mul (pf M (by simp) hab haz),
    sm_comm hab, mul_left_comm]

omit [Fintype ι] in
private lemma du (h : Disjoint A B) (k : Disjoint A U) : Disjoint A (B ∪ U) :=
  disjoint_union_right.mpr ⟨h,k⟩

private structure Sep (T Y A B : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tb : Disjoint T B
  ya : Disjoint Y A
  yb : Disjoint Y B
  ab : Disjoint A B

section Rules
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private lemma obs (hyz : Disjoint Y Z) (hyu : Disjoint Y U) (hzu : Disjoint Z U)
    (h : DSep G Y Z U) : p M ∅ Y (Z ∪ U) = p M ∅ Y U := by
  funext z
  exact dc.rule1 G hG M ∅ Y Z U z z (fun _ _ => rfl) (by simp) (by simp) (by simp)
    hyz hyu hzu (by simpa using h)

private lemma exch (hyz : Disjoint Y Z) (hyu : Disjoint Y U) (hzu : Disjoint Z U)
    (h : DSep (under G Z) Y Z U) : p M ∅ Y (Z ∪ U) = p M Z Y U := by
  funext z
  simpa only [p, empty_union] using dc.rule2 G hG M ∅ Y Z U z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyz hyu hzu (by simpa using h)

private lemma unconf (hyz : Disjoint Y Z) (h : DSep (under G Z) Y Z ∅) :
    p M ∅ Y Z = p M Z Y ∅ := by
  simpa only [union_empty] using exch M dc hG hyz (by simp) (by simp) h

private lemma obs0 (hyz : Disjoint Y Z) (h : DSep G Y Z ∅) :
    p M ∅ Y Z = p M ∅ Y ∅ := by
  simpa only [union_empty] using obs M dc hG hyz (by simp) (by simp) h

omit dc hG in
private lemma tot0 (hy : Disjoint A Y) : av M A ∅ (p M ∅ Y A) = p M ∅ Y ∅ := by
  simpa only [union_empty] using av_total M hy (U := ∅) (by simp)

private lemma drop_action (hxy : Disjoint X Y) (hxt : Disjoint X T) (hty : Disjoint T Y)
    (hn : Disjoint T (ancestors (bar G X) Y)) :
    p M (X ∪ T) Y ∅ = p M X Y ∅ := by
  funext z
  refine dc.rule3 G hG M X Y T ∅ z z (fun _ _ => rfl) hxy hxt (by simp)
    hty.symm (by simp) (by simp) ?_
  rw [ancestors_empty, sdiff_empty, union_empty]
  exact isolate hn (disjoint_left.mpr fun _ h => barredAnc (disjoint_left.mp hxt.symm h))

private lemma no_effect (hty : Disjoint T Y) (hn : Disjoint T (ancestors G Y)) :
    p M T Y ∅ = p M ∅ Y ∅ := by
  simpa only [empty_union] using drop_action M dc hG (X := ∅) (by simp) (by simp) hty
    (by simpa using hn)

private lemma av_drop (hyz : Disjoint Y Z) (hyu : Disjoint Y U) (hzu : Disjoint Z U)
    (h : DSep G Y Z U) (f : (∀ i, V i) → ℝ) :
    av M Y (Z ∪ U) f = av M Y U f := by
  unfold av
  rw [obs M dc hG hyz hyu hzu h]

-- In either case, averaging the last factor removes S from its conditioning set.
private lemma average (hts : Disjoint T S) (hys : Disjoint Y S)
    (hta : Disjoint T A) (hya : Disjoint Y A) (hsa : Disjoint S A)
    (h : DSep G T S A ∨ DSep G Y S A) :
    av M S (T ∪ A) (p M ∅ Y (S ∪ A)) = p M ∅ Y A := by
  rcases h with h | h
  · rw [av_drop M dc hG hts.symm hsa hta h.symm, av_total M hys.symm hsa]
  · rw [obs M dc hG hys hya hsa h, av_const M (du hts.symm hsa)
      (pf M (by simp) hys.symm hsa)]

private def simple (T Y A : Finset ι) := av M A T (p M ∅ Y A)

private lemma simple_remove (hts : Disjoint T S) (hys : Disjoint Y S)
    (hta : Disjoint T A) (hya : Disjoint Y A) (hsa : Disjoint S A)
    (h : DSep G T S A ∨ DSep G Y S A) :
    simple M T Y (S ∪ A) = simple M T Y A := by
  rw [simple, simple, union_comm S A, av_split M hsa.symm hts.symm,
    union_comm A T, union_comm A S, average M dc hG hts hys hta hya hsa h]

private lemma simple_base (hty : Disjoint T Y) (hta : Disjoint T A)
    (hya : Disjoint Y A)
    (hc : (DSep (bar G T) T Y ∅ ∧ DSep G T A ∅) ∨
          (DSep (bar G T) T Y ∅ ∧ DSep G A Y ∅) ∨
          (DSep (under G T) T Y ∅ ∧ DSep G T Y A)) :
    simple M T Y A = p M T Y ∅ := by
  have drop (hb : DSep (bar G T) T Y ∅) (hs : DSep G T A ∅ ∨ DSep G Y A ∅) :
      simple M T Y A = p M T Y ∅ := by
    have h3 := dc.rule3 G hG M ∅ Y T ∅
    have e : p M T Y ∅ = p M ∅ Y ∅ := by
      funext x
      simpa only [p, empty_union] using h3 x x (fun _ _ => rfl)
        (by simp) (by simp) (by simp) hty.symm (by simp) (by simp) (by simpa using hb.symm)
    rw [e]
    simpa only [simple, union_empty] using
      average M dc hG hta hya (by simp) (by simp) (by simp) hs
  rcases hc with ⟨hb, ht⟩ | ⟨hb, hy⟩ | ⟨hu, hs⟩
  · exact drop hb (.inl ht)
  · exact drop hb (.inr hy.symm)
  · rw [simple, ← unconf M dc hG hty.symm hu.symm,
      ← av_total M hya.symm hta.symm, union_comm A T,
      obs M dc hG hty.symm hya hta hs.symm]

-- First sum over B, so the coefficient of each copied treatment is explicit.
private def weight (T A B : Finset ι) := av M B ∅ (p M ∅ T (A ∪ B))

private def value (T Y A B : Finset ι) :=
  av M A T (av M B ∅ (av M T (A ∪ B) (p M ∅ Y (T ∪ A))))

omit dc hG in
private lemma eval_value (R : Fin 4 → Finset ι) (d : Sep (R 0) (R 1) (R 2) (R 3))
    (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, ← p_obs]
  unfold value av
  rw [← sm_mul (pf M (by simp) d.ab.symm d.tb.symm), ← sm_union d.ab]
  rfl

omit dc hG in
private lemma reweight (hbt : Disjoint B T) (hf : Free B f) (U : Finset ι) :
    av M B ∅ (av M T U f) = sm T (av M B ∅ (p M ∅ T U) * f) := by
  unfold av
  rw [← sm_mul (pf M (by simp) hbt.symm (by simp)), sm_comm hbt,
    ← mul_assoc, mul_comm _ f, sm_mul hf, mul_comm f]

omit dc hG in
private lemma weighted (d : Sep T Y A B) :
    value M T Y A B =
      av M A T (sm T (weight M T A B * p M ∅ Y (T ∪ A))) := by
  rw [value, reweight M d.tb.symm (pf M (by simp) d.yb.symm (du d.tb.symm d.ab.symm))]
  rfl

private lemma weight_cond (d : Sep T Y A B)
    (hs : DSep G A B ∅ ∨ DSep G T B A) :
    weight M T A B = p M ∅ T A := by
  unfold weight
  rcases hs with h | h
  · have e : av M B ∅ (p M ∅ T (A ∪ B)) = av M B A (p M ∅ T (A ∪ B)) := by
      unfold av
      rw [obs0 M dc hG d.ab.symm h.symm]
    rw [e, union_comm A B, av_total M d.tb.symm d.ab.symm]
  · rw [union_comm A B, obs M dc hG d.tb d.ta d.ab.symm h,
      av_const M (by simp) (pf M (by simp) d.tb.symm d.ab.symm)]

private lemma weight_marg (d : Sep T Y A B) (h : DSep G T A B) :
    weight M T A B = p M ∅ T ∅ := by
  rw [weight, obs M dc hG d.ta d.tb d.ab h, tot0 M d.tb.symm]

private lemma reduce_simple (d : Sep T Y A B) (hs : DSep G A B ∅ ∨ DSep G T B A) :
    value M T Y A B = simple M T Y A := by
  rw [weighted M d, weight_cond M dc hG d hs, total M (by simp) d.ty d.ta]
  rfl

private lemma inner_indep (d : Sep T Y A B) (h : DSep G Y T A) :
    value M T Y A B = simple M T Y A := by
  rw [value, obs M dc hG d.ty.symm d.ya d.ta h,
    av_const M (du d.ta d.tb) (pf M (by simp) d.ty d.ta),
    av_const M (by simp) (pf M (by simp) d.yb.symm d.ab.symm)]
  rfl

private lemma outer_action (d : Sep T Y A B) (h : DSep G T A B)
    (ht : DSep (under G T) T A ∅) (hi : p M T Y A = av M T ∅ (p M ∅ Y (T ∪ A))) :
    value M T Y A B = p M T Y ∅ := by
  rw [weighted M d, weight_marg M dc hG d h]
  change av M A T (av M T ∅ (p M ∅ Y (T ∪ A))) = _
  rw [← hi, av, unconf M dc hG d.ta.symm ht.symm]
  simpa only [union_empty] using total M d.ta.symm d.ya.symm (U := ∅) (by simp)

private lemma front (d : Sep T Y A B) (h : DSep G T A B)
    (hn : Disjoint T (ancestors (bar G A) Y)) (ht : DSep (under G T) T A ∅)
    (ha : DSep (under G A) A Y T) : value M T Y A B = p M T Y ∅ := by
  apply outer_action M dc hG d h ht
  have sub : (under (bar G T) A).Sub (under G A) := by
    intro i j hj
    exact mem_sdiff.mpr ⟨cutSub G T i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  have e : p M T Y A = p M (T ∪ A) Y ∅ := by
    funext z
    simpa only [p, union_empty] using dc.rule2 G hG M T Y A ∅ z z (fun _ _ => rfl)
      d.ty d.ta (by simp) d.ya (by simp) (by simp) (by simpa using sepDelete ha.symm sub)
  have han : Disjoint A (ancestors G T) := underNoAnc ht.symm (by simp) (by simp)
  rw [e, union_comm T A, drop_action M dc hG d.ya.symm d.ta.symm d.ty hn,
    exch M dc hG d.ya d.ty.symm d.ta.symm ha.symm, av,
    ← no_effect M dc hG d.ta.symm han]
  simpa only [union_empty] using (total M d.ta d.ty (U := ∅) (by simp)).symm

-- W_2. First recover unconditional separation in the graph under T.
omit dc hG in
private lemma sep_of_anc (h : Disjoint (ancestors G X) (ancestors G Y)) :
    DSep G X Y ∅ := by
  apply sepPartition (fun i => i ∈ ancestors G X) (fun _ hi => seed G X hi)
    (fun _ hi => disjoint_left.mp h.symm (seed G Y hi))
  rintro i j _ _ ⟨_, hj, e⟩ hi
  have down (k : ι) (hk : k ∈ ancestors G (X ∪ Y ∪ ∅)) (he : i ∈ G k) :
      k ∈ ancestors G X := by
    rw [union_empty] at hk
    by_contra hn
    exact notAncUnion hn (fun hy => disjoint_left.mp h hi (parentAnc hy he)) hk
  rcases e with e | e | ⟨k, hk, e, e'⟩
  · exact parentAnc hi e
  · exact down _ hj e
  · exact parentAnc (down _ hk e) e'

omit dc hG in
private lemma contract_split (h : DSep G T S ∅)
    (ha : DSep (under G T) (A \ S) T S) (hs : S ⊆ A) :
    DSep (under G T) T A ∅ := by
  have h₁ := separateAncestors (sepDelete h (show (under G T).Sub G from
    fun _ => sdiff_subset)) (by simp)
  have h₂ := separateAncestors ha.symm h₁
  apply sep_of_anc
  rw [← union_sdiff_of_subset hs]
  exact disjoint_left.mpr fun _ hi =>
    notAncUnion (disjoint_left.mp h₁ hi) (disjoint_left.mp h₂ hi)

-- Enlarge the outcome by Z, the strict ancestors of treatment. The two
-- conditional independences then reduce both laws to the same product.
private lemma enlarged (hty : Disjoint T Y) (hta : Disjoint T A)
    (htz : Disjoint T Z) (hya : Disjoint Y A) (hyz : Disjoint Y Z)
    (hza : Disjoint Z A) (hn : Disjoint T (ancestors G Z))
    (dz : DSep G Z A T) (dy : DSep G Y T (Z ∪ A)) :
    p M T (Z ∪ Y) A = av M T ∅ (p M ∅ (Z ∪ Y) (T ∪ A)) := by
  have wt : p M T Z A = p M ∅ Z ∅ := by
    refine Eq.trans ?_ (no_effect M dc hG htz hn)
    funext x
    have e := dc.rule1 G hG M T Z A ∅ x x (fun _ _ => rfl)
      htz hta (by simp) hza (by simp) (by simp)
      (by simpa using sepDelete dz (cutSub G T))
    simpa only [p, union_empty] using e
  have hy := du hyz hya
  have ht := du htz hta
  have same := obs M dc hG hty.symm hy ht dy
  have switched := exch M dc hG hty.symm hy ht
    (sepDelete dy (show (under G T).Sub G from fun _ => sdiff_subset))
  rw [← chain M T Z Y A, wt, ← switched, same,
    ← chain M ∅ Z Y (T ∪ A), union_left_comm Z T A, same,
    union_comm T A, obs M dc hG hza htz.symm hta.symm dz,
    mul_comm (p M ∅ Z T), av_mul M (pf M (by simp) hty ht), tot0 M htz, mul_comm]

omit dc hG in
private lemma marginalize_extra (hst : Disjoint S T) (hsy : Disjoint S Y)
    (hsa : Disjoint S A)
    (he : p M T (S ∪ Y) A = av M T ∅ (p M ∅ (S ∪ Y) (T ∪ A))) :
    p M T Y A = av M T ∅ (p M ∅ Y (T ∪ A)) := by
  have e := congrArg (sm S) he
  rw [sm_p M hst hsy hsa, av, sm_comm hst, sm_mul (pf M (by simp) hst (by simp)),
    sm_p M (by simp) hsy (du hst hsa)] at e
  exact e

private lemma inner_bar (sing : ∃ t, T = {t}) (hty : Disjoint T Y)
    (hta : Disjoint T A) (hya : Disjoint Y A) (ha : DSep (under G T) T A ∅)
    (hb : DSep (bar G T) T Y A) :
    p M T Y A = av M T ∅ (p M ∅ Y (T ∪ A)) := by
  let Z := prior G T
  have dis := separateAncestors ha (by simp)
  have hzt : Disjoint Z T := sdiff_disjoint
  have hza : Disjoint Z A := Finset.disjoint_of_subset_left sdiff_subset
    (Finset.disjoint_of_subset_right (seed _ _) dis)
  have hp := priorClosed hG sing
  have px : ∀ i ∈ T, G i ⊆ Z := fun i hi => hp i (seed _ _ hi)
  have pz : ∀ i ∈ Z, G i ⊆ Z := fun i hi => hp i (mem_sdiff.mp hi).1
  have hn : Disjoint T (ancestors G Z) := by
    apply Finset.disjoint_of_subset_right _ hzt.symm
    exact fun i hi => ancInd (P := fun j => j ∈ Z) (fun _ h => h)
      (fun j _ hj e => pz j hj e) i hi
  have dy := restoreIncoming hya px pz hb
  have v := enlarged M dc hG (Finset.disjoint_of_subset_right sdiff_subset hty)
    hta hzt.symm (Finset.disjoint_of_subset_left sdiff_subset hya) sdiff_disjoint
    hza hn (priorSep dis) dy.symm
  have eq : Z ∪ (Y \ Z) = (Z \ Y) ∪ Y := by
    ext i
    simp only [mem_union, mem_sdiff]
    tauto
  rw [eq] at v
  exact marginalize_extra M (Finset.disjoint_of_subset_left sdiff_subset hzt)
    sdiff_disjoint (Finset.disjoint_of_subset_left sdiff_subset hza) v

-- Removing S from B changes only the coefficient of the copied treatment.
private lemma removeB (d : Sep T Y A B) (hst : Disjoint S T)
    (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (h : DSep G A S B ∨ DSep G T S (A ∪ B)) :
    value M T Y A (B ∪ S) = value M T Y A B := by
  have hw : weight M T A (B ∪ S) = weight M T A B := by
    have e : A ∪ (B ∪ S) = S ∪ (A ∪ B) := by ac_rfl
    rw [weight, weight, e, av_split M hsb.symm (by simp), union_empty]
    rcases h with h | h
    · rw [← av_drop M dc hG hsa hsb d.ab h.symm,
        av_total M hst (du hsa hsb)]
    · rw [obs M dc hG hst.symm (du d.ta d.tb) (du hsa hsb) h,
        av_const M hsb (pf M (by simp) hst (du hsa hsb))]
  have d' : Sep T Y A (B ∪ S) :=
    ⟨d.ty, d.ta, du d.tb hst.symm, d.ya, du d.yb hsy.symm, du d.ab hsa.symm⟩
  rw [weighted M d', weighted M d, hw]

-- If the treatment conditional ignores S, its sum can be moved outside
-- the S average once the outer treatment has been removed from that weight.
private lemma removeA_ignore (d : Sep T Y A B) (hst : Disjoint S T)
    (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (h : DSep G T S (A ∪ B)) (k : DSep G T S A ∨ DSep G Y S (T ∪ A)) :
    av M S (A ∪ T) (av M T (S ∪ (A ∪ B)) (p M ∅ Y (S ∪ (T ∪ A)))) =
      av M T (A ∪ B) (p M ∅ Y (T ∪ A)) := by
  rw [av_drop M dc hG hst.symm (du d.ta d.tb) (du hsa hsb) h, union_comm A T]
  rcases k with k | k
  · have e := av_drop M dc hG hst hsa d.ta k.symm
    rw [e, av_comm M hst d.ta (du hsa hsb), ← e,
      av_total M hsy (du hst hsa)]
  · rw [obs M dc hG hsy.symm (du d.ty.symm d.ya) (du hst hsa) k,
      av_const M (du hst hsa) (av_free M hst (du hsa hsb)
        (pf M (by simp) hsy (du hst hsa)))]

-- Otherwise combine the S and copied-treatment weights into a single
-- joint conditional given A,B, then factor it in the opposite order.
private lemma removeA_chain (d : Sep T Y A B) (hst : Disjoint S T)
    (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (hb : DSep G B S A) (ht : DSep G T S A)
    (k : DSep G B S (T ∪ A) ∨ DSep G Y S (T ∪ A)) :
    av M S (A ∪ T) (av M T (S ∪ (A ∪ B)) (p M ∅ Y (S ∪ (T ∪ A)))) =
      av M T (A ∪ B) (p M ∅ Y (T ∪ A)) := by
  have changeWeight (f : (∀ i, V i) → ℝ) : av M S (A ∪ T) f = av M S (A ∪ B) f := by
    rw [union_comm A T, union_comm A B, av_drop M dc hG hst hsa d.ta ht.symm,
      av_drop M dc hG hsb hsa d.ab.symm hb.symm]
  have e : T ∪ (A ∪ B) = B ∪ (T ∪ A) := by ac_rfl
  rw [changeWeight, ← av_split M hst (du d.ta d.tb), union_comm S T,
    av_split M hst.symm (du hsa hsb), e,
    average M dc hG hsb.symm hsy.symm (du d.tb.symm d.ab.symm)
      (du d.ty.symm d.ya) (du hst hsa) k]

private lemma removeA (d : Sep T Y A B) (hst : Disjoint S T)
    (hsy : Disjoint S Y) (hsa : Disjoint S A) (hsb : Disjoint S B)
    (h : (DSep G T S A ∧ DSep G T S (A ∪ B)) ∨
         (DSep G T S (A ∪ B) ∧ DSep G Y S (T ∪ A)) ∨
         (DSep G B S A ∧ DSep G B S (T ∪ A) ∧ DSep G T S A) ∨
         (DSep G B S A ∧ DSep G T S A ∧ DSep G (T ∪ Y) S A) ∨
         (DSep G B S A ∧ DSep G T S A ∧ DSep G Y S (T ∪ A))) :
    value M T Y (A ∪ S) B = value M T Y A B := by
  have e : (A ∪ S) ∪ B = S ∪ (A ∪ B) := by ac_rfl
  rw [value, value, av_split M hsa.symm hst, av_comm M hsb (du d.ab.symm d.tb.symm)
    (disjoint_empty_right _), e, show T ∪ (A ∪ S) = S ∪ (T ∪ A) by ac_rfl]
  apply congrArg (av M A T)
  apply congrArg (av M B ∅)
  rcases h with ⟨ht, h⟩ | ⟨h, hy⟩ | ⟨hb, h, ht⟩ | ⟨hb, ht, h⟩ | ⟨hb, ht, h⟩
  · exact removeA_ignore M dc hG d hst hsy hsa hsb h (.inl ht)
  · exact removeA_ignore M dc hG d hst hsy hsa hsb h (.inr hy)
  · exact removeA_chain M dc hG d hst hsy hsa hsb hb ht (.inl h)
  · have hy : DSep G Y S (T ∪ A) := by
      apply sepShrink h (fun _ => Subset.rfl) subset_union_right Subset.rfl subset_union_right
      exact union_subset_union (Subset.trans subset_union_left subset_union_left) Subset.rfl
    exact removeA_chain M dc hG d hst hsy hsa hsb hb ht (.inr hy)
  · exact removeA_chain M dc hG d hst hsy hsa hsb hb ht (.inr h)

end Rules

end

section Bindings
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

private theorem binding_remove {k : ℕ} {R : Fin (k + 2) → Finset (Fin n)}
    (hR : Binding R t y) (i : Fin k) (v : Fin n) :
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

private lemma separate {R : Fin 4 → Finset (Fin n)} (hb : Binding R t y) :
    Sep (R 0) (R 1) (R 2) (R 3) :=
  ⟨hb.disjoint 0 1 (by decide), hb.disjoint 0 2 (by decide), hb.disjoint 0 3 (by decide),
    hb.disjoint 1 2 (by decide), hb.disjoint 1 3 (by decide), hb.disjoint 2 3 (by decide)⟩

include dc hG

-- The induction for Shape14, specialized to the first step.
private lemma simple_valid {R : Fin 3 → Finset (Fin n)} (hb : Binding R t y)
    (hp : Crit.Pruned C_1 D_1 G R) :
    simple M (R 0) (R 1) (R 2) = p M (R 0) (R 1) ∅ := by
  induction hp with
  | base R hc =>
    simp [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
    exact simple_base M dc hG (hb.disjoint 0 1 (by decide))
      (hb.disjoint 0 2 (by decide)) (hb.disjoint 1 2 (by decide)) hc
  | step R i v hv hd _ ih =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change v ∈ R 2 at hv
    let Q := remove R 0 v
    have hb' := binding_remove hb 0 v
    have hs : DSep G (Q 0) {v} (Q 2) ∨ DSep G (Q 1) {v} (Q 2) := by
      simp [D_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    have eu : {v} ∪ Q 2 = R 2 := by
      change {v} ∪ (R 2 \ {v}) = R 2
      rw [sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
    have dv (j : Fin 3) (hj : j ≠ 2) : Disjoint (R j) {v} :=
      Finset.disjoint_of_subset_right (singleton_subset_iff.mpr hv) (hb.disjoint j 2 hj)
    rw [← eu]
    exact (simple_remove M dc hG (dv 0 (by decide)) (dv 1 (by decide))
      (hb'.disjoint 0 2 (by decide)) (hb'.disjoint 1 2 (by decide))
      disjoint_sdiff hs).trans (ih hb')

variable {R : Fin 4 → Finset (Fin n)}

private lemma direct (hr : Binding R t y) (hc : C.HoldsSets G R) :
    value M (R 0) (R 1) (R 2) (R 3) = p M (R 0) (R 1) ∅ := by
  have d := separate hr
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  rcases hc with ⟨hs, ht⟩ | ⟨hn, hs, hb⟩ | ⟨hs, hn, ht, ha⟩
  · rw [inner_indep M dc hG d hs]
    exact simple_base M dc hG d.ty d.ta d.ya (.inr (.inr ⟨ht, hs.symm⟩))
  · have he : Disjoint (R 0) (ancestors G (R 1)) :=
      disjoint_left.mpr fun i hi hj => hn ⟨i, hi, hj⟩
    have hbar := (isolate he (Z := ∅) (by simp)).symm
    rw [reduce_simple M dc hG d hb]
    apply simple_base M dc hG d.ty d.ta d.ya
    exact hs.elim (fun h => .inl ⟨hbar, h⟩) (fun h => .inr (.inl ⟨hbar, h⟩))
  · exact front M dc hG d hs (disjoint_left.mpr fun i hi hj => hn ⟨i, hi, hj⟩) ht ha

private lemma via_simple (hr : Binding R t y)
    (hc : GraphCond.viaWhole W_1 ![[0], [1], [2]] (C_1.pruned D_1) n G R) :
    value M (R 0) (R 1) (R 2) (R 3) = p M (R 0) (R 1) ∅ := by
  obtain ⟨hw, hp⟩ := hc
  simp [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hw
  rw [reduce_simple M dc hG (separate hr) hw]
  let Q : Fin 3 → Finset (Fin n) := regroup ![[0], [1], [2]] R
  have he : ∀ i : Fin 3, Q i = R i.castSucc := by
    simp [Fin.forall_fin_succ, Q, regroup, roleUnion]
  have hq : Binding Q t y := by
    refine ⟨(he 0).trans hr.treatment, (he 1).trans hr.outcome, ?_⟩
    intro i j hij
    rw [he, he]
    exact hr.disjoint _ _ (fun e => hij (Fin.ext (congrArg (@Fin.val 4) e)))
  have e := simple_valid M dc hG hq hp
  rw [he, he, he] at e
  exact e

private lemma via_effect (hr : Binding R t y)
    (hc : GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2) n G R) :
    value M (R 0) (R 1) (R 2) (R 3) = p M (R 0) (R 1) ∅ := by
  obtain ⟨S, hs, hw, _⟩ := hc
  change S ⊆ R 2 at hs
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  change DSep G (R 0) S ∅ ∧ DSep (under G (R 0)) (R 2 \ S) (R 0) S ∧
    DSep (bar G (R 0)) (R 0) (R 1) ((R 2 \ S) ∪ S) ∧
    DSep G (R 0) ((R 2 \ S) ∪ S) (R 3) at hw
  obtain ⟨hsT, ha, hb, ht⟩ := hw
  rw [union_comm (R 2 \ S) S, union_sdiff_of_subset hs] at hb ht
  have hu := contract_split hsT ha hs
  have d := separate hr
  exact outer_action M dc hG d ht hu
    (inner_bar M dc hG ⟨t, hr.treatment⟩ d.ty d.ta d.ya hu hb)

private lemma remove_value (hr : Binding R t y) {i : Fin 2} {v : Fin n}
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v)) :
    value M (R 0) (R 1) (R 2) (R 3) =
      value M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) := by
  have hw (j : Fin 4) : Disjoint {v} (remove R i v j) := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact disjoint_sdiff
    rw [remove, Function.update_of_ne hj]
    exact Finset.disjoint_of_subset_left (singleton_subset_iff.mpr hv)
      (hr.disjoint _ _ (Ne.symm hj))
  have d := separate (binding_remove hr i v)
  have hu : remove R i v i.succ.succ ∪ {v} = R i.succ.succ := by
    rw [union_comm, remove, Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, bar_empty, under_empty] at hd
    have e := removeA M dc hG d (hw 0) (hw 1) (hw 2) (hw 3) hd
    change remove R 0 v 2 ∪ {v} = R 2 at hu
    rw [hu] at e
    exact e
  · simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hd
    have e := removeB M dc hG d (hw 0) (hw 1) (hw 2) (hw 3) hd
    change remove R 1 v 3 ∪ {v} = R 3 at hu
    rw [hu] at e
    exact e

end Bindings

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hp card M x
  specialize dc n card
  rw [eval_value M R (separate hr), M.effect_eq_cond hG]
  change _ = p M {t} {y} ∅ x
  unfold H at hp
  induction hp with
  | base R hc =>
    rw [← hr.treatment, ← hr.outcome]
    rcases hc with hc | hc | hc
    · exact congrFun (direct M dc hG hr hc) x
    · exact congrFun (via_simple M dc hG hr hc) x
    · exact congrFun (via_effect M dc hG hr hc) x
  | step R i v hv hd _ ih =>
    rw [remove_value M dc hG hr hv hd]
    exact ih (binding_remove hr i v)

end IdTheory.Discovered.Shape52

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape52.F IdTheory.Discovered.Shape52.H :=
  IdTheory.Discovered.Shape52.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape52.F IdTheory.Discovered.Shape52.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape52.sufficient

#print axioms IdTheory.Discovered.Shape52.sufficient
