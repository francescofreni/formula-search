import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape45

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t | a) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ((({T} ⊥ {A} | {} in G) ∨ ({B} ⊥ {A} | {} in G)) ∧ (¬(T ∈ An(Y) in G[bar B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B]))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({B} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({B} ⊥ {A} | {} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({B} ⊥ {Y} | {T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] [])) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0])))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [3] [1] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0])))))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {A} in G) ∨ ({T} ⊥ {C} | {A} in G)); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, Y} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 1] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {A} | {} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({T} ⊥ {B} | {A} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [3] [2])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_2 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_2 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [3], []] (C_1.pruned D_1))
    (GraphCond.viaWhole W_2 ![[0], [1], [3]] (C_2.pruned D_2)))) D
-- The two regrouped targets, adapted from SetShape17 and SetShape14.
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
    (hr : Binding (remove R i v) t y) (hd : (D_1 i).HoldsSets G (isolateRole R i v)) :
    DSep G {t} {v} (remove R i v 2 ∪ remove R i v 3) ∨
    DSep G {y} {v} (insert t (remove R i v 2 ∪ remove R i v 3)) := by
  have same : ∀ j : Fin 2, D_1 j = D_1 0 := Fin.forall_fin_two.mpr ⟨rfl, rfl⟩
  rw [same i] at hd
  change (Crit.or (.dsep ⟨[], []⟩ [0] [4] [2, 3])
    (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])).HoldsSets G (isolateRole R i v) at hd
  simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hd
  rw [← singleton_union, ← hr.treatment, ← hr.outcome]
  exact hd

end Bindings

private theorem identify17 (dc : DoCalculusAll) {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hR : Binding R t y) (hp : (C_1.pruned D_1) n G R) :
    ∀ (card : Fin n → ℕ) (M : Model G fun i => Fin (card i)) (x : ∀ i, Fin (card i)),
      value M t {y} (R 2 ∪ R 3) x = M.effect t y x := by
  change Crit.Pruned C_1 D_1 G R at hp
  induction hp with
  | base R hc =>
    intro card M x
    obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
    simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
      under_empty, hR.treatment, hR.outcome] at hc
    rw [M.effect_eq_cond hG]
    exact identify_sum (dc n card) M hG hty htz hyz hc x
  | step R i v hv hd _ ih =>
    intro card M x
    have hr := binding_remove hR i v
    obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
    obtain ⟨he, hvz⟩ := union_remove hR i v hv
    rw [he, mem_insert, not_or] at htz
    rw [he, disjoint_insert_right] at hyz
    rw [← ih hr card M x, he]
    exact value_insert (dc n card) M hG hty htz.1 htz.2 hyz.1 hvz hyz.2 (drop_sep i v hr hd) x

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

private theorem identify14 (dc : DoCalculusAll) {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {R : Fin 3 → Finset (Fin n)} {t y : Fin n}
    (hb : Binding R t y) (hp : (C_2.pruned D_2) n G R)
    (card : Fin n → ℕ) (M : Model G fun i => Fin (card i)) (x : ∀ i, Fin (card i)) :
    adjust M (R 0) (R 1) (R 2) x = M.effect t y x := by
  change Crit.Pruned C_2 D_2 G R at hp
  induction hp with
  | base R hc =>
    have hty := hb.disjoint 0 1 (by decide)
    have hta := hb.disjoint 0 2 (by decide)
    have hya := hb.disjoint 1 2 (by decide)
    simp [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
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
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    have eu : {v} ∪ S 2 = R 2 := by
      rw [e2, sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
    have hv' : v ∉ S 2 := by simp [e2]
    have ht : Disjoint (R 0) ({v} ∪ S 2) := eu.symm ▸ hb.disjoint 0 2 (by decide)
    have hy : Disjoint (R 1) ({v} ∪ S 2) := eu.symm ▸ hb.disjoint 1 2 (by decide)
    rw [← eu, adjust_remove M (dc n card) hG hv' ht hy hs x]
    exact ih hb'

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

end

section GraphBlocks
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G J : Graph ι} {T Y X B : Finset ι}

private theorem dir_sub (h : G.Sub J) (d : DSepDir J T Y X) : DSepDir G T Y X := by
  let A := ancestors G (T ∪ Y ∪ X)
  let L := ancestors J (T ∪ Y ∪ X)
  have sub : A ⊆ L := by
    intro i hi
    exact anc_ind (G := G) (S := T ∪ Y ∪ X) (· ∈ L)
      (fun _ hj => anc_seed _ _ hj) (fun k hk _ he => anc_parent hk (h k he)) i hi
  apply Finset.disjoint_of_subset_left _ d
  intro i hi
  refine reach_ind (G := G) (A := A) (Z := X) (X := T) (· ∈ reach J L X T)
    (fun _ hj => reach_seed _ _ _ _ hj) ?_ i hi
  rintro j hj k hk ⟨hjA, hkA, ha⟩
  refine reach_step hj hk ⟨sub hjA, sub hkA, ?_⟩
  rcases ha with e | e | ⟨c, hc, h1, h2⟩
  · exact Or.inl (h j e)
  · exact Or.inr (Or.inl (h k e))
  · exact Or.inr (Or.inr ⟨c, sub hc, h c h1, h c h2⟩)

private theorem sep_sub (h : G.Sub J) (d : DSep J T Y X) : DSep G T Y X :=
  ⟨dir_sub h d.1, dir_sub h d.2⟩

-- All ancestors of T are reachable from T in the graph without its outgoing edges.
private theorem no_reverse (d : DSep (under G T) T B ∅) :
    Disjoint B (ancestors G T) := by
  let K := under G T
  let A := ancestors K (T ∪ B ∪ ∅)
  let R := reach K A ∅ T
  have start : ∀ i ∈ T, i ∈ A ∧ i ∈ R := fun i hi =>
    ⟨anc_seed _ _ (mem_union_left _ (mem_union_left _ hi)),
     reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hi, notMem_empty _⟩)⟩
  have hreach : ∀ i ∈ ancestors G T, i ∈ A ∧ i ∈ R := by
    apply anc_ind _ start
    intro i hi j he
    by_cases hj : j ∈ T
    · exact start j hj
    have he' : j ∈ K i := mem_sdiff.mpr ⟨he, hj⟩
    have hjA : j ∈ A := anc_parent hi.1 he'
    exact ⟨hjA, reach_step hi.2 (notMem_empty _) ⟨hi.1, hjA, Or.inl he'⟩⟩
  exact disjoint_left.mpr fun i hb hi =>
    disjoint_left.mp d.1 (hreach i hi).2 (mem_sdiff.mpr ⟨hb, notMem_empty _⟩)

-- Incoming edges of T are cut. No child of T is in the ancestral graph
-- for T, Y and the already intervened roots X.
private theorem sep_nonanc (hn : Disjoint T (ancestors G Y)) (hx : ∀ i ∈ X, G i = ∅) :
    DSep (bar G T) T Y X := by
  let K := bar G T
  let A := ancestors K (T ∪ Y ∪ X)
  have edge {i j : ι} (e : j ∈ K i) : i ∉ T ∧ j ∈ G i := by
    by_cases hi : i ∈ T <;> simp [K, bar, hi] at e ⊢
    exact e
  have ha : ∀ i ∈ A, i ∈ T ∨ i ∈ X ∨ i ∈ ancestors G Y := by
    apply anc_ind
    · intro i hi
      rcases mem_union.mp hi with h | h
      · rcases mem_union.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (anc_seed G _ h))
      · exact Or.inr (Or.inl h)
    intro i hi j hj
    obtain ⟨hit, he⟩ := edge hj
    rcases hi with h | h | h
    · exact (hit h).elim
    · rw [hx i h] at he
      exact (notMem_empty _ he).elim
    · exact Or.inr (Or.inr (anc_parent h he))
  have noChild : ∀ i ∈ A, ∀ j ∈ K i, j ∉ T := by
    intro i hi j hj ht
    obtain ⟨hit, he⟩ := edge hj
    rcases ha i hi with h | h | h
    · exact hit h
    · rw [hx i h] at he
      exact notMem_empty _ he
    · exact disjoint_left.mp hn ht (anc_parent h he)
  apply cut_sep (· ∈ T) (fun _ h => h)
    (fun _ hy ht => disjoint_left.mp hn ht (anc_seed G _ hy))
  rintro i hi j _ ⟨_, hj, e | e | ⟨c, hc, e, _⟩⟩
  · exact ((edge e).1 hi).elim
  · exact (noChild j hj i e hi).elim
  · exact (noChild c hc i e hi).elim

end GraphBlocks

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {X Y Z T W U E L A B : Finset ι}

-- Work with functions of whole assignments, including inside the copy sum.
private def p (U E : Finset ι) := cond M.joint U E
private def q (X U E : Finset ι) (x : ∀ i, V i) := cond (M.doJoint X x) U E x

private def mix (W : Finset ι) (weight f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off W x, weight z * f z

private theorem p_fixed (hWU : Disjoint W U) (hWE : Disjoint W E)
    {x z : ∀ i, V i} (hz : z ∈ off W x) : p M U E z = p M U E x :=
  cond_congr _ _ _ (fixed_off (disjoint_union_right.mpr ⟨hWU, hWE⟩) hz)

private theorem p_total (hWU : Disjoint W U) (hWE : Disjoint W E) :
    mix W (p M W E) (p M U (W ∪ E)) = p M U E :=
  funext (total M hWU hWE)

private theorem total_empty (hWU : Disjoint W U) :
    mix W (p M W ∅) (p M U W) = p M U ∅ := by
  simpa only [union_empty] using p_total M hWU (disjoint_empty_right W)

private theorem p_skip (hWE : Disjoint W E) (hWU : Disjoint W U) (hWL : Disjoint W L) :
    mix W (p M W E) (p M U L) = p M U L := by
  funext x
  unfold mix
  have hone : ∑ z ∈ off W x, p M W E z = 1 := weights_one M hWE x
  calc
    _ = ∑ z ∈ off W x, p M W E z * p M U L x := by
      refine sum_congr rfl fun z hz => ?_
      rw [p_fixed M hWU hWL hz]
    _ = _ := by rw [← Finset.sum_mul, hone, one_mul]

private theorem mix_flat (hWU : Disjoint W U) (hUE : Disjoint U E)
    (f g : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    mix W (p M W E) (mix U f g) x =
      ∑ z ∈ off (W ∪ U) x, p M W E z * (f z * g z) := by
  rw [sum_off_union hWU]
  refine sum_congr rfl fun z _ => ?_
  rw [mix, Finset.mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [p_fixed M hWU.symm hUE hu]

private theorem mix_split (hWU : Disjoint W U) (hWE : Disjoint W E)
    (f : (∀ i, V i) → ℝ) :
    mix (W ∪ U) (p M (W ∪ U) E) f =
      mix U (p M U E) (mix W (p M W (U ∪ E)) f) := by
  funext x
  rw [mix_flat M hWU.symm hWE, union_comm U W]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, mul_comm (p M U E z)]
  exact congrArg (· * f z) (chain_sets M W U E z).symm

-- The outer weight ignores the inner block. The final factor ignores
-- the outer block, so we may average the middle weight first.
private theorem mix_swap (middle : (∀ i, V i) → ℝ) (hWU : Disjoint W U)
    (hUE : Disjoint U E) (hWY : Disjoint W Y) (hWL : Disjoint W L) :
    mix W (p M W E) (mix U middle (p M Y L)) =
      mix U (mix W (p M W E) middle) (p M Y L) := by
  funext x
  rw [mix_flat M hWU hUE, union_comm W U, sum_off_union hWU.symm]
  refine sum_congr rfl fun z _ => ?_
  rw [mix, Finset.sum_mul]
  refine sum_congr rfl fun u hu => ?_
  rw [p_fixed M hWY hWL hu, mul_assoc]

private theorem mix_comm (hWU : Disjoint W U) (hUE : Disjoint U E)
    (hWL : Disjoint W L) (f : (∀ i, V i) → ℝ) :
    mix W (p M W E) (mix U (p M U L) f) =
      mix U (p M U L) (mix W (p M W E) f) := by
  funext x
  rw [mix_flat M hWU hUE, mix_flat M hWU.symm hWL, union_comm W U]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem q_total (hWX : Disjoint W X) (hWY : Disjoint W Y) :
    mix W (q M X W ∅) (q M X Y W) = q M X Y ∅ := by
  funext x
  have he : ∀ z ∈ off W x, M.doJoint X z = M.doJoint X x :=
    fun _ hz => M.doJoint_congr X (fixed_off hWX hz)
  have h : Disjoint W (Y ∪ ∅) := by simpa using hWY
  have hp : ∀ z ∈ off W x, 0 < marg (M.doJoint X x) (W ∪ ∅) z := by
    intro z hz
    rw [← he z hz]
    exact M.marg_doJoint_pos _ _ _
  unfold q mix
  rw [← total_off _ h x hp, union_empty]
  refine sum_congr rfl fun z hz => ?_
  simp only [he z hz]

private def expr (T Y A B : Finset ι) :=
  mix B (p M B T) (mix A (p M A B) (mix T (p M T A) (p M Y (T ∪ B))))

private theorem expr_swap (htA : Disjoint T A) (htB : Disjoint T B)
    (hAY : Disjoint A Y) (hAB : Disjoint A B) :
    expr M T Y A B =
      mix B (p M B T) (mix T (mix A (p M A B) (p M T A)) (p M Y (T ∪ B))) := by
  unfold expr
  rw [mix_swap M _ htA.symm htB hAY (disjoint_union_right.mpr ⟨htA.symm, hAB⟩)]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem indep (hZU : Disjoint Z U) (hZE : Disjoint Z E) (hUE : Disjoint U E)
    (d : DSep G Z U E) :
    p M U (Z ∪ E) = p M U E :=
  funext (obs_rule1 M dc hG hZU.symm hUE hZE d.symm)

private theorem indep0 (hZU : Disjoint Z U) (d : DSep G Z U ∅) :
    p M U Z = p M U ∅ := by
  simpa only [union_empty] using
    indep M dc hG hZU (disjoint_empty_right _) (disjoint_empty_right _) d

private theorem mix_average (hTA : Disjoint T A) (hYA : Disjoint Y A)
    (hTW : Disjoint T W) (hYW : Disjoint Y W) (hAW : Disjoint A W)
    (hs : DSep G T A W ∨ DSep G Y A W) :
    mix A (p M A (T ∪ W)) (p M Y (A ∪ W)) = p M Y W :=
  funext (average M dc hG hTA hYA hTW hYW hAW hs)

private theorem copy_marginal (hta : Disjoint T A) (hba : Disjoint B A)
    (d : DSep G T A ∅ ∨ DSep G B A ∅) :
    mix A (p M A B) (p M T A) = p M T ∅ := by
  simpa only [union_empty] using mix_average M dc hG hba hta
    (disjoint_empty_right _) (disjoint_empty_right _) (disjoint_empty_right _) d.symm

private theorem copy_conditional (hta : Disjoint T A) (hba : Disjoint B A)
    (htb : Disjoint T B) (d : DSep G T B A) :
    mix A (p M A B) (p M T A) = p M T B := by
  rw [← indep M dc hG htb.symm hba hta d.symm, union_comm B A]
  exact p_total M hta.symm hba.symm

private theorem observe (hZY : Disjoint Z Y) (hZE : Disjoint Z E) (hYE : Disjoint Y E)
    (hXZ : Disjoint X Z) (hXY : Disjoint X Y) (hXE : Disjoint X E)
    (d : DSep (under (bar G X) Z) Z Y (X ∪ E)) :
    q M X Y (Z ∪ E) = q M (X ∪ Z) Y E := by
  funext x
  exact dc.rule2 G hG M X Y Z E x x (fun _ _ => rfl)
    hXY hXZ hXE hZY.symm hYE hZE d.symm

omit dc hG in
private theorem q_empty (Y E : Finset ι) : q M ∅ Y E = p M Y E := by
  funext x
  simp only [q, p, Model.doJoint_empty]

private theorem observe_empty (hZY : Disjoint Z Y) (hZE : Disjoint Z E)
    (hYE : Disjoint Y E) (d : DSep (under G Z) Z Y E) :
    p M Y (Z ∪ E) = q M Z Y E := by
  simpa only [q_empty, empty_union] using
    observe M dc hG hZY hZE hYE (disjoint_empty_left _) (disjoint_empty_left _)
      (disjoint_empty_left _) (by simpa using d)

private theorem observe0 (hZY : Disjoint Z Y) (d : DSep (under G Z) Z Y ∅) :
    p M Y Z = q M Z Y ∅ := by
  simpa only [union_empty] using
    observe_empty M dc hG hZY (disjoint_empty_right _) (disjoint_empty_right _) d

private theorem drop_do (hZY : Disjoint Z Y) (hXZ : Disjoint X Z) (hXY : Disjoint X Y)
    (hn : Disjoint Z (ancestors (bar G X) Y)) :
    q M (X ∪ Z) Y ∅ = q M X Y ∅ := by
  have ds := sep_nonanc (X := X) hn (fun i hi => by simp [bar, hi])
  funext x
  exact dc.rule3 G hG M X Y Z ∅ x x (fun _ _ => rfl)
    hXY hXZ (by simp) hZY.symm (by simp) (by simp) (by simpa using ds.symm)

private theorem no_effect (hZY : Disjoint Z Y) (hn : Disjoint Z (ancestors G Y)) :
    q M Z Y ∅ = p M Y ∅ := by
  simpa only [q_empty, empty_union] using
    drop_do M dc hG hZY (disjoint_empty_left _) (disjoint_empty_left _) (by simpa using hn)

-- The mediator may be a whole block. Under do(B), T has its marginal law.
private theorem front_door (hty : Disjoint T Y) (htb : Disjoint T B) (hby : Disjoint B Y)
    (hn : Disjoint T (ancestors (bar G B) Y))
    (ht : DSep (under G T) T B ∅)
    (hb : DSep (under G B) B Y T) :
    mix B (p M B T) (mix T (p M T ∅) (p M Y (T ∪ B))) = q M T Y ∅ := by
  have sub : (under (bar G T) B).Sub (under G B) := by
    intro i
    by_cases hi : i ∈ T <;> simp [under, bar, hi]
  have doB : mix T (p M T ∅) (p M Y (T ∪ B)) = q M B Y ∅ := by
    rw [union_comm T B, observe_empty M dc hG hby htb.symm hty.symm hb,
      ← no_effect M dc hG htb.symm (no_reverse ht)]
    exact q_total M htb hty
  have doT : q M T Y B = q M B Y ∅ := by
    have e := observe M dc hG hby (disjoint_empty_right _) (disjoint_empty_right _)
      htb hty (disjoint_empty_right _) (by simpa using sep_sub sub hb)
    rw [union_empty, union_comm T B] at e
    exact e.trans (drop_do M dc hG hty htb.symm hby hn)
  rw [doB, ← doT, observe0 M dc hG htb ht]
  exact q_total M htb.symm hby

omit dc hG in
private theorem copy_averaged (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (hba : Disjoint B A) (hby : Disjoint B Y) :
    mix B (p M B ∅) (mix T (mix A (p M A B) (p M T A)) (p M Y T)) = p M Y ∅ := by
  rw [mix_swap M _ htb.symm (disjoint_empty_right _) hby htb.symm,
    mix_swap M _ hba (disjoint_empty_right _) htb.symm hba,
    total_empty M hba, total_empty M hta.symm, total_empty M hty]

-- The five alternatives of the direct criterion.
private theorem direct (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (hay : Disjoint A Y) (hba : Disjoint B A) (hby : Disjoint B Y)
    (hc :
      (DSep G T Y B ∧ DSep (under G T) T Y ∅) ∨
      ((DSep G T A ∅ ∨ DSep G B A ∅) ∧
       Disjoint T (ancestors (bar G B) Y) ∧ DSep (under G T) T B ∅ ∧ DSep (under G B) B Y T) ∨
      (Disjoint T (ancestors G Y) ∧ DSep G T B A ∧ DSep G B Y ∅) ∨
      (Disjoint T (ancestors G Y) ∧ (DSep G T A ∅ ∨ DSep G B A ∅) ∧
        (DSep G T B ∅ ∨ DSep G B Y T)) ∨
      (Disjoint T (ancestors G Y) ∧ DSep G T B ∅ ∧ DSep G B Y T)) :
    expr M T Y A B = q M T Y ∅ := by
  have swap := expr_swap M hta htb hay hba.symm
  have by_given_t (h : DSep G B Y T) : p M Y (T ∪ B) = p M Y T := by
    rw [union_comm]
    exact indep M dc hG hby htb.symm hty.symm h
  rcases hc with ⟨h1, h2⟩ | ⟨ha, hn, ht, hb⟩ | ⟨hn, ht, hb⟩ | ⟨hn, ha, hor⟩ | ⟨hn, ht, hb⟩
  · have e := indep M dc hG hty htb hby.symm h1
    rw [expr, e, p_skip M hta hty htb, p_skip M hba.symm hay hba.symm,
        ← e, union_comm T B, p_total M hby htb.symm]
    exact observe0 M dc hG hty h2
  · rw [swap, copy_marginal M dc hG hta hba ha]
    exact front_door M dc hG hty htb hby hn ht hb
  · rw [no_effect M dc hG hty hn, swap, copy_conditional M dc hG hta hba htb ht,
        p_total M hty htb, indep0 M dc hG hby hb]
    exact p_skip M htb.symm hby (disjoint_empty_right _)
  · rw [no_effect M dc hG hty hn, swap, copy_marginal M dc hG hta hba ha]
    rcases hor with ht | hb
    · rw [indep0 M dc hG htb ht, ← indep0 M dc hG htb.symm ht.symm, p_total M hty htb]
      exact total_empty M hby
    · rw [by_given_t hb, total_empty M hty]
      exact p_skip M htb.symm hby (disjoint_empty_right _)
  · rw [no_effect M dc hG hty hn, swap, indep0 M dc hG htb ht, by_given_t hb]
    exact copy_averaged M hty hta htb hba hby

end

section Locality
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) {W U E : Finset ι}

-- Transport the inner assignments to the same values of U while
-- changing only the coordinates in W.
private theorem mix_fixed (hWU : Disjoint W U) (hWE : Disjoint W E)
    {f : (∀ i, V i) → ℝ} (hf : ∀ {z x}, z ∈ off W x → f z = f x)
    {z x : ∀ i, V i} (hz : z ∈ off W x) :
    mix U (p M U E) f z = mix U (p M U E) f x := by
  let put (q r : ∀ i, V i) := fun i => if i ∈ U then r i else q i
  have mem (q r : ∀ i, V i) : put q r ∈ off U q :=
    mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩
  have inv (q r v : ∀ i, V i) (hv : v ∈ off U q) : put q (put r v) = v := by
    funext i
    by_cases hi : i ∈ U
    · simp [put, hi]
    simp [put, hi, off_eq hv i hi]
  unfold mix
  refine sum_nbij' (put x) (put z) (fun v _ => mem x v) (fun v _ => mem z v)
    (inv z x) (inv x z) ?_
  intro v hv
  have hv' : v ∈ off W (put x v) := by
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    by_cases hit : i ∈ U
    · simp [put, hit]
    rw [off_eq hv i hit, off_eq hz i hi]
    exact (ite_eq_right hit).symm
  rw [p_fixed M hWU hWE hv', hf hv']

private theorem mix_ignore (hWE : Disjoint W E)
    {f : (∀ i, V i) → ℝ} (hf : ∀ {z x}, z ∈ off W x → f z = f x) :
    mix W (p M W E) f = f := by
  funext x
  have hone : ∑ z ∈ off W x, p M W E z = 1 := weights_one M hWE x
  unfold mix
  conv_rhs => rw [← one_mul (f x), ← hone, Finset.sum_mul]
  exact sum_congr rfl fun z hz => congrArg _ (hf hz)

end Locality

section Removals
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
variable {T Y A B W : Finset ι}
include dc hG

-- After moving the A sum into the weight of the copy, the rule for
-- removing W from A is precisely the conditional averaging identity.
private theorem removeA (htA : Disjoint T A) (htB : Disjoint T B)
    (hAY : Disjoint A Y) (hAB : Disjoint A B)
    (hWT : Disjoint W T) (hWY : Disjoint W Y) (hWA : Disjoint W A) (hWB : Disjoint W B)
    (d : DSep G B W A ∨ DSep G T W A) :
    expr M T Y (W ∪ A) B = expr M T Y A B := by
  rw [expr_swap M (disjoint_union_right.mpr ⟨hWT.symm, htA⟩) htB
        (disjoint_union_left.mpr ⟨hWY, hAY⟩) (disjoint_union_left.mpr ⟨hWB, hAB⟩),
      expr_swap M htA htB hAY hAB, mix_split M hWA hWB,
      union_comm A B, mix_average M dc hG hWB.symm hWT.symm hAB.symm htA hWA d]

-- Recover the outcome conditional by cancelling the positive treatment
-- factor in the joint conditional of treatment and outcome.
private theorem drop_joint (hWT : Disjoint W T) (hWY : Disjoint W Y)
    (hWB : Disjoint W B) (htB : Disjoint T B) (hYB : Disjoint Y B)
    (dt : DSep G T W B) (dj : DSep G (T ∪ Y) W B) :
    p M Y (W ∪ (T ∪ B)) = p M Y (T ∪ B) := by
  have et := obs_rule1 M dc hG hWT.symm htB hWB dt
  have ej := obs_rule1 M dc hG (disjoint_union_left.mpr ⟨hWT.symm, hWY.symm⟩)
    (disjoint_union_left.mpr ⟨htB, hYB⟩) hWB dj
  funext z
  have e := chain M T Y (W ∪ B) z
  rw [union_left_comm T W B, et z, ej z, ← chain M T Y B z] at e
  exact mul_left_cancel₀ (div_ne_zero (marg_ne M _ z) (marg_ne M _ z)) e

-- If Y ignores W, we need only eliminate W from the distribution
-- of A. Either independence in d permits this averaging.
private theorem removeB_ignore (htA : Disjoint T A) (htB : Disjoint T B)
    (hAY : Disjoint A Y) (hAB : Disjoint A B)
    (hWT : Disjoint W T) (hWY : Disjoint W Y) (hWA : Disjoint W A) (hWB : Disjoint W B)
    (d : DSep G T W B ∨ DSep G A W B)
    (e : p M Y (W ∪ (T ∪ B)) = p M Y (T ∪ B)) :
    expr M T Y A (W ∪ B) = expr M T Y A B := by
  rw [expr_swap M htA (disjoint_union_right.mpr ⟨hWT.symm, htB⟩) hAY
        (disjoint_union_right.mpr ⟨hWA.symm, hAB⟩),
      expr_swap M htA htB hAY hAB, union_left_comm T W B, e, mix_split M hWB hWT,
      union_comm B T]
  -- W's weight can depend on the *outer* treatment. Only when it is
  -- independent of treatment may we swap W with the treatment copy.
  rcases d with dt | da
  · rw [indep M dc hG hWT.symm htB hWB dt,
        mix_swap M _ hWT htB hWY (disjoint_union_right.mpr ⟨hWT, hWB⟩),
        mix_swap M _ hWA hAB hWT hWA, p_total M hWA hWB]
  · rw [indep M dc hG hWA hWB hAB da.symm]
    rw [← mix_swap M _ htA.symm htB hAY (disjoint_union_right.mpr ⟨htA.symm, hAB⟩)]
    congr 1
    apply mix_ignore M (disjoint_union_right.mpr ⟨hWT, hWB⟩)
    exact mix_fixed M hWA hWB
      (mix_fixed M hWT hWA (p_fixed M hWY (disjoint_union_right.mpr ⟨hWT,hWB⟩)))

private theorem removeB (htY : Disjoint T Y) (htA : Disjoint T A)
    (htB : Disjoint T B) (hAY : Disjoint A Y) (hAB : Disjoint A B) (hYB : Disjoint Y B)
    (hWT : Disjoint W T) (hWY : Disjoint W Y) (hWA : Disjoint W A) (hWB : Disjoint W B)
    (d : (DSep G A W B ∧ DSep G T W B) ∨
         (DSep G A W B ∧ DSep G Y W (T ∪ B)) ∨
         (DSep G T W B ∧ DSep G (T ∪ Y) W B) ∨
         (DSep G T W B ∧ DSep G Y W (T ∪ B))) :
    expr M T Y A (W ∪ B) = expr M T Y A B := by
  have ignore := removeB_ignore M dc hG htA htB hAY hAB hWT hWY hWA hWB
  have dropY := indep M dc hG hWY (disjoint_union_right.mpr ⟨hWT, hWB⟩)
    (disjoint_union_right.mpr ⟨htY.symm, hYB⟩)
  rcases d with ⟨da, dt⟩ | ⟨da, dy⟩ | ⟨dt, dj⟩ | ⟨dt, dy⟩
  · -- Move W through both sums and average the outcome at the copy.
    have et := indep M dc hG hWT.symm htB hWB dt
    rw [expr, expr, mix_split M hWB hWT, union_comm B T, et,
      indep M dc hG hWA hWB hAB da.symm, mix_comm M hWA hAB hWB,
      mix_comm M hWT htB hWA, ← et, union_left_comm T W B,
      p_total M hWY (disjoint_union_right.mpr ⟨hWT, hWB⟩)]
  · exact ignore (.inr da) (dropY dy.symm)
  · exact ignore (.inl dt) (drop_joint M dc hG hWT hWY hWB htB hYB dt dj)
  · exact ignore (.inl dt) (dropY dy.symm)

end Removals

section BindingProof
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

-- Separate the outer sum, leaving the inner treatment copy bound locally.
private theorem eval_expr {V : Fin n → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] (M : Model G V) (hR : Binding R t y) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = expr M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob]
  rw [expr, mix_flat M (hR.disjoint 3 2 (by decide)) (hR.disjoint 2 0 (by decide)),
    union_comm (R 3) (R 2)]
  refine Finset.sum_congr rfl fun z _ => ?_
  exact mul_left_comm _ _ _

private theorem direct_binding (dc : DoCalculusAll) (hG : Acyclic G)
    (hR : Binding R t y) (hc : C.sets n G R)
    (card : Fin n → ℕ) (M : Model G fun i => Fin (card i)) (x : ∀ i, Fin (card i)) :
    expr M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  rw [M.effect_eq_cond hG, ← hR.treatment, ← hR.outcome]
  refine congrFun (direct M (dc n card) hG (hR.disjoint 0 1 (by decide))
    (hR.disjoint 0 2 (by decide)) (hR.disjoint 0 3 (by decide))
    (hR.disjoint 2 1 (by decide)) (hR.disjoint 3 2 (by decide))
    (hR.disjoint 3 1 (by decide)) ?_) x
  simp only [Crit.sets, C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
    not_exists, not_and, disjoint_left] at hc ⊢
  exact hc

-- Regroup B as the first block, leaving the second one empty.
private theorem via17 (dc : DoCalculusAll) (hG : Acyclic G) (hR : Binding R t y)
    (hw : W_1.HoldsSets G R)
    (hp : (C_1.pruned D_1) n G (regroup ![[0], [1], [3], []] R))
    (card : Fin n → ℕ) (M : Model G fun i => Fin (card i)) (x : ∀ i, Fin (card i)) :
    expr M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  let S := regroup ![[0], [1], [3], []] R
  have e0 : S 0 = R 0 := by change roleUnion R [0] = _; simp [roleUnion]
  have e1 : S 1 = R 1 := by change roleUnion R [1] = _; simp [roleUnion]
  have e2 : S 2 = R 3 := by change roleUnion R [3] = _; simp [roleUnion]
  have e3 : S 3 = ∅ := by change roleUnion R [] = _; simp [roleUnion]
  let r : Fin 4 → Fin 4 := ![0, 1, 3, 2]
  have hr : ∀ i j, i ≠ j → r i ≠ r j := by decide
  have sub (i : Fin 4) : S i ⊆ R (r i) := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi with rfl | rfl | rfl | rfl
    · rw [e0]; exact Subset.rfl
    · rw [e1]; exact Subset.rfl
    · rw [e2]; exact Subset.rfl
    · rw [e3]; exact empty_subset _
  have hs : Binding S t y := ⟨e0.trans hR.treatment, e1.trans hR.outcome,
    fun i j hij => disjoint_of_subset_left (sub i)
      (disjoint_of_subset_right (sub j) (hR.disjoint _ _ (hr _ _ hij)))⟩
  have he := identify17 dc hG hs hp card M x
  rw [e2, e3, union_empty] at he
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [expr_swap M (hR.disjoint 0 2 (by decide)) (hR.disjoint 0 3 (by decide))
        (hR.disjoint 2 1 (by decide)) (hR.disjoint 2 3 (by decide)),
      copy_marginal M (dc n card) hG (hR.disjoint 0 2 (by decide))
        (hR.disjoint 3 2 (by decide)) (.inl hw),
      hR.treatment, hR.outcome, singleton_union]
  exact he

-- Under W_2 the copy has conditional law P(T | B). Summing it out
-- leaves the adjustment formula over B.
private theorem via14 (dc : DoCalculusAll) (hG : Acyclic G) (hR : Binding R t y)
    (hw : W_2.HoldsSets G R)
    (hp : (C_2.pruned D_2) n G (regroup ![[0], [1], [3]] R))
    (card : Fin n → ℕ) (M : Model G fun i => Fin (card i)) (x : ∀ i, Fin (card i)) :
    expr M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  let S := regroup ![[0], [1], [3]] R
  have e0 : S 0 = R 0 := by change roleUnion R [0] = _; simp [roleUnion]
  have e1 : S 1 = R 1 := by change roleUnion R [1] = _; simp [roleUnion]
  have e2 : S 2 = R 3 := by change roleUnion R [3] = _; simp [roleUnion]
  let r : Fin 3 → Fin 4 := ![0, 1, 3]
  have hr : ∀ i j, i ≠ j → r i ≠ r j := by decide
  have eq (i : Fin 3) : S i = R (r i) := by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl
    · exact e0
    · exact e1
    · exact e2
  have hs : Binding S t y := ⟨e0.trans hR.treatment, e1.trans hR.outcome,
    fun i j hij => by rw [eq i, eq j]; exact hR.disjoint _ _ (hr _ _ hij)⟩
  have he := identify14 dc hG hs hp card M x
  rw [e0, e1, e2] at he
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  rw [expr_swap M (hR.disjoint 0 2 (by decide)) (hR.disjoint 0 3 (by decide))
        (hR.disjoint 2 1 (by decide)) (hR.disjoint 2 3 (by decide)),
      copy_conditional M (dc n card) hG (hR.disjoint 0 2 (by decide))
        (hR.disjoint 3 2 (by decide)) (hR.disjoint 0 3 (by decide)) hw,
      p_total M (hR.disjoint 0 1 (by decide)) (hR.disjoint 0 3 (by decide))]
  exact he

end BindingProof

private theorem removal {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (dc : DoCalculus (Fin n) V) (hG : Acyclic G) (M : Model G V)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    expr M (R 0) (R 1) (R 2) (R 3) =
      expr M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) := by
  have hs := binding_remove hR i v
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change v ∈ R 2 at hv
    let A := R 2 \ {v}
    have he : R 2 = {v} ∪ A := by
      rw [show A = R 2 \ {v} from rfl, sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
    have hw (j : Fin 4) (hj : 2 ≠ j) : Disjoint {v} (R j) :=
      disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint 2 j hj)
    change expr M (R 0) (R 1) (R 2) (R 3) = expr M (R 0) (R 1) A (R 3)
    rw [he]
    refine removeA M dc hG (hs.disjoint 0 2 (by decide)) (hs.disjoint 0 3 (by decide))
      (hs.disjoint 2 1 (by decide)) (hs.disjoint 2 3 (by decide)) (hw 0 (by decide))
      (hw 1 (by decide)) (by simp [A]) (hw 3 (by decide)) ?_
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    exact hd
  · change v ∈ R 3 at hv
    let B := R 3 \ {v}
    have he : R 3 = {v} ∪ B := by
      rw [show B = R 3 \ {v} from rfl, sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
    have hw (j : Fin 4) (hj : 3 ≠ j) : Disjoint {v} (R j) :=
      disjoint_of_subset_left (singleton_subset_iff.mpr hv) (hR.disjoint 3 j hj)
    change expr M (R 0) (R 1) (R 2) (R 3) = expr M (R 0) (R 1) (R 2) B
    rw [he]
    refine removeB M dc hG (hs.disjoint 0 1 (by decide)) (hs.disjoint 0 2 (by decide))
      (hs.disjoint 0 3 (by decide)) (hs.disjoint 2 1 (by decide))
      (hs.disjoint 2 3 (by decide)) (hs.disjoint 1 3 (by decide))
      (hw 0 (by decide)) (hw 1 (by decide)) (hw 2 (by decide)) (by simp [B]) ?_
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
    exact hd

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hp card M x
  rw [eval_expr M hR]
  unfold H at hp
  induction hp with
  | base R hc =>
    rcases hc with hc | ⟨hw, hp⟩ | ⟨hw, hp⟩
    · exact direct_binding dc hG hR hc card M x
    · exact via17 dc hG hR hw hp card M x
    · exact via14 dc hG hR hw hp card M x
  | step R i v hv hd _ ih =>
    rw [removal (dc n card) hG M hR i v hv hd]
    exact ih (binding_remove hR i v)

end IdTheory.Discovered.Shape45

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape45.F IdTheory.Discovered.Shape45.H :=
  IdTheory.Discovered.Shape45.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape45.F IdTheory.Discovered.Shape45.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape45.sufficient

#print axioms IdTheory.Discovered.Shape45.sufficient
