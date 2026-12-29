import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape41

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: (({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (((({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {} in G))))). -/
def C : Crit 4 := (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0])))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [])))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({A} ⊥ {T} | {B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({T} ⊥ {Y} | {A, B} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [2, 3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_2 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_2 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.viaWhole W_2 ![[0], [1], [3]] (C_2.pruned D_2)))) D
-- Set version of the reduction target for step 1.
private def F17 : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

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
    (F17.bindSets R).eval M.joint x = value M t {y} (R 2 ∪ R 3) x := by
  have pair : ∀ z : ∀ j, V j, cond M.joint (R 2) (insert t (R 3)) z *
      cond M.joint (R 3) {t} z = cond M.joint (R 2 ∪ R 3) {t} z := by
    intro z
    simpa only [union_singleton] using chain_sets M (R 2) (R 3) {t} z
  simp only [F17, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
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

private theorem sufficient17 : Formula.SetSufficient F17 (C_1.pruned D_1) := by
  intro dc n G hG R t y hR hp
  change Crit.Pruned C_1 D_1 G R at hp
  induction hp with
  | base R hc =>
    intro card M x
    obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
    simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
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

-- Set version of the reduction target for step 2.
private def F14 : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) (.prob 1 {2})))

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

private theorem sufficient14 : Formula.SetSufficient F14 (C_2.pruned D_2) := by
  intro dc n G hG R t y hb hp card M x
  simp only [F14, Formula.bindSets, singleton_biUnion]
  change adjust M (R 0) (R 1) (R 2) x = M.effect t y x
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

section SetSeparation

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G K : Graph ι} {X Y Z U V W B : Finset ι} {t y : ι}

private theorem anc_sub (hg : G.Sub K) (h : X ⊆ Y) :
    ancestors G X ⊆ ancestors K Y := by
  exact anc_ind (fun i => i ∈ ancestors K Y)
    (fun i hi => anc_seed _ _ (h hi)) (fun i hi j hj => anc_parent hi (hg i hj))

-- The same reachability argument covers both edge deletion and weak union.
private theorem restrict_dir (hg : G.Sub K) (d : DSepDir K X Y Z)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hw : Z ⊆ W)
    (hs : U ∪ V ∪ W ⊆ X ∪ Y ∪ Z) : DSepDir G U V W := by
  let L := ancestors K (X ∪ Y ∪ Z)
  have ha := anc_sub hg hs
  have hm : ∀ i j, moralAdj G (ancestors G (U ∪ V ∪ W)) i j → moralAdj K L i j := by
    rintro i j ⟨hi, hj, he⟩
    refine ⟨ha hi, ha hj, ?_⟩
    rcases he with he | he | ⟨c, hc, h1, h2⟩
    · exact Or.inl (hg i he)
    · exact Or.inr (Or.inl (hg j he))
    · exact Or.inr (Or.inr ⟨c, ha hc, hg c h1, hg c h2⟩)
  have hr : reach G (ancestors G (U ∪ V ∪ W)) W U ⊆ reach K L Z X := by
    apply reach_ind (fun i => i ∈ reach K L Z X)
    · intro i hi
      obtain ⟨hi, hwi⟩ := mem_sdiff.mp hi
      exact reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hu hi, fun hz => hwi (hw hz)⟩)
    · exact fun i hi j hj he => reach_step hi (fun hz => hj (hw hz)) (hm i j he)
  exact Disjoint.mono hr (fun _ hj => mem_sdiff.mpr
    ⟨hv (mem_sdiff.mp hj).1, fun h => (mem_sdiff.mp hj).2 (hw h)⟩) d

private theorem sep_sub (hg : G.Sub K) (d : DSep K X Y Z) : DSep G X Y Z :=
  ⟨restrict_dir hg d.1 Subset.rfl Subset.rfl Subset.rfl Subset.rfl,
   restrict_dir hg d.2 Subset.rfl Subset.rfl Subset.rfl Subset.rfl⟩

private theorem weak_union (d : DSep G (X ∪ U) Y Z) : DSep G X Y (U ∪ Z) := by
  have eq : X ∪ Y ∪ (U ∪ Z) = X ∪ U ∪ Y ∪ Z := by
    rw [← union_assoc, union_assoc X Y U, union_comm Y U, ← union_assoc X U Y]
  have eq' : Y ∪ X ∪ (U ∪ Z) = Y ∪ (X ∪ U) ∪ Z := by
    rw [union_comm Y X, eq, union_comm _ Y]
  have hg : G.Sub G := fun _ => Subset.rfl
  exact ⟨restrict_dir hg d.1 subset_union_left Subset.rfl subset_union_right eq.subset,
    restrict_dir hg d.2 Subset.rfl subset_union_left subset_union_right eq'.subset⟩

-- An unconditioned separation excludes every directed path between the sets.
private theorem no_anc (d : DSep G X Y ∅) : Disjoint X (ancestors G Y) := by
  let L := ancestors G (Y ∪ X ∪ ∅)
  have ha : ∀ i ∈ ancestors G Y, i ∈ L ∧ i ∈ reach G L ∅ Y := by
    apply anc_ind
    · intro i hi
      exact ⟨anc_seed _ _ (mem_union_left _ (mem_union_left _ hi)),
        reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hi, notMem_empty _⟩)⟩
    · rintro i ⟨hi, hr⟩ j hj
      have hj' := anc_parent hi hj
      exact ⟨hj', reach_step hr (notMem_empty _) ⟨hi, hj', Or.inl hj⟩⟩
  exact disjoint_left.mpr fun i hi hj =>
    disjoint_left.mp d.2 (ha i hj).2 (mem_sdiff.mpr ⟨hi, notMem_empty _⟩)

-- Roots outside the ancestors of Y stay separated when other roots are fixed.
private theorem root_sep (hx : ∀ i ∈ X, G i = ∅) (hz : ∀ i ∈ Z, G i = ∅)
    (hn : Disjoint X (ancestors G Y)) : DSep G X Y Z := by
  have ha : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), G i = ∅ ∨ i ∈ ancestors G Y := by
    apply anc_ind
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · rcases mem_union.mp hi with hi | hi
        · exact Or.inl (hx i hi)
        · exact Or.inr (anc_seed _ _ hi)
      · exact Or.inl (hz i hi)
    · rintro i (hi|hi) j hj
      · simp [hi] at hj
      · exact Or.inr (anc_parent hi hj)
  have he : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), ∀ j ∈ X, j ∉ G i := by
    intro i hi j hj hji
    rcases ha i hi with e | h
    · simp [e] at hji
    · exact disjoint_left.mp hn hj (anc_parent h hji)
  apply cut_sep (fun i => i ∈ X) (fun _ hi => hi)
    (fun i hi => disjoint_left.mp hn.symm (anc_seed _ _ hi))
  rintro i hi j _ ⟨_, hj, h⟩
  rcases h with h | h | ⟨c, hc, h, _⟩
  · simp [hx i hi] at h
  · exact (he j hj i hi h).elim
  · exact (he c hc i hi h).elim

omit [Fintype ι] in
private theorem bar_sub (G : Graph ι) (X : Finset ι) : (bar G X).Sub G := by
  intro i
  by_cases hi : i ∈ X <;> simp [bar, hi]

private theorem bar_sep (hn : Disjoint X (ancestors G Y)) :
    DSep (bar G X) X Y ∅ :=
  root_sep (fun i hi => by simp [bar, hi]) (by simp)
    (disjoint_of_subset_right (anc_sub (bar_sub G X) Subset.rfl) hn)

private theorem back_sep (q : DSep (under G {t}) {t} B ∅) :
    DSep (bar G B) B {t} ∅ := by
  apply bar_sep
  have hs : ancestors G {t} ⊆ ancestors (under G {t}) {t} := by
    apply anc_ind (fun i => i ∈ ancestors (under G {t}) {t})
    · exact fun _ hi => anc_seed _ _ hi
    · intro i hi j hj
      by_cases e : j ∈ ({t} : Finset ι)
      · exact anc_seed _ _ e
      · exact anc_parent hi (mem_sdiff.mpr ⟨hj, e⟩)
  exact disjoint_of_subset_right hs (no_anc q.symm)

private theorem mediation_sep (d : DSep (bar G (insert t B)) {t} {y} ∅)
    (h : DSep G {t} B ∅ ∨ DSep G B {y} ∅) : DSep (bar G {t}) {t} {y} ∅ := by
  apply bar_sep
  let L := ancestors (bar G (insert t B)) {y}
  have ht : t ∉ L := disjoint_singleton_left.mp (no_anc d)
  have inv : ∀ i ∈ ancestors G {y}, i ∈ L ∨
      (¬ Disjoint B (ancestors G {y}) ∧ i ∈ ancestors G B) := by
    apply anc_ind
    · exact fun _ hi => Or.inl (anc_seed _ _ hi)
    · rintro i (hi|⟨hb, hi⟩) j hj
      · by_cases e : i ∈ B
        · have hi' : i ∈ ancestors G {y} := anc_sub (bar_sub G _) Subset.rfl hi
          exact Or.inr ⟨fun hd => disjoint_left.mp hd e hi',
            anc_parent (anc_seed _ _ e) hj⟩
        · have ne : i ≠ t := fun eq => ht (eq ▸ hi)
          exact Or.inl (anc_parent hi (by simp [bar, ne, e, hj]))
      · exact Or.inr ⟨hb, anc_parent hi hj⟩
  apply disjoint_singleton_left.mpr
  intro ha
  obtain ⟨hb, htb⟩ := (inv _ ha).resolve_left ht
  rcases h with s | s
  · exact disjoint_singleton_left.mp (no_anc s) htb
  · exact hb (no_anc s)

end SetSeparation

section Averages

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {t : ι} {Y A B U Z E : Finset ι}

private theorem sum_off_union (h : Disjoint A B) (x : ∀ i, V i)
    (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ z ∈ off B x, ∑ w ∈ off A z, f w := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert v A hv ih =>
    obtain ⟨hvB, hd⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hv, hvB] : v ∉ A ∪ B)]
    simp only [sum_off_insert hv]
    exact ih hd (fun z => ∑ u : V v, f (Function.update z v u))

private noncomputable def mix (t : ι) (Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A B z *
    (cond M.joint B {t} z * avg M.joint t Y (A ∪ B) z)

private theorem mix_nested (hta : t ∉ A) (hab : Disjoint A B) (Y : Finset ι)
    (x : ∀ i, V i) :
    mix M t Y A B x = ∑ z ∈ off B x, cond M.joint B {t} z *
      ∑ w ∈ off A z, cond M.joint A B w * avg M.joint t Y (A ∪ B) w := by
  unfold mix
  rw [sum_off_union hab]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e := cond_congr M.joint B {t} (fixed_off
    (disjoint_union_right.mpr ⟨hab, disjoint_singleton_right.mpr hta⟩) hw)
  rw [e, mul_left_comm]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- Either pass the weight through the treatment sum using independence,
-- or use an outcome independent of U and sum the weights to one.
private theorem avg_elim (htu : t ∉ U) (htz : t ∉ Z)
    (hyu : Disjoint Y U) (hyz : Disjoint Y Z) (hty : t ∉ Y)
    (huz : Disjoint U Z) (hue : Disjoint U E)
    (h : (E = Z ∧ DSep G {t} U Z) ∨ DSep G Y U (insert t Z))
    (x : ∀ i, V i) :
    ∑ z ∈ off U x, cond M.joint U E z * avg M.joint t Y (U ∪ Z) z =
      avg M.joint t Y Z x := by
  have hd : Disjoint U (Y ∪ Z) := disjoint_union_right.mpr ⟨hyu.symm, huz⟩
  rcases h with ⟨rfl, h⟩ | h
  · rw [← avg_marg M.joint htu hd x]
    refine sum_congr rfl fun z _ => ?_
    unfold avg
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have eq := cond_congr M.joint U E (fixed_off
      (disjoint_singleton_left.mpr (by simp [htu, htz]) :
        Disjoint {t} (U ∪ E)) hw)
    have hind := obs_indep dc M hG htu htz huz h w
    rw [← eq, ← hind, ← union_insert, mul_left_comm, chain]
  · have hi := obs_rule1 M dc hG hyu (disjoint_insert_right.mpr ⟨hty, hyz⟩)
      (disjoint_insert_right.mpr ⟨htu, huz⟩) h
    have he : ∀ z ∈ off U x, avg M.joint t Y (U ∪ Z) z = avg M.joint t Y Z x := by
      intro z hz
      rw [union_insert] at hi
      simp only [avg, sum_off_one, hi]
      refine sum_congr rfl fun s _ => ?_
      have same : ∀ i ∈ insert t (Y ∪ Z),
          Function.update z t s i = Function.update x t s i := by
        intro i hi'
        by_cases e : i = t
        · subst i
          simp
        · rw [Function.update_of_ne e, Function.update_of_ne e]
          exact fixed_off hd hz i ((mem_insert.mp hi').resolve_left e)
      congr 1
      · apply cond_congr
        intro i hi'
        simp only [union_empty, mem_singleton] at hi'
        exact same i (mem_insert.mpr (Or.inl hi'))
      · apply cond_congr
        rw [union_insert]
        exact same
    calc
      _ = ∑ z ∈ off U x, cond M.joint U E z * avg M.joint t Y Z x := by
        exact sum_congr rfl fun z hz => by rw [he z hz]
      _ = _ := by rw [← sum_mul, weights_one M hue, one_mul]

private theorem reduce_a (hta : t ∉ A) (htb : t ∉ B) (hty : t ∉ Y)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G {t} A B ∨ DSep G Y A (B ∪ {t})) (x : ∀ i, V i) :
    mix M t Y A B x = value M t Y B x := by
  rw [mix_nested M hta hab]
  unfold value
  refine sum_congr rfl fun z _ => congrArg (cond M.joint B {t} z * ·) ?_
  rw [union_singleton] at h
  exact avg_elim M dc hG hta htb hya hyb hty hab hab
    (h.imp_left (fun he => ⟨rfl, he⟩)) z

private theorem reduce_t (hta : t ∉ A) (htb : t ∉ B) (hty : t ∉ Y)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G {t} Y (A ∪ B)) (x : ∀ i, V i) :
    mix M t Y A B x = adjust M {t} Y B x := by
  have ht : t ∉ A ∪ B := by simp [hta, htb]
  have hy := disjoint_union_right.mpr ⟨hya, hyb⟩
  rw [mix_nested M hta hab]
  simp only [adjust, avg_obs dc M hG hty ht hy h, obs_indep dc M hG hty ht hy h,
    total M hya.symm hab]

end Averages

section Direct

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) {t y : ι} {X Y B A : Finset ι}

-- Total probability under do(X), with the intervention read at each assignment.
private theorem post_total (hxb : Disjoint X B) (hyb : Disjoint Y B)
    (x : ∀ i, V i) :
    cond (M.doJoint X x) Y ∅ x =
      ∑ z ∈ off B x, cond (M.doJoint X z) B ∅ z * cond (M.doJoint X z) Y B z := by
  have he : ∀ z ∈ off B x, M.doJoint X z = M.doJoint X x :=
    fun z hz => M.doJoint_congr _ (fixed_off hxb.symm hz)
  have hd : Disjoint B (Y ∪ ∅) := by simpa using hyb.symm
  have hp : ∀ z ∈ off B x, 0 < marg (M.doJoint X x) (B ∪ ∅) z := by
    intro z hz
    rw [← he z hz]
    exact M.marg_doJoint_pos _ _ _
  rw [← total_off _ hd x hp]
  refine sum_congr rfl fun z hz => ?_
  rw [he z hz, union_empty]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem front_door (hty : t ∉ ({y} : Finset ι)) (htb : t ∉ B)
    (hyb : Disjoint {y} B) (d : DSep (bar G (insert t B)) {t} {y} ∅)
    (q : DSep (under G {t}) {t} B ∅) (r : DSep (under G B) B {y} {t})
    (x : ∀ i, V i) : value M t {y} B x = M.effect t y x := by
  have dtb : Disjoint {t} B := disjoint_singleton_left.mpr htb
  have dty : Disjoint ({t} : Finset ι) {y} := disjoint_singleton_left.mpr hty
  have r' : DSep (under (bar G {t}) B) B {y} {t} := by
    apply sep_sub _ r
    intro i j hj
    exact mem_sdiff.mpr ⟨bar_sub G {t} i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  have cut : bar (bar G B) {t} = bar G (insert t B) := by
    funext i
    by_cases h : i = t <;> simp [bar, h]
  have hd : DSep (bar (bar G B) {t}) {t} {y} B := by
    rw [cut]
    exact root_sep (by simp [bar]) (fun i hi => by simp [bar, hi]) (no_anc d)
  have step : ∀ z, cond (M.doJoint {t} z) {y} B z = cond (M.doJoint B z) {y} ∅ z := by
    intro z
    have h2 := dc.rule2 G hG M {t} {y} B ∅ z z (fun _ _ => rfl)
      dty dtb (by simp) hyb (by simp) (by simp) (by simpa using r'.symm)
    have h3 := dc.rule3 G hG M B {y} {t} ∅ z z (fun _ _ => rfl)
      hyb.symm dtb.symm (by simp) dty.symm (by simp) (by simp) (by simpa using hd.symm)
    rw [union_empty, union_comm, h3] at h2
    exact h2
  have pt : ∀ z, cond (M.doJoint B z) {t} ∅ z = cond M.joint {t} ∅ z := by
    intro z
    simpa only [empty_union, Model.doJoint_empty] using
      dc.rule3 G hG M ∅ {t} B ∅ z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) dtb (by simp) (by simp)
        (by simpa using (back_sep q).symm)
  have py : ∀ z, cond (M.doJoint B z) {y} {t} z = cond M.joint {y} (insert t B) z := by
    intro z
    simpa only [empty_union, Model.doJoint_empty, union_singleton] using
      (dc.rule2 G hG M ∅ {y} B {t} z z (fun _ _ => rfl)
        (by simp) (by simp) (by simp) hyb dty.symm dtb.symm (by simpa using r.symm)).symm
  rw [M.effect_eq_cond hG, post_total M dtb hyb]
  unfold value
  refine sum_congr rfl fun z _ => ?_
  rw [exchange dc M hG htb q z, step, post_total M dtb.symm dty.symm]
  simp only [avg, pt, py]

private theorem null_effect (hty : t ∉ ({y} : Finset ι)) (htb : t ∉ B)
    (hyb : Disjoint {y} B) (d : DSep (bar G (insert t B)) {t} {y} ∅)
    (h : DSep G {t} B ∅ ∨ DSep G B {y} ∅) (x : ∀ i, V i) :
    adjust M {t} {y} B x = M.effect t y x := by
  have hb := mediation_sep d h
  apply adjust_base M dc hG (disjoint_singleton_left.mpr hty)
    (disjoint_singleton_left.mpr htb) hyb _ x
  exact h.elim (fun e => .inl ⟨hb, e⟩) (fun e => .inr (.inl ⟨hb, e⟩))

private theorem direct (hty : t ∉ ({y} : Finset ι)) (hta : t ∉ A) (htb : t ∉ B)
    (hya : Disjoint {y} A) (hyb : Disjoint {y} B) (hab : Disjoint A B)
    (d : DSep (bar G (insert t B)) {t} {y} ∅)
    (hc : ((DSep G {t} A B ∨ DSep G {y} A (B ∪ {t})) ∧
        (DSep G {t} B ∅ ∨
          (DSep (under G {t}) {t} B ∅ ∧ DSep (under G B) B {y} {t}))) ∨
      (DSep G {t} {y} (A ∪ B) ∧ (DSep G {t} B ∅ ∨ DSep G B {y} ∅)))
    (x : ∀ i, V i) : mix M t {y} A B x = M.effect t y x := by
  rcases hc with ⟨kl, hs⟩ | ⟨hm, hn⟩
  · rw [reduce_a M dc hG hta htb hty hya hyb hab kl]
    rcases hs with s | ⟨q, r⟩
    · rw [← null_effect M dc hG hty htb hyb d (Or.inl s) x]
      unfold value adjust
      refine sum_congr rfl fun z _ => congrArg (cond M.joint B {t} z * ·) ?_
      have he : ∀ w, cond M.joint {t} (B ∪ ∅) w = cond M.joint {t} ∅ w :=
        obs_rule1 M dc hG (disjoint_singleton_left.mpr htb) (by simp) (by simp) s
      rw [← total M (disjoint_singleton_left.mpr hty) (disjoint_singleton_left.mpr htb) z]
      simp only [avg, singleton_union, union_empty] at he ⊢
      simp only [he]
    · exact front_door M dc hG hty htb hyb d q r x
  · rw [reduce_t M dc hG hta htb hty hya hyb hab hm]
    exact null_effect M dc hG hty htb hyb d hn x

end Direct

section Removal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
variable {t v : ι} {Y A B : Finset ι}

include dc hG

-- Pull the weight for the remaining A,B out of the sum over v.
private theorem remove_factor {A' B' E : Finset ι}
    (hty : t ∉ Y) (htv : t ≠ v) (htz : t ∉ A ∪ B) (hvy : v ∉ Y)
    (hvz : v ∉ A ∪ B) (hyz : Disjoint Y (A ∪ B))
    (he : A' ∪ B' = {v} ∪ (A ∪ B)) (hve : v ∉ E)
    (factor : ∀ z, cond M.joint A' B' z * cond M.joint B' {t} z =
      cond M.joint A B z * cond M.joint B {t} z * cond M.joint {v} E z)
    (h : (E = A ∪ B ∧ DSep G {t} {v} (A ∪ B)) ∨ DSep G Y {v} (insert t (A ∪ B)))
    (x : ∀ i, V i) : mix M t Y A' B' x = mix M t Y A B x := by
  have hd : Disjoint {v} (A ∪ B) := disjoint_singleton_left.mpr hvz
  have hvb := (disjoint_union_right.mp hd).2
  have hvt : Disjoint ({v} : Finset ι) {t} := by simp [htv.symm]
  unfold mix
  rw [he, sum_off_union hd]
  refine sum_congr rfl fun z _ => ?_
  have ha := avg_elim M dc hG (by simpa using htv : t ∉ ({v} : Finset ι)) htz
    (disjoint_singleton_right.mpr hvy) hyz hty hd (disjoint_singleton_left.mpr hve) h z
  rw [← mul_assoc, ← ha, mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e1 := cond_congr M.joint A B (fixed_off hd hw)
  have e2 := cond_congr M.joint B {t} (fixed_off (disjoint_union_right.mpr ⟨hvb, hvt⟩) hw)
  rw [← mul_assoc, factor, e1, e2, mul_assoc _ (cond M.joint {v} E w)]

private theorem remove_a (hty : t ∉ Y) (htv : t ≠ v) (htz : t ∉ A ∪ B)
    (hvy : v ∉ Y) (hvz : v ∉ A ∪ B) (hyz : Disjoint Y (A ∪ B))
    (h : DSep G {t} {v} (A ∪ B) ∨ DSep G Y {v} (insert t (A ∪ B)))
    (x : ∀ i, V i) : mix M t Y (insert v A) B x = mix M t Y A B x := by
  apply remove_factor M dc hG hty htv htz hvy hvz hyz (by rw [insert_union, singleton_union])
    hvz _ (h.imp_left fun e => ⟨rfl, e⟩)
  intro z
  rw [mul_right_comm, chain, union_singleton]

-- For B the weight of v initially conditions on t,B. If it can ignore t,
-- combine it with P(A | v,B) and factor in the opposite order.
private theorem remove_b (hty : t ∉ Y) (htv : t ≠ v) (htz : t ∉ A ∪ B)
    (hvy : v ∉ Y) (hvz : v ∉ A ∪ B) (hyz : Disjoint Y (A ∪ B))
    (hab : Disjoint A B)
    (h : (DSep G A {v} B ∧ DSep G Y {v} (insert t (A ∪ B))) ∨
      (DSep G {t} {v} B ∧ (DSep G {t} {v} (A ∪ B) ∨ DSep G Y {v} (insert t (A ∪ B)))))
    (x : ∀ i, V i) : mix M t Y A (insert v B) x = mix M t Y A B x := by
  obtain ⟨hva, hvb⟩ := not_or.mp (mt mem_union.mpr hvz)
  have htb : t ∉ B := fun e => htz (mem_union_right _ e)
  have he : A ∪ insert v B = {v} ∪ (A ∪ B) := by rw [union_insert, singleton_union]
  have w : ∀ z, cond M.joint (insert v B) {t} z =
      cond M.joint {v} (insert t B) z * cond M.joint B {t} z := by
    intro z
    simpa only [union_singleton, singleton_union] using (chain_sets M {v} B {t} z).symm
  rcases h with ⟨ha, hy⟩ | ⟨ht, hu⟩
  · have hv : v ∉ insert t B := by simp [htv.symm, hvb]
    apply remove_factor M dc hG hty htv htz hvy hvz hyz he hv _ (Or.inr hy)
    intro z
    rw [w, obs_indep dc M hG hva hvb hab ha.symm z]
    ring
  · apply remove_factor M dc hG hty htv htz hvy hvz hyz he hvz _
      (hu.imp_left fun e => ⟨rfl, e⟩)
    intro z
    have hind := obs_indep dc M hG (by simpa using htv : t ∉ ({v} : Finset ι))
      htb (disjoint_singleton_left.mpr hvb) ht z
    have re : cond M.joint A (insert v B) z * cond M.joint {v} B z =
        cond M.joint {v} (A ∪ B) z * cond M.joint A B z := by
      rw [chain_sets M {v} A B, union_comm {v} A]
      simpa only [singleton_union] using chain_sets M A {v} B z
    rw [w, hind, ← mul_assoc, re]
    ring

end Removal

section Bound

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem eval_mix (M : Model G V) (hr : Binding R t y) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = mix M t {y} (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob]
  rfl

-- The final two clauses both give T independent of v given A,B by weak union.
private theorem drop_b_sep (v : Fin n) (hr : Binding (remove R 1 v) t y)
    (hd : (D 1).HoldsSets G (isolateRole R 1 v)) :
    let A := remove R 1 v 2
    let B := remove R 1 v 3
    (DSep G A {v} B ∧ DSep G {y} {v} (insert t (A ∪ B))) ∨
      (DSep G {t} {v} B ∧
        (DSep G {t} {v} (A ∪ B) ∨ DSep G {y} {v} (insert t (A ∪ B)))) := by
  dsimp only
  simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
    roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, bar_empty, under_empty] at hd
  rw [← singleton_union, ← hr.treatment, ← hr.outcome]
  rcases hd with h | ⟨h, e⟩ | ⟨e, h⟩ | ⟨_, e, h⟩ | ⟨e, h, _⟩
  · exact .inl h
  · exact .inr ⟨e, .inl h⟩
  · exact .inr ⟨e, .inr h⟩
  · exact .inr ⟨e, .inl (weak_union h)⟩
  · exact .inr ⟨e, .inl (weak_union h)⟩

private theorem prune_step (dc : DoCalculus (Fin n) V) (M : Model G V) (hG : Acyclic G)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hr := binding_remove hR i v
  obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
  obtain ⟨he, hvz⟩ := union_remove hR i v hv
  rw [he, mem_insert, not_or] at htz
  rw [he, disjoint_insert_right] at hyz
  rw [eval_mix M hR, eval_mix M hr]
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · change v ∈ R 2 at hv
    have e : R 2 = insert v (remove R 0 v 2) := by
      change R 2 = insert v (R 2 \ {v})
      rw [sdiff_singleton_eq_erase, insert_erase hv]
    rw [e]
    exact remove_a M dc hG hty htz.1 htz.2 hyz.1 hvz hyz.2 (drop_sep 0 v hr hd) x
  · change v ∈ R 3 at hv
    have e : R 3 = insert v (remove R 1 v 3) := by
      change R 3 = insert v (R 3 \ {v})
      rw [sdiff_singleton_eq_erase, insert_erase hv]
    rw [e]
    exact remove_b M dc hG hty htz.1 htz.2 hyz.1 hvz hyz.2 (hr.disjoint 2 3 (by decide))
      (drop_b_sep v hr hd) x

private theorem main_case (dc : DoCalculus (Fin n) V) (M : Model G V) (hG : Acyclic G)
    (hR : Binding R t y) (hc : C.HoldsSets G R) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
  rw [mem_union, not_or] at htz
  rw [disjoint_union_right] at hyz
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hR.treatment, hR.outcome, singleton_union] at hc
  rw [eval_mix M hR]
  exact direct M dc hG hty htz.1 htz.2 hyz.1 hyz.2 (hR.disjoint 2 3 (by decide))
    hc.1 hc.2 x

end Bound

section Reductions

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem via_one (dc : DoCalculusAll) (hG : Acyclic G) (hR : Binding R t y)
    (hw : W_1.HoldsSets G R)
    (hc : (C_1.pruned D_1) n G (regroup ![[0], [1], [2], [3]] R)) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  have e : regroup ![[0], [1], [2], [3]] R = R := by
    funext i
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
    rcases hi with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [e] at hc
  intro card M x
  rw [← sufficient17 dc n G hG R t y hR hc card M x]
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hw
  have hind := obs_rule1 M (dc n card) hG (hR.disjoint 2 0 (by decide))
    (hR.disjoint 2 3 (by decide)) (hR.disjoint 0 3 (by decide)) hw
  simp only [F, F17, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, hind]

private theorem via_two (dc : DoCalculusAll) (hG : Acyclic G) (hR : Binding R t y)
    (hw : W_2.HoldsSets G R)
    (hc : (C_2.pruned D_2) n G (regroup ![[0], [1], [3]] R)) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  let f : Fin 3 → Fin 4 := ![0, 1, 3]
  have hi : ∀ i j, i ≠ j → f i ≠ f j := by unfold f; decide
  have hb : Binding (fun i => R (f i)) t y :=
    ⟨hR.treatment, hR.outcome, fun i j hij => hR.disjoint _ _ (hi i j hij)⟩
  have e : regroup ![[0], [1], [3]] R = fun i => R (f i) := by
    funext i
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
    rcases hi' with rfl | rfl | rfl <;> simp [regroup, roleUnion, f]
  rw [e] at hc
  intro card M x
  obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
  rw [mem_union, not_or] at htz
  rw [disjoint_union_right] at hyz
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hR.treatment, hR.outcome] at hw
  rw [eval_mix M hR, reduce_t M (dc n card) hG htz.1 htz.2 hty hyz.1 hyz.2
    (hR.disjoint 2 3 (by decide)) hw]
  have v := sufficient14 dc n G hG _ t y hb hc card M x
  simp only [F14, Formula.bindSets, singleton_biUnion] at v
  change adjust M (R 0) (R 1) (R 3) x = _ at v
  rwa [hR.treatment, hR.outcome] at v

end Reductions

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hp
  unfold H at hp
  induction hp with
  | base R hc =>
    rcases hc with hc | ⟨hw, hc⟩ | ⟨hw, hc⟩
    · exact fun card M x => main_case (dc n card) M hG hR hc x
    · exact via_one dc hG hR hw hc
    · exact via_two dc hG hR hw hc
  | step R i v hv hd _ ih =>
    intro card M x
    rw [prune_step (dc n card) M hG hR i v hv hd]
    exact ih (binding_remove hR i v) card M x

end IdTheory.Discovered.Shape41

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape41.F IdTheory.Discovered.Shape41.H :=
  IdTheory.Discovered.Shape41.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape41.F IdTheory.Discovered.Shape41.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape41.sufficient

#print axioms IdTheory.Discovered.Shape41.sufficient
