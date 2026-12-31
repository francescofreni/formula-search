import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape46

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) (sum_{t} P(t | b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G))); from B: (({T} ⊥ {C} | {B} in G) ∨ ({T, A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2]))), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {B} | {} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [3] [])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2], []] (C_1.pruned D_1))) D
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

-- Shape17 after combining its two outer factors by the chain rule.
private theorem value_valid {n : ℕ} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (dc : DoCalculus (Fin n) V) (M : Model G V) (hG : Acyclic G)
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hR : Binding R t y)
    (hp : Crit.Pruned C_1 D_1 G R) (x : ∀ j, V j) :
    value M t {y} (R 2 ∪ R 3) x = M.effect t y x := by
  induction hp with
  | base R hc =>
    obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
    simp only [C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
      under_empty, hR.treatment, hR.outcome] at hc
    rw [M.effect_eq_cond hG]
    exact identify_sum dc M hG hty htz hyz hc x
  | step R i v hv hd _ ih =>
    have hr := binding_remove hR i v
    obtain ⟨hty, htz, hyz⟩ := binding_disjoint hR
    obtain ⟨he, hvz⟩ := union_remove hR i v hv
    rw [he, mem_insert, not_or] at htz
    rw [he, disjoint_insert_right] at hyz
    rw [← ih hr, he]
    exact value_insert dc M hG hty htz.1 htz.2 hyz.1 hvz hyz.2 (drop_sep i v hr hd) x

section GraphReduction

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G H : Graph ι}
variable {X Y Z A U W : Finset ι} {t : ι}

-- Restrict either endpoint and delete edges, preserving the conditioning set.
private theorem dir_mono (hg : H.Sub G) (hu : U ⊆ X) (hw : W ⊆ Y)
    (h : DSepDir G X Y Z) : DSepDir H U W Z := by
  let L := ancestors G (X ∪ Y ∪ Z)
  have ha : ancestors H (U ∪ W ∪ Z) ⊆ L := by
    have sub := union_subset_union (union_subset_union hu hw) (Subset.rfl : Z ⊆ Z)
    exact fun i hi => anc_ind (fun j => j ∈ L)
      (fun _ hj => anc_seed G _ (sub hj)) (fun _ hj _ he => anc_parent hj (hg _ he)) i hi
  have hr : reach H (ancestors H (U ∪ W ∪ Z)) Z U ⊆ reach G L Z X := by
    intro i hi
    refine reach_ind (fun j => j ∈ reach G L Z X) ?_ ?_ i hi
    · intro j hj
      obtain ⟨hj,hz⟩ := mem_sdiff.mp hj
      exact reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hu hj,hz⟩)
    · rintro j hj k hk ⟨a,b,e⟩
      refine reach_step hj hk ⟨ha a, ha b, ?_⟩
      rcases e with e | e | ⟨c,hc,hj',hk'⟩
      · exact Or.inl (hg _ e)
      · exact Or.inr (Or.inl (hg _ e))
      · exact Or.inr (Or.inr ⟨c, ha hc, hg _ hj', hg _ hk'⟩)
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨hi',hz⟩ := mem_sdiff.mp hj
  exact disjoint_left.mp h (hr hi) (mem_sdiff.mpr ⟨hw hi', hz⟩)

private theorem sep_mono (hg : H.Sub G) (hu : U ⊆ X) (hw : W ⊆ Y)
    (h : DSep G X Y Z) : DSep H U W Z :=
  ⟨dir_mono hg hu hw h.1, dir_mono hg hw hu h.2⟩

-- With no path from t to A, cutting the incoming edges of A cannot
-- hide a directed path from t to Y. Thus t is isolated after barring t.
private theorem independent_cut (hn : t ∉ ancestors (bar G A) Y)
    (ha : DSep G {t} A ∅) : DSep (bar G {t}) {t} Y A := by
  let K := bar G {t}
  let E := ancestors K ({t} ∪ Y ∪ A)
  let L := ancestors (bar G A) Y ∪ ancestors G A
  have ht : t ∉ ancestors G A := by
    let D := ancestors G (A ∪ {t} ∪ ∅)
    have sub : ∀ i ∈ ancestors G A, i ∈ D ∧ i ∈ reach G D ∅ A := by
      apply anc_ind
      · intro i hi
        exact ⟨anc_seed _ _ (by simp [hi]), reach_seed _ _ _ _ (by simp [hi])⟩
      · rintro i ⟨hi, hr⟩ j he
        have hj := anc_parent hi he
        exact ⟨hj, reach_step hr (notMem_empty _) ⟨hi,hj,Or.inl he⟩⟩
    exact fun h => disjoint_left.mp ha.2 (sub _ h).2 (by simp)
  have avoid : t ∉ L := fun h => (mem_union.mp h).elim hn ht
  have up : ∀ i ∈ L, ∀ j ∈ G i, j ∈ L := by
    intro i hi j he
    rcases mem_union.mp hi with hi|hi
    · by_cases e : i ∈ A
      · exact mem_union_right _ (anc_parent (anc_seed G _ e) he)
      · exact mem_union_left _ (anc_parent hi (by simpa [bar,e] using he))
    · exact mem_union_right _ (anc_parent hi he)
  have cover : ∀ i ∈ E, i = t ∨ i ∈ L := by
    apply anc_ind
    · intro i hi
      rcases mem_union.mp hi with h | h
      · rcases mem_union.mp h with h | h
        · exact Or.inl (mem_singleton.mp h)
        · exact Or.inr (mem_union_left _ (anc_seed _ _ h))
      · exact Or.inr (mem_union_right _ (anc_seed _ _ h))
    · intro i hi j he
      by_cases e : i = t
      · simp [K,bar,e] at he
      exact Or.inr (up i (hi.resolve_left e) j (by simpa [K,bar,e] using he))
  have leaf : ∀ i ∈ E, t ∉ K i := by
    intro i hi he
    by_cases e : i = t
    · simp [K,bar,e] at he
    exact avoid (up i ((cover i hi).resolve_left e) t (by simpa [K,bar,e] using he))
  apply cut_sep (fun i => i = t)
  · exact fun _ hi => mem_singleton.mp hi
  · rintro i hi rfl
    exact hn (anc_seed _ _ hi)
  · rintro i rfl j _ ⟨_,hj,h⟩
    rcases h with h | h | ⟨c,hc,he,_⟩
    · simp [bar] at h
    · exact (leaf _ hj h).elim
    · exact (leaf _ hc he).elim


-- Transfer the Y side of the cut in G[under A] to G[bar t].
-- In the latter ancestral graph, each node on that side has a path
-- to Y avoiding A, so none of its parents can be t.
private theorem mediated_cut (hty : t ∉ Y)
    (hn : t ∉ ancestors (bar G A) Y) (hs : DSep (under G A) A Y {t}) :
    DSep (bar G {t}) {t} Y A := by
  let K := under G A
  let D := ancestors K (Y ∪ A ∪ {t})
  let R := reach K D {t} Y
  let P := fun i => i ∈ R ∧ i ≠ t
  let H := bar G {t}
  let E := ancestors H (Y ∪ {t} ∪ A)
  have far : ∀ i, P i → i ∉ A := by
    rintro i ⟨hi, ne⟩ ha
    exact disjoint_left.mp hs.2 hi (mem_sdiff.mpr ⟨ha,by simpa⟩)
  have edge : ∀ i j, j ∈ H i → i ≠ t ∧ j ∈ G i := by
    intro i j he
    by_cases h : i = t
    · simp [H,bar,h] at he
    exact ⟨h, by simpa [H,bar,h] using he⟩
  have down : ∀ i ∈ D, ∀ j ∈ H i, P j → P i := by
    intro i hi j he hp
    obtain ⟨hit, hji⟩ := edge i j he
    have hj : j ∈ K i := mem_sdiff.mpr ⟨hji,far _ hp⟩
    exact ⟨reach_step hp.1 (by simpa) ⟨anc_parent hi hj,hi,Or.inr (Or.inl hj)⟩,hit⟩
  have cover : ∀ i ∈ E, i ∈ D ∧ (P i → i ∈ ancestors (bar G A) Y) := by
    apply anc_ind
    · intro i hi
      refine ⟨anc_seed _ _ ?_, ?_⟩
      · simp only [mem_union, mem_singleton] at hi ⊢
        exact hi.elim (fun h => h.elim (fun e => .inl (.inl e)) Or.inr)
          (fun e => .inl (.inr e))
      · intro hp
        have h := (mem_union.mp hi).resolve_right (far _ hp)
        exact anc_seed _ _ ((mem_union.mp h).resolve_right (by simpa using hp.2))
    · rintro i ⟨hi, ih⟩ j he
      have hji := (edge i j he).2
      constructor
      · by_cases hj : j ∈ A
        · exact anc_seed _ _ (mem_union_left _ (mem_union_right _ hj))
        · exact anc_parent hi (mem_sdiff.mpr ⟨hji,hj⟩)
      · intro hp
        have hpi := down _ hi _ he hp
        exact anc_parent (ih hpi) (by simpa [bar,far _ hpi] using hji)
  have up : ∀ i ∈ E, P i → ∀ j ∈ H i, j ∉ A → P j := by
    intro i hi hp j he ha
    obtain ⟨hiD, hiY⟩ := cover _ hi
    have hji := (edge i j he).2
    have hj : j ∈ K i := mem_sdiff.mpr ⟨hji,ha⟩
    have ne : j ≠ t := by
      rintro rfl
      exact hn (anc_parent (hiY hp) (by simpa [bar,far _ hp] using hji))
    exact ⟨reach_step hp.1 (by simpa) ⟨hiD,anc_parent hiD hj,Or.inl hj⟩,ne⟩
  apply DSep.symm
  apply cut_sep P
  · intro i hi
    have ne : i ≠ t := by rintro rfl; exact hty hi
    exact ⟨reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hi,by simpa⟩),ne⟩
  · exact fun i hi hp => hp.2 (mem_singleton.mp hi)
  · rintro i hp j ha ⟨hi,hj,he⟩
    rcases he with he | he | ⟨c,hc,hi',hj'⟩
    · exact up _ hi hp _ he ha
    · exact down _ (cover _ hj).1 _ he hp
    · exact up _ hc (down _ (cover _ hc).1 _ hi' hp) _ hj' ha

end GraphReduction
section Probability

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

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
    _ = 1 := by rw [← sum_div, sum_off_marg P h, div_self hp.ne']

variable {G : Graph ι} (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
include dc hG

private theorem observe {U S K : Finset ι} (hus : Disjoint U S)
    (huk : Disjoint U K) (hsk : Disjoint S K) (h : DSep G U S K)
    (z : ∀ i, V i) :
    cond M.joint U (S ∪ K) z = cond M.joint U K z := by
  have e := dc.rule1 G hG M ∅ U S K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hus huk hsk (by simpa using h)
  simpa only [M.doJoint_empty] using e

omit dc hG

-- The outcome reads U and the treatment weight reads B.
private noncomputable def meanY (T Y U B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off T x, cond M.joint T B z * cond M.joint Y (T ∪ U) z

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

variable {T Y A B Z : Finset ι}

private noncomputable def weighted (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint (A ∪ B) T z * meanY M T Y A B z

private theorem eval_weighted (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = weighted M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, ← mul_assoc,
    union_comm (R 0) (R 3), chain_sets]
  rfl

private theorem mean_fixed {w z : ∀ j, V j} (hz : z ∈ off Z w)
    (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B) :
    meanY M T Y A B z = meanY M T Y A B w := by
  have hd := disjoint_union_right.mpr ⟨hzy, disjoint_union_right.mpr ⟨hza,hzb⟩⟩
  apply sum_agree T _ (agree hz hd)
  intro a b he
  congr 1
  · apply cond_congr
    intro i hi
    apply he
    exact (mem_union.mp hi).elim (mem_union_left _)
      (fun h => mem_union_right _ (mem_union_right _ (mem_union_right _ h)))
  · apply cond_congr
    intro i hi
    apply he
    rw [union_left_comm Y T] at hi
    exact union_subset_union Subset.rfl (union_subset_union Subset.rfl subset_union_left) hi

-- Isolate Z in the joint outer weight. This applies to a removal from
-- either role, and to marginalizing all of B in the base case.
private theorem reduce_weight {A' B' : Finset ι}
    (hzt : Disjoint Z T) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hu : A' ∪ B' = Z ∪ (A ∪ B))
    (h : ∀ w, ∑ z ∈ off Z w, cond M.joint Z (T ∪ (A ∪ B)) z *
      meanY M T Y A' B' z = meanY M T Y A B w)
    (x : ∀ j, V j) : weighted M T Y A' B' x = weighted M T Y A B x := by
  have hz := disjoint_union_right.mpr ⟨hza,hzb⟩
  unfold weighted
  rw [hu, split_sum hz]
  refine sum_congr rfl fun w _ => ?_
  rw [← h w, mul_sum]
  refine sum_congr rfl fun z hz' => ?_
  rw [← chain_sets, cond_congr _ _ _ (agree hz' (disjoint_union_right.mpr ⟨hz,hzt⟩)),
    union_comm (A ∪ B) T, mul_assoc, mul_left_comm]

private theorem reduce_fixed {A' B' : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hu : A' ∪ B' = Z ∪ (A ∪ B))
    (h : ∀ z, meanY M T Y A' B' z = meanY M T Y A B z)
    (x : ∀ j, V j) : weighted M T Y A' B' x = weighted M T Y A B x := by
  refine reduce_weight M hzt hza hzb hu ?_ x
  intro w
  have hd := disjoint_union_right.mpr ⟨hzt,disjoint_union_right.mpr ⟨hza,hzb⟩⟩
  conv_rhs => rw [← one_mul (meanY _ _ _ _ _ _), ← normal M.joint hd w (pos_joint M _ _),
    sum_mul]
  exact sum_congr rfl fun z hz => by rw [h, mean_fixed M hz hzy hza hzb]

-- Move the Z sum inside the treatment sum when its weight is P(Z | A).
private theorem integrate_mean
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hta : Disjoint T A)
    (h : ∀ z, cond M.joint Z (T ∪ A) z = cond M.joint Z A z) (x : ∀ j, V j) :
    ∑ w ∈ off Z x, cond M.joint Z A w * meanY M T Y (Z ∪ A) B w =
      meanY M T Y A B x := by
  calc
    _ = ∑ z ∈ off (T ∪ Z) x, cond M.joint T B z *
          (cond M.joint Z (T ∪ A) z * cond M.joint Y (Z ∪ (T ∪ A)) z) := by
      rw [split_sum hzt.symm]
      refine sum_congr rfl fun w _ => ?_
      rw [meanY, mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [← cond_congr M.joint Z A (agree hz (disjoint_union_right.mpr ⟨hzt.symm,hta⟩)),
        h, mul_left_comm, union_left_comm T Z A]
    _ = _ := by
      rw [union_comm T Z, split_sum hzt, meanY]
      refine sum_congr rfl fun w _ => ?_
      have hd := disjoint_union_right.mpr ⟨hzy, disjoint_union_right.mpr ⟨hzt,hza⟩⟩
      rw [← total_off M.joint hd w (fun _ _ => pos_joint M _ _), mul_sum]
      refine sum_congr rfl fun z hz => ?_
      rw [cond_congr M.joint T B (agree hz (disjoint_union_right.mpr ⟨hzt,hzb⟩))]

include dc hG

private theorem remove_A
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hta : Disjoint T A) (hab : Disjoint A B) (hyt : Disjoint Y T) (hya : Disjoint Y A)
    (hd : DSep G Y Z (T ∪ A) ∨ (DSep G T Z A ∧ DSep G (T ∪ B) Z A))
    (x : ∀ j, V j) : weighted M T Y (Z ∪ A) B x = weighted M T Y A B x := by
  rcases hd with hy | ⟨ht,htb⟩
  · have e := observe dc hG M hzy.symm (disjoint_union_right.mpr ⟨hyt,hya⟩)
      (disjoint_union_right.mpr ⟨hzt,hza⟩) hy
    refine reduce_fixed M hzt hzy hza hzb (union_assoc Z A B) ?_ x
    intro z
    simp only [meanY, union_left_comm T Z A, e]
  · have e := observe dc hG M (disjoint_union_right.mpr ⟨hzt,hzb⟩) hza
      (disjoint_union_left.mpr ⟨hta,hab.symm⟩) htb.symm
    refine reduce_weight M hzt hza hzb (union_assoc Z A B) ?_ x
    intro w
    have he : T ∪ (A ∪ B) = (T ∪ B) ∪ A := by rw [union_assoc, union_comm B A]
    simp only [he, e]
    exact integrate_mean M hzt hzy hza hzb hta (observe dc hG M hzt hza hta ht.symm) w

private theorem remove_B
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (htb : Disjoint T B) (hd : DSep G T Z B ∨ DSep G (T ∪ A) Z B)
    (x : ∀ j, V j) : weighted M T Y A (Z ∪ B) x = weighted M T Y A B x := by
  have ht : DSep G T Z B := hd.elim id fun h =>
    sep_mono (fun _ => Subset.rfl) subset_union_left Subset.rfl h
  refine reduce_fixed M hzt hzy hza hzb (union_left_comm A Z B) ?_ x
  intro z
  simp only [meanY, observe dc hG M hzt.symm htb hzb ht]

private theorem mean_constant
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B) (hya : Disjoint Y A)
    (hs : DSep G T Y A) (x : ∀ j, V j) :
    meanY M T Y A B x = cond M.joint Y A x := by
  have e := observe dc hG M hty.symm hya hta hs.symm
  unfold meanY
  conv_rhs => rw [← one_mul (cond _ _ _ _), ← normal M.joint htb x (pos_joint M _ _),
    sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [e, cond_congr M.joint Y A (agree hz (disjoint_union_right.mpr ⟨hty,hta⟩))]

-- Either the outcome ignores the copied treatment, or the treatment
-- distribution ignores B. In both cases we can sum out the whole of B.
private theorem to_value {t : ι}
    (hty : Disjoint {t} Y) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G {t} Y A ∨ DSep G {t} B ∅) (x : ∀ j, V j) :
    weighted M {t} Y A B x = value M t Y A x := by
  have hm : ∀ z, meanY M {t} Y A B z = meanY M {t} Y A ∅ z := by
    intro z
    rcases h with hs | hb
    · rw [mean_constant dc hG M hty hta htb hya hs,
        mean_constant dc hG M hty hta (by simp) hya hs]
    · have e := observe dc hG M htb (by simp) (by simp) hb
      simp only [union_empty] at e
      simp only [meanY,e]
  rw [reduce_fixed M htb.symm hyb.symm hab.symm (by simp)
    (by rw [union_empty, union_comm]) hm x]
  simp only [weighted, union_empty, meanY, singleton_union, value, avg]

end Probability

section Conclusion
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem remove_eq (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_weighted, eval_weighted]
  have hyt := hr.disjoint 1 0 (by decide)
  have ht := hr.disjoint 0 2 (by decide)
  have ht' := hr.disjoint 0 3 (by decide)
  have hy := hr.disjoint 1 2 (by decide)
  have hy' := hr.disjoint 1 3 (by decide)
  have hab := hr.disjoint 2 3 (by decide)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    have sub := singleton_subset_iff.mpr hv
    change weighted M (R 0) (R 1) (R 2) (R 3) x =
      weighted M (R 0) (R 1) (R 2 \ {v}) (R 3) x
    have e := remove_A dc hG M (disjoint_of_subset_left sub ht.symm)
      (disjoint_of_subset_left sub hy.symm) (disjoint_sdiff (t := R 2))
      (disjoint_of_subset_left sub hab) (disjoint_of_subset_right sdiff_subset ht)
      (disjoint_of_subset_left sdiff_subset hab) hyt (disjoint_of_subset_right sdiff_subset hy)
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset sub]
    · simp only [D, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd
  · change v ∈ R 3 at hv
    have sub := singleton_subset_iff.mpr hv
    change weighted M (R 0) (R 1) (R 2) (R 3) x =
      weighted M (R 0) (R 1) (R 2) (R 3 \ {v}) x
    have e := remove_B dc hG M (disjoint_of_subset_left sub ht'.symm)
      (disjoint_of_subset_left sub hy'.symm) (disjoint_of_subset_left sub hab.symm)
      (disjoint_sdiff (t := R 3)) (disjoint_of_subset_right sdiff_subset ht')
    refine Eq.trans ?_ (e ?_ x)
    · rw [union_sdiff_of_subset sub]
    · simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] at hd
      exact hd

private def reducedRoles (R : Fin 4 → Finset (Fin n)) :=
  regroup ![[0], [1], [2], []] R

private theorem reduced_binding (hR : Binding R t y) :
    Binding (reducedRoles R) t y ∧ reducedRoles R 2 ∪ reducedRoles R 3 = R 2 := by
  have r0 : reducedRoles R 0 = R 0 := by
    change roleUnion R [0] = R 0
    simp [roleUnion]
  have r1 : reducedRoles R 1 = R 1 := by
    change roleUnion R [1] = R 1
    simp [roleUnion]
  have r2 : reducedRoles R 2 = R 2 := by
    change roleUnion R [2] = R 2
    simp [roleUnion]
  have r3 : reducedRoles R 3 = ∅ := by
    change roleUnion R [] = ∅
    simp [roleUnion]
  have sub : ∀ i, reducedRoles R i ⊆ R i := by
    intro i
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with rfl | rfl | rfl | rfl
    · exact r0.le
    · exact r1.le
    · exact r2.le
    · rw [r3]; exact empty_subset _
  exact ⟨⟨r0.trans hR.treatment,r1.trans hR.outcome, fun i j h =>
    disjoint_of_subset_left (sub i) (disjoint_of_subset_right (sub j) (hR.disjoint i j h))⟩,
    by rw [r2,r3,union_empty]⟩

private theorem base_eq (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y)
    (hc : C.HoldsSets G R ∨
      (W_1.HoldsSets G R ∧ Crit.Pruned C_1 D_1 G (reducedRoles R)))
    (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  obtain ⟨hty,ht,hy⟩ := binding_disjoint hr
  obtain ⟨hta,htb⟩ := not_or.mp (mt mem_union.mpr ht)
  obtain ⟨hya,hyb⟩ := disjoint_union_right.mp hy
  have hab := hr.disjoint 2 3 (by decide)
  rw [eval_weighted,hr.treatment,hr.outcome]
  have reduce := to_value dc hG M (disjoint_singleton_left.mpr hty)
    (disjoint_singleton_left.mpr hta) (disjoint_singleton_left.mpr htb) hya hyb hab
  rcases hc with hc | ⟨hw,hp⟩
  · simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
      under_empty, hr.treatment, hr.outcome] at hc
    rw [M.effect_eq_cond hG]
    rcases hc with ⟨hs,hu⟩ | ⟨hb,hn,ha⟩
    · rw [reduce (Or.inl hs) x]
      exact identify_sum dc M hG hty hta hya (Or.inl ⟨hs,hu⟩) x
    · rw [reduce (Or.inr hb) x]
      have hn' : t ∉ ancestors (bar G (R 2)) {y} :=
        fun h => hn ⟨t,mem_singleton_self _,h⟩
      refine identify_sum dc M hG hty hta hya (Or.inr ?_) x
      rcases ha with ha | ⟨hu,hs⟩
      · exact ⟨sep_mono (fun _ _ h => (mem_sdiff.mp h).1) Subset.rfl Subset.rfl ha,
          independent_cut hn' ha⟩
      · exact ⟨hu, mediated_cut hty hn' hs⟩
  · simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
      under_empty, hr.treatment] at hw
    obtain ⟨hr',he⟩ := reduced_binding hr
    rw [reduce (Or.inr hw) x, ← he]
    exact value_valid dc M hG hr' hp x

end Conclusion

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hp
  unfold H at hp
  induction hp with
  | base R hc =>
    intro card M x
    exact base_eq (dc n card) hG hR hc M x
  | step R i v hv hd _ ih =>
    intro card M x
    rw [remove_eq (dc n card) hG hR i v hv hd M x]
    exact ih (binding_remove hR i v) card M x

end IdTheory.Discovered.Shape46

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape46.F IdTheory.Discovered.Shape46.H :=
  IdTheory.Discovered.Shape46.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape46.F IdTheory.Discovered.Shape46.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape46.sufficient

#print axioms IdTheory.Discovered.Shape46.sufficient
