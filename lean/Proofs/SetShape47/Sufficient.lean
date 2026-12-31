import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape47

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) (sum_{t} P(t | a) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 3}))))))

/-- The criterion: ((({T} ⊥ {A} | {} in G) ∧ ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G[bar B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [2] []) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0]))) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0]))))) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], [0]⟩ [0] [1] [])))

/-- When a variable `C` may be removed, from A: ({T} ⊥ {C} | {A} in G); from B: (({T} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.dsep ⟨[], []⟩ [0] [4] [2]), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {A} | {} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [3], []] (C_1.pruned D_1))) D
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
variable {G : Graph ι} {t : ι} {U W Y Z A B : Finset ι}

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

-- The auxiliary average for Shape 17 is the special case A = ∅.
-- For Shape 47 we keep the conditioning set A on the inner weight.
private noncomputable def avg (P : (∀ j, V j) → ℝ) (t : ι) (A Y Z : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {t} x, cond P {t} A z * cond P Y (insert t Z) z

private theorem avg_marg (P : (∀ j, V j) → ℝ) (ht : t ∉ U) (ha : Disjoint U A)
    (h : Disjoint U (Y ∪ Z)) (x : ∀ j, V j) :
    ∑ z ∈ off U x, avg P t A (U ∪ Y) Z z = avg P t A Y Z x := by
  simp only [avg, sum_off_one]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [update_off ht x s (fun z => cond P {t} A z * cond P (U ∪ Y) (insert t Z) z)]
  have hd : Disjoint U (Y ∪ insert t Z) := by
    rw [union_insert, disjoint_insert_right]
    exact ⟨ht, h⟩
  rw [← sum_off_cond P hd (Function.update x t s), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e : cond P {t} A z = cond P {t} A (Function.update x t s) := by
    apply cond_congr
    intro i hi
    exact off_eq hz i (disjoint_right.mp (disjoint_union_right.mpr
      ⟨disjoint_singleton_right.mpr ht, ha⟩) hi)
  rw [e]

-- Under observational separation, the average just returns the ordinary conditional.
private theorem avg_obs (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hta : t ∉ A) (hty : t ∉ Y) (htz : t ∉ Z) (hyz : Disjoint Y Z)
    (h : DSep G {t} Y Z) (x : ∀ j, V j) :
    avg M.joint t A Y Z x = cond M.joint Y (insert t Z) x := by
  have ind := obs_indep dc M hG hty htz hyz h
  have he : ∀ s : V t, cond M.joint Y Z (Function.update x t s) =
      cond M.joint Y Z x := by
    intro s
    exact cond_congr _ _ _ fun i hi => Function.update_of_ne
      (by rintro rfl; simp [hty, htz] at hi) _ _
  simp only [avg, sum_off_one, ind, he]
  rw [← sum_mul, sum_cond_one M.joint hta x (pos_joint M A x), one_mul]

-- For an outcome set containing all parents we can sum the table weights directly.
private theorem avg_full (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htw : t ∉ W) (htz : t ∉ Z) (hwz : Disjoint W Z) (hw : G t ⊆ W)
    (hu : DSep (under G {t}) {t} Z ∅) (hb : DSep (bar G {t}) {t} W Z)
    (x : ∀ j, V j) :
    avg M.joint t ∅ W Z x = cond (M.doJoint {t} x) W Z x := by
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
    avg M.joint t ∅ Y Z x = cond (M.doJoint {t} x) Y Z x := by
  obtain ⟨hp, hs⟩ := parents_sep hG htz hyz hu hb
  have ht : t ∉ G t := by
    obtain ⟨r, hr⟩ := hG
    exact fun h => lt_irrefl _ (hr _ _ h)
  let L := G t \ Y
  have htl : t ∉ L := fun h => ht (mem_sdiff.mp h).1
  have hd : Disjoint L (Y ∪ Z) := disjoint_union_right.mpr
    ⟨sdiff_disjoint, disjoint_of_subset_left sdiff_subset hp⟩
  rw [← avg_marg M.joint htl (disjoint_empty_right _) hd x, ← sum_off_cond _ hd x]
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
    ∑ z ∈ off Z x, cond M.joint Z {t} z * avg M.joint t ∅ Y Z z =
      cond (M.doJoint {t} x) Y ∅ x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← exchange dc M hG hty h2 x]
    have hd : Disjoint Z (Y ∪ {t}) :=
      disjoint_union_right.mpr ⟨hyz.symm, disjoint_singleton_right.mpr htz⟩
    rw [← total_off M.joint hd x (fun z _ => pos_joint M _ z)]
    simp only [avg_obs dc M hG (notMem_empty t) hty htz hyz h1, union_singleton]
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
    cond M.joint {v} (insert t Z) x * avg M.joint t A Y (insert v Z) x =
      avg M.joint t A (insert v Y) Z x := by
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
    {v : ι} (htv : t ≠ v) (hva : v ∉ A) (hty : t ∉ Y) (hvy : v ∉ Y) (hvz : v ∉ Z)
    (hyz : Disjoint Y Z) (h : DSep G Y {v} (insert t Z))
    (x : ∀ j, V j) (u : V v) :
    avg M.joint t A Y (insert v Z) (Function.update x v u) = avg M.joint t A Y Z x := by
  have hv : v ∉ insert t Z := by simp [htv.symm, hvz]
  have hind := obs_indep dc M hG hvy hv (disjoint_insert_right.mpr ⟨hty, hyz⟩) h.symm
  simp only [avg, sum_off_one, insert_comm t v, hind, Function.update_comm htv.symm]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  · apply cond_congr
    intro i hi
    exact Function.update_of_ne (by rintro rfl; simp [htv.symm, hva] at hi) _ _
  · apply cond_congr
    intro i hi
    exact Function.update_of_ne (by rintro rfl; simp [hvy, htv.symm, hvz] at hi) _ _

private noncomputable def value (M : Model G V) (t : ι) (A Y Z : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off Z x, cond M.joint Z {t} z * avg M.joint t A Y Z z

private theorem value_insert (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    {v : ι} (hty : t ∉ Y) (htv : t ≠ v) (hva : v ∉ A) (htz : t ∉ Z) (hvy : v ∉ Y)
    (hvz : v ∉ Z) (hyz : Disjoint Y Z)
    (h : DSep G {t} {v} Z ∨ DSep G Y {v} (insert t Z)) (x : ∀ j, V j) :
    value M t A Y (insert v Z) x = value M t A Y Z x := by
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
      (avg_marg M.joint (t := t) (by simpa using htv : t ∉ ({v} : Finset ι)) (disjoint_singleton_left.mpr hva) hd z)
  · simp only [avg_ignore dc M hG htv hva hty hvy hvz hyz h, ← sum_mul]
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


-- The two roles in the reduced formula enter through their union.
private theorem reduced_valid (dc : DoCalculusAll) {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (R : Fin 4 → Finset (Fin n)) (t y : Fin n)
    (hR : Binding R t y) (hp : Crit.Pruned C_1 D_1 G R) :
    ∀ (card : Fin n → ℕ) (M : Model G fun i => Fin (card i)) (x : ∀ i, Fin (card i)),
      value M t ∅ {y} (R 2 ∪ R 3) x = M.effect t y x := by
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
    exact value_insert (dc n card) M hG hty htz.1 (notMem_empty _) htz.2 hyz.1 hvz hyz.2 (drop_sep i v hr hd) x

section Mediation

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {B Y : Finset ι} {t : ι}

-- In the front-door case, transfer the separation in the graph with
-- arrows out of B removed to the graph with arrows into t removed.
private theorem mediator_sep (hty : t ∉ Y) (htb : t ∉ B)
    (hna : t ∉ ancestors (bar G B) Y)
    (hs : DSep (under G B) B Y {t}) :
    DSep (bar G {t}) {t} Y B := by
  let K := under G B
  let J := bar G {t}
  let L := ancestors (bar G B) Y
  let E := ancestors J (Y ∪ {t} ∪ B)
  let Q := ancestors K (Y ∪ B ∪ {t})
  let R := reach K Q {t} Y
  have avoid : ∀ i ∈ R, i ∉ B := fun i hi hb =>
    disjoint_left.mp hs.2 hi (mem_sdiff.mpr ⟨hb, by
      intro he
      exact htb ((mem_singleton.mp he) ▸ hb)⟩)
  have edge : ∀ i j, j ∈ J i → i ≠ t ∧ j ∈ G i := by
    intro i j hj
    by_cases hi : i = t
    · simp [J, bar, hi] at hj
    exact ⟨hi, by simpa [J, bar, hi] using hj⟩
  have sub : E ⊆ Q := by
    apply anc_ind (G := J) (S := Y ∪ {t} ∪ B)
    · intro i hi
      apply anc_seed
      simp only [mem_union] at hi ⊢
      tauto
    · intro i hi j hj
      by_cases hjb : j ∈ B
      · exact anc_seed _ _ (by simp [hjb])
      exact anc_parent hi (mem_sdiff.mpr ⟨(edge i j hj).2, hjb⟩)
  have down : ∀ i ∈ E, ∀ j ∈ J i, j ∈ R → i ∈ R := by
    intro i hi j hj hr
    have he : j ∈ K i := mem_sdiff.mpr ⟨(edge _ _ hj).2, avoid _ hr⟩
    exact reach_step hr (by simpa using (edge _ _ hj).1)
      ⟨anc_parent (sub hi) he, sub hi, Or.inr (Or.inl he)⟩
  -- A reached vertex in E other than t has a route up from Y
  -- without crossing B. In particular t cannot be its parent.
  have near : ∀ i ∈ E, i ∈ E ∧ (i ∈ R → i ≠ t → i ∈ L) := by
    apply anc_ind
    · intro i hi
      refine ⟨anc_seed _ _ hi, fun hr hit => ?_⟩
      rcases mem_union.mp hi with hi | hi
      · rcases mem_union.mp hi with hi | hi
        · exact anc_seed _ _ hi
        · exact (hit (mem_singleton.mp hi)).elim
      · exact (avoid _ hr hi).elim
    · rintro i ⟨hi, ih⟩ j hj
      refine ⟨anc_parent hi hj, fun hr _ => ?_⟩
      have hir := down i hi j hj hr
      apply anc_parent (ih hir (edge _ _ hj).1)
      simpa [bar, avoid i hir] using (edge _ _ hj).2
  have up : ∀ i ∈ E, i ∈ R → i ≠ t → ∀ j ∈ J i, j ∉ B → j ∈ R ∧ j ≠ t := by
    intro i hi hr hit j hj hjb
    have hjl : j ∈ L := anc_parent ((near i hi).2 hr hit)
      (by simpa [bar, avoid i hr] using (edge _ _ hj).2)
    have hjt : j ≠ t := by rintro rfl; exact hna hjl
    have he : j ∈ K i := mem_sdiff.mpr ⟨(edge _ _ hj).2, hjb⟩
    exact ⟨reach_step hr (by simpa using hjt)
      ⟨sub hi, anc_parent (sub hi) he, Or.inl he⟩, hjt⟩
  apply DSep.symm
  apply cut_sep (fun i => i ∈ R ∧ i ≠ t)
  · intro i hi
    have hit : i ≠ t := by rintro rfl; exact hty hi
    exact ⟨reach_seed _ _ _ _ (mem_sdiff.mpr ⟨hi, by simpa⟩), hit⟩
  · exact fun i hi h => h.2 (mem_singleton.mp hi)
  · rintro i ⟨hr, hit⟩ j hjb ⟨hi, hj, he⟩
    rcases he with he | he | ⟨c, hc, hic, hjc⟩
    · exact up i hi hr hit j he hjb
    · exact ⟨down j hj i he hr, (edge _ _ he).1⟩
    · exact up c hc (down c hc i hic hr) (edge _ _ hic).1 j hjc hjb

variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem no_effect (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (hna : t ∉ ancestors G Y) (x : ∀ j, V j) :
    cond (M.doJoint {t} x) Y ∅ x = cond M.joint Y ∅ x := by
  have hs : DSep (under G ∅) ∅ Y {t} :=
    cut_sep (fun _ => False) (by simp) (by simp) (by simp)
  have h := (mediator_sep hty (notMem_empty _) (by simpa) hs).symm
  simpa only [empty_union, M.doJoint_empty] using
    dc.rule3 G hG M ∅ Y {t} ∅ x x (by simp) (by simp) (by simp) (by simp)
      (by simpa) (by simp) (by simp) (by simpa using h)

end Mediation

section Outer

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t v : ι} {U A B Y Z : Finset ι}

private theorem sum_off_union (h : Disjoint U Z) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ w ∈ off (U ∪ Z) x, f w = ∑ z ∈ off Z x, ∑ w ∈ off U z, f w := by
  induction U using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    rw [disjoint_insert_left] at h
    rw [insert_union, sum_off_insert (by simp [hi, h.1] : i ∉ S ∪ Z)]
    simp only [sum_off_insert hi]
    exact ih h.2 (fun z => ∑ u : V i, f (Function.update z i u))

private theorem cond_off (P : (∀ j, V j) → ℝ) {x z : ∀ j, V j}
    (hz : z ∈ off U x) (hy : Disjoint U Y) (hw : Disjoint U Z) :
    cond P Y Z z = cond P Y Z x :=
  cond_congr _ _ _ fun i hi =>
    off_eq hz i (disjoint_right.mp (disjoint_union_right.mpr ⟨hy, hw⟩) hi)

private theorem avg_off (P : (∀ j, V j) → ℝ) {x z : ∀ j, V j}
    (hz : z ∈ off U x) (ht : t ∉ U) (ha : Disjoint U A) (hy : Disjoint U Y)
    (hb : Disjoint U B) :
    avg P t A Y B z = avg P t A Y B x := by
  simp only [avg, sum_off_one]
  refine sum_congr rfl fun s _ => ?_
  have he : Function.update z t s ∈ off U (Function.update x t s) := by
    refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    by_cases hit : i = t
    · subst i; simp
    · simp only [Function.update_of_ne hit, off_eq hz _ hi]
  exact congrArg₂ (· * ·) (cond_off P he (disjoint_singleton_right.mpr ht) ha)
    (cond_off P he hy (disjoint_insert_right.mpr ⟨ht, hb⟩))

private noncomputable def outer (M : Model G V) (t : ι) (Y A B : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A {t} z *
    (cond M.joint B {t} z * avg M.joint t A Y B z)

-- A variable, or a whole block, can leave A if it disappears from the
-- inner average. Its only remaining occurrence is in the outer weight.
private theorem forget_block (M : Model G V) (ht : t ∉ U) (ha : Disjoint U A)
    (hy : Disjoint U Y) (hb : Disjoint U B)
    (he : ∀ z, avg M.joint t (U ∪ A) Y B z = avg M.joint t A Y B z)
    (x : ∀ j, V j) :
    outer M t Y (U ∪ A) B x = outer M t Y A B x := by
  unfold outer
  rw [union_assoc, sum_off_union (disjoint_union_right.mpr ⟨ha, hb⟩)]
  refine sum_congr rfl fun z _ => ?_
  have ht' := disjoint_singleton_right.mpr ht
  rw [← sum_off_cond M.joint (disjoint_union_right.mpr ⟨ha, ht'⟩) z, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [he, avg_off M.joint hw ht ha hy hb, cond_off M.joint hw hb ht']

private theorem forget_A (M : Model G V) (hta : t ∉ A) (hay : Disjoint A Y)
    (hab : Disjoint A B)
    (he : ∀ z, avg M.joint t A Y B z = avg M.joint t ∅ Y B z) (x : ∀ j, V j) :
    outer M t Y A B x = value M t ∅ Y B x := by
  have e := forget_block M hta (disjoint_empty_right _) hay hab (by simpa using he) x
  rw [union_empty] at e
  rw [e]
  have one : ∀ z, cond M.joint ∅ {t} z = 1 := by
    intro z
    rw [cond, empty_union, div_self (pos_joint M _ _).ne']
  simp only [outer, empty_union, one, one_mul, value]

private theorem treatment_indep (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hta : t ∉ A) (h : DSep G {t} A ∅) (w : ∀ j, V j) :
    cond M.joint {t} A w = cond M.joint {t} ∅ w := by
  simpa only [M.doJoint_empty, union_empty] using
    dc.rule1 G hG M ∅ {t} A ∅ w w (by simp) (by simp) (by simp) (by simp)
      (by simpa) (by simp) (by simp) (by simpa using h)

private theorem independent_A (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hta : t ∉ A) (hay : Disjoint A Y) (hab : Disjoint A B)
    (h : DSep G {t} A ∅) (x : ∀ j, V j) :
    outer M t Y A B x = value M t ∅ Y B x := by
  apply forget_A M hta hay hab
  simp only [avg, treatment_indep dc M hG hta h, implies_true]

private theorem remove_A (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (htv : t ≠ v) (hta : t ∉ A) (hva : v ∉ A) (hvy : v ∉ Y) (hvb : v ∉ B)
    (h : DSep G {t} {v} A) (x : ∀ j, V j) :
    outer M t Y (insert v A) B x = outer M t Y A B x := by
  rw [← singleton_union]
  apply forget_block M (by simpa) (by simpa) (by simpa) (by simpa)
  have e := obs_indep dc M hG (by simpa using htv.symm : v ∉ ({t} : Finset ι))
    hva (disjoint_singleton_left.mpr hta) h.symm
  simp only [avg, singleton_union, e, implies_true]

-- Group by A first, so that removal from B can use the generalized
-- average with the value of A held fixed throughout the inner sum.
private theorem outer_by_A (M : Model G V) (htb : t ∉ B) (hab : Disjoint A B)
    (Y : Finset ι) (x : ∀ j, V j) :
    outer M t Y A B x =
      ∑ z ∈ off A x, cond M.joint A {t} z * value M t A Y B z := by
  unfold outer value
  rw [union_comm A B, sum_off_union hab.symm]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [cond_off M.joint hw hab.symm (disjoint_singleton_right.mpr htb)]

private theorem remove_B (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htv : t ≠ v) (htb : t ∉ B) (hva : v ∉ A) (hvy : v ∉ Y)
    (hvb : v ∉ B) (hab : Disjoint A B) (hyb : Disjoint Y B)
    (h : DSep G {t} {v} B ∨ DSep G Y {v} (insert t B)) (x : ∀ j, V j) :
    outer M t Y A (insert v B) x = outer M t Y A B x := by
  rw [outer_by_A M (by simp [htv, htb] : t ∉ insert v B)
    (disjoint_insert_right.mpr ⟨hva, hab⟩), outer_by_A M htb hab]
  simp only [value_insert dc M hG hty htv hva htb hvy hvb hyb h]

-- In the two non-ancestry cases the reduced expression is P(Y).
private theorem marginal_value (dc : DoCalculus ι V) (M : Model G V) (hG : Acyclic G)
    (hty : t ∉ Y) (htb : t ∉ B) (hyb : Disjoint Y B)
    (h : DSep G {t} B ∅ ∨ DSep G B Y {t}) (x : ∀ j, V j) :
    value M t ∅ Y B x = cond M.joint Y ∅ x := by
  unfold value
  rcases h with h | h
  · have eb : ∀ z, cond M.joint B {t} z = cond M.joint B ∅ z := by
      simpa only [LawfulSingleton.insert_empty_eq] using
        obs_indep dc M hG htb (notMem_empty t) (disjoint_empty_right _) h
    have et := treatment_indep dc M hG htb h
    have e : ∀ z, avg M.joint t ∅ Y B z = cond M.joint Y B z := by
      intro z
      have hd : Disjoint ({t} : Finset ι) (Y ∪ B) := by simp [hty, htb]
      simpa only [avg, singleton_union, et] using
        total_off M.joint hd z (fun w _ => pos_joint M _ w)
    have hd : Disjoint B (Y ∪ ∅) := by simpa using hyb.symm
    simp only [e, eb]
    simpa only [union_empty] using
      total_off M.joint hd x (fun w _ => pos_joint M _ w)
  · have drop : ∀ w, cond M.joint Y (insert t B) w = cond M.joint Y {t} w := by
      intro w
      simpa only [M.doJoint_empty, union_singleton] using
        dc.rule1 G hG M ∅ Y B {t} w w (by simp) (by simp) (by simp) (by simp)
          hyb (by simpa) (by simpa) (by simpa using h.symm)
    have e : ∀ z, avg M.joint t ∅ Y B z = cond M.joint Y ∅ z := by
      intro z
      have hd : Disjoint ({t} : Finset ι) (Y ∪ ∅) := by simp [hty]
      simpa only [avg, drop, union_empty] using
        total_off M.joint hd z (fun w _ => pos_joint M _ w)
    have one : ∑ z ∈ off B x, cond M.joint B {t} z = 1 := by
      have hd : Disjoint B (∅ ∪ {t}) := by simp [htb]
      have eq := sum_off_cond M.joint hd x
      rw [union_empty] at eq
      rw [eq, cond, empty_union, div_self (pos_joint M _ _).ne']
    rw [← one_mul (cond M.joint Y ∅ x), ← one, sum_mul]
    refine sum_congr rfl fun z hz => ?_
    rw [e, cond_off M.joint hz hyb.symm (disjoint_empty_right _)]

end Outer

section Shape

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem eval_binding (M : Model G V) (hR : Binding R t y) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = outer M t {y} (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    hR.treatment, hR.outcome, singleton_union, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob]
  rfl

private theorem direct (dc : DoCalculus (Fin n) V) (M : Model G V) (hG : Acyclic G)
    (hR : Binding R t y) (hc : C.HoldsSets G R) (x : ∀ j, V j) :
    outer M t {y} (R 2) (R 3) x = M.effect t y x := by
  obtain ⟨hty, ht, hy⟩ := binding_disjoint hR
  rw [mem_union, not_or] at ht
  rw [disjoint_union_right] at hy
  have hab := hR.disjoint 2 3 (by decide)
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hR.treatment, hR.outcome, mem_singleton, exists_eq_left] at hc
  rw [M.effect_eq_cond hG]
  rcases hc with ⟨ha, h⟩ | ⟨hs, hu⟩
  · rw [independent_A dc M hG ht.1 hy.1.symm hab ha]
    rcases h with ⟨hna, hb⟩ | ⟨hna, hu, hb⟩
    · rw [no_effect dc M hG hty hna]
      exact marginal_value dc M hG hty ht.2 hy.2 hb x
    · exact identify_sum dc M hG hty ht.2 hy.2
        (Or.inr ⟨hu, mediator_sep hty ht.2 hna hb⟩) x
  · have e : ∀ z, avg M.joint t (R 2) {y} (R 3) z = avg M.joint t ∅ {y} (R 3) z :=
      fun z => (avg_obs dc M hG ht.1 hty ht.2 hy.2 hs z).trans
        (avg_obs dc M hG (notMem_empty _) hty ht.2 hy.2 hs z).symm
    rw [forget_A M ht.1 hy.1.symm hab e]
    exact identify_sum dc M hG hty ht.2 hy.2 (Or.inl ⟨hs, hu⟩) x

end Shape

-- W_1 leaves only the B sum, which is the value for roles (B, ∅).
private theorem via_reduced (dc : DoCalculusAll) {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hR : Binding R t y) (hw : W_1.HoldsSets G R)
    (hp : Crit.Pruned C_1 D_1 G (regroup ![[0], [1], [3], []] R))
    (card : Fin n → ℕ) (M : Model G fun i => Fin (card i)) (x : ∀ j, Fin (card j)) :
    outer M t {y} (R 2) (R 3) x = M.effect t y x := by
  let S : Fin 4 → Finset (Fin n) := regroup ![[0], [1], [3], []] R
  have e0 : S 0 = R 0 := by change roleUnion R [0] = _; simp [roleUnion]
  have e1 : S 1 = R 1 := by change roleUnion R [1] = _; simp [roleUnion]
  have e2 : S 2 = R 3 := by change roleUnion R [3] = _; simp [roleUnion]
  have e3 : S 3 = ∅ := by change roleUnion R [] = _; simp [roleUnion]
  have hS : Binding S t y := by
    refine ⟨e0.trans hR.treatment, e1.trans hR.outcome, ?_⟩
    intro i j hij
    have four : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by intro k; omega
    rcases four i with rfl | rfl | rfl | rfl <;>
      rcases four j with rfl | rfl | rfl | rfl <;>
      simp only [e0, e1, e2, e3, disjoint_empty_right, disjoint_empty_left] <;>
      first | exact (hij rfl).elim | exact hR.disjoint _ _ (by decide)
  have hv := reduced_valid dc G hG S t y hS hp card M x
  rw [e2, e3, union_empty] at hv
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hR.treatment] at hw
  obtain ⟨_, ht, hy⟩ := binding_disjoint hR
  rw [mem_union, not_or] at ht
  rw [disjoint_union_right] at hy
  exact (independent_A (dc n card) M hG ht.1 hy.1.symm (hR.disjoint 2 3 (by decide))
    hw x).trans hv

private theorem remove_eq {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (dc : DoCalculus (Fin n) V) (M : Model G V) (hG : Acyclic G)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, V j) :
    outer M t {y} (R 2) (R 3) x =
      outer M t {y} (remove R i v 2) (remove R i v 3) x := by
  have hr := binding_remove hR i v
  obtain ⟨hty, ht, hy⟩ := binding_disjoint hR
  obtain ⟨he, hvz⟩ := union_remove hR i v hv
  rw [he, mem_insert, not_or, mem_union, not_or] at ht
  rw [he, disjoint_insert_right, disjoint_union_right] at hy
  rw [mem_union, not_or] at hvz
  have hab := hr.disjoint 2 3 (by decide)
  have cases : i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl
  · change v ∈ R 2 at hv
    have hs : DSep G {t} {v} (remove R 0 v 2) := by
      change (Crit.dsep ⟨[], []⟩ [0] [4] [2]).HoldsSets G (isolateRole R 0 v) at hd
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
        under_empty] at hd
      rw [← hr.treatment]
      exact hd
    have eq := remove_A dc M hG ht.1 ht.2.1 hvz.1 hy.1 hvz.2 hs x
    have ins : insert v (remove R 0 v 2) = R 2 := by
      change insert v (R 2 \ {v}) = _
      rw [sdiff_singleton_eq_erase, insert_erase hv]
    rw [ins] at eq
    exact eq
  · change v ∈ R 3 at hv
    have hs : DSep G {t} {v} (remove R 1 v 3) ∨
        DSep G {y} {v} (insert t (remove R 1 v 3)) := by
      change (Crit.or (.dsep ⟨[], []⟩ [0] [4] [3])
        (.dsep ⟨[], []⟩ [1] [4] [0, 3])).HoldsSets G (isolateRole R 1 v) at hd
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
        under_empty] at hd
      rw [← singleton_union, ← hr.treatment, ← hr.outcome]
      exact hd
    have eq := remove_B dc M hG hty ht.1 ht.2.2 hvz.1 hy.1 hvz.2 hab hy.2.2 hs x
    have ins : insert v (remove R 1 v 3) = R 3 := by
      change insert v (R 3 \ {v}) = _
      rw [sdiff_singleton_eq_erase, insert_erase hv]
    rw [ins] at eq
    exact eq

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hR hp
  unfold H at hp
  induction hp with
  | base R hc =>
    intro card M x
    rw [eval_binding M hR]
    rcases hc with hc | ⟨hw, hp⟩
    · exact direct (dc n card) M hG hR hc x
    · exact via_reduced dc hG hR hw hp card M x
  | step R i v hv hd _ ih =>
    intro card M x
    have hr := binding_remove hR i v
    rw [← ih hr card M x, eval_binding M hR, eval_binding M hr]
    exact remove_eq (dc n card) M hG hR i v hv hd x

end IdTheory.Discovered.Shape47

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape47.F IdTheory.Discovered.Shape47.H :=
  IdTheory.Discovered.Shape47.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape47.F IdTheory.Discovered.Shape47.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape47.sufficient

#print axioms IdTheory.Discovered.Shape47.sufficient
