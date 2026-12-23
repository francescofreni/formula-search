import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape23

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T])) ∨ ((({Y} ⊥ {B} | {T, A} in G) ∨ ({B} ⊥ {T, A} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])))) ∨ ((({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {T, B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[bar T,A,B]) ∧ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({A, B} ⊥ {Y} | {T} in G[under A,B])))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.dsep ⟨[], []⟩ [3] [0, 2] [])) (.and (.dsep ⟨[0, 2], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [0, 3] [])) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0]))))) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[0, 2, 3], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[], [2, 3]⟩ [2, 3] [1] [0])))))))
set_option maxHeartbeats 800000

section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {X Y Z S : Finset ι}

-- The finite iterations in the definitions of ancestry and reachability
-- have stabilized once the number of iterations reaches the number of nodes.
private theorem saturated (f : Finset ι → Finset ι) (inc : ∀ U, U ⊆ f U)
    (U : Finset ι) :
    f (f^[Fintype.card ι] U) = f^[Fintype.card ι] U := by
  have grow : ∀ k : ℕ, f (f^[k] U) ≠ f^[k] U → k < (f (f^[k] U)).card := by
    intro k
    induction k with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _)
        (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc _, Ne.symm h⟩))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have hk := ih (fun e => h (congrArg f e))
      exact lt_of_le_of_lt (Nat.succ_le_of_lt hk)
        (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc _, Ne.symm h⟩))
  by_contra h
  exact (not_lt_of_ge (Finset.card_le_univ _)) (grow _ h)

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_base (f : Finset ι → Finset ι) (inc : ∀ U, U ⊆ f U)
    (U : Finset ι) (k : ℕ) : U ⊆ f^[k] U := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (inc _)

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_sub (f g : Finset ι → Finset ι)
    (step : ∀ U W, U ⊆ W → f U ⊆ g W) {U W : Finset ι}
    (h : U ⊆ W) (k : ℕ) : f^[k] U ⊆ g^[k] W := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step _ _ ih

private theorem anc_sub (e : H.Sub G) {U W : Finset ι} (h : U ⊆ W) :
    ancestors H U ⊆ ancestors G W := by
  refine iter_sub (addParents H) (addParents G) ?_ h _
  intro A B ab
  apply Finset.union_subset_union ab
  intro j hj
  obtain ⟨hj, i, hi, hji⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj, i, ab hi, e i hji⟩

private theorem dir_sub (e : H.Sub G) {X' Y' : Finset ι}
    (hx : X' ⊆ X) (hy : Y' ⊆ Y) (h : DSepDir G X Y Z) : DSepDir H X' Y' Z := by
  let A := ancestors H (X' ∪ Y' ∪ Z)
  let B := ancestors G (X ∪ Y ∪ Z)
  have ab : A ⊆ B := anc_sub e (union_subset_union (union_subset_union hx hy) Subset.rfl)
  have adj : ∀ i j, moralAdj H A i j → moralAdj G B i j := by
    rintro i j ⟨hi, hj, hm⟩
    refine ⟨ab hi, ab hj, ?_⟩
    rcases hm with m | m | ⟨c, hc, ic, jc⟩
    · exact Or.inl (e i m)
    · exact Or.inr (Or.inl (e j m))
    · exact Or.inr (Or.inr ⟨c, ab hc, e c ic, e c jc⟩)
  refine Finset.disjoint_of_subset_right (sdiff_subset_sdiff hy Subset.rfl)
    (Finset.disjoint_of_subset_left ?_ h)
  refine iter_sub (addNeighbours H A Z) (addNeighbours G B Z) ?_
    (sdiff_subset_sdiff hx Subset.rfl) _
  intro U W uw
  apply Finset.union_subset_union uw
  intro j hj
  obtain ⟨hj, hz, i, hi, hm⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hj, hz, i, uw hi, adj i j hm⟩

private theorem sep_sub (e : H.Sub G) {X' Y' : Finset ι}
    (hx : X' ⊆ X) (hy : Y' ⊆ Y) (h : DSep G X Y Z) : DSep H X' Y' Z :=
  ⟨dir_sub e hx hy h.1, dir_sub e hy hx h.2⟩

private def ParentsClosed (G : Graph ι) (A : Finset ι) : Prop :=
  ∀ i ∈ A, G i ⊆ A

private theorem anc_closed (G : Graph ι) (U : Finset ι) :
    ParentsClosed G (ancestors G U) := by
  have e : addParents G (ancestors G U) = ancestors G U :=
    saturated (addParents G) (fun _ => subset_union_left) U
  intro i hi j hj
  rw [← e]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem anc_min {U W : Finset ι} (h : U ⊆ W) (hw : ParentsClosed G W) :
    ancestors G U ⊆ W := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine union_subset ih ?_
    intro j hj
    obtain ⟨_, i, hi, hj⟩ := mem_filter.mp hj
    exact hw i (ih hi) hj

-- The component reached from Y at empty conditioning is closed under
-- parents, and separation ensures that it misses X.
private theorem closed_of_sep (h : DSep G X Y ∅) :
    ∃ R, Y ⊆ R ∧ Disjoint X R ∧ ParentsClosed G R := by
  let A := ancestors G (Y ∪ X)
  let f := addNeighbours G A ∅
  let U := f^[Fintype.card ι] Y
  have inc : ∀ W, W ⊆ f W := fun _ => subset_union_left
  have hu : Disjoint U X := by
    simpa only [DSepDir, union_empty, sdiff_empty, U, f, A] using h.2
  have ha : Y ∪ X ⊆ A := iter_base (addParents G) (fun _ => subset_union_left) _ _
  refine ⟨U ∩ A, subset_inter (iter_base f inc _ _) (subset_union_left.trans ha),
    Finset.disjoint_of_subset_right inter_subset_left hu.symm, ?_⟩
  intro i hi j hj
  obtain ⟨hiu, hia⟩ := mem_inter.mp hi
  have hja : j ∈ A := anc_closed G _ i hia hj
  refine mem_inter.mpr ⟨?_, hja⟩
  have e : f U = U := saturated f inc Y
  rw [← e]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, notMem_empty _,
    i, hiu, hia, hja, Or.inl hj⟩)

private theorem dir_of_invariant (P : ι → Prop)
    (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (step : ∀ i j, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → P i → P j) :
    DSepDir G X Y Z := by
  let f := addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z
  have inv : ∀ n : ℕ, ∀ i ∈ f^[n] (X \ Z), P i := by
    intro n
    induction n with
    | zero => exact fun i hi => hx i (mem_sdiff.mp hi).1
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih j hj
      obtain ⟨_, _, i, hi, ha⟩ := mem_filter.mp hj
      exact step i j ha (ih i hi)
  exact Finset.disjoint_left.mpr fun i hi hj =>
    hy i (mem_sdiff.mp hj).1 (inv _ i hi)

-- For roots X and Z it suffices to enclose Y in a parent-closed
-- set missing X. No moral edge of the ancestral graph then touches X.
private theorem sep_roots {R : Finset ι} (hy : Y ⊆ R) (hd : Disjoint X R)
    (hc : ParentsClosed G R) (roots : ∀ i ∈ X ∪ Z, G i = ∅) :
    DSep G X Y Z := by
  have pa : ∀ i ∈ X ∪ R ∪ Z, ∀ j ∈ G i, i ∈ R ∧ j ∈ R := by
    intro i hi j hj
    by_cases h : i ∈ X ∪ Z
    · rw [roots i h] at hj
      exact (notMem_empty j hj).elim
    have hiR : i ∈ R := by
      simp only [mem_union] at hi h
      tauto
    exact ⟨hiR, hc i hiR hj⟩
  have sub : ancestors G (X ∪ Y ∪ Z) ⊆ X ∪ R ∪ Z := by
    apply anc_min (union_subset_union (union_subset_union Subset.rfl hy) Subset.rfl)
    exact fun i hi j hj => mem_union_left _ (mem_union_right _ (pa i hi j hj).2)
  have adj : ∀ i j, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → i ∈ R ∧ j ∈ R := by
    rintro i j ⟨hi, hj, h⟩
    rcases h with h | h | ⟨c, hca, hic, hjc⟩
    · exact pa i (sub hi) j h
    · exact (pa j (sub hj) i h).symm
    · exact ⟨(pa c (sub hca) i hic).2, (pa c (sub hca) j hjc).2⟩
  have hnot : ∀ i ∈ Y, i ∉ X :=
    fun _ hi => Finset.disjoint_left.mp hd.symm (hy hi)
  constructor
  · apply dir_of_invariant (fun i => i ∈ X) (fun _ h => h) hnot
    intro i j hij hi
    exact (Finset.disjoint_left.mp hd hi (adj i j hij).1).elim
  · apply dir_of_invariant (fun i => i ∉ X) hnot (fun _ h hn => hn h)
    rw [Finset.union_comm Y X]
    exact fun i j hij _ => Finset.disjoint_left.mp hd.symm (adj i j hij).2

private theorem sep_bar_of_closed {R : Finset ι} (hy : Y ⊆ R) (hd : Disjoint X R)
    (hc : ParentsClosed G R) : DSep (bar G X) X Y ∅ := by
  apply sep_roots hy hd
  · intro i hi
    have h : i ∉ X := Finset.disjoint_left.mp hd.symm hi
    simpa [bar, h] using hc i hi
  · intro i hi
    rw [union_empty] at hi
    simp [bar, hi]

private theorem sep_reverse (h : DSep (under G X) X S ∅) :
    DSep (bar G S) X S ∅ := by
  obtain ⟨R, hx, hd, hc⟩ := closed_of_sep h.symm
  apply DSep.symm
  apply sep_bar_of_closed hx hd
  intro i hi j hj
  by_cases h : j ∈ X
  · exact hx h
  · exact hc i hi (mem_sdiff.mpr ⟨hj, h⟩)

private theorem sep_given_roots (h : DSep (bar G (X ∪ S)) X Y ∅) :
    DSep (bar (bar G S) X) Y X S := by
  have e : bar (bar G S) X = bar G (X ∪ S) := by
    funext i
    by_cases hi : i ∈ X <;> simp [bar, hi]
  rw [e]
  obtain ⟨R, hy, hd, hc⟩ := closed_of_sep h
  exact (sep_roots hy hd hc (fun i hi => by simp [bar, hi])).symm

private theorem sep_null (h : DSep (bar G (X ∪ S)) X Y ∅) (hs : DSep G X S ∅) :
    DSep (bar G X) X Y ∅ := by
  obtain ⟨R, hy, hd, hc⟩ := closed_of_sep h
  obtain ⟨U, hsu, hdu, hcu⟩ := closed_of_sep hs
  apply sep_bar_of_closed (hy.trans (subset_union_left (s₂ := U)))
    (Finset.disjoint_union_right.mpr ⟨hd, hdu⟩)
  intro i hi
  by_cases hu : i ∈ U
  · exact (hcu i hu).trans subset_union_right
  have hx : i ∉ X := Finset.disjoint_left.mp hd.symm ((mem_union.mp hi).resolve_right hu)
  have hn : i ∉ S := fun hs' => hu (hsu hs')
  have hsub := hc i ((mem_union.mp hi).resolve_right hu)
  simp only [bar, mem_union, hx, hn, or_self, ite_false] at hsub
  exact hsub.trans subset_union_left

end GraphFacts


section Probability

open Function
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t y a b w : ι} {S D : Finset ι}

private theorem off_single (w : ι) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {w} x, f z = ∑ u : V w, f (update x w u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton]
    using sum_off_insert (notMem_empty w) x f

private theorem sum_off_marg (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) (h : Disjoint S D) :
    ∑ z ∈ off S x, marg f (S ∪ D) z = marg f D x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hid, hsd⟩ := disjoint_insert_left.mp h
    have h' : i ∉ S ∪ D := by simp [hi, hid]
    rw [sum_off_insert hi, Finset.insert_union]
    simp only [sum_marg_insert f h', ih hsd]

private theorem total_set (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) (hy : y ∉ S)
    (hp : ∀ z ∈ off S x, 0 < marg f S z) :
    cond f {y} ∅ x =
      ∑ z ∈ off S x, cond f S ∅ z * cond f {y} S z := by
  simp only [cond, union_empty, marg_empty]
  rw [← sum_off_marg f x (disjoint_singleton_right.mpr hy), Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.union_comm S, div_mul_div_comm, mul_comm (∑ w, f w),
    mul_div_mul_left _ _ (hp z hz).ne']

private theorem cond_update (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) (u : V w)
    (hw : w ∉ S ∪ D) : cond f S D (update x w u) = cond f S D x :=
  cond_congr f _ _ fun _ hi => update_of_ne (by rintro rfl; exact hw hi) _ _

private theorem obs_pos (M : Model G V) (D : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

-- The inner sum rebinds t only. The outer sum integrates the mediators S.
private noncomputable def innerAvg (M : Model G V) (t y : ι) (S : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ u : V t, cond M.joint {t} ∅ (update x t u) *
    cond M.joint {y} (insert t S) (update x t u)

private noncomputable def adjust (M : Model G V) (t y : ι) (S : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off S x, cond M.joint S {t} z * innerAvg M t y S z

private noncomputable def pairAvg (M : Model G V) (t y a b : ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off {a, b} x, cond M.joint {a} {t} z *
    (cond M.joint {b} {t} z * innerAvg M t y {a, b} z)

private theorem inner_empty (M : Model G V) (hty : t ≠ y) (x : ∀ i, V i) :
    innerAvg M t y ∅ x = cond M.joint {y} ∅ x :=
  (cond_total M.joint (notMem_empty t) hty.symm x (fun _ => obs_pos M _ _)).symm

variable (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
include dc hG

private theorem obs_ci {Y Z W : Finset ι} (hyz : Disjoint Y Z) (hyw : Disjoint Y W)
    (hzw : Disjoint Z W) (h : DSep G Y Z W) (x : ∀ i, V i) :
    cond M.joint Y (Z ∪ W) x = cond M.joint Y W x := by
  simpa only [Model.doJoint_empty] using
    dc.rule1 G hG M ∅ Y Z W x x (fun _ _ => rfl) (by simp) (by simp) (by simp)
      hyz hyw hzw (by simpa using h)

private theorem exchange {Y Z W : Finset ι} (hyz : Disjoint Y Z) (hyw : Disjoint Y W)
    (hzw : Disjoint Z W) (h : DSep (under G Z) Y Z W) (x : ∀ i, V i) :
    cond M.joint Y (Z ∪ W) x = cond (M.doJoint Z x) Y W x := by
  simpa only [Model.doJoint_empty, empty_union] using
    dc.rule2 G hG M ∅ Y Z W x x (fun _ _ => rfl) (by simp) (by simp) (by simp)
      hyz hyw hzw (by simpa using h)

private theorem drop_do {Y Z : Finset ι} (hyz : Disjoint Y Z)
    (h : DSep (bar G Z) Y Z ∅) (x : ∀ i, V i) :
    cond (M.doJoint Z x) Y ∅ x = cond M.joint Y ∅ x := by
  simpa only [Model.doJoint_empty, empty_union] using
    dc.rule3 G hG M ∅ Y Z ∅ x x (fun _ _ => rfl) (by simp) (by simp) (by simp)
      hyz (by simp) (by simp) (by simpa using h)

private theorem null_effect (hty : t ≠ y) (h : DSep (bar G {t}) {t} {y} ∅)
    (x : ∀ i, V i) : cond M.joint {y} ∅ x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  exact (drop_do dc hG M (by simp [hty.symm]) h.symm x).symm


-- With S intervened upon, expand over t, then remove the intervention
-- from the treatment law and exchange it for an observation in the outcome.
private theorem inner_do (hty : t ≠ y) (ht : t ∉ S) (hy : y ∉ S)
    (h₁ : DSep (under G {t}) {t} S ∅)
    (h₂ : DSep (under G S) S {y} {t}) (x : ∀ i, V i) :
    innerAvg M t y S x = cond (M.doJoint S x) {y} ∅ x := by
  have eq : ∀ u : V t, M.doJoint S x = M.doJoint S (update x t u) := by
    intro u
    exact M.doJoint_congr S fun i hi =>
      (update_of_ne (by rintro rfl; exact ht hi) _ _).symm
  rw [cond_total (M.doJoint S x) (notMem_empty t) hty.symm x (fun u => by
    rw [eq u]
    exact M.marg_doJoint_pos _ _ _)]
  unfold innerAvg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [eq u, drop_do dc hG M (disjoint_singleton_left.mpr ht) (sep_reverse h₁)]
  have ex := exchange dc hG M (disjoint_singleton_left.mpr hy)
    (by simp [hty.symm]) (disjoint_singleton_right.mpr ht) h₂.symm (update x t u)
  rw [Finset.union_comm S, singleton_union] at ex
  rw [ex, LawfulSingleton.insert_empty_eq]

private theorem outcome_do (hty : t ≠ y) (ht : t ∉ S) (hy : y ∉ S)
    (h₀ : DSep (bar G ({t} ∪ S)) {t} {y} ∅)
    (h₂ : DSep (under G S) S {y} {t}) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) {y} S z = cond (M.doJoint S z) {y} ∅ z := by
  have sub : (under (bar G {t}) S).Sub (under G S) := by
    intro i
    apply sdiff_subset_sdiff _ Subset.rfl
    by_cases hi : i = t <;> simp [bar, hi]
  have h₂' : DSep (under (bar G {t}) S) {y} S {t} :=
    sep_sub sub Subset.rfl Subset.rfl h₂.symm
  have ex := dc.rule2 G hG M {t} {y} S ∅ z z (fun _ _ => rfl)
    (by simp [hty]) (disjoint_singleton_left.mpr ht) (by simp)
    (disjoint_singleton_left.mpr hy) (by simp) (by simp) (by simpa using h₂')
  have dr := dc.rule3 G hG M S {y} {t} ∅ z z (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hy) (disjoint_singleton_right.mpr ht) (by simp)
    (by simp [hty.symm]) (by simp) (by simp) (by simpa using sep_given_roots h₀)
  rw [union_empty, Finset.union_comm {t} S] at ex
  exact ex.trans dr

private theorem front_door (hty : t ≠ y) (ht : t ∉ S) (hy : y ∉ S)
    (h₀ : DSep (bar G ({t} ∪ S)) {t} {y} ∅)
    (h₁ : DSep (under G {t}) {t} S ∅)
    (h₂ : DSep (under G S) S {y} {t}) (x : ∀ i, V i) :
    adjust M t y S x = M.effect t y x := by
  have eq : ∀ z ∈ off S x, M.doJoint {t} x = M.doJoint {t} z := by
    intro z hz
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi]
    exact ((mem_filter.mp hz).2 t ht).symm
  rw [M.effect_eq_cond hG, total_set _ x hy (fun z hz => by
    rw [eq z hz]
    exact M.marg_doJoint_pos _ _ _)]
  unfold adjust
  refine Finset.sum_congr rfl fun z hz => ?_
  have ex := exchange dc hG M (disjoint_singleton_right.mpr ht)
    (by simp) (by simp) h₁.symm z
  rw [union_empty] at ex
  rw [eq z hz, ex, inner_do dc hG M hty ht hy h₁ h₂,
    outcome_do dc hG M hty ht hy h₀ h₂]


-- An extra variable can be integrated out if it drops out of the
-- outcome conditional or its own law is independent of t and S.
private def CanSum (M : Model G V) (t y w : ι) (S : Finset ι) : Prop :=
  (∀ z, cond M.joint {y} (insert w (insert t S)) z =
    cond M.joint {y} (insert t S) z) ∨ DSep G {w} (insert t S) ∅

private theorem sum_outcome (htw : t ≠ w) (hyw : y ≠ w) (hw : w ∉ S)
    (h : CanSum M t y w S) (x : ∀ i, V i) (u : V t) :
    ∑ v : V w, cond M.joint {w} {t} (update x w v) *
      cond M.joint {y} (insert w (insert t S)) (update (update x t u) w v) =
      cond M.joint {y} (insert t S) (update x t u) := by
  have hn : w ∉ insert t S := by simp [htw.symm, hw]
  rcases h with h | h
  · have he : ∀ v : V w,
        cond M.joint {y} (insert t S) (update (update x t u) w v) =
        cond M.joint {y} (insert t S) (update x t u) :=
      fun v => cond_update _ _ _ (by simp [hyw.symm, htw.symm, hw])
    simp only [h, he, ← Finset.sum_mul]
    rw [sum_cond_one _ (show w ∉ ({t} : Finset ι) by simp [htw.symm]) x
      (obs_pos M _ _), one_mul]
  · have ht : DSep G {w} {t} ∅ :=
      sep_sub (fun _ => Subset.rfl) Subset.rfl
        (singleton_subset_iff.mpr (mem_insert_self _ _)) h
    rw [cond_total M.joint hn hyw (update x t u) (fun _ => obs_pos M _ _)]
    refine Finset.sum_congr rfl fun v _ => ?_
    have h₁ := obs_ci dc hG M (by simp [htw.symm]) (by simp) (by simp)
      ht (update x w v)
    have h₂ := obs_ci dc hG M (disjoint_singleton_left.mpr hn) (by simp) (by simp)
      h (update (update x t u) w v)
    rw [union_empty] at h₁ h₂
    rw [h₁, h₂, update_comm htw, cond_update M.joint (update x w v) u
      (S := {w}) (D := ∅) (by simp [htw])]

private theorem sum_inner (htw : t ≠ w) (hyw : y ≠ w) (hw : w ∉ S)
    (h : CanSum M t y w S) (x : ∀ i, V i) :
    ∑ v : V w, cond M.joint {w} {t} (update x w v) *
      innerAvg M t y (insert w S) (update x w v) = innerAvg M t y S x := by
  unfold innerAvg
  simp only [Finset.mul_sum, Finset.insert_comm t w]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← sum_outcome dc hG M htw hyw hw h x u, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [update_comm htw.symm, cond_update M.joint (update x t u) v
    (S := {t}) (D := ∅) (by simp [htw.symm]), mul_left_comm]

private theorem pair_to_single (htb : t ≠ b) (hyb : y ≠ b) (hab : a ≠ b)
    (h : CanSum M t y b {a}) (x : ∀ i, V i) :
    pairAvg M t y a b x = adjust M t y {a} x := by
  have hb : b ∉ ({a} : Finset ι) := by simp [hab.symm]
  unfold pairAvg adjust
  rw [Finset.pair_comm a b, sum_off_insert hb]
  refine Finset.sum_congr rfl fun z _ => ?_
  have he : ∀ v : V b, cond M.joint {a} {t} (update z b v) = cond M.joint {a} {t} z :=
    fun v => cond_update _ _ _ (by simp [hab.symm, htb.symm])
  simp only [he, ← Finset.mul_sum]
  rw [sum_inner dc hG M htb hyb hb h]

private theorem single_to_null (hta : t ≠ a) (hya : y ≠ a) (hty : t ≠ y)
    (h : CanSum M t y a ∅) (x : ∀ i, V i) :
    adjust M t y {a} x = cond M.joint {y} ∅ x := by
  unfold adjust
  rw [off_single, ← inner_empty M hty]
  exact sum_inner dc hG M hta hya (notMem_empty _) h x


private theorem case_null (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h : DSep G {y} {a, b} {t}) (hn : DSep (bar G {t}) {t} {y} ∅)
    (x : ∀ i, V i) : pairAvg M t y a b x = M.effect t y x := by
  have ha : DSep G {y} {a} {t} :=
    sep_sub (fun _ => Subset.rfl) Subset.rfl
      (singleton_subset_iff.mpr (mem_insert_self _ _)) h
  have ea : ∀ z, cond M.joint {y} {t, a} z = cond M.joint {y} {t} z := by
    intro z
    have e := obs_ci dc hG M (by simp [hya]) (by simp [hty.symm]) (by simp [hta.symm]) ha z
    rwa [Finset.union_comm, singleton_union] at e
  have eb : CanSum M t y b {a} := by
    left
    intro z
    have e := obs_ci dc hG M (by simp [hya, hyb]) (by simp [hty.symm])
      (by simp [hta, htb]) h z
    rw [Finset.union_comm, singleton_union] at e
    rw [Finset.insert_comm b t, Finset.pair_comm b a, ea]
    exact e
  have ea' : CanSum M t y a ∅ := by
    left
    intro z
    rw [Finset.insert_comm a t]
    exact ea z
  rw [pair_to_single dc hG M htb hyb hab eb,
    single_to_null dc hG M hta hya hty ea', null_effect dc hG M hty hn]

private theorem case_single (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hw : DSep G {y} {b} {t, a} ∨ DSep G {b} {t, a} ∅)
    (h₀ : DSep (bar G ({t} ∪ {a})) {t} {y} ∅)
    (hm : DSep G {t} {a} ∅ ∨
      DSep (under G {t}) {t} {a} ∅ ∧ DSep (under G {a}) {a} {y} {t})
    (x : ∀ i, V i) : pairAvg M t y a b x = M.effect t y x := by
  have eb : CanSum M t y b {a} := by
    rcases hw with hw | hw
    · left
      intro z
      simpa only [singleton_union] using obs_ci dc hG M
        (by simp [hyb]) (by simp [hty.symm, hya]) (by simp [htb.symm, hab.symm]) hw z
    · exact Or.inr hw
  rw [pair_to_single dc hG M htb hyb hab eb]
  rcases hm with hm | ⟨h₁, h₂⟩
  · have ea : CanSum M t y a ∅ := Or.inr hm.symm
    rw [single_to_null dc hG M hta hya hty ea,
      null_effect dc hG M hty (sep_null h₀ hm)]
  · exact front_door dc hG M hty (by simp [hta]) (by simp [hya]) h₀ h₁ h₂ x

private theorem case_joint (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h : DSep G {a} {b} {t})
    (h₀ : DSep (bar G ({t} ∪ {a, b})) {t} {y} ∅)
    (h₁ : DSep (under G {t}) {t} {a, b} ∅)
    (h₂ : DSep (under G {a, b}) {a, b} {y} {t})
    (x : ∀ i, V i) : pairAvg M t y a b x = M.effect t y x := by
  rw [← front_door dc hG M hty (by simp [hta, htb]) (by simp [hya, hyb]) h₀ h₁ h₂]
  unfold pairAvg adjust
  refine Finset.sum_congr rfl fun z _ => ?_
  have e := obs_ci dc hG M (by simp [hab]) (by simp [hta.symm]) (by simp [htb.symm]) h z
  rw [singleton_union] at e
  rw [← mul_assoc, ← e, mul_comm (cond M.joint {a} _ _),
    cond_mul_cond _ _ _ _ _ (obs_pos M _ _).ne']
  simp only [cond, Finset.insert_union, singleton_union]


omit dc hG in
private theorem pair_swap (t y a b : ι) (x : ∀ i, V i) :
    pairAvg M t y a b x = pairAvg M t y b a x := by
  unfold pairAvg
  rw [Finset.pair_comm a b]
  exact Finset.sum_congr rfl fun z _ => mul_left_comm _ _ _

omit dc hG in
private theorem eval_shape (r : Fin 4 → ι) (x : ∀ i, V i) :
    (F.map r).eval M.joint x = pairAvg M (r 0) (r 1) (r 2) (r 3) x := by
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, ← off.eq_def, off_single,
    pairAvg, innerAvg]

end Probability

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  rw [eval_shape]
  rcases hc with ⟨h, hn⟩ | ⟨hw, h₀, hm⟩ | ⟨hw, h₀, hm⟩ | ⟨h, h₀, h₁, h₂⟩
  · exact case_null (dc n card) hG M hty hta htb hya hyb hab h hn x
  · exact case_single (dc n card) hG M hty hta htb hya hyb hab hw h₀ hm x
  · rw [pair_swap]
    exact case_single (dc n card) hG M hty htb hta hyb hya hab.symm hw h₀ hm x
  · exact case_joint (dc n card) hG M hty hta htb hya hyb hab h h₀ h₁ h₂ x

end IdTheory.Discovered.Shape23

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape23.F IdTheory.Discovered.Shape23.C :=
  IdTheory.Discovered.Shape23.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape23.F IdTheory.Discovered.Shape23.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape23.sufficient

#print axioms IdTheory.Discovered.Shape23.sufficient
