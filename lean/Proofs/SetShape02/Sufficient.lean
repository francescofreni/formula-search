import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape02

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.prob 1 {0, 2, 3}))))

/-- The criterion: ((({Y} ⊥ {T} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G)) ∨ (({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G)) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({B} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({Y} ⊥ {B} | {T} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[], [0]⟩ [3] [0] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[0], []⟩ [1] [3] [0]))))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])))))]

/-- A step to the effect: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_1 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G)) ∨ ({C} ⊥ {T} | {A, B} in G) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {B} in G[bar T]) ∧ ({C} ⊥ {T} | {B} in G[under T])) ∨ (({C} ⊥ {Y} | {A, B} in G[bar T]) ∧ (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)))). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.or (.dsep ⟨[], []⟩ [4] [0] [2, 3]) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[0], []⟩ [2] [4] [3]) (.dsep ⟨[], [0]⟩ [4] [0] [3]))) (.and (.dsep ⟨[0], []⟩ [4] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))) D
private theorem iterate_subset {ι : Type*} [DecidableEq ι]
    {f g : Finset ι → Finset ι} (step : ∀ {S U}, S ⊆ U → f S ⊆ g U)
    (S : Finset ι) (n : ℕ) : f^[n] S ⊆ g^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step ih

-- Deleting edges can only shrink the ancestral set and moral reachability.
private theorem dsep_of_subgraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H : Graph ι} (hGH : G.Sub H) {X Y Z : Finset ι} (h : DSep H X Y Z) :
    DSep G X Y Z := by
  have ha (S : Finset ι) : ancestors G S ⊆ ancestors H S := by
    unfold ancestors
    apply iterate_subset
    intro U W hUW j hj
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨i, hi, hj⟩
    · exact Or.inl (hUW hj)
    · exact Or.inr ⟨i, hUW hi, hGH i hj⟩
  have reach (S U : Finset ι) :
      (addNeighbours G (ancestors G S) Z)^[Fintype.card ι] U ⊆
        (addNeighbours H (ancestors H S) Z)^[Fintype.card ι] U := by
    apply iterate_subset
    intro R R' hRR' j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨hjZ, i, hiR, hi, hj, hadj⟩
    · exact Or.inl (hRR' hj)
    · refine Or.inr ⟨hjZ, i, hRR' hiR, ha S hi, ha S hj, ?_⟩
      rcases hadj with hj | hi | ⟨c, hc, hi, hj⟩
      · exact Or.inl (hGH i hj)
      · exact Or.inr (Or.inl (hGH j hi))
      · exact Or.inr (Or.inr ⟨c, ha S hc, hGH c hi, hGH c hj⟩)
  exact ⟨disjoint_of_subset_left (reach _ _) h.1, disjoint_of_subset_left (reach _ _) h.2⟩

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {X Y Z W K T A B : Finset ι}

-- Partition each sum into assignments of the outer and inner blocks.
private theorem split_sum (h : Disjoint A B) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z =
      ∑ z ∈ off B x, ∑ w ∈ off A z, f w := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert a A ha ih =>
    obtain ⟨hb, hab⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [ha, hb]), ih hab]
    exact sum_congr rfl fun z _ => (sum_off_insert ha z f).symm

private theorem sum_margin (h : Disjoint A B) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off A x, marg f (A ∪ B) z = marg f B x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert a A ha ih =>
    obtain ⟨hb, hab⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert ha]
    have hn : a ∉ A ∪ B := by simp [ha, hb]
    simp only [sum_marg_insert f hn, ih hab]

variable (M : Model G V)

-- The intervention, if present, uses the current assignment.
private def pr (X Y W : Finset ι) (x : ∀ j, V j) : ℝ :=
  cond (M.doJoint X x) Y W x

private theorem fixed_off {z x : ∀ j, V j} (hz : z ∈ off Z x)
    (hd : Disjoint Z W) : ∀ i ∈ W, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_right.mp hd hi)

private theorem pr_fixed {z x : ∀ j, V j} (hz : z ∈ off Z x)
    (hd : Disjoint Z (X ∪ (Y ∪ W))) :
    pr M X Y W z = pr M X Y W x := by
  obtain ⟨hx, hyw⟩ := disjoint_union_right.mp hd
  unfold pr
  rw [M.doJoint_congr X (fixed_off hz hx)]
  exact cond_congr _ _ _ (fixed_off hz hyw)

private theorem chain (X Z Y W : Finset ι) (x : ∀ j, V j) :
    pr M X Z W x * pr M X Y (Z ∪ W) x = pr M X (Z ∪ Y) W x := by
  unfold pr cond
  rw [union_assoc, union_left_comm Z Y W, div_mul_div_comm,
    mul_comm (marg _ W x), mul_div_mul_left _ _ (M.marg_doJoint_pos X (Z ∪ W) x).ne']

private theorem sum_joint (hzx : Disjoint Z X) (hzy : Disjoint Z Y)
    (hzw : Disjoint Z W) (x : ∀ j, V j) :
    ∑ z ∈ off Z x, pr M X (Z ∪ Y) W z = pr M X Y W x := by
  unfold pr cond
  rw [union_assoc, ← sum_margin (disjoint_union_right.mpr ⟨hzy, hzw⟩) x
    (M.doJoint X x), Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (fixed_off hz hzx), marg_congr _ W (fixed_off hz hzw)]

private theorem normalized (hzk : Disjoint Z K) (x : ∀ j, V j) :
    ∑ z ∈ off Z x, pr M ∅ Z K z = 1 := by
  have h := sum_joint M (disjoint_empty_right Z) (disjoint_empty_right Z) hzk x
  rw [union_empty] at h
  rw [h]
  unfold pr cond
  rw [empty_union, div_self (M.marg_doJoint_pos _ _ _).ne']

-- Averaging works either by matching the mixing distribution to the
-- conditional law of Z or by showing the outcome ignores Z.
private theorem average (hzx : Disjoint Z X) (hzy : Disjoint Z Y)
    (hzw : Disjoint Z W) (hzk : Disjoint Z K)
    (h : pr M ∅ Z K = pr M X Z W ∨ pr M X Y (Z ∪ W) = pr M X Y W)
    (x : ∀ j, V j) :
    ∑ z ∈ off Z x, pr M ∅ Z K z * pr M X Y (Z ∪ W) z =
      pr M X Y W x := by
  rcases h with h | h
  · simp only [h, chain, sum_joint M hzx hzy hzw]
  · rw [h]
    calc
      _ = ∑ z ∈ off Z x, pr M ∅ Z K z * pr M X Y W x := by
        refine sum_congr rfl fun z hz => ?_
        rw [pr_fixed M hz (X := X) (Y := Y) (W := W)
          (disjoint_union_right.mpr ⟨hzx, disjoint_union_right.mpr ⟨hzy, hzw⟩⟩)]
      _ = _ := by rw [← sum_mul, normalized M hzk, one_mul]

private theorem reduce_sum {S : Finset ι} (hzs : Disjoint Z S)
    (hzx : Disjoint Z X) (hzy : Disjoint Z Y) (hzw : Disjoint Z W)
    (hzk : Disjoint Z K)
    (h : pr M ∅ Z K = pr M X Z W ∨ pr M X Y (Z ∪ W) = pr M X Y W)
    (x : ∀ j, V j) (g w : (∀ j, V j) → ℝ)
    (hw : ∀ z u, u ∈ off Z z → w u = w z)
    (hg : ∀ u, g u = w u * (pr M ∅ Z K u * pr M X Y (Z ∪ W) u)) :
    ∑ u ∈ off (Z ∪ S) x, g u = ∑ z ∈ off S x, w z * pr M X Y W z := by
  rw [split_sum hzs]
  refine sum_congr rfl fun z _ => ?_
  rw [← average M hzx hzy hzw hzk h z, Finset.mul_sum]
  exact sum_congr rfl fun u hu => by rw [hg, hw z u hu]

private def weight (T A B : Finset ι) (z : ∀ j, V j) : ℝ :=
  pr M ∅ A B z * pr M ∅ B T z

private theorem weight_fixed (hzt : Disjoint Z T) (hzab : Disjoint Z (A ∪ B))
    (hzb : Disjoint Z B) (z u : ∀ j, V j) (hu : u ∈ off Z z) :
    weight M T A B u = weight M T A B z := by
  unfold weight
  have hab : Disjoint Z (∅ ∪ (A ∪ B)) := by rwa [empty_union]
  have hbt : Disjoint Z (∅ ∪ (B ∪ T)) := by
    rw [empty_union]
    exact disjoint_union_right.mpr ⟨hzb, hzt⟩
  rw [pr_fixed M hu hab, pr_fixed M hu hbt]

private def value (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M T A B z * pr M ∅ Y (T ∪ (A ∪ B)) z

private theorem eval_value (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    value, weight, off, pr, M.doJoint_empty, mul_assoc]

-- The same first reduction applies in the observational and interventional cases.
private theorem collapse_A (hab : Disjoint A B) (hat : Disjoint A T)
    (hay : Disjoint A Y) (hax : Disjoint A X) (haw : Disjoint A W)
    (he : pr M ∅ Y (T ∪ (A ∪ B)) = pr M X Y (A ∪ W))
    (h : pr M ∅ A B = pr M X A W ∨ pr M X Y (A ∪ W) = pr M X Y W)
    (x : ∀ j, V j) :
    value M T Y A B x = ∑ z ∈ off B x, pr M ∅ B T z * pr M X Y W z := by
  unfold value
  refine reduce_sum M hab hax hay haw hab h x _ (pr M ∅ B T) ?_ ?_
  · intro z u hu
    exact pr_fixed M hu (by rw [empty_union]; exact disjoint_union_right.mpr ⟨hab, hat⟩)
  · intro u
    unfold weight
    rw [he, mul_assoc, mul_left_comm]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem ignore_obs (hyz : Disjoint Y Z) (hyw : Disjoint Y W)
    (hzw : Disjoint Z W) (hs : DSep G Y Z W) :
    pr M ∅ Y (Z ∪ W) = pr M ∅ Y W := by
  funext x
  exact dc.rule1 G hG M ∅ Y Z W x x (fun _ _ => rfl)
    (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    hyz hyw hzw (by simpa only [bar_empty, empty_union])

private theorem exchange (hyt : Disjoint Y T) (hyw : Disjoint Y W)
    (htw : Disjoint T W) (hs : DSep (under G T) Y T W) :
    pr M ∅ Y (T ∪ W) = pr M T Y W := by
  funext x
  have e := dc.rule2 G hG M ∅ Y T W x x (fun _ _ => rfl)
    (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    hyt hyw htw (by simpa only [bar_empty, empty_union])
  rw [empty_union] at e
  exact e

private theorem remove_action (hat : Disjoint A T) (hab : Disjoint A B)
    (htb : Disjoint T B)
    (hs : DSep G A T B ∨
      (¬ (∃ i ∈ T, i ∈ ancestors G B)) ∧ DSep (bar G T) A T B) :
    pr M ∅ A B = pr M T A B := by
  have hs' : DSep (bar G (T \ ancestors G B)) A T B := by
    rcases hs with hs | ⟨hn, hs⟩
    · apply dsep_of_subgraph _ hs
      intro i
      by_cases hi : i ∈ T \ ancestors G B <;> simp [bar, hi]
    · have hd : Disjoint T (ancestors G B) :=
        disjoint_left.mpr fun i hi him => hn ⟨i, hi, him⟩
      rwa [sdiff_eq_self_of_disjoint hd]
  funext x
  have e := dc.rule3 G hG M ∅ A T B x x (fun _ _ => rfl)
    (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _)
    hat hab htb (by simpa only [bar_empty, empty_union])
  rw [empty_union] at e
  exact e.symm

private theorem base_value
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hc :
      (DSep (under G T) Y T ∅ ∧ (DSep G A T B ∨ DSep G Y A (B ∪ T))) ∨
      (DSep (under G T) Y T (A ∪ B) ∧
        (DSep G A T B ∨
          (¬ (∃ i ∈ T, i ∈ ancestors G B)) ∧ DSep (bar G T) A T B) ∧
        (DSep (under G T) B T ∅ ∨ DSep (bar G T) Y B T)))
    (x : ∀ j, V j) :
    value M T Y A B x = pr M T Y ∅ x := by
  rcases hc with ⟨hy, h⟩ | ⟨hy, ha, hb⟩
  · -- Exchange the action on Y first, then average observationally.
    have he := exchange M dc hG hty.symm (disjoint_empty_right _)
      (disjoint_empty_right _) hy
    rw [union_empty] at he
    have h1 : pr M ∅ A B = pr M ∅ A (B ∪ T) ∨
        pr M ∅ Y (A ∪ (B ∪ T)) = pr M ∅ Y (B ∪ T) := by
      rcases h with ha | hya'
      · left
        rw [union_comm B T]
        exact (ignore_obs M dc hG hta.symm hab htb ha).symm
      · exact Or.inr (ignore_obs M dc hG hya
          (disjoint_union_right.mpr ⟨hyb, hty.symm⟩)
          (disjoint_union_right.mpr ⟨hab, hta.symm⟩) hya')
    have h2 : pr M ∅ Y (T ∪ (A ∪ B)) = pr M ∅ Y (A ∪ (B ∪ T)) := by
      rw [union_left_comm T, union_comm T B]
    rw [collapse_A M hab hta.symm hya.symm (disjoint_empty_right _)
      (disjoint_union_right.mpr ⟨hab, hta.symm⟩) h2 h1 x, ← he]
    exact average M (disjoint_empty_right _) hyb.symm htb.symm htb.symm (Or.inl rfl) x
  · -- Keep the action while summing over A. For B either exchange the
    -- action in its law or use independence of Y and B after intervention.
    have he := exchange M dc hG hty.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
      (disjoint_union_right.mpr ⟨hta, htb⟩) hy
    have ha' := remove_action M dc hG hta.symm hab htb ha
    rw [collapse_A M hab hta.symm hya.symm hta.symm hab he (Or.inl ha') x]
    have h2 : pr M ∅ B T = pr M T B ∅ ∨ pr M T Y (B ∪ ∅) = pr M T Y ∅ := by
      rcases hb with hb | hb
      · left
        simpa only [union_empty] using exchange M dc hG htb.symm
          (disjoint_empty_right _) (disjoint_empty_right _) hb
      · right
        funext z
        exact dc.rule1 G hG M T Y B ∅ z z (fun _ _ => rfl) hty htb
          (disjoint_empty_right _) hyb (disjoint_empty_right _) (disjoint_empty_right _)
          (by simpa only [union_empty])
    simpa only [union_empty] using
      average M htb.symm hyb.symm (disjoint_empty_right _) htb.symm h2 x

omit dc hG

-- A removal factors the original weight into the smaller weight and
-- one conditional law for the removed block Z.
private theorem reduce_weight {A' B' : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y)
    (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hs : A' ∪ B' = Z ∪ (A ∪ B)) (hzk : Disjoint Z K)
    (hw : ∀ u, weight M T A' B' u = weight M T A B u * pr M ∅ Z K u)
    (h : pr M ∅ Z K = pr M ∅ Z (T ∪ (A ∪ B)) ∨
      pr M ∅ Y (Z ∪ (T ∪ (A ∪ B))) = pr M ∅ Y (T ∪ (A ∪ B)))
    (x : ∀ j, V j) :
    value M T Y A' B' x = value M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza, hzb⟩
  unfold value
  rw [hs, union_left_comm T Z]
  refine reduce_sum M hzab (disjoint_empty_right _) hzy
    (disjoint_union_right.mpr ⟨hzt, hzab⟩) hzk h x _ (weight M T A B) ?_ ?_
  · exact weight_fixed M hzt hzab hzb
  · intro u
    rw [hw, mul_assoc]

private theorem extend_A (T Z A B : Finset ι) (u : ∀ j, V j) :
    weight M T (Z ∪ A) B u = weight M T A B u * pr M ∅ Z (A ∪ B) u := by
  unfold weight
  rw [union_comm Z A, ← chain M ∅ A Z B, mul_right_comm]

private theorem extend_B_given_A (h : pr M ∅ A (Z ∪ B) = pr M ∅ A B)
    (T : Finset ι) (u : ∀ j, V j) :
    weight M T A (Z ∪ B) u = weight M T A B u * pr M ∅ Z (T ∪ B) u := by
  unfold weight
  rw [h, union_comm Z B, ← chain M ∅ B Z T, union_comm T B, mul_assoc]

private theorem extend_B_given_T (h : pr M ∅ Z (T ∪ B) = pr M ∅ Z B)
    (A : Finset ι) (u : ∀ j, V j) :
    weight M T A (Z ∪ B) u = weight M T A B u * pr M ∅ Z (A ∪ B) u := by
  have hb : pr M ∅ (Z ∪ B) T u = pr M ∅ B T u * pr M ∅ Z B u := by
    rw [union_comm Z B, ← chain M ∅ B Z T, union_comm B T, h]
  unfold weight
  rw [hb, mul_comm (pr M ∅ B T u), ← mul_assoc,
    mul_comm (pr M ∅ A (Z ∪ B) u), chain, union_comm Z A,
    ← chain M ∅ A Z B, mul_right_comm]

include dc hG

private theorem drop_A (hta : Disjoint T A) (htb : Disjoint T B)
    (hy : Disjoint Y (T ∪ (A ∪ B))) (hzt : Disjoint Z T)
    (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hd : DSep G T Z (A ∪ B) ∨ DSep G Y Z (T ∪ (A ∪ B)))
    (x : ∀ j, V j) :
    value M T Y (Z ∪ A) B x = value M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza, hzb⟩
  refine reduce_weight M hzt hzy hza hzb (union_assoc Z A B) hzab
    (extend_A M T Z A B) ?_ x
  rcases hd with ht | hy'
  · exact Or.inl (ignore_obs M dc hG hzt hzab
      (disjoint_union_right.mpr ⟨hta, htb⟩) ht.symm).symm
  · exact Or.inr (ignore_obs M dc hG hzy.symm hy
      (disjoint_union_right.mpr ⟨hzt, hzab⟩) hy')

private theorem drop_B (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A)
    (hzb : Disjoint Z B)
    (hd : (DSep G A Z B ∧ DSep G A Z (T ∪ B)) ∨
      (DSep G A Z B ∧ DSep G Y Z (T ∪ (A ∪ B))) ∨
      (DSep G T Z (A ∪ B) ∧ DSep G T Z B) ∨
      (DSep G T Z B ∧ DSep G Y Z (T ∪ (A ∪ B))))
    (x : ∀ j, V j) :
    value M T Y A (Z ∪ B) x = value M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza, hzb⟩
  have hztb := disjoint_union_right.mpr ⟨hzt, hzb⟩
  have e := union_left_comm A Z B
  have ignoreY := ignore_obs M dc hG hzy.symm hy
    (disjoint_union_right.mpr ⟨hzt, hzab⟩)
  have factorA (ha : DSep G A Z B) :=
    extend_B_given_A M (ignore_obs M dc hG hza.symm hab hzb ha) T
  have factorT (ht : DSep G T Z B) :=
    extend_B_given_T M (ignore_obs M dc hG hzt hzb htb ht.symm) A
  rcases hd with ⟨ha, ha'⟩ | ⟨ha, hy'⟩ | ⟨ht', ht⟩ | ⟨ht, hy'⟩
  · refine reduce_weight M hzt hzy hza hzb e hztb (factorA ha) (Or.inl ?_) x
    rw [union_left_comm T A B]
    exact (ignore_obs M dc hG hza hztb
      (disjoint_union_right.mpr ⟨hta.symm, hab⟩) ha'.symm).symm
  · exact reduce_weight M hzt hzy hza hzb e hztb (factorA ha) (Or.inr (ignoreY hy')) x
  · refine reduce_weight M hzt hzy hza hzb e hzab (factorT ht) (Or.inl ?_) x
    exact (ignore_obs M dc hG hzt hzab
      (disjoint_union_right.mpr ⟨hta, htb⟩) ht'.symm).symm
  · exact reduce_weight M hzt hzy hza hzb e hzab (factorT ht) (Or.inr (ignoreY hy')) x

omit dc hG

end

section Bindings

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem roles_cons {k : ℕ} (U : Fin k → Finset (Fin n)) (i : Fin k)
    (l : List (Fin k)) : roleUnion U (i :: l) = U i ∪ roleUnion U l := by
  simp only [roleUnion, List.toFinset_cons, biUnion_insert]

private theorem roles_nil {k : ℕ} (U : Fin k → Finset (Fin n)) :
    roleUnion U [] = ∅ := by simp [roleUnion]

private theorem base_case (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hr : Binding R t y)
    (hc : C.HoldsSets G R) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  rw [eval_value, M.effect_eq_cond hG]
  change _ = pr M {t} {y} ∅ x
  rw [← hr.treatment, ← hr.outcome]
  refine base_value M dc hG (hr.disjoint 0 1 (by decide))
    (hr.disjoint 0 2 (by decide)) (hr.disjoint 0 3 (by decide))
    (hr.disjoint 1 2 (by decide)) (hr.disjoint 1 3 (by decide))
    (hr.disjoint 2 3 (by decide)) ?_ x
  simp only [C, Crit.HoldsSets, Mut.graphSets, roles_cons, roles_nil,
    union_empty, bar_empty, under_empty] at hc
  rcases hc with ⟨hy, ha⟩ | ⟨hy, ha⟩ | ⟨hy, ha, hb⟩ | ⟨hy, ha, hb⟩
  · exact Or.inl ⟨hy, Or.inl ha⟩
  · exact Or.inl ⟨hy, Or.inr ha⟩
  · exact Or.inr ⟨hy, ha, Or.inl hb⟩
  · exact Or.inr ⟨hy, ha, Or.inr hb⟩

private theorem binding_remove (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases hj : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne hj]
  constructor
  · have h0 : ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ := by decide
    rw [remove, Function.update_of_ne (h0 i), hr.treatment]
  · have h1 : ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ := by decide
    rw [remove, Function.update_of_ne (h1 i), hr.outcome]
  · exact fun j k hjk => (hr.disjoint j k hjk).mono (sub j) (sub k)

end Bindings

section RootSeparation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G J : Graph ι} {Y Z W K : Finset ι}

-- Closure lemmas from IdTheory.SetTools.
private theorem iterate_finset_fixed (f : Finset ι → Finset ι)
    (hf : ∀ U, U ⊆ f U) (U : Finset ι) :
    f (f^[Fintype.card ι] U) = f^[Fintype.card ι] U := by
  let S (k : ℕ) := f^[k] U
  have hstep (k : ℕ) : S (k + 1) = f (S k) := Function.iterate_succ_apply' f k U
  have hconstant {k : ℕ} (he : f (S k) = S k) (j : ℕ) : S (k + j) = S k := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.add_succ, hstep, ih, he]
  change f (S (Fintype.card ι)) = S (Fintype.card ι)
  by_contra hne
  have hlt (k : ℕ) (hk : k ≤ Fintype.card ι) : (S k).card < (S (k + 1)).card := by
    rw [hstep]
    apply card_lt_card
    refine ssubset_of_subset_of_ne (hf _) ?_
    intro he
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
    exact hne (by rw [hj, hconstant he.symm]; exact he.symm)
  have hlower (k : ℕ) (hk : k ≤ Fintype.card ι + 1) : k ≤ (S k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h₁ := ih (by omega)
      have h₂ := hlt k (by omega)
      omega
  exact (Nat.not_succ_le_self _) ((hlower _ le_rfl).trans (card_le_univ _))

omit [Fintype ι] [DecidableEq ι] in
private theorem subset_iterate_finset (f : Finset ι → Finset ι)
    (hf : ∀ U, U ⊆ f U) (U : Finset ι) (n : ℕ) :
    U ⊆ f^[n] U := by
  induction n with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

private theorem paClosed (G : Graph ι) (S : Finset ι)
    {i : ι} (hi : i ∈ ancestors G S) : G i ⊆ ancestors G S := by
  intro j hj
  have h : addParents G (ancestors G S) = ancestors G S :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  rw [← h]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem ancSelf (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  subset_iterate_finset (addParents G) (fun _ => subset_union_left) _ _

-- The component of Y avoids Z as well as the conditioning set K.
private theorem component (hy : Disjoint Y K) (hs : DSep J Y Z K) :
    ∃ R : Finset ι, Y ⊆ R ∧ Disjoint R (K ∪ Z) ∧
      ∀ i ∈ R, ∀ j, j ∉ K →
        moralAdj J (ancestors J (Y ∪ Z ∪ K)) i j → j ∈ R := by
  let L := ancestors J (Y ∪ Z ∪ K)
  let U := (addNeighbours J L K)^[Fintype.card ι] (Y \ K)
  have hu : Y \ K ⊆ U :=
    subset_iterate_finset (addNeighbours J L K) (fun _ => subset_union_left) _ _
  have hd : Disjoint U (Z \ K) := hs.1
  have fixed : addNeighbours J L K U = U :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  refine ⟨U \ K, ?_, ?_, ?_⟩
  · intro i hi
    have hn := disjoint_left.mp hy hi
    exact mem_sdiff.mpr ⟨hu (mem_sdiff.mpr ⟨hi,hn⟩),hn⟩
  · apply disjoint_left.mpr
    intro i hi h
    obtain ⟨hiu,hik⟩ := mem_sdiff.mp hi
    exact disjoint_left.mp hd hiu (mem_sdiff.mpr ⟨(mem_union.mp h).resolve_left hik,hik⟩)
  · intro i hi j hj e
    refine mem_sdiff.mpr ⟨?_,hj⟩
    rw [← fixed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj,i,(mem_sdiff.mp hi).1,e⟩)

-- When edges into T have been cut, adding T to an ancestral set
-- requires no further parents.
private theorem anc_bar_bound {S L T : Finset ι}
    (hs : S ⊆ L ∪ T) (hl : ∀ i ∈ L, bar G T i ⊆ L) :
    ancestors (bar G T) S ⊆ L ∪ T := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with h | ⟨i,hi,hji⟩
    · exact ih h
    rcases mem_union.mp (ih hi) with h | h
    · exact mem_union_left _ (hl i h hji)
    · simp [bar, h] at hji

private theorem reachable_subset {S U L W : Finset ι} (hs : S ⊆ U)
    (step : ∀ i ∈ U, ∀ j, j ∉ W → moralAdj G L i j → j ∈ U) :
    (addNeighbours G L W)^[Fintype.card ι] S ⊆ U := by
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with h | ⟨hj,i,hi,e⟩
    · exact ih h
    · exact step i (ih hi) j hj e

-- For Rule 1 the intervention variables must also be conditioned on.
-- They are roots, so they cannot create new edges between other
-- vertices in the moral graph.
private theorem condition_roots {T : Finset ι}
    (hy : Disjoint Y W) (hs : DSep (bar G T) Y Z W) :
    DSepDir (bar G T) Y Z (T ∪ W) := by
  let J := bar G T
  let L := ancestors J (Y ∪ Z ∪ W)
  have sub : ancestors J (Y ∪ Z ∪ (T ∪ W)) ⊆ L ∪ T := by
    refine anc_bar_bound ?_ (fun _ => paClosed J _)
    have h : Y ∪ Z ∪ W ⊆ L := ancSelf _ _
    rw [union_comm T W, ← union_assoc]
    exact union_subset_union h Subset.rfl
  obtain ⟨R,hr,hd,step⟩ := component hy hs
  have hR : Y \ (T ∪ W) ⊆ R \ T := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨hr hi, fun h => hn (mem_union_left _ h)⟩
  refine disjoint_of_subset_left (reachable_subset hR ?_) ?_
  · intro i hi j hj e
    obtain ⟨ir,it⟩ := mem_sdiff.mp hi
    simp only [mem_union,not_or] at hj
    refine mem_sdiff.mpr ⟨step i ir j hj.2 ?_,hj.1⟩
    refine ⟨(mem_union.mp (sub e.1)).resolve_right it,
      (mem_union.mp (sub e.2.1)).resolve_right hj.1, ?_⟩
    rcases e.2.2 with h | h | ⟨c,hc,hic,hjc⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · rcases mem_union.mp (sub hc) with h | h
      · exact Or.inr (Or.inr ⟨c,h,hic,hjc⟩)
      · simp [bar,h] at hic
  · exact hd.mono sdiff_subset (sdiff_subset.trans subset_union_right)

-- If L contains all ancestors of Z and W and is disjoint from T,
-- the roots in T are isolated in the relevant moral graph.
private theorem isolated_roots {T L : Finset ι}
    (hz : Z ⊆ L) (hw : W ⊆ L) (hl : ∀ i ∈ L, G i ⊆ L)
    (hd : Disjoint L T) : DSep (bar G T) Z T W := by
  let J := bar G T
  let U := ancestors J (Z ∪ T ∪ W)
  have sub : U ⊆ L ∪ T := by
    refine anc_bar_bound (union_subset (union_subset_union hz Subset.rfl)
      (hw.trans subset_union_left)) ?_
    intro i hi
    simpa only [bar, ite_eq_right (disjoint_left.mp hd hi)] using hl i hi
  have edge (i j) (hi : i ∈ U) (hj : j ∈ J i) : i ∈ L ∧ j ∈ L := by
    have hn : i ∉ T := by
      intro h
      simp [J, bar, h] at hj
    have hi' := (mem_union.mp (sub hi)).resolve_right hn
    exact ⟨hi', hl i hi' (by simpa only [J,bar,ite_eq_right hn] using hj)⟩
  have adj (i j) (e : moralAdj J U i j) : i ∈ L ∧ j ∈ L := by
    rcases e with ⟨hi,hj,h | h | ⟨c,hc,hic,hjc⟩⟩
    · exact edge i j hi h
    · exact (edge j i hj h).symm
    · exact ⟨(edge c i hc hic).2, (edge c j hc hjc).2⟩
  constructor
  · exact hd.mono (reachable_subset (sdiff_subset.trans hz)
      (fun i _ j _ e => (adj i j e).2)) sdiff_subset
  · unfold DSepDir
    rw [union_comm T Z]
    exact hd.symm.mono (reachable_subset sdiff_subset
      (fun i hi j _ e => (disjoint_right.mp hd hi (adj i j e).1).elim)) (sdiff_subset.trans hz)

end RootSeparation

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {T Y Z W A B K : Finset ι} (M : Model G V)

-- The outcome kernel after W_1 has been used.
private def inner (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M T A B z * pr M T Y (A ∪ B) z

private theorem reduce_inner {A' B' : Finset ι}
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y)
    (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hs : A' ∪ B' = Z ∪ (A ∪ B)) (hzk : Disjoint Z K)
    (hw : ∀ u, weight M T A' B' u = weight M T A B u * pr M ∅ Z K u)
    (h : pr M ∅ Z K = pr M T Z (A ∪ B) ∨
      pr M T Y (Z ∪ (A ∪ B)) = pr M T Y (A ∪ B))
    (x : ∀ j, V j) : inner M T Y A' B' x = inner M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza, hzb⟩
  unfold inner
  rw [hs]
  refine reduce_sum M hzab hzt hzy hzab hzk h x _ (weight M T A B) ?_ ?_
  · exact weight_fixed M hzt hzab hzb
  · intro u
    rw [hw, mul_assoc]

variable (hG : Acyclic G) (dc : DoCalculus ι V)
include hG dc

private theorem ignore_do (hty : Disjoint T Y) (htz : Disjoint T Z)
    (htw : Disjoint T W) (hyz : Disjoint Y Z)
    (hyw : Disjoint Y W) (hzw : Disjoint Z W) (hs : DSep (bar G T) Y Z W) :
    pr M T Y (Z ∪ W) = pr M T Y W := by
  funext x
  exact dc.rule1 G hG M T Y Z W x x (fun _ _ => rfl) hty htz htw hyz hyw hzw
    ⟨condition_roots hyw hs, condition_roots hzw hs.symm⟩

private theorem unaffected (hzab : Disjoint Z (A ∪ B))
    (ha : ¬ ∃ i ∈ T, i ∈ ancestors G A)
    (hb : ¬ ∃ i ∈ T, i ∈ ancestors G B)
    (hz : ¬ ∃ i ∈ T, i ∈ ancestors G Z) :
    pr M ∅ Z (A ∪ B) = pr M T Z (A ∪ B) := by
  let L := ancestors G Z ∪ (ancestors G A ∪ ancestors G B)
  have hl : ∀ i ∈ L, G i ⊆ L := by
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact (paClosed G Z h).trans subset_union_left
    rcases mem_union.mp h with h | h
    · exact (paClosed G A h).trans (subset_union_left.trans subset_union_right)
    · exact (paClosed G B h).trans (subset_union_right.trans subset_union_right)
  have hd : Disjoint L T := by
    apply disjoint_left.mpr
    intro i hi hit
    rcases mem_union.mp hi with h | h
    · exact hz ⟨i,hit,h⟩
    rcases mem_union.mp h with h | h
    · exact ha ⟨i,hit,h⟩
    · exact hb ⟨i,hit,h⟩
  have ab : A ∪ B ⊆ L := (union_subset_union (ancSelf _ _) (ancSelf _ _)).trans subset_union_right
  have zl : Z ⊆ L := (ancSelf _ _).trans subset_union_left
  have hw : ancestors G (A ∪ B) ⊆ L := by
    simpa only [bar_empty, union_empty] using
      (anc_bar_bound (G := G) (T := ∅) (ab.trans subset_union_left)
        (by simpa only [bar_empty] using hl))
  refine remove_action M dc hG (disjoint_of_subset_left zl hd) hzab
    (disjoint_of_subset_right ab hd.symm) (Or.inr ⟨?_, isolated_roots zl ab hl hd⟩)
  rintro ⟨i,hi,hi'⟩
  exact disjoint_right.mp hd hi (hw hi')

private theorem inner_A (hta : Disjoint T A) (htb : Disjoint T B)
    (hy : Disjoint Y (T ∪ (A ∪ B))) (hzt : Disjoint Z T)
    (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hd : ((¬ ∃ i ∈ T, i ∈ ancestors G A) ∧ (¬ ∃ i ∈ T, i ∈ ancestors G B) ∧
        (¬ ∃ i ∈ T, i ∈ ancestors G Z)) ∨
       DSep G Z T (A ∪ B) ∨ DSep (bar G T) Z Y (A ∪ B))
    (x : ∀ j, V j) : inner M T Y (Z ∪ A) B x = inner M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza,hzb⟩
  refine reduce_inner M hzt hzy hza hzb (union_assoc Z A B) hzab (extend_A M T Z A B) ?_ x
  rcases hd with ⟨ha,hb,hz⟩ | h | h
  · exact Or.inl (unaffected M hG dc hzab ha hb hz)
  · exact Or.inl (remove_action M dc hG hzt hzab (disjoint_union_right.mpr ⟨hta,htb⟩) (Or.inl h))
  · obtain ⟨hyt,hyab⟩ := disjoint_union_right.mp hy
    exact Or.inr (ignore_do M hG dc hyt.symm hzt.symm
      (disjoint_union_right.mpr ⟨hta,htb⟩) hzy.symm hyab hzab h.symm)

private theorem inner_B (hta : Disjoint T A) (htb : Disjoint T B)
    (hab : Disjoint A B) (hy : Disjoint Y (T ∪ (A ∪ B)))
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (hd : (DSep G A Z B ∧ DSep (bar G T) A Z B ∧ DSep (under G T) Z T B) ∨
      (DSep (bar G T) Z Y (A ∪ B) ∧ (DSep G A Z B ∨ DSep G T Z B)))
    (x : ∀ j, V j) : inner M T Y A (Z ∪ B) x = inner M T Y A B x := by
  have hzab := disjoint_union_right.mpr ⟨hza,hzb⟩
  have hztb := disjoint_union_right.mpr ⟨hzt,hzb⟩
  have e := union_left_comm A Z B
  have factorA (ha : DSep G A Z B) :=
    extend_B_given_A M (ignore_obs M dc hG hza.symm hab hzb ha) T
  -- The first branch matches the conditional law of Z under do(T).
  -- In the second branch Y ignores Z, and either independence gives
  -- a normalized conditional for Z times the remaining weight.
  rcases hd with ⟨ha,ha',ht⟩ | ⟨hy',guarded⟩
  · have h₁ := exchange M dc hG hzt hzb htb ht
    have h₂ := ignore_do M hG dc hzt.symm hta htb hza hzb hab ha'.symm
    exact reduce_inner M hzt hzy hza hzb e hztb (factorA ha) (Or.inl (h₁.trans h₂.symm)) x
  · obtain ⟨hyt,hyab⟩ := disjoint_union_right.mp hy
    have h₁ := ignore_do M hG dc hyt.symm hzt.symm
      (disjoint_union_right.mpr ⟨hta,htb⟩) hzy.symm hyab hzab hy'.symm
    rcases guarded with ha | ht
    · exact reduce_inner M hzt hzy hza hzb e hztb (factorA ha) (Or.inr h₁) x
    · have factorT := extend_B_given_T M (ignore_obs M dc hG hzt hzb htb ht.symm) A
      exact reduce_inner M hzt hzy hza hzb e hzab factorT (Or.inr h₁) x

omit hG dc

private theorem empty_inner (T Y : Finset ι) (x : ∀ j, V j) :
    inner M T Y ∅ ∅ x = pr M T Y ∅ x := by
  have h (K : Finset ι) : pr M ∅ ∅ K x = 1 := by
    simpa only [off_empty,sum_singleton] using normalized M (disjoint_empty_left K) x
  simp only [inner,weight,empty_union,off_empty,sum_singleton,h,one_mul]

end

section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

-- The two pruning inductions use the same binding after isolating v.
-- The first implication handles the original formula. The second
-- handles its value after exchanging observation for intervention.
private theorem removal (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    ((D i).HoldsSets G (isolateRole R i v) →
      (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x) ∧
    ((D_1 i).HoldsSets G (isolateRole R i v) →
      inner M {t} {y} (R 2) (R 3) x =
        inner M {t} {y} (remove R i v 2) (remove R i v 3) x) := by
  let S := remove R i v
  have hS : Binding S t y := binding_remove hr i v
  have same (j : Fin 4) (hj : j ≠ i.succ.succ) : R j = S j :=
    (Function.update_of_ne hj _ R).symm
  have rebuild : R i.succ.succ = {v} ∪ S i.succ.succ := by
    unfold S remove
    rw [Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  have dz (j : Fin 4) : Disjoint ({v} : Finset (Fin n)) (S j) := by
    by_cases hj : j = i.succ.succ
    · subst j
      unfold S remove
      rw [Function.update_self]
      exact disjoint_sdiff
    · rw [← same j hj]
      exact disjoint_of_subset_left (singleton_subset_iff.mpr hv)
        (hr.disjoint _ _ (Ne.symm hj))
  have hy : Disjoint (S 1) (S 0 ∪ (S 2 ∪ S 3)) :=
    disjoint_union_right.mpr ⟨hS.disjoint _ _ (by decide), disjoint_union_right.mpr
      ⟨hS.disjoint _ _ (by decide), hS.disjoint _ _ (by decide)⟩⟩
  have hta := hS.disjoint 0 2 (by decide)
  have htb := hS.disjoint 0 3 (by decide)
  have hab := hS.disjoint 2 3 (by decide)
  have init (j : Fin 4) : isolateRole R i v j.castSucc = S j :=
    Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) {v} S j
  have e0 : isolateRole R i v 0 = S 0 := init 0
  have e1 : isolateRole R i v 1 = S 1 := init 1
  have e2 : isolateRole R i v 2 = S 2 := init 2
  have e3 : isolateRole R i v 3 = S 3 := init 3
  have e4 : isolateRole R i v 4 = {v} :=
    Fin.snoc_last (α := fun _ => Finset (Fin n)) {v} S
  rw [eval_value, eval_value, hr.treatment, hr.outcome, ← hS.treatment, ← hS.outcome]
  have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hi i with rfl | rfl
  · have ha : R 2 = {v} ∪ S 2 := rebuild
    rw [ha, same 3 (by decide)]
    constructor <;> intro hd <;>
      simp only [D, D_1, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
        roles_cons, roles_nil, union_empty, bar_empty, under_empty, e0, e1, e2, e3, e4] at hd
    exact drop_A M dc hG hta htb hy (dz 0) (dz 1) (dz 2) (dz 3) hd x
    exact inner_A M hG dc hta htb hy (dz 0) (dz 1) (dz 2) (dz 3) hd x
  · have hb : R 3 = {v} ∪ S 3 := rebuild
    rw [same 2 (by decide), hb]
    constructor <;> intro hd <;>
      simp only [D, D_1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
        roles_cons, roles_nil, union_empty, bar_empty, under_empty, e0, e1, e2, e3, e4] at hd
    exact drop_B M dc hG hta htb hab hy (dz 0) (dz 1) (dz 2) (dz 3) hd x
    exact inner_B M hG dc hta htb hab hy (dz 0) (dz 1) (dz 2) (dz 3) hd x

private theorem inner_effect (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hr : Binding R t y)
    (hp : Crit.Pruned C_1 D_1 G R) :
    inner M {t} {y} (R 2) (R 3) x = M.effect t y x := by
  induction hp with
  | base R h =>
    simp only [C_1,Crit.HoldsSets,Mut.graphSets,roles_nil,bar_empty,under_empty] at h
    have empty (U : Finset (Fin n)) (hu : ¬ ∃ i ∈ U, i ∈ ancestors G U) : U = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun i hi => hu ⟨i,hi,ancSelf G U hi⟩
    rw [empty _ h.1, empty _ h.2, empty_inner, M.effect_eq_cond hG]
    rfl
  | step R i v hv hd _ ih =>
    exact ((removal dc hG M x hr i v hv).2 hd).trans (ih (binding_remove hr i v))

private theorem via_effect (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (M : Model G V) (x : ∀ j, V j) (hr : Binding R t y)
    (h : GraphCond.viaWhole W_1 ![[0],[1],[2],[3]] (C_1.pruned D_1) n G R) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  obtain ⟨hw,hp⟩ := h
  have same : regroup ![[0],[1],[2],[3]] R = R := by
    funext i
    have cases4 : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases4 i with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [same] at hp
  simp only [W_1,Crit.HoldsSets,Mut.graphSets,roles_cons,roles_nil,union_empty,bar_empty] at hw
  have e := exchange M dc hG (hr.disjoint 1 0 (by decide))
    (disjoint_union_right.mpr ⟨hr.disjoint 1 2 (by decide),hr.disjoint 1 3 (by decide)⟩)
    (disjoint_union_right.mpr ⟨hr.disjoint 0 2 (by decide),hr.disjoint 0 3 (by decide)⟩) hw.symm
  rw [eval_value]
  unfold value
  rw [e,hr.treatment,hr.outcome]
  exact inner_effect dc hG M x hr hp

end

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  unfold H at hc
  induction hc with
  | base R h =>
    rcases h with h | h
    · exact base_case (dc n card) hG M x hr h
    · exact via_effect (dc n card) hG M x hr h
  | step R i v hv hd _ ih =>
    exact ((removal (dc n card) hG M x hr i v hv).1 hd).trans (ih (binding_remove hr i v))

end IdTheory.Discovered.Shape02

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape02.F IdTheory.Discovered.Shape02.H :=
  IdTheory.Discovered.Shape02.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape02.F IdTheory.Discovered.Shape02.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape02.sufficient

#print axioms IdTheory.Discovered.Shape02.sufficient
