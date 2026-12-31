import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape32

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: false. -/
def C : Crit 4 := .ff

/-- When a variable `C` may be removed, from A: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); from B: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the ratio with P(t, y | c, b, do(a)) in the place of P(t, y | a, c, b): ({A} ⊥ {T, Y} | {B, C} in G[under A]). -/
def W_1 : Crit 5 := (.dsep ⟨[], [2]⟩ [2] [0, 1] [3, 4])

/-- Its criterion: false. -/
def C_1 : Crit 5 := .ff

/-- Its removals: false; false; (({T, Y} ⊥ {D} | {A, B, C} in G[bar A]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ({D} ⊥ {B} | {A, C, E} in G[bar A,E])))). -/
def D_1 : Fin 3 → GraphCond 6 := ![(Crit.sets (.ff : Crit 6)),
  (Crit.sets (.ff : Crit 6)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2], []⟩ [0, 1] [5] [2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.dsep ⟨[2, 6], []⟩ [5] [3] [2, 4, 6]))))]

/-- A step to P(y | c, b, do(a, t)) averaged over P(a, c) P(b): (({T} ⊥ {Y} | {A, B, C, D} in G[bar A; under T]) ∧ ({T} ⊥ {C} | {A, B, D} in G[bar A]) ∧ ({Y} ⊥ {D} | {A, B, C, T} in G[bar A,T]) ∧ ({C} ⊥ {D} | {} in G)). -/
def W_1_1 : Crit 6 := (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2, 3, 4, 5]) (.and (.dsep ⟨[2], []⟩ [0] [4] [2, 3, 5]) (.and (.dsep ⟨[2, 0], []⟩ [1] [5] [2, 3, 4, 0]) (.dsep ⟨[], []⟩ [4] [5] []))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G)). -/
def C_1_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.not (.anc ⟨[], []⟩ 4 4))))

/-- Its removals: (((¬(D ∈ An(B) in G) ∧ ¬(D ∈ An(C) in G)) ∧ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T,D])) ∨ ({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T])); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (({D} ⊥ {A} | {B} in G[under A]) ∧ ((¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, B} in G[bar A])) ∧ ({D} ⊥ {C} | {A, B, T} in G[bar A,T]))); (({Y} ⊥ {D} | {T, A, B, C} in G[bar A,T]) ∨ (for some part E of A: ((({D} ⊥ {E} | {C} in G) ∧ ¬(A ∈ An(C) in G) ∧ ({D} ⊥ {A} | {C} in G[bar A])) ∧ ((¬(T ∈ An(C) in G) ∧ ¬(T ∈ An(D) in G)) ∨ ({D} ⊥ {T} | {A, C, E} in G[bar A,E])) ∧ ({D} ⊥ {B} | {A, C, E, T} in G[bar A,E,T])))). -/
def D_1_1 : Fin 3 → GraphCond 6 := ![(GraphCond.or (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 5 3)) (.not (.anc ⟨[], []⟩ 5 4))) (.dsep ⟨[2, 0, 5], []⟩ [1] [5] [0, 2, 3, 4])) : Crit 6))
    (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (Crit.sets ((.and (.dsep ⟨[], [2]⟩ [5] [2] [3]) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2], []⟩ [5] [0] [2, 3])) (.dsep ⟨[2, 0], []⟩ [5] [4] [2, 3, 0]))) : Crit 6))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 0], []⟩ [1] [5] [0, 2, 3, 4]) : Crit 6))
    (GraphCond.somePart 0 (.and (.and (.dsep ⟨[], []⟩ [5] [6] [4]) (.and (.not (.anc ⟨[], []⟩ 2 4)) (.dsep ⟨[2], []⟩ [5] [2] [4]))) (.and (.or (.and (.not (.anc ⟨[], []⟩ 0 4)) (.not (.anc ⟨[], []⟩ 0 5))) (.dsep ⟨[2, 6], []⟩ [5] [0] [2, 4, 6])) (.dsep ⟨[2, 6, 0], []⟩ [5] [3] [2, 4, 6, 0])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 5 := GraphCond.PrunedBy
  (GraphCond.or C_1.sets
    (GraphCond.via 2 W_1_1 ![[0], [1], [2], [3], [4]] (GraphCond.PrunedBy C_1_1.sets D_1_1))) D_1

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.via 0 W_1 ![[0], [1], [2], [4], [3]] H_1)) D
-- Global Markov property, from IdTheory.SetNecessity
namespace Laws
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem iterate_finset_fixed (f : Finset ι → Finset ι)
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
theorem subset_iterate_finset (f : Finset ι → Finset ι)
    (hf : ∀ U, U ⊆ f U) (U : Finset ι) (n : ℕ) :
    U ⊆ f^[n] U := by
  induction n with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

end

-- Additional set-level necessity arguments.
noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem ancestors_seed_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (J : Graph ι) {S Z : Finset ι} (h : S ⊆ Z) :
    ancestors J S ⊆ ancestors J Z := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (ih hi)
    · obtain ⟨c,hc,he⟩ := (mem_filter.mp hi).2
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,c,ih hc,he⟩)

theorem sep_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J : Graph ι} {X Y Z X' Y' : Finset ι} (h : DSep J X Y Z)
    (hx : X' ⊆ X) (hy : Y' ⊆ Y) : DSep J X' Y' Z := by
  have dir {U V U' V' : Finset ι} (hd : DSepDir J U V Z)
      (hu : U' ⊆ U) (hv : V' ⊆ V) : DSepDir J U' V' Z := by
    have ha : ancestors J (U' ∪ V' ∪ Z) ⊆ ancestors J (U ∪ V ∪ Z) :=
      ancestors_seed_mono J (union_subset_union (union_subset_union hu hv) Subset.rfl)
    have hm {i j} (he : moralAdj J (ancestors J (U' ∪ V' ∪ Z)) i j) :
        moralAdj J (ancestors J (U ∪ V ∪ Z)) i j := by
      refine ⟨ha he.1,ha he.2.1,?_⟩
      rcases he.2.2 with e | e | ⟨c,hc,e⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨c,ha hc,e⟩)
    have reach (m : ℕ) :
        (addNeighbours J (ancestors J (U' ∪ V' ∪ Z)) Z)^[m] (U' \ Z) ⊆
        (addNeighbours J (ancestors J (U ∪ V ∪ Z)) Z)^[m] (U \ Z) := by
      induction m with
      | zero => exact sdiff_subset_sdiff hu Subset.rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        intro i hi
        rcases mem_union.mp hi with hi | hi
        · exact mem_union_left _ (ih hi)
        · obtain ⟨hz,j,hj,he⟩ := (mem_filter.mp hi).2
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hz,j,ih hj,hm he⟩)
    exact hd.mono (reach _) (sdiff_subset_sdiff hv Subset.rfl)
  exact ⟨dir h.1 hx hy,dir h.2 hy hx⟩

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem paClosed (G : Graph ι) (S : Finset ι)
    {i : ι} (hi : i ∈ ancestors G S) : G i ⊆ ancestors G S := by
  intro j hj
  have h : addParents G (ancestors G S) = ancestors G S :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  rw [← h]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

theorem ancSelf (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  subset_iterate_finset (addParents G) (fun _ => subset_union_left) _ _

theorem marginalAnc (hG : Acyclic G) (M : Model G V) {A : Finset ι}
    (hA : ∀ i ∈ A, G i ⊆ A) {S : Finset ι} (hs : S ⊆ A) (x : ∀ i, V i) :
    marg M.joint S x = ∑ z ∈ off (A \ S) x, ∏ i ∈ A, M.cpt i z (z i) := by
  obtain ⟨r, hr⟩ := hG
  have drop (U : Finset ι) (hu : A ⊆ U) :
      (∑ z ∈ off (U \ S) x, ∏ i ∈ U, M.cpt i z (z i)) =
      ∑ z ∈ off (A \ S) x, ∏ i ∈ A, M.cpt i z (z i) := by
    induction U using Finset.strongInduction with
    | H U ih =>
      by_cases he : U = A
      · rw [he]
      obtain ⟨i, hi, hi'⟩ := (ssubset_iff_of_subset hu).mp (ssubset_of_subset_of_ne hu (Ne.symm he))
      obtain ⟨m, hm, hmax⟩ := (U \ A).exists_max_image r ⟨i, mem_sdiff.mpr ⟨hi, hi'⟩⟩
      obtain ⟨hmU, hmA⟩ := mem_sdiff.mp hm
      have hchild (j) (hj : j ∈ U) : m ∉ G j := by
        intro h
        have hjA : j ∉ A := fun e => hmA (hA j e h)
        exact (not_lt_of_ge (hmax j (mem_sdiff.mpr ⟨hj,hjA⟩))) (hr j m h)
      have hsub : A ⊆ U.erase m := fun j hj =>
        mem_erase.mpr ⟨fun e => hmA (e ▸ hj), hu hj⟩
      have hmem : m ∈ U \ S := mem_sdiff.mpr ⟨hmU,fun h => hmA (hs h)⟩
      have her : (U \ S).erase m = U.erase m \ S := by
        ext; simp [and_assoc]
      rw [← ih _ (erase_ssubset hmU) hsub, ← insert_erase hmem,
        sum_off_insert (notMem_erase _ _), her]
      refine sum_congr rfl fun z _ => ?_
      calc
        _ = ∑ u : V m, M.cpt m z u * ∏ j ∈ U.erase m, M.cpt j z (z j) := by
          refine sum_congr rfl fun u _ => ?_
          have localEq (j) (hj : j ∈ U) : M.cpt j (Function.update z m u) = M.cpt j z :=
            M.local_ j _ _ fun k hk =>
              Function.update_of_ne (by rintro rfl; exact hchild j hj hk) _ _
          conv_lhs => arg 1; rw [← insert_erase hmU]
          rw [prod_insert (notMem_erase _ _), Function.update_self, localEq m hmU]
          congr 1
          exact prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (ne_of_mem_erase hj), localEq j (mem_of_mem_erase hj)]
        _ = _ := by rw [← sum_mul, M.norm, one_mul]
  rw [← drop univ (subset_univ A)]
  unfold marg Model.joint
  congr 1
  ext; simp [off]

theorem massPos (M : Model G V) (S : Finset ι) (x : ∀ i, V i) :
    marg M.joint S x ≠ 0 := by
  have h (z : ∀ i, V i) : 0 < M.joint z := prod_pos fun i _ => M.pos i z _
  exact (marg_pos (fun z => (h z).le) S (h x)).ne'

set_option maxHeartbeats 1000000 in
theorem markov (hG : Acyclic G) (M : Model G V) {X Y Z : Finset ι}
    (h : DSep G X Y Z) (x : ∀ i, V i) :
    cond M.joint X (Y ∪ Z) x = cond M.joint X Z x := by
  let A := ancestors G (X ∪ Y ∪ Z)
  let R := (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)
  have hR : X \ Z ⊆ R :=
    subset_iterate_finset (addNeighbours G A Z) (fun _ => subset_union_left) _ _
  have hd : Disjoint R (Y \ Z) := h.1
  have hcl : addNeighbours G A Z R = R :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  have hpa : ∀ i ∈ A, G i ⊆ A := fun _ => paClosed G _
  have hadj {i j : ι} (hi : i ∈ R) (hj : j ∉ Z) (e : moralAdj G A i j) : j ∈ R := by
    rw [← hcl]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, e⟩)
  let mix (u v : ∀ i, V i) := fun i => if i ∈ R then u i else v i
  let sw (p : (∀ i, V i) × (∀ i, V i)) := (mix p.1 p.2, mix p.2 p.1)
  have inv (p) : sw (sw p) = p := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ R <;> simp [sw, mix, hi]
  have he {S} {u : ∀ i, V i} (hu : u ∈ off (A \ S) x) (i) (hi : i ∉ A ∨ i ∈ S) :
      u i = x i := (mem_filter.mp hu).2 i (by simp only [mem_sdiff]; tauto)
  have hsub : X ∪ Y ∪ Z ⊆ A := ancSelf _ _
  unfold cond
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _), ← union_assoc,
    marginalAnc hG M hpa hsub, marginalAnc hG M hpa (show Z ⊆ A from subset_union_right.trans hsub),
    marginalAnc hG M hpa (show X ∪ Z ⊆ A from union_subset
      (subset_union_left.trans (subset_union_left.trans hsub)) (subset_union_right.trans hsub)),
    marginalAnc hG M hpa (show Y ∪ Z ⊆ A from union_subset
      (subset_union_right.trans (subset_union_left.trans hsub)) (subset_union_right.trans hsub)),
    sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product']
  refine sum_nbij' sw sw ?_ ?_ (fun p _ => inv p) (fun p _ => inv p) ?_
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    apply mem_product.mpr
    constructor <;> refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    · change mix u v i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hu; simp only [mem_union]; tauto
      · apply he hv
        by_contra hn
        exact ‹i ∉ R› (hR (mem_sdiff.mpr (by tauto)))
    · change mix v u i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hv
        by_contra hn
        exact disjoint_left.mp hd ‹i ∈ R› (mem_sdiff.mpr (by tauto))
      · apply he hu; simp only [mem_union]; tauto
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    apply mem_product.mpr
    constructor <;> refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    · change mix u v i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hu
        by_contra hn
        simp only [mem_union] at hn
        exact disjoint_left.mp hd ‹i ∈ R› (mem_sdiff.mpr (by tauto))
      · apply he hv
        by_contra hn
        simp only [mem_union] at hn
        exact ‹i ∉ R› (hR (mem_sdiff.mpr (by tauto)))
    · change mix v u i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hv; simp only [mem_union]; tauto
      · apply he hu; simp only [mem_union]; tauto
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    have hz (i) (hi : i ∈ Z) : u i = v i :=
      (he hu i (Or.inr (mem_union_right _ hi))).trans (he hv i (Or.inr hi)).symm
    dsimp only [sw]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have eq (a b c : ∀ i, V i) (e : ∀ j ∈ insert i (G i), mix a b j = c j) :
        M.cpt i (mix a b) (mix a b i) = M.cpt i c (c i) := by
      rw [e i (mem_insert_self _ _), M.local_ i _ c (fun j hj => e j (mem_insert_of_mem hj))]
    by_cases hl : ∃ j ∈ insert i (G i), j ∈ R ∧ j ∉ Z
    · obtain ⟨j,hj,hjr,_⟩ := hl
      have reach (k) (hk : k ∈ insert i (G i)) (hkz : k ∉ Z) : k ∈ R := by
        rcases mem_insert.mp hj with rfl | hj
        · rcases mem_insert.mp hk with rfl | hk
          · exact hjr
          · exact hadj hjr hkz ⟨hi,hpa _ hi hk,Or.inl hk⟩
        · rcases mem_insert.mp hk with rfl | hk
          · exact hadj hjr hkz ⟨hpa _ hi hj,hi,Or.inr (Or.inl hj)⟩
          · exact hadj hjr hkz ⟨hpa _ hi hj,hpa _ hi hk,Or.inr (Or.inr ⟨i,hi,hj,hk⟩)⟩
      rw [eq u v u, eq v u v] <;> intro k hk <;> by_cases h : k ∈ Z
      all_goals first | simp [mix, hz _ h] | simp [mix, reach k hk h]
    · rw [eq u v v, eq v u u, mul_comm] <;> intro k hk <;> by_cases h : k ∈ Z
      all_goals first | simp [mix, hz _ h] | simp [mix, show k ∉ R from fun h' => hl ⟨k,hk,h',h⟩]

end
end Laws

-- Normalize the ratio and prove the two removals, using the probability
-- calculations of the set sufficiency proof with the Markov property above.
noncomputable section
set_option maxHeartbeats 400000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

abbrev Fn (V : ι → Type) := (∀ j, V j) → ℝ

def total (A : Finset ι) (f : Fn V) : Fn V := fun x => ∑ z ∈ off A x, f z

def Free (A : Finset ι) (f : Fn V) : Prop :=
  ∀ x, ∀ z ∈ off A x, f z = f x

variable {A B S U Z X Y T J K : Finset ι} {f g : Fn V}

theorem sameOff {x z : ∀ j, V j} (hz : z ∈ off A x) (h : Disjoint A B) :
    ∀ i ∈ B, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (fun ha => disjoint_left.mp h ha hi)

theorem free_cond (p : Fn V) (h : Disjoint A (B ∪ S)) :
    Free A (cond p B S) :=
  fun _ _ hz => cond_congr p B S (sameOff hz h)

theorem Free.mul (hf : Free A f) (hg : Free A g) : Free A (f * g) :=
  fun x z hz => congrArg₂ (· * ·) (hf x z hz) (hg x z hz)

theorem Free.div (hf : Free A f) (hg : Free A g) : Free A (f / g) :=
  fun x z hz => congrArg₂ (· / ·) (hf x z hz) (hg x z hz)

theorem total_empty (f : Fn V) : total ∅ f = f := by
  funext x
  simp [total, off_empty]

theorem total_union (h : Disjoint A B) (f : Fn V) :
    total (A ∪ B) f = total A (total B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [total_empty]
  | @insert i B hi ih =>
    rw [disjoint_insert_right] at h
    have e (D : Finset ι) (hd : i ∉ D) :
        total (insert i D) f =
        total D (fun z => ∑ u : V i, f (Function.update z i u)) :=
      funext fun x => sum_off_insert hd x f
    rw [union_insert, e _ (by simp [h.1, hi]), e _ hi, ih h.2]

theorem total_comm (h : Disjoint A B) (f : Fn V) :
    total A (total B f) = total B (total A f) := by
  rw [← total_union h, union_comm, total_union h.symm]

theorem Free.totalOf (hf : Free A f) (h : Disjoint A B) : Free A (total B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => simpa [total_empty] using hf
  | @insert i B hi ih =>
    rw [disjoint_insert_right] at h
    have e : total (insert i B) f =
        total B (fun z => ∑ u : V i, f (Function.update z i u)) :=
      funext fun x => sum_off_insert hi x f
    rw [e]
    apply ih _ h.2
    intro x z hz
    refine sum_congr rfl fun u _ => hf _ _ ?_
    rw [off, mem_filter]
    refine ⟨mem_univ _, fun j hj => ?_⟩
    by_cases e : j = i
    · subst j; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]
      exact (mem_filter.mp hz).2 _ hj

theorem total_mul (h : Free A f) (g : Fn V) :
    total A (f * g) = f * total A g := by
  funext x
  simp only [total, Pi.mul_apply, mul_sum]
  exact sum_congr rfl fun z hz => congrArg (· * g z) (h x z hz)

theorem total_marg (p : Fn V) (h : Disjoint A B) :
    total A (marg p (A ∪ B)) = marg p B := by
  induction A using Finset.induction_on with
  | empty => simp [total_empty]
  | @insert i A hi ih =>
    rw [disjoint_insert_left] at h
    have e := sum_marg_insert p (show i ∉ A ∪ B by simp [hi, h.1])
    funext x
    rw [insert_union, total, sum_off_insert hi]
    simp only [e]
    exact congrFun (ih h.2) x

theorem total_cond (p : Fn V) (h : Disjoint A (B ∪ S)) :
    total A (cond p (A ∪ B) S) = cond p B S := by
  funext x
  have eq (z : ∀ j, V j) (hz : z ∈ off A x) :
      marg p S z = marg p S x :=
    marg_congr p S (sameOff hz (disjoint_union_right.mp h).2)
  unfold cond
  rw [union_assoc, ← congrFun (total_marg p h) x]
  simp only [total, sum_div]
  exact sum_congr rfl fun z hz => by rw [eq z hz]

theorem chain (p : Fn V) (U Y S : Finset ι) (x : ∀ j, V j)
    (hp : 0 < marg p (U ∪ S) x) :
    cond p (U ∪ Y) S x = cond p U S x * cond p Y (U ∪ S) x := by
  unfold cond
  rw [div_mul_div_comm, mul_comm (marg p S x), mul_div_mul_left _ _ hp.ne',
    union_comm U Y, union_assoc]

variable (M : Model G V)

def P (A S : Finset ι) : Fn V := cond M.joint A S

def av (A S : Finset ι) (f : Fn V) := total A (P M A S * f)

theorem obs_pos (A : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint A x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

theorem Ppos (A S : Finset ι) (x : ∀ j, V j) : 0 < P M A S x :=
  div_pos (obs_pos M _ _) (obs_pos M _ _)

theorem Pfree (h : Disjoint A (B ∪ S)) : Free A (P M B S) :=
  free_cond M.joint h

theorem Pchain (A B S : Finset ι) :
    P M (A ∪ B) S = P M A S * P M B (A ∪ S) :=
  funext fun z => chain _ _ _ _ z (obs_pos M _ _)

theorem av_total (h : Disjoint A (B ∪ S)) :
    av M A S (P M B (A ∪ S)) = P M B S := by
  rw [av, ← Pchain]
  exact total_cond _ h

theorem av_mul (h : Free A f) (S : Finset ι) (g : Fn V) :
    av M A S (f * g) = f * av M A S g := by
  unfold av
  rw [mul_left_comm, total_mul h]

theorem av_div (h : Free A g) (S : Finset ι) (f : Fn V) :
    av M A S (f / g) = av M A S f / g := by
  funext x
  simp only [av, total, Pi.mul_apply, Pi.div_apply, sum_div]
  exact sum_congr rfl fun z hz => by rw [h x z hz, mul_div_assoc]

theorem av_const (h : Disjoint A S) (hf : Free A f) : av M A S f = f := by
  have e : total A (P M A S) = 1 := by
    have ht := total_cond M.joint (A := A) (B := ∅) (S := S) (by simpa using h)
    rw [union_empty] at ht
    funext x
    rw [P, ht, cond, empty_union, div_self (obs_pos M _ _).ne']
    rfl
  rw [av, mul_comm, total_mul hf, e, mul_one]

theorem av_empty (S : Finset ι) (f : Fn V) : av M ∅ S f = f := by
  apply av_const M (disjoint_empty_left _)
  intro x z hz
  rw [off_empty, mem_singleton] at hz
  rw [hz]

theorem av_pos (A S : Finset ι) (hf : ∀ z, 0 < f z) (x : ∀ j, V j) :
    0 < av M A S f x :=
  sum_pos (fun z _ => mul_pos (Ppos M _ _ z) (hf z)) ⟨x, by simp [off]⟩

theorem av_free (h : Disjoint A (B ∪ S)) (hf : Free A f) : Free A (av M B S f) :=
  ((Pfree M h).mul hf).totalOf (disjoint_union_right.mp h).1

theorem av_split (h : Disjoint B (A ∪ S)) (f : Fn V) :
    av M (A ∪ B) S f = av M A S (av M B (A ∪ S) f) := by
  unfold av
  rw [total_union (disjoint_union_right.mp h).1.symm, Pchain, mul_assoc, total_mul (Pfree M h)]

theorem av_comm (h : Disjoint A (B ∪ S)) (k : Disjoint B (A ∪ Z)) (f : Fn V) :
    av M A Z (av M B S f) = av M B S (av M A Z f) := by
  unfold av
  rw [← total_mul (Pfree M k), total_comm (disjoint_union_right.mp h).1,
    mul_left_comm, total_mul (Pfree M h)]

theorem av_comm0 (h : Disjoint A B) (f : Fn V) :
    av M A ∅ (av M B ∅ f) = av M B ∅ (av M A ∅ f) :=
  av_comm M (by simpa using h) (by simpa using h.symm) f

theorem av_split0 (h : Disjoint A B) (f : Fn V) :
    av M (A ∪ B) ∅ f = av M A ∅ (av M B A f) := by
  rw [av_split M (by simpa using h.symm), union_empty]


omit [Fintype ι] in
theorem dj (h : Disjoint A B) (k : Disjoint A S) : Disjoint A (B ∪ S) :=
  disjoint_union_right.mpr ⟨h,k⟩

omit [Fintype ι] in
theorem jd (h : Disjoint A S) (k : Disjoint B S) : Disjoint (A ∪ B) S :=
  disjoint_union_left.mpr ⟨h,k⟩

omit [Fintype ι] in
theorem de (h : Disjoint A B) : Disjoint A (B ∪ ∅) := by simpa using h

theorem av_change (h : P M A S = P M A Z) (f : Fn V) :
    av M A S f = av M A Z f := by rw [av, av, h]

theorem av_marg (h : Disjoint A B) (hf : Free A f) :
    av M A ∅ (av M B A f) = av M B ∅ f := by
  rw [← av_split0 M h, union_comm, av_split0 M h.symm, av_const M h hf]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem div_cancel (f g : Fn V) (h : ∀ x, 0 < f x) : f * g / f = g := by
  funext x
  exact mul_div_cancel_left₀ _ (h x).ne'

section Causal
variable (hG : Acyclic G)
include hG

theorem obs (hs : DSep G Y X S) (hyx : Disjoint Y X)
    (hy : Disjoint Y S) (hx : Disjoint X S) :
    P M Y (X ∪ S) = P M Y S := by
  exact funext fun x => Laws.markov hG M hs x

theorem indep (hs : DSep G Y X ∅) (h : Disjoint Y X) :
    P M Y X = P M Y ∅ := by
  simpa only [union_empty] using obs M hG hs h (by simp) (by simp)

-- Either the response does not depend on the extra variables,
-- or their weights are the correct conditional weights.
theorem collapse (h : Disjoint X (Y ∪ (Z ∪ S))) (hy : Disjoint Y (Z ∪ S))
    (hz : Disjoint Z S) (ci : DSep G Y X (Z ∪ S) ∨ DSep G X Z S) :
    av M X S (P M Y (X ∪ (Z ∪ S))) = P M Y (Z ∪ S) := by
  obtain ⟨hxy,hx⟩ := disjoint_union_right.mp h
  obtain ⟨hxz,hxs⟩ := disjoint_union_right.mp hx
  rcases ci with ci | ci
  · rw [obs M hG ci hxy.symm hy hx, av_const M hxs (Pfree M h)]
  · rw [← av_change M (obs M hG ci hxz hxs hz), av_total M h]

end Causal


def q (U A B : Finset ι) := av M B ∅ (P M U (A ∪ B))

def ratio (T Y A B : Finset ι) := q M (T ∪ Y) A B / q M T A B

def shape (T Y A B : Finset ι) := av M A ∅ (ratio M T Y A B)

def simple (T Y A B : Finset ι) := av M A ∅ (av M B ∅ (P M Y (T ∪ (A ∪ B))))

def inner (T Y A B S : Finset ι) := av M B S (P M Y (T ∪ (A ∪ (B ∪ S))))

theorem q_pos (U A B : Finset ι) (x : ∀ j, V j) : 0 < q M U A B x :=
  av_pos M _ _ (Ppos M _ _) x

theorem total_q (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) :
    total Y (q M (T ∪ Y) A B) = q M T A B := by
  unfold q av
  rw [total_comm hyb, total_mul (Pfree M (de hyb)), union_comm T Y]
  exact congrArg (fun g => total B (P M B ∅ * g)) (total_cond _ (dj hyt (dj hya hyb)))

theorem eval_shape {n : ℕ} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} (hr : Binding R t y)
    {G' : Graph (Fin n)} {V' : Fin n → Type} [∀ i, Fintype (V' i)] [∀ i, DecidableEq (V' i)]
    (N : Model G' V') (x : ∀ j, V' j) :
    (F.bindSets R).eval N.joint x = shape N (R 0) (R 1) (R 2) (R 3) x := by
  have h := hr.disjoint 1 3 (by decide)
  have den := total_q N (hr.disjoint 1 0 (by decide)) (hr.disjoint 1 2 (by decide)) h
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, SetFormula.eval_div]
  let f := P N (R 3) ∅ * (P N (R 0) (R 2 ∪ R 3) * P N (R 1) (R 0 ∪ (R 2 ∪ R 3)))
  change av N (R 2) ∅ (total (R 3) f / total (R 1 ∪ R 3) f) x = _
  rw [total_union h, shape, ratio, ← den]
  unfold f
  rw [← Pchain]
  rfl

theorem Free.union (h : Free A f) (k : Free B f) : Free (A ∪ B) f := by
  intro x z hz
  let w : ∀ i, V i := fun i => if i ∈ A then z i else x i
  refine (k w z ?_).trans (h x w ?_)
  · refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    by_cases ha : i ∈ A
    · simp [w, ha]
    · simp only [w, ite_eq_right ha]
      exact (mem_filter.mp hz).2 i (by simp [ha, hi])
  · exact mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩

theorem free_empty (f : Fn V) : Free ∅ f := by
  intro x z hz
  rw [off_empty, mem_singleton] at hz
  rw [hz]

theorem inner_free (ht : Disjoint X T) (hy : Disjoint X Y) (ha : Disjoint X A)
    (hb : Disjoint X B) (hs : Disjoint X S) :
    Free X (inner M T Y A B S) :=
  av_free M (dj hb hs) (Pfree M (dj hy (dj ht (dj ha (dj hb hs)))))

section Algebra
variable (hG : Acyclic G)
include hG

-- The shared part S carries all dependence of the treatment weight on B ∪ S.
theorem cancel_ratio (hta : Disjoint T A) (htb : Disjoint T B) (hts : Disjoint T S)
    (hab : Disjoint A B) (hbs : Disjoint B S)
    (hw : DSep G T B (A ∪ S)) (hf : Free S (inner M T Y A B S)) :
    ratio M T Y A (B ∪ S) = inner M T Y A B S := by
  have et : P M T (A ∪ (B ∪ S)) = P M T (A ∪ S) := by
    rw [union_left_comm]
    exact obs M hG hw htb (dj hta hts) (dj hab.symm hbs)
  have ft := Pfree M (dj htb.symm (dj hab.symm hbs))
  have split (f : Fn V) : av M (B ∪ S) ∅ f = av M S ∅ (av M B S f) := by
    rw [union_comm, av_split0 M hbs.symm]
  have den : q M T A (B ∪ S) = av M S ∅ (P M T (A ∪ S)) := by
    rw [q, split, et, av_const M hbs ft]
  rw [ratio, den, q, split, Pchain, et, av_mul M ft]
  change av M S ∅ (P M T (A ∪ S) * inner M T Y A B S) / _ = _
  rw [mul_comm, av_mul M hf, mul_comm, div_cancel _ _ (av_pos M _ _ (Ppos M _ _))]

theorem cancel_all (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hw : DSep G T B A) :
    shape M T Y A B = simple M T Y A B := by
  have e := cancel_ratio M hG hta htb (disjoint_empty_right T) hab
    (disjoint_empty_right B) (by simpa using hw) (free_empty (inner M T Y A B ∅))
  simp only [union_empty, inner] at e
  rw [shape, e, simple]

theorem q_indep (hab : Disjoint A B) (hub : Disjoint U B)
    (hs : DSep G A B ∅) :
    q M U A B = P M U A := by
  rw [q, ← av_change M (indep M hG hs.symm hab.symm), union_comm,
    av_total M (dj hub.symm hab.symm)]

theorem reduction (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G A B ∅ ∨ DSep G B Y (T ∪ A) ∨ (DSep G T B A ∧ DSep G A Y (T ∪ B))) :
    shape M T Y A B = av M A ∅ (P M Y (T ∪ A)) := by
  rcases h with hs | hs | ⟨hs,hr⟩
  · rw [shape, ratio, q_indep M hG hab (jd htb hyb) hs, q_indep M hG hab htb hs,
      Pchain, div_cancel _ _ (Ppos M _ _)]
  · have ey : P M Y (T ∪ (A ∪ B)) = P M Y (T ∪ A) := by
      rw [← union_assoc, union_comm]
      exact obs M hG hs.symm hyb (dj hyt hya) (dj htb.symm hab.symm)
    have fy := Pfree M (dj hyb.symm (dj htb.symm hab.symm))
    rw [shape, ratio, q, Pchain, ey, mul_comm, av_mul M fy, mul_comm]
    exact congrArg (av M A ∅) (div_cancel (q M T A B) _ (q_pos M _ _ _))
  · have ey : P M Y (T ∪ (A ∪ B)) = P M Y (T ∪ B) := by
      rw [union_left_comm]
      exact obs M hG hr.symm hya (dj hyt hyb) (dj hta.symm hab)
    have fy := Pfree M (dj hya.symm (dj hta.symm hab))
    have eb := obs M hG hs.symm htb.symm hab.symm hta
    have e : P M Y (T ∪ A) = av M B A (P M Y (T ∪ B)) := by
      rw [← av_total M (dj hyb.symm (dj htb.symm hab.symm)),
        av_change M eb, union_left_comm B T, union_comm B A, ey]
    rw [cancel_all M hG hta htb hab hs, simple, ey, e, av_marg M hab fy,
      av_const M (by simp) (av_free M (de hab) fy)]

end Algebra
section Removal
variable (hG : Acyclic G)
include hG

theorem removeB (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G (T ∪ Y) X (A ∪ B) ∨ DSep G A X B) :
    shape M T Y A (B ∪ X) = shape M T Y A B := by
  have eq : q M (T ∪ Y) A (B ∪ X) = q M (T ∪ Y) A B := by
    rw [q, av_split0 M hxb.symm, union_comm B X, union_left_comm A X,
      collapse M hG (dj (dj hxt hxy) (dj hxa hxb)) (jd (dj hta htb) (dj hya hyb))
        hab (ci.imp_right DSep.symm)]
    rfl
  have den : q M T A (B ∪ X) = q M T A B := by
    rw [← total_q M hyt hya (dj hyb hxy.symm), eq, total_q M hyt hya hyb]
  rw [shape, ratio, eq, den]
  rfl

-- Decompose independence from a joint set, then use the chain rule
-- to change the order of the two conditional factors.
theorem weights (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G X (T ∪ B) A) :
    P M X (A ∪ B) = P M X A ∧ P M T (X ∪ (A ∪ B)) = P M T (A ∪ B) := by
  have e := obs M hG ci (dj hxt hxb) hxa (jd hta hab.symm)
  rw [union_assoc, union_comm B A] at e
  have ex : P M X (A ∪ B) = P M X A := by
    rw [← av_total M (dj hxt.symm (dj hta htb)), e,
        av_const M (dj hta htb) (Pfree M (dj hxt.symm hta))]
  refine ⟨ex, ?_⟩
  have eq := Pchain M X T (A ∪ B)
  rw [union_comm X T, Pchain, e, ex, mul_comm (P M T _)] at eq
  funext z
  exact mul_left_cancel₀ (Ppos M X A z).ne' (congrFun eq.symm z)

theorem removeA (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G (T ∪ Y) X (A ∪ B) ∨ DSep G X (T ∪ B) A) :
    shape M T Y (A ∪ X) B = shape M T Y A B := by
  have h1 := dj hxt hxy
  have h2 := dj hxa hxb
  have h3 := jd (dj hta htb) (dj hya hyb)
  have shift : A ∪ X ∪ B = X ∪ (A ∪ B) := by ac_rfl
  have den : q M T (A ∪ X) B = q M T A B := by
    rcases ci with ci | ci
    · rw [← total_q M hyt (dj hya hxy.symm) hyb, ← total_q M hyt hya hyb]
      unfold q
      rw [shift, obs M hG ci h1.symm h3 h2]
    · unfold q
      rw [shift, (weights M hG hta htb hab hxt hxa hxb ci).2]
  have num : av M X A (q M (T ∪ Y) (A ∪ X) B) = q M (T ∪ Y) A B := by
    unfold q
    rw [av_comm M (de hxb) (dj hxb.symm hab.symm), shift]
    rcases ci with ci | ci
    · rw [obs M hG ci h1.symm h3 h2, av_const M hxa (Pfree M (dj h1 h2))]
    · rw [← av_change M (weights M hG hta htb hab hxt hxa hxb ci).1,
        av_total M (dj h1 h2)]
  have hf : Free X (q M T A B) := av_free M (de hxb) (Pfree M (dj hxt h2))
  rw [shape, av_split0 M hxa.symm, ratio, den, av_div M hf, num]
  rfl

end Removal
end
noncomputable section
set_option maxHeartbeats 500000
variable {n k : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {R : Fin (k + 2) → Finset (Fin n)}

theorem trim_bind {Q : Fin (k + 1 + 2) → Finset (Fin n)} (h : Binding Q t y) :
    Binding (k := k) (fun i => Q i.castSucc) t y := by
  refine ⟨?_, ?_, fun i j hij => h.disjoint _ _ ((Fin.castSucc_injective _).ne hij)⟩
  · exact h.treatment
  · exact h.outcome

theorem split_bind (h : Binding R t y) {i : Fin k} {S : Finset (Fin n)}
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

theorem iso_bind (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (k := k+1) (isolateRole R i v) t y :=
  split_bind h (singleton_subset_iff.mpr hv)

theorem rem_bind (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (remove R i v) t y := by
  have hq := trim_bind (iso_bind h hv)
  simpa only [isolateRole, Fin.snoc_castSucc] using hq

theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide
theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (hG : Acyclic G)
include hG


theorem shape_step {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    shape M (R 0) (R 1) (R 2) (R 3) =
      shape M (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
  have d := (iso_bind h hv).disjoint
  have hyt := d 1 0 (by decide)
  have hta := d 0 2 (by decide)
  have htb := d 0 3 (by decide)
  have hya := d 1 2 (by decide)
  have hyb := d 1 3 (by decide)
  have hab := d 2 3 (by decide)
  have hxt := d 4 0 (by decide)
  have hxy := d 4 1 (by decide)
  have hxa := d 4 2 (by decide)
  have hxb := d 4 3 (by decide)
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases two i with rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact removeA M hG hyt hta htb hya hyb hab hxt hxy hxa hxb hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact removeB M hG hyt hta htb hya hyb hab hxt hxy hxa hxb hd

end

section
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)} {card : Fin n → ℕ}
variable {R : Fin 4 → Finset (Fin n)}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G {t,y} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G {v} (insert t (R 3)) (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G {t,y} {v} (R 2 ∪ (R 3 \ {v})) ∨ DSep G (R 2) {v} (R 3 \ {v}) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hh := rem_bind hr hv
  rw [eval_shape hr, eval_shape hh, shape_step M hG hr i v hv hd]
  have he : remove R i v 0 = R 0 := hh.treatment.trans hr.treatment.symm
  have hy : remove R i v 1 = R 1 := hh.outcome.trans hr.outcome.symm
  rw [he, hy]

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G {t,y} {v} ((A \ {v}) ∪ B) ∧ ¬ DSep G {v} (insert t B) (A \ {v})) ∧
  (∀ v ∈ B, ¬ DSep G {t,y} {v} (A ∪ (B \ {v})) ∧ ¬ DSep G A {v} (B \ {v}))

private theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    (remove R i v 2).card + (remove R i v 3).card < (R 2).card + (R 3).card := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change (Function.update R 2 (R 2 \ {v}) 2).card +
      (Function.update R 2 (R 2 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_right (card_erase_lt_of_mem hv) _
  · change v ∈ R 3 at hv
    change (Function.update R 3 (R 3 \ {v}) 2).card +
      (Function.update R 3 (R 3 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hv) _
end
section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
private theorem reduce_valid (hG : Acyclic G) (P : (Fin 4 → Finset (Fin n)) → Prop)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → P R)
    (step : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ →
        (D i).HoldsSets G (isolateRole R i v) → P (remove R i v) → P R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    P R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply step R hr i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)


end

noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- It is enough to establish the context step on a binding from which
no variable can be removed. All subsequent removal cases are discharged. -/
theorem necessary_of_reduced
    (base : ∀ n (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) →
      (GraphCond.via 0 W_1 ![[0], [1], [2], [4], [3]] H_1) n G R) :
    Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  apply reduce_valid hG (fun R => H n G R) ?_ ?_ hr hv
  · intro Q hQ hvalid hred
    exact GraphCond.Pruned.base Q (Or.inr (base n G hG Q t y hQ hvalid hred))
  · intro Q hQ i v hin hd ih
    exact GraphCond.Pruned.step Q i v hin hd ih

/-- On a reduced binding the outer pruning can only use its base case. -/
theorem reduced_H_iff (hr : Binding R t y)
    (red : Reduced G t y (R 2) (R 3)) :
    H n G R ↔ (GraphCond.via 0 W_1 ![[0], [1], [2], [4], [3]] H_1) n G R := by
  constructor
  · intro hh
    cases hh with
    | base Q h => exact h.resolve_left id
    | step Q i v hin hd ih =>
      rcases two i with rfl | rfl
      · exact False.elim ((not_or.mpr (red.1 v hin)) ((dropA_iff G hr v).mp hd))
      · exact False.elim ((not_or.mpr (red.2 v hin)) ((dropB_iff G hr v).mp hd))
  · intro hh
    exact GraphCond.Pruned.base R (Or.inr hh)

/-- Exact remaining obligation after the probability and removal lemmas. -/
theorem necessary_iff_reduced :
    Formula.SetNecessary F H ↔
    ∀ n (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) →
      (GraphCond.via 0 W_1 ![[0], [1], [2], [4], [3]] H_1) n G R := by
  constructor
  · intro hn n G hG R t y hr hv red
    exact (reduced_H_iff hr red).mp (hn n G hG R t y hr hv)
  · exact necessary_of_reduced

/-- With no outer variables the entire inner set is averaged out, and
normalization leaves the ordinary observational conditional. -/
theorem shape_empty_outer {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {G : Graph ι} (M : Model G V) (hG : Acyclic G)
    (T Y B : Finset ι) (ht : Disjoint T B) (hy : Disjoint Y B) :
    shape M T Y ∅ B = P M Y T := by
  have se : DSep G ∅ B ∅ := by
    constructor
    · simp [DSepDir, addNeighbours, Function.iterate_fixed]
    · simp [DSepDir]
  rw [shape, av_empty, ratio,
    q_indep M hG (disjoint_empty_left B) (jd ht hy) se,
    q_indep M hG (disjoint_empty_left B) ht se,
    Pchain, union_empty, div_cancel _ _ (Ppos M _ _)]

/-- Empty A forces the ordinary no-confounding separation, even when B
contains any number of variables. No do-calculus hypothesis is used. -/
theorem empty_outer_necessary_sep (hG : Acyclic G) (hr : Binding R t y)
    (ha : R 2 = ∅) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under G {t}) {t} {y} ∅ := by
  have ht : Disjoint (R 0) (R 3) := hr.disjoint 0 3 (by decide)
  have hy : Disjoint (R 1) (R 3) := hr.disjoint 1 3 (by decide)
  have hyt : y ≠ t := by
    have hh := hr.disjoint 1 0 (by decide)
    simpa [hr.treatment, hr.outcome] using hh
  apply SetTools.noObsBias hG hyt
  intro M x
  have e := hv (fun _ => 2) M x
  rw [eval_shape hr, ha, shape_empty_outer M hG _ _ _ ht hy,
    hr.treatment, hr.outcome] at e
  exact e

private theorem snoc4 {α : Type} (p : Fin 4 → α) (a : α) :
    Fin.snoc p a = ![p 0, p 1, p 2, p 3, a] := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem snoc5 {α : Type} (p : Fin 5 → α) (a : α) :
    Fin.snoc p a = ![p 0, p 1, p 2, p 3, p 4, a] := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The nested context condition has its expected ordinary-conditional
base case when both summed roles are empty. -/
theorem H_empty (hr : Binding R t y) (ha : R 2 = ∅) (hb : R 3 = ∅)
    (hs : DSep (under G {t}) {t} {y} ∅) : H n G R := by
  have sep (J : Graph (Fin n)) (X Z : Finset (Fin n)) : DSep J X ∅ Z :=
    SetTools.sepEmpty J X Z
  let Q := regroup ![[0], [1], [2], [4], [3]] (isolateSet R 0 ∅)
  have q0 : Q 0 = {t} := by simp [Q, regroup, roleUnion, isolateSet, snoc4, snoc5, hr.treatment]
  have q1 : Q 1 = {y} := by simp [Q, regroup, roleUnion, isolateSet, snoc4, snoc5, hr.outcome]
  have q2 : Q 2 = ∅ := by simp [Q, regroup, roleUnion, isolateSet, snoc4, snoc5, ha]
  have q3 : Q 3 = ∅ := by simp [Q, regroup, roleUnion, isolateSet, snoc4, snoc5]
  have q4 : Q 4 = ∅ := by simp [Q, regroup, roleUnion, isolateSet, snoc4, snoc5, hb]
  apply GraphCond.Pruned.base
  refine Or.inr ⟨∅, empty_subset _, ?_, ?_⟩
  · simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, isolateSet,
      ha, hb, hr.treatment, hr.outcome, snoc4, snoc5] using (sep (under G ∅) {t,y} ∅).symm
  · change H_1 n G Q
    apply GraphCond.PrunedBy.base
    refine Or.inr ⟨∅, empty_subset _, ?_, ?_⟩
    · simpa [W_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, isolateSet,
        q0, q1, q2, q3, q4, bar, under, snoc4, snoc5] using
        (show DSep (under G {t}) {t} {y} ∅ ∧
          DSep G {t} ∅ ∅ ∧ DSep (bar G {t}) {y} ∅ {t} ∧ DSep G ∅ ∅ ∅ from
            ⟨hs, sep _ _ _, sep _ _ _, sep _ _ _⟩)
    · apply GraphCond.PrunedBy.base
      simp [Crit.sets, C_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
        regroup, isolateSet, snoc4, snoc5, q2, q3, q4]

/-- Necessity is complete for every binding whose outer set A is empty. -/
theorem necessary_empty_outer (hG : Acyclic G) (hr : Binding R t y)
    (ha : R 2 = ∅) (hv : SetFormula.ValidAll G (F.bindSets R) t y) : H n G R := by
  have hs := empty_outer_necessary_sep hG hr ha hv
  clear hv
  induction hm : (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hb : R 3 = ∅
    · exact H_empty hr ha hb hs
    · obtain ⟨v, hin⟩ := ne_empty_iff_nonempty.mp hb
      have hd : (D 1).HoldsSets G (isolateRole R 1 v) :=
        (dropB_iff G hr v).mpr (Or.inr (by rw [ha]; exact (SetTools.sepEmpty _ _ _).symm))
      apply GraphCond.Pruned.step R 1 v hin hd
      have hr' := removed hr (1 : Fin 2) v
      have ha' : remove R 1 v 2 = ∅ := by simpa [remove] using ha
      have hlt : (remove R 1 v 3).card < m := by
        change (Function.update R 3 (R 3 \ {v}) 3).card < m
        rw [Function.update_self, ← erase_eq]
        exact (card_erase_lt_of_mem hin).trans_eq hm
      exact ih _ hlt hr' ha' rfl

end

noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- A reduced binding with empty A also has empty B. -/
theorem reduced_empty_outer (red : Reduced G t y (R 2) (R 3))
    (ha : R 2 = ∅) : R 3 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro v hv
  apply (red.2 v hv).2
  rw [ha]
  exact (SetTools.sepEmpty _ _ _).symm

/-- Every nonempty reduced A depends on the treatment/inner-set family. -/
theorem reduced_outer_depends (red : Reduced G t y (R 2) (R 3))
    (ha : (R 2).Nonempty) : ¬ DSep G (R 2) (insert t (R 3)) ∅ := by
  intro hs
  obtain ⟨v,hv⟩ := ha
  apply (red.1 v hv).2
  simpa only [union_empty, erase_eq] using (SetTools.sepMove hs.symm hv).symm

/-- Every nonempty reduced B depends on A. -/
theorem reduced_inner_depends (red : Reduced G t y (R 2) (R 3))
    (hb : (R 3).Nonempty) : ¬ DSep G (R 2) (R 3) ∅ := by
  intro hs
  obtain ⟨v,hv⟩ := hb
  apply (red.2 v hv).2
  simpa only [union_empty, erase_eq] using SetTools.sepMove hs hv

/-- The empty-outer case is settled, so the only outstanding obligation
is the context step on a reduced binding with nonempty A. -/
theorem necessary_of_nonempty_reduced
    (base : ∀ n (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → (R 2).Nonempty →
      (GraphCond.via 0 W_1 ![[0], [1], [2], [4], [3]] H_1) n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_reduced
  intro n G hG R t y hr hv red
  by_cases ha : R 2 = ∅
  · exact (reduced_H_iff hr red).mp (necessary_empty_outer hG hr ha hv)
  · exact base n G hG R t y hr hv red (ne_empty_iff_nonempty.mp ha)

/-- Completeness plus polynomial interpolation supplies one positive
binary model witnessing every graphical dependence at once. -/
theorem faithful_binary (hG : Acyclic G) :
    ∃ M : SetTools.Binary.Net G,
      ∀ X Y Z : Finset (Fin n), ¬ DSep G X Y Z →
        ∃ i ∈ X, ∃ j ∈ Y, SetTools.Binary.cross M.joint Z i j ≠ 0 := by
  classical
  let I := Finset (Fin n) × Fin n × Fin n
  let S : Finset I := univ.filter (fun q =>
    ∃ N : SetTools.Binary.Net G, SetTools.Binary.cross N.joint q.1 q.2.1 q.2.2 ≠ 0)
  obtain ⟨_,M,hm⟩ := SetTools.Binary.genMany S
    (fun q N => SetTools.Binary.cross N.joint q.1 q.2.1 q.2.2 ≠ 0)
    (fun q _ => SetTools.Binary.genLaw _
      (fun P => SetTools.Binary.cross P q.1 q.2.1 q.2.2)
      (fun N => Iff.rfl) (fun N N' => SetTools.Binary.crossPoly N N' _ _ _))
    (fun q hq => (mem_filter.mp hq).2)
  refine ⟨M, ?_⟩
  intro X Y Z hn
  by_contra hh
  apply hn
  apply SetTools.Binary.complete hG
  intro i hi j hj N
  by_contra he
  have hmem : (Z,i,j) ∈ S := mem_filter.mpr ⟨mem_univ _, N, he⟩
  exact hh ⟨i,hi,j,hj,hm (Z,i,j) hmem⟩

/-- The four failures of removal are simultaneous nonzero binary
conditional cross-products, with a single positive model for all variables. -/
theorem reduced_binary_witness (hG : Acyclic G)
    {A B : Finset (Fin n)} (red : Reduced G t y A B) :
    ∃ M : SetTools.Binary.Net G,
      (∀ v ∈ A,
        (∃ i ∈ ({t,y} : Finset (Fin n)),
          SetTools.Binary.cross M.joint ((A \ {v}) ∪ B) i v ≠ 0) ∧
        (∃ j ∈ insert t B, SetTools.Binary.cross M.joint (A \ {v}) v j ≠ 0)) ∧
      (∀ v ∈ B,
        (∃ i ∈ ({t,y} : Finset (Fin n)),
          SetTools.Binary.cross M.joint (A ∪ (B \ {v})) i v ≠ 0) ∧
        (∃ i ∈ A, SetTools.Binary.cross M.joint (B \ {v}) i v ≠ 0)) := by
  obtain ⟨M,hm⟩ := faithful_binary hG
  refine ⟨M, ?_, ?_⟩
  · intro v hv
    constructor
    · obtain ⟨i,hi,j,hj,hc⟩ := hm _ _ _ (red.1 v hv).1
      obtain rfl := mem_singleton.mp hj
      exact ⟨i,hi,hc⟩
    · obtain ⟨i,hi,j,hj,hc⟩ := hm _ _ _ (red.1 v hv).2
      obtain rfl := mem_singleton.mp hi
      exact ⟨j,hj,hc⟩
  · intro v hv
    constructor
    · obtain ⟨i,hi,j,hj,hc⟩ := hm _ _ _ (red.2 v hv).1
      obtain rfl := mem_singleton.mp hj
      exact ⟨i,hi,hc⟩
    · obtain ⟨i,hi,j,hj,hc⟩ := hm _ _ _ (red.2 v hv).2
      obtain rfl := mem_singleton.mp hj
      exact ⟨i,hi,hc⟩

end

noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- If A is independent of the treatment and B, it can be emptied by the
outer removal rules. Necessity then reduces to the ordinary conditional. -/
theorem independent_outer_necessary (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hs : DSep G (R 2) (insert t (R 3)) ∅) :
    H n G R ∧ DSep (under G {t}) {t} {y} ∅ := by
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases ha : R 2 = ∅
    · exact ⟨necessary_empty_outer hG hr ha hv, empty_outer_necessary_sep hG hr ha hv⟩
    · obtain ⟨v,hin⟩ := ne_empty_iff_nonempty.mp ha
      have hd : (D 0).HoldsSets G (isolateRole R 0 v) := by
        apply (dropA_iff G hr v).mpr
        right
        simpa only [union_empty, erase_eq] using (SetTools.sepMove hs.symm hin).symm
      have hR := removed hr (0 : Fin 2) v
      have e2 : remove R 0 v 2 = R 2 \ {v} := by simp [remove]
      have e3 : remove R 0 v 3 = R 3 := by simp [remove]
      have val : SetFormula.ValidAll G (F.bindSets (remove R 0 v)) t y := by
        intro card M x
        rw [← removal_preserves hG hr 0 v hin hd, hv card M x]
      have sep : DSep G (remove R 0 v 2) (insert t (remove R 0 v 3)) ∅ := by
        rw [e2,e3]
        exact Laws.sep_subset hs sdiff_subset Subset.rfl
      have smaller : (remove R 0 v 2).card < m := by
        rw [e2, ← erase_eq]
        exact (card_erase_lt_of_mem hin).trans_eq hm
      obtain ⟨hh,hsep⟩ := ih _ smaller hR val sep rfl
      exact ⟨GraphCond.Pruned.step R 0 v hin hd hh,hsep⟩

end

/-! Clearing the nested ratio gives polynomial restrictions for arbitrary
sets. These restrictions do not invoke do-calculus or faithfulness. -/
namespace Pole
noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Put a finite sum of fractions over its product denominator. -/
theorem common_denominator {κ : Type} [DecidableEq κ] (S : Finset κ)
    (f d : κ → ℝ) (hd : ∀ i ∈ S, d i ≠ 0) :
    (∑ i ∈ S, f i / d i) =
      (∑ i ∈ S, f i * ∏ j ∈ S.erase i, d j) / ∏ i ∈ S, d i := by
  rw [sum_div]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_prod_erase S d hi]
  exact (mul_div_mul_right (f i) (d i) (prod_ne_zero_iff.mpr
    (fun j hj => hd j (mem_of_mem_erase hj)))).symm

/-- Polynomial numerator for the B-average, after clearing the
conditional denominators P(A,B). -/
def innerNumer (p : Fn V) (U A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off B x, marg p B z * marg p (U ∪ (A ∪ B)) z *
    ∏ w ∈ (off B x).erase z, marg p (A ∪ B) w

def innerDenom (p : Fn V) (A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∏ z ∈ off B x, marg p (A ∪ B) z

variable {G : Graph ι} (M : Model G V)

theorem innerDenom_pos (A B : Finset ι) (x : ∀ i, V i) :
    0 < innerDenom M.joint A B x :=
  prod_pos (fun z _ => obs_pos M _ z)

theorem innerNumer_pos (U A B : Finset ι) (x : ∀ i, V i) :
    0 < innerNumer M.joint U A B x := by
  apply sum_pos
  · intro z _
    exact mul_pos (mul_pos (obs_pos M _ z) (obs_pos M _ z))
      (prod_pos (fun w _ => obs_pos M _ w))
  · exact ⟨x,by simp [off]⟩

theorem q_fraction (U A B : Finset ι) (x : ∀ i, V i) :
    q M U A B x = innerNumer M.joint U A B x /
      (innerDenom M.joint A B x * marg M.joint ∅ x) := by
  have he (z : ∀ i, V i) : marg M.joint ∅ z = marg M.joint ∅ x :=
    marg_congr _ _ (by simp)
  unfold q av total P
  simp only [Pi.mul_apply,cond,union_empty,he]
  calc
    _ = (∑ z ∈ off B x, (marg M.joint B z *
        marg M.joint (U ∪ (A ∪ B)) z) / marg M.joint (A ∪ B) z) /
        marg M.joint ∅ x := by
      rw [sum_div]
      refine sum_congr rfl fun z _ => ?_
      ring
    _ = _ := by
      rw [common_denominator (off B x) _ _ (fun z _ => (obs_pos M _ z).ne')]
      rw [div_div]
      rfl

theorem ratio_fraction (T Y A B : Finset ι) (x : ∀ i, V i) :
    ratio M T Y A B x =
      innerNumer M.joint (T ∪ Y) A B x / innerNumer M.joint T A B x := by
  unfold ratio
  simp only [Pi.div_apply,q_fraction]
  exact div_div_div_cancel_right₀
    (mul_ne_zero (innerDenom_pos M _ _ _).ne' (obs_pos M _ _).ne') _ _

/-- A fully cleared polynomial numerator for the outer A-average. -/
def outerNumer (p : Fn V) (T Y A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off A x, marg p A z * innerNumer p (T ∪ Y) A B z *
    ∏ w ∈ (off A x).erase z, innerNumer p T A B w

def outerDenom (p : Fn V) (T A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∏ z ∈ off A x, innerNumer p T A B z

theorem outerDenom_pos (T A B : Finset ι) (x : ∀ i, V i) :
    0 < outerDenom M.joint T A B x :=
  prod_pos (fun z _ => innerNumer_pos M _ _ _ z)

theorem shape_fraction (T Y A B : Finset ι) (x : ∀ i, V i) :
    shape M T Y A B x = outerNumer M.joint T Y A B x /
      (outerDenom M.joint T A B x * marg M.joint ∅ x) := by
  have he (z : ∀ i, V i) : marg M.joint ∅ z = marg M.joint ∅ x :=
    marg_congr _ _ (by simp)
  unfold shape av total
  simp only [Pi.mul_apply,ratio_fraction,P,cond,union_empty,he]
  calc
    _ = (∑ z ∈ off A x, (marg M.joint A z * innerNumer M.joint (T ∪ Y) A B z) /
        innerNumer M.joint T A B z) / marg M.joint ∅ x := by
      rw [sum_div]
      refine sum_congr rfl fun z _ => ?_
      ring
    _ = _ := by
      rw [common_denominator (off A x) _ _ (fun z _ => (innerNumer_pos M _ _ _ z).ne')]
      rw [div_div]
      rfl

end
end Pole

namespace Pole
noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- Every valid binding satisfies a polynomial equality after clearing
all inner and outer observational denominators. -/
theorem valid_cleared (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    outerNumer M.joint (R 0) (R 1) (R 2) (R 3) x =
      M.effect t y x * (outerDenom M.joint (R 0) (R 2) (R 3) x * marg M.joint ∅ x) := by
  have e := hv card M x
  rw [eval_shape hr, shape_fraction] at e
  exact (div_eq_iff (mul_ne_zero (outerDenom_pos M _ _ _ _).ne'
    (obs_pos M _ _).ne')).mp e

/-- The same equality before clearing the outer denominators. -/
theorem valid_sum (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2) x, (marg M.joint (R 2) z *
      innerNumer M.joint (R 0 ∪ R 1) (R 2) (R 3) z) /
      innerNumer M.joint (R 0) (R 2) (R 3) z) =
      M.effect t y x * marg M.joint ∅ x := by
  rw [common_denominator _ _ _ (fun z _ => (innerNumer_pos M _ _ _ z).ne')]
  change outerNumer M.joint (R 0) (R 1) (R 2) (R 3) x /
    outerDenom M.joint (R 0) (R 2) (R 3) x = _
  rw [valid_cleared hr hv]
  rw [mul_comm (outerDenom M.joint _ _ _ x), ← mul_assoc,
    mul_div_cancel_right₀ _ (outerDenom_pos M _ _ _ _).ne']

open SetTools SetTools.Lines SetTools.Binary

variable (M N : Net G)

theorem innerNumer_poly (U A B : Finset (Fin n)) (x : Fin n → Fin 2) :
    Poly (fun s => innerNumer (line M N s) U A B x) := by
  unfold innerNumer
  exact sumP _ _ (fun z _ => ((margPoly M N B z).mul
    (margPoly M N (U ∪ (A ∪ B)) z)).mul
      (prodP _ _ (fun w _ => margPoly M N (A ∪ B) w)))

theorem outerNumer_poly (T Y A B : Finset (Fin n)) (x : Fin n → Fin 2) :
    Poly (fun s => outerNumer (line M N s) T Y A B x) := by
  unfold outerNumer
  exact sumP _ _ (fun z _ => ((margPoly M N A z).mul
    (innerNumer_poly M N (T ∪ Y) A B z)).mul
      (prodP _ _ (fun w _ => innerNumer_poly M N T A B w)))

theorem outerDenom_poly (T A B : Finset (Fin n)) (x : Fin n → Fin 2) :
    Poly (fun s => outerDenom (line M N s) T A B x) := by
  unfold outerDenom
  exact prodP _ _ (fun z _ => innerNumer_poly M N T A B z)

/-- The truncated factorization along a line of CPTs, defined even
outside the interval where the tables remain positive. -/
def effectLine (t y : Fin n) (x : Fin n → Fin 2) (s : ℝ) : ℝ :=
  marg (fun z => if ∀ i ∈ ({t} : Finset (Fin n)), z i = x i then
    ∏ i ∈ univ \ {t}, blend s (M.cpt i z (z i)) (N.cpt i z (z i)) else 0) {y} x

theorem effectLine_eq (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1)
    (t y : Fin n) (x : Fin n → Fin 2) :
    effectLine M N t y x s = (along M N s hs he).effect t y x := by
  unfold effectLine Model.effect Model.doJoint along
  congr 1
  funext z
  split <;> rfl

theorem effectLine_poly (t y : Fin n) (x : Fin n → Fin 2) :
    Poly (effectLine M N t y x) := by
  unfold effectLine marg
  apply sumP
  intro z _
  by_cases h : ∀ i ∈ ({t} : Finset (Fin n)), z i = x i
  · simp only [if_pos h]
    exact prodP _ _ (fun i _ => linear _ _)
  · simp only [if_neg h]
    exact const 0

/-- Universal validity extends the cleared equality to every real
parameter on a line, including parameters with zero denominators. -/
theorem valid_line (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (x : Fin n → Fin 2) (u : ℝ) :
    outerNumer (line M N u) (R 0) (R 1) (R 2) (R 3) x =
      effectLine M N t y x u *
        (outerDenom (line M N u) (R 0) (R 2) (R 3) x * marg (line M N u) ∅ x) := by
  let f (s : ℝ) := outerNumer (line M N s) (R 0) (R 1) (R 2) (R 3) x -
    effectLine M N t y x s *
      (outerDenom (line M N s) (R 0) (R 2) (R 3) x * marg (line M N s) ∅ x)
  have hp : Poly f := (outerNumer_poly M N _ _ _ _ _).sub
    ((effectLine_poly M N t y x).mul
      ((outerDenom_poly M N _ _ _ _).mul (margPoly M N ∅ x)))
  apply sub_eq_zero.mp (hp.zero infiniteLine ?_ u)
  intro s hs
  change f s = 0
  apply sub_eq_zero.mpr
  rw [effectLine_eq M N s hs.1 hs.2]
  exact valid_cleared hr hv (along M N s hs.1 hs.2) x

/-- At an isolated zero of one outer denominator, its numerator must
vanish. This is a symbolic necessity constraint for arbitrary-size A,B. -/
theorem valid_pole (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (x a : Fin n → Fin 2) (ha : a ∈ off (R 2) x) (u : ℝ)
    (hu : innerNumer (line M N u) (R 0) (R 2) (R 3) a = 0)
    (hother : ∀ z ∈ (off (R 2) x).erase a,
      innerNumer (line M N u) (R 0) (R 2) (R 3) z ≠ 0) :
    marg (line M N u) (R 2) a *
      innerNumer (line M N u) (R 0 ∪ R 1) (R 2) (R 3) a = 0 := by
  apply isolateRatio ha
    (fun z s => innerNumer (line M N s) (R 0) (R 2) (R 3) z)
    (fun z s => marg (line M N s) (R 2) z *
      innerNumer (line M N s) (R 0 ∪ R 1) (R 2) (R 3) z)
    (fun s => effectLine M N t y x s * marg (line M N s) ∅ x) u
    ((effectLine_poly M N t y x).mul (margPoly M N ∅ x))
    (fun z => innerNumer_poly M N _ _ _ z)
    (fun z => (margPoly M N _ z).mul (innerNumer_poly M N _ _ _ z))
    ?_ ?_ hu hother
  · intro s hs he
    rw [effectLine_eq M N s hs he]
    exact valid_sum hr hv (along M N s hs he) x
  · intro s hs he z _
    exact (innerNumer_pos (along M N s hs he) _ _ _ z).ne'

end
end Pole

noncomputable section
set_option maxHeartbeats 800000

/-- An isolated set is separated from every disjoint set, without any
assumptions about the rest of the graph. -/
theorem sep_isolated_set {ι : Type} [Fintype ι] [DecidableEq ι]
    {J : Graph ι} {A B : Finset ι}
    (roots : ∀ i ∈ A, J i = ∅)
    (leaves : ∀ i, ∀ j ∈ A, j ∉ J i) (hd : Disjoint A B) :
    DSep J A B ∅ := by
  have noLeft {S : Finset ι} {i j : ι} (hi : i ∈ A)
      (he : moralAdj J S i j) : False := by
    rcases he.2.2 with h | h | ⟨c,_,h,_⟩
    · rw [roots i hi] at h
      exact notMem_empty _ h
    · exact leaves j i hi h
    · exact leaves c i hi h
  have noRight {S : Finset ι} {i j : ι} (hj : j ∈ A)
      (he : moralAdj J S i j) : False := by
    rcases he.2.2 with h | h | ⟨c,_,_,h⟩
    · exact leaves i j hj h
    · rw [roots j hj] at h
      exact notMem_empty _ h
    · exact leaves c j hj h
  constructor
  · have fix : addNeighbours J (ancestors J (A ∪ B ∪ ∅)) ∅ A = A := by
      apply union_eq_left.mpr
      intro i hi
      obtain ⟨_,j,hj,he⟩ := (mem_filter.mp hi).2
      exact (noLeft hj he).elim
    simpa only [DSepDir,sdiff_empty,Function.iterate_fixed fix] using hd
  · have aux (m : ℕ) :
        Disjoint ((addNeighbours J (ancestors J (B ∪ A ∪ ∅)) ∅)^[m] B) A := by
      induction m with
      | zero => exact hd.symm
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        apply disjoint_left.mpr
        intro i hi ha
        rcases mem_union.mp hi with hi | hi
        · exact disjoint_left.mp ih hi ha
        · obtain ⟨_,j,_,he⟩ := (mem_filter.mp hi).2
          exact noRight ha he
    simpa only [DSepDir,sdiff_empty] using aux (Fintype.card ι)

/-- Delete every edge incident to S, leaving its variables as isolated
roots with arbitrary independent value spaces. -/
def eraseNodes {ι : Type} [DecidableEq ι] (J : Graph ι) (S : Finset ι) : Graph ι :=
  under (bar J S) S

theorem eraseNodes_sub {ι : Type} [DecidableEq ι] (J : Graph ι) (S : Finset ι) :
    (eraseNodes J S).Sub J := by
  intro i j hj
  have he := (mem_sdiff.mp hj).1
  by_cases h : i ∈ S
  · simp [bar,h] at he
  · simpa [bar,h] using he

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- Universal validity rules out an unblocked back-door connection that
survives deletion of every summed variable. This applies to all bindings,
including the outstanding nonempty reduced case. -/
theorem erased_roles_necessary_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under (eraseNodes G (R 2 ∪ R 3)) {t}) {t} {y} ∅ := by
  let J := eraseNodes G (R 2 ∪ R 3)
  have sub : J.Sub G := eraseNodes_sub _ _
  have ac : Acyclic J := SetTools.acyclic_subgraph hG sub
  have val : SetFormula.ValidAll J (F.bindSets R) t y :=
    fun card => (hv card).anti sub
  have dis : Disjoint (R 2) (insert t (R 3)) := by
    rw [disjoint_insert_right]
    exact ⟨(apart hr).2.1,hr.disjoint 2 3 (by decide)⟩
  have sep : DSep J (R 2) (insert t (R 3)) ∅ := by
    apply sep_isolated_set ?_ ?_ dis
    · intro i hi
      simp [J,eraseNodes,under,bar,mem_union_left (R 3) hi]
    · intro i j hj he
      exact (mem_sdiff.mp he).2 (mem_union_left _ hj)
  exact (independent_outer_necessary ac hr val sep).2

end

/-! Explicit construction of the nested condition after the ordinary
back-door exchange.  These lemmas include bindings with nonempty A. -/
namespace Context
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}

def finalRoles (t y : Fin n) (A : Finset (Fin n)) :
    Fin 5 → Finset (Fin n) := ![{t}, {y}, ∅, A, ∅]

theorem five (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  revert i
  decide

theorem insert_diff {A : Finset (Fin n)} {v : Fin n} (hv : v ∉ A) :
    insert v A \ {v} = A := by
  ext i
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h,he⟩
    exact h.resolve_left he
  · intro hi
    exact ⟨Or.inr hi, fun he => hv (he ▸ hi)⟩

theorem final_pre (A : Finset (Fin n))
    (hp : t ∉ ancestors G A) :
    GraphCond.PrunedBy C_1_1.sets D_1_1 n G (finalRoles t y A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    apply GraphCond.PrunedBy.base
    simp [C_1_1, Crit.sets, Crit.HoldsSets, finalRoles]
  | @insert v A hv ih =>
    have ha : t ∉ ancestors G A := fun h =>
      hp (Laws.ancestors_seed_mono G (subset_insert v A) h)
    have hh : t ∉ ancestors G {v} := fun h =>
      hp (Laws.ancestors_seed_mono G (singleton_subset_iff.mpr (mem_insert_self v A)) h)
    let Q := finalRoles t y (insert v A)
    have he : remove Q (1 : Fin 3) v = finalRoles t y A := by
      funext j
      rcases five j with rfl | rfl | rfl | rfl | rfl <;>
        simp [Q, finalRoles, remove, insert_diff hv]
    apply GraphCond.PrunedBy.step Q (1 : Fin 3) v (by simp [Q, finalRoles])
    · apply Or.inr
      have h1 := SetTools.sepEmpty G {v} A
      have h2 := SetTools.sepEmpty (bar G {t}) {v} (insert t A)
      simpa [D_1_1, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
        Q, finalRoles, isolateRole, remove, snoc5, insert_diff hv] using
        (show DSep G {v} ∅ A ∧
          ((¬ t ∈ ancestors G A ∧ ¬ t ∈ ancestors G {v}) ∨
            DSep G {v} {t} A) ∧
          DSep (bar G {t}) {v} ∅ (insert t A) from
          ⟨h1, Or.inl ⟨ha,hh⟩, h2⟩)
    · rw [he]
      exact ih ha

/-- Alternatively, every context variable leaves by outcome independence
in the graph with incoming treatment edges cut. -/
theorem final_outcome (A : Finset (Fin n))
    (hs : DSep (bar G {t}) {y} A {t}) :
    GraphCond.PrunedBy C_1_1.sets D_1_1 n G (finalRoles t y A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    apply GraphCond.PrunedBy.base
    simp [C_1_1, Crit.sets, Crit.HoldsSets, finalRoles]
  | @insert v A hv ih =>
    have ha : DSep (bar G {t}) {y} A {t} :=
      Laws.sep_subset hs Subset.rfl (subset_insert v A)
    have hh : DSep (bar G {t}) {y} {v} (insert t A) := by
      simpa [hv] using SetTools.sepMove hs (mem_insert_self v A)
    let Q := finalRoles t y (insert v A)
    have he : remove Q (1 : Fin 3) v = finalRoles t y A := by
      funext j
      rcases five j with rfl | rfl | rfl | rfl | rfl <;>
        simp [Q, finalRoles, remove, insert_diff hv]
    apply GraphCond.PrunedBy.step Q (1 : Fin 3) v (by simp [Q, finalRoles])
    · apply Or.inl
      simpa [D_1_1, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
        Q, finalRoles, isolateRole, remove, snoc5, insert_diff hv] using hh
    · rw [he]
      exact ih ha

/-- Choose all of A as observational context and all of B as the last
context of the ratio. Only the displayed separations and final pruning
are needed for the full nested condition. -/
theorem of_final {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (hty : DSep (under G {t}) {t} {y} (R 2 ∪ R 3))
    (hyb : DSep (bar G {t}) {y} (R 3) (insert t (R 2)))
    (hf : GraphCond.PrunedBy C_1_1.sets D_1_1 n G (finalRoles t y (R 2))) :
    H n G R := by
  have eqQ : regroup ![[0], [1], [2], [4], [3]] (isolateSet R 0 (R 2)) =
      ![{t}, {y}, ∅, R 2, R 3] := by
    funext j
    rcases five j with rfl | rfl | rfl | rfl | rfl <;>
      simp [regroup, roleUnion, isolateSet, snoc4, hr.treatment, hr.outcome]
  apply GraphCond.Pruned.base
  refine Or.inr ⟨R 2, Subset.rfl, ?_, ?_⟩
  · simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, isolateSet,
      snoc4, hr.treatment, hr.outcome] using
      (SetTools.sepEmpty G ({t} ∪ {y}) (R 3 ∪ R 2)).symm
  · rw [eqQ]
    apply GraphCond.PrunedBy.base
    refine Or.inr ⟨R 3, by simp, ?_, ?_⟩
    · simpa [W_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, isolateSet,
        snoc5, union_comm, union_left_comm, union_assoc] using
        (show DSep (under G {t}) {t} {y} (R 2 ∪ R 3) ∧
          DSep G {t} ∅ (R 2 ∪ R 3) ∧
          DSep (bar G {t}) {y} (R 3) (insert t (R 2)) ∧ DSep G ∅ (R 3) ∅ from
          ⟨hty, SetTools.sepEmpty _ _ _, hyb, (SetTools.sepEmpty _ _ _).symm⟩)
    · convert hf using 1
      funext j
      rcases five j with rfl | rfl | rfl | rfl | rfl <;>
        simp [regroup, roleUnion, isolateSet, snoc5, finalRoles]

/-- The ordinary adjustment branch is fully represented by H for sets. -/
theorem of_pre {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (hty : DSep (under G {t}) {t} {y} (R 2 ∪ R 3))
    (hyb : DSep (bar G {t}) {y} (R 3) (insert t (R 2)))
    (hp : t ∉ ancestors G (R 2)) : H n G R :=
  of_final hr hty hyb (final_pre _ hp)

/-- Outcome independence also finishes this branch, including contexts
that are descendants of the treatment. -/
theorem of_outcome {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (hty : DSep (under G {t}) {t} {y} (R 2 ∪ R 3))
    (hyb : DSep (bar G {t}) {y} (R 3) (insert t (R 2)))
    (hs : DSep (bar G {t}) {y} (R 2) {t}) : H n G R :=
  of_final hr hty hyb (final_outcome _ hs)

/-- Weak union with a whole set in the conditioning position. -/
theorem weak_union {X Y Z S : Finset (Fin n)} (h : DSep G X (Y ∪ Z) S) :
    DSep G X Y (Z ∪ S) := by
  exact ⟨SetTools.sepMoveDir h.1 (by ac_rfl) Subset.rfl subset_union_left subset_union_right,
    SetTools.sepMoveDir h.2 (by ac_rfl) subset_union_left Subset.rfl subset_union_right⟩

theorem isolated_given {J : Graph (Fin n)} {X Z : Finset (Fin n)}
    (root : J y = ∅) (leaf : ∀ i, y ∉ J i)
    (hd : Disjoint ({y} : Finset (Fin n)) (X ∪ Z)) : DSep J {y} X Z := by
  have hs : DSep J {y} (X ∪ Z) ∅ := sep_isolated_set
    (fun i hi => by obtain rfl := mem_singleton.mp hi; exact root)
    (fun i j hj => by obtain rfl := mem_singleton.mp hj; exact leaf i) hd
  simpa using weak_union hs

theorem isolated_subgraph {J : Graph (Fin n)} (sub : J.Sub G)
    (root : G y = ∅) (leaf : ∀ i, y ∉ G i)
    {X Z : Finset (Fin n)} (hd : Disjoint ({y} : Finset (Fin n)) (X ∪ Z)) :
    DSep J {y} X Z := by
  apply isolated_given ?_ (fun i h => leaf i (sub i h)) hd
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hh := sub y hi
  rw [root] at hh
  exact notMem_empty _ hh

/-- Isolated outcomes satisfy the proposed nested condition, even when
both summed sets are nonempty and reduced and contain descendants of T. -/
theorem of_isolated_outcome {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (root : G y = ∅) (leaf : ∀ i, y ∉ G i) : H n G R := by
  obtain ⟨hty,hta,htb,hya,hyb,hab⟩ := apart hr
  have subU : (under G {t}).Sub G := fun _ _ hi => (mem_sdiff.mp hi).1
  have subB : (bar G {t}).Sub G := by
    intro i j hi
    by_cases he : i = t
    · simp [bar, he] at hi
    · simpa [bar, he] using hi
  apply of_outcome hr
  · apply DSep.symm
    apply isolated_subgraph subU root leaf
    simp [Ne.symm hty, hya, hyb]
  · apply isolated_subgraph subB root leaf
    simp [Ne.symm hty, hya, hyb]
  · apply isolated_subgraph subB root leaf
    simp [Ne.symm hty, hya]

/-- A reduced binding needs only its context step, so the same case
also supplies the precise remaining obligation used by the main proof. -/
theorem isolated_reduced_step {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (red : Reduced G t y (R 2) (R 3))
    (root : G y = ∅) (leaf : ∀ i, y ∉ G i) :
    (GraphCond.via 0 W_1 ![[0], [1], [2], [4], [3]] H_1) n G R :=
  (reduced_H_iff hr red).mp (of_isolated_outcome hr root leaf)

/-- The outstanding reduced case may now be restricted to outcomes
that have at least one incident directed edge. -/
theorem necessary_of_incident_reduced
    (base : ∀ n (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → (R 2).Nonempty →
      (G y).Nonempty ∨ (∃ i, y ∈ G i) →
      (GraphCond.via 0 W_1 ![[0], [1], [2], [4], [3]] H_1) n G R) :
    Formula.SetNecessary F H := by
  classical
  apply necessary_of_nonempty_reduced
  intro n G hG R t y hr hv red ha
  by_cases incident : (G y).Nonempty ∨ (∃ i, y ∈ G i)
  · exact base n G hG R t y hr hv red ha incident
  · have root : G y = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun j hj => incident (Or.inl ⟨j,hj⟩))
    have leaf : ∀ i, y ∉ G i := fun i hi => incident (Or.inr ⟨i,hi⟩)
    exact isolated_reduced_step hr red root leaf

/-! A concrete reduced singleton example, checked by kernel reduction.
It illustrates why the final context removals are essential even if the
ordinary outer removals all fail. -/
def exampleGraph : Graph (Fin 4) := ![{3}, ∅, {0, 3}, ∅]
def exampleRoles : Fin 4 → Finset (Fin 4) := fun i => {i}

theorem example_acyclic : Acyclic exampleGraph := by
  refine ⟨![1, 0, 2, 0], ?_⟩
  decide +kernel

theorem example_binding : Binding exampleRoles 0 1 := by
  refine ⟨rfl,rfl,?_⟩
  intro i j hij
  simpa [exampleRoles] using hij

theorem example_reduced : Reduced exampleGraph 0 1 (exampleRoles 2) (exampleRoles 3) := by
  unfold Reduced
  decide +kernel

theorem example_condition : H 4 exampleGraph exampleRoles := by
  apply of_isolated_outcome example_binding rfl
  decide +kernel

end
end Context

/- Connected family tests for the product average, from the set proof of Shape13. -/
namespace ProductAverage
/-- The shape: (sum_{a, b} P(a) P(b) P(y | a, b, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.prob 1 {0, 2, 3}))))

/-- When a variable `C` may be removed, from A: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

set_option maxHeartbeats 1600000
section
private def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

private theorem inflate_iterate_fixed {n : ℕ}
    (step : Finset (Fin n) → Finset (Fin n))
    (hinflate : ∀ S, S ⊆ step S) (S : Finset (Fin n)) :
    step (step^[n] S) = step^[n] S := by
  classical
  let L := fun k : ℕ => step^[k] S
  have hinc (k : ℕ) : L k ⊆ L (k + 1) := by
    change _ ⊆ step^[k + 1] S
    rw [Function.iterate_succ_apply']
    exact hinflate _
  by_contra hn
  have hstrict (k : ℕ) (hk : k ≤ n) : (L k).card < (L (k + 1)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hinc k, ?_⟩
    intro he
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hfix : step (L k) = L k := by
      simpa only [L, Function.iterate_succ_apply'] using he.symm
    have hsame : L n = L k := calc
      L n = L (d + k) := congrArg L (hd.trans (Nat.add_comm k d))
      _ = L k := by
        change step^[d + k] S = L k
        rw [Function.iterate_add_apply]
        exact Function.iterate_fixed hfix d
    apply hn
    change step (L n) = L n
    rw [hsame, hfix]
  have hsize (k : ℕ) (hk : k ≤ n + 1) : k ≤ (L k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans_lt (hstrict k (Nat.le_of_succ_le_succ hk))
  have hmax : (L (n + 1)).card ≤ n := by simpa using Finset.card_le_univ (L (n + 1))
  exact Nat.not_succ_le_self n ((hsize (n + 1) le_rfl).trans hmax)

private theorem seed_mem_ancestors {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) : S ⊆ ancestors G S := by
  have h (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  simpa [ancestors] using h n

private theorem ancestors_parent_closed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using
      inflate_iterate_fixed (addParents G) (fun _ => Finset.subset_union_left) S
  rw [← hf]
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨i, hi, hj⟩

private theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) :
    i ∈ ancestors G S ↔ ∃ j ∈ S, Reach G i j := by
  refine ⟨?_, ?_⟩
  · have h (k : ℕ) {i : Fin n} (hi : i ∈ (addParents G)^[k] S) :
        ∃ j ∈ S, Reach G i j := by
      induction k generalizing i with
      | zero => exact ⟨i, hi, .refl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply'] at hi
        simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi
        rcases hi with hi | ⟨j, hj, hij⟩
        · exact ih hi
        · obtain ⟨u, hu, p⟩ := ih hj
          exact ⟨u, hu, p.head hij⟩
    simpa [ancestors] using fun hi => h n hi
  · rintro ⟨j, hj, p⟩
    exact Relation.ReflTransGen.head_induction_on p (seed_mem_ancestors G S hj)
      (fun he _ ih => ancestors_parent_closed G S ih he)

private theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reach G i j := by
  rw [mem_ancestors_iff_reaches]
  simp

private theorem reach_rank {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) : rank s ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hRank _ _ he).le

private theorem reach_rank_strict {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) (hsv : s ≠ v) : rank s < rank v := by
  cases p with
  | refl => exact (hsv rfl).elim
  | tail p he => exact (reach_rank hRank p).trans_lt (hRank _ _ he)

private theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reach G s v) :
    Reach (under G S) s v ∨ ∃ u ∈ S, Reach G s u ∧ Reach G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

private theorem reach_under_of_rank {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, rank v ≤ rank u ∨ rank u < rank s) :
    Reach (under G S) s v := by
  induction p with
  | refl => exact .refl
  | @tail i j p he ih =>
    have h := hRank j i he
    have hi : i ∉ S := by
      intro hi
      rcases hS i hi with hji | his
      · exact (not_lt_of_ge hji) h
      · exact (not_lt_of_ge (reach_rank hRank p)) his
    refine (ih (fun u hu => (hS u hu).imp_left (fun hju => h.le.trans hju))).tail ?_
    exact mem_sdiff.mpr ⟨he, hi⟩

private theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

private theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim

private theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

private theorem sum_drop_nonancestors {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {card : Fin n → ℕ} (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    (S D : Finset (Fin n)) (hS : ∀ i ∈ S, G i ⊆ S) (hD : D ⊆ S)
    (x : ∀ j, Fin (card j)) (U : Finset (Fin n)) (hU : Disjoint S U) :
    (∑ z ∈ off (D ∪ U) x, ∏ i ∈ S ∪ U, K i z (z i)) =
      ∑ z ∈ off D x, ∏ i ∈ S, K i z (z i) := by
  classical
  obtain ⟨rank, hrank⟩ := hG
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨m, hm, hmax⟩ := U.exists_max_image rank hne
    have hmS : m ∉ S := fun h => Finset.disjoint_left.mp hU h hm
    have hmD : m ∉ D := fun h => hmS (hD h)
    have hmfree : m ∉ D ∪ U.erase m := by simp [hmD]
    have hmprod : m ∉ S ∪ U.erase m := by simp [hmS]
    have hchild : ∀ i ∈ S ∪ U.erase m, m ∉ G i := by
      intro i hi he
      rcases mem_union.mp hi with hi | hi
      · exact hmS (hS i hi he)
      · exact (not_lt_of_ge (hmax i (mem_of_mem_erase hi))) (hrank i m he)
    have hself : m ∉ G m := fun he => (lt_irrefl _) (hrank m m he)
    have he (L : Finset (Fin n)) : L ∪ U = insert m (L ∪ U.erase m) := by
      rw [← union_insert, insert_erase hm]
    rw [he D, sum_off_insert hmfree, he S]
    have hterm (z : ∀ j, Fin (card j)) (u : Fin (card m)) :
        (∏ i ∈ insert m (S ∪ U.erase m), K i (Function.update z m u)
          (Function.update z m u i)) =
          K m z u * ∏ i ∈ S ∪ U.erase m, K i z (z i) := by
      rw [prod_insert hmprod, Function.update_self]
      congr 1
      · exact congrFun (hK m _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hself (e ▸ hj)) u z) u
      · apply prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (show i ≠ m from fun e => hmprod (e ▸ hi))]
        exact congrFun (hK i _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hchild i hi (e ▸ hj)) u z) (z i)
    simp only [hterm, ← sum_mul, hn, one_mul]
    exact ih _ (erase_ssubset hm) (hU.mono_right (erase_subset _ _))

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

private theorem ancestral (hG : Acyclic G)
    (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    {S : Finset (Fin n)} (hS : ∀ i ∈ S, G i ⊆ S)
    (Z : Finset (Fin n)) (hz : Z ⊆ S) (x : ∀ j, Fin (card j)) :
    marg (fun z => ∏ i, K i z (z i)) Z x =
      ∑ z ∈ off (S \ Z) x, ∏ i ∈ S, K i z (z i) := by
  have hu : S \ Z ∪ (univ \ S) = univ \ Z := by
    ext i
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    have hh : i ∈ Z → i ∈ S := fun h => hz h
    tauto
  have h := sum_drop_nonancestors hG K hK hn S (S \ Z) hS sdiff_subset x (univ \ S)
    (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  rw [hu, show S ∪ (univ \ S) = univ by ext; simp] at h
  rw [← h]
  unfold marg off
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp

private theorem off_sub {S Z : Finset (Fin n)} {x z : ∀ j, Fin (card j)} :
    z ∈ off (S \ Z) x ↔ (∀ i ∉ S, z i = x i) ∧ (∀ i ∈ Z, z i = x i) := by
  simp only [off, mem_filter, mem_univ, true_and, mem_sdiff, not_and_or, not_not,
    or_imp, forall_and]

-- Sum away all factors outside the ancestral set. To cross-multiply the
-- conditional probabilities, interchange the X component between two
-- assignments that agree on Z. Each family of parents together with its
-- child is a clique, so the product of their two factors is preserved.
private theorem globalMarkov (hG : Acyclic G)
    (M : Model G (fun i => Fin (card i))) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) (x : ∀ j, Fin (card j)) :
    cond M.joint X (Y ∪ Z) x = cond M.joint X Z x := by
  classical
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hs : X ∪ Y ∪ Z ⊆ S := seed_mem_ancestors _ _
  have hc : ∀ i ∈ S, G i ⊆ S := fun i hi j hj => ancestors_parent_closed G _ hi hj
  have hr : L R = R := inflate_iterate_fixed L (fun _ => subset_union_left) _
  have hx : X \ Z ⊆ R := by
    have hh (k : ℕ) : X \ Z ⊆ L^[k] (X \ Z) := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact hh n
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  have closed {i j : Fin n} (hi : i ∈ R) (hj : j ∉ Z) (he : moralAdj G S i j) :
      j ∈ R := by
    rw [← hr]
    simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨hj, i, hi, he⟩
  have cell (i : Fin n) (hi : i ∈ S) :
      (∀ j ∈ insert i (G i), j ∉ Z → j ∈ R) ∨
      (∀ j ∈ insert i (G i), j ∉ Z → j ∉ R) := by
    by_cases hh : ∃ j ∈ insert i (G i), j ∉ Z ∧ j ∈ R
    · obtain ⟨j, hj, _, hjr⟩ := hh
      left
      intro k hk hkz
      by_cases he : j = k
      · exact he ▸ hjr
      apply closed hjr hkz
      have hu : insert i (G i) ⊆ S := insert_subset hi (hc i hi)
      refine ⟨hu hj, hu hk, ?_⟩
      rcases mem_insert.mp hj with rfl | hj <;> rcases mem_insert.mp hk with rfl | hk
      · exact (he rfl).elim
      · exact Or.inl hk
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr ⟨i, hi, hj, hk⟩)
    · exact Or.inr fun j hj hjz hjr => hh ⟨j, hj, hjz, hjr⟩
  have hm := fun U hu => ancestral hG M.cpt M.local_ M.norm hc U hu x
  unfold cond
  apply (div_eq_div_iff (positive_margin M _ _).ne' (positive_margin M _ _).ne').2
  rw [mul_comm (marg M.joint (X ∪ Z) x)]
  unfold Model.joint
  rw [hm _ (by rw [← union_assoc]; exact hs), hm Z (subset_union_right.trans hs),
      hm (Y ∪ Z) (by rw [union_assoc] at hs; exact subset_union_right.trans hs),
      hm (X ∪ Z) (union_subset_union (subset_union_left (s₁ := X) (s₂ := Y)) (Subset.refl Z) |>.trans hs),
      sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product']
  let mix (u v : ∀ i, Fin (card i)) (i : Fin n) := if i ∈ R then v i else u i
  let swap (p : (∀ i, Fin (card i)) × (∀ i, Fin (card i))) :=
    (mix p.1 p.2, mix p.2 p.1)
  have hinv (p : (∀ i, Fin (card i)) × (∀ i, Fin (card i))) : swap (swap p) = p := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ R <;> simp [swap, mix, hi]
  have same {u v : ∀ i, Fin (card i)} {i : Fin n}
      (h : u i = x i) (g : v i = x i) : mix u v i = x i := by simp [mix, h, g]
  have forX {u v : ∀ i, Fin (card i)} (hu : ∀ i ∈ Z, u i = x i)
      (hv : ∀ i ∈ X, v i = x i) (i : Fin n) (hi : i ∈ X) : mix u v i = x i := by
    by_cases hz : i ∈ Z
    · exact same (hu i hz) (hv i hi)
    · simp [mix, hx (mem_sdiff.mpr ⟨hi, hz⟩), hv i hi]
  have forY {u v : ∀ i, Fin (card i)} (hu : ∀ i ∈ Y, u i = x i)
      (hv : ∀ i ∈ Z, v i = x i) (i : Fin n) (hi : i ∈ Y) : mix u v i = x i := by
    by_cases hz : i ∈ Z
    · exact same (hu i hi) (hv i hz)
    · have h : i ∉ R := fun hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi, hz⟩)
      simp [mix, h, hu i hi]
  refine Finset.sum_nbij' swap swap ?_ ?_ (fun p _ => hinv p) (fun p _ => hinv p) ?_
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨hu,hux,huy,huz⟩,hv,hvz⟩ := h
    exact ⟨⟨fun i hi => same (hu i hi) (hv i hi), forY huy hvz,
      fun i hi => same (huz i hi) (hvz i hi)⟩, fun i hi => same (hv i hi) (hu i hi),
      forX hvz hux, fun i hi => same (hvz i hi) (huz i hi)⟩
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨hu,huy,huz⟩,hv,hvx,hvz⟩ := h
    exact ⟨⟨fun i hi => same (hu i hi) (hv i hi), forX huz hvx, forY huy hvz,
      fun i hi => same (huz i hi) (hvz i hi)⟩, fun i hi => same (hv i hi) (hu i hi),
      fun i hi => same (hvz i hi) (huz i hi)⟩
  · rintro ⟨u,v⟩ h
    simp only [mem_product, off_sub, mem_union, or_imp, forall_and, swap] at h ⊢
    obtain ⟨⟨_,_,_,huz⟩,_,hvz⟩ := h
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have loc (u v : ∀ j, Fin (card j)) (huv : ∀ j ∈ insert i (G i), u j = v j) :
        M.cpt i u (u i) = M.cpt i v (v i) := by
      rw [M.local_ i u v (fun j hj => huv j (mem_insert_of_mem hj)), huv i (mem_insert_self _ _)]
    rcases cell i hi with hi | hi
    · rw [mul_comm]
      congr 1 <;> apply loc <;> intro j hj <;> by_cases hz : j ∈ Z
      all_goals first | simp [mix, huz j hz, hvz j hz] | simp [mix, hi j hj hz]
    · congr 1 <;> apply loc <;> intro j hj <;> by_cases hz : j ∈ Z
      all_goals first | simp [mix, huz j hz, hvz j hz] | simp [mix, hi j hj hz]

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A ∅ z * (cond P B ∅ z * cond P {y} (insert t (A ∪ B)) z)

private theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score, ← insert_eq]
  unfold off
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp only [mem_filter]

private theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

private theorem chain (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    (v : Fin n) (x : ∀ i, Fin (card i)) :
    cond M.joint (insert v S) H x =
      cond M.joint {v} (S ∪ H) x * cond M.joint S H x := by
  simp only [cond, ← insert_eq, insert_union]
  rw [div_mul_div_cancel₀ (positive_margin M _ x).ne']

private theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

private theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t B) {v} A ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ (∅ : Finset (Fin n)) := notMem_empty _
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint hb (notMem_empty v), insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ ∅) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      simpa [union_comm,union_left_comm,union_assoc] using (globalMarkov hG M hd.symm w).symm
    simp only [chain M A ∅ v, he, const_cond M.joint ha vt]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul]
    rw [sum_cond_added _ _ _ ha vt]

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G (insert t A) {v} B ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]

  have vt : v ∉ (∅ : Finset (Fin n)) := notMem_empty _
  have vn : v ∉ insert t (A ∪ B) := by simp [ht,ha,hb]
  unfold score
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [const_cond M.joint ha vt, insert_comm t v]
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (B ∪ ∅) w = cond M.joint {v} (insert t (A ∪ B)) w := by
      simpa [union_comm,union_left_comm,union_assoc] using (globalMarkov hG M hd.symm w).symm
    simp only [chain M B ∅ v, he, const_cond M.joint hb (notMem_empty v)]
    rw [← tot M {y} (insert t (A ∪ B)) hyv vn z, mul_sum, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v (insert t (A ∪ B))) w =
        cond M.joint {y} (insert t (A ∪ B)) w := globalMarkov hG M hd w
    simp only [he,const_cond M.joint hyv vn, ← sum_mul, ← mul_sum]
    rw [sum_cond_added _ _ _ hb (notMem_empty v)]

variable {R : Fin 4 → Finset (Fin n)}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G (insert t (R 3)) {v} (R 2 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (insert t (R 2)) {v} (R 3 \ {v}) ∨ DSep G {y} {v} (insert t ((R 2) ∪ (R 3 \ {v}))) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

-- Both alternatives for each of the two roles give equality for every
-- model, even when the set left after deleting the variable is empty.
theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr i v)]
  obtain ⟨_,hta,htb,hya,hyb,hab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delA hG M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hv)
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) ((dropA_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delB hG M (disjoint_left.mp hab.symm hv) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G (insert t B) {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ DSep G (insert t A) {v} (B \ {v}) ∧ ¬ DSep G {y} {v} (insert t (A ∪ (B \ {v}))))

private theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    (remove R i v 2).card + (remove R i v 3).card < (R 2).card + (R 3).card := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change (Function.update R 2 (R 2 \ {v}) 2).card +
      (Function.update R 2 (R 2 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_right (card_erase_lt_of_mem hv) _
  · change v ∈ R 3 at hv
    change (Function.update R 3 (R 3 \ {v}) 2).card +
      (Function.update R 3 (R 3 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hv) _

end Sets
private def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

private theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

private theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

private theorem agree_anti {n : ℕ} {card : Fin n → ℕ}
    {S D : Finset (Fin n)} (h : S ⊆ D) (z : ∀ i, Fin (card i)) :
    agree D z ⊆ agree S z :=
  fun _ hw => mem_agree.mpr (fun i hi => mem_agree.mp hw i (h hi))

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private theorem weight_sum (P : (∀ i, Fin (card i)) → ℝ) (hp : ∀ w, 0 < P w)
    (ha : t ∉ A) (hab : Disjoint A B) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) z, cond P A ∅ w * cond P B ∅ w = 1 := by
  classical
  have hpos (H : Finset (Fin n)) : 0 < marg P H z := marg_pos (fun w => (hp w).le) H (hp z)
  induction A using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) : cond P ∅ ∅ w = 1 := by
      simp only [cond, empty_union]
      exact div_self (marg_pos (fun v => (hp v).le) _ (hp w)).ne'
    simp only [he, one_mul, empty_union]
    clear he hab
    induction B using Finset.induction_on with
    | empty => simp [off_empty, cond, (hpos ∅).ne']
    | @insert v B hv ih =>
      rw [sum_off_insert hv]
      simp only [sum_cond_added P B ∅ hv (notMem_empty _)]
      exact ih
  | @insert v A hv ih =>
    rw [disjoint_insert_left] at hab
    have hvt : v ≠ t := by rintro rfl; exact ha (mem_insert_self _ _)
    rw [insert_union, sum_off_insert (by simp [hv,hab.1])]
    simp only [const_cond P hab.1 (notMem_empty v), ← sum_mul,
      sum_cond_added P A ∅ hv (notMem_empty _)]
    exact ih (fun h => ha (mem_insert_of_mem h)) hab.2

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

private theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
    (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (he : ∀ c ∈ ancestors G (X ∪ Y ∪ Z),
      ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j)) :
    DSep G X Y Z := by
  have step (A : Finset (Fin n)) (h : A = ancestors G (X ∪ Y ∪ Z))
      (i j : Fin n) (hi : i ∉ Z) (hj : j ∉ Z) (e : moralAdj G A i j) : P i ↔ P j := by
    subst A
    rcases e with ⟨iA,jA,hji|hij|⟨c,hc,hic,hjc⟩⟩
    · exact he i iA i (mem_insert_self _ _) hi j (mem_insert_of_mem hji) hj
    · exact he j jA i (mem_insert_of_mem hij) hi j (mem_insert_self _ _) hj
    · exact he c hc i (mem_insert_of_mem hic) hi j (mem_insert_of_mem hjc) hj
  have inv (U V : Finset (Fin n)) (h : U ∪ V = X ∪ Y)
      (k : ℕ) (i : Fin n)
      (hi : i ∈ (addNeighbours G (ancestors G (U ∪ V ∪ Z)) Z)^[k] (U \ Z)) :
      i ∉ Z ∧ ∃ u ∈ U, (P u ↔ P i) := by
    induction k generalizing i with
    | zero =>
      obtain ⟨hu,hz⟩ := mem_sdiff.mp hi
      exact ⟨hz, i, hu, Iff.rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply', addNeighbours,mem_union,mem_filter,mem_univ,
        true_and] at hi
      rcases hi with hi | ⟨hz,j,hj,he⟩
      · exact ih i hi
      obtain ⟨hjz,u,hu,hp⟩ := ih j hj
      exact ⟨hz,u,hu,hp.trans (step _ (by rw [h]) j i hjz hz he)⟩
  constructor
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv X Y rfl _ i hi
    exact hy i (mem_sdiff.mp hj).1 (hp.mp (hx u hu))
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv Y X (union_comm _ _) _ i hi
    exact hy u hu (hp.mpr (hx i (mem_sdiff.mp hj).1))

-- Elementary interpolation on a line of conditional probability tables.
private def Degree : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ a, ∃ g, Degree k g ∧ ∀ x, f x - f a = (x-a)*g x

private theorem deg_const (k : ℕ) (c : ℝ) : Degree k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact fun _ => ⟨_,ih 0,fun _ => by ring⟩

private theorem deg_succ {k : ℕ} {f : ℝ → ℝ} (h : Degree k f) : Degree (k+1) f := by
  induction k generalizing f with
  | zero =>
    exact fun a => ⟨_,deg_const 0 0,fun x => by rw [h x a]; ring⟩
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := h a
    exact ⟨g,ih hg,e⟩

private theorem deg_mono {k l : ℕ} {f : ℝ → ℝ} (h : Degree k f) (e : k ≤ l) :
    Degree l f := by
  induction e with
  | refl => exact h
  | step _ ih => exact deg_succ ih

private theorem deg_add {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g) :
    Degree k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ k ih =>
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    refine ⟨_,ih hp hq,fun x => ?_⟩
    rw [mul_add,← ep,← eq]
    ring

private theorem deg_scale {k : ℕ} {f : ℝ → ℝ} (hf : Degree k f) (c : ℝ) :
    Degree k (fun x => c * f x) := by
  induction k generalizing f with
  | zero => exact fun x y => congrArg (c * ·) (hf x y)
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := hf a
    refine ⟨_,ih hg,fun x => ?_⟩
    rw [← mul_sub, e]
    ring

private theorem deg_mul {k l : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree l g) :
    Degree (k+l) (fun x => f x * g x) := by
  induction k generalizing f with
  | zero =>
    rw [zero_add, show (fun x => f x * g x) = (fun x => f 0 * g x) from
      funext (fun x => congrArg (· * g x) (hf x 0))]
    exact deg_scale hg _
  | succ k ih =>
    rw [Nat.succ_add]
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := deg_succ hg a
    refine ⟨_,deg_add (ih hp) (deg_mono (deg_scale hq (f a)) (by omega)),fun x => ?_⟩
    change f x * g x - f a * g a = (x-a)*(p x * g x + f a * q x)
    rw [mul_add, ← mul_assoc, ← ep, mul_left_comm (x-a) (f a), ← eq]
    ring

private theorem deg_eq {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g)
    {b : ℝ} (hb : 0 < b) (h : ∀ x, 0 < x → x < b → f x = g x) : f = g := by
  induction k generalizing f g b with
  | zero =>
    funext x
    exact (hf x (b/2)).trans ((h _ (half_pos hb) (half_lt_self hb)).trans (hg _ _))
  | succ k ih =>
    let a := b/2
    have ha := h a (half_pos hb) (half_lt_self hb)
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    have he : p = q := by
      apply ih hp hq (half_pos hb)
      intro x hx hxa
      apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_lt hxa))
      rw [← ep,← eq,ha,h x hx (hxa.trans (half_lt_self hb))]
    funext x
    exact sub_left_inj.mp (by rw [← ha] at eq; rw [ep x, eq x, he] :
      f x - f a = g x - f a)

private def Pol (f : ℝ → ℝ) := ∃ k, Degree k f

private theorem pol_add {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z + g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,deg_add (deg_mono hk (by omega)) (deg_mono hl (by omega))⟩

private theorem pol_mul {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z * g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨_,deg_mul hk hl⟩

private theorem pol_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 0) from ⟨0,deg_const 0 0⟩)
  | insert i S hi ih => simp only [sum_insert hi]; exact pol_add (h i) ih

private theorem pol_prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 1) from ⟨0,deg_const 0 1⟩)
  | insert i S hi ih => simp only [prod_insert hi]; exact pol_mul (h i) ih

private theorem interpolate_sum {ι : Type} (S : Finset ι)
    (f g : ι → ℝ → ℝ) (q : ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hq : Pol q) (hn : ∀ i, ∀ z, 0 < z → z ≤ 1 → 0 < g i z)
    {b : ℝ} (hb : 0 < b) (hle : b ≤ 1)
    (h : ∀ z, 0 < z → z < b → ∑ i ∈ S, f i z / g i z = q z) :
    ∑ i ∈ S, f i 1 / g i 1 = q 1 := by
  classical
  let F (z : ℝ) := ∑ i ∈ S, f i z * ∏ j ∈ S.erase i, g j z
  let G (z : ℝ) := ∏ i ∈ S, g i z
  have eq (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
      F z = (∑ i ∈ S, f i z / g i z) * G z := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    unfold G
    rw [← mul_prod_erase _ _ hi, ← mul_assoc, div_mul_cancel₀ _ (hn i z hz hz').ne']
  have hp : Pol F := pol_sum S (fun i x => f i x * ∏ j ∈ S.erase i, g j x)
    (fun i => pol_mul (hf i) (pol_prod _ _ hg))
  obtain ⟨k,hk⟩ := hp
  obtain ⟨l,hl⟩ := pol_mul hq (pol_prod S g hg)
  have e : F = fun z => q z * G z := by
    apply deg_eq (deg_mono hk (show k ≤ k+l by omega)) (deg_mono hl (by omega)) hb
    intro z hz hz'
    rw [eq z hz (hz'.le.trans hle), h z hz hz']
  have hG : 0 < G 1 := prod_pos (fun i _ => hn i 1 zero_lt_one le_rfl)
  exact mul_right_cancel₀ hG.ne' ((eq 1 zero_lt_one le_rfl).symm.trans (congrFun e 1))

end Obstacles

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- Testing the formula against any real function of the outcome.
private theorem test_marginal (P : (∀ i, Fin (card i)) → ℝ)
    (y : Fin n) (g : Fin (card y) → ℝ) (hy : y ∉ A)
    (z : ∀ i, Fin (card i)) :
    ∑ v, g v * marg P (insert y A) (Function.update z y v) =
      marg (fun w => g (w y) * P w) A z := by
  classical
  simp only [marg, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have e (v : Fin (card y)) : (∀ i ∈ insert y A, w i = Function.update z y v i) ↔
      w y = v ∧ (∀ i ∈ A, w i = z i) := by
    simp only [forall_mem_insert,Function.update_self]
    exact and_congr_right fun _ => forall₂_congr fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hy)]
  simp only [e, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

private theorem weighted_valid (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
          (marg M.joint (insert y (insert t (R 2 ∪ R 3))) (Function.update z y v) /
            marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [eval_score hr,score,Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    rw [insert_empty,← e]
    apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simp [Function.update_of_ne h,hz i hi]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simpa [Function.update_of_ne h] using hz i hi
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      simp [← h]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      rw [Function.update_self] at h
      simp [← h]
    · intro z _
      have cm (S H) (h : y ∉ S ∪ H) :
          cond M.joint S H (Function.update z y v) = cond M.joint S H z :=
        cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      rw [cm (R 2) _ (by simp [ya]),cm (R 3) _ (by simp [yb])]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (insert t (R 2 ∪ R 3)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi yn) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g yn z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem test_transfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n))
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z))) =
      if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2 ∪ R 3)) z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2 ∪ R 3)) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]

    by_cases ht : Disjoint H D
    case neg =>
      rw [show goal = 0 by simp [goal, ht], mul_zero]
      apply sum_eq_zero
      intro J hJ
      have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
        (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
      have h := congrArg ((1-s)^J.card * ·) (target J dj (by rintro rfl; contradiction))
      simp only [mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,ite_eq_left ht,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    intro J hJ ne
    have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let d : Finset (Fin n) := ∅
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (insert t (a ∪ b)) z)
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring
  have frac (z s) :
      numer z s / denom z s = cond (P s) a d z *
        (cond (P s) b ∅ z * (q z / marg (P s) (insert t (a ∪ b)) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := weighted_valid hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b ∅ z * (_ / marg (P s) (insert t (a ∪ b)) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

-- A set of marked tables, connected by arrows whose tails are outside
-- the conditioning set A. Each of these arrows will get an independent sign.
structure Network (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

private noncomputable def signs (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2 then bit e.1 e.2 else (1 : ℝ)))

private theorem signs_prod (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem sign_cut {E : Finset (Fin n × Fin n)}
    {bit bit' : Fin n → Fin n → ℝ} {i j : Fin n} (S : Finset (Fin n))
    (e : (i,j) ∈ E) (cut : ¬ (i ∈ S ↔ j ∈ S))
    (diff : bit' i j = -bit i j)
    (same : ∀ a b, (a,b) ≠ (i,j) → bit' a b = bit a b) :
    (∏ k ∈ S, signs E bit' k) = -(∏ k ∈ S, signs E bit k) := by
  rw [signs_prod,signs_prod,← mul_prod_erase _ _ e,← mul_prod_erase _ _ e]
  let z (b : Fin n → Fin n → ℝ) (u : Fin n × Fin n) :=
    (if u.1 ∈ S then b u.1 u.2 else 1) * (if u.2 ∈ S then b u.1 u.2 else 1)
  have eq : ∏ u ∈ E.erase (i,j), z bit' u = ∏ u ∈ E.erase (i,j), z bit u := by
    refine prod_congr rfl fun u hu => ?_
    unfold z
    rw [same _ _ (ne_of_mem_erase hu)]
  change z bit' (i,j) * (∏ u ∈ E.erase (i,j), z bit' u) =
    -(z bit (i,j) * (∏ u ∈ E.erase (i,j), z bit u))
  rw [eq,← neg_mul]
  congr 1
  simp only [z,diff]
  split_ifs <;> first | ring1 | tauto

private abbrev Shade (n : ℕ) := Fin n → Bool
private abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

variable {m : ℕ}
private noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
private noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
private noncomputable def tint (v : Colors n m) (j : Fin n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
private noncomputable def toggle (v : Colors n m) (j : Fin n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
private theorem toggled (v : Colors n m) (j : Fin n) :
    toggle (toggle v j) j = v ∧ core (toggle v j) = core v ∧
    tint (toggle v j) j = -tint v j ∧
    (∀ i, i ≠ j → tint (toggle v j) i = tint v i) := by
  simp only [toggle,core,tint,Equiv.symm_apply_apply,Function.update_self,
    Function.update_idem,Bool.not_not,Function.update_eq_self,Prod.mk.eta,
    Equiv.apply_symm_apply,true_and]
  constructor
  · cases ((paint n m).symm v).2 j <;> simp
  intro i hi
  rw [Function.update_of_ne hi]

private abbrev Scene (n m : ℕ) := Fin n → Colors n m

private noncomputable def reverseBit (w : Scene n m) (i j : Fin n) : Scene n m :=
  Function.update w i (toggle (w i) j)

private theorem reverse_prop (w : Scene n m) (i j : Fin n) :
    reverseBit (reverseBit w i j) i j = w ∧ core ∘ reverseBit w i j = core ∘ w ∧
    tint (reverseBit w i j i) j = -tint (w i) j ∧
    (∀ a b, (a,b) ≠ (i,j) → tint (reverseBit w i j a) b = tint (w a) b) := by
  have h := toggled (w i) j
  simp only [reverseBit,Function.update_self,Function.update_idem,h.1,Function.update_eq_self]
  refine ⟨trivial,?_,h.2.2.1,?_⟩
  · funext a
    by_cases e : a = i
    · subst a; simp [h.2.1]
    simp [e]
  intro a b ne
  by_cases e : a = i
  · subst a
    rw [Function.update_self]
    exact h.2.2.2 b (fun e => ne (by rw [e]))
  rw [Function.update_of_ne e]

private theorem vanish {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (u : ι → ι) (inv : ∀ w, u (u w) = w) (mem : ∀ w ∈ s, u w ∈ s)
    (neg : ∀ w, f (u w) = -f w) : ∑ w ∈ s, f w = 0 := by
  apply sum_involution (fun w _ => u w)
  · intro w _; rw [neg]; ring
  · intro w _ h e
    have he := neg w
    rw [e] at he
    exact h (by linarith)
  · exact mem
  · exact fun w _ => inv w

private noncomputable def marked (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

private theorem marked_prod (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold marked
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem marked_all (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, marked N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [marked_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

private theorem not_loop (hG : Acyclic G) (N : Network G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

private theorem marked_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Network G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, marked N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [marked,ni]),mul_zero]
  have nt (i) (h : i ∈ N.H) := h
  by_cases ys : y ∈ S
  · have h : ∃ e ∈ N.E, ¬ (e.1 ∈ S ↔ e.2 ∈ S) := by
      by_contra hn
      exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,n⟩)
    obtain ⟨⟨i,j⟩,e,cut⟩ := h
    have ia : i ∉ A := (N.edge _ e).2.2.1
    have it : i ∈ N.H := nt i (N.edge _ e).1
    apply vanish D _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) (hD i ia it j)
    intro w
    have r := reverse_prop w i j
    have yy : (y,y) ≠ (i,j) := fun h => not_loop hG N y (h.symm ▸ e)
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP i ia it, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt y)
    intro w
    have r := reverse_prop w y y
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP y hy yt, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => not_loop hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

private theorem marked_local (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    marked N K i w = marked N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold marked
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

private theorem marked_bound (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ marked N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |marked N K i w| ≤ 1 from ?_)).1
  unfold marked
  split
  · rw [abs_mul,abs_mul]
    have h : |signs N.E (tint ∘ w) i| = 1 := by
      unfold signs
      rw [show ∀ (s : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℝ), |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s h ih => rw [prod_insert h,prod_insert h,abs_mul,ih]]
      apply prod_eq_one
      intro e _
      rw [abs_mul]
      split_ifs <;> simp [abs]
    rw [h]
    split <;> simpa [abs] using bound i (core ∘ w)
  · simp

private noncomputable def wide (M : Model G (fun _ => Fin m)) :
    Model G (fun _ => Colors n m) where
  cpt i w v := M.cpt i (core ∘ w) (core v) / Fintype.card (Shade n)
  local_ i w w' h := by rw [M.local_ _ (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  pos i w v := div_pos (M.pos _ _ _) (Nat.cast_pos.mpr Fintype.card_pos)
  norm i w := by
    rw [← (paint n m).sum_comp, Fintype.sum_prod_type]
    have h : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,M.norm]

private theorem core_update (w : Scene n m) (i : Fin n) (v : Colors n m) :
    core ∘ Function.update w i v = Function.update (core ∘ w) i (core v) := by
  funext j
  by_cases e : j = i <;> simp [e]

private theorem marked_norm (hG : Acyclic G) (N : Network G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * marked N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [marked,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [marked,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
    rw [← (paint n m).sum_comp,Fintype.sum_prod_type]
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul]
    have nn := norm i hi ha.1 (core ∘ w)
    have hs : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [← zero_mul (signs N.E (tint ∘ w) i),← nn,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hs]
  obtain ⟨j,hj⟩ : ∃ j, (i = y ∧ j = y) ∨ ((i,j) ∈ N.E ∧ i ≠ y) := by
    by_cases e : i = y
    · exact ⟨y,Or.inl ⟨e,rfl⟩⟩
    obtain ⟨j,h⟩ := N.exit i hi (fun h => ha ⟨h,e⟩) e
    exact ⟨j,Or.inr ⟨h,e⟩⟩
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  let z := Function.update w i v
  have eq : Function.update w i (toggle v j) = reverseBit z i j := by simp [reverseBit,z]
  have h := reverse_prop z i j
  have wideeq : (wide M).cpt i w (toggle v j) = (wide M).cpt i w v := by
    simp only [wide,(toggled v j).2.1]
  rw [wideeq,eq]
  change _ = -(_ * marked N K i z)
  simp only [marked,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => not_loop hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => not_loop hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

private noncomputable def tagSet (S : Finset (Fin n)) : Finset (Fin n → Shade n) :=
  univ.filter fun b => ∀ i ∈ S, b i = fun _ => false

private theorem expand_sum (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ agree S x, f (core ∘ z)) =
      ((tagSet S).card : ℝ) * marg f S (core ∘ x) := by
  classical
  let enc := paint n m
  let tag (z : Scene n m) (i : Fin n) := (enc.symm (z i)).2
  let pack (w : Fin n → Fin m) (b : Fin n → Shade n) (i : Fin n) :=
    enc (w i,if i ∈ S then tag x i else b i)
  let unpack (z : Scene n m) (i : Fin n) := if i ∈ S then (fun _ => false) else tag z i
  have cp (w b) : core ∘ pack w b = w := by funext i; simp [core,pack,enc]
  rw [marg_eq_agree,← nsmul_eq_mul,← sum_const,← sum_product']
  apply sum_nbij' (fun z => (unpack z,core ∘ z)) (fun p => pack p.2 p.1)
  · intro z hz
    refine mem_product.mpr ⟨by simp [tagSet,unpack]; intros; simp_all,?_⟩
    exact mem_agree.mpr fun i hi => congrArg core (mem_agree.mp hz i hi)
  · intro p hp
    refine mem_agree.mpr fun i hi => ?_
    have h : p.2 i = core (x i) := mem_agree.mp (mem_product.mp hp).2 _ hi
    simp [pack,h,hi,tag,core,enc]
  · intro z hz
    funext i
    by_cases h : i ∈ S
    · simp [pack,h,tag,core,enc,mem_agree.mp hz i h]
    · simp [pack,h,tag,core,enc,unpack]
  · intro p hp
    refine Prod.ext ?_ (cp _ _)
    funext i
    have ht := (mem_product.mp hp).1
    simp only [tagSet,mem_filter,mem_univ,true_and] at ht
    by_cases h : i ∈ S
    · exact (ite_eq_left h).trans (ht i h).symm
    simp [unpack,tag,pack,h]
  · intro z _; rfl

private theorem wide_marg (M : Model G (fun _ => Fin m)) (S : Finset (Fin n))
    (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    marg (fun z => (wide M).joint z * f (core ∘ z)) S x =
      ((tagSet S).card / (Fintype.card (Shade n) : ℝ)^n) *
      marg (fun z => M.joint z * f z) S (core ∘ x) := by
  rw [marg_eq_agree,div_mul_eq_mul_div,← expand_sum, sum_div]
  apply sum_congr rfl
  intro w _
  simp only [wide,Model.joint,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div]
  rfl

private theorem expand_off (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off S x, f (core ∘ z)) =
      ((tagSet Sᶜ).card : ℝ) * ∑ z ∈ off S (core ∘ x), f z := by
  have h := expand_sum Sᶜ x f
  simpa [agree,off,marg] using h

private theorem projected_do (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (x : Scene n m) (D : Finset (Fin n)) (f : (Fin n → Fin m) → ℝ) :
    (∑ z, (wide M).doJoint D x z * f (core ∘ z)) =
      ∑ z, M.doJoint D (core ∘ x) z * f z := by
  let W := univ \ D
  let c := (tagSet D).card / (Fintype.card (Shade n) : ℝ)^W.card
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z, (wide M).doJoint D x z * g (core ∘ z)) =
        c * ∑ z, M.doJoint D (core ∘ x) z * g z := by
    let h (z : Fin n → Fin m) := (∏ i ∈ W, M.cpt i z (z i)) * g z
    have eq : (∑ z, M.doJoint D (core ∘ x) z * g z) = marg h D (core ∘ x) := by
      simp only [Model.doJoint,marg,h,W,sum_filter,ite_mul,zero_mul]
    rw [eq]
    unfold c
    rw [div_mul_eq_mul_div,← expand_sum,sum_div]
    simp only [wide,Model.doJoint,prod_div_distrib,prod_const,agree,sum_filter,h,W,
      ite_mul,zero_mul,div_mul_eq_mul_div]
    rfl
  have one := expand (fun _ => 1)
  simp only [mul_one, Model.sum_doJoint _ hG] at one
  rw [expand,← one,one_mul]

private theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
      (cond (wide M).joint B ∅ z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
      (cond M.joint B ∅ z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ ∅) / r ∅) * (r (B ∪ ∅) / r ∅) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
        (cond (wide M).joint B ∅ z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
        (cond M.joint B ∅ z * g z) := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [wc,wc]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,weight_sum _ (joint_pos _) ha hab] at one
  rw [expand,← one,one_mul]

/-- A family of necessary moment identities, indexed by connected sets
of tables in the outcome component. K is arbitrary on internal nodes
and conditionally centered at the marked nodes in V. If the treatment
is marked, the corresponding term under intervention is zero. -/
theorem network_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t (R 2 ∪ R 3)) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z))) =

      if t ∈ N.H then 0 else ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨ty,ta,_,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (insert t (R 2 ∪ R 3)) := by simp [Ne.symm ty,ya',yb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  let D : Finset (Fin n) := {t}
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := rfl
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i ni it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun h => ni (mem_insert.mpr (Or.inl (mem_singleton.mp h)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := test_transfer hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2 ∪ R 3)) u / marg (wide M).joint (insert t (R 2 ∪ R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) (core ∘ u) / marg M.joint (insert t (R 2 ∪ R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2 ∪ R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) v /
    marg M.joint (insert t (R 2 ∪ R 3)) v),zx] at e

  simpa only [D,disjoint_singleton_right,ite_not] using e
-- Products of tests permit a different coordinate to center each marked row.
private abbrev Vec (n m : ℕ) := Fin n → Fin m

private structure Test (G : Graph (Fin n)) where
  k : ℕ
  M : Model G (fun _ => Fin k)
  x : Vec n k
  K : Fin n → Vec n k → ℝ
  loc : ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w
  bd : ∀ i z, |K i z| ≤ 1

private def Center (P : Test G) (a : Fin n) :=
  ∀ z, ∑ v, P.M.cpt a z v * P.K a (Function.update z a v) = 0

private noncomputable def lhsV (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A ∅ z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z))

private noncomputable def rhsV (H D : Finset (Fin n)) (P : Test G) :=
  ∑ w, P.M.doJoint D P.x w * ∏ i ∈ H, P.K i w

private noncomputable def zipVal (m k : ℕ) := Fintype.equivFin (Fin m × Fin k)
private abbrev Zip (m k : ℕ) := Fin (Fintype.card (Fin m × Fin k))
variable {k : ℕ}

private noncomputable def fstV (w : Fin n → Zip m k) : Vec n m :=
  fun i => ((zipVal m k).symm (w i)).1
private noncomputable def sndV (w : Fin n → Zip m k) : Vec n k :=
  fun i => ((zipVal m k).symm (w i)).2
private noncomputable def zipV (u : Vec n m) (v : Vec n k) : Fin n → Zip m k :=
  fun i => zipVal m k (u i,v i)

private theorem fz (u : Vec n m) (v : Vec n k) : fstV (zipV u v) = u := by
  funext i; simp [fstV,zipV]
private theorem sz (u : Vec n m) (v : Vec n k) : sndV (zipV u v) = v := by
  funext i; simp [sndV,zipV]

private theorem zipSum (x : Fin n → Zip m k) (S : Finset (Fin n))
    (f : Vec n m → ℝ) (g : Vec n k → ℝ) :
    marg (fun w => f (fstV w) * g (sndV w)) S x =
    marg f S (fstV x) * marg g S (sndV x) := by
  simp only [marg_eq_agree, sum_mul_sum]
  rw [← sum_product']
  symm
  apply sum_nbij' (fun z => zipV z.1 z.2) (fun w => (fstV w,sndV w))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h; dsimp only at hu hv
    refine mem_agree.mpr fun i hi => ?_
    simp only [zipV,mem_agree.mp hu i hi,mem_agree.mp hv i hi,fstV,sndV,
      Prod.mk.eta,Equiv.apply_symm_apply]
  · intro w h
    refine mem_product.mpr ⟨mem_agree.mpr ?_,mem_agree.mpr ?_⟩ <;>
      intro i hi <;> simp [fstV,sndV,mem_agree.mp h i hi]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]
  · intro w _
    funext i; simp [zipV,fstV,sndV]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]

private theorem zipOne (f : Fin m → ℝ) (g : Fin k → ℝ) :
    (∑ v : Zip m k, f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2) =
    (∑ v, f v) * ∑ v, g v := by
  rw [← Equiv.sum_comp (zipVal m k)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,← mul_sum,← sum_mul]

private noncomputable abbrev pairTest (P Q : Test G) : Test G where
  k := Fintype.card (Fin P.k × Fin Q.k)
  M := {
    cpt := fun i z v => P.M.cpt i (fstV z) ((zipVal P.k Q.k).symm v).1 *
      Q.M.cpt i (sndV z) ((zipVal P.k Q.k).symm v).2
    local_ := by
      intro i z w h
      rw [P.M.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
        Q.M.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
    pos := fun _ _ _ => mul_pos (P.M.pos _ _ _) (Q.M.pos _ _ _)
    norm := by
      intro i z
      rw [zipOne, P.M.norm,Q.M.norm,one_mul]
  }
  x := zipV P.x Q.x
  K := fun i z => P.K i (fstV z) * Q.K i (sndV z)
  loc := by
    intro i z w h
    rw [P.loc i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      Q.loc i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
  bd := by
    intro i z
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (P.bd _ _)).trans (Q.bd _ _)

private theorem pair_center (P Q : Test G) (a) (h : Center P a ∨ Center Q a) :
    Center (pairTest P Q) a := by
  intro z
  change Fin n → Zip P.k Q.k at z
  have ef (v : Zip P.k Q.k) :
      fstV (Function.update z a v) =
      Function.update (fstV z) a ((zipVal P.k Q.k).symm v).1 := by
    funext j
    by_cases hj : j = a <;> simp [hj,fstV]
  have eg (v : Zip P.k Q.k) :
      sndV (Function.update z a v) =
      Function.update (sndV z) a ((zipVal P.k Q.k).symm v).2 := by
    funext j
    by_cases hj : j = a <;> simp [hj,sndV]
  simp only [pairTest,ef,eg]
  refine Eq.trans ?_ ((zipOne
    (fun v => P.M.cpt a (fstV z) v * P.K a (Function.update (fstV z) a v))
    (fun v => Q.M.cpt a (sndV z) v * Q.K a (Function.update (sndV z) a v))).trans ?_)
  · apply sum_congr rfl; intros; ring
  rcases h with h|h
  · rw [h,zero_mul]
  · rw [h,mul_zero]

private theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B t (pairTest P Q) = lhsV H A B t P * lhsV H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A ∅ z * (cond U.M.joint B ∅ z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t (A ∪ B)) z / marg U.M.joint (insert t (A ∪ B)) z))
  have e (U : Test G) : lhsV H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold lhsV marg off
    simp [f,marg]
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (insert t (A ∪ B)) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (insert t (A ∪ B)) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (insert t (A ∪ B)) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t (A ∪ B)) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private theorem pair_rhs (P Q : Test G) (H D : Finset (Fin n)) :
    rhsV H D (pairTest P Q) = rhsV H D P * rhsV H D Q := by
  let g (U : Test G) (z : Vec n U.k) :=
    (∏ i ∈ univ \ D, U.M.cpt i z (z i)) * ∏ i ∈ H, U.K i z
  have e (U : Test G) : rhsV H D U = marg (g U) D U.x := by
    simp only [rhsV,Model.doJoint,marg,g,sum_filter,ite_mul,zero_mul]
  have eq : g (pairTest P Q) = fun z => g P (fstV z) * g Q (sndV z) := by
    funext z
    simp only [g,pairTest,prod_mul_distrib,fstV,sndV]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0

/- Products of models let us impose each centering condition in a separate
coordinate. Unless some single marked row always gives zero, cancellation
of the product yields the identity for arbitrary tests. -/
private theorem tensor_reduction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), ¬ Muted G N.H (R 2) (R 3) t a)
    (P : Test G) :
    lhsV N.H (R 2) (R 3) t P =
      if t ∈ N.H then 0 else rhsV N.H {t} P := by
  let L := lhsV (G := G) N.H (R 2) (R 3) t
  let J := fun U : Test G => if t ∈ N.H then 0 else rhsV N.H {t} U
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (insert t (R 2 ∪ R 3))) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 2 ∪ R 3)) x / marg P.M.joint (insert t (R 2 ∪ R 3)) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), Center U a) : L U = J U :=
    network_identity hG hr hv N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair_lhs] at e
  by_cases ht : t ∈ N.H
  · simp only [ite_eq_left ht] at eq
    exact (nq eq).elim
  simp only [ite_eq_right ht, pair_rhs] at e eq ⊢
  rw [← eq] at e
  exact mul_right_cancel₀ nq e


end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
private abbrev State (n : ℕ) := Fin n → Fin 4
private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

private abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

private def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

private noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

private def Normal (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  LocalTables G P ∧ (∀ i z v, 0 ≤ P i z v) ∧ ∀ i z, ∑ v, P i z v = 1

private noncomputable def segment (P Q : Tables n m) (s : ℝ) : Tables n m :=
  fun i z v => (1-s) * P i z v + s * Q i z v

private def Algebraic (f : Tables n m → ℝ) :=
  ∀ P Q, Pol (fun s => f (segment P Q s))

private theorem alg_margin (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (law P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => law (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

private theorem alg_mul {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P * g P) :=
  fun _ _ => pol_mul (hf _ _) (hg _ _)

private theorem alg_sub {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P - g P) := by
  intro P Q
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q))

private theorem pol_zero {f : ℝ → ℝ} (h : Pol f)
    (zero : ∀ x, 0 < x → x < 1 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨k,h⟩ := h
  exact fun x => congrFun (deg_eq h (deg_const k 0) zero_lt_one zero) x

private theorem pol_cancel {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g)
    (h : ∀ x, f x * g x = 0) (h₀ : f 0 ≠ 0) : ∀ x, g x = 0 := by
  obtain ⟨k,hk⟩ := hg
  suffices aux : ∀ (k : ℕ) (g : ℝ → ℝ), Degree k g →
      (∀ x, f x * g x = 0) → ∀ x, g x = 0 from aux k g hk h
  intro l
  induction l with
  | zero =>
    intro g d z x
    rw [d x 0]
    exact (mul_eq_zero.mp (z 0)).resolve_left h₀
  | succ l ih =>
    intro g d z x
    obtain ⟨p,hp,e⟩ := d 0
    have gz := (mul_eq_zero.mp (z 0)).resolve_left h₀
    have eq (y) : g y = y * p y := by simpa [gz] using e y
    have pp : ∀ y, f y * p y = 0 := by
      apply pol_zero (pol_mul hf ⟨l,hp⟩)
      intro y hy _
      apply mul_left_cancel₀ hy.ne'
      rw [mul_left_comm,← eq,z,mul_zero]
    rw [eq, ih p hp pp, mul_zero]

private theorem algebraic_exists (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → ℝ) (hf : ∀ i, Algebraic (f i))
    (wit : ∀ i ∈ S, ∃ P, Normal G P ∧ f i P ≠ 0) :
    ∃ M : Model G (fun _ => Fin m), ∀ i ∈ S, f i M.cpt ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    let M : Model G (fun _ => Fin m) := {
      cpt := fun _ _ _ => 1 / m
      local_ := by intros; rfl
      pos := by intros; exact one_div_pos.mpr hp
      norm := by intros; simp [hp.ne']
    }
    exact ⟨M,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,ok⟩ := ih (fun j hj => wit j (mem_insert_of_mem hj))
    obtain ⟨Q,⟨lq,pq,nq⟩,nzQ⟩ := wit i (mem_insert_self _ _)
    let F (s : ℝ) := ∏ j ∈ S, f j (segment M.cpt Q s)
    let g (s : ℝ) := f i (segment M.cpt Q s)
    have pf : Pol F := pol_prod _ _ (fun j => hf j M.cpt Q)
    have pg : Pol g := hf _ M.cpt Q
    have nz : F 0 ≠ 0 := by
      have e : segment M.cpt Q 0 = M.cpt := by funext i w v; simp [segment]
      unfold F; rw [e]
      exact prod_ne_zero_iff.mpr ok
    have ng : g 1 ≠ 0 := by
      have e : segment M.cpt Q 1 = Q := by funext i w v; simp [segment]
      unfold g; rw [e]; exact nzQ
    by_contra h
    apply ng
    refine pol_cancel pf pg (pol_zero (pol_mul pf pg) ?_) nz 1
    intro s hs he
    let W : Model G (fun _ => Fin m) := {
      cpt := segment M.cpt Q s
      local_ := by intro i w z e; funext v; simp only [segment,M.local_ i w z e,lq i w z e]
      pos := fun j w v => add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr he) (M.pos _ _ _)) (mul_nonneg hs.le (pq _ _ _))
      norm := by
        intro j w
        simp only [segment,sum_add_distrib,← mul_sum,M.norm,nq]
        ring
    }
    by_contra hn
    apply h
    refine ⟨W,?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact right_ne_zero_of_mul hn
    exact prod_ne_zero_iff.mp (show F s ≠ 0 from left_ne_zero_of_mul hn) _ hj

private theorem colored_support {X Y Z : Finset (Fin n)} (yz : Disjoint Y Z) (h : ¬ DSep G X Y Z)
    (x u d : Vec n m) (dv : ∀ i, d i ≠ x i ∧ d i ≠ u i)
    (dif : ∀ i ∉ Z, x i ≠ u i) :
    ∃ P : Tables n m, Normal G P ∧
      0 < law P x ∧ 0 < law P u ∧
      ∀ w, (∀ i ∈ X, w i = x i) → (∀ i ∈ Y, w i = u i) →
        (∀ i ∈ Z, w i = x i ∨ w i = u i) →
        marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  classical
  let ok (i : Fin n) (w : Vec n m) (v : Fin m) :=
    v = d i ∨ (v = x i ∧ ∀ j ∈ G i, w j = x j) ∨
      (v = u i ∧ ∀ j ∈ G i, w j = u j)
  let f (i w v) : ℝ := if ok i w v then 1 else 0
  let c (i w) := ∑ v, f i w v
  let P : Tables n m := fun i w v => f i w v / c i w
  have nn (i w v) : 0 ≤ f i w v := by unfold f; split <;> simp
  have cp (i w) : 0 < c i w := by
    apply lt_of_lt_of_le _ (single_le_sum (f := f i w) (fun _ _ => nn _ _ _) (mem_univ (d i)))
    simp [f,ok]
  have norm : Normal G P := by
    refine ⟨?_,fun i w v => div_nonneg (nn _ _ _) (cp _ _).le,?_⟩
    · intro i w z he
      have e : f i w = f i z := by
        funext v
        have eq (s : Vec n m) : (∀ j ∈ G i, w j = s j) ↔ (∀ j ∈ G i, z j = s j) :=
          forall₂_congr fun j hj => by rw [he j hj]
        simp only [f,ok,eq]
      funext v
      simp only [P,c,e]
    · intro i z
      simp only [P,← sum_div]
      exact div_self (cp _ _).ne'
  have pos (w) (h : ∀ i, ok i w (w i)) : 0 < law P w :=
    prod_pos fun i _ => div_pos (by simp [f,h]) (cp _ _)
  refine ⟨P,norm,pos x (fun i => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)),
    pos u (fun i => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)),?_⟩
  intro w hx hy hz
  rw [marg_eq_agree]
  refine sum_eq_zero fun v hv => ?_
  have vw := mem_agree.mp hv
  have xx (i) (hi : i ∈ X) := (vw i (mem_union_left _ (mem_union_left _ hi))).trans (hx i hi)
  have yy (i) (hi : i ∈ Y) := (vw i (mem_union_left _ (mem_union_right _ hi))).trans (hy i hi)
  by_contra hn
  have fits (i) : ok i v (v i) := by
    by_contra he
    exact hn (prod_eq_zero (mem_univ i) (by simp [P,f,he]))
  have nd : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), v i ≠ d i := by
    apply back_prop
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rcases mem_union.mp h with h|h
        · rw [xx i h]; exact (dv i).1.symm
        rw [yy i h]; exact (dv i).2.symm
      rw [vw i (mem_union_right _ h)]
      exact (hz i h).elim (fun e => e.symm ▸ (dv i).1.symm) (fun e => e.symm ▸ (dv i).2.symm)
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2 _ hj]; exact (dv j).1.symm
    rw [h.2 _ hj]; exact (dv j).2.symm
  apply h
  apply sep_coloring (fun i => i ∈ X ∨ (i ∉ Z ∧ v i = x i))
  · exact fun i hi => Or.inl hi
  · intro i hi
    rintro (hx|⟨nz,e⟩)
    · exact dif i (disjoint_left.mp yz hi) ((xx i hx).symm.trans (yy i hi))
    exact dif i nz (e.symm.trans (yy i hi))
  intro c hc i hi ni j hj nj
  have step (k) (_hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
      (k ∈ X ∨ (k ∉ Z ∧ v k = x k)) ↔ v k = x k :=
    ⟨fun e => e.elim (xx k) And.right,fun e => Or.inr ⟨nk,e⟩⟩
  rw [step i hi ni,step j hj nj]
  have all (s : Vec n m) (h : v c = s c ∧ ∀ j ∈ G c, v j = s j) :
      ∀ k ∈ insert c (G c), v k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ hc) with h|h
  · exact iff_of_true (all _ h _ hi) (all _ h _ hj)
  rw [all _ h _ hi,all _ h _ hj]
  exact iff_of_false (dif i ni).symm (dif j nj).symm

private theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

private theorem contrast {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (_xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ¬ DSep G X Y Z) :
    ∃ (P : Tables n 4) (w : State n), Normal G P ∧
      0 < marg (law P) (X ∪ Z) w ∧
      0 < marg (law P) (Y ∪ Z) w ∧
      marg (law P) (X ∪ Y ∪ Z) w = 0 := by
  let x : State n := fun _ => 0
  let u : State n := fun i => if i ∈ Z then 0 else 1
  let d : State n := fun _ => 3
  obtain ⟨P,np,px,pu,zero⟩ := colored_support yz h x u d
    (by intro i; simp [x,u,d]; split <;> decide)
    (by intro i ni; simp only [x,u,ite_eq_right ni]; decide)
  let w : State n := fun i => if i ∈ Y then 1 else 0
  have hx (i) (hi : i ∈ X) : w i = x i := ite_eq_right (disjoint_left.mp xy hi)
  have hy (i) (hi : i ∈ Y) : w i = u i := by simp [w,u,hi,disjoint_left.mp yz hi]
  have hz (i) (hi : i ∈ Z) : w i = x i := ite_eq_right (disjoint_right.mp yz hi)
  refine ⟨P,w,np,?_,?_,zero w hx hy (fun _ hi => Or.inl (hz _ hi))⟩
  · rw [marg_congr (law P) _ (z := w) (z' := x)
      (fun i hi => (mem_union.mp hi).elim (hx i) (hz i))]
    exact normal_law np px _
  rw [marg_congr (law P) _ (z := w) (z' := u)
    (fun i hi => (mem_union.mp hi).elim (hy i) (fun h => by simp [w,u,h,disjoint_right.mp yz h]))]
  exact normal_law np pu _

private theorem sub_ac {J : Graph (Fin n)} (hG : Acyclic G) (s : J.Sub G) : Acyclic J := by
  obtain ⟨r,h⟩ := hG
  exact ⟨r, fun i j e => h i j (s _ e)⟩

private theorem completeSep {X Y Z : Finset (Fin n)}
    (xy : Disjoint X Y) (xz : Disjoint X Z) (yz : Disjoint Y Z)
    (h : ∀ (M : Model G (fun _ => Fin 4)) (w : State n),
      cond M.joint X (Y ∪ Z) w = cond M.joint X Z w) : DSep G X Y Z := by
  by_contra ne
  obtain ⟨P,w,pn,l,r,z⟩ := contrast xy xz yz ne
  let f (Q : Tables n 4) :=
    marg (law Q) (X ∪ Y ∪ Z) w * marg (law Q) Z w -
    marg (law Q) (X ∪ Z) w * marg (law Q) (Y ∪ Z) w
  have a : Algebraic f :=
    alg_sub (alg_mul (alg_margin _ _) (alg_margin _ _)) (alg_mul (alg_margin _ _) (alg_margin _ _))
  obtain ⟨M,hm⟩ := algebraic_exists (G := G) (by decide : 0 < 4) ({0} : Finset ℕ)
    (fun _ => f) (fun _ => a) (fun _ _ => ⟨P,pn,by
      simp only [f,z,zero_mul,zero_sub,neg_ne_zero]; exact (mul_pos l r).ne'⟩)
  apply hm 0 (mem_singleton_self _)
  have eq := h M w
  rw [cond,cond,← union_assoc,div_eq_div_iff (positive_margin _ _ _).ne'
    (positive_margin _ _ _).ne'] at eq
  exact sub_eq_zero.mpr eq

private theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := inflate_iterate_fixed L (fun _ => subset_union_left) _
  have hx : X \ Z ⊆ R := by
    have hh (k : ℕ) : X \ Z ⊆ L^[k] (X \ Z) := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact hh n
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  refine ⟨fun i => i ∈ R,fun i h hz => hx (mem_sdiff.mpr ⟨h,hz⟩),
    fun i hi hz hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi,hz⟩),?_⟩
  intro c hc i hi _ j hj jz hir
  by_cases he : i = j
  · exact he ▸ hir
  rw [← hr]
  simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
  have hu : insert c (G c) ⊆ S :=
    insert_subset hc (fun _ e => ancestors_parent_closed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def scope (G : Graph (Fin n)) (H : Finset (Fin n)) :=
  H.biUnion fun c => insert c (G c)
private theorem in_scope {i : Fin n} : i ∈ scope G H ↔ ∃ c ∈ H, i ∈ insert c (G c) :=
  mem_biUnion
private theorem self_scope : H ⊆ scope G H :=
  fun i hi => in_scope.mpr ⟨i,hi,mem_insert_self _ _⟩


/- On a fixed treatment slice the density ratio is P(A) P(B) / P(T,A,B). -/
private noncomputable def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (w : Vec n m) :=
  marg M.joint A w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w

private theorem mass_identity (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (P : Test G) :
    lhsV H A B t P =
    marg (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) {t} P.x := by
  classical
  have dis : Disjoint (A ∪ B) ({t} : Finset _) := by simp [ta,tb]
  have splitM (f : Vec n P.k → ℝ) (S : Finset (Fin n)) (hs : t ∉ S) :
      ∑ z ∈ off S P.x, marg f (insert t S) z = marg f {t} P.x := by
    induction S using Finset.induction_on with
    | empty => simp [off_empty]
    | @insert a S ha ih =>
      obtain ⟨e,nt⟩ := not_or.mp (mt mem_insert.mpr hs)
      rw [sum_off_insert ha,insert_comm t a]
      simp only [sum_marg_insert f (show a ∉ insert t S by simp [ha,Ne.symm e]), ih nt]
  rw [← splitM (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) (A ∪ B) (by simp [ta,tb]),lhsV]
  apply sum_congr rfl
  intro z hz
  let V := insert t (A ∪ B)
  have eq (w : Vec n P.k) (hw : w ∈ agree V z) : bias P.M A B t w = bias P.M A B t z := by
    have e (S : Finset (Fin n)) (s : S ⊆ V) : marg P.M.joint S w = marg P.M.joint S z :=
      marg_congr _ _ fun _ hi => mem_agree.mp hw _ (s hi)
    rw [bias,bias,e A (subset_union_left.trans (subset_insert _ _)),
      e B (subset_union_right.trans (subset_insert _ _)), e V Subset.rfl]
  have norm : marg P.M.joint ∅ z = 1 := by
    rw [marg_empty,← P.M.doJoint_empty z,P.M.sum_doJoint hG]
  rw [marg_eq_agree (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w)]
  rw [sum_congr rfl (fun w hw => congrArg ((P.M.joint w * ∏ i ∈ H, P.K i w) * ·) (eq w hw)),
    ← sum_mul,← marg_eq_agree,cond,cond,union_empty,union_empty,norm,div_one,div_one]
  unfold V bias
  ring

private theorem sep_out {X Y Z : Finset (Fin n)}
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (u : X ⊆ U) (v : Disjoint Y U) : DSep J X Y Z := by
  refine sep_coloring (· ∈ U) (fun _ h => u h) (fun _ h => disjoint_left.mp v h) ?_
  intro c _ i hi _ j hj _
  have step (i) (hi : i ∈ insert c (J c)) : i ∈ U ↔ c ∈ U := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    exact iff_of_true (sub _ _ e).2 (sub _ _ e).1
  exact (step _ hi).trans (step _ hj).symm

private theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U) (_tu : t ∈ U)
    (ab : Disjoint A B) (_tb : t ∉ B)
    {x z : Vec n m} (e : ∀ i ∈ U, x i = z i) : bias M A B t x = bias M A B t z := by
  let L := A
  have part (S : Finset (Fin n)) (w : Vec n m) :
      marg M.joint S w = marg M.joint (S ∩ U) w * marg M.joint (S \ U) w := by
    have ds : DSep J (S ∩ U) (S \ U) ∅ := sep_out sub inter_subset_right
      (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,show S ∩ U ∪ S \ U = S by ext; simp] at h
    exact (div_eq_iff (positive_margin _ _ _).ne').mp h
  have red (w : Vec n m) : bias M A B t w =
      marg M.joint (L ∩ U) w * marg M.joint (B ∩ U) w / marg M.joint (insert t (L ∪ B) ∩ U) w := by
    have ds : DSep J (L \ U) (B \ U) ∅ := by
      apply sep_coloring (· ∈ L \ U) (fun _ h => h)
      · exact fun i hi hh => disjoint_left.mp ab
          (mem_sdiff.mp hh).1 (mem_sdiff.mp hi).1
      intro c _ i hi _ j hj _
      have step (i) (hi : i ∈ insert c (J c)) : i ∈ L \ U ↔ c ∈ L \ U := by
        rcases mem_insert.mp hi with rfl|h
        · rfl
        exact iff_of_false (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).2)
          (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).1)
      exact (step _ hi).trans (step _ hj).symm
    have h := globalMarkov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,← union_sdiff_distrib] at h
    change marg M.joint L w * marg M.joint B w / marg M.joint (insert t (A ∪ B)) w = _
    have seteq : insert t (L ∪ B) \ U = (L ∪ B) \ U := by
      ext i
      by_cases h : i = t
      · simp [h,_tu]
      simp [h]
    rw [part L,part B,part (insert t (L ∪ B)),seteq,(div_eq_iff (positive_margin _ _ _).ne').mp h,
      mul_mul_mul_comm, mul_div_mul_right _ _ (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)).ne']
  have f (S : Finset (Fin n)) : marg M.joint (S ∩ U) x = marg M.joint (S ∩ U) z :=
    marg_congr _ _ fun _ h => e _ (mem_inter.mp h).2
  rw [red,red,f,f,f]

private theorem pos_bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (x : Vec n m) : 0 < bias M A B t x :=
  div_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/
private theorem pinned {M : Model G (fun _ => Fin m)} {x u : Vec n m}
    (hG : Acyclic G) (ha : a ∈ H) (e : ∀ i, i ≠ a → u i = x i) :
    ∃ P : Test G, Center P a ∧
      (∀ (A B : Finset (Fin n)) (t : Fin n), t ∉ A → t ∉ B →
       lhsV H A B t P =
        marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) x * M.cpt a x (u a) -
        (if u t = x t then marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) u * M.cpt a x (x a) else 0)) ∧
      (∀ t, u t = x t → rhsV H {t} P =
        marg (M.doJoint {t} x) (scope G H) x * M.cpt a x (u a) -
        marg (M.doJoint {t} x) (scope G H) u * M.cpt a x (x a)) := by
  classical
  let f (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ insert i (G i), j ≠ a → w j = x j then 1 else 0
  let p := M.cpt a x
  let d (v : Fin m) := (if v = x a then p (u a) else 0) - (if v = u a then p (x a) else 0)
  let K (i : Fin n) (w : Vec n m) := f i w * (if i = a then d (w a) else 1)
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    have eq : f i w = f i z := by
      unfold f
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h _ hj])
    by_cases hi : i = a
    · subst i; simp only [K,eq,h _ (mem_insert_self _ _)]
    simp [K,hi,eq]
  have bd (i w) : |K i w| ≤ 1 := by
    have pos (v) : 0 < p v := M.pos _ _ _
    have le (v) : p v ≤ 1 := (single_le_sum (f := p) (fun _ _ => (pos _).le)
      (mem_univ v)).trans_eq (M.norm _ _)
    have b (v) : |d v| ≤ 1 := by
      rw [abs_le]; unfold d
      split_ifs <;> constructor <;> linarith [pos (x a),pos (u a),le (x a),le (u a)]
    unfold K f; split_ifs <;> simp [b]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change Vec n m at z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have fe (v : Fin m) : f a (Function.update z a v) = f a z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun h => by rw [Function.update_of_ne h])
    simp only [K,fe,ite_true,Function.update_self]
    by_cases h : ∀ j ∈ insert a (G a), j ≠ a → z j = x j
    · obtain ⟨r,hr⟩ := hG
      have he : M.cpt a z = p := M.local_ _ _ _ fun j hj =>
        h j (mem_insert_of_mem hj) (ne_of_apply_ne r (hr _ _ hj).ne)
      simp [show f a z = 1 from ite_eq_left h,he,d,mul_sub,mul_ite,sum_sub_distrib]; ring
    simp [show f a z = 0 from ite_eq_right h]
  refine ⟨P,cen,?_,?_⟩
  all_goals
    have prodK (w : Vec n m) :
        (∏ i ∈ H, K i w) =
          (if ∀ i ∈ scope G H, w i = x i then p (u a) else 0) -
          (if ∀ i ∈ scope G H, w i = u i then p (x a) else 0) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ha]
      by_cases h : ∀ j ∈ scope G H, j ≠ a → w j = x j
      · have one : (∏ i ∈ H, f i w) = 1 := prod_eq_one fun i hi =>
          ite_eq_left fun j hj => h _ (in_scope.mpr ⟨_,hi,hj⟩)
        have eq (z : Vec n m) (ez : ∀ i, i ≠ a → z i = x i) :
            (∀ i ∈ scope G H, w i = z i) ↔ w a = z a := by
          refine ⟨fun k => k a (self_scope ha),fun k i hi => ?_⟩
          by_cases ne : i = a
          · exact ne.symm ▸ k
          exact (h i hi ne).trans (ez i ne).symm
        simp only [one,one_mul,eq x (fun _ _ => rfl),eq u e,d]
      obtain ⟨j,hj,nj,dj⟩ : ∃ j ∈ scope G H, j ≠ a ∧ w j ≠ x j := by
        by_contra hh; exact h (fun j hj nj => by_contra fun d => hh ⟨j,hj,nj,d⟩)
      obtain ⟨i,hi,ji⟩ := in_scope.mp hj
      rw [prod_eq_zero hi (show f i w = 0 from ite_eq_right (fun g => dj (g j ji nj))),
        zero_mul,ite_eq_right (fun g => dj (g j hj)),
        ite_eq_right (fun g => dj ((g j hj).trans (e j nj))),sub_zero]
  · intro A B t ta tb
    rw [mass_identity hG ta tb]
    change marg (fun w => (M.joint w * ∏ i ∈ H, K i w) * bias M A B t w) {t} x = _
    by_cases et : u t = x t
    · simp only [marg,sum_filter,prodK,ite_eq_left et,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro w _
      simp only [forall_mem_insert,mem_singleton,forall_eq,et,p]
      split_ifs <;> first | ring1 | tauto
    simp only [marg,sum_filter,prodK,ite_eq_right et,sum_mul,sub_zero]
    apply sum_congr rfl
    intro w _
    have ne (h : w t = x t) (g : ∀ i ∈ scope G H, w i = u i) : False := by
      have eq : t = a := by_contra fun n => et (e _ n)
      exact et ((g t (eq.symm ▸ self_scope ha)).symm.trans h)
    simp only [forall_mem_insert,mem_singleton,forall_eq,p]
    split_ifs <;> first | ring1 | tauto
  · intro t _
    change (∑ w, M.doJoint {t} x w * ∏ i ∈ H, K i w) = _
    simp only [prodK,marg,sum_filter,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro w _
    simp only [p]; split_ifs <;> ring

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

private def Weak (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0 ∨
    (t ∉ H ∧ lhsV H A B t P = rhsV H {t} P)

private theorem weak_exists (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hne : (N.H ∩ insert t (R 2 ∪ R 3)).Nonempty) :
    ∃ a ∈ N.H ∩ insert t (R 2 ∪ R 3), Weak G N.H (R 2) (R 3) t a := by
  by_contra h
  obtain ⟨a,ha⟩ := hne
  apply h
  refine ⟨a,ha,fun P _ => ?_⟩
  rw [tensor_reduction hG hr hv N (fun i hi mu => h ⟨i,hi,fun P c => Or.inl (mu P c)⟩)]
  split <;> simp_all

private theorem weak_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ht : t ∈ H) (weak : Weak G H A B t t) : False := by
  let x : State n := fun _ => 0
  let u := Function.update x t 1
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun _ _ _ => 1 / 4
    pos := by intros; norm_num
    local_ := by intros; rfl
    norm := by intros; norm_num
  }
  obtain ⟨P,c,l,_⟩ := pinned (M := M) (x := x) (u := u) hG ht
    (fun i hi => Function.update_of_ne hi _ _)
  have eq := l A B t ta tb
  have ne : u t ≠ x t := by simp [u,x]
  rw [(weak P c).resolve_right (fun h => h.1 ht),ite_eq_right ne,sub_zero] at eq
  exact (mul_pos (marg_pos (fun w => (mul_pos (joint_pos M w) (pos_bias M A B t w)).le) _
    (mul_pos (joint_pos M x) (pos_bias M A B t x))) (M.pos _ _ _)).ne eq

private theorem sink_prop (M : Model J (fun _ => Fin m))
    (sink : ∀ i, a ∉ J i) (ha : a ∈ U) (pa : J a ⊆ U)
    (D : Finset (Fin n)) (na : a ∉ D)
    {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    marg (M.doJoint D x) U x * M.cpt a x (u a) =
    marg (M.doJoint D x) U u * M.cpt a x (x a) := by
  classical
  let f (w : Vec n m) := Function.update w a (u a)
  let g (w : Vec n m) := Function.update w a (x a)
  rw [marg_eq_agree,marg_eq_agree,sum_mul,sum_mul]
  apply sum_nbij' f g
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [f,ia]
    rw [e i ia]; exact (Function.update_of_ne ia _ _).trans (mem_agree.mp hw _ hi)
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [g,ia]
    exact (Function.update_of_ne ia _ _).trans ((mem_agree.mp hw _ hi).trans (e _ ia))
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  intro w hw
  have ec (i) : M.cpt i (f w) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (sink i)) _ _
  have act : (∀ i ∈ D, f w i = x i) ↔ ∀ i ∈ D, w i = x i :=
    forall₂_congr fun i hi => by rw [show f w i = w i from Function.update_of_ne (ne_of_mem_of_not_mem hi na) _ _]
  simp only [Model.doJoint,act]
  split
  · have ah : a ∈ univ \ D := by simp [na]
    have pr : (∏ i ∈ (univ \ D).erase a, M.cpt i (f w) (f w i)) =
        ∏ i ∈ (univ \ D).erase a, M.cpt i w (w i) :=
      prod_congr rfl fun i hi => by rw [ec]; unfold f; rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [← mul_prod_erase _ _ ah,← mul_prod_erase (univ \ D) (fun i => M.cpt i (f w) (f w i)) ah,
      pr,ec,M.local_ a w x (fun j hj => mem_agree.mp hw j (pa hj)),
      mem_agree.mp hw _ ha,show f w a = u a from Function.update_self _ _ _]
    ring
  simp

/- If a has no children in the subgraph, the contrast cancels under
intervention. The observational contrast therefore forces the change
of weight to be constant as a varies. -/
private theorem weak_bias (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (at' : a ≠ t)
    (weak : Weak G H A B t a) (sub : J.Sub G)
    (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (M : Model J (fun _ => Fin m)) {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    bias M A B t x = bias M A B t u := by
  classical
  obtain ⟨P,c,l,r⟩ := pinned (M := M.lift sub) hG ha e
  let U := insert t (scope G H)
  have up : J a ⊆ scope G H := fun _ hj => in_scope.mpr ⟨_,ha,mem_insert_of_mem (sub a hj)⟩
  have et := e t at'.symm
  have hz : lhsV H A B t P = 0 := by
    rcases weak P c with h | ⟨_,h⟩
    · exact h
    rw [h,r _ et]
    exact sub_eq_zero.mpr (sink_prop M sink (self_scope ha) up {t} (by simp [at']) e)
  have q := l A B t ta tb
  rw [hz,ite_eq_left et,eq_comm,sub_eq_zero] at q
  have bb (w : Vec n m) :
      marg (fun v => M.joint v * bias M A B t v) U w = marg M.joint U w * bias M A B t w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl; intro z hz
    congr 1
    apply bias_congr (sub_ac hG sub) M _ (mem_insert_self t (scope G H)) ab tb (mem_agree.mp hz)
    intro i j hj
    have hi := inside i j hj
    exact ⟨mem_insert_of_mem (self_scope hi),mem_insert_of_mem (in_scope.mpr ⟨_,hi,mem_insert_of_mem (sub _ hj)⟩)⟩
  have q' := sink_prop M sink (show a ∈ U from mem_insert_of_mem (self_scope ha))
    (up.trans (subset_insert _ _)) ∅ (notMem_empty _) e
  rw [M.doJoint_empty] at q'
  change marg (fun v => M.joint v * bias M A B t v) U x * M.cpt a x (u a) =
    marg (fun v => M.joint v * bias M A B t v) U u * M.cpt a x (x a) at q
  rw [bb,bb,mul_right_comm,mul_right_comm (marg M.joint U u),q'] at q
  exact mul_left_cancel₀ (mul_pos (positive_margin M _ _) (M.pos _ _ _)).ne' q

private theorem flat_sep {X Y : Finset (Fin n)} (ax : a ∈ X)
    (xy : Disjoint X Y)
    (eq : ∀ (M : Model J (fun _ => Fin 4)) (x u : State n), (∀ i, i ≠ a → u i = x i) →
      marg M.joint X x * marg M.joint Y x / marg M.joint (X ∪ Y) x =
      marg M.joint X u * marg M.joint Y u / marg M.joint (X ∪ Y) u) :
    DSep J Y {a} (X \ {a}) := by
  have ay := disjoint_left.mp xy ax
  apply DSep.symm
  apply completeSep (by simp [ay]) (by simp) (xy.symm.mono_right sdiff_subset)
  intro M w
  let p := marg M.joint
  have pos (S z) : 0 < p S z := positive_margin M _ _
  have e (v : Fin 4) :
      p X w * p (X ∪ Y) (Function.update w a v) =
      p (X ∪ Y) w * p X (Function.update w a v) := by
    have q := eq M w (Function.update w a v) (fun i ne => Function.update_of_ne ne _ _)
    rw [marg_congr M.joint Y (z := Function.update w a v) (z' := w)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ay) _ _),
      div_eq_div_iff (pos _ _).ne' (pos _ _).ne',mul_right_comm,mul_right_comm (marg _ _ (Function.update _ _ _))] at q
    rw [mul_comm (p (X ∪ Y) w)]
    exact mul_right_cancel₀ (pos _ _).ne' q
  have tot (S : Finset (Fin n)) (h : a ∈ S) :
      ∑ v, p S (Function.update w a v) = p (S \ {a}) w := by
    have q := sum_marg_insert M.joint (show a ∉ S.erase a by simp) w
    rw [insert_erase h,erase_eq] at q; exact q
  have q := sum_congr (s₁ := univ) rfl (fun v _ => e v)
  rw [← mul_sum,← mul_sum,tot X ax,tot _ (mem_union_left Y ax)] at q
  have e1 : Y ∪ (X \ {a}) = (X ∪ Y) \ {a} := by
    ext i
    have : i ∈ Y → i ≠ a := fun h => ne_of_mem_of_not_mem h ay
    simp only [mem_union,mem_sdiff,mem_singleton]; tauto
  rw [cond,cond,e1,singleton_union,singleton_union,← erase_eq,← erase_eq,insert_erase ax,
    insert_erase (mem_union_left Y ax),div_eq_div_iff (pos _ _).ne' (pos _ _).ne']
  simpa only [erase_eq] using q.symm


private theorem flat_block (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (aa : a ∈ A) : DSep J (insert t B) {a} (A \ {a}) := by
  have d := disjoint_insert_right.mpr ⟨ta,ab⟩
  apply flat_sep aa d
  intro M x u e
  have ne := ne_of_mem_of_not_mem aa ta
  have h := weak_bias hG ta tb ab ha ne weak sub inside sink M e
  have eu (S : Finset (Fin n)) (ns : a ∉ S) : marg M.joint S u = marg M.joint S x :=
    marg_congr _ _ (fun i hi => e i (ne_of_mem_of_not_mem hi ns))
  have nb := disjoint_left.mp ab aa
  rw [bias,bias,eu B nb, mul_div_right_comm, mul_div_right_comm (marg _ A u)] at h
  rw [union_insert,eu _ (disjoint_left.mp d aa),mul_div_right_comm,mul_div_right_comm (marg _ A u)]
  exact congrArg (· * marg M.joint (insert t B) x)
    (mul_right_cancel₀ (positive_margin M B x).ne' h)

private theorem weak_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i) :
    (a ∈ A → DSep J (insert t B) {a} (A \ {a})) ∧
    (a ∈ B → DSep J (insert t A) {a} (B \ {a})) := by
  refine ⟨flat_block hG ta tb ab ha weak sub inside sink,?_⟩
  have sw : Weak G H B A t a := by
    intro P c
    have eq : lhsV H B A t P = lhsV H A B t P := by
      unfold lhsV
      rw [union_comm B A]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [eq]
    exact weak P c
  exact flat_block hG tb ta ab.symm ha sw sub inside sink
end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/- These are the nodes that can reach Y without using an arrow out of
V. A tip is a variable in V with an arrow into this set. -/
private def canopy (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n) :=
  ancestors (under G V) {y}

private def Tip (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ V ∧ ∃ c ∈ canopy G V y, i ∈ G c

private theorem hidden_top (ny : y ∉ V) (hi : i ∈ canopy G V y) : i ∉ V := by
  intro iv
  have p := (mem_ancestors_singleton_iff _ _ _).mp hi
  exact ny ((reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) p) ▸ iv)

private theorem cut_anc (G : Graph (Fin n)) (V : Finset (Fin n)) :
    ancestors (under G V) V = ancestors G V := by
  apply Subset.antisymm
  · exact back_prop _ _ _ (fun _ h => seed_mem_ancestors _ _ h)
      (fun _ hi _ h => ancestors_parent_closed _ _ hi ((sub_under _ _) _ h))
  apply back_prop
  · exact fun _ h => seed_mem_ancestors _ _ h
  intro c hc i e
  by_cases h : i ∈ V
  · exact seed_mem_ancestors _ _ h
  exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨e,h⟩)

/- Two families in the ancestors of V belong to the same component
when they are joined by arrows whose tails are outside V. We express
connectivity by propagation of arbitrary predicates. -/
private def Clan (G : Graph (Fin n)) (V : Finset (Fin n)) (h i : Fin n) :=
  ∀ P : Fin n → Prop, P h →
    (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) → P i

private theorem clan_self : Clan G V h h := fun _ h _ => h
private theorem clan_edge (hc : j ∈ ancestors G V) (e : i ∈ G j) (ni : i ∉ V) :
    Clan G V h i ↔ Clan G V h j :=
  ⟨fun l P a b => (b _ hc _ e ni).mp (l P a b),fun l P a b => (b _ hc _ e ni).mpr (l P a b)⟩
private theorem clan_sub (hh : h ∈ ancestors G V) (l : Clan G V h i) :
    i ∈ ancestors G V :=
  l _ hh (fun _ hc _ hp _ => iff_of_true (ancestors_parent_closed _ _ hc hp) hc)

private noncomputable def band (G : Graph (Fin n)) (V : Finset (Fin n)) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin n)).filter (Clan G V h)

private theorem in_band : i ∈ band G V h ↔ Clan G V h i := by
  classical
  simp [band]

private theorem band_child (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (ni : i ∉ V) : ∃ c ∈ band G V h, i ∈ G c := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (clan_sub hh (in_band.mp hi))
  rcases p.cases_head with rfl|⟨c,e,q⟩
  · exact (ni hv).elim
  have hc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,q⟩
  exact ⟨c,in_band.mpr ((clan_edge hc e ni).mp (in_band.mp hi)),e⟩

private theorem build_net (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
    (start : y ∈ H) (out : ∀ i ∈ H, i ∉ V → i ≠ y → ∃ c ∈ H, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, P y →
      (∀ c ∈ H, ∀ i ∈ G c, i ∉ V → i ∈ H → (P i ↔ P c)) → ∀ i ∈ H, P i) :
    ∃ N : Network G V t y, N.H = H := by
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ V ∧ e.1 ∈ G e.2
  refine ⟨⟨H,E,start,fun e he => (mem_filter.mp he).2,?_,?_⟩,rfl⟩
  · intro i hi ni ne
    obtain ⟨c,hc,e⟩ := out i hi ni ne
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩⟩
  intro S ss sy se
  exact Subset.antisymm ss (fun i hi => conn (· ∈ S) sy
    (fun c hc i e ni hi => se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩)) i hi)

private theorem top_net (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (E : Finset (Fin n))
    (out : ∀ i ∈ E, i ∉ V → ∃ c ∈ E, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, (∀ i ∈ canopy G V y, P i) →
      (∀ c ∈ E, ∀ i ∈ G c, i ∉ V → i ∈ E → (P i ↔ P c)) → ∀ i ∈ E, P i) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ E := by
  let L := canopy G V y
  apply build_net
  · exact mem_union_left _ (seed_mem_ancestors _ _ (mem_singleton_self _))
  · intro i hi ni ne
    rcases mem_union.mp hi with hi|hi
    · rcases ((mem_ancestors_singleton_iff _ _ _).mp hi).cases_head with e|⟨c,e,q⟩
      · exact (ne e).elim
      exact ⟨c,mem_union_left _ ((mem_ancestors_singleton_iff _ _ _).mpr q),(mem_sdiff.mp e).1⟩
    obtain ⟨c,hc,e⟩ := out _ hi ni
    exact ⟨c,mem_union_right _ hc,e⟩
  intro P py cl
  have top : ∀ i ∈ L, P i := by
    intro i hi
    have aux (i) (p : Reach (under G V) i y) : P i := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact py
      | head e q ih =>
        have hc := (mem_ancestors_singleton_iff _ _ _).mpr q
        exact (cl _ (mem_union_left _ hc) _ (mem_sdiff.mp e).1 (mem_sdiff.mp e).2
          (mem_union_left _ (ancestors_parent_closed _ _ hc e))).mpr ih
    exact aux _ ((mem_ancestors_singleton_iff _ _ _).mp hi)
  exact fun i hi => (mem_union.mp hi).elim (top i) (conn P top
    (fun _ hc _ e ni hi => cl _ (mem_union_right _ hc) _ e ni (mem_union_right _ hi)) i)

private theorem band_net (t : Fin n) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ band G V h := by
  apply top_net _ _ _ _ _ (fun _ => band_child hh)
  intro P top cl i hi
  refine (in_band.mp hi (fun j => Clan G V h j → P j) (fun _ => top h ht) ?_) (in_band.mp hi)
  -- restrict the propagation to this component
  intro c hc p e np
  by_cases b : Clan G V h c
  · have d := cl _ (in_band.mpr b) p e np (in_band.mpr ((clan_edge hc e np).mpr b))
    exact ⟨fun f _ => d.mp (f ((clan_edge hc e np).mpr b)),fun f _ => d.mpr (f b)⟩
  exact iff_of_true (fun k => (b ((clan_edge hc e np).mp k)).elim) (fun k => (b k).elim)

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem clan_ind (_hh : h ∈ ancestors G V) (P : Fin n → Prop)
    (cl : ∀ c ∈ band G V h, ∀ p ∈ G c, p ∉ V → (P p ↔ P c))
    (hi : i ∈ band G V h) (hj : j ∈ band G V h) : P i ↔ P j := by
  have eq (c) (_hc : i ∈ band G V h) (b : c ∈ band G V h) : P h ↔ P c := by
    refine in_band.mp b (fun k => Clan G V h k → (P h ↔ P k)) (fun _ => Iff.rfl) ?_ (in_band.mp b)
    intro d hd p e np
    have link : Clan G V h p ↔ Clan G V h d := clan_edge hd e np
    exact ⟨fun f l => (f (link.mpr l)).trans (cl _ (in_band.mpr l) _ e np),
      fun f l => (f (link.mp l)).trans (cl _ (in_band.mpr (link.mp l)) _ e np).symm⟩
  exact (eq _ hi hi).symm.trans (eq _ hi hj)

private theorem band_no {X Z : Finset (Fin n)} (hh : h ∈ ancestors G V)
    (ha : a ∈ band G V h) (av : a ∈ V) (az : a ∉ Z) (xz : Disjoint X Z)
    (ax : a ∉ X) (total : {a} ∪ X ∪ Z = V)
    (keep : ∀ c ∈ band G V h, ∀ p ∈ G c, p ≠ a → p ∈ J c)
    (sep : DSep J X {a} Z) : Disjoint (scope G (band G V h)) X := by
  have anc (c) (hc : c ∈ band G V h) : c ∈ ancestors J V := by
    have u := clan_sub hh (in_band.mp hc)
    rw [← cut_anc] at u
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
    have step (k) (p : Reach (under G V) c k) (q : Reach (under G V) k v) :
        k ∈ band G V h ∧ Reach J c k := by
      induction p with
      | refl => exact ⟨hc,.refl⟩
      | @tail i j r e ih =>
        obtain ⟨hi,p⟩ := ih (q.head e)
        obtain ⟨g,n⟩ := mem_sdiff.mp e
        have aj := (mem_ancestors_iff_reaches G V j).mpr ⟨v,hv,reach_mono (sub_under _ _) q⟩
        have b := in_band.mpr ((clan_edge aj g n).mp (in_band.mp hi))
        exact ⟨b,p.tail (keep _ b _ g (ne_of_mem_of_not_mem av n).symm)⟩
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,(step v r .refl).2⟩
  obtain ⟨P,pa,px,cl⟩ := moral_region _ sep.symm
  rw [total] at cl
  let Q (c : Fin n) := ∀ k ∈ insert c (J c), k ∉ Z → P k
  have edge (c) (hc : c ∈ band G V h) (p) (hp : p ∈ G c) (nv : p ∉ V) :
      Q p ↔ Q c := by
    have e := keep _ hc _ hp (ne_of_mem_of_not_mem av nv).symm
    have nz : p ∉ Z := fun h => nv (total ▸ mem_union_right _ h)
    exact ⟨fun f k hk nk => cl c (anc _ hc) _ (mem_insert_of_mem e) nz _ hk nk
        (f p (mem_insert_self _ _) nz),
      fun f k hk nk => cl p (ancestors_parent_closed _ _ (anc _ hc) e) _ (mem_insert_self _ _) nz
        _ hk nk (f p (mem_insert_of_mem e) nz)⟩
  have qa : Q a := fun k hk nk => cl _ (anc _ ha) a (mem_insert_self _ _) az _ hk nk
    (pa a (mem_singleton_self _) az)
  refine disjoint_left.mpr ?_
  intro i hi ix
  obtain ⟨c,hc,e⟩ := in_scope.mp hi
  apply px i ix (disjoint_left.mp xz ix)
  apply (clan_ind hh Q edge ha hc).mp qa i _ (disjoint_left.mp xz ix)
  exact mem_insert.mpr ((mem_insert.mp e).imp_right fun g =>
    keep _ hc _ g (ne_of_mem_of_not_mem ix ax))

/- A component touching the outcome region can meet only one
summed set and must avoid the treatment altogether. -/
private theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    Disjoint (scope G (band G V h)) (insert t (R 3)) ∨
    Disjoint (scope G (band G V h)) (insert t (R 2)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := band_net t hh ht
  have non : (N.H ∩ V).Nonempty := by
    rw [← cut_anc] at hh
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
    have b (i) (r : Reach (under G V) h i) (q : Reach (under G V) i v) : Clan G V h i := by
      induction r with
      | refl => exact clan_self
      | tail _ e ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
          ⟨v,hv,reach_mono (sub_under _ _) q⟩) (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp (ih (q.head e))
    rw [en]
    exact ⟨v,mem_inter.mpr ⟨mem_union_right _ (in_band.mpr (b _ p .refl)),hv⟩⟩
  subst V
  obtain ⟨a,h1,weak⟩ := weak_exists hG hr hv N non
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  have ne : a ≠ t := by rintro rfl; exact weak_t hG ta tb ah weak
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top ny h av)
  let E := band G (insert t (R 2 ∪ R 3)) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have d := weak_sep hG ta tb ab (by rw [en]; exact ah) weak s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)
  rcases mem_union.mp ((mem_insert.mp av).resolve_left ne) with aa|bb
  · left
    have dj := disjoint_insert_left.mpr ⟨ta,ab.symm⟩
    refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
      ?_ keep (d.1 aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto
  right
  have dj := disjoint_insert_left.mpr ⟨tb,ab⟩
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (d.2 bb)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto

end

section
section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Split off the inner sum over S, including when S is empty. -/
private theorem split_sum {S R : Finset ι} (h : Disjoint S R)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (S ∪ R) x, f z = ∑ z ∈ off R x, ∑ w ∈ off S z, f w := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiR]), ih hSR]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

private theorem sum_marg_set (f : (∀ i, V i) → ℝ) {S K : Finset ι}
    (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, marg f (S ∪ K) z = marg f K x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiK, hSK⟩ := disjoint_insert_left.mp h
    have hn : i ∉ S ∪ K := by simp [hi, hiK]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn, ih hSK]
end
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private noncomputable def restricted (P : State n → ℝ) (X : Finset (Fin n)) (x w : State n) :=
  if ∀ i ∈ X, w i = x i then P w else 0

private noncomputable def probAt (P : State n → ℝ) (X : Finset (Fin n)) (x : State n)
    (S : Finset (Fin n)) (w : State n) :=
  marg (restricted P X x) S w / marg P S w

private theorem event_product (M : Model J (fun _ => Fin 4)) (x z : State n)
    (X Y S : Finset (Fin n)) (h : X ⊆ S ∨ Y ⊆ S) :
    probAt M.joint (X ∪ Y) x S z =
      probAt M.joint X x S z * probAt M.joint Y x S z := by
  have aux (L D : Finset (Fin n)) (sub : L ⊆ S) :
      probAt M.joint (L ∪ D) x S z = probAt M.joint L x S z * probAt M.joint D x S z := by
    have eq (D : Finset (Fin n)) : probAt M.joint (L ∪ D) x S z =
        if ∀ i ∈ L, z i = x i then probAt M.joint D x S z else 0 := by
      simp only [probAt,marg_eq_agree]
      split
      · next hl =>
          congr 1
          apply sum_congr rfl
          intro w hw
          have e : ∀ i ∈ L, w i = x i := fun i hi => (mem_agree.mp hw i (sub hi)).trans (hl _ hi)
          simp only [restricted,forall_mem_union]; split_ifs <;> tauto
      next hl =>
        apply div_eq_zero_iff.mpr
        left; apply sum_eq_zero; intro w hw
        simp only [restricted,forall_mem_union]
        exact ite_eq_right fun e => hl (fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (e.1 _ hi))
    have e := eq ∅
    have z1 : probAt M.joint ∅ x S z = 1 := by
      rw [probAt,show restricted M.joint ∅ x = M.joint by funext w; simp [restricted],div_self (positive_margin M S z).ne']
    rw [union_empty,z1] at e
    rw [eq,e]; split <;> simp
  rcases h with h|h
  · exact aux X Y h
  rw [union_comm,mul_comm]; exact aux Y X h

private theorem event_less (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    {X S D : Finset (Fin n)} (h : X ⊆ S ∨ (Disjoint X (D ∪ S) ∧ DSep J X D S))
    (x z : State n) :
    probAt M.joint X x (D ∪ S) z = probAt M.joint X x S z := by
  classical
  rcases h with h|⟨dj,ds⟩
  · have aux (T) (sub : X ⊆ T) :
        probAt M.joint X x T z = if ∀ i ∈ X, z i = x i then 1 else 0 := by

      have m : marg (restricted M.joint X x) T z =
          if ∀ i ∈ X, z i = x i then marg M.joint T z else 0 := by
        rw [marg_eq_agree,marg_eq_agree]; split
        · next he => exact sum_congr rfl fun w hw => ite_eq_left fun i hi =>
            (mem_agree.mp hw _ (sub hi)).trans (he i hi)
        next he =>
          apply sum_eq_zero; intro w hw; unfold restricted; apply ite_eq_right; intro g; apply he
          exact fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (g _ hi)
      rw [probAt,m]; split <;> simp [(positive_margin M _ _).ne']
    rw [aux _ (h.trans subset_union_right),aux _ h]
  let u (i : Fin n) := if i ∈ X then x i else z i
  have eq (T : Finset (Fin n)) (sub : T ⊆ D ∪ S) :
      probAt M.joint X x T z = cond M.joint X T u := by
    have eu (i) (hi : i ∈ T) : u i = z i := ite_eq_right (disjoint_right.mp dj (sub hi))
    rw [probAt,cond,marg_congr M.joint T eu]
    congr 1
    simp only [marg,sum_filter,restricted,forall_mem_union]
    apply sum_congr rfl; intro w _
    have a : (∀ i ∈ X, w i = u i) ↔ ∀ i ∈ X, w i = x i :=
      forall₂_congr fun i hi => by simp [u,hi]
    have b : (∀ i ∈ T, w i = u i) ↔ ∀ i ∈ T, w i = z i :=
      forall₂_congr fun i hi => by rw [eu _ hi]
    simp only [a,b]; split_ifs <;> tauto
  rw [eq _ Subset.rfl,eq _ subset_union_right,globalMarkov hJ M ds]

/- Mark just the ancestors reached from Y without crossing V. The two
events can then be evaluated under intervention. If their conditional
probabilities use separate groups, summing with the two weights gives
a product of ordinary probabilities. -/
private theorem top_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin 4)) (x : State n)
    (X Y : Finset (Fin n)) (cov : X ∪ Y ⊆ scope G (canopy G V y))
    (one : X ⊆ V ∨ Y ⊆ V)
    (hx : X ⊆ R 2 ∨ (Disjoint X V ∧ DSep J X (insert t (R 3)) (R 2)))
    (hy : Y ⊆ R 3 ∨ (Disjoint Y V ∧ DSep J Y (insert t (R 2)) (R 3))) :
    marg (M.doJoint {t} x) (X ∪ Y) x =
      marg M.joint X x * marg M.joint Y x := by
  classical
  let H := canopy G V y
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  let K (i : Fin n) (w : State n) : ℝ :=
    if ∀ j ∈ X ∪ Y, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  let P : Test G := ⟨4,M.lift sj,x,K,loc,by intro i w; unfold K; split <;> simp⟩
  have pe (f : State n → ℝ) (w : State n) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (X ∪ Y) x w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ X ∪ Y, w i ≠ x i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H by rw [en]; exact hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have et : t ∉ N.H := fun h => avoid _ h (by simp [ev])
  have test : (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * probAt M.joint (X ∪ Y) x V z)) =
      marg (M.doJoint {t} x) (X ∪ Y) x := by
    subst V
    have k := tensor_reduction hG hr hv N
      (fun a ha => (avoid a (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim) P
    rw [ite_eq_right et] at k
    have eq (f : State n → ℝ) : (fun w => f w * ∏ i ∈ N.H, K i w) =
        restricted f (X ∪ Y) x := funext (pe f)
    change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
        (insert t (R 2 ∪ R 3)) z / _))) =
        ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w at k
    rw [eq,eq] at k
    exact k.trans (by rw [marg,sum_filter]; apply sum_congr rfl; intro w _; unfold restricted; split_ifs <;> rfl)
  have ac := sub_ac hG sj

  have u : V = insert t (R 2) ∪ R 3 := by rw [ev,insert_union]
  have v : V = insert t (R 3) ∪ R 2 := by rw [ev,insert_union,union_comm (R 3)]
  have ex (z) : probAt M.joint X x V z = probAt M.joint X x (R 2) z := by
    rw [v]; apply event_less ac _ (D := insert t (R 3))
    rwa [← v]
  have ey (z) : probAt M.joint Y x V z = probAt M.joint Y x (R 3) z := by
    rw [u]; apply event_less ac _ (D := insert t (R 2))
    rwa [← u]
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]

  have pair (z) : cond M.joint (R 2) ∅ z * (cond M.joint (R 3) ∅ z *
      probAt M.joint (X ∪ Y) x V z) =
      marg (restricted M.joint X x) (R 2) z * marg (restricted M.joint Y x) (R 3) z := by
    rw [event_product _ _ _ _ _ _ one,ex,ey,probAt,probAt,cond,cond,union_empty,union_empty,norm,div_one,div_one]
    rw [mul_left_comm (marg M.joint (R 3) z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',
      ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have total (U S : Finset (Fin n)) :
      ∑ z ∈ off S x, marg (restricted M.joint U x) S z = marg M.joint U x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint U x) (show Disjoint S ∅ by simp) x
  rw [← test,split_sum ab,← total X (R 2),← total Y (R 3),mul_sum]
  simp only [pair]
  apply sum_congr rfl
  intro z hz
  rw [sum_mul]
  have e (w : State n) (hw : w ∈ off (R 2) z) :
      marg (restricted M.joint Y x) (R 3) w = marg (restricted M.joint Y x) (R 3) z := by
    simp only [off,mem_filter] at hw
    exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
  rw [sum_congr rfl (fun w hw => congrArg (marg (restricted M.joint X x) (R 2) w * ·) (e w hw))]
  have zs : ∑ w ∈ off (R 2) z, marg (restricted M.joint X x) (R 2) w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint (R 2) ∅ by simp) z
  rw [← sum_mul,← sum_mul,zs,total]
end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
private theorem marg_no_source (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (h : a ∉ ancestors G A) (x : Vec n m) :
    marg (M.doJoint {a} x) A x = marg M.joint A x := by
  let K (i : Fin n) (z : Vec n m) (v : Fin m) :=
    if i = a then (if v = x a then (1:ℝ) else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : Vec n m) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : Vec n m) : ∑ v, K i z v = 1 := by
    by_cases hi : i = a <;> simp [K, hi, M.norm]
  have e : M.doJoint {a} x = fun z => ∏ i, K i z (z i) := by
    funext z
    rw [Model.doJoint, ← erase_eq, ← mul_prod_erase _ _ (mem_univ a)]
    have hp : ∏ i ∈ univ.erase a, K i z (z i) = ∏ i ∈ univ.erase a, M.cpt i z (z i) :=
      prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
    simp only [hp,K,ite_eq_left rfl,mem_singleton,forall_eq]
    split_ifs <;> simp
  have hc : ∀ i ∈ ancestors G A, G i ⊆ ancestors G A :=
    fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
  have sub := seed_mem_ancestors G A
  unfold Model.joint
  rw [e, ancestral hG K hK hn hc _ sub, ancestral hG M.cpt M.local_ M.norm hc _ sub]
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun i hi =>
    ite_eq_right (show i ≠ a from fun e => h (e ▸ hi))))

private theorem action_sink (hJ : Acyclic J) (M : Model J (fun _ => Fin 4))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x : State n) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  apply marg_no_source hJ
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact nt ((reach_from_sink sink p).symm ▸ hj)

private theorem clash (hJ : Acyclic J) (h : ∀ (M : Model J (fun _ => Fin 4)) (x : State n),
    marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x)
    (ne : i ≠ j) (p : Reach J a i) (q : Reach J a j) : False := by
  have ds : DSep J {i} {j} ∅ := by
    apply completeSep (by simp [ne]) (by simp) (by simp)
    intro M x
    have norm : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,h,mul_div_cancel_right₀ _ (positive_margin _ _ _).ne']
  obtain ⟨P,pi,pj,cl⟩ := moral_region J ds
  let S : Finset (Fin n) := {i} ∪ {j} ∪ ∅
  have aux (v) (hv : v ∈ S) (u) (r : Reach J u v) : P u ↔ P v := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head e r ih =>
      have m := (mem_ancestors_iff_reaches _ S _).mpr ⟨v,hv,r⟩
      exact Iff.trans ⟨cl _ m _ (mem_insert_of_mem e) (notMem_empty _)
        _ (mem_insert_self _ _) (notMem_empty _),cl _ m _ (mem_insert_self _ _) (notMem_empty _)
        _ (mem_insert_of_mem e) (notMem_empty _)⟩ ih
  exact pj j (by simp) (by simp) ((aux j (by simp [S]) _ q).mp
    ((aux i (by simp [S]) _ p).mpr (pi i (by simp) (by simp))))

private theorem tip_scope (hi : Tip G V y i) : i ∈ scope G (canopy G V y) := by
  obtain ⟨_,c,hc,e⟩ := hi
  exact in_scope.mpr ⟨_,hc,mem_insert_of_mem e⟩

private theorem tip_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (bt : Tip G V y i) (bi : i ∈ R 2 ∪ R 3) :
    ¬ Reach G t i := by
  intro p
  let J := bar G {t}
  have s : J.Sub G := by intro j; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  obtain ⟨r,rank⟩ := id hG
  have p' : Reach J t i := by
    clear bt bi
    induction p with
    | refl => exact .refl
    | @tail v w q e ih =>
      have ne : w ≠ t := ne_of_apply_ne r ((reach_rank rank q).trans_lt (rank _ _ e)).ne'
      exact ih.tail (by simpa [J,bar,ne] using e)

  have nt : t ∉ R 2 ∪ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  apply clash (sub_ac hG s) _ (ne_of_mem_of_not_mem bi nt) p' (Relation.ReflTransGen.refl)
  intro M x
  have norm : marg M.joint ∅ x = 1 := by
    rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint (sub_ac hG s)]
  have obs : marg (M.doJoint {t} x) {i} x = marg M.joint {i} x := by
    rcases mem_union.mp bi with ai|bi
    · have e := top_moment hG hr hv ev s M x {i} ∅ (by simp [tip_scope bt])
        (Or.inr (empty_subset _)) (Or.inl (singleton_subset_iff.mpr ai)) (Or.inl (empty_subset _))
      simpa only [union_empty,norm,mul_one] using e
    have e := top_moment hG hr hv ev s M x ∅ {i} (by simp [tip_scope bt])
      (Or.inl (empty_subset _)) (Or.inl (empty_subset _)) (Or.inl (singleton_subset_iff.mpr bi))
    simpa only [empty_union,norm,one_mul] using e
  have fac (w : State n) :
      (if ∀ k ∈ ({i} ∪ {t} : Finset _), w k = x k then M.joint w else 0) =
      (if ∀ k ∈ ({i} : Finset _), w k = x k then M.doJoint {t} x w else 0) * M.cpt t x (x t) := by
    have e := M.local_ t w x (by simp [J,bar])
    by_cases h : w t = x t
    · simp only [Model.doJoint,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),
        forall_mem_union,mem_singleton,forall_eq,h,e,ite_true,and_true]
      split <;> simp [mul_comm]
    simp [Model.doJoint,h]
  have ft : marg M.joint {t} x = M.cpt t x (x t) := by
    have eq (w : State n) : (if ∀ j ∈ ({t} : Finset _), w j = x j then M.joint w else 0) =
        M.doJoint {t} x w * M.cpt t x (x t) := by
      by_cases e : w t = x t
      · have et := M.local_ t w x (by simp [J,bar])
        simp [Model.doJoint,e,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),et,mul_comm]
      simp [Model.doJoint,e]
    rw [marg,sum_filter]
    simp only [mem_singleton,forall_eq] at eq ⊢
    simp only [eq,← sum_mul,M.sum_doJoint (sub_ac hG s),one_mul]
  rw [ft,← obs]
  simp only [marg,sum_filter,sum_mul]
  exact sum_congr rfl fun w _ => fac w


private theorem into_root (root : G t = ∅) (p : Reach G i t) : i = t := by
  rcases p.cases_tail with rfl|⟨j,_,e⟩
  · rfl
  simp [root] at e

private theorem top_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (root : G t = ∅)
    (sj : J.Sub G) (sink : ∀ i, t ∉ J i)
    (si : i ∈ scope G (canopy G V y)) (it : i ≠ t)
    (hi : i ∈ R 2 ∨ (i ∉ V ∧ DSep J {i} (insert t (R 3)) (R 2)))
    (a : Fin n) (p : Reach J a i) :
    (¬ Reach J a t) ∧
    ∀ j ∈ scope G (canopy G V y), j ≠ t → i ≠ j →
      (j ∈ R 3 ∨ (j ∉ V ∧ DSep J {j} (insert t (R 2)) (R 3))) →
      (i ∈ V ∨ j ∈ V) → ¬ Reach J a j := by
  have ac := sub_ac hG sj
  have hx : ({i} : Finset _) ⊆ R 2 ∨
      (Disjoint {i} V ∧ DSep J {i} (insert t (R 3)) (R 2)) := by
    simpa [it] using hi
  constructor
  · intro q
    have e := into_root root (reach_mono sj q)
    subst a
    exact it (reach_from_sink sink p).symm
  intro j sj' jt ij hj one r
  apply clash ac _ ij p r
  intro M x
  have q := top_moment hG hr hv ev sj M x {i} {j} (union_subset (singleton_subset_iff.mpr si) (singleton_subset_iff.mpr sj'))
    (by simpa using one) hx (by simpa using hj)
  rwa [action_sink ac M sink (by simp [jt.symm,it.symm])] at q

/- Keep the part leading from h to the first member a of V, and make
a the only exit. Paths onwards from a avoiding arrows out of T survive. -/
private theorem isolate_path (hG : Acyclic G) (tv : t ∈ V) (_av : a ∈ V)
    (_nh : h ∉ V) (p : Reach (under G V) h a) :
    ∃ J : Graph (Fin n), J.Sub G ∧ (∀ i, t ∉ J i) ∧ Reach J h a ∧
      (∀ j, Reach (under G {t}) a j → Reach J a j) ∧
      ∀ X Z, X ⊆ V → a ∉ X → a ∈ Z → DSep J {h} X Z := by
  classical
  let L := ancestors (under G V) {a}
  let J : Graph (Fin n) := fun i =>
    if i ∈ L then under G V i else under G {t} i \ (L \ {a})
  have sub : J.Sub G := by
    intro i j e
    unfold J at e; split at e
    · exact (mem_sdiff.mp e).1
    exact (mem_sdiff.mp (mem_sdiff.mp e).1).1
  have la : a ∈ L := seed_mem_ancestors _ _ (mem_singleton_self _)
  have only (i) (il : i ∈ L) (iv : i ∈ V) : i = a :=
    reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) ((mem_ancestors_singleton_iff _ _ _).mp il)
  refine ⟨J,sub,?_,?_,?_,?_⟩
  · intro i; unfold J; split <;> simp [under,tv]
  · clear _nh; induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head e q ih =>
      exact ih.head (by simpa only [J,L,ite_eq_left ((mem_ancestors_singleton_iff _ _ _).mpr q)] using e)
  · obtain ⟨r,rank⟩ := id hG
    intro j q
    have le (i) (hi : i ∈ L) : r i ≤ r a :=
      reach_rank rank (reach_mono (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp hi))
    induction q with
    | refl => exact .refl
    | @tail i j q e ih =>
      have gi := reach_mono (sub_under _ _) q
      have ni : i ∉ L \ {a} := by
        intro hi
        exact (not_lt_of_ge (le i (mem_sdiff.mp hi).1))
          (reach_rank_strict rank gi (by simpa [eq_comm] using (mem_sdiff.mp hi).2))
      have nj : j ∉ L := fun hi => (not_lt_of_ge (le _ hi))
        ((reach_rank rank gi).trans_lt (rank _ _ (mem_sdiff.mp e).1))
      exact ih.tail (by rw [show J j = _ from ite_eq_right nj]; exact mem_sdiff.mpr ⟨e,ni⟩)
  intro X Z xv ax az
  apply sep_coloring (· ∈ L)
  · simpa [L,mem_ancestors_singleton_iff] using p
  · exact fun i hi il => ax (only i il (xv hi) ▸ hi)
  intro c _ i hi ni j hj nj
  have edge (i) (hi : i ∈ insert c (J c)) (ni : i ∉ Z) : i ∈ L ↔ c ∈ L := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    unfold J at e; split at e
    next hc => exact iff_of_true (ancestors_parent_closed _ _ hc e) hc
    next hc => exact iff_of_false (fun h => (mem_sdiff.mp e).2
      (mem_sdiff.mpr ⟨h,by simp [ne_of_mem_of_not_mem az ni |>.symm]⟩)) hc
  exact (edge i hi ni).trans (edge j hj nj).symm

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem anc_piece (hc : i ∈ ancestors G (insert y V)) :
    i ∈ canopy G V y ∨ i ∈ ancestors G V := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hv with rfl|hv
  · rcases reach_under_or_through V p with q|⟨u,hu,q,_⟩
    · exact Or.inl ((mem_ancestors_singleton_iff _ _ _).mpr q)
    exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,q⟩)
  exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hv,p⟩)

private def Zone (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ canopy G V y ∨
    ∃ h ∈ canopy G V y, h ∈ ancestors G V ∧ i ∈ band G V h

private theorem zone_edge (hc : j ∈ ancestors G (insert y V)) (e : i ∈ G j)
    (ni : i ∉ V) : Zone G V y i ↔ Zone G V y j := by
  have top (h : j ∈ canopy G V y) : i ∈ canopy G V y :=
    ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,ni⟩)
  rcases anc_piece hc with h|h
  · exact iff_of_true (Or.inl (top h)) (Or.inl h)
  constructor
  · rintro (hi|⟨v,hv,av,bi⟩)
    · exact Or.inr ⟨i,hi,ancestors_parent_closed _ _ h e,
        in_band.mpr ((clan_edge h e ni).mp clan_self)⟩
    exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mp (in_band.mp bi))⟩
  rintro (hj|⟨v,hv,av,bj⟩)
  · exact Or.inl (top hj)
  exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mpr (in_band.mp bj))⟩

/- Failure of the outcome removal test places each remaining variable
in a family connected to the outcome. -/
private theorem zone_cover (ny : y ∉ V) (ha : a ∈ V)
    (sep : ¬ DSep G {y} {a} (V \ {a})) :
    ∃ c, Zone G V y c ∧ a ∈ insert c (G c) := by
  by_contra hn
  apply sep
  apply sep_coloring (fun i => Zone G V y i ∧ i ∉ V)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)),ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => h.2 ha
  rw [union_assoc,singleton_union a,← erase_eq,insert_erase ha,singleton_union,erase_eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ {a}) :
      (Zone G V y k ∧ k ∉ V) ↔ Zone G V y c := by
    have f (z : Zone G V y c) : k ∉ V := by
      intro kv
      have e : k = a := by_contra fun ne => nk (mem_sdiff.mpr ⟨kv,by simp [ne]⟩)
      exact hn ⟨c,z,e ▸ hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => (zone_edge hc e z.2).mp z.1,fun z => ⟨(zone_edge hc e (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem red_y (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t) :
    ¬ DSep G {y} {a} (V \ {a}) := by
  have ab := (apart hr).2.2.2.2.2
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with aa|bb
  · have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 \ {a} ∪ R 3) := by
      ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
      have := disjoint_left.mp ab aa
      grind
    rw [e]; exact (red.1 a aa).2
  have e : insert t (R 2 ∪ R 3) \ {a} = insert t (R 2 ∪ R 3 \ {a}) := by
    ext i; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]
    have := disjoint_right.mp ab bb
    grind
  rw [e]; exact (red.2 a bb).2

private theorem sink_block {X : Finset (Fin n)}
    (_hh : h ∈ ancestors G V) (ha : a ∈ band G V h) (av : a ∈ V)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) (xv : X ⊆ V)
    (dis : Disjoint (scope G (band G V h)) X) :
    DSep G X {a} (V \ (insert a X)) := by
  apply DSep.symm
  apply sep_coloring (fun i => i ∈ band G V h ∧ (i = a ∨ i ∉ V))
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨ha,Or.inl rfl⟩
  · exact fun i hi p => disjoint_left.mp dis (self_scope p.1) hi
  have e : {a} ∪ X ∪ (V \ insert a X) = V := by
    ext i
    have x : i ∈ X → i ∈ V := fun h => xv h
    have a' : i = a → i ∈ V := by rintro rfl; exact av
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [e]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ insert a X) :
      (k ∈ band G V h ∧ (k = a ∨ k ∉ V)) ↔ c ∈ band G V h := by
    by_cases kv : k ∈ V
    · have vv : k = a ∨ k ∈ X := mem_insert.mp (by_contra fun e => nk (mem_sdiff.mpr ⟨kv,e⟩))
      rcases vv with rfl|x
      · have eq := (mem_insert.mp hk).resolve_right (sink _ hc)
        rw [← eq]; simp
      exact iff_of_false (fun z => disjoint_left.mp dis (self_scope z.1) x)
        (fun z => disjoint_left.mp dis (in_scope.mpr ⟨_,z,hk⟩) x)
    simp only [kv,not_false_eq_true,or_true,and_true,in_band]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact clan_edge hc e kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem terminal_tip (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (ha : a ∈ V) (ne : a ≠ t)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) : Tip G V y a := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨c,hc,ac⟩ := zone_cover ny ha (red_y hr red ev ha ne)
  rcases hc with hc|⟨h,ht,hh,bc⟩
  · exact ⟨ha,c,hc,(mem_insert.mp ac).resolve_left (ne_of_mem_of_not_mem ha (hidden_top ny hc))⟩
  have eq := (mem_insert.mp ac).resolve_right (sink c (clan_sub hh (in_band.mp bc)))
  subst c
  have pure := band_pure hG hr hv ev hh ht
  have no (X) (xv : X ⊆ V) (d : Disjoint (scope G (band G V h)) X) :=
    sink_block hh bc ha sink xv d
  exfalso
  have aa := self_scope (G := G) bc
  subst V
  rcases mem_union.mp ((mem_insert.mp ha).resolve_left ne) with h2|h3
  · apply (red.1 a h2).1
    have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 3)) = R 2 \ {a} := by
      ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
      have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
      grind
    rw [← e]
    exact no _ (insert_subset_insert _ subset_union_right)
      (pure.resolve_right (fun d => disjoint_left.mp d aa (mem_insert_of_mem h2)))
  apply (red.2 a h3).1
  have e : insert t (R 2 ∪ R 3) \ insert a (insert t (R 2)) = R 3 \ {a} := by
    ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    have d : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
    grind
  rw [← e]
  exact no _ (insert_subset_insert _ subset_union_left)
    (pure.resolve_left (fun d => disjoint_left.mp d aa (mem_insert_of_mem h3)))

private def Leads (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A : Finset (Fin n)) (i : Fin n) :=
  ∃ v ∈ A, Tip G V y v ∧ Reach (under G {t}) i v

private def Other (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (B : Finset (Fin n)) (i : Fin n) :=
  Reach (under G {t}) i t ∨ Leads G V t y B i

/- In a reduced binding, a latest descendant in V is either T or has
an arrow into the ancestors of Y reached without crossing V. -/
private theorem routes (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (hi : i ∈ ancestors G V) :
    Leads G V t y (R 2) i ∨ Other G V t y (R 3) i := by
  classical
  obtain ⟨r,rank⟩ := id hG
  let D := V.filter (Reach G i)
  obtain ⟨k,hk,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  obtain ⟨v,hv',mx⟩ := D.exists_max_image r ⟨k,mem_filter.mpr ⟨hk,q⟩⟩
  obtain ⟨vv,p⟩ := mem_filter.mp hv'
  have sink (c) (hc : c ∈ ancestors G V) (e : v ∈ G c) : False := by
    obtain ⟨j,hj,f⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    exact (not_lt_of_ge (mx _ (mem_filter.mpr ⟨hj,(p.tail e).trans f⟩)))
      ((rank _ _ e).trans_le (reach_rank rank f))
  have tt (p : Reach G i t) : Other G V t y (R 3) i :=
    Or.inl (reach_under_of_rank rank _ p fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
  by_cases ne : v = t
  · exact Or.inr (tt (ne ▸ p))
  have tip := terminal_tip hG hr hv red ev vv ne sink
  rcases reach_under_or_through {t} p with q|⟨u,hu,q,_⟩
  · rw [ev] at vv
    rcases mem_union.mp ((mem_insert.mp vv).resolve_left ne) with va|vb
    · exact Or.inl ⟨v,va,tip,q⟩
    exact Or.inr (Or.inr ⟨v,vb,tip,q⟩)
  exact Or.inr (tt (mem_singleton.mp hu ▸ q))

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
/- Classify ancestors by whether they reach an A tip in the graph
with arrows out of T removed. The moment tests exclude reaching both
an A tip and either T or a B tip. The first member of V reached from
an internal outcome ancestor must respect the same classification. -/
private def PaintOK (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) :=
  (∀ i, Leads G V t y A i → ¬ Other G V t y B i) ∧
  (∀ h ∈ canopy G V y, ∀ i ∈ V, Reach (under G V) h i →
    (i ∈ insert t A → ¬ Other G V t y B i) ∧
    (i ∈ B → ¬ Leads G V t y A i))

private theorem lead_edge (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (hj : j ∈ ancestors G V) (e : i ∈ G j) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ Leads G V t y (R 2) j := by
  have e' : i ∈ under G {t} j := mem_sdiff.mpr ⟨e,by simp [nt]⟩
  constructor
  · intro hi
    apply (routes hG hr hv red ev hj).resolve_right
    rintro (p|⟨v,hv,tip,q⟩)
    · exact ok.1 _ hi (Or.inl (p.head e'))
    exact ok.1 _ hi (Or.inr ⟨_,hv,tip,q.head e'⟩)
  rintro ⟨v,hv,tip,q⟩
  exact ⟨_,hv,tip,q.head e'⟩

private theorem band_paint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y)
    (si : i ∈ scope G (band G V h)) (iv : i ∈ V) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ i ∈ R 2 := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tv : t ∈ V := by simp [ev]
  have u := hh
  rw [← cut_anc] at u
  obtain ⟨k,kv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
  have kb : k ∈ band G V h := by
    have eq (b) (r : Reach (under G V) b k) : Clan G V h b ↔ Clan G V h k := by
      induction r using Relation.ReflTransGen.head_induction_on with
      | refl => rfl
      | head e q ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,kv,reach_mono (sub_under _ _) q⟩)
          (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).trans ih
    exact in_band.mpr ((eq _ p).mp clan_self)
  have parity : Leads G V t y (R 2) i ↔ Leads G V t y (R 2) k := by
    obtain ⟨c,hc,e⟩ := in_scope.mp si
    have d := clan_sub hh (in_band.mp hc)
    have first : Leads G V t y (R 2) i ↔ Leads G V t y (R 2) c := by
      rcases mem_insert.mp e with rfl|g
      · rfl
      exact lead_edge hG hr hv red ev ok d g nt
    apply first.trans
    exact clan_ind hh _ (fun _ b _ g n =>
      lead_edge hG hr hv red ev ok (clan_sub hh (in_band.mp b)) g
        (ne_of_mem_of_not_mem tv n).symm) hc kb
  obtain ⟨ca,cb⟩ := ok.2 h ht k kv p
  have iv' := iv
  rw [ev] at iv' kv
  rw [parity]
  rcases band_pure hG hr hv ev hh ht with d|d
  · have ia := (mem_union.mp ((mem_insert.mp iv').resolve_left nt)).resolve_right (fun x => disjoint_left.mp d si (mem_insert_of_mem x))
    have ka : k ∈ insert t (R 2) := mem_insert.mpr ((mem_insert.mp kv).imp_right
      (fun h => (mem_union.mp h).resolve_right (fun x => disjoint_left.mp d (self_scope kb) (mem_insert_of_mem x))))
    exact iff_of_true ((routes hG hr hv red ev (clan_sub hh (in_band.mp kb))).resolve_right (ca ka)) ia
  have nk := disjoint_left.mp d (self_scope kb)
  have bk := (mem_union.mp ((mem_insert.mp kv).resolve_left (fun e => nk (mem_insert.mpr
    (Or.inl e))))).resolve_left (fun e => nk (mem_insert_of_mem e))
  exact iff_of_false (cb bk) (fun e => disjoint_left.mp d si (mem_insert_of_mem e))

private theorem painted (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3))
    (ok : PaintOK G V t y (R 2) (R 3))
    (iv : i ∈ V) (nt : i ≠ t) :
    Leads G V t y (R 2) i ↔ i ∈ R 2 := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨c,hc,e⟩ := zone_cover ny iv (red_y hr red ev iv nt)
  rcases hc with hc|⟨h,ht,hh,b⟩
  · have tip : Tip G V y i := ⟨iv,c,hc,(mem_insert.mp e).resolve_left
      (ne_of_mem_of_not_mem iv (hidden_top ny hc))⟩
    rw [ev] at iv
    rcases mem_union.mp ((mem_insert.mp iv).resolve_left nt) with ia|ib
    · exact iff_of_true ⟨i,ia,tip,.refl⟩ ia
    exact iff_of_false (fun l => ok.1 i l (Or.inr ⟨i,ib,tip,.refl⟩)) (disjoint_right.mp ab ib)
  exact band_paint hG hr hv red ev ok hh ht (in_scope.mpr ⟨_,b,e⟩) iv nt

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

private theorem paint_ok (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (root : G t = ∅) (ev : V = insert t (R 2 ∪ R 3)) :
    PaintOK G V t y (R 2) (R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have tv : t ∈ V := by simp [ev]
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have pair := disjoint_insert_left.mpr ⟨tb,ab⟩
  constructor
  · rintro i ⟨v,va,tip,q⟩
    have r := top_source hG hr hv ev root (sub_under G {t}) (by intro i; simp [under])
      (tip_scope tip) (ne_of_mem_of_not_mem va ta) (Or.inl va) i q
    rintro (it|⟨j,jb,tj,p⟩)
    · exact r.1 it
    exact r.2 j (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
      (ne_of_mem_of_not_mem va (disjoint_right.mp ab jb)) (Or.inl jb) (Or.inl tip.1) p
  intro h hh i iv p
  have nh := hidden_top ny hh
  have ht := (ne_of_mem_of_not_mem tv nh).symm
  obtain ⟨J,s,sink,q,lift,sep⟩ := isolate_path hG tv iv nh p
  have left : insert t (R 2) ⊆ V := by rw [ev]; exact insert_subset_insert _ subset_union_left
  have right : insert t (R 3) ⊆ V := by rw [ev]; exact insert_subset_insert _ subset_union_right
  constructor
  · intro ia
    have ne : i ≠ t := by
      rintro rfl
      exact ht (into_root root (reach_mono s q))
    have m := (mem_insert.mp ia).resolve_left ne
    have outside : i ∉ insert t (R 3) := by simp [ne,disjoint_left.mp ab m]
    have r := top_source hG hr hv ev root s sink (self_scope hh) ht
      (Or.inr ⟨nh,sep _ _ right outside m⟩) h .refl
    rintro (it|⟨j,jb,tj,pj⟩)
    · exact r.1 (q.trans (lift _ it))
    exact r.2 j (tip_scope tj) (ne_of_mem_of_not_mem jb tb)
      (ne_of_mem_of_not_mem tj.1 nh).symm (Or.inl jb) (Or.inr tj.1) (q.trans (lift _ pj))
  rintro ib ⟨j,ja,tj,pj⟩
  have r := top_source hG hr hv ev root s sink (tip_scope tj) (ne_of_mem_of_not_mem ja ta)
    (Or.inl ja) h (q.trans (lift _ pj))
  exact r.2 h (self_scope hh) ht (ne_of_mem_of_not_mem tj.1 nh)
    (Or.inr ⟨nh,sep _ _ left (disjoint_right.mp pair ib) ib⟩) (Or.inl tj.1) .refl


private theorem pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    t ∉ ancestors G (R 2 ∪ R 3) := by
  intro h
  obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  have nt : t ∉ R 2 ∪ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  have f (v) (m : v ∈ R 2 ∪ R 3) (tip : Tip G (insert t (R 2 ∪ R 3)) y v)
      (q : Reach (under G {t}) i v) : False :=
    tip_pre hG hr hv rfl tip m (p.trans (reach_mono (sub_under _ _) q))
  rcases routes hG hr hv red rfl (seed_mem_ancestors _ _ (mem_insert_of_mem hi)) with
      ⟨v,m,tip,q⟩|q|⟨v,m,tip,q⟩
  · exact f v (mem_union_left _ m) tip q
  · obtain ⟨rank,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d (reach_mono (sub_under _ _) q)))
      (reach_rank_strict d p (ne_of_mem_of_not_mem hi nt).symm)
  exact f v (mem_union_right _ m) tip q

private theorem pre_edge (hG : Acyclic G) (pre : t ∉ ancestors G U)
    (hc : i ∈ ancestors G (insert t U)) (e : j ∈ G i) : j ≠ t := by
  rintro rfl
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hk with rfl|hk
  · obtain ⟨r,d⟩ := hG
    exact (not_lt_of_ge (reach_rank d p)) (d _ _ e)
  exact pre ((mem_ancestors_iff_reaches _ _ _).mpr ⟨k,hk,p.head e⟩)

/- With a root treatment, the classification separates A from the
treatment and B in the ancestral graph. -/
private theorem no_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (np : t ∉ ancestors G (R 2 ∪ R 3)) (ev : V = insert t (R 2 ∪ R 3)) (ok : PaintOK G V t y (R 2) (R 3)) :
    R 2 = ∅ := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  refine eq_empty_iff_forall_notMem.mpr ?_
  intro a ha
  apply (red.1 a ha).1
  have tV : t ∈ V := by simp [ev]
  have aV : a ∈ V := by simp [ev,ha]
  apply sep_coloring (fun i => ¬ Leads G V t y (R 2) i)
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact fun h => ok.1 _ h (Or.inl .refl)
    have iv : i ∈ V := by simp [ev,hi]
    exact fun h => disjoint_right.mp ab hi ((painted hG hr hv red ev ok iv
      (ne_of_mem_of_not_mem hi tb)).mp h)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact not_not.mpr ((painted hG hr hv red ev ok aV (ne_of_mem_of_not_mem ha ta)).mpr ha)
  have eq : insert t (R 3) ∪ {a} ∪ (R 2 \ {a}) = V := by
    rw [ev]; ext i
    have h : i = a → i ∈ R 2 := by rintro rfl; exact ha
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (_nk : k ∉ (R 2 \ {a})) :
      Leads G V t y (R 2) k ↔ Leads G V t y (R 2) c := by
    rcases mem_insert.mp hk with rfl|g
    · rfl
    exact lead_edge hG hr hv red ev ok hc g (pre_edge hG np (ev ▸ hc) g)
  exact not_congr ((aux i hi ni).trans (aux j hj nj).symm)

private theorem backdoor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (v : V = insert t (R 2 ∪ R 3)) :
    DSep (under G {t}) {t} {y} (R 2 ∪ R 3) := by
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have ny : y ∉ V := by simp [v,ty.symm,ya,yb]
  have tv : t ∈ V := by simp [v]
  have nt : ¬ Zone G V y t := by
    rintro (ht|⟨h,ht,ah,b⟩)
    · exact hidden_top ny ht tv
    rcases band_pure hG hr hv v ah ht with d|d <;>
      exact disjoint_left.mp d (self_scope b) (mem_insert_self _ _)
  apply DSep.symm
  apply sep_coloring (fun i => Zone G V y i)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
  · simpa using nt
  intro c hc i hi ni j hj nj
  have e : {y} ∪ {t} ∪ (R 2 ∪ R 3) = insert y V := by rw [union_assoc,singleton_union,singleton_union,v]
  rw [e] at hc
  obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have gc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hk,reach_mono (sub_under _ _) p⟩
  have aux (i) (hi : i ∈ insert c (under G {t} c)) (ni : i ∉ R 2 ∪ R 3) :
      Zone G V y i ↔ Zone G V y c := by
    rcases mem_insert.mp hi with rfl|g
    · rfl
    exact zone_edge gc (mem_sdiff.mp g).1 (by rw [v]; simp [ni,show i ≠ t by simpa using (mem_sdiff.mp g).2])
  exact (aux _ hi ni).trans (aux _ hj nj).symm

private theorem avoid_sub {S : Finset (Fin n)} (np : t ∉ ancestors G U)
    (sub : S ⊆ U) : t ∉ ancestors G S := by
  intro h
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact np ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,sub hv,p⟩)

private theorem root_sep (hG : Acyclic G) (root : G t = ∅)
    (np : t ∉ ancestors G (insert a U)) : DSep G {t} {a} U := by
  have at' : a ≠ t := by
    rintro rfl
    exact np (seed_mem_ancestors _ _ (mem_insert_self _ _))
  apply sep_coloring (· = t) (by simp) (by simp [at'])
  rw [union_assoc,singleton_union,singleton_union]
  intro c hc i hi _ j hj _
  have e (k) (hk : k ∈ insert c (G c)) : k = t ↔ c = t := by
    rcases mem_insert.mp hk with rfl|g
    · rfl
    exact iff_of_false (pre_edge hG np hc g) (by rintro rfl; simp [root] at g)
  exact (e _ hi).trans (e _ hj).symm

/- In the graph with a root treatment, summing over its values
removes it from the conditioning set of an outcome removal. -/
private theorem forget_root (hG : Acyclic G) (root : G t = ∅)
    (np : t ∉ ancestors G (insert a U)) (ty : t ≠ y)
    (ay : a ≠ y) (au : a ∉ U) (yu : y ∉ U)
    (ds : DSep G {y} {a} (insert t U)) : DSep G {a} {y} U := by
  have nt : t ∉ insert a U := fun h => np (seed_mem_ancestors _ _ h)
  obtain ⟨ta,tu⟩ := not_or.mp (mt mem_insert.mpr nt)
  apply completeSep (by simp [ay]) (by simp [au]) (by simp [yu])
  intro M w
  have he (z : State n) :
      cond M.joint {a} (insert t ({y} ∪ U)) z = cond M.joint {a} U z := by
    rw [← union_insert,globalMarkov hG M ds.symm]
    exact globalMarkov hG M (root_sep hG root np).symm z
  have tu' : t ∉ ({y} ∪ U) := by simp [ty,tu]
  have sumOne : ∑ v, cond M.joint {t} ({y} ∪ U) (Function.update w t v) = 1 := by
    have q := sum_cond_added M.joint ∅ ({y} ∪ U) (notMem_empty t) tu' w
    rw [insert_empty,show cond M.joint ∅ ({y} ∪ U) w = 1 by
      rw [cond,empty_union,div_self (positive_margin _ _ _).ne']] at q
    exact q
  rw [← tot M {a} ({y} ∪ U) (by simp [ta] : t ∉ ({a} : Finset _)) tu' w]
  simp only [he,const_cond M.joint (by simp [ta] : t ∉ ({a} : Finset _)) tu,← mul_sum,sumOne,mul_one]

private theorem decompose (ds : DSep G (insert t B) {a} A)
    (ab : Disjoint A B) (na : a ∉ A) : DSep G {a} B A := by
  obtain ⟨P,l,r,h⟩ := moral_region _ ds.symm
  apply sep_coloring P
  · exact fun _ hi => l _ hi (by rwa [mem_singleton.mp hi])
  · exact fun _ hi => r _ (mem_insert_of_mem hi) (disjoint_right.mp ab hi)
  intro c hc i hi ni j hj nj
  have mem : c ∈ ancestors G ({a} ∪ insert t B ∪ A) := by
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have sub : {a} ∪ B ∪ A ⊆ ({a} ∪ insert t B ∪ A) :=
      union_subset_union (union_subset_union Subset.rfl (subset_insert _ _)) Subset.rfl
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,sub hv,p⟩
  exact ⟨h _ mem _ hi ni _ hj nj,h _ mem _ hj nj _ hi ni⟩

private theorem root_empty (hG : Acyclic G) (root : G t = ∅)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : R 2 = ∅ ∧ R 3 = ∅ := by
  have np := pre hG hr hv red
  have e := no_A hG hr hv red np rfl (paint_ok hG hr hv root rfl)
  refine ⟨e,eq_empty_iff_forall_notMem.mpr ?_⟩
  intro b hb
  apply (red.2 _ hb).1
  rw [e,insert_empty]
  apply root_sep hG root
  rw [← erase_eq,insert_erase hb]
  exact avoid_sub np subset_union_right
end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/- Run the same reduction first in G and then in the graph with
incoming arrows at t deleted. -/
private theorem reduce_valid (hG : Acyclic G) (P : (Fin 4 → Finset (Fin n)) → Prop)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → P R)
    (step : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ →
        (D i).HoldsSets G (isolateRole R i v) → P (remove R i v) → P R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    P R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply step R hr i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact not_or.mp (fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩)


end
end ProductAverage

namespace Context
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ} {G J : Graph (Fin n)} {t y : Fin n}
  {R : Fin 4 → Finset (Fin n)} {A B K L : Finset (Fin n)}

def both (t y : Fin n) (A K : Finset (Fin n)) :
    Fin 5 → Finset (Fin n) := ![{t},{y},∅,A,K]

theorem sepSub {X Y Z : Finset (Fin n)} (s : J.Sub G) (d : DSep G X Y Z) :
    DSep J X Y Z := by
  have a (S : Finset (Fin n)) : ancestors J S ⊆ ancestors G S := by
    intro i hi
    obtain ⟨j,hj,p⟩ := SetTools.anc_iff_reaches.mp hi
    exact SetTools.anc_iff_reaches.mpr ⟨j,hj,SetTools.reaches_sub s p⟩
  apply SetTools.transferSep d
  rintro i j _ _ ⟨hi,hj,h|h|⟨c,hc,e,f⟩⟩
  · exact ⟨a _ hi,a _ hj,Or.inl (s _ h)⟩
  · exact ⟨a _ hi,a _ hj,Or.inr (Or.inl (s _ h))⟩
  · exact ⟨a _ hi,a _ hj,Or.inr (Or.inr ⟨c,a _ hc,s _ e,s _ f⟩)⟩

theorem cutSub (G : Graph (Fin n)) (U : Finset (Fin n)) : (bar G U).Sub G := by
  intro i
  unfold bar
  split
  · exact empty_subset _
  · exact Subset.rfl

theorem snoc6 {α : Type} (p : Fin 6 → α) (a : α) :
    Fin.snoc p a = ![p 0, p 1, p 2, p 3, p 4, p 5, a] := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
    revert i; decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def Ready (G J : Graph (Fin n)) (t : Fin n) (S : Finset (Fin n)) : Prop :=
  J = G ∨ (J = bar G {t} ∧ t ∉ ancestors G S)

theorem Ready.shrink {S U : Finset (Fin n)} (r : Ready G J t S) (h : U ⊆ S) :
    Ready G J t U := r.imp_right fun ⟨e,p⟩ =>
      ⟨e,fun q => p (Laws.ancestors_seed_mono G h q)⟩

theorem Ready.cut {S : Finset (Fin n)} (r : Ready G J t S) :
    (bar G {t}).Sub J := by
  rcases r with rfl|⟨rfl,_⟩
  · exact cutSub _ _
  · exact fun _ => Subset.rfl

theorem Ready.unary {S : Finset (Fin n)} {v : Fin n} (r : Ready G J t S) (h : A ⊆ S)
    (hv : v ∈ A) (d : DSep J {v} {t} (A \ {v})) :
    (t ∉ ancestors G (A \ {v}) ∧ t ∉ ancestors G {v}) ∨ DSep G {v} {t} (A \ {v}) := by
  rcases r.shrink h with rfl|⟨_,p⟩
  · exact Or.inr d
  · exact Or.inl ⟨fun q => p (Laws.ancestors_seed_mono G sdiff_subset q),
      fun q => p (Laws.ancestors_seed_mono G (singleton_subset_iff.mpr hv) q)⟩

theorem final_left {v : Fin n}
    (r : Ready G J t (A ∪ K)) (hv : v ∈ A)
    (d : DSep J (insert t K) {v} (A \ {v}) ∨
      DSep J {y} {v} (insert t ((A \ {v}) ∪ K))) :
    D_1_1 1 n G (isolateRole (both t y A K) 1 v) := by
  rcases d with d | d
  · have a := (Laws.sep_subset d (singleton_subset_iff.mpr (mem_insert_self t K)) Subset.rfl).symm
    have b : DSep (bar G {t}) {v} K (insert t (A \ {v})) := by
      have e : insert t K = K ∪ {t} := by simp
      rw [e] at d
      simpa using sepSub r.cut (weak_union d.symm)
    apply Or.inr
    simp [D_1_1, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, both, isolateRole,
      remove, snoc5]
    exact ⟨SetTools.sepEmpty _ _ _, r.unary subset_union_left hv a, by simpa [union_comm] using b⟩
  · apply Or.inl
    simpa [D_1_1, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, both, isolateRole,
      remove, snoc5] using sepSub r.cut d

theorem final_right {v : Fin n}
    (r : Ready G J t (A ∪ K)) (hv : v ∈ K)
    (d : DSep J (insert t A) {v} (K \ {v}) ∨
      DSep J {y} {v} (insert t (A ∪ (K \ {v})))) :
    D_1_1 2 n G (isolateRole (both t y A K) 2 v) := by
  rcases d with d | d
  · have a := (Laws.sep_subset d (singleton_subset_iff.mpr (mem_insert_self t A)) Subset.rfl).symm
    have b : DSep (bar G {t}) {v} A (insert t (K \ {v})) := by
      have e : insert t A = A ∪ {t} := by simp
      rw [e] at d
      simpa using sepSub r.cut (weak_union d.symm)
    apply Or.inr
    refine ⟨∅, empty_subset _, ?_⟩
    simp [D_1_1, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, both, isolateRole,
      isolateSet, remove, snoc5, snoc6]
    exact ⟨SetTools.sepEmpty _ _ _, r.unary subset_union_right hv a, by simpa [union_comm] using b⟩
  · apply Or.inl
    simpa [D_1_1, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion, both, isolateRole,
      remove, snoc5] using sepSub r.cut d

theorem final_step (hr : Binding R t y)
    (r : Ready G J t (R 2 ∪ R 3))
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (ProductAverage.D i).HoldsSets J (isolateRole R i v))
    (ih : GraphCond.PrunedBy C_1_1.sets D_1_1 n G
      (both t y (remove R i v 2) (remove R i v 3))) :
    GraphCond.PrunedBy C_1_1.sets D_1_1 n G (both t y (R 2) (R 3)) := by
  rcases two i with rfl | rfl
  · apply GraphCond.PrunedBy.step _ (1 : Fin 3) v hin
    · exact final_left r hin ((ProductAverage.dropA_iff _ hr v).mp hd)
    · convert ih using 1
      funext j
      rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [remove,both]
  · apply GraphCond.PrunedBy.step _ (2 : Fin 3) v hin
    · exact final_right r hin ((ProductAverage.dropB_iff _ hr v).mp hd)
    · convert ih using 1
      funext j
      rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [remove,both]

/-- The product-average proof first removes variables in G, then in the
graph with randomized treatment. The latter steps only involve sets of
non-descendants of t. -/
theorem final_product (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (ProductAverage.F.bindSets R) t y) :
    GraphCond.PrunedBy C_1_1.sets D_1_1 n G (both t y (R 2) (R 3)) := by
  have ac := ProductAverage.sub_ac hG (cutSub G {t})
  let P (S : Fin 4 → Finset (Fin n)) := GraphCond.PrunedBy C_1_1.sets D_1_1 n G
    (both t y (S 2) (S 3))
  refine ProductAverage.reduce_valid hG P ?_
    (fun _ hs i v hin hd ih => final_step hs (Or.inl rfl) i v hin hd ih) hr hv
  intro S hs vs red
  have val : SetFormula.ValidAll (bar G {t}) (ProductAverage.F.bindSets S) t y :=
    fun card => (vs card).anti (cutSub _ _)
  refine ProductAverage.reduce_valid ac
    (fun Q => Ready G (bar G {t}) t (Q 2 ∪ Q 3) → P Q) ?_ ?_ hs val
    (Or.inr ⟨rfl,ProductAverage.pre hG hs vs red⟩)
  · intro Q hq vq rq _
    obtain ⟨e,f⟩ := ProductAverage.root_empty ac (by simp [bar]) hq vq rq
    apply GraphCond.PrunedBy.base
    simp [C_1_1, Crit.sets, Crit.HoldsSets, both, e, f]
  · intro Q hq i v hin hd ih r
    apply final_step hq r i v hin hd
    apply ih
    apply r.shrink
    have sub (j : Fin 4) : remove Q i v j ⊆ Q j := by
      by_cases e : j = i.succ.succ
      · subst j
        rw [remove, Function.update_self]
        exact sdiff_subset
      simp [remove, Function.update_of_ne e]
    exact union_subset_union (sub 2) (sub 3)

theorem eval_product (hr : Binding R t y) {card : Fin n → ℕ}
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (ProductAverage.F.bindSets R).eval M.joint x = simple M {t} {y} (R 2) (R 3) x := by
  have h := hr.disjoint 2 3 (by decide)
  rw [ProductAverage.eval_score hr, simple, av, av, ← total_mul (Pfree M (de h.symm)),
    ← total_union h, singleton_union]
  rfl

def Average (G : Graph (Fin n)) (t y : Fin n) (A K : Finset (Fin n)) : Prop :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) x,
    simple M {t} {y} A K x = M.effect t y x

theorem product_valid (hr : Binding R t y) (h : Average G t y (R 2) (R 3)) :
    SetFormula.ValidAll G (ProductAverage.F.bindSets R) t y := by
  intro card M x
  rw [eval_product hr, h card M x]

theorem subbinding (hr : Binding R t y) (ha : A ⊆ R 2) (hk : K ⊆ R 3) :
    Binding (k := 2) ![{t},{y},A,K] t y := by
  let Q : Fin 4 → Finset (Fin n) := ![{t},{y},A,K]
  have s (i) : Q i ⊆ R i := by
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with rfl|rfl|rfl|rfl
    · simp [Q,hr.treatment]
    · simp [Q,hr.outcome]
    · exact ha
    · exact hk
  exact ⟨rfl,rfl,fun i j hij => (hr.disjoint i j hij).mono (s i) (s j)⟩

theorem final_of_average (hG : Acyclic G) (hr : Binding R t y) (hk : K ⊆ R 3)
    (h : Average G t y (R 2) K) :
    GraphCond.PrunedBy C_1_1.sets D_1_1 n G (both t y (R 2) K) := by
  have b := subbinding hr Subset.rfl hk
  have u := product_valid b h
  exact final_product hG b u

theorem split_context (hr : Binding R t y)
    (hs : R 3 = K ∪ L) (hd : Disjoint K L)
    (hty : DSep (under G {t}) {t} {y} (R 2 ∪ R 3))
    (htk : DSep G {t} K (R 2 ∪ L))
    (hyl : DSep (bar G {t}) {y} L (insert t (R 2 ∪ K)))
    (hkl : DSep G K L ∅)
    (hf : GraphCond.PrunedBy C_1_1.sets D_1_1 n G (both t y (R 2) K)) :
    H n G R := by
  have eqQ : regroup ![[0], [1], [2], [4], [3]] (isolateSet R 0 (R 2)) =
      ![{t}, {y}, ∅, R 2, R 3] := by
    funext j
    rcases five j with rfl | rfl | rfl | rfl | rfl <;>
      simp [regroup, roleUnion, isolateSet, snoc4, hr.treatment, hr.outcome]
  apply GraphCond.Pruned.base
  refine Or.inr ⟨R 2, Subset.rfl, ?_, ?_⟩
  · simpa [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, isolateSet,
      snoc4, hr.treatment, hr.outcome] using
      (SetTools.sepEmpty G ({t} ∪ {y}) (R 3 ∪ R 2)).symm
  rw [eqQ,hs]
  rw [hs] at hty
  have he : K \ L = K := sdiff_eq_self_of_disjoint hd
  apply GraphCond.PrunedBy.base
  refine Or.inr ⟨L, subset_union_right, ?_, ?_⟩
  · simpa [W_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, isolateSet, snoc5,
      he, hd] using (show DSep (under G {t}) {t} {y} (R 2 ∪ (K ∪ L)) ∧
        DSep G {t} K (R 2 ∪ L) ∧ DSep (bar G {t}) {y} L (insert t (R 2 ∪ K)) ∧ DSep G K L ∅
        from ⟨hty,htk,hyl,hkl⟩)
  · convert hf using 1
    funext j
    rcases five j with rfl | rfl | rfl | rfl | rfl <;>
      simp [regroup, roleUnion, isolateSet, snoc5, both, he, hd]

theorem cancel_split (hG : Acyclic G) (hr : Binding R t y)
    (hs : R 3 = K ∪ L) (hd : Disjoint K L)
    (htk : DSep G {t} K (R 2 ∪ L))
    (hyl : DSep G {y} L (insert t (R 2 ∪ K)))
    (hkl : DSep G K L ∅)
    {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i))) :
    shape M {t} {y} (R 2) (R 3) = simple M {t} {y} (R 2) K ∧
      simple M {t} {y} (R 2) (R 3) = simple M {t} {y} (R 2) K := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  rw [hs] at tb yb ab ⊢
  simp only [mem_union,not_or] at tb yb
  have a := disjoint_union_right.mp ab
  have h : Disjoint L ({y} ∪ ({t} ∪ (R 2 ∪ K))) := by
    simp [yb.2,tb.2,a.2.symm,hd.symm]
  have e : P M {y} ({t} ∪ (R 2 ∪ (K ∪ L))) = P M {y} ({t} ∪ (R 2 ∪ K)) := by
    rw [show {t} ∪ (R 2 ∪ (K ∪ L)) = L ∪ ({t} ∪ (R 2 ∪ K)) by ac_rfl]
    exact obs M hG (by simpa using hyl) (by simp [yb.2]) (by simp [ty.symm,ya,yb.1])
      (disjoint_union_right.mp h).2
  have f := Pfree M h
  have u : inner M {t} {y} (R 2) K L = av M K ∅ (P M {y} ({t} ∪ (R 2 ∪ K))) := by
    rw [inner,e,av_change M (indep M hG hkl hd)]
  constructor
  · have v : Free L (inner M {t} {y} (R 2) K L) := by
      rw [u]
      exact av_free M (de hd.symm) f
    rw [shape,cancel_ratio M hG (by simp [ta]) (by simp [tb.1]) (by simp [tb.2])
        a.1 hd htk v,u,simple]
  · rw [simple, simple, e, av_split0 M hd, av_const M hd.symm f]

/-- An arbitrary part of the inner set can cancel. Only the retained
part enters the final sequence of removals. -/
theorem necessary_split (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hs : R 3 = K ∪ L) (hd : Disjoint K L)
    (htk : DSep G {t} K (R 2 ∪ L))
    (hyl : DSep G {y} L (insert t (R 2 ∪ K)))
    (hkl : DSep G K L ∅) : H n G R := by
  have hk : K ⊆ R 3 := hs.symm ▸ subset_union_left
  have m : Average G t y (R 2) K := by
    intro card M x
    have h := hv card M x
    rw [eval_shape hr, hr.treatment, hr.outcome,
      (cancel_split hG hr hs hd htk hyl hkl M).1] at h
    exact h
  have q : Average G t y (R 2) (R 3) := by
    intro card M x
    rw [(cancel_split hG hr hs hd htk hyl hkl M).2,m card M x]
  exact split_context hr hs hd (ProductAverage.backdoor hG hr (product_valid hr q) rfl)
    htk (sepSub (cutSub G {t}) hyl) hkl (final_of_average hG hr hk m)

theorem necessary_cancel (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (htb : DSep G {t} (R 3) (R 2)) : H n G R :=
  necessary_split (K := R 3) (L := ∅) hG hr hv (union_empty _).symm
    (disjoint_empty_right _) (by simpa using htb) (SetTools.sepEmpty _ _ _)
    (SetTools.sepEmpty _ _ _)

theorem necessary_ignore (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hyb : DSep G {y} (R 3) (insert t (R 2))) : H n G R :=
  necessary_split (K := ∅) (L := R 3) hG hr hv (empty_union _).symm
    (disjoint_empty_left _) (SetTools.sepEmpty _ _ _) (by simpa using hyb)
    (SetTools.sepEmpty _ _ _).symm

end
end Context

namespace Context
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ} {G J : Graph (Fin n)} {t y v : Fin n}
  {R : Fin 4 → Finset (Fin n)} {A B K L X U Z : Finset (Fin n)}

def roles (t y : Fin n) (X U K : Finset (Fin n)) :
    Fin 5 → Finset (Fin n) := ![{t},{y},X,U,K]

def four (t y : Fin n) (A K : Finset (Fin n)) :
    Fin 4 → Finset (Fin n) := ![{t},{y},A,K]

def Ends (G : Graph (Fin n)) (t y : Fin n) (X U K : Finset (Fin n)) : Prop :=
  GraphCond.PrunedBy C_1_1.sets D_1_1 n G (roles t y X U K)

theorem barbar (G : Graph (Fin n)) (X Z : Finset (Fin n)) :
    bar (bar G X) Z = bar G (X ∪ Z) := by
  funext i; by_cases h : i ∈ X <;> simp [bar,h]

theorem ancSub (s : J.Sub G) (Z : Finset (Fin n)) :
    ancestors J Z ⊆ ancestors G Z := by
  intro i hi
  obtain ⟨v,hv,p⟩ := SetTools.anc_iff_reaches.mp hi
  exact SetTools.anc_iff_reaches.mpr ⟨v,hv,SetTools.reaches_sub s p⟩

theorem root_disjoint (r : ∀ i ∈ X, G i = ∅)
    (h : Disjoint X (ancestors G Z)) : DSep G X Z ∅ := by
  apply ProductAverage.sep_coloring (· ∈ X) (fun i hi => hi)
    (fun i hi => disjoint_right.mp h (Laws.ancSelf _ _ hi))
  intro c hc i hi _ j hj _
  have k (u) (hu : u ∈ insert c (G c)) : u ∈ X ↔ c ∈ X := by
    rcases mem_insert.mp hu with rfl|e
    · rfl
    have cn : c ∉ X := fun p => by rw [r c p] at e; exact notMem_empty _ e
    have hz : c ∈ ancestors G Z := by
      obtain ⟨w,hw,q⟩ := SetTools.anc_iff_reaches.mp hc
      rw [union_empty] at hw
      rcases mem_union.mp hw with hw|hw
      · have eq := SetTools.root_source (r w hw) q
        exact (cn (eq.symm ▸ hw)).elim
      · exact SetTools.anc_iff_reaches.mpr ⟨w,hw,q⟩
    exact iff_of_false (disjoint_right.mp h (Laws.paClosed _ _ hz e)) cn
  exact (k i hi).trans (k j hj).symm

theorem roots_given (h : Disjoint X (ancestors G (A ∪ Z))) :
    DSep (bar G X) A X Z := by
  have d := root_disjoint (G := bar G X) (X := X) (Z := A ∪ Z)
    (fun i hi => by simp [bar,hi]) (h.mono_right (ancSub (cutSub G X) _))
  exact (show DSep (bar G X) X A Z by simpa using weak_union d).symm

/-- Removing incoming edges at X preserves all separations on a
region of the graph whose ancestors miss X. -/
theorem unbar (h : Disjoint X (ancestors G (A ∪ B ∪ Z)))
    (d : DSep (bar G X) A B Z) : DSep G A B Z := by
  let H := A ∪ B ∪ Z
  have same (c) (hc : c ∈ ancestors G H) : bar G X c = G c :=
    ite_eq_right (disjoint_right.mp h hc)
  have sub : ancestors G H ⊆ ancestors (bar G X) H := by
    have go (m : ℕ) : (addParents G)^[m] H ⊆ ancestors (bar G X) H ∩ ancestors G H := by
      induction m with
      | zero => exact subset_inter (Laws.ancSelf _ _) (Laws.ancSelf _ _)
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        intro i hi
        simp only [addParents, mem_union, mem_filter] at hi
        rcases hi with hi | hi
        · exact ih hi
        obtain ⟨c,hc,e⟩ := hi.2
        obtain ⟨a,b⟩ := mem_inter.mp (ih hc)
        exact mem_inter.mpr ⟨Laws.paClosed _ _ a (by rwa [same c b]),Laws.paClosed _ _ b e⟩
    exact (go _).trans inter_subset_left
  apply SetTools.transferSep d
  rintro i j _ _ ⟨hi,hj,f⟩
  refine ⟨sub hi,sub hj,?_⟩
  rcases f with e|e|⟨c,hc,e,f⟩
  · exact Or.inl (by rwa [same _ hi])
  · exact Or.inr (Or.inl (by rwa [same _ hj]))
  · exact Or.inr (Or.inr ⟨c,sub hc,by rwa [same _ hc],by rwa [same _ hc]⟩)

/-- The root treatment test can take place on a smaller graph. Only
separations on subsets of the current binding need to lift. -/
theorem root_project (hJ : Acyclic J) (root : J t = ∅)
    (hr : Binding R t y) (m : Average J t y (R 2) (R 3))
    (hp : t ∉ ancestors G (R 2 ∪ R 3))
    (lift : ∀ A B Z : Finset (Fin n), A ∪ B ∪ Z ⊆ {t,y} ∪ (R 2 ∪ R 3) →
      DSep J A B Z → DSep (bar G {t}) A B Z) : Ends G t y ∅ (R 2) (R 3) := by
  let P (S : Fin 4 → Finset (Fin n)) := S 2 ⊆ R 2 → S 3 ⊆ R 3 → Ends G t y ∅ (S 2) (S 3)
  refine ProductAverage.reduce_valid hJ P ?_ ?_ hr (product_valid hr m) Subset.rfl Subset.rfl
  · intro Q hq vq rq _ _
    obtain ⟨e,f⟩ := ProductAverage.root_empty hJ root hq vq rq
    apply GraphCond.PrunedBy.base
    simp [C_1_1, Crit.sets, Crit.HoldsSets, roles, e, f]
  intro S hs i w hw hd ih a b
  have sub (j : Fin 4) : remove S i w j ⊆ S j := by
    by_cases e : j = i.succ.succ
    · subst j; rw [remove,Function.update_self]; exact sdiff_subset
    · simp [remove,Function.update_of_ne e]
  have r : Ready G (bar G {t}) t (S 2 ∪ S 3) :=
    Or.inr ⟨rfl,fun p => hp (Laws.ancestors_seed_mono G (union_subset_union a b) p)⟩
  refine final_step hs r i w hw ?_ (ih ((sub 2).trans a) ((sub 3).trans b))
  rcases two i with rfl|rfl
  · change w ∈ S 2 at hw
    apply (ProductAverage.dropA_iff _ hs w).mpr
    rcases (ProductAverage.dropA_iff _ hs w).mp hd with d|d
    · exact Or.inl (lift _ _ _ (by intro j hj; simp at hj ⊢; grind) d)
    · exact Or.inr (lift _ _ _ (by intro j hj; simp at hj ⊢; grind) d)
  · change w ∈ S 3 at hw
    apply (ProductAverage.dropB_iff _ hs w).mpr
    rcases (ProductAverage.dropB_iff _ hs w).mp hd with d|d
    · exact Or.inl (lift _ _ _ (by intro j hj; simp at hj ⊢; grind) d)
    · exact Or.inr (lift _ _ _ (by intro j hj; simp at hj ⊢; grind) d)

theorem finish_actions
    (hp : Disjoint X (ancestors G (U ∪ K)))
    (hx : Disjoint X (ancestors (bar G {t}) ({t,y} ∪ (U ∪ K))))
    (h : Ends G t y ∅ U K) : Ends G t y X U K := by
  classical
  induction X using Finset.induction_on with
  | empty => exact h
  | @insert v X hv ih =>
    obtain ⟨np,hp⟩ := disjoint_insert_left.mp hp
    obtain ⟨nv,hx⟩ := disjoint_insert_left.mp hx
    have m : Disjoint ({v} : Finset (Fin n)) (ancestors (bar G (X ∪ {t}))
        ({y} ∪ insert t (X ∪ (U ∪ K)))) := by
      rw [disjoint_singleton_left]
      intro a
      obtain ⟨w,hw,p⟩ := SetTools.anc_iff_reaches.mp a
      by_cases hwx : w ∈ X
      · have e := SetTools.root_source (G := bar G (X ∪ {t}))
          (show bar G (X ∪ {t}) w = ∅ by simp [bar,hwx]) p
        exact hv (e.symm ▸ hwx)
      apply nv
      have s : (bar G (X ∪ {t})).Sub (bar G {t}) := by
        rw [union_comm, ← barbar]
        exact cutSub _ _
      exact SetTools.anc_iff_reaches.mpr ⟨w,by simp at hw ⊢; tauto,SetTools.reaches_sub s p⟩
    have d := roots_given m
    rw [barbar,show (X ∪ {t}) ∪ {v} = insert v X ∪ {t} by
      ext i; simp; tauto] at d
    unfold Ends
    apply GraphCond.PrunedBy.step _ (0 : Fin 3) v (mem_insert_self v X)
    · apply Or.inl
      have pu : v ∉ ancestors G U := fun p => np (Laws.ancestors_seed_mono G subset_union_left p)
      have pk : v ∉ ancestors G K := fun p => np (Laws.ancestors_seed_mono G subset_union_right p)
      simpa [pu,pk,insert_comm,D_1_1,Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,
        isolateRole,remove,snoc5,insert_diff hv] using d
    · have e := ih hp hx
      unfold Ends at e
      convert e using 1
      funext j
      rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [roles,remove,insert_diff hv]

theorem average_drop (hG : Acyclic G) (hr : Binding R t y)
    (hv : Average G t y (R 2) (R 3)) (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (ProductAverage.D i).HoldsSets G (isolateRole R i v)) :
    Average G t y (remove R i v 2) (remove R i v 3) := by
  intro card M x
  rw [← eval_product (removed hr i v), ← ProductAverage.removal_preserves hG hr i v hin hd,
    eval_product hr, hv card M x]

theorem average_sub (m : Average G t y A K) (s : J.Sub G) : Average J t y A K :=
  fun card M x => m card (M.lift s) x

theorem average_shrink (hG : Acyclic G) (hr : Binding (four t y (X ∪ U) K) t y)
    (hu : Disjoint X U) (m : Average G t y (X ∪ U) K)
    (hy : DSep G {y} X (insert t (U ∪ K))) :
    Average G t y U K := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  change t ∉ X ∪ U at ta
  change y ∉ X ∪ U at ya
  change Disjoint (X ∪ U) K at ab
  change y ∉ K at yb
  simp only [mem_union,not_or] at ta ya
  have h := (disjoint_union_left.mp ab).1
  intro card M x
  have a : Disjoint X ({y} ∪ ({t} ∪ (U ∪ K))) := by simp [ya.1,ta.1,hu,h]
  have e : P M {y} ({t} ∪ (X ∪ U ∪ K)) = P M {y} ({t} ∪ (U ∪ K)) := by
    rw [show {t} ∪ (X ∪ U ∪ K) = X ∪ ({t} ∪ (U ∪ K)) by ac_rfl]
    exact obs M hG (by simpa using hy) (by simp [ya.1]) (by simp [ty.symm,ya.2,yb])
      (disjoint_union_right.mp a).2
  have g := m card M x
  rw [simple,e,union_comm X U,av_split0 M hu.symm,av_const M hu (av_free M (de h) (Pfree M a))] at g
  exact g

inductive Tail (G : Graph (Fin n)) (t y : Fin n) (X : Finset (Fin n)) :
    Finset (Fin n) → Finset (Fin n) → Prop
  | done {U K : Finset (Fin n)} :
      t ∉ ancestors G (U ∪ K) →
      Disjoint X (ancestors G (U ∪ K)) →
      Disjoint X (ancestors (bar G {t}) ({t,y} ∪ (U ∪ K))) →
      Tail G t y X U K
  | left {U K : Finset (Fin n)} {v : Fin n} :
      v ∈ U →
      DSep (bar G (X ∪ {t})) {y} {v} (insert t (X ∪ ((U \ {v}) ∪ K))) →
      Tail G t y X (U \ {v}) K → Tail G t y X U K
  | right {U K : Finset (Fin n)} {v : Fin n} :
      v ∈ K →
      DSep (bar G (X ∪ {t})) {y} {v} (insert t (X ∪ (U ∪ (K \ {v})))) →
      Tail G t y X U (K \ {v}) → Tail G t y X U K

theorem tail_done (hG : Acyclic G) (hr : Binding (four t y (X ∪ U) K) t y)
    (hu : Disjoint X U) (m : Average (bar G (X ∪ {t})) t y (X ∪ U) K)
    (hp : t ∉ ancestors G (U ∪ K))
    (hn : Disjoint X (ancestors G (U ∪ K)))
    (hx : Disjoint X (ancestors (bar G {t}) ({t,y} ∪ (U ∪ K)))) :
    Ends G t y X U K := by
  have ac := ProductAverage.sub_ac hG (cutSub G (X ∪ {t}))
  have h : DSep (bar G (X ∪ {t})) {y} X (insert t (U ∪ K)) := by
    rw [union_comm X,← barbar]
    apply roots_given
    simpa [insert_comm] using hx
  have b : Binding (four t y U K) t y := subbinding hr subset_union_right Subset.rfl
  have a := average_shrink ac hr hu m h
  apply finish_actions hn hx
  refine root_project ac (by simp [bar]) b a hp ?_
  intro A B Z s d
  change A ∪ B ∪ Z ⊆ {t,y} ∪ (U ∪ K) at s
  rw [union_comm X, ← barbar] at d
  exact unbar (hx.mono_right (Laws.ancestors_seed_mono _ s)) d

theorem tail_nec (hG : Acyclic G) (hr : Binding (four t y (X ∪ U) K) t y)
    (hu : Disjoint X U) (m : Average (bar G (X ∪ {t})) t y (X ∪ U) K)
    (p : Tail G t y X U K) : Ends G t y X U K := by
  have ac := ProductAverage.sub_ac hG (cutSub G (X ∪ {t}))
  induction p with
  | done hp hn hx => exact tail_done hG hr hu m hp hn hx
  | @left U K v hv hy _ ih =>
    have ex : (X ∪ U) \ {v} = X ∪ (U \ {v}) := by
      have nv := disjoint_right.mp hu hv
      ext i; simp; grind
    have b : Binding (four t y (X ∪ (U \ {v})) K) t y :=
      subbinding hr (union_subset_union Subset.rfl sdiff_subset) Subset.rfl
    have d := (ProductAverage.dropA_iff _ hr v).mpr (Or.inr
      (show DSep (bar G (X ∪ {t})) {y} {v} (insert t (((X ∪ U) \ {v}) ∪ K)) by
        rwa [ex,union_assoc]))
    have m' := average_drop ac hr m 0 v (mem_union_right X hv) d
    have m'' : Average (bar G (X ∪ {t})) t y (X ∪ (U \ {v})) K := by
      simpa [remove,four,ex] using m'
    apply GraphCond.PrunedBy.step _ (1 : Fin 3) v hv
    · apply Or.inl
      simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,isolateRole,remove,snoc5]
        using hy
    · have e := ih b (hu.mono_right sdiff_subset) m''
      unfold Ends at e
      convert e using 1
      funext j
      rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [roles,remove]
  | @right U K v hv hy _ ih =>
    have b : Binding (four t y (X ∪ U) (K \ {v})) t y :=
      subbinding hr Subset.rfl sdiff_subset
    have d := (ProductAverage.dropB_iff _ hr v).mpr (Or.inr
      (show DSep (bar G (X ∪ {t})) {y} {v} (insert t ((X ∪ U) ∪ (K \ {v}))) by
        rwa [union_assoc]))
    have m' := average_drop ac hr m 1 v hv d
    have m'' : Average (bar G (X ∪ {t})) t y (X ∪ U) (K \ {v}) := by
      simpa [remove,four] using m'
    apply GraphCond.PrunedBy.step _ (2 : Fin 3) v hv
    · apply Or.inl
      simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,isolateRole,remove,snoc5]
        using hy
    · have e := ih b hu m''
      unfold Ends at e
      convert e using 1
      funext j
      rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [roles,remove]

/-- An inner variable can leave after cutting X. The second branch
states the ordinary inner removal on the cut graph together with the
independences justifying its weight in the original graph. -/
def Leave (G : Graph (Fin n)) (t y : Fin n) (X U B : Finset (Fin n)) (v : Fin n) : Prop :=
  DSep (bar G X) {t,y} {v} (X ∪ U ∪ B) ∨
    (DSep (bar G X) (X ∪ U) {v} B ∧
      ∃ E ⊆ X, DSep G {v} E B ∧ Disjoint (X \ E) (ancestors G B) ∧
        DSep (bar G (X \ E)) {v} (X \ E) B)

theorem leave_of_cut (d : DSep (bar G X) (X ∪ U) {v} B)
    (h : Disjoint X (ancestors G B)) : Leave G t y X U B v := by
  refine Or.inr ⟨d,∅,empty_subset _,SetTools.sepEmpty _ _ _,by simpa using h,?_⟩
  simpa using Laws.sep_subset d.symm Subset.rfl subset_union_left

theorem leave_step (d : Leave G t y X U (B \ {v}) v) :
    D_1 2 n G (isolateRole (roles t y X U B) 2 v) := by
  rcases d with d|⟨d,E,he,a,b,c⟩
  · apply Or.inl
    simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,isolateRole,remove,snoc5,
      union_assoc] using d
  apply Or.inr
  refine ⟨E,he,?_⟩
  have f : DSep (bar G X) {v} U (X ∪ (B \ {v})) := by
    rw [union_comm X] at d
    exact weak_union d.symm
  have g : DSep (bar G (X \ E ∪ E)) {v} U (X \ E ∪ (B \ {v} ∪ E)) := by
    rw [union_comm (B \ {v}), ← union_assoc, sdiff_union_of_subset he]
    exact f
  have hn : ¬ ∃ i ∈ X \ E, i ∈ ancestors G (B \ {v}) :=
    fun ⟨i,h,m⟩ => disjoint_left.mp b h m
  simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,List.toFinset_cons,List.toFinset_nil,
    biUnion_insert, biUnion_empty,union_empty,bar_empty,under_empty]
  exact ⟨⟨a,hn,c⟩,g⟩

/-- Everything in this test concerns X, the remaining contexts, and
the relationship between the treatment and outcome factors. The two
back-door and final adjustment obligations will follow from validity. -/
inductive Middle (G : Graph (Fin n)) (t y : Fin n) (X U : Finset (Fin n)) :
    Finset (Fin n) → Prop
  | split {K L : Finset (Fin n)} :
      Disjoint K L →
      DSep (bar G X) {t} K ((X ∪ U) ∪ L) →
      DSep (bar G X) {y} L (insert t ((X ∪ U) ∪ K)) →
      DSep G K L ∅ →
      Tail G t y X U K →
      Middle G t y X U (K ∪ L)
  | step {B : Finset (Fin n)} {v : Fin n} :
      v ∈ B → Leave G t y X U (B \ {v}) v →
      Middle G t y X U (B \ {v}) → Middle G t y X U B

theorem middle_split
    (hd : Disjoint K L)
    (hty : DSep (under (bar G X) {t}) {t} {y} (X ∪ U ∪ (K ∪ L)))
    (htk : DSep (bar G X) {t} K ((X ∪ U) ∪ L))
    (hyl : DSep (bar G X) {y} L (insert t ((X ∪ U) ∪ K)))
    (hkl : DSep G K L ∅)
    (f : Ends G t y X U K) : H_1 n G (roles t y X U (K ∪ L)) := by
  have he : K \ L = K := sdiff_eq_self_of_disjoint hd
  have c := sepSub (cutSub _ {t}) hyl
  rw [barbar] at c
  apply GraphCond.PrunedBy.base
  refine Or.inr ⟨L, subset_union_right, ?_, ?_⟩
  · have e : DSep (under (bar G X) {t}) {t} {y} (X ∪ (U ∪ (K ∪ L))) ∧
        DSep (bar G X) {t} K (X ∪ (U ∪ L)) ∧
        DSep (bar G (X ∪ {t})) {y} L (X ∪ (U ∪ (K ∪ {t}))) ∧ DSep G K L ∅ := by
      exact ⟨by rwa [← union_assoc],by rwa [← union_assoc],
        by simpa [union_assoc] using c,hkl⟩
    simpa [W_1_1,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,isolateSet,snoc5,he,hd] using e
  · unfold Ends at f
    convert f using 1
    funext j
    rcases five j with rfl|rfl|rfl|rfl|rfl <;>
      simp [regroup,roleUnion,roles,isolateSet,snoc5,he]

theorem middle_nec (hG : Acyclic G) (hu : Disjoint X U)
    (p : Middle G t y X U B)
    (hr : Binding (four t y (X ∪ U) B) t y)
    (hv : SetFormula.ValidAll (bar G X) (F.bindSets (four t y (X ∪ U) B)) t y) :
    H_1 n G (roles t y X U B) := by
  have ac := ProductAverage.sub_ac hG (cutSub G X)
  induction p with
  | @split K L hd htk hyl hkl ht =>
    have c := sepSub (cutSub G X) hkl
    have m : Average (bar G X) t y (X ∪ U) K := by
      intro card M x
      have e := hv card M x
      rw [eval_shape hr] at e
      change shape M {t} {y} (X ∪ U) (K ∪ L) x = _ at e
      exact (congrFun (cancel_split ac hr rfl hd htk hyl c M).1 x).symm.trans e
    have q : Average (bar G X) t y (X ∪ U) (K ∪ L) := by
      intro card M x
      exact (congrFun (cancel_split ac hr rfl hd htk hyl c M).2 x).trans (m card M x)
    have b : Binding (four t y (X ∪ U) K) t y := subbinding hr Subset.rfl subset_union_left
    have z := average_sub m (cutSub _ {t})
    rw [barbar] at z
    have bd := ProductAverage.backdoor ac hr (product_valid hr q) rfl
    simp [four] at bd
    exact middle_split hd (by simpa [union_assoc] using bd) htk hyl hkl (tail_nec hG b hu z ht)
  | @step B v hin d _ ih =>
    let Q := four t y (X ∪ U) B
    have dr : (D 1).HoldsSets (bar G X) (isolateRole Q 1 v) :=
      (dropB_iff _ hr _).mpr (d.imp_right And.left)
    have er : remove Q 1 v = four t y (X ∪ U) (B \ {v}) := by
      funext j
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
      rcases this with rfl|rfl|rfl|rfl <;> simp [Q,four,remove]
    have b : Binding (four t y (X ∪ U) (B \ {v})) t y := subbinding hr Subset.rfl sdiff_subset
    have e := ih b (by
      rw [← er]
      intro card M x
      rw [← removal_preserves ac hr 1 v hin dr, hv card M x])
    apply GraphCond.PrunedBy.step _ (2 : Fin 3) v hin (leave_step d)
    have h : remove (roles t y X U B) (2 : Fin 3) v = roles t y X U (B \ {v}) := by
      funext j
      rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [roles,remove]
    rw [h]; exact e

theorem necessary_middle (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ha : R 2 = X ∪ U) (hu : Disjoint X U)
    (ex : DSep (under G X) X {t,y} (R 3 ∪ U))
    (p : Middle G t y X U (R 3)) : H n G R := by
  have eq : R = four t y (X ∪ U) (R 3) := by
    funext j
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
    rcases this with rfl|rfl|rfl|rfl <;> simp [four,hr.treatment,hr.outcome,ha]
  have b : Binding (four t y (X ∪ U) (R 3)) t y := eq ▸ hr
  have v : SetFormula.ValidAll (bar G X) (F.bindSets (four t y (X ∪ U) (R 3))) t y := by
    intro card
    have e := (hv card).anti (cutSub G X)
    rw [eq] at e
    exact e
  have z := middle_nec hG hu p b v
  have he : X \ U = X := sdiff_eq_self_of_disjoint hu
  have hU : U ⊆ R 2 := by rw [ha]; exact subset_union_right
  apply GraphCond.Pruned.base
  refine Or.inr ⟨U,hU,?_,?_⟩
  · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,isolateSet,snoc4,
      hr.treatment,hr.outcome,ha,he,hu] using ex
  · have h : regroup ![[0],[1],[2],[4],[3]] (isolateSet R 0 U) = roles t y X U (R 3) := by
      funext j
      rcases five j with rfl|rfl|rfl|rfl|rfl <;>
        simp [regroup,roleUnion,isolateSet,snoc4,roles,hr.treatment,hr.outcome,ha,he]
    rw [h]; exact z

/-- When the intervened variables have no descendants among the
inner variables, randomizing them allows all inner variables to leave. -/
theorem middle_all (hx : Disjoint X (ancestors G B))
    (hy : Disjoint X (ancestors (bar G {t}) {t,y})) :
    Middle G t y X ∅ B := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have ae (J : Graph (Fin n)) : ancestors J ∅ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨j,hj,_⟩ := SetTools.anc_iff_reaches.mp hi
      exact notMem_empty _ hj
    have h : Tail G t y X ∅ ∅ := by
      apply Tail.done
      · simp [ae]
      · simp [ae]
      · simpa using hy
    simpa using Middle.split (disjoint_empty_left ∅) (SetTools.sepEmpty _ _ _)
      (SetTools.sepEmpty _ _ _) (SetTools.sepEmpty _ _ _) h
  | @insert v B hv ih =>
    have s := hx.mono_right (Laws.ancestors_seed_mono G (subset_insert v B))
    have d : DSep (bar G X) X {v} B :=
      (roots_given (by simpa using hx : Disjoint X (ancestors G ({v} ∪ B)))).symm
    apply Middle.step (mem_insert_self v B)
    · rw [insert_diff hv]
      exact leave_of_cut (by simpa using d) s
    · rw [insert_diff hv]
      exact ih s

theorem necessary_all (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ex : DSep (under G (R 2)) (R 2) {t,y} (R 3))
    (hb : Disjoint (R 2) (ancestors G (R 3)))
    (hy : Disjoint (R 2) (ancestors (bar G {t}) {t,y})) : H n G R :=
  necessary_middle hG hr hv (union_empty _).symm (disjoint_empty_right _)
    (by simpa using ex) (middle_all hb hy)

end
end Context

namespace ParentTest
noncomputable section
set_option maxHeartbeats 900000
open SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
  {R : Fin 4 → Finset (Fin n)} {A B Z : Finset (Fin n)}

abbrev Row (n : ℕ) := Fin n → Fin 2

/-- Within a specified stratum of the treatment parents, move half
the probability of one treatment value to the other value. -/
def attenuate (M : Net G) (t : Fin n) (x : Row n) (h : Z ⊆ G t) : Net G where
  cpt i z v := if i = t ∧ ∀ j ∈ Z, z j = x j then
      M.cpt i z v / 2 + (if v = x i then 0 else 1/2)
    else M.cpt i z v
  local_ i z w e := by
    rw [M.local_ i z w e]
    by_cases hi : i = t
    · subst i
      have u : (∀ j ∈ Z, z j = x j) ↔ (∀ j ∈ Z, w j = x j) :=
        forall₂_congr fun j hj => by rw [e j (h hj)]
      simp only [u]
    · simp [hi]
  pos i z v := by
    split
    · have p := M.pos i z v
      split <;> linarith
    · exact M.pos i z v
  norm i z := by
    by_cases k : i = t ∧ ∀ j ∈ Z, z j = x j
    · simp only [ite_eq_left k,sum_add_distrib,← sum_div,M.norm]
      have u : x i = 0 ∨ x i = 1 := by omega
      rcases u with u|u <;> norm_num [Fin.sum_univ_two,u]
    · simp [k,M.norm]

theorem attenuate_other (M : Net G) (x : Row n) (h : Z ⊆ G t) (i) (hi : i ≠ t) :
    (attenuate M t x h).cpt i = M.cpt i := by
  funext z v; simp [attenuate,hi]

theorem att_eff (M : Net G) (x : Row n) (h : Z ⊆ G t) :
    (attenuate M t x h).effect t y x = M.effect t y x := by
  unfold Model.effect
  congr 1
  funext z
  unfold Model.doJoint
  split
  · exact prod_congr rfl fun i hi => by
      rw [attenuate_other M x h _ (by simpa using (mem_sdiff.mp hi).2)]
  · rfl

theorem att_pre (hG : Acyclic G) (M : Net G) (x : Row n) (h : Z ⊆ G t)
    {S : Finset (Fin n)} (hs : S ⊆ G t) (z : Row n) :
    marg (attenuate M t x h).joint S z = marg M.joint S z := by
  have tt : t ∉ ancestors G S := by
    intro e
    obtain ⟨i,hi,p⟩ := SetTools.anc_iff_reaches.mp e
    exact SetTools.mem_parent_no_reverse hG (hs hi) p
  have c : ∀ i ∈ ancestors G S, G i ⊆ ancestors G S := fun _ h => Laws.paClosed G S h
  have a := Laws.ancSelf G S
  rw [Laws.marginalAnc hG _ c a, Laws.marginalAnc hG M c a]
  exact sum_congr rfl fun w _ => prod_congr rfl fun i hi => by
    rw [attenuate_other M x h _ (ne_of_mem_of_not_mem hi tt)]

theorem att_qcell (hG : Acyclic G) (M : Net G) (x : Row n) (h : A ∪ B ⊆ G t)
    {S : Finset (Fin n)} (ht : t ∈ S) (z : Row n) (zt : z t = x t) :
    P (attenuate M t x h) B ∅ z * P (attenuate M t x h) S (A ∪ B) z =
      (if ∀ j ∈ A ∪ B, z j = x j then (1/2 : ℝ) else 1) *
        (P M B ∅ z * P M S (A ∪ B) z) := by
  let c := if ∀ j ∈ A ∪ B, z j = x j then (1/2 : ℝ) else 1
  let N := attenuate M t x h
  have ma : marg N.joint (S ∪ (A ∪ B)) z = c * marg M.joint (S ∪ (A ∪ B)) z := by
    rw [marg,marg,mul_sum]
    apply sum_congr rfl
    intro w hw
    simp only [mem_filter] at hw
    have e := hw.2
    have et := (e t (mem_union_left _ ht)).trans zt
    have eu : (∀ j ∈ A ∪ B, w j = x j) ↔ (∀ j ∈ A ∪ B, z j = x j) :=
      forall₂_congr fun j hj => by rw [e _ (mem_union_right S hj)]
    have w1 : N.cpt t w (w t) = c * M.cpt t w (w t) := by
      simp only [N,attenuate,c,eu,et, true_and,ite_true,add_zero]
      split <;> ring
    rw [Model.joint,Model.joint,← mul_prod_erase _ _ (mem_univ t),
      ← mul_prod_erase _ (fun i => M.cpt i w (w i)) (mem_univ t),w1,mul_assoc]
    congr 2
    exact prod_congr rfl fun i hi => by rw [show N.cpt i = M.cpt i from
      attenuate_other M x h i (ne_of_mem_erase hi)]
  unfold P cond
  rw [att_pre hG M x h (by simpa using (subset_union_right.trans h : B ⊆ G t)),
    att_pre hG M x h (empty_subset _), att_pre hG M x h h,ma]
  change _ = c * _
  ring

theorem att_q (hG : Acyclic G) (M : Net G) (x : Row n) (h : A ∪ B ⊆ G t)
    (hta : t ∉ A) (htb : t ∉ B) (hab : Disjoint A B)
    {S : Finset (Fin n)} (ht : t ∈ S) (a : Row n) (ha : a ∈ off A x) :
    q (attenuate M t x h) S A B a =
      q M S A B a - if a = x then P M B ∅ x * P M S (A ∪ B) x / 2 else 0 := by
  simp only [off,mem_filter] at ha
  have ea := ha.2
  let w (z : Row n) := P M B ∅ z * P M S (A ∪ B) z
  have s : (∑ z ∈ off B a, if z = x then w x / 2 else 0) =
      if a = x then w x / 2 else 0 := by
    have e : x ∈ off B a ↔ a = x := by
      constructor
      · intro k
        funext i
        by_cases u : i ∈ A
        · have nb := disjoint_left.mp hab u
          simp only [off,mem_filter] at k
          exact (k.2 i nb).symm
        · exact ea i u
      · rintro rfl; simp [off]
    simp only [sum_ite_eq', e]
  change _ = _ - (if a = x then w x / 2 else 0)
  rw [← s]
  unfold q av total
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro z hz
  simp only [off,mem_filter] at hz
  have eb := hz.2
  rw [Pi.mul_apply,att_qcell hG M x h ht z ((eb t htb).trans (ea t hta)),Pi.mul_apply]
  by_cases hd : ∀ j ∈ A ∪ B, z j = x j
  · have eq : z = x := by
      funext j
      by_cases u : j ∈ A ∪ B
      · exact hd j u
      simp at u
      exact (eb j u.2).trans (ea j u.1)
    subst z; simp [w]; ring
  · have ne : z ≠ x := by rintro rfl; exact hd (by simp)
    simp only [ite_eq_right hd, ite_eq_right ne, one_mul, sub_zero]

theorem free_total (S : Finset (Fin n)) (f : Row n → ℝ) :
    Free (V := fun _ => Fin 2) S (total S f) := by
  intro x z hz
  unfold total
  congr 1
  ext w
  simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
  exact forall₂_congr fun i hi => by rw [hz i hi]

theorem ratio_eq (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : R 2 ∪ R 3 ⊆ G t)
    (M : Net G) (x : Row n) :
    P M {y} ({t} ∪ (R 2 ∪ R 3)) x = ratio M {t} {y} (R 2) (R 3) x := by
  let N := attenuate M t x h
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have sx : x ∈ off (R 2) x := by simp [off]
  have p (a) : P N (R 2) ∅ a = P M (R 2) ∅ a := by
    unfold P cond
    rw [union_empty,att_pre hG M x h (subset_union_left.trans h),
      att_pre hG M x h (empty_subset _)]
  let term (J : Net G) (a : Row n) := P J (R 2) ∅ a * ratio J {t} {y} (R 2) (R 3) a
  have e : ∑ a ∈ off (R 2) x, term N a = ∑ a ∈ off (R 2) x, term M a := by
    have z (J : Net G) := hv (fun _ => 2) J x
    simp only [eval_shape hr,hr.treatment,hr.outcome] at z
    exact (z N).trans ((att_eff M x h).trans (z M).symm)
  have f : ∑ a ∈ (off (R 2) x).erase x, term N a =
      ∑ a ∈ (off (R 2) x).erase x, term M a := by
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨ne,m⟩ := mem_erase.mp ha
    unfold term
    rw [p]
    simp only [ratio,Pi.div_apply,N,att_q hG M x h ta tb ab
      (mem_union_left {y} (mem_singleton_self t)) a m,
      att_q hG M x h ta tb ab (mem_singleton_self t) a m,ite_eq_right ne,sub_zero]
  rw [← add_sum_erase _ (term N) sx,← add_sum_erase _ (term M) sx,f] at e
  have g := add_right_cancel e
  unfold term at g
  rw [p] at g
  have d := mul_left_cancel₀ (Ppos M _ _ _).ne' g
  simp only [ratio,Pi.div_apply] at d ⊢
  rw [div_eq_div_iff (q_pos N _ _ _ _).ne' (q_pos M _ _ _ _).ne'] at d
  rw [att_q hG M x h ta tb ab (mem_union_left {y} (mem_singleton_self t)) x sx,
      att_q hG M x h ta tb ab (mem_singleton_self t) x sx,
      ite_eq_left rfl,ite_eq_left rfl,Pchain,Pi.mul_apply] at d
  apply (eq_div_iff (q_pos M _ _ _ _).ne').mpr
  apply mul_left_cancel₀ (mul_pos (Ppos M (R 3) ∅ x) (Ppos M {t} (R 2 ∪ R 3) x)).ne'
  linarith only [d]

theorem independent (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : R 2 ∪ R 3 ⊆ G t)
    (M : Net G) (S : Finset (Fin n)) (hs : S ⊆ R 3) :
    P M {y} (S ∪ insert t (R 2)) = P M {y} (insert t (R 2)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let Z := insert t (R 2)
  let r := ratio M {t} {y} (R 2) (R 3)
  have f : Free (R 3) r :=
    (free_total _ _).div (free_total _ _)
  have u : P M {y} (R 3 ∪ Z) = r := by
    rw [show R 3 ∪ Z = {t} ∪ (R 2 ∪ R 3) by simp [Z,union_comm]]
    exact funext (ratio_eq hG hr hv h M)
  have a : Disjoint (R 3) ({y} ∪ Z) := by simp [Z,yb,tb,ab.symm]
  have m : P M {y} Z = r := by
    rw [← av_total M a,u,av_const M (disjoint_union_right.mp a).2 f]
  have k : Disjoint (R 3 \ S) ({y} ∪ (S ∪ Z)) := by
    rw [union_left_comm]
    exact dj (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2) (a.mono_left sdiff_subset)
  have ff : Free (R 3 \ S) r := by
    intro x z hz
    apply f x z
    simp only [off,mem_filter] at hz ⊢
    exact ⟨mem_univ _,fun i hi => hz.2 i (fun q => hi (mem_sdiff.mp q).1)⟩
  change P M {y} (S ∪ Z) = P M {y} Z
  rw [m,← av_total M k,← union_assoc,sdiff_union_of_subset hs,u,
    av_const M (disjoint_union_right.mp k).2 ff]

theorem parents_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : R 2 ∪ R 3 ⊆ G t) :
    DSep G {y} (R 3) (insert t (R 2)) := by
  apply complete hG
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  have d := congrFun (independent hG hr hv h M {j} (singleton_subset_iff.mpr hj))
    (fun _ => 0)
  simp only [P,cond,singleton_union] at d
  rw [div_eq_div_iff (obs_pos M _ _).ne' (obs_pos M _ _).ne'] at d
  exact sub_eq_zero.mpr d

/-- Necessity for arbitrary sets of direct treatment parents. The
treatment may have further parents and arbitrarily many children. -/
theorem necessary_parents (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (h : R 2 ∪ R 3 ⊆ G t) :
    H n G R :=
  Context.necessary_ignore hG hr hv (parents_sep hG hr hv h)

end
end ParentTest

namespace Residual
noncomputable section
set_option maxHeartbeats 220000
open Context
variable {n : ℕ} {G J : Graph (Fin n)} {t y : Fin n}
  {R : Fin 4 → Finset (Fin n)} {A B K L X U Z : Finset (Fin n)}

theorem erased (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ha : A ⊆ R 2) (hb : B ⊆ R 3)
    (ht : Disjoint A Z) (hu : Disjoint B Z)
    (xa : R 2 \ A ⊆ Z) (xb : R 3 \ B ⊆ Z) :
    SetFormula.ValidAll (eraseNodes G Z) (F.bindSets (four t y A B)) t y := by
  have s := eraseNodes_sub G Z
  have ac := ProductAverage.sub_ac hG s
  have hq : Binding (four t y A B) t y := subbinding hr ha hb
  have aux (S W : Finset (Fin n)) (sz : S ⊆ Z) (dis : Disjoint S W) :
      DSep (eraseNodes G Z) S W ∅ := by
    apply sep_isolated_set _ _ dis
    · intro i hi; simp [eraseNodes,under,bar,sz hi]
    · intro i j hj e; exact (mem_sdiff.mp e).2 (sz hj)
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have et : Disjoint ({t} : Finset (Fin n)) (R 2) := by simp [ta]
  have ft : Disjoint ({t} : Finset (Fin n)) (R 3) := by simp [tb]
  have ey : Disjoint ({y} : Finset (Fin n)) (R 2) := by simp [ya]
  have fy : Disjoint ({y} : Finset (Fin n)) (R 3) := by simp [yb]
  have yt : Disjoint ({y} : Finset (Fin n)) {t} := by simp [ty.symm]
  have da : Disjoint (R 2 \ A) A := ht.symm.mono_left xa
  have db : Disjoint (R 3 \ B) B := hu.symm.mono_left xb
  have sa := aux _ _ xa (dj (dj et.symm ab |>.mono_left sdiff_subset) da)
  have sb := aux _ _ xb (dj (ab.symm.mono sdiff_subset ha) db)
  have e (S T : Finset (Fin n)) (h : S ⊆ T) : S ∪ (T \ S) = T := by
    rw [union_comm,sdiff_union_of_subset h]
  intro card M x
  have v := (hv card).anti s M x
  rw [eval_shape hr,hr.treatment,hr.outcome] at v
  have a := removeA M ac yt (et.mono_right ha) ft (ey.mono_right ha) fy
    (ab.mono_left ha) (et.symm.mono_left sdiff_subset) (ey.symm.mono_left sdiff_subset)
    da (ab.mono_left sdiff_subset) (Or.inr (by simpa using weak_union sa))
  have b := removeB M ac yt (et.mono_right ha) (ft.mono_right hb) (ey.mono_right ha)
    (fy.mono_right hb) (ab.mono ha hb) (ft.symm.mono_left sdiff_subset)
    (fy.symm.mono_left sdiff_subset) (ab.symm.mono sdiff_subset ha) db
    (Or.inr (by simpa using (weak_union sb).symm))
  rw [e _ _ ha] at a
  rw [e _ _ hb] at b
  rw [a,b] at v
  rw [eval_shape hq]
  exact v

theorem inner_cut (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under (eraseNodes G (R 3)) {t}) {t} {y} (R 2) := by
  have b : Binding (four t y (R 2) ∅) t y := subbinding hr Subset.rfl (empty_subset _)
  have ac := ProductAverage.sub_ac hG (eraseNodes_sub G (R 3))
  have v := erased (Z := R 3) hG hr hv Subset.rfl (empty_subset _)
    (hr.disjoint 2 3 (by decide)) (disjoint_empty_left _) (by simp) sdiff_subset
  have a : Average (eraseNodes G (R 3)) t y (R 2) ∅ := by
    intro card M x
    have z := v card M x
    rw [eval_shape b,cancel_all M ac (b.disjoint 0 2 (by decide)) (b.disjoint 0 3 (by decide))
      (b.disjoint 2 3 (by decide)) (SetTools.sepEmpty _ _ _)] at z
    exact z
  simpa [four] using ProductAverage.backdoor ac b (product_valid b a) rfl

theorem outer_cut (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under (eraseNodes G (R 2)) {t}) {t} {y} ∅ := by
  have b : Binding (four t y ∅ (R 3)) t y := subbinding hr (empty_subset _) Subset.rfl
  have ac := ProductAverage.sub_ac hG (eraseNodes_sub G (R 2))
  have v := erased (Z := R 2) hG hr hv (empty_subset _) Subset.rfl
    (disjoint_empty_left _) (hr.disjoint 3 2 (by decide)) sdiff_subset (by simp)
  exact empty_outer_necessary_sep ac b rfl v

theorem parent_cut (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ha : A ⊆ R 2) (hb : B ⊆ R 3) (p : A ∪ B ⊆ G t) :
    DSep (eraseNodes G ((R 2 \ A) ∪ (R 3 \ B))) {y} B (insert t A) := by
  have b : Binding (four t y A B) t y := subbinding hr ha hb
  have ab := hr.disjoint 2 3 (by decide)
  let Z := (R 2 \ A) ∪ (R 3 \ B)
  have da : Disjoint A Z := dj
    (disjoint_right.mpr fun _ h => (mem_sdiff.mp h).2) (ab.mono ha sdiff_subset)
  have db : Disjoint B Z := dj (ab.symm.mono hb sdiff_subset)
    (disjoint_right.mpr fun _ h => (mem_sdiff.mp h).2)
  have v := erased hG hr hv ha hb da db subset_union_left subset_union_right
  have ac := ProductAverage.sub_ac hG (eraseNodes_sub G Z)
  have q : A ∪ B ⊆ eraseNodes G Z t := by
    have ta := (apart hr).2.1
    have tb := (apart hr).2.2.1
    have tz : t ∉ Z := by simp [Z,ta,tb]
    intro i hi
    exact mem_sdiff.mpr ⟨by simpa [bar,tz] using p hi,disjoint_left.mp (jd da db) hi⟩
  have result := ParentTest.parents_sep ac b v q
  simpa [four, Z] using result

def Split (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  ∃ K L, B = K ∪ L ∧ Disjoint K L ∧ DSep G {t} K (A ∪ L) ∧
    DSep G {y} L (insert t (A ∪ K)) ∧ DSep G K L ∅

def Exchange (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  ∃ X U, A = X ∪ U ∧ Disjoint X U ∧ DSep (under G X) X {t,y} (B ∪ U) ∧
    Middle G t y X U B

structure Remaining (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop where
  reduced : Reduced G t y A B
  outer : A.Nonempty
  inner : B.Nonempty
  depT : ¬ DSep G {t} B A
  depY : ¬ DSep G {y} B (insert t A)
  partialParents : ¬ A ∪ B ⊆ G t
  noSplit : ¬ Split G t y A B
  noExchange : ¬ Exchange G t y A B
  innerCut : DSep (under (eraseNodes G B) {t}) {t} {y} A
  outerCut : DSep (under (eraseNodes G A) {t}) {t} {y} ∅
  parents : ∀ X ⊆ A, ∀ U ⊆ B, X ∪ U ⊆ G t →
    DSep (eraseNodes G ((A \ X) ∪ (B \ U))) {y} U (insert t X)

/-- It suffices to rule out these cases on a minimal graph. The
hypothesis on proper subgraphs covers every binding. -/
theorem necessary_of_remaining
    (solve : ∀ n (G : Graph (Fin n)), Acyclic G →
      (∀ J : Graph (Fin n), J.Sub G → J ≠ G →
        ∀ (Q : Fin 4 → Finset (Fin n)) (s r : Fin n), Binding Q s r →
          SetFormula.ValidAll J (F.bindSets Q) s r → H n J Q) →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Remaining G t y (R 2) (R 3) →
        H n G R) :
    Formula.SetNecessary F H := by
  intro n G
  induction he : SetTools.edgeCount G using Nat.strong_induction_on generalizing G with
  | ind k ih =>
    intro hG R t y hr hv
    have smaller (J : Graph (Fin n)) (s : J.Sub G) (ne : J ≠ G) :=
      ih _ ((SetTools.edgeStrict s ne).trans_eq he) J rfl (ProductAverage.sub_ac hG s)
    refine reduce_valid hG (fun R => H n G R) ?_
      (fun Q _ i v hin hd hh => GraphCond.Pruned.step Q i v hin hd hh) hr hv
    intro Q b m red
    by_contra fail
    have o : (Q 2).Nonempty := ne_empty_iff_nonempty.mp
      (fun e => fail (necessary_empty_outer hG b e m))
    have dt : ¬ DSep G {t} (Q 3) (Q 2) := fun h => fail (necessary_cancel hG b m h)
    have u : (Q 3).Nonempty := ne_empty_iff_nonempty.mp
      (fun e => dt (by rw [e]; exact SetTools.sepEmpty _ _ _))
    apply fail
    refine solve n G hG smaller Q t y b m ⟨red,o,u,dt,
      fun d => fail (necessary_ignore hG b m d),
      fun d => fail (ParentTest.necessary_parents hG b m d),?_,?_,
      inner_cut hG b m,outer_cut hG b m,fun _ a _ c p => parent_cut hG b m a c p⟩
    · rintro ⟨K,L,r,d,a,c,e⟩
      exact fail (necessary_split hG b m r d a c e)
    · rintro ⟨X,U,r,d,a,c⟩
      exact fail (necessary_middle hG b m r d a c)
end
end Residual
namespace ProductAverage
namespace Normalized
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

def tilt (M : Model G (fun i => Fin (card i))) (t : Fin n) (A B : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : ℝ :=
  P M {t} (A ∪ B) z / q M {t} A B z

theorem total_free (S : Finset (Fin n)) (f : (∀ i, Fin (card i)) → ℝ) :
    Free S (total S f) := by
  intro x z hz
  unfold total
  congr 1
  ext w
  simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
  exact forall₂_congr fun i hi => by rw [hz i hi]

theorem tilt_eq (M : Model G (fun i => Fin (card i))) (t : Fin n) (A B : Finset (Fin n))
    (z : ∀ i, Fin (card i)) :
    tilt M t A B z =
    (marg M.joint (insert t (A ∪ B)) z * Pole.innerDenom M.joint A B z * marg M.joint ∅ z) /
    (marg M.joint (A ∪ B) z * Pole.innerNumer M.joint {t} A B z) := by
  rw [tilt,P,cond,singleton_union,Pole.q_fraction,div_div_eq_mul_div]
  ring

theorem q_congr (M : Model G (fun i => Fin (card i))) (t : Fin n) (A B : Finset (Fin n))
    {z w : ∀ i, Fin (card i)} (h : ∀ i ∈ insert t (A ∪ B), z i = w i) :
    q M {t} A B z = q M {t} A B w := by
  have hf : Free (insert t (A ∪ B))ᶜ (q M {t} A B) := by
    apply av_free M
    · simp [disjoint_left]
    · apply Pfree; simp [disjoint_left]
  apply hf
  simp only [off,mem_filter,mem_univ,true_and,mem_compl,not_not]
  exact h

theorem tilt_sum (M : Model G (fun i => Fin (card i))) (t : Fin n) (d : Disjoint A B)
    (f : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
      (cond M.joint B ∅ z * (tilt M t A B z * f z))) =
     av M A ∅ (av M B ∅ (P M {t} (A ∪ B) * f) / q M {t} A B) x := by
  rw [← av_div M (show Free B (q M {t} A B) from total_free _ _)]
  change total (A ∪ B) (P M A ∅ * (P M B ∅ * (tilt M t A B * f))) x = _
  rw [total_union d,total_mul (Pfree M (de d.symm))]
  simp only [av,show tilt M t A B * f = P M {t} (A ∪ B) * f / q M {t} A B by
    funext w; simp only [Pi.mul_apply,Pi.div_apply,tilt]; ring]

theorem tilt_one (M : Model G (fun i => Fin (card i))) (t : Fin n) (d : Disjoint A B)
    (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z *
      (cond M.joint B ∅ z * (tilt M t A B z * 1))) = 1 := by
  rw [tilt_sum M t d (fun _ => 1)]
  have e : av M B ∅ (P M {t} (A ∪ B) * (fun _ => 1)) / q M {t} A B = 1 := by
    rw [show (fun _ : ∀ i, Fin (card i) => (1:ℝ)) = 1 from rfl,mul_one]
    exact funext fun w => div_self (q_pos M _ _ _ w).ne'
  rw [e,av_const M (disjoint_empty_right _) (fun _ _ _ => rfl)]
  rfl

private theorem weighted_valid (hr : Binding R t y) (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (tilt M t (R 2) (R 3) z * (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (insert t (R 2 ∪ R 3)) z)))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
          (tilt M t (R 2) (R 3) z * (marg M.joint (insert y (insert t (R 2 ∪ R 3))) (Function.update z y v) /
            marg M.joint (insert t (R 2 ∪ R 3)) z)))) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [eval_shape hr,hr.treatment,hr.outcome,Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    rw [insert_empty,← e,shape,ratio,q,Pchain]
    rw [← tilt_sum M t (hr.disjoint 2 3 (by decide))]
    apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simp [Function.update_of_ne h,hz i hi]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simpa [Function.update_of_ne h] using hz i hi
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      simp [← h]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      rw [Function.update_self] at h
      simp [← h]
    · intro z _
      have cm (S H) (h : y ∉ S ∪ H) :
          cond M.joint S H (Function.update z y v) = cond M.joint S H z :=
        cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      rw [cm (R 2) _ (by simp [ya]),cm (R 3) _ (by simp [yb])]
      have fix : ∀ i ∈ insert t (R 2 ∪ R 3), Function.update z y v i = z i :=
        fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi yn) _ _
      rw [tilt,tilt,q_congr M t _ _ fix,P,cm _ _ (by simpa using yn)]
      simp only [P,cond,singleton_union,union_insert,insert_comm]
      rw [ marg_congr M.joint (insert t (R 2 ∪ R 3)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi yn) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g yn z, sum_div, mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem test_transfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n))
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (tilt M t (R 2) (R 3) z * (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z)))) =
      if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2 ∪ R 3)) z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2 ∪ R 3)) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]

    by_cases ht : Disjoint H D
    case neg =>
      rw [show goal = 0 by simp [goal, ht], mul_zero]
      apply sum_eq_zero
      intro J hJ
      have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
        (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
      have h := congrArg ((1-s)^J.card * ·) (target J dj (by rintro rfl; contradiction))
      simp only [mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,ite_eq_left ht,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    intro J hJ ne
    have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3

  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) a z * (marg (P s) b z * (Pole.innerDenom (P s) a b z * q z))
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) ∅ z * (marg (P s) (a ∪ b) z * Pole.innerNumer (P s) {t} a b z)
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  have frac (z s) (N : Model G (fun i => Fin (card i))) (e : N.joint = P s) :
      numer z s / denom z s = cond N.joint a ∅ z *
        (cond N.joint b ∅ z * (tilt N t a b z * (q z / marg N.joint (insert t (a ∪ b)) z))) := by
    unfold numer denom
    rw [← e,tilt_eq]
    simp only [cond,union_empty]
    have hx := (positive_margin N ∅ z).ne'
    have hy := (positive_margin N (insert t (a ∪ b)) z).ne'
    have hz := (positive_margin N (a ∪ b) z).ne'
    have hq := (Pole.innerNumer_pos N {t} a b z).ne'
    rw [← mul_div_mul_right _ _ (mul_ne_zero hx hy)]
    ring
  have hn (z) : Pol (fun s => Pole.innerNumer (P s) {t} a b z) := by
    unfold Pole.innerNumer
    apply pol_sum _ (fun w s => marg (P s) b w * marg (P s) ({t} ∪ (a ∪ b)) w *
        ∏ v ∈ (off b z).erase w, marg (P s) (a ∪ b) v)
    intro w
    exact pol_mul (pol_mul (pol _ _) (pol _ _)) (pol_prod _ (fun v s => marg (P s) (a ∪ b) v) (pol _))
  have hg (z) : Pol (fun s => Pole.innerDenom (P s) a b z) :=
    pol_prod _ (fun w s => marg (P s) (a ∪ b) w) (pol _)
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol_mul (hg _) ⟨0,deg_const _ _⟩)))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (hn _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := weighted_valid hr hv N g x
      rw [hd,he] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac z s N e,e,signed]
      change _ = cond (P s) a ∅ z * (cond (P s) b ∅ z *
        (tilt N t a b z * (_ / marg (P s) (insert t (a ∪ b)) z)))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (Pole.innerNumer_pos N _ _ _ _))
  have ep : M.joint = P 1 := by funext w; simp [P,K]
  simp only [fun z => frac z 1 M ep] at h
  exact h


variable {m : ℕ}

theorem wide_tilt (M : Model G (fun _ => Fin m)) (t : Fin n) (A B : Finset (Fin n))
    (x : Scene n m) : tilt (wide M) t A B x = tilt M t A B (core ∘ x) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := r ({t} ∪ (A ∪ B)) / r (A ∪ B)
  have wc (z : Scene n m) :
      P (wide M) {t} (A ∪ B) z = c * P M {t} (A ∪ B) (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [P,cond,P,cond,e,e,div_mul_div_comm]
  have ne : c ≠ 0 := by
    intro h
    have e := wc x
    rw [h,zero_mul] at e
    exact (Ppos _ _ _ _).ne' e
  have avg := projected_adjust (A := ∅) M x (notMem_empty t) (disjoint_empty_left B)
    (P M {t} (A ∪ B))
  have em {k : ℕ} (Q : Model G (fun _ => Fin k)) (z : Vec n k) :
      cond Q.joint ∅ ∅ z = 1 := by rw [cond,empty_union,div_self (positive_margin _ _ _).ne']
  simp only [empty_union,em,one_mul] at avg
  have ce : q (wide M) {t} A B x = c * q M {t} A B (core ∘ x) := by
    simp only [q,av,total,Pi.mul_apply,wc,mul_left_comm (P (wide M) B ∅ _) c,← mul_sum]
    exact congrArg (c * ·) avg
  rw [tilt,tilt,wc,ce,mul_div_mul_left _ _ ne]

/-- A family of necessary moment identities, indexed by connected sets
of tables in the outcome component. K is arbitrary on internal nodes
and conditionally centered at the marked nodes in V. If the treatment
is marked, the corresponding term under intervention is zero. -/
theorem network_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t (R 2 ∪ R 3)) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (tilt M t (R 2) (R 3) z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z)))) =

      if t ∈ N.H then 0 else ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨ty,ta,_,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (insert t (R 2 ∪ R 3)) := by simp [Ne.symm ty,ya',yb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  let D : Finset (Fin n) := {t}
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := rfl
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i ni it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun h => ni (mem_insert.mpr (Or.inl (mem_singleton.mp h)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := test_transfer hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2 ∪ R 3)) u / marg (wide M).joint (insert t (R 2 ∪ R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) (core ∘ u) / marg M.joint (insert t (R 2 ∪ R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2 ∪ R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,wide_tilt,projected_do hG] at e
  rw [projected_adjust M z ta ab (fun v => tilt M t (R 2) (R 3) v * (marg (fun w => M.joint w * k w) (insert t (R 2 ∪ R 3)) v /
    marg M.joint (insert t (R 2 ∪ R 3)) v)),zx] at e

  simpa only [D,disjoint_singleton_right,ite_not] using e
private noncomputable def lhsV (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A ∅ z * (cond P.M.joint B ∅ z *
    (tilt P.M t A B z * (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z)))

private theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B t (pairTest P Q) = lhsV H A B t P * lhsV H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A ∅ z * (cond U.M.joint B ∅ z *
      (tilt U.M t A B z * (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t (A ∪ B)) z / marg U.M.joint (insert t (A ∪ B)) z)))
  have e (U : Test G) : lhsV H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold lhsV marg off
    simp [f,marg]
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (insert t (A ∪ B)) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (insert t (A ∪ B)) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (insert t (A ∪ B)) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t (A ∪ B)) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have qt (w : Fin n → Zip P.k Q.k) :
      q (pairTest P Q).M {t} A B w = q P.M {t} A B (fstV w) * q Q.M {t} A B (sndV w) := by
    let g (U : Test G) := Shape32.P U.M B ∅ * Shape32.P U.M {t} (A ∪ B)
    have v (U : Test G) (x : Vec n U.k) : q U.M {t} A B x = marg (g U) Bᶜ x := by
      simp [q,av,total,g,marg,off]
    have e : g (pairTest P Q) = fun z => g P (fstV z) * g Q (sndV z) := by
      funext z
      simp only [g,Pi.mul_apply,Shape32.P,cond,mv,← div_mul_div_comm]
      ring
    rw [v,v,v,e,zipSum]
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,tilt,Shape32.P,cond,mv,mk,qt,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0

/- Products of models let us impose each centering condition in a separate
coordinate. Unless some single marked row always gives zero, cancellation
of the product yields the identity for arbitrary tests. -/
private theorem tensor_reduction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hn : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), ¬ Muted G N.H (R 2) (R 3) t a)
    (P : Test G) :
    lhsV N.H (R 2) (R 3) t P =
      if t ∈ N.H then 0 else rhsV N.H {t} P := by
  let L := lhsV (G := G) N.H (R 2) (R 3) t
  let J := fun U : Test G => if t ∈ N.H then 0 else rhsV N.H {t} U
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (insert t (R 2 ∪ R 3))) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 2 ∪ R 3)) x / marg P.M.joint (insert t (R 2 ∪ R 3)) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        simpa only [mul_one] using tilt_one P.M t (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ (insert t (R 2 ∪ R 3)), Center U a) : L U = J U :=
    network_identity hG hr hv N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair_lhs] at e
  by_cases ht : t ∈ N.H
  · simp only [ite_eq_left ht] at eq
    exact (nq eq).elim
  simp only [ite_eq_right ht, pair_rhs] at e eq ⊢
  rw [← eq] at e
  exact mul_right_cancel₀ nq e

variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (w : Vec n m) :=
  ProductAverage.bias M A B t w * tilt M t A B w

theorem bias_factor (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (w : Vec n m) :
    bias M A B t w = (marg M.joint A w * marg M.joint B w / marg M.joint (A ∪ B) w) /
      q M {t} A B w := by
  rw [bias,ProductAverage.bias,tilt,P,cond,singleton_union]
  have h := (positive_margin M (insert t (A ∪ B)) w).ne'
  have k := (positive_margin M (A ∪ B) w).ne'
  have j := (q_pos M {t} A B w).ne'
  conv_rhs => rw [← mul_div_mul_right _ _ h]
  ring

private theorem mass_identity (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (P : Test G) :
    lhsV H A B t P =
    marg (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) {t} P.x := by
  classical
  have dis : Disjoint (A ∪ B) ({t} : Finset _) := by simp [ta,tb]
  have splitM (f : Vec n P.k → ℝ) (S : Finset (Fin n)) (hs : t ∉ S) :
      ∑ z ∈ off S P.x, marg f (insert t S) z = marg f {t} P.x := by
    induction S using Finset.induction_on with
    | empty => simp [off_empty]
    | @insert a S ha ih =>
      obtain ⟨e,nt⟩ := not_or.mp (mt mem_insert.mpr hs)
      rw [sum_off_insert ha,insert_comm t a]
      simp only [sum_marg_insert f (show a ∉ insert t S by simp [ha,Ne.symm e]), ih nt]
  rw [← splitM (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w) (A ∪ B) (by simp [ta,tb]),lhsV]
  apply sum_congr rfl
  intro z hz
  let V := insert t (A ∪ B)
  have eq (w : Vec n P.k) (hw : w ∈ agree V z) : bias P.M A B t w = bias P.M A B t z := by
    have e (S : Finset (Fin n)) (s : S ⊆ V) : marg P.M.joint S w = marg P.M.joint S z :=
      marg_congr _ _ fun _ hi => mem_agree.mp hw _ (s hi)
    rw [bias,bias,tilt,tilt,Shape32.P,cond,singleton_union,ProductAverage.bias,ProductAverage.bias,
      q_congr P.M t A B (mem_agree.mp hw),e (A ∪ B) (subset_insert _ _),e A (subset_union_left.trans (subset_insert _ _)),
      e B (subset_union_right.trans (subset_insert _ _)), e V Subset.rfl]
    rw [cond,singleton_union]
  have norm : marg P.M.joint ∅ z = 1 := by
    rw [marg_empty,← P.M.doJoint_empty z,P.M.sum_doJoint hG]
  rw [marg_eq_agree (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B t w)]
  rw [sum_congr rfl (fun w hw => congrArg ((P.M.joint w * ∏ i ∈ H, P.K i w) * ·) (eq w hw)),
    ← sum_mul,← marg_eq_agree,cond,cond,union_empty,union_empty,norm,div_one,div_one]
  unfold V bias ProductAverage.bias
  ring

private theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U) (_tu : t ∈ U)
    (ab : Disjoint A B) (_tb : t ∉ B)
    {x z : Vec n m} (e : ∀ i ∈ U, x i = z i) : bias M A B t x = bias M A B t z := by

  rw [bias,bias,ProductAverage.bias_congr hJ M sub _tu ab _tb e,tilt,tilt]
  have hh (w : Vec n m) :
      P M {t} (A ∪ B) w = P M {t} ((A ∪ B) ∩ U) w := by
    have ds : DSep J {t} ((A ∪ B) \ U) ((A ∪ B) ∩ U) :=
      sep_out sub (singleton_subset_iff.mpr _tu) (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    simpa [P] using globalMarkov hJ M ds w
  have hf : Free (Uᶜ \ B) (q M {t} A B) := by
    apply av_free M
    · simp [disjoint_left]
    · rw [funext hh]
      apply Pfree
      simp [disjoint_left]
      grind
  have hg := (total_free B (P M B ∅ * P M {t} (A ∪ B))).union hf
  have same : x ∈ off (B ∪ (Uᶜ \ B)) z := by
    simp [off]; grind
  rw [hh x,hh z,show q M {t} A B x = q M {t} A B z from hg _ _ same]
  rw [P,cond_congr _ _ _ (z := x) (z' := z) (fun i hi => e i (by simp at hi; grind))]

theorem pos_bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (t : Fin n) (x : Vec n m) : 0 < bias M A B t x :=
  mul_pos (ProductAverage.pos_bias M A B t x) (div_pos (Ppos _ _ _ _) (q_pos _ _ _ _ _))

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/
private theorem pinned {M : Model G (fun _ => Fin m)} {x u : Vec n m}
    (hG : Acyclic G) (ha : a ∈ H) (e : ∀ i, i ≠ a → u i = x i) :
    ∃ P : Test G, Center P a ∧
      (∀ (A B : Finset (Fin n)) (t : Fin n), t ∉ A → t ∉ B →
       lhsV H A B t P =
        marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) x * M.cpt a x (u a) -
        (if u t = x t then marg (fun w => M.joint w * bias M A B t w)
          (insert t (scope G H)) u * M.cpt a x (x a) else 0)) ∧
      (∀ t, u t = x t → rhsV H {t} P =
        marg (M.doJoint {t} x) (scope G H) x * M.cpt a x (u a) -
        marg (M.doJoint {t} x) (scope G H) u * M.cpt a x (x a)) := by
  classical
  let f (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ insert i (G i), j ≠ a → w j = x j then 1 else 0
  let p := M.cpt a x
  let d (v : Fin m) := (if v = x a then p (u a) else 0) - (if v = u a then p (x a) else 0)
  let K (i : Fin n) (w : Vec n m) := f i w * (if i = a then d (w a) else 1)
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    have eq : f i w = f i z := by
      unfold f
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h _ hj])
    by_cases hi : i = a
    · subst i; simp only [K,eq,h _ (mem_insert_self _ _)]
    simp [K,hi,eq]
  have bd (i w) : |K i w| ≤ 1 := by
    have pos (v) : 0 < p v := M.pos _ _ _
    have le (v) : p v ≤ 1 := (single_le_sum (f := p) (fun _ _ => (pos _).le)
      (mem_univ v)).trans_eq (M.norm _ _)
    have b (v) : |d v| ≤ 1 := by
      rw [abs_le]; unfold d
      split_ifs <;> constructor <;> linarith [pos (x a),pos (u a),le (x a),le (u a)]
    unfold K f; split_ifs <;> simp [b]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change Vec n m at z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have fe (v : Fin m) : f a (Function.update z a v) = f a z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun h => by rw [Function.update_of_ne h])
    simp only [K,fe,ite_true,Function.update_self]
    by_cases h : ∀ j ∈ insert a (G a), j ≠ a → z j = x j
    · obtain ⟨r,hr⟩ := hG
      have he : M.cpt a z = p := M.local_ _ _ _ fun j hj =>
        h j (mem_insert_of_mem hj) (ne_of_apply_ne r (hr _ _ hj).ne)
      simp [show f a z = 1 from ite_eq_left h,he,d,mul_sub,mul_ite,sum_sub_distrib]; ring
    simp [show f a z = 0 from ite_eq_right h]
  refine ⟨P,cen,?_,?_⟩
  all_goals
    have prodK (w : Vec n m) :
        (∏ i ∈ H, K i w) =
          (if ∀ i ∈ scope G H, w i = x i then p (u a) else 0) -
          (if ∀ i ∈ scope G H, w i = u i then p (x a) else 0) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ha]
      by_cases h : ∀ j ∈ scope G H, j ≠ a → w j = x j
      · have one : (∏ i ∈ H, f i w) = 1 := prod_eq_one fun i hi =>
          ite_eq_left fun j hj => h _ (in_scope.mpr ⟨_,hi,hj⟩)
        have eq (z : Vec n m) (ez : ∀ i, i ≠ a → z i = x i) :
            (∀ i ∈ scope G H, w i = z i) ↔ w a = z a := by
          refine ⟨fun k => k a (self_scope ha),fun k i hi => ?_⟩
          by_cases ne : i = a
          · exact ne.symm ▸ k
          exact (h i hi ne).trans (ez i ne).symm
        simp only [one,one_mul,eq x (fun _ _ => rfl),eq u e,d]
      obtain ⟨j,hj,nj,dj⟩ : ∃ j ∈ scope G H, j ≠ a ∧ w j ≠ x j := by
        by_contra hh; exact h (fun j hj nj => by_contra fun d => hh ⟨j,hj,nj,d⟩)
      obtain ⟨i,hi,ji⟩ := in_scope.mp hj
      rw [prod_eq_zero hi (show f i w = 0 from ite_eq_right (fun g => dj (g j ji nj))),
        zero_mul,ite_eq_right (fun g => dj (g j hj)),
        ite_eq_right (fun g => dj ((g j hj).trans (e j nj))),sub_zero]
  · intro A B t ta tb
    rw [mass_identity hG ta tb]
    change marg (fun w => (M.joint w * ∏ i ∈ H, K i w) * bias M A B t w) {t} x = _
    by_cases et : u t = x t
    · simp only [marg,sum_filter,prodK,ite_eq_left et,sum_mul,← sum_sub_distrib]
      apply sum_congr rfl
      intro w _
      simp only [forall_mem_insert,mem_singleton,forall_eq,et,p]
      split_ifs <;> first | ring1 | tauto
    simp only [marg,sum_filter,prodK,ite_eq_right et,sum_mul,sub_zero]
    apply sum_congr rfl
    intro w _
    have ne (h : w t = x t) (g : ∀ i ∈ scope G H, w i = u i) : False := by
      have eq : t = a := by_contra fun n => et (e _ n)
      exact et ((g t (eq.symm ▸ self_scope ha)).symm.trans h)
    simp only [forall_mem_insert,mem_singleton,forall_eq,p]
    split_ifs <;> first | ring1 | tauto
  · intro t _
    change (∑ w, M.doJoint {t} x w * ∏ i ∈ H, K i w) = _
    simp only [prodK,marg,sum_filter,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro w _
    simp only [p]; split_ifs <;> ring

private def Weak (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → lhsV H A B t P = 0 ∨
    (t ∉ H ∧ lhsV H A B t P = rhsV H {t} P)

private theorem weak_exists (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (hne : (N.H ∩ insert t (R 2 ∪ R 3)).Nonempty) :
    ∃ a ∈ N.H ∩ insert t (R 2 ∪ R 3), Weak G N.H (R 2) (R 3) t a := by
  by_contra h
  obtain ⟨a,ha⟩ := hne
  apply h
  refine ⟨a,ha,fun P _ => ?_⟩
  rw [tensor_reduction hG hr hv N (fun i hi mu => h ⟨i,hi,fun P c => Or.inl (mu P c)⟩)]
  split <;> simp_all

private theorem weak_t (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ht : t ∈ H) (weak : Weak G H A B t t) : False := by
  let x : State n := fun _ => 0
  let u := Function.update x t 1
  let M : Model G (fun _ => Fin 4) := {
    cpt := fun _ _ _ => 1 / 4
    pos := by intros; norm_num
    local_ := by intros; rfl
    norm := by intros; norm_num
  }
  obtain ⟨P,c,l,_⟩ := pinned (M := M) (x := x) (u := u) hG ht
    (fun i hi => Function.update_of_ne hi _ _)
  have eq := l A B t ta tb
  have ne : u t ≠ x t := by simp [u,x]
  rw [(weak P c).resolve_right (fun h => h.1 ht),ite_eq_right ne,sub_zero] at eq
  exact (mul_pos (marg_pos (fun w => (mul_pos (joint_pos M w) (pos_bias M A B t w)).le) _
    (mul_pos (joint_pos M x) (pos_bias M A B t x))) (M.pos _ _ _)).ne eq

private theorem weak_bias (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (at' : a ≠ t)
    (weak : Weak G H A B t a) (sub : J.Sub G)
    (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (M : Model J (fun _ => Fin m)) {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    bias M A B t x = bias M A B t u := by
  classical
  obtain ⟨P,c,l,r⟩ := pinned (M := M.lift sub) hG ha e
  let U := insert t (scope G H)
  have up : J a ⊆ scope G H := fun _ hj => in_scope.mpr ⟨_,ha,mem_insert_of_mem (sub a hj)⟩
  have et := e t at'.symm
  have hz : lhsV H A B t P = 0 := by
    rcases weak P c with h | ⟨_,h⟩
    · exact h
    rw [h,r _ et]
    exact sub_eq_zero.mpr (sink_prop M sink (self_scope ha) up {t} (by simp [at']) e)
  have q := l A B t ta tb
  rw [hz,ite_eq_left et,eq_comm,sub_eq_zero] at q
  have bb (w : Vec n m) :
      marg (fun v => M.joint v * bias M A B t v) U w = marg M.joint U w * bias M A B t w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl; intro z hz
    congr 1
    apply bias_congr (sub_ac hG sub) M _ (mem_insert_self t (scope G H)) ab tb (mem_agree.mp hz)
    intro i j hj
    have hi := inside i j hj
    exact ⟨mem_insert_of_mem (self_scope hi),mem_insert_of_mem (in_scope.mpr ⟨_,hi,mem_insert_of_mem (sub _ hj)⟩)⟩
  have q' := sink_prop M sink (show a ∈ U from mem_insert_of_mem (self_scope ha))
    (up.trans (subset_insert _ _)) ∅ (notMem_empty _) e
  rw [M.doJoint_empty] at q'
  change marg (fun v => M.joint v * bias M A B t v) U x * M.cpt a x (u a) =
    marg (fun v => M.joint v * bias M A B t v) U u * M.cpt a x (x a) at q
  rw [bb,bb,mul_right_comm,mul_right_comm (marg M.joint U u),q'] at q
  exact mul_left_cancel₀ (mul_pos (positive_margin M _ _) (M.pos _ _ _)).ne' q


theorem sum_q (M : Model G (fun _ => Fin m)) (ta : t ∉ A) (tb : t ∉ B) (x : Vec n m) :
    ∑ v, q M {t} A B (Function.update x t v) = 1 := by
  have one : total {t} (P M {t} (A ∪ B)) = 1 := by
    have h := total_cond M.joint (A := {t}) (B := ∅) (S := A ∪ B) (by simp [ta,tb])
    rw [union_empty] at h
    exact h.trans (funext fun z => by rw [cond,empty_union,div_self (positive_margin _ _ _).ne']; rfl)
  have d : Disjoint ({t} : Finset _) B := by simp [tb]
  have e : total {t} (q M {t} A B) = 1 := by
    rw [q,av,total_comm d,total_mul (Pfree M (de d)),one]
    exact av_const M (disjoint_empty_right _) (fun _ _ _ => rfl)
  have g := congrFun e x
  change (∑ z ∈ off (insert t ∅) x, q M {t} A B z) = 1 at g
  rwa [sum_off_insert (notMem_empty t),off_empty,sum_singleton] at g

private theorem weak_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i) :
    (a ∈ A → DSep J B {a} (A \ {a})) ∧
    (a ∈ B → DSep J A {a} (B \ {a})) := by
  have ne : a ≠ t := by rintro rfl; exact weak_t hG ta tb ha weak
  have eq (M : Model J (fun _ => Fin 4)) (x u : State n) (e : ∀ i, i ≠ a → u i = x i) :
      marg M.joint A x * marg M.joint B x / marg M.joint (A ∪ B) x =
      marg M.joint A u * marg M.joint B u / marg M.joint (A ∪ B) u := by
    have val (v : Fin 4) :
        marg M.joint A x * marg M.joint B x / marg M.joint (A ∪ B) x *
          q M {t} A B (Function.update u t v) =
        marg M.joint A u * marg M.joint B u / marg M.joint (A ∪ B) u *
          q M {t} A B (Function.update x t v) := by
      have g := weak_bias hG ta tb ab ha ne weak sub inside sink M
        (x := Function.update x t v) (u := Function.update u t v)
        (by intro i hi; by_cases j : i = t <;> simp [j,e _ hi])
      have fix (S : Finset (Fin n)) (nt : t ∉ S) (w : State n) :
          marg M.joint S (Function.update w t v) = marg M.joint S w :=
        marg_congr _ _ (fun i h => Function.update_of_ne (ne_of_mem_of_not_mem h nt) _ _)
      rwa [bias_factor,bias_factor,fix _ ta,fix _ tb,fix (A ∪ B) (by simp [ta,tb]),
        fix _ ta,fix _ tb,fix (A ∪ B) (by simp [ta,tb]),
        div_eq_div_iff (q_pos M _ _ _ _).ne' (q_pos M _ _ _ _).ne'] at g
    have g := sum_congr (s₁ := univ) rfl (fun v _ => val v)
    rwa [← mul_sum,← mul_sum,sum_q M ta tb,sum_q M ta tb,mul_one,mul_one] at g
  exact ⟨fun h => flat_sep h ab eq, fun h => flat_sep h ab.symm
    (fun M x u e => by simpa only [mul_comm,union_comm] using eq M x u e)⟩
variable {V : Finset (Fin n)} {h i j : Fin n}

/-- Combine separation from B with a separation tested after isolating B.
On the side of the first cut containing a, every relevant path to the
conditioning set survives the isolation. -/
theorem isolate_join (aa : a ∈ A) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (d : DSep J B {a} (A \ {a}))
    (e : DSep (eraseNodes J B) {t} {a} (A \ {a})) :
    DSep J (insert t B) {a} (A \ {a}) := by
  let Z := A \ {a}
  let K := eraseNodes J B
  have az : a ∉ Z := by simp [Z]
  have tz : t ∉ Z := fun m => ta (mem_sdiff.mp m).1
  have bz : Disjoint B Z := ab.symm.mono_right sdiff_subset
  obtain ⟨P,ap,bp,cp⟩ := moral_region J d.symm
  obtain ⟨Q,aq,tq,cq⟩ := moral_region K e.symm
  have total (S : Finset (Fin n)) : {a} ∪ S ∪ (A \ {a}) = A ∪ S := by
    ext k; simp; grind
  rw [total] at cp cq
  have nB (c) (pc : P c) : c ∉ B := fun b => bp _ b (disjoint_left.mp bz b) pc
  have keep (c) (nc : c ∉ B) (p) (np : p ∉ B) (f : p ∈ J c) : p ∈ K c := by
    simp [K,eraseNodes,bar,under,nc,np,f]
  have base (c) (hc : c ∈ ancestors J (A ∪ B)) (pc : P c) :
      c ∈ ancestors K (A ∪ {t}) := by
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact seed_mem_ancestors _ _ (mem_union_left _ ((mem_union.mp hv).resolve_right (nB _ pc)))
    | @head i j f r ih =>
      by_cases ia : i ∈ A
      · exact seed_mem_ancestors _ _ (mem_union_left _ ia)
      by_cases ja : j ∈ A
      · exact ancestors_parent_closed _ _ (seed_mem_ancestors _ _ (mem_union_left _ ja))
          (keep j (disjoint_left.mp ab ja) i (nB i pc) f)
      have jc := (mem_ancestors_iff_reaches J (A ∪ B) j).mpr ⟨_,hv,r⟩
      have pj := cp _ jc i (mem_insert_of_mem f) (fun h => ia (mem_sdiff.mp h).1)
        j (mem_insert_self _ _) (fun h => ja (mem_sdiff.mp h).1) pc
      exact ancestors_parent_closed _ _ (ih jc pj) (keep _ (nB _ pj) _ (nB _ pc) f)
  have late (c) (hc : c ∉ ancestors J (A ∪ B)) (p : Reach J c t) :
      c ∈ ancestors K (A ∪ {t}) ∧ ¬ Q c := by
    have outside (i) (ni : i ∉ ancestors J (A ∪ B)) : i ∉ A ∧ i ∉ B :=
      not_or.mp (fun h => ni (seed_mem_ancestors _ _ (mem_union.mpr h)))
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨seed_mem_ancestors _ _ (by simp),tq _ (by simp) tz⟩
    | @head i j f r ih =>
      have nj : j ∉ ancestors J (A ∪ B) :=
        fun h => hc (ancestors_parent_closed _ _ h f)
      obtain ⟨m,g⟩ := ih nj
      have fk := keep _ (outside _ nj).2 _ (outside _ hc).2 f
      exact ⟨ancestors_parent_closed _ _ m fk,fun u => g (cq _ m i (mem_insert_of_mem fk)
        (fun h => (outside _ hc).1 (mem_sdiff.mp h).1) j (mem_insert_self _ _)
          (fun h => (outside _ nj).1 (mem_sdiff.mp h).1) u)⟩
  apply DSep.symm
  apply sep_coloring (fun i => P i ∧ Q i)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨ap _ (by simp) az,aq _ (by simp) az⟩
  · intro i hi h
    rcases mem_insert.mp hi with rfl|hi
    · exact tq _ (by simp) tz h.2
    exact nB i h.1 hi
  rw [total]
  intro c hc i hi ni j hj nj
  have lift (k) (hk : k ∈ insert c (J c)) (pk : P k) (nc : c ∉ B) :
      k ∈ insert c (K c) :=
    mem_insert.mpr ((mem_insert.mp hk).imp_right (keep c nc k (nB _ pk)))
  by_cases m : c ∈ ancestors J (A ∪ B)
  · have eq (pc : P i) : c ∉ B ∧ c ∈ ancestors K (A ∪ {t}) := by
      by_cases ca : c ∈ A
      · exact ⟨disjoint_left.mp ab ca,seed_mem_ancestors _ _ (mem_union_left _ ca)⟩
      have pc' := cp _ m _ hi ni _ (mem_insert_self _ _) (fun h => ca (mem_sdiff.mp h).1) pc
      exact ⟨nB _ pc',base _ m pc'⟩
    have e : P i ↔ P j := ⟨cp _ m _ hi ni _ hj nj,cp _ m _ hj nj _ hi ni⟩
    refine (and_congr_right ?_).trans (and_congr_left (fun _ => e))
    intro pi
    obtain ⟨nc,g⟩ := eq pi
    exact ⟨cq _ g _ (lift _ hi pi nc) ni _ (lift _ hj (e.mp pi) nc) nj,
           cq _ g _ (lift _ hj (e.mp pi) nc) nj _ (lift _ hi pi nc) ni⟩
  have ct : Reach J c t := by
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    by_cases vt : v = t
    · exact vt ▸ r
    exact (m ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,by simp at hv ⊢; tauto,r⟩)).elim
  obtain ⟨mc,neg⟩ := late c m ct
  have ng : c ∉ A ∪ B := fun h => m (seed_mem_ancestors _ _ h)
  have no (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) : ¬ (P k ∧ Q k) := by
    rintro ⟨p,q⟩
    exact neg (cq _ mc _ (lift _ hk p (fun h => ng (mem_union_right _ h))) nk _
      (mem_insert_self _ _) (fun h => ng (mem_union_left _ (mem_sdiff.mp h).1)) q)
  exact iff_of_false (no _ hi ni) (no _ hj nj)

private theorem weak_left (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Weak G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (aa : a ∈ A) : DSep J (insert t B) {a} (A \ {a}) := by
  refine isolate_join aa ab ta tb ((weak_sep hG ta tb ab ha weak sub inside sink).1 aa) ?_
  let K := eraseNodes J B
  have s : K.Sub J := eraseNodes_sub _ _
  have sk : K.Sub G := fun i => (s i).trans (sub i)
  have d : DSep K A B ∅ := by
    apply DSep.symm
    apply sep_isolated_set _ _ ab.symm
    · intro i hi; simp [K,eraseNodes,under,bar,hi]
    · intro i j hj e; exact (mem_sdiff.mp e).2 hj
  have ac := sub_ac hG sk
  apply flat_sep aa (by simp [ta] : Disjoint A {t})
  intro M x u e
  have b := weak_bias hG ta tb ab ha (ne_of_mem_of_not_mem aa ta) weak sk
    (fun i j h => inside i j (s i h)) (fun i h => sink i (s i h)) M e
  have a0 (w : State n) : marg M.joint ∅ w = 1 := by
    rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint ac]
  have eq (w : State n) : bias M A B t w = 1 / P M {t} A w := by
    rw [bias_factor,q_indep M ac ab (by simp [tb]) d]
    have f := globalMarkov ac M d w
    rw [cond,cond,union_empty,union_empty,a0,div_one,div_eq_iff (positive_margin _ _ _).ne'] at f
    rw [← f,div_self (positive_margin _ _ _).ne']
  rw [eq,eq,P,cond,cond,one_div,one_div,inv_inj,div_eq_div_iff
      (positive_margin _ _ _).ne' (positive_margin _ _ _).ne'] at b
  rw [union_comm A, marg_congr M.joint {t} (z := u) (z' := x)
    (by intro i hi; rw [mem_singleton.mp hi]; exact e t (ne_of_mem_of_not_mem aa ta).symm),
    div_eq_div_iff (positive_margin _ _ _).ne' (positive_margin _ _ _).ne']
  rw [mul_right_comm,mul_right_comm (marg _ A u),mul_comm (marg _ A x),← b,mul_comm (marg _ _ x) (marg _ A u)]

private theorem band_no_sub {X Z : Finset (Fin n)} (hh : h ∈ ancestors G V)
    (ha : a ∈ band G V h) (av : a ∈ V) (az : a ∉ Z) (xz : Disjoint X Z)
    (ax : a ∉ X) (zz : Z ⊆ V)
    (total : ∀ v ∈ band G V h, v ∈ V → v ∈ {a} ∪ X ∪ Z)
    (keep : ∀ c ∈ band G V h, ∀ p ∈ G c, p ≠ a → p ∈ J c)
    (sep : DSep J X {a} Z) : Disjoint (scope G (band G V h)) X := by
  have anc (c) (hc : c ∈ band G V h) : c ∈ ancestors J ({a} ∪ X ∪ Z) := by
    have u := clan_sub hh (in_band.mp hc)
    rw [← cut_anc] at u
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
    have step (k) (p : Reach (under G V) c k) (q : Reach (under G V) k v) :
        k ∈ band G V h ∧ Reach J c k := by
      induction p with
      | refl => exact ⟨hc,.refl⟩
      | @tail i j r e ih =>
        obtain ⟨hi,p⟩ := ih (q.head e)
        obtain ⟨g,n⟩ := mem_sdiff.mp e
        have aj := (mem_ancestors_iff_reaches G V j).mpr ⟨v,hv,reach_mono (sub_under _ _) q⟩
        have b := in_band.mpr ((clan_edge aj g n).mp (in_band.mp hi))
        exact ⟨b,p.tail (keep _ b _ g (ne_of_mem_of_not_mem av n).symm)⟩
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,total _ (step v r .refl).1 hv,(step v r .refl).2⟩
  obtain ⟨P,pa,px,cl⟩ := moral_region _ sep.symm
  let Q (c : Fin n) := ∀ k ∈ insert c (J c), k ∉ Z → P k
  have edge (c) (hc : c ∈ band G V h) (p) (hp : p ∈ G c) (nv : p ∉ V) :
      Q p ↔ Q c := by
    have e := keep _ hc _ hp (ne_of_mem_of_not_mem av nv).symm
    have nz : p ∉ Z := fun h => nv (zz h)
    exact ⟨fun f k hk nk => cl c (anc _ hc) _ (mem_insert_of_mem e) nz _ hk nk
        (f p (mem_insert_self _ _) nz),
      fun f k hk nk => cl p (ancestors_parent_closed _ _ (anc _ hc) e) _ (mem_insert_self _ _) nz
        _ hk nk (f p (mem_insert_of_mem e) nz)⟩
  have qa : Q a := fun k hk nk => cl _ (anc _ ha) a (mem_insert_self _ _) az _ hk nk
    (pa a (mem_singleton_self _) az)
  refine disjoint_left.mpr ?_
  intro i hi ix
  obtain ⟨c,hc,e⟩ := in_scope.mp hi
  apply px i ix (disjoint_left.mp xz ix)
  apply (clan_ind hh Q edge ha hc).mp qa i _ (disjoint_left.mp xz ix)
  exact mem_insert.mpr ((mem_insert.mp e).imp_right fun g =>
    keep _ hc _ g (ne_of_mem_of_not_mem ix ax))

theorem component_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    Disjoint (scope G (band G V h)) (insert t (R 3)) ∨
    (∃ a ∈ R 3, a ∈ band G V h ∧
     (∀ J : Graph (Fin n), J.Sub G → (∀ i j, j ∈ J i → i ∈ canopy G V y ∪ band G V h) →
       (∀ i, a ∉ J i) → DSep J (R 2) {a} (R 3 \ {a})) ∧
     (t ∉ band G V h → Disjoint (scope G (band G V h)) (R 2))) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := band_net t hh ht
  have non : (N.H ∩ V).Nonempty := by
    rw [← cut_anc] at hh
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
    have b (i) (r : Reach (under G V) h i) (q : Reach (under G V) i v) : Clan G V h i := by
      induction r with
      | refl => exact clan_self
      | tail _ e ih =>
        exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
          ⟨v,hv,reach_mono (sub_under _ _) q⟩) (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp (ih (q.head e))
    rw [en]
    exact ⟨v,mem_inter.mpr ⟨mem_union_right _ (in_band.mpr (b _ p .refl)),hv⟩⟩
  subst V
  obtain ⟨a,h1,weak⟩ := weak_exists hG hr hv N non
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  have ne : a ≠ t := by rintro rfl; exact weak_t hG ta tb ah weak
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top ny h av)
  let E := band G (insert t (R 2 ∪ R 3)) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have d := weak_left hG ta tb ab (by rw [en]; exact ah) weak s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)
  rcases mem_union.mp ((mem_insert.mp av).resolve_left ne) with aa|bb
  · left
    have dj := disjoint_insert_left.mpr ⟨ta,ab.symm⟩
    refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
      ?_ keep (d aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto
  right
  refine ⟨a,bb,ha,?_,?_⟩
  · intro L l f k
    exact (weak_sep hG ta tb ab (by rw [en]; exact ah) weak l
      (fun i j e => by rw [en]; exact f i j e) k).2 bb
  intro nt
  have d' := (weak_sep hG ta tb ab (by rw [en]; exact ah) weak s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)).2 bb
  refine band_no_sub hh ha av (by simp) (ab.mono_right sdiff_subset) (disjoint_right.mp ab bb)
    (sdiff_subset.trans (subset_union_right.trans (subset_insert _ _))) ?_ keep d'
  intro v hv vv
  have h : v ≠ t := by rintro rfl; contradiction
  simp at vv ⊢; tauto


/-- The reweighted distribution must agree with the intervention on
every joint event involving tables feeding the outcome without crossing
the conditioning set, including all their parents. -/
theorem event_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin 4)) (x : State n)
    (X : Finset (Fin n)) (cov : X ⊆ scope G (canopy G V y)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * (tilt M t (R 2) (R 3) z * probAt M.joint X x V z))) =
      marg (M.doJoint {t} x) X x := by
  classical
  let H := canopy G V y
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  let K (i : Fin n) (w : State n) : ℝ :=
    if ∀ j ∈ X, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  let P : Test G := ⟨4,M.lift sj,x,K,loc,by intro i w; unfold K; split <;> simp⟩
  have pe (f : State n → ℝ) (w : State n) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (X) x w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ X, w i ≠ x i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H by rw [en]; exact hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have et : t ∉ N.H := fun h => avoid _ h (by simp [ev])
  subst V
  have k := tensor_reduction hG hr hv N
    (fun a ha => (avoid a (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim) P
  rw [ite_eq_right et] at k
  have eq (f : State n → ℝ) : (fun w => f w * ∏ i ∈ N.H, K i w) =
      restricted f (X) x := funext (pe f)
  change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
    (cond M.joint (R 3) ∅ z * (tilt M t (R 2) (R 3) z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
      (insert t (R 2 ∪ R 3)) z / _)))) =
      ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w at k
  rw [eq,eq] at k
  exact k.trans (by rw [marg,sum_filter]; apply sum_congr rfl; intro w _; unfold restricted; split_ifs <;> rfl)

theorem outer_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (M : Model J (fun _ => Fin 4)) (x : State n)
    (X : Finset (Fin n)) (cov : X ⊆ scope G (canopy G V y))
    (hx : X ⊆ R 2 ∨ (Disjoint X V ∧ DSep J X (insert t (R 3)) (R 2))) :
    marg (M.doJoint {t} x) X x = marg M.joint X x := by
  have ac := sub_ac hG sj
  have v : V = insert t (R 3) ∪ R 2 := by rw [ev,insert_union,union_comm (R 3)]
  have ex (z) : probAt M.joint X x V z = probAt M.joint X x (R 2) z := by
    rw [v]; apply event_less ac _ (D := insert t (R 3))
    rwa [← v]
  have ab := hr.disjoint 2 3 (by decide)
  have f : Free (R 3) (probAt M.joint X x (R 2)) := by
    intro a b hb
    unfold probAt
    rw [marg_congr _ _ (sameOff hb ab.symm),marg_congr M.joint _ (sameOff hb ab.symm)]
  have g : av M (R 3) ∅ (P M {t} (R 2 ∪ R 3) * probAt M.joint X x (R 2)) /
      q M {t} (R 2) (R 3) = probAt M.joint X x (R 2) := by
    rw [mul_comm,av_mul M f,mul_comm]
    exact div_cancel _ _ (q_pos M _ _ _)
  rw [← event_test hG hr hv ev sj M x X cov]
  simp only [ex]
  rw [tilt_sum M t ab (probAt M.joint X x (R 2)), g]
  have norm (z) : marg M.joint ∅ z = 1 := by
    rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]
  have total : ∑ z ∈ off (R 2) x, marg (restricted M.joint X x) (R 2) z = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint (R 2) ∅ by simp) x
  rw [← total]
  apply sum_congr rfl
  intro z _
  rw [Pi.mul_apply,P,cond,union_empty,norm,div_one,probAt,
    mul_div_cancel₀ _ (positive_margin _ _ _).ne']

theorem tip_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (bt : Tip G V y i) (bi : i ∈ R 2) :
    ¬ Reach G t i := by
  intro p
  let J := bar G {t}
  have s : J.Sub G := by intro j; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  obtain ⟨r,rank⟩ := id hG
  have p' : Reach J t i := by
    clear bt bi
    induction p with
    | refl => exact .refl
    | @tail v w q e ih =>
      have ne : w ≠ t := ne_of_apply_ne r ((reach_rank rank q).trans_lt (rank _ _ e)).ne'
      exact ih.tail (by simpa [J,bar,ne] using e)

  have nt : t ∉ R 2 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  apply clash (sub_ac hG s) _ (ne_of_mem_of_not_mem bi nt) p' (Relation.ReflTransGen.refl)
  intro M x
  have norm : marg M.joint ∅ x = 1 := by
    rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint (sub_ac hG s)]
  have obs : marg (M.doJoint {t} x) {i} x = marg M.joint {i} x := by
    exact outer_moment hG hr hv ev s M x {i} (singleton_subset_iff.mpr (tip_scope bt))
      (Or.inl (singleton_subset_iff.mpr bi))
  have fac (w : State n) :
      (if ∀ k ∈ ({i} ∪ {t} : Finset _), w k = x k then M.joint w else 0) =
      (if ∀ k ∈ ({i} : Finset _), w k = x k then M.doJoint {t} x w else 0) * M.cpt t x (x t) := by
    have e := M.local_ t w x (by simp [J,bar])
    by_cases h : w t = x t
    · simp only [Model.doJoint,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),
        forall_mem_union,mem_singleton,forall_eq,h,e,ite_true,and_true]
      split <;> simp [mul_comm]
    simp [Model.doJoint,h]
  have ft : marg M.joint {t} x = M.cpt t x (x t) := by
    have eq (w : State n) : (if ∀ j ∈ ({t} : Finset _), w j = x j then M.joint w else 0) =
        M.doJoint {t} x w * M.cpt t x (x t) := by
      by_cases e : w t = x t
      · have et := M.local_ t w x (by simp [J,bar])
        simp [Model.doJoint,e,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),et,mul_comm]
      simp [Model.doJoint,e]
    rw [marg,sum_filter]
    simp only [mem_singleton,forall_eq] at eq ⊢
    simp only [eq,← sum_mul,M.sum_doJoint (sub_ac hG s),one_mul]
  rw [ft,← obs]
  simp only [marg,sum_filter,sum_mul]
  exact sum_congr rfl fun w _ => fac w


private theorem top_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (ds : DSep J {t} (R 3) (R 2)) (M : Model J (fun _ => Fin 4)) (x : State n)
    (X Y : Finset (Fin n)) (cov : X ∪ Y ⊆ scope G (canopy G V y))
    (one : X ⊆ V ∨ Y ⊆ V)
    (hx : X ⊆ R 2 ∨ (Disjoint X V ∧ DSep J X (insert t (R 3)) (R 2)))
    (hy : Y ⊆ R 3 ∨ (Disjoint Y V ∧ DSep J Y (insert t (R 2)) (R 3))) :
    marg (M.doJoint {t} x) (X ∪ Y) x =
      marg M.joint X x * marg M.joint Y x := by
  have ab := hr.disjoint 2 3 (by decide)
  have h := event_test hG hr hv ev sj M x _ cov
  have ac := sub_ac hG sj
  have e : P M {t} (R 2 ∪ R 3) = P M {t} (R 2) :=
    funext fun w => by rw [union_comm]; exact globalMarkov ac M ds w
  have eq : q M {t} (R 2) (R 3) = P M {t} (R 2) := by
    rw [q,e]
    exact av_const M (disjoint_empty_right _) (Pfree M (by simp [ab.symm,(apart hr).2.2.1]))
  have one' (w) : tilt M t (R 2) (R 3) w = 1 := by
    rw [tilt,eq,e,div_self (Ppos M _ _ _).ne']
  simp only [one',one_mul] at h
  have test := h

  have u : V = insert t (R 2) ∪ R 3 := by rw [ev,insert_union]
  have v : V = insert t (R 3) ∪ R 2 := by rw [ev,insert_union,union_comm (R 3)]
  have ex (z) : probAt M.joint X x V z = probAt M.joint X x (R 2) z := by
    rw [v]; apply event_less ac _ (D := insert t (R 3))
    rwa [← v]
  have ey (z) : probAt M.joint Y x V z = probAt M.joint Y x (R 3) z := by
    rw [u]; apply event_less ac _ (D := insert t (R 2))
    rwa [← u]
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]

  have pair (z) : cond M.joint (R 2) ∅ z * (cond M.joint (R 3) ∅ z *
      probAt M.joint (X ∪ Y) x V z) =
      marg (restricted M.joint X x) (R 2) z * marg (restricted M.joint Y x) (R 3) z := by
    rw [event_product _ _ _ _ _ _ one,ex,ey,probAt,probAt,cond,cond,union_empty,union_empty,norm,div_one,div_one]
    rw [mul_left_comm (marg M.joint (R 3) z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',
      ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have total (U S : Finset (Fin n)) :
      ∑ z ∈ off S x, marg (restricted M.joint U x) S z = marg M.joint U x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint U x) (show Disjoint S ∅ by simp) x
  rw [← test,split_sum ab,← total X (R 2),← total Y (R 3),mul_sum]
  simp only [pair]
  apply sum_congr rfl
  intro z hz
  rw [sum_mul]
  have e (w : State n) (hw : w ∈ off (R 2) z) :
      marg (restricted M.joint Y x) (R 3) w = marg (restricted M.joint Y x) (R 3) z := by
    simp only [off,mem_filter] at hw
    exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
  rw [sum_congr rfl (fun w hw => congrArg (marg (restricted M.joint X x) (R 2) w * ·) (e w hw))]
  have zs : ∑ w ∈ off (R 2) z, marg (restricted M.joint X x) (R 2) w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint (R 2) ∅ by simp) z
  rw [← sum_mul,← sum_mul,zs,total]
private theorem top_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (root : G t = ∅)
    (sj : J.Sub G) (sink : ∀ i, t ∉ J i)
    (si : i ∈ scope G (canopy G V y)) (it : i ≠ t)
    (hi : i ∈ R 2 ∨ (i ∉ V ∧ DSep J {i} (insert t (R 3)) (R 2)))
    (a : Fin n) (p : Reach J a i) :
    (¬ Reach J a t) ∧
    ∀ j ∈ scope G (canopy G V y), j ≠ t → i ≠ j →
      (j ∈ R 3 ∨ (j ∉ V ∧ DSep J {j} (insert t (R 2)) (R 3))) →
      (i ∈ V ∨ j ∈ V) → ¬ Reach J a j := by
  have ac := sub_ac hG sj
  have hx : ({i} : Finset _) ⊆ R 2 ∨
      (Disjoint {i} V ∧ DSep J {i} (insert t (R 3)) (R 2)) := by
    simpa [it] using hi
  constructor
  · intro q
    have e := into_root root (reach_mono sj q)
    subst a
    exact it (reach_from_sink sink p).symm
  intro j sj' jt ij hj one r
  apply clash ac _ ij p r
  intro M x
  have tj : J t = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi =>
    notMem_empty i (root ▸ sj _ hi)
  have d : DSep J {t} (R 3) (R 2) := by
    have g : DSep J {t} (R 3 ∪ R 2) ∅ := by
      apply sep_isolated_set _ _ (by simp [(apart hr).2.1,(apart hr).2.2.1])
      · simpa using tj
      · simpa using sink
    simpa using Context.weak_union g
  have q := top_moment hG hr hv ev sj d M x {i} {j} (union_subset (singleton_subset_iff.mpr si) (singleton_subset_iff.mpr sj'))
    (by simpa using one) hx (by simpa using hj)
  rwa [action_sink ac M sink (by simp [jt.symm,it.symm])] at q


/-- If the treatment in a subgraph reads only B, the tilt changes the
B marginal to the conditional law given treatment. -/
theorem inner_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (ds : DSep J {t} (R 2) (R 3))
    (M : Model J (fun _ => Fin 4)) (x : State n)
    (X : Finset (Fin n)) (cov : X ⊆ scope G (canopy G V y))
    (hx : X ⊆ insert t (R 3) ∨ (Disjoint X V ∧ DSep J X (R 2) (insert t (R 3)))) :
    marg (M.doJoint {t} x) X x = cond M.joint X {t} x := by
  have ac := sub_ac hG sj
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have v : V = R 2 ∪ insert t (R 3) := by rw [ev,union_insert]
  have ex (z) : probAt M.joint X x V z = probAt M.joint X x (insert t (R 3)) z := by
    rw [v]; apply event_less ac _ (D := R 2)
    rwa [← v]
  have qt : P M {t} (R 2 ∪ R 3) = P M {t} (R 3) :=
    funext (globalMarkov ac M ds)
  have et : q M {t} (R 2) (R 3) = P M {t} ∅ := by
    rw [q,qt]
    simpa using av_total M (A := R 3) (B := {t}) (S := ∅) (by simp [tb])
  have wt (z) : cond M.joint (R 3) ∅ z * tilt M t (R 2) (R 3) z =
      cond M.joint (R 3) {t} z := by
    rw [tilt,et,qt,← mul_div_assoc]
    have e := congrFun (Pchain M (R 3) {t} ∅) z
    rw [union_empty,Pi.mul_apply] at e
    change P M (R 3) ∅ z * P M {t} (R 3) z / _ = _
    rw [← e,union_comm,Pchain,Pi.mul_apply,union_empty,mul_comm,mul_div_cancel_right₀ _
      (Ppos M _ _ _).ne']
    rfl
  have f : Free (R 2) (probAt M.joint X x (insert t (R 3))) := by
    have d : Disjoint (R 2) (insert t (R 3)) := by simp [ta,ab]
    intro a b hb
    unfold probAt
    rw [marg_congr _ _ (sameOff hb d),marg_congr M.joint _ (sameOff hb d)]
  have q0 := event_test hG hr hv ev sj M x X cov
  simp only [ex] at q0
  rw [← q0,split_sum ab]
  have collapse (z : State n) :
      (∑ w ∈ off (R 2) z, cond M.joint (R 2) ∅ w *
        (cond M.joint (R 3) ∅ w * (tilt M t (R 2) (R 3) w *
          probAt M.joint X x (insert t (R 3)) w))) =
      marg (restricted M.joint X x) (R 3 ∪ {t}) z / marg M.joint {t} z := by
    simp only [← mul_assoc (cond M.joint (R 3) ∅ _),wt]
    have ff := (Pfree M (A := R 2) (B := R 3) (S := {t}) (by simp [ta,ab])).mul f
    rw [show (∑ w ∈ off (R 2) z, cond M.joint (R 2) ∅ w *
        (cond M.joint (R 3) {t} w * probAt M.joint X x (insert t (R 3)) w)) = _
      from congrFun (av_const M (disjoint_empty_right _) ff) z]
    rw [Pi.mul_apply,P,cond,probAt,union_comm (R 3),singleton_union,mul_comm,
      div_mul_div_cancel₀ (positive_margin _ _ _).ne']
  simp only [collapse]
  have ex' : marg (restricted M.joint X x) {t} x = marg M.joint (X ∪ {t}) x := by
    simp only [marg,sum_filter,restricted,forall_mem_union]; apply sum_congr rfl; intro w _
    split_ifs <;> tauto
  rw [cond,← ex',← sum_marg_set (restricted M.joint X x) (show Disjoint (R 3) {t} by simp [tb]) x,
    sum_div]
  apply sum_congr rfl
  intro z hz
  rw [marg_congr M.joint {t} (sameOff hz (by simp [tb]))]

theorem inner_avoid (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sj : J.Sub G)
    (ds : DSep J {t} (R 2) (R 3)) (no : t ∉ ancestors J A)
    (cov : A ⊆ scope G (canopy G V y))
    (hx : A ⊆ insert t (R 3) ∨ (Disjoint A V ∧ DSep J A (R 2) (insert t (R 3)))) :
    DSep J A {t} ∅ := by
  have ac := sub_ac hG sj
  have ht : t ∉ A := fun h => no (seed_mem_ancestors _ _ h)
  apply completeSep (by simp [ht]) (by simp) (by simp)
  intro M w
  have d := inner_moment hG hr hv ev sj ds M w A cov hx
  rw [marg_no_source ac M no] at d
  have eq : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint ac]
  rw [union_empty,← d,cond,union_empty,eq,div_one]

variable {K L Z : Finset (Fin n)}

/-- The local Markov property, allowing any nondescendants among the
conditioning variables. -/
theorem local_sep (hG : Acyclic G) (pa : G t ⊆ Z) (pre : t ∉ ancestors G (K ∪ Z)) :
    DSep G {t} K Z := by
  apply sep_coloring (· = t) (by simp)
  · intro k hk eq
    exact pre (seed_mem_ancestors _ _ (mem_union_left _ (eq ▸ hk)))
  intro c hc i hi ni j hj nj
  have u (p) (hp : p ∈ insert c (G c)) (np : p ∉ Z) : p = t ↔ c = t := by
    rcases mem_insert.mp hp with rfl|e
    · rfl
    exact iff_of_false
      (pre_edge hG pre (by simpa [union_assoc] using hc) e)
      (fun ct => np (pa (ct ▸ e)))
  exact (u _ hi ni).trans (u _ hj nj).symm

/-- Inner variables whose values are available to the outcome must
be separated from every direct inner parent of treatment. -/
theorem parents_avoid (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (kk : K ⊆ R 3)
    (cov : K ⊆ scope G (canopy G V y)) (ll : L ⊆ R 3)
    (par : L ⊆ G t) (pre : t ∉ ancestors G K) : DSep G K L ∅ := by
  let J : Graph (Fin n) := fun i => if i = t then L else under G {t} i
  have sj : J.Sub G := by
    intro i; by_cases it : i = t
    · subst i; simpa [J] using par
    · simpa only [J,ite_eq_right it] using sub_under G {t} i
  have tb := (apart hr).2.2.1
  have ta := (apart hr).2.1
  have ac := sub_ac hG sj
  have nt : t ∉ ancestors J (R 2 ∪ R 3) := by
    intro h
    obtain ⟨w,hw,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    have s : ∀ i, t ∉ J i := by
      intro i; unfold J; split
      · exact fun h => tb (ll h)
      · simp [under]
    have m := reach_from_sink s r
    exact (by simp [ta,tb] : t ∉ R 2 ∪ R 3) (m.symm ▸ hw)
  have d := local_sep ac (by simpa [J] using ll : J t ⊆ R 3) nt
  have kt := inner_avoid hG hr hv ev sj d
    (fun h => pre (Context.ancSub sj _ h)) cov (Or.inl (kk.trans (subset_insert _ _)))
  have late : t ∉ ancestors G (K ∪ L) := by
    intro h
    obtain ⟨w,hw,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    rcases mem_union.mp hw with m|m
    · exact pre ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,m,r⟩)
    · exact SetTools.mem_parent_no_reverse hG (par m) r
  have lift (c) (hc : c ∈ ancestors G (K ∪ L)) : J c = G c := by
    have ne := ne_of_mem_of_not_mem hc late
    have no : t ∉ G c := fun p => late (ancestors_parent_closed _ _ hc p)
    simp [J,ne,under,← erase_eq,erase_eq_of_notMem no]
  have at' : t ∈ ancestors J (K ∪ {t}) := seed_mem_ancestors _ _ (by simp)
  have l' (i) (h : i ∈ L) : i ∈ J t := by simp [J,h]
  have sub : ancestors G (K ∪ L) ⊆ ancestors J (K ∪ {t}) := by
    intro c hc
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl =>
      rcases mem_union.mp hv with g|g
      · exact seed_mem_ancestors _ _ (mem_union_left _ g)
      · exact ancestors_parent_closed _ _ at' (l' _ g)
    | @head i j g r ih =>
      have a := (mem_ancestors_iff_reaches G (K ∪ L) j).mpr ⟨_,hv,r⟩
      exact ancestors_parent_closed _ _ (ih a) (by rwa [lift _ a])
  obtain ⟨p,u,v,w⟩ := moral_region J kt
  rw [union_empty] at w
  apply sep_coloring p (fun _ h => u _ h (notMem_empty _))
  · intro i hi f
    exact v t (by simp) (notMem_empty _) (w t at' i (mem_insert_of_mem (l' _ hi))
      (notMem_empty _) t (mem_insert_self _ _) (notMem_empty _) f)
  rw [union_empty]
  intro c hc i hi ni j hj nj
  rw [← lift c hc] at hi hj
  exact ⟨w c (sub hc) i hi ni j hj nj, w c (sub hc) j hj nj i hi ni⟩

theorem necessary_partition (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (split : R 3 = K ∪ L) (pa : L ⊆ G t)
    (out : ∀ i ∈ K, Tip G (insert t (R 2 ∪ R 3)) y i)
    (pre : t ∉ ancestors G K)
    (d : DSep G {t} K (R 2 ∪ L)) (e : DSep G {y} L (insert t (R 2 ∪ K))) :
    Shape32.H n G R := by
  have kk : K ⊆ R 3 := by rw [split]; exact subset_union_left
  have ll : L ⊆ R 3 := by rw [split]; exact subset_union_right
  have sep := parents_avoid hG hr hv rfl kk (fun _ h => tip_scope (out _ h)) ll pa pre
  have dis : Disjoint K L := by
    obtain ⟨_,u,v,_⟩ := moral_region _ sep
    exact disjoint_left.mpr fun i g h => v i h (notMem_empty _) (u i g (notMem_empty _))
  exact Context.necessary_split hG hr hv split dis d e sep

theorem isolate_unused (sep : DSep G {t} (B \ K) (A ∪ K))
    (kb : K ⊆ B) (ai : i ∈ B) (ak : i ∉ K) :
    DSep G {t} {i} (A ∪ (B \ {i})) := by
  have s : {i} ⊆ B \ K := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ai,ak⟩)
  have ss : A ∪ K ⊆ A ∪ (B \ {i}) := union_subset_union Subset.rfl (by
    intro j hj
    exact mem_sdiff.mpr ⟨kb hj,fun e => ak (mem_singleton.mp e ▸ hj)⟩)
  have h : {i} ∪ (A ∪ B \ {i}) = (B \ K) ∪ (A ∪ K) := by
    ext j; simp; grind
  exact ⟨SetTools.sepMoveDir sep.1 (by rw [union_assoc,h,union_assoc]) Subset.rfl s ss,
    SetTools.sepMoveDir sep.2 (by rw [union_comm {i},union_comm (B \ K),union_assoc,h,union_assoc])
      s Subset.rfl ss⟩

theorem pair_sep (hG : Acyclic G) (ty : t ≠ y) (it : i ≠ t) (iy : i ≠ y)
    (iz : i ∉ Z) (tz : t ∉ Z) (yz : y ∉ Z)
    (d : DSep G {t} {i} Z) (e : DSep G {y} {i} (insert t Z)) :
    DSep G {t,y} {i} Z := by
  have eq : ({t,y} : Finset _) = {t} ∪ {y} := by simp
  rw [eq]
  apply completeSep (by simp [it,iy]) (by simp [tz,yz]) (by simp [iz])
  intro M x
  rw [Shape32.chain M.joint _ _ _ _ (positive_margin M _ _),
    Shape32.chain M.joint {t} {y} Z _ (positive_margin M _ _),globalMarkov hG M d]
  rw [union_left_comm, singleton_union t Z, globalMarkov hG M e]

/-- Extra inner variables ignored jointly by both factors may be
removed before applying the partition test. -/
theorem necessary_screens (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (kk : K ⊆ R 3) (ll : L ⊆ R 3)
    (sep : DSep G K L ∅)
    (dt : DSep G {t} (R 3 \ L) (R 2 ∪ L))
    (dy : DSep G {y} (R 3 \ K) (insert t (R 2 ∪ K))) :
    Shape32.H n G R := by
  classical
  induction he : (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases fully : R 3 ⊆ K ∪ L
    · have s := Subset.antisymm fully (union_subset kk ll)
      obtain ⟨_,u,v,_⟩ := moral_region _ sep
      have d : Disjoint K L := disjoint_left.mpr fun j g h =>
        v j h (notMem_empty _) (u j g (notMem_empty _))
      apply Context.necessary_split hG hr hv s d _ _ sep
      · rwa [s,union_sdiff_distrib,sdiff_self,bot_eq_empty,union_empty,sdiff_eq_self_of_disjoint d] at dt
      · rwa [s,union_sdiff_distrib,sdiff_self,bot_eq_empty,empty_union,sdiff_eq_self_of_disjoint d.symm] at dy
    obtain ⟨a,ha,h⟩ := not_subset.mp fully
    obtain ⟨nk,nl⟩ := not_or.mp (mt mem_union.mpr h)
    obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
    have it := ne_of_mem_of_not_mem ha tb
    have iy := ne_of_mem_of_not_mem ha yb
    have t0 := isolate_unused dt ll ha nl
    rw [← insert_union] at dy
    have y0 := isolate_unused dy kk ha nk
    rw [insert_union] at y0
    have dr : (Shape32.D 1).HoldsSets G (isolateRole R 1 a) :=
      (Shape32.dropB_iff G hr a).mpr (Or.inl (pair_sep hG ty it iy
        (by simp [disjoint_right.mp ab ha]) (by simp [ta,tb]) (by simp [ya,yb]) t0 y0))
    apply GraphCond.Pruned.step _ (1 : Fin 2) a ha dr
    let Q := remove R (1 : Fin 2) a
    have q2 : Q 2 = R 2 := by simp [Q,remove]
    have q3 : Q 3 = R 3 \ {a} := by simp [Q,remove]
    have b : Binding Q t y := Shape32.removed hr _ a
    have v : SetFormula.ValidAll G (Shape32.F.bindSets Q) t y := by
      intro card M x
      rw [← Shape32.removal_preserves hG hr 1 a ha dr,hv card M x]
    have kl (U : Finset (Fin n)) (u : U ⊆ R 3) (n : a ∉ U) : U ⊆ Q 3 := by
      rw [q3]
      intro j jh
      exact mem_sdiff.mpr ⟨u jh,fun e => n (mem_singleton.mp e ▸ jh)⟩
    have sub : Q 3 ⊆ R 3 := q3.symm ▸ sdiff_subset
    apply ih (Q 3).card (by rw [q3,← he,← erase_eq]; exact card_erase_lt_of_mem ha)
      b v (kl K kk nk) (kl L ll nl)
    · rw [q2]; exact Laws.sep_subset dt Subset.rfl (sdiff_subset_sdiff sub Subset.rfl)
    · rw [q2,← insert_union]; exact Laws.sep_subset dy Subset.rfl (sdiff_subset_sdiff sub Subset.rfl)
    · rfl

/-- Transport an unconditional separation from a subgraph which
preserves the ancestors of the endpoints. -/
theorem inherit_sep (u : K ∪ L ⊆ U) (keep : ∀ c ∈ ancestors G U, J c = G c)
    (d : DSep J K {t} ∅) (l : L ⊆ ancestors J {t}) : DSep G K L ∅ := by
  have incl := Laws.ancestors_seed_mono G u
  obtain ⟨P,hk,ht,h⟩ := moral_region _ d
  rw [union_empty] at h
  let W := ancestors J (K ∪ {t})
  have nt : ∀ i ∈ ancestors J {t}, i ∈ W ∧ ¬P i := by
    apply back_prop
    · intro i hi
      exact ⟨seed_mem_ancestors _ _ (mem_union_right _ hi),ht _ hi (notMem_empty _)⟩
    intro c hc p e
    exact ⟨ancestors_parent_closed _ _ hc.1 e,fun hp => hc.2
      (h c hc.1 _ (mem_insert_of_mem e) (notMem_empty _) _ (mem_insert_self _ _)
        (notMem_empty _) hp)⟩
  have sub : ∀ i ∈ ancestors G (K ∪ L), i ∈ ancestors G U ∧ i ∈ W := by
    apply back_prop
    · intro i hi
      refine ⟨seed_mem_ancestors _ _ (u hi),?_⟩
      rcases mem_union.mp hi with k|m
      · exact seed_mem_ancestors _ _ (mem_union_left _ k)
      exact (nt _ (l m)).1
    intro c hc p e
    exact ⟨ancestors_parent_closed _ _ hc.1 e,ancestors_parent_closed _ _ hc.2
      (by rwa [keep _ hc.1])⟩
  apply sep_coloring P (fun _ hi => hk _ hi (notMem_empty _)) (fun _ hi => (nt _ (l hi)).2)
  rw [union_empty]
  intro c hc i hi ni j hj nj
  rw [← keep _ (incl hc)] at hi hj
  exact ⟨h c (sub _ hc).2 _ hi ni _ hj nj,h c (sub _ hc).2 _ hj nj _ hi ni⟩

/-- Retain the entire past of the summed variables. Outside that past,
retain only the arrows coming from B and from other outside vertices. -/
def passage (G : Graph (Fin n)) (U B : Finset (Fin n)) : Graph (Fin n) :=
  fun c => if c ∈ ancestors G U then G c else G c \ (ancestors G U \ B)

theorem passage_sub (G : Graph (Fin n)) (U B : Finset (Fin n)) :
    (passage G U B).Sub G := by
  intro i; unfold passage; split
  · exact Subset.rfl
  exact sdiff_subset

theorem passage_sep (pre : t ∉ ancestors G (A ∪ B)) :
    DSep (passage G (A ∪ B) B) {t} A B := by
  apply sep_coloring (· ∉ ancestors G (A ∪ B)) (by simpa using pre)
    (fun _ h g => g (seed_mem_ancestors _ _ (mem_union_left _ h)))
  intro c _ i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (passage G (A ∪ B) B c)) (nk : k ∉ B) :
      k ∉ ancestors G (A ∪ B) ↔ c ∉ ancestors G (A ∪ B) := by
    rcases mem_insert.mp hk with rfl|e
    · rfl
    constructor
    · exact fun p q => p (ancestors_parent_closed _ _ q (passage_sub _ _ _ _ e))
    intro z g
    rw [passage,ite_eq_right z] at e
    exact (mem_sdiff.mp e).2 (mem_sdiff.mpr ⟨g,nk⟩)
  exact (aux _ hi ni).trans (aux _ hj nj).symm

/-- An inner input to the outcome is independent of every inner
input to the treatment with a path through vertices outside the
ancestral set of the summed variables. -/
theorem passage_avoid (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (eu : U = R 2 ∪ R 3)
    (kk : K ⊆ R 3) (cov : K ⊆ scope G (canopy G V y)) (ll : L ⊆ R 3)
    (toT : L ⊆ ancestors (passage G U (R 3)) {t}) (pre : t ∉ ancestors G U) :
    DSep G K L ∅ := by
  subst U
  have u := (union_subset kk ll).trans (subset_union_right (s₁ := R 2))
  have sj := passage_sub G (R 2 ∪ R 3) (R 3)
  refine inherit_sep u (fun c hc => by simp [passage,hc]) ?_ toT
  exact inner_avoid hG hr hv ev sj (passage_sep pre)
    (fun h => pre (Laws.ancestors_seed_mono G (kk.trans subset_union_right)
      (Context.ancSub sj _ h))) cov (Or.inl (kk.trans (subset_insert _ _)))

def Clear (G : Graph (Fin n)) (U : Finset (Fin n)) (x : Fin n) : Prop :=
  Disjoint (canopy G U x) (ancestors G U)

theorem clear_pre (c : Clear G U t) : t ∉ ancestors G U :=
  disjoint_left.mp c (seed_mem_ancestors _ _ (mem_singleton_self _))

theorem clear_passage (c : Clear G U t) :
    B ∩ scope G (canopy G U t) ⊆ ancestors (passage G U B) {t} := by
  have within : ∀ i ∈ canopy G U t,
      i ∈ canopy G U t ∧ i ∈ ancestors (passage G U B) {t} := by
    apply back_prop
    · exact fun _ h => ⟨seed_mem_ancestors _ _ h,seed_mem_ancestors _ _ h⟩
    intro i hi j e
    have top : j ∈ canopy G U t := ancestors_parent_closed _ _ hi.1 e
    refine ⟨top,ancestors_parent_closed _ _ hi.2 ?_⟩
    rw [passage,ite_eq_right (disjoint_left.mp c hi.1)]
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,fun h => disjoint_left.mp c top (mem_sdiff.mp h).1⟩
  intro i hi
  obtain ⟨bi,si⟩ := mem_inter.mp hi
  obtain ⟨j,hj,e⟩ := in_scope.mp si
  rcases mem_insert.mp e with rfl|g
  · exact (within _ hj).2
  apply ancestors_parent_closed _ _ (within _ hj).2
  rw [passage,ite_eq_right (disjoint_left.mp c hj)]
  exact mem_sdiff.mpr ⟨g,fun h => (mem_sdiff.mp h).2 bi⟩

/-- A subset of the inner variables suffices if it contains every
inner member of a family in the relevant part of the ancestral graph. -/
theorem screen_zone (e : U = A ∪ B) (nt : t ∉ U) (lk : L ⊆ B)
    (cover : ∀ c, Zone G U t c → ∀ b ∈ B, b ∈ insert c (G c) → b ∈ L) :
    DSep G {t} (B \ L) (A ∪ L) := by
  apply sep_coloring (fun i => Zone G U t i ∧ i ∉ U)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)),nt⟩
  · intro i hi h
    exact h.2 (by rw [e]; exact mem_union_right _ (mem_sdiff.mp hi).1)
  have total : ({t} : Finset _) ∪ (B \ L) ∪ (A ∪ L) = insert t U := by
    ext i; have : i ∈ L → i ∈ B := fun h => lk h
    simp only [e,mem_union,mem_singleton,mem_sdiff,mem_insert]; tauto
  rw [total]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A ∪ L) :
      (Zone G U t k ∧ k ∉ U) ↔ Zone G U t c := by
    have f (z : Zone G U t c) : k ∉ U := by
      rw [e]; intro uk
      exact nk (mem_union.mpr ((mem_union.mp uk).imp_right (fun b => cover c z k b hk)))
    rcases mem_insert.mp hk with rfl|g
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => (zone_edge hc g z.2).mp z.1,
      fun z => ⟨(zone_edge hc g (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

def Unshared (G : Graph (Fin n)) (U B : Finset (Fin n)) (x : Fin n) : Prop :=
  ∀ h ∈ canopy G U x, h ∈ ancestors G U → Disjoint (scope G (band G U h)) B

theorem unshared_screen (e : U = A ∪ B) (nt : t ∉ U) (u : Unshared G U B t) :
    DSep G {t} (B \ (B ∩ scope G (canopy G U t)))
      (A ∪ (B ∩ scope G (canopy G U t))) := by
  apply screen_zone e nt inter_subset_left
  intro c z b hb edge
  rcases z with top|⟨h,ht,hh,hc⟩
  · exact mem_inter.mpr ⟨hb,in_scope.mpr ⟨_,top,edge⟩⟩
  exact False.elim (disjoint_right.mp (u _ ht hh) hb (in_scope.mpr ⟨_,hc,edge⟩))

theorem unshared_passage (u : Unshared G U B t) :
    B ∩ scope G (canopy G U t) ⊆ ancestors (passage G U B) {t} := by
  have within : ∀ i ∈ canopy G U t,
      i ∉ ancestors G U → i ∈ ancestors (passage G U B) {t} := by
    apply back_prop
    · exact fun _ h _ => seed_mem_ancestors _ _ h
    intro i hi j e nj
    have ni : i ∉ ancestors G U := fun m => nj (ancestors_parent_closed _ _ m (mem_sdiff.mp e).1)
    refine ancestors_parent_closed _ _ (hi ni) ?_
    rw [passage,ite_eq_right ni]
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,fun h => nj (mem_sdiff.mp h).1⟩
  intro i hi
  obtain ⟨bi,si⟩ := mem_inter.mp hi
  obtain ⟨j,hj,e⟩ := in_scope.mp si
  have nj : j ∉ ancestors G U := fun m => disjoint_right.mp (u _ hj m) bi
    (in_scope.mpr ⟨_,in_band.mpr clan_self,e⟩)
  rcases mem_insert.mp e with rfl|g
  · exact within _ hj nj
  apply ancestors_parent_closed _ _ (within _ hj nj)
  rw [passage,ite_eq_right nj]
  exact mem_sdiff.mpr ⟨g,fun h => (mem_sdiff.mp h).2 bi⟩

theorem necessary_passage (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (eu : U = R 2 ∪ R 3)
    (pre : t ∉ ancestors G U)
    (dt : DSep G {t} (R 3 \ (R 3 ∩ ancestors (passage G U (R 3)) {t}))
      (R 2 ∪ (R 3 ∩ ancestors (passage G U (R 3)) {t})))
    (dy : DSep G {y} (R 3 \ (R 3 ∩ scope G (canopy G V y)))
      (insert t (R 2 ∪ (R 3 ∩ scope G (canopy G V y))))) : Shape32.H n G R :=
  necessary_screens hG hr hv inter_subset_left inter_subset_left
    (passage_avoid hG hr hv ev eu inter_subset_left inter_subset_right
      inter_subset_left inter_subset_right pre) dt dy

/-- No restriction on the size or the internal arrows of either
summed set. Outcome-side components may contain outer variables and
arbitrary other vertices. -/
theorem necessary_zones (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (eu : U = R 2 ∪ R 3)
    (pre : t ∉ ancestors G U) (ut : Unshared G U (R 3) t)
    (uy : ∀ h ∈ canopy G V y, h ∈ ancestors G V → Disjoint (band G V h) (R 3)) :
    Shape32.H n G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have n : Unshared G V (R 3) y := by
    intro h ht hh
    rcases component_test hG hr hv ev hh ht with d|⟨a,ha,g,_⟩
    · exact d.mono_right (subset_insert _ _)
    exact False.elim (disjoint_right.mp (uy _ ht hh) ha g)
  have dt := unshared_screen eu (by simp [eu,ta,tb]) ut
  have dy := unshared_screen (A := insert t (R 2)) (by rw [ev,insert_union])
    (by simp [ev,ty.symm,ya,yb]) n
  rw [insert_union] at dy
  exact necessary_screens hG hr hv inter_subset_left inter_subset_left
    (passage_avoid hG hr hv ev eu inter_subset_left inter_subset_right
      inter_subset_left (unshared_passage ut) pre) dt dy

theorem necessary_clear (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ct : Clear G (R 2 ∪ R 3) t) (cy : Clear G (insert t (R 2 ∪ R 3)) y) :
    Shape32.H n G R :=
  necessary_zones hG hr hv rfl rfl (clear_pre ct)
    (fun _ x z => False.elim (disjoint_left.mp ct x z))
    (fun _ x z => False.elim (disjoint_left.mp cy x z))

theorem clear_local (pa : G t ⊆ U) (pre : t ∉ ancestors G U) : Clear G U t := by
  have f : ∀ i ∈ canopy G U t, i = t := by
    apply back_prop
    · simp
    intro c hc i hi
    subst c
    exact False.elim ((mem_sdiff.mp hi).2 (pa (mem_sdiff.mp hi).1))
  exact disjoint_left.mpr fun i hi g => pre ((f _ hi) ▸ g)

theorem necessary_local (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (pt : G t ⊆ R 2 ∪ R 3) (py : G y ⊆ insert t (R 2 ∪ R 3))
    (nt : t ∉ ancestors G (R 2 ∪ R 3)) (ny : y ∉ ancestors G (insert t (R 2 ∪ R 3))) :
    Shape32.H n G R :=
  necessary_clear hG hr hv (clear_local pt nt) (clear_local py ny)

theorem first_path (hG : Acyclic G) (_av : a ∈ V)
    (_nh : h ∉ V) (p : Reach (under G V) h a) :
    ∃ J : Graph (Fin n), J.Sub G ∧ Reach J h a ∧
      (∀ j, Reach G a j → Reach J a j) ∧
      ∀ X Z, X ⊆ V → a ∉ X → a ∈ Z → DSep J {h} X Z := by
  classical
  let L := ancestors (under G V) {a}
  let J : Graph (Fin n) := fun i =>
    if i ∈ L then under G V i else G i \ (L \ {a})
  have sub : J.Sub G := by
    intro i j e
    unfold J at e; split at e
    · exact (mem_sdiff.mp e).1
    exact (mem_sdiff.mp e).1
  have la : a ∈ L := seed_mem_ancestors _ _ (mem_singleton_self _)
  have only (i) (il : i ∈ L) (iv : i ∈ V) : i = a :=
    reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) ((mem_ancestors_singleton_iff _ _ _).mp il)
  refine ⟨J,sub,?_,?_,?_⟩
  · clear _nh; induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | head e q ih =>
      exact ih.head (by simpa only [J,L,ite_eq_left ((mem_ancestors_singleton_iff _ _ _).mpr q)] using e)
  · obtain ⟨r,rank⟩ := id hG
    intro j q
    have le (i) (hi : i ∈ L) : r i ≤ r a :=
      reach_rank rank (reach_mono (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp hi))
    induction q with
    | refl => exact .refl
    | @tail i j q e ih =>
      have gi := q
      have ni : i ∉ L \ {a} := by
        intro hi
        exact (not_lt_of_ge (le i (mem_sdiff.mp hi).1))
          (reach_rank_strict rank gi (by simpa [eq_comm] using (mem_sdiff.mp hi).2))
      have nj : j ∉ L := fun hi => (not_lt_of_ge (le _ hi))
        ((reach_rank rank gi).trans_lt (rank _ _ e))
      exact ih.tail (by rw [show J j = _ from ite_eq_right nj]; exact mem_sdiff.mpr ⟨e,ni⟩)
  intro X Z xv ax az
  apply sep_coloring (· ∈ L)
  · simpa [L,mem_ancestors_singleton_iff] using p
  · exact fun i hi il => ax (only i il (xv hi) ▸ hi)
  intro c _ i hi ni j hj nj
  have edge (i) (hi : i ∈ insert c (J c)) (ni : i ∉ Z) : i ∈ L ↔ c ∈ L := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    unfold J at e; split at e
    next hc => exact iff_of_true (ancestors_parent_closed _ _ hc e) hc
    next hc => exact iff_of_false (fun h => (mem_sdiff.mp e).2
      (mem_sdiff.mpr ⟨h,by simp [ne_of_mem_of_not_mem az ni |>.symm]⟩)) hc
  exact (edge i hi ni).trans (edge j hj nj).symm

theorem inner_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (bt : Tip G V y i) (bi : i ∈ R 3)
    (sj : J.Sub G) (ds : DSep J {t} (R 3) (R 2)) :
    ¬ Reach J t i := by
  intro p
  let L := bar J {t}
  have s : L.Sub J := by intro j; unfold L bar; split; exact empty_subset _; exact Subset.rfl
  have l : L.Sub G := fun _ _ h => sj _ (s _ h)
  obtain ⟨r,rank⟩ := id (sub_ac hG sj)
  have p' : Reach L t i := by
    clear bt bi
    induction p with
    | refl => exact .refl
    | @tail v w q e ih =>
      have ne : w ≠ t := ne_of_apply_ne r ((reach_rank rank q).trans_lt (rank _ _ e)).ne'
      exact ih.tail (by simpa [L,bar,ne] using e)

  have nt : t ∉ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  apply clash (sub_ac hG l) _ (ne_of_mem_of_not_mem bi nt) p' (Relation.ReflTransGen.refl)
  intro M x
  have norm : marg M.joint ∅ x = 1 := by
    rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint (sub_ac hG l)]
  have obs : marg (M.doJoint {t} x) {i} x = marg M.joint {i} x := by
    have v := top_moment hG hr hv ev l (Context.sepSub s ds) M x ∅ {i}
      (by simpa using tip_scope bt) (Or.inl (empty_subset _)) (Or.inl (empty_subset _))
      (Or.inl (singleton_subset_iff.mpr bi))
    simpa [norm] using v
  have fac (w : State n) :
      (if ∀ k ∈ ({i} ∪ {t} : Finset _), w k = x k then M.joint w else 0) =
      (if ∀ k ∈ ({i} : Finset _), w k = x k then M.doJoint {t} x w else 0) * M.cpt t x (x t) := by
    have e := M.local_ t w x (by simp [L,bar])
    by_cases h : w t = x t
    · simp only [Model.doJoint,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),
        forall_mem_union,mem_singleton,forall_eq,h,e,ite_true,and_true]
      split <;> simp [mul_comm]
    simp [Model.doJoint,h]
  have ft : marg M.joint {t} x = M.cpt t x (x t) := by
    have eq (w : State n) : (if ∀ j ∈ ({t} : Finset _), w j = x j then M.joint w else 0) =
        M.doJoint {t} x w * M.cpt t x (x t) := by
      by_cases e : w t = x t
      · have et := M.local_ t w x (by simp [L,bar])
        simp [Model.doJoint,e,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),et,mul_comm]
      simp [Model.doJoint,e]
    rw [marg,sum_filter]
    simp only [mem_singleton,forall_eq] at eq ⊢
    simp only [eq,← sum_mul,M.sum_doJoint (sub_ac hG l),one_mul]
  rw [ft,← obs]
  simp only [marg,sum_filter,sum_mul]
  exact sum_congr rfl fun w _ => fac w



theorem terminal_tip (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (red : Shape32.Reduced G t y (R 2) (R 3))
    (ev : V = insert t (R 2 ∪ R 3)) (uy : ∀ h ∈ canopy G V y, h ∈ ancestors G V → Disjoint (band G V h) (R 3))
    (ha : a ∈ V) (ne : a ≠ t)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c)
    (sepT : DSep G {t} {a} ((R 2 ∪ R 3) \ {a})) : Tip G V y a := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have no : ¬ DSep G {y} {a} (V \ {a}) := by
    have av : a ∈ R 2 ∪ R 3 := (mem_insert.mp (ev ▸ ha)).resolve_left ne
    have d : DSep G {t} {a} ((R 2 ∪ R 3) \ {a}) := by
      exact sepT
    have bad : ¬ DSep G {t,y} {a} ((R 2 ∪ R 3) \ {a}) := by
      rcases mem_union.mp av with aa|bb
      · have e : (R 2 ∪ R 3) \ {a} = R 2 \ {a} ∪ R 3 := by
          have := disjoint_left.mp ab aa
          ext i; simp; grind
        rw [e]; exact (red.1 _ aa).1
      have e : (R 2 ∪ R 3) \ {a} = R 2 ∪ R 3 \ {a} := by
        have := disjoint_right.mp ab bb
        ext i; simp; grind
      rw [e]; exact (red.2 _ bb).1
    have eq : V \ {a} = insert t ((R 2 ∪ R 3) \ {a}) := by
      rw [ev]; ext i; simp; grind
    rw [eq]
    exact fun h => bad (pair_sep hG ty ne (ne_of_mem_of_not_mem ha ny)
      (by simp) (by simp [ta,tb]) (by simp [ya,yb]) d h)
  obtain ⟨c,hc,ac⟩ := zone_cover ny ha no
  rcases hc with hc|⟨h,ht,hh,bc⟩
  · exact ⟨ha,c,hc,(mem_insert.mp ac).resolve_left (ne_of_mem_of_not_mem ha (hidden_top ny hc))⟩
  have eq := (mem_insert.mp ac).resolve_right (sink c (clan_sub hh (in_band.mp bc)))
  subst c
  have scope_pure := (component_test hG hr hv ev hh ht).resolve_right (by
      rintro ⟨v,vb,vc,_⟩; exact disjoint_right.mp (uy _ ht hh) vb vc)
  have b : a ∈ R 2 := by
    rw [ev] at ha
    exact (mem_union.mp ((mem_insert.mp ha).resolve_left ne)).resolve_right
      (fun m => disjoint_right.mp (uy _ ht hh) m bc)
  have d := sink_block hh bc ha sink (show insert t (R 3) ⊆ V by
    rw [ev]; exact insert_subset_insert _ subset_union_right) scope_pure
  have e : V \ insert a (insert t (R 3)) = R 2 \ {a} := by
    rw [ev]
    ext i; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
    have h : i ∈ R 2 → i ∉ R 3 := fun q => disjoint_left.mp ab q
    grind
  rw [e] at d
  exact False.elim ((red.1 a b).2 d.symm)

/-- A directed treatment path to any outcome input cannot have an
outer variable as the first summed vertex. -/
theorem no_outer_first (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (aa : a ∈ R 2)
    (p : Reach (under G (R 2 ∪ R 3)) t a)
    (ii : i ∈ R 2 ∪ R 3) (tip : Tip G V y i) : ¬ Reach G a i := by
  intro r
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  rcases mem_union.mp ii with ia|ib
  · exact tip_pre hG hr hv ev tip ia ((reach_mono (sub_under _ _) p).trans r)
  obtain ⟨J,s,q,u,d⟩ := first_path hG (mem_union_left _ aa) (by simp [ta,tb]) p
  exact inner_pre hG hr hv ev tip ib s
    (d _ _ subset_union_right (disjoint_left.mp ab aa) aa) (q.trans (u _ r))

theorem first_in_set (p : Reach G t i) (hi : i ∈ U) :
    ∃ a ∈ U, Reach (under G U) t a ∧ Reach G a i := by
  have v : Reach (under G U) t i ∨ ∃ a ∈ U, Reach (under G U) t a ∧ Reach G a i := by
    clear hi
    induction p with
    | refl => exact Or.inl .refl
    | @tail i j p e ih =>
      rcases ih with p|⟨a,ha,q,r⟩
      · by_cases h : i ∈ U
        · exact Or.inr ⟨i,h,p,.single e⟩
        exact Or.inl (p.tail (mem_sdiff.mpr ⟨e,h⟩))
      exact Or.inr ⟨a,ha,q,r.tail e⟩
  exact v.elim (fun r => ⟨i,hi,r,.refl⟩) id

theorem pre_candidates (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (eu : U = R 2 ∪ R 3)
    (kk : K ⊆ R 3) (cov : K ⊆ scope G (canopy G V y))
    (no : ∀ b ∈ R 3, Reach (under G U) t b → b ∉ ancestors G K) :
    t ∉ ancestors G K := by
  intro e
  obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp e
  have iv : i ∈ V := by simp [ev,kk hi]
  have ui : i ∈ U := by simp [eu,kk hi]
  obtain ⟨a,ha,q,r⟩ := first_in_set p ui
  obtain ⟨c,hc,g⟩ := in_scope.mp (cov hi)
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have tip : Tip G V y i := ⟨iv,c,hc,(mem_insert.mp g).resolve_left
    (ne_of_mem_of_not_mem iv (hidden_top ny hc))⟩
  rcases mem_union.mp (eu ▸ ha) with aa|bb
  · exact no_outer_first hG hr hv ev aa (eu ▸ q) (eu ▸ ui) tip r
  exact no _ bb q ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hi,r⟩)

/-- To separate two sets that precede treatment, outgoing treatment
arrows can be dropped even when other members of the binding are later. -/
theorem prior_keep (pre : t ∉ ancestors G K) :
    ∀ c ∈ ancestors G K, c ∈ ancestors (under G {t}) K ∧ under G {t} c = G c := by
  have fix (i) (hi : i ∈ ancestors G K) : under G {t} i = G i := by
    have no : t ∉ G i := fun g => pre (ancestors_parent_closed _ _ hi g)
    simp [under,← erase_eq,erase_eq_of_notMem no]
  have p : ∀ c ∈ ancestors G K, c ∈ ancestors G K ∧ c ∈ ancestors (under G {t}) K := by
    apply back_prop
    · exact fun _ h => ⟨seed_mem_ancestors _ _ h,seed_mem_ancestors _ _ h⟩
    intro c hc i e
    exact ⟨ancestors_parent_closed _ _ hc.1 e,ancestors_parent_closed _ _ hc.2
      (by rwa [fix c hc.1])⟩
  exact fun c h => ⟨(p c h).2,fix c h⟩

def upstream (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) :=
  ancestors (passage (under G {t}) (A ∪ B) B) {t}

theorem upstream_avoid (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (kk : K ⊆ R 3) (cov : K ⊆ scope G (canopy G V y)) (ll : L ⊆ R 3)
    (toT : L ⊆ upstream G t (R 2) (R 3)) (pre : t ∉ ancestors G K) :
    DSep G K L ∅ := by
  let U := R 2 ∪ R 3
  let J := passage (under G {t}) U (R 3)
  have sk := sub_under G {t}
  have sj : J.Sub (under G {t}) := passage_sub _ _ _
  have sub : J.Sub G := fun c => (sj c).trans (sk c)
  have tu : t ∉ U := by simp [U,(apart hr).2.1,(apart hr).2.2.1]
  have nt : t ∉ ancestors (under G {t}) U := by
    intro h
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact tu ((reach_from_sink (fun i => by simp [under]) p).symm ▸ hv)
  have pre' : t ∉ ancestors G (K ∪ L) := by
    intro h
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    rcases mem_union.mp hi with z|z
    · exact pre ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,z,p⟩)
    have r : Reach G i t := reach_mono sub ((mem_ancestors_singleton_iff _ _ _).mp (toT z))
    obtain ⟨f,hf⟩ := id hG
    have ne := ne_of_mem_of_not_mem (ll z) (apart hr).2.2.1
    exact (reach_rank_strict hf r ne).not_ge (reach_rank hf p)
  have d := inner_avoid hG hr hv ev sub (passage_sep nt)
    (fun h => pre (Context.ancSub sub _ h)) cov (Or.inl (kk.trans (subset_insert _ _)))
  refine inherit_sep (U := K ∪ L) Subset.rfl ?_ d toT
  intro c hc
  have f := prior_keep pre' c hc
  have a : c ∈ ancestors (under G {t}) U :=
    Laws.ancestors_seed_mono _ ((union_subset kk ll).trans subset_union_right) f.1
  rw [show J c = under G {t} c by simp [J,passage,a],f.2]

theorem necessary_upstream (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (kk : K ⊆ R 3) (cov : K ⊆ scope G (canopy G V y)) (ll : L ⊆ R 3)
    (toT : L ⊆ upstream G t (R 2) (R 3))
    (no : ∀ b ∈ R 3, Reach (under G (R 2 ∪ R 3)) t b → b ∉ ancestors G K)
    (dt : DSep G {t} (R 3 \ L) (R 2 ∪ L))
    (dy : DSep G {y} (R 3 \ K) (insert t (R 2 ∪ K))) : Shape32.H n G R :=
  necessary_screens hG hr hv kk ll (upstream_avoid hG hr hv ev kk cov ll toT
    (pre_candidates hG hr hv ev rfl kk cov no)) dt dy

/-- No input to the outcome outside A and treatment may have a common
source with treatment after isolating A and cutting the outgoing
treatment arrows. -/
theorem deleted_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (hp : i ∈ scope G (canopy G V y))
    (ia : i ∉ R 2) (it : i ≠ t) :
    DSep (under (eraseNodes G (R 2)) {t}) {i} {t} ∅ := by
  let J := under (eraseNodes G (R 2)) {t}
  have s : J.Sub G := fun j => (sub_under _ _ j).trans (eraseNodes_sub _ _ j)
  have d (X Z : Finset (Fin n)) (dis : Disjoint (R 2) (X ∪ Z)) :
      DSep J X (R 2) Z := by
    have f : DSep J (R 2) (X ∪ Z) ∅ := sep_isolated_set
      (by intro c hc; simp [J,under,eraseNodes,bar,hc])
      (fun _ _ e k => (mem_sdiff.mp (mem_sdiff.mp k).1).2 e) dis
    simpa using (Context.weak_union f).symm
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have sink : ∀ j, t ∉ J j := by intro j; simp [J,under]
  have nt : t ∉ ancestors J {i} := fun e =>
    it (reach_from_sink sink ((mem_ancestors_singleton_iff _ _ _).mp e)).symm
  refine inner_avoid hG hr hv ev s (d _ _ (by simp [ta,ab])) nt
    (singleton_subset_iff.mpr hp) ?_
  by_cases bi : i ∈ R 3
  · exact Or.inl (by simp [bi])
  exact Or.inr ⟨by simp [ev,it,ia,bi],d _ _ (by simp [ta,ia,ab])⟩

theorem hidden_not_up (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (hp : i ∈ scope G (canopy G V y))
    (ia : i ∉ R 2) (it : i ≠ t) : ¬ Reach (under G (R 2)) i t := by
  intro r
  let J := under (eraseNodes G (R 2)) {t}
  have ta := (apart hr).2.1
  obtain ⟨f,hf⟩ := id hG
  have p : Reach J i t := by
    have aux (j) (q : Reach (under G (R 2)) i j) (nj : j ∉ R 2)
        (jt : Reach G j t) : Reach J i j := by
      induction q with
      | refl => exact .refl
      | @tail k j q e ih =>
        have g := (mem_sdiff.mp e).1
        have ne : k ≠ t := ne_of_apply_ne f ((hf _ _ g).trans_le (reach_rank hf jt)).ne
        exact (ih (mem_sdiff.mp e).2 (jt.head g)).tail
          (by simp [J,under,eraseNodes,bar,nj,ne,g,(mem_sdiff.mp e).2])
    exact aux _ r ta .refl
  obtain ⟨P,l,u,h⟩ := moral_region _ (deleted_sep hG hr hv ev hp ia it)
  let W := {i} ∪ {t} ∪ (∅ : Finset (Fin n))
  have a : ∀ k ∈ ancestors J {t}, k ∈ ancestors J W ∧ ¬ P k := by
    apply back_prop
    · intro k hk; exact ⟨seed_mem_ancestors _ _ (by simp [W,mem_singleton.mp hk]),
        u _ hk (notMem_empty _)⟩
    intro c hc k e
    exact ⟨ancestors_parent_closed _ _ hc.1 e,fun z => hc.2
      (h _ hc.1 _ (mem_insert_of_mem e) (notMem_empty _) _ (mem_insert_self _ _)
        (notMem_empty _) z)⟩
  exact (a i ((mem_ancestors_singleton_iff _ _ _).mpr p)).2 (l _ (mem_singleton_self _) (notMem_empty _))

/-- A path with no outgoing edges from V stays inside a single
component whenever its last vertex belongs to V. -/
theorem band_path (p : Reach (under G V) i j) (jv : j ∈ V)
    (hi : i ∈ band G V h) : j ∈ band G V h := by
  have f (k) (q : Reach (under G V) i k) (r : Reach (under G V) k j) :
      k ∈ band G V h := by
    induction q with
    | refl => exact hi
    | @tail a b q e ih =>
      have m := (mem_ancestors_iff_reaches G V b).mpr ⟨_,jv,reach_mono (sub_under _ _) r⟩
      exact in_band.mpr ((clan_edge m (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp
        (in_band.mp (ih (r.head e))))
  exact f j p .refl

theorem cut_path (p : Reach (under G V) i j) (s : Z ⊆ V) (nz : j ∉ Z) :
    Reach (under (bar G Z) V) i j := by
  induction p with
  | refl => exact .refl
  | @tail i j _ e ih =>
    exact (ih (fun h => (mem_sdiff.mp e).2 (s h))).tail
      (by simpa [under,bar,nz] using (show i ∈ under G V j from e))

theorem cut_ancestor (p : Reach (under G V) i j) (s : Z ⊆ V)
    (nz : j ∉ Z) (jv : j ∈ V) : i ∈ ancestors (bar G Z) V :=
  (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,jv,reach_mono (sub_under _ _) (cut_path p s nz)⟩

theorem cut_top (hy : y ∉ V) (ht : h ∈ canopy G V y) (s : Z ⊆ V) :
    h ∈ canopy (bar G Z) V y :=
  (mem_ancestors_singleton_iff _ _ _).mpr
    (cut_path ((mem_ancestors_singleton_iff _ _ _).mp ht) s (fun h => hy (s h)))

theorem root_outside (root : G i = ∅) (iv : i ∈ V) (nh : h ∉ V) : i ∉ band G V h := by
  intro m
  apply (in_band.mp m (· ≠ i) (ne_of_mem_of_not_mem iv nh).symm _ rfl)
  intro c _ p e nv
  exact iff_of_true (ne_of_mem_of_not_mem iv nv).symm
    (by rintro rfl; exact notMem_empty _ (root ▸ e))

/-- Intersect two components computed with different sets of arrows
cut. When neither component touches the vertices cut in the other
graph, their intersection is closed under the original links. -/
theorem intersect_bands (xz : Disjoint K L) (vk : K ⊆ V) (vl : L ⊆ V)
    (d : Disjoint (band (bar G K) V h) L)
    (e : Disjoint (band (bar G L) V h) K) :
    band G V h ⊆ band (bar G K) V h ∩ band (bar G L) V h := by
  intro j hj
  refine in_band.mp hj _ (mem_inter.mpr ⟨in_band.mpr clan_self,in_band.mpr clan_self⟩) ?_
  intro c hc i g nv
  constructor
  · intro hi
    obtain ⟨a,b⟩ := mem_inter.mp hi
    rw [← cut_anc] at hc
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have p : Reach (under G V) i v := r.head (mem_sdiff.mpr ⟨g,nv⟩)
    have nk : v ∉ K := fun f => disjoint_right.mp e f
      (band_path (cut_path p vl (disjoint_left.mp xz f)) hv b)
    have nl : v ∉ L := fun f => disjoint_right.mp d f
      (band_path (cut_path p vk (disjoint_right.mp xz f)) hv a)
    have nc : c ∉ K ∪ L := by
      intro h
      have cv : c ∈ V := union_subset vk vl h
      have eq := reach_from_sink (fun _ z => (mem_sdiff.mp z).2 cv) r
      exact (by simp [nk,nl] : v ∉ K ∪ L) (eq ▸ h)
    have ck : c ∉ K := fun q => nc (mem_union_left _ q)
    have cl : c ∉ L := fun q => nc (mem_union_right _ q)
    exact mem_inter.mpr ⟨in_band.mpr ((clan_edge (cut_ancestor r vk nk hv)
      (by simpa [bar,ck] using g : i ∈ bar G K c) nv).mp (in_band.mp a)),
      in_band.mpr ((clan_edge (cut_ancestor r vl nl hv)
      (by simpa [bar,cl] using g : i ∈ bar G L c) nv).mp (in_band.mp b))⟩
  intro m
  obtain ⟨a,b⟩ := mem_inter.mp m
  have ck := disjoint_left.mp e b
  have cl := disjoint_left.mp d a
  rw [← cut_anc] at hc
  obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have nk : v ∉ K := fun f => disjoint_right.mp e f
    (band_path (cut_path r vl (disjoint_left.mp xz f)) hv b)
  have nl : v ∉ L := fun f => disjoint_right.mp d f
    (band_path (cut_path r vk (disjoint_right.mp xz f)) hv a)
  exact mem_inter.mpr ⟨in_band.mpr ((clan_edge (cut_ancestor r vk nk hv)
    (by simpa [bar,ck] using g : i ∈ bar G K c) nv).mpr (in_band.mp a)),
    in_band.mpr ((clan_edge (cut_ancestor r vl nl hv)
    (by simpa [bar,cl] using g : i ∈ bar G L c) nv).mpr (in_band.mp b))⟩

/-- A component reaching the outer role before any other bound
variable has no inner variable and cannot involve treatment, even as
an external parent. -/
theorem outer_component (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (ht : h ∈ canopy G V y)
    (aa : a ∈ R 2) (r : Reach (under G V) h a) :
    Disjoint (scope G (band G V h)) (insert t (R 3)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have av : a ∈ V := by simp [ev,aa]
  have vt : ({t} : Finset _) ⊆ V := by simp [ev]
  have vb : R 3 ⊆ V := by rw [ev]; exact subset_union_right.trans (subset_insert _ _)
  have at' : a ∉ ({t} : Finset _) := by simp [ne_of_mem_of_not_mem aa ta]
  have b (Z : Finset (Fin n)) (z : Z ⊆ V) (na : a ∉ Z) :=
    component_test (sub_ac hG (Context.cutSub G Z)) hr
      (fun card => (hv card).anti (Context.cutSub G Z)) ev (cut_ancestor r z na av)
      (cut_top ny ht z)
  have d : Disjoint (band (bar G {t}) V h) (R 3) := by
    rcases b {t} vt at' with dd|⟨i,_,_,_,g⟩
    · exact dd.mono self_scope (subset_insert _ _)
    have ne : t ∉ band (bar G {t}) V h :=
      root_outside (by simp [bar]) (by simp [ev]) (hidden_top ny ht)
    have m := band_path (cut_path r vt at') av (in_band.mpr (clan_self (h := h)))
    exact False.elim (disjoint_right.mp (g ne) aa (self_scope m))
  have e : Disjoint (band (bar G (R 3)) V h) {t} := by
    rcases b _ vb (disjoint_left.mp ab aa) with dd|⟨i,ib,im,_⟩
    · exact dd.mono self_scope (by simp)
    exact False.elim (root_outside (by simp [bar,ib] : bar G (R 3) i = ∅)
      (vb ib) (hidden_top ny ht) im)
  have sub := intersect_bands (by simp [tb]) vt vb d e
  have ah : h ∈ ancestors G V := by
    rw [← cut_anc]; exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,av,r⟩
  apply (component_test hG hr hv ev ah ht).resolve_right
  rintro ⟨i,ib,im,_⟩
  exact disjoint_right.mp d ib (mem_inter.mp (sub im)).1

theorem component_cases (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (ht : h ∈ canopy G V y)
    (hh : h ∈ ancestors G V) :
    Disjoint (scope G (band G V h)) (insert t (R 3)) ∨
      ∃ b ∈ R 3, Reach (under G V) h b ∧ ¬ Reach (under G (R 2)) b t := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have nh := hidden_top ny ht
  have up : ¬ Reach (under G (R 2)) h t := hidden_not_up hG hr hv ev (self_scope ht)
    (fun m => nh (by simp [ev,m])) (by rintro rfl; exact nh (by simp [ev]))
  have s : (under G V).Sub (under G (R 2)) := by
    intro c i p
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp p).1, fun m => (mem_sdiff.mp p).2 (by simp [ev,m])⟩
  rw [← cut_anc] at hh
  obtain ⟨v,hv',r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
  rw [ev] at hv'
  rcases mem_insert.mp hv' with rfl|m
  · exact False.elim (up (reach_mono s r))
  rcases mem_union.mp m with a|b
  · exact Or.inl (outer_component hG hr hv ev ht a r)
  exact Or.inr ⟨_,b,r,fun q => up ((reach_mono s r).trans q)⟩

/-- If Y depends on the inner role at all after conditioning on
treatment and the outer role, an inner variable fails to reach
treatment without going through the outer role. -/
theorem downstream_witness (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (d : ¬ DSep G {y} (R 3) (insert t (R 2))) :
    ∃ b ∈ R 3, (¬ Reach (under G (R 2)) b t) ∧
      (Tip G V y b ∨ ∃ h ∈ canopy G V y, Reach (under G V) h b) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  by_contra none
  apply d
  have u : V = insert t (R 2) ∪ R 3 := by rw [ev,insert_union]
  have z : DSep G {y} (R 3 \ ∅) (insert t (R 2) ∪ ∅) := by
    apply screen_zone u ny (empty_subset _)
    intro c hc i hi e
    rcases hc with g|⟨h,ht,ah,m⟩
    · have iv : i ∈ V := by simp [ev,hi]
      have tip : Tip G V y i :=
        ⟨iv,c,g,(mem_insert.mp e).resolve_left (ne_of_mem_of_not_mem iv (hidden_top ny g))⟩
      have n := hidden_not_up hG hr hv ev (tip_scope tip) (disjoint_right.mp ab hi)
        (ne_of_mem_of_not_mem hi tb)
      exact False.elim (none ⟨i,hi,n,Or.inl tip⟩)
    rcases component_cases hG hr hv ev ht ah with dx|⟨b,bm,r,f⟩
    · exact False.elim (disjoint_left.mp dx (in_scope.mpr ⟨_,m,e⟩) (mem_insert_of_mem hi))
    exact False.elim (none ⟨_,bm,f,Or.inr ⟨h,ht,r⟩⟩)
  simpa using z

theorem necessary_ancestors (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (up : R 3 ⊆ ancestors (under G (R 2)) {t}) : Shape32.H n G R := by
  apply Context.necessary_ignore hG hr hv
  by_contra g
  obtain ⟨i,hi,n,_⟩ := downstream_witness hG hr hv rfl g
  exact n ((mem_ancestors_singleton_iff _ _ _).mp (up hi))

theorem necessary_inner_parents (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (up : R 3 ⊆ G t) : Shape32.H n G R := by
  apply necessary_ancestors hG hr hv
  intro i hi
  exact (mem_ancestors_singleton_iff _ _ _).mpr (.single
    (mem_sdiff.mpr ⟨up hi,disjoint_right.mp (apart hr).2.2.2.2.2 hi⟩))

/-- A whole connected group of families avoids the opposite side of
a separation when each child is in the ancestral graph and all edges
used to link families start at unconditioned vertices. -/
theorem band_region (hh : h ∈ ancestors G V) (ik : i ∈ K)
    (ih : i ∈ scope G (band G V h)) (iz : i ∉ Z)
    (dz : Disjoint L Z) (zv : Z ⊆ V)
    (anc : band G V h ⊆ ancestors G (K ∪ L ∪ Z))
    (sep : DSep G K L Z) : Disjoint (scope G (band G V h)) L := by
  obtain ⟨P,pk,pl,cl⟩ := moral_region _ sep
  let Q (c : Fin n) := ∀ k ∈ insert c (G c), k ∉ Z → P k
  have edge (c) (hc : c ∈ band G V h) (p) (hp : p ∈ G c) (nv : p ∉ V) :
      Q p ↔ Q c := by
    have nz : p ∉ Z := fun x => nv (zv x)
    exact ⟨fun f k hk nk => cl c (anc hc) _ (mem_insert_of_mem hp) nz _ hk nk
        (f p (mem_insert_self _ _) nz),
      fun f k hk nk => cl p (ancestors_parent_closed _ _ (anc hc) hp) _ (mem_insert_self _ _) nz
        _ hk nk (f p (mem_insert_of_mem hp) nz)⟩
  obtain ⟨a,ha,ea⟩ := in_scope.mp ih
  have qa : Q a := fun k hk nk => cl _ (anc ha) _ ea iz _ hk nk (pk _ ik iz)
  refine disjoint_left.mpr ?_
  intro j hj jl
  obtain ⟨c,hc,e⟩ := in_scope.mp hj
  exact pl _ jl (disjoint_left.mp dz jl)
    ((clan_ind hh Q edge ha hc).mp qa j e (disjoint_left.mp dz jl))

theorem inner_region (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (ht : h ∈ canopy G V y)
    (hh : h ∈ ancestors G V) (sp : R 3 = K ∪ L) (dis : Disjoint K L)
    (dt : DSep G {t} K (R 2 ∪ L)) (kl : DSep G K L ∅)
    (ib : i ∈ band G V h) (ik : i ∈ K) :
    Disjoint (scope G (band G V h)) (insert t (R 2 ∪ L)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have kk : K ⊆ R 3 := sp.symm ▸ subset_union_left
  have ll : L ⊆ R 3 := sp.symm ▸ subset_union_right
  have s : K ∪ {t} ∪ (R 2 ∪ L) = V := by rw [ev,sp,← singleton_union]; ac_rfl
  have tx : Disjoint (scope G (band G V h)) {t} := by
    refine band_region hh ik (self_scope ib) (by simp [disjoint_right.mp ab (kk ik),
      disjoint_left.mp dis ik]) (by simp [ta,show t ∉ L from fun g => tb (ll g)])
      (by rw [← s]; exact subset_union_right) ?_ dt.symm
    rw [s]; exact fun _ k => clan_sub hh (in_band.mp k)
  have nt : t ∉ band G V h := fun b => disjoint_right.mp tx (mem_singleton_self _) (self_scope b)
  have ax : Disjoint (scope G (band G V h)) (R 2) := by
    rcases component_test hG hr hv ev hh ht with g|⟨_,_,_,_,g⟩
    · exact False.elim (disjoint_left.mp g (self_scope ib) (mem_insert_of_mem (kk ik)))
    exact g nt
  have anc : band G V h ⊆ ancestors G (K ∪ L ∪ ∅) := by
    rw [union_empty,← sp]
    intro c hc
    have m := clan_sub hh (in_band.mp hc)
    rw [← cut_anc] at m
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp m
    have g := band_path r hv hc
    have ne : v ≠ t := fun f => nt (f ▸ g)
    rw [ev] at hv
    have vb := (mem_union.mp ((mem_insert.mp hv).resolve_left ne)).resolve_left
      (disjoint_left.mp ax (self_scope g))
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,vb,reach_mono (sub_under _ _) r⟩
  have lx := band_region hh ik (self_scope ib) (notMem_empty _) (disjoint_empty_right _)
    (empty_subset _) anc kl
  rw [← singleton_union]
  exact dj tx (dj ax lx)

/-- The separation involving Y follows from the other partition tests
if every member of the treatment side reaches treatment avoiding A. -/
theorem forced_screen (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3)) (sp : R 3 = K ∪ L) (dis : Disjoint K L)
    (dt : DSep G {t} K (R 2 ∪ L)) (kl : DSep G K L ∅)
    (up : L ⊆ ancestors (under G (R 2)) {t}) :
    DSep G {y} L (insert t (R 2 ∪ K)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have u : V = insert t (R 2 ∪ K) ∪ L := by rw [ev,sp,insert_union,union_assoc]
  have w : DSep G {y} (L \ ∅) (insert t (R 2 ∪ K) ∪ ∅) := by
    apply screen_zone u ny (empty_subset _)
    intro c hc i hi e
    have bi : i ∈ R 3 := by rw [sp]; exact mem_union_right _ hi
    rcases hc with g|⟨h,ht,ah,m⟩
    · exact False.elim (hidden_not_up hG hr hv ev (in_scope.mpr ⟨_,g,e⟩)
        (disjoint_right.mp ab bi) (ne_of_mem_of_not_mem bi tb)
        ((mem_ancestors_singleton_iff _ _ _).mp (up hi)))
    rcases component_cases hG hr hv ev ht ah with dx|⟨b,bm,r,f⟩
    · exact False.elim (disjoint_left.mp dx (in_scope.mpr ⟨_,m,e⟩) (mem_insert_of_mem bi))
    have bv : b ∈ V := by simp [ev,bm]
    rw [sp] at bm
    have bk := (mem_union.mp bm).resolve_right
      (fun z => f ((mem_ancestors_singleton_iff _ _ _).mp (up z)))
    have bd := band_path r bv (in_band.mpr (clan_self (h := h)))
    have dd := inner_region hG hr hv ev ht ah sp dis dt kl bd bk
    exact False.elim (disjoint_left.mp dd (in_scope.mpr ⟨_,m,e⟩)
      (mem_insert_of_mem (mem_union_right _ hi)))
  simpa using w

theorem necessary_cut (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (sp : R 3 = K ∪ L) (dis : Disjoint K L)
    (dt : DSep G {t} K (R 2 ∪ L)) (kl : DSep G K L ∅)
    (up : L ⊆ ancestors (under G (R 2)) {t}) : Shape32.H n G R :=
  Context.necessary_split hG hr hv sp dis dt (forced_screen hG hr hv rfl sp dis dt kl up) kl

variable {X : Finset (Fin n)}

/-- The outcome part of the first exchange test is forced by the
treatment part for active outer variables made into sinks. -/
theorem exchange_screen (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = insert t (R 2 ∪ R 3))
    (sp : R 2 = X ∪ U) (xu : Disjoint X U)
    (sink : ∀ c, ∀ i ∈ X, i ∉ G c)
    (active : ∀ i ∈ X, ¬ DSep G {i} (insert t (R 3)) (R 2 \ {i}))
    (dt : DSep G X {t} (R 3 ∪ U)) : DSep G {y} X (insert t (R 3 ∪ U)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  have xa : X ⊆ R 2 := sp.symm ▸ subset_union_left
  have ua : U ⊆ R 2 := sp.symm ▸ subset_union_right
  have u : V = insert t (R 3 ∪ U) ∪ X := by rw [ev,sp,insert_union]; congr 1; ac_rfl
  have d : DSep G {y} (X \ ∅) (insert t (R 3 ∪ U) ∪ ∅) := by
    apply screen_zone u ny (empty_subset _)
    intro c z i hi m
    have iv : i ∈ V := by simp [ev,xa hi]
    obtain rfl := (mem_insert.mp m).resolve_right (sink c i hi)
    rcases z with z|⟨h,ht,hh,bc⟩
    · exact False.elim (hidden_top ny z iv)
    have tv : t ∈ V := by simp [ev]
    have dz : Disjoint ({t} : Finset _) (R 3 ∪ U) := by
      simp [tb,show t ∉ U from fun e => ta (ua e)]
    have nv : i ∉ R 3 ∪ U := by simp [disjoint_left.mp ab (xa hi),disjoint_left.mp xu hi]
    have ds := band_region hh hi (self_scope (G := G) bc) nv dz
      (show R 3 ∪ U ⊆ V by rw [u]; exact (subset_insert _ _).trans subset_union_left)
      (by rw [show X ∪ {t} ∪ (R 3 ∪ U) = V by rw [u,← singleton_union]; ac_rfl]
          exact fun _ k => clan_sub hh (in_band.mp k)) dt
    have nt : t ∉ band G V h := fun g =>
      disjoint_left.mp ds (self_scope g) (mem_singleton_self _)
    have pure := (component_test hG hr hv ev hh ht).resolve_right (by
      rintro ⟨_,_,_,_,f⟩
      exact disjoint_left.mp (f nt) (self_scope bc) (xa hi))
    have de := sink_block hh bc iv (fun j _ => sink j _ hi)
      (show insert t (R 3) ⊆ V by rw [ev]; exact insert_subset_insert _ subset_union_right) pure
    have eq : V \ insert i (insert t (R 3)) = R 2 \ {i} := by
      rw [ev]
      ext j; simp only [mem_sdiff,mem_union,mem_insert,mem_singleton]
      have g : j ∈ R 2 → j ∉ R 3 := fun q => disjoint_left.mp ab q
      grind
    rw [eq] at de
    exact False.elim (active _ hi de.symm)
  simpa using d

theorem forced_exchange (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (sp : R 2 = X ∪ U) (xu : Disjoint X U)
    (active : ∀ i ∈ X, ¬ DSep (under G X) {i} (insert t (R 3)) (R 2 \ {i}))
    (dt : DSep (under G X) X {t} (R 3 ∪ U)) :
    DSep (under G X) X {t,y} (R 3 ∪ U) := by
  have sj := sub_under G X
  have ac := sub_ac hG sj
  have dy := exchange_screen ac hr (fun card => (hv card).anti sj) rfl sp xu
    (fun _ _ g e => (mem_sdiff.mp e).2 g) active dt
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have xa : X ⊆ R 2 := sp.symm ▸ subset_union_left
  have ua : U ⊆ R 2 := sp.symm ▸ subset_union_right
  apply DSep.symm
  rw [show ({t,y} : Finset _) = {t} ∪ {y} by simp]
  apply completeSep (by simp [show t ∉ X from fun h => ta (xa h),show y ∉ X from fun h => ya (xa h)])
    (by simp [tb,yb,show t ∉ U from fun h => ta (ua h),show y ∉ U from fun h => ya (ua h)])
    (dj (ab.mono_left xa) xu)
  intro M x
  rw [Shape32.chain M.joint _ _ _ _ (positive_margin M _ _),
    Shape32.chain M.joint {t} {y} (R 3 ∪ U) _ (positive_margin M _ _),globalMarkov ac M dt.symm]
  rw [union_left_comm,singleton_union t (R 3 ∪ U),globalMarkov ac M dy]

open Context

theorem necessary_exchange (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (sp : R 2 = X ∪ U) (xu : Disjoint X U)
    (active : ∀ i ∈ X, ¬ DSep (under G X) {i} (insert t (R 3)) (R 2 \ {i}))
    (dt : DSep (under G X) X {t} (R 3 ∪ U))
    (mid : Middle G t y X U (R 3)) : Shape32.H n G R :=
  necessary_middle hG hr hv sp xu (forced_exchange hG hr hv sp xu active dt) mid

theorem no_overlap (h : Disjoint (ancestors G K) (ancestors G L)) :
    DSep G K L ∅ := by
  apply sep_coloring (· ∈ ancestors G K) (fun _ m => seed_mem_ancestors _ _ m)
    (fun _ m => disjoint_right.mp h (seed_mem_ancestors _ _ m))
  rw [union_empty]
  intro c hc i hi _ j hj _
  have u (S) (m : c ∈ ancestors G S) (p) (e : p ∈ insert c (G c)) :
      p ∈ ancestors G S := by
    rcases mem_insert.mp e with rfl|g
    · exact m
    exact ancestors_parent_closed _ _ m g
  obtain ⟨k,hk,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_union.mp hk with z|z
  · have ck := (mem_ancestors_iff_reaches G K c).mpr ⟨_,z,r⟩
    exact iff_of_true (u _ ck _ hi) (u _ ck _ hj)
  have cl := (mem_ancestors_iff_reaches G L c).mpr ⟨_,z,r⟩
  exact iff_of_false (disjoint_right.mp h (u _ cl _ hi)) (disjoint_right.mp h (u _ cl _ hj))

theorem under_active (hr : Binding R t y) (xa : X ⊆ R 2)
    (shared : ∀ i ∈ X, ∃ b ∈ R 3, ∃ q,
      Reach (under G (R 2)) q i ∧ Reach (under G (R 2)) q b) :
    ∀ i ∈ X, ¬ DSep (under G X) {i} (insert t (R 3)) (R 2 \ {i}) := by
  intro i hi d
  obtain ⟨b,hb,q,r,s⟩ := shared _ hi
  have sub : (under G (R 2)).Sub (under G X) := by
    intro j k h
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,fun g => (mem_sdiff.mp h).2 (xa g)⟩
  have nb := disjoint_right.mp (apart hr).2.2.2.2.2 hb
  exact SetTools.not_sep_of_common_source _ _ sub i b _ (by simp)
    (show b ∉ R 2 \ {i} by simp [nb])
    (fun _ _ e m => (mem_sdiff.mp e).2 (mem_sdiff.mp m).1) q r s
    (Laws.sep_subset d Subset.rfl (singleton_subset_iff.mpr (mem_insert_of_mem hb)))

theorem middle_outer (xB : Disjoint X (ancestors G B))
    (free : DSep (bar G X) (X ∪ U) B ∅) (tail : Tail G t y X U ∅) :
    Middle G t y X U B := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    simpa using Middle.split (disjoint_empty_left ∅) (SetTools.sepEmpty _ _ _)
      (SetTools.sepEmpty _ _ _) (SetTools.sepEmpty _ _ _) tail
  | @insert v B hv ih =>
    have s := xB.mono_right (Laws.ancestors_seed_mono G (subset_insert v B))
    have d : DSep (bar G X) (X ∪ U) {v} B := by
      rw [← singleton_union] at free
      simpa using Context.weak_union free
    apply Middle.step (mem_insert_self v B)
    · rw [insert_diff hv]
      exact leave_of_cut d s
    · rw [insert_diff hv]
      exact ih s (Laws.sep_subset free Subset.rfl (subset_insert _ _))

theorem free_after (xb : Disjoint X (ancestors G B))
    (ub : Disjoint (ancestors G U) (ancestors G B)) :
    DSep (bar G X) (X ∪ U) B ∅ := by
  apply no_overlap
  refine disjoint_left.mpr ?_
  intro i hi ib
  have g := ancSub (cutSub G X) _ ib
  obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  rcases mem_union.mp hv with x|u
  · have e := into_root (show bar G X v = ∅ by simp [bar,x]) r
    exact disjoint_left.mp xb (e.symm ▸ x) g
  exact disjoint_right.mp ub g ((mem_ancestors_iff_reaches _ _ _).mpr
    ⟨_,u,reach_mono (cutSub G X) r⟩)

/-- Only the part of the outer role which shares sources with the
inner role needs to be exchanged. The remaining outer set can still
affect the outcome directly. -/
theorem necessary_shared (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (sp : R 2 = X ∪ U) (xu : Disjoint X U)
    (shared : ∀ i ∈ X, ∃ b ∈ R 3, ∃ q,
      Reach (under G (R 2)) q i ∧ Reach (under G (R 2)) q b)
    (ub : Disjoint (ancestors G U) (ancestors G (R 3)))
    (xb : Disjoint X (ancestors G (R 3)))
    (dt : DSep (under G X) X {t} (R 3 ∪ U))
    (tail : Tail G t y X U ∅) : Shape32.H n G R :=
  necessary_exchange hG hr hv sp xu (under_active hr (sp.symm ▸ subset_union_left) shared)
    dt (middle_outer xb (free_after xb ub) tail)

/-- A treatment with no common unbound ancestors with its
conditioning variables admits the treatment part of the exchange. -/
theorem clear_exchange (c : Clear G (A ∪ B) t) (sp : A = X ∪ U) :
    DSep (under G X) X {t} (B ∪ U) := by
  have eq : A ∪ B = (B ∪ U) ∪ X := by rw [sp]; ac_rfl
  have na : t ∉ A ∪ B := fun m => clear_pre c (seed_mem_ancestors _ _ m)
  have d : DSep (under G X) {t} (X \ ∅) ((B ∪ U) ∪ ∅) := by
    apply screen_zone eq na (empty_subset _)
    intro j z i h e
    have bound : i ∈ A ∪ B := by rw [eq]; exact mem_union_right _ h
    have s : (under (under G X) (A ∪ B)).Sub (under G (A ∪ B)) := by
      intro v u m
      exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp m).1).1,(mem_sdiff.mp m).2⟩
    rcases z with top|⟨k,hk,ak,_⟩
    · rcases mem_insert.mp e with rfl|g
      · exact False.elim (hidden_top na top bound)
      exact False.elim ((mem_sdiff.mp g).2 h)
    exact False.elim (disjoint_left.mp c (ancSub s _ hk) (ancSub (sub_under G X) _ ak))
  simpa using d.symm

/-- Outer variables that share a source with some inner variable. -/
def sharedSet (G : Graph (Fin n)) (A B : Finset (Fin n)) :=
  A.filter fun i => ¬ Disjoint (ancestors G {i}) (ancestors G B)

theorem shared_rest (G : Graph (Fin n)) (A B : Finset (Fin n)) :
    Disjoint (ancestors G (A \ sharedSet G A B)) (ancestors G B) := by
  refine disjoint_left.mpr ?_
  intro q m g
  obtain ⟨i,hi,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp m
  exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,fun d =>
    disjoint_right.mp d g ((mem_ancestors_singleton_iff _ _ _).mpr r)⟩)

theorem shared_paths (hG : Acyclic G)
    (xb : Disjoint (sharedSet G A B) (ancestors G B))
    (early : ∀ i ∈ sharedSet G A B, ∀ j ∈ A, Reach G i j → i = j) :
    ∀ i ∈ sharedSet G A B, ∃ b ∈ B, ∃ q, Reach (under G A) q i ∧ Reach (under G A) q b := by
  intro i hi
  obtain ⟨q,qi,qb⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
  obtain ⟨b,hb,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp qb
  have path := (mem_ancestors_singleton_iff _ _ _).mp qi
  obtain ⟨f,rank⟩ := id hG
  have cut (j) (p : Reach G q j) (u : Reach G j i) : Reach (under G A) q j := by
    induction p with
    | refl => exact .refl
    | @tail k j p e ih =>
      refine (ih (u.head e)).tail (mem_sdiff.mpr ⟨e,?_⟩)
      intro ka
      have x : k ∈ sharedSet G A B := mem_filter.mpr ⟨ka,fun d =>
        disjoint_right.mp d qb ((mem_ancestors_singleton_iff _ _ _).mpr p)⟩
      have ne : k ≠ i := ne_of_apply_ne f ((rank j k e).trans_le (reach_rank rank u)).ne
      exact ne (early _ x _ (mem_filter.mp hi).1 (u.head e))
  refine ⟨_,hb,_,cut _ path .refl,reach_under_of_no_through A r ?_⟩
  rintro j ja ⟨p,s⟩
  have x : j ∈ sharedSet G A B := mem_filter.mpr ⟨ja,fun d =>
    disjoint_right.mp d qb ((mem_ancestors_singleton_iff _ _ _).mpr p)⟩
  exact disjoint_left.mp xb x ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hb,s⟩)

theorem necessary_shared_set (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ex : X = sharedSet G (R 2) (R 3))
    (ct : Clear G (R 2 ∪ R 3) t)
    (xb : Disjoint X (ancestors G (R 3)))
    (early : ∀ i ∈ X, ∀ j ∈ R 2, Reach G i j → i = j)
    (xy : Disjoint X (ancestors (bar G {t}) {t,y})) : Shape32.H n G R := by
  subst X
  let S := sharedSet G (R 2) (R 3)
  let Q := R 2 \ S
  have sa : S ⊆ R 2 := filter_subset _ _
  have qa : Q ⊆ R 2 := sdiff_subset
  have sq : Disjoint S Q := disjoint_right.mpr fun _ m => (mem_sdiff.mp m).2
  have sp : R 2 = S ∪ Q := (union_sdiff_of_subset sa).symm
  have n : Disjoint S (ancestors G Q) := by
    refine disjoint_left.mpr ?_
    intro i hi h
    obtain ⟨j,hj,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact disjoint_right.mp sq hj (early _ hi _ (qa hj) r ▸ hi)
  refine necessary_shared hG hr hv sp sq (shared_paths hG xb early)
    (shared_rest G _ _) xb (clear_exchange ct sp) ?_
  apply Tail.done
  · rw [union_empty]
    exact avoid_sub (clear_pre ct) (qa.trans subset_union_left)
  · simpa using n
  rw [union_empty]
  refine disjoint_left.mpr ?_
  intro i hi h
  obtain ⟨j,hj,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  rcases mem_union.mp hj with m|m
  · exact disjoint_left.mp xy hi ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,m,r⟩)
  exact disjoint_left.mp n hi ((mem_ancestors_iff_reaches _ _ _).mpr
    ⟨_,m,reach_mono (cutSub G {t}) r⟩)

/-- In the ancestral moral graph, a conditioned sink can be
unconditioned on one side of any separation. Its unconditioned
parents have a common color. -/
theorem sink_side (d : DSep G X K Z) (iz : i ∈ Z) (ix : i ∉ X) (ik : i ∉ K)
    (xz : Disjoint X Z) (kz : Disjoint K Z)
    (sink : ∀ c ∈ ancestors G (X ∪ K ∪ Z), i ∉ G c) :
    DSep G {i} X (Z \ {i}) ∨ DSep G {i} K (X ∪ Z \ {i}) := by
  obtain ⟨P,l,r,e⟩ := moral_region _ d
  let W := X ∪ K ∪ Z
  have hi : i ∈ ancestors G W := seed_mem_ancestors _ _ (mem_union_right _ iz)
  have same (Q : Fin n → Prop) (f : ∀ c ∈ ancestors G W,
      ∀ j ∈ insert c (G c), j ∉ Z → ∀ k ∈ insert c (G c), k ∉ Z → Q j → Q k)
      (p : ∀ j ∈ G i, j ∉ Z → Q j) (c) (hc : c ∈ ancestors G W)
      (j) (hj : j ∈ insert c (G c)) (nj : j ∉ Z \ {i})
      (k) (hk : k ∈ insert c (G c)) (nk : k ∉ Z \ {i}) :
      (j = i ∨ Q j) → (k = i ∨ Q k) := by
    intro h
    by_cases ki : k = i
    · exact Or.inl ki
    have z : k ∉ Z := fun m => nk (mem_sdiff.mpr ⟨m,by simp [ki]⟩)
    apply Or.inr
    by_cases ji : j = i
    · subst j
      obtain rfl := (mem_insert.mp hj).resolve_right (sink c hc)
      exact p _ ((mem_insert.mp hk).resolve_left ki) z
    exact f _ hc _ hj (fun m => nj (mem_sdiff.mpr ⟨m,by simp [ji]⟩)) _ hk z
      (h.resolve_left ji)
  by_cases m : ∃ j ∈ G i, j ∉ Z ∧ P j
  · right
    obtain ⟨j,hj,nj,pj⟩ := m
    have a := same P e (fun k hk nk => e _ hi _ (mem_insert_of_mem hj) nj _
      (mem_insert_of_mem hk) nk pj)
    apply sep_coloring (fun k => k = i ∨ P k) (by simp)
      (fun k hk => not_or.mpr ⟨ne_of_mem_of_not_mem hk ik,r _ hk (disjoint_left.mp kz hk)⟩)
    have s : {i} ∪ K ∪ (X ∪ Z \ {i}) ⊆ W := by
      intro j h; simp [W] at h ⊢; grind
    intro c hc u hu nu v hv nv
    have q := a _ (Laws.ancestors_seed_mono _ s hc)
    have u0 := fun h => nu (mem_union_right _ h)
    have v0 := fun h => nv (mem_union_right _ h)
    exact ⟨q _ hu u0 _ hv v0,q _ hv v0 _ hu u0⟩
  left
  have a := same (fun k => ¬P k)
    (fun c hc j hj nj k hk nk f g => f (e c hc k hk nk j hj nj g))
    (fun k hk nk pk => m ⟨k,hk,nk,pk⟩)
  apply sep_coloring (fun k => k = i ∨ ¬P k) (by simp)
    (fun k hk => not_or.mpr ⟨ne_of_mem_of_not_mem hk ix,not_not.mpr (l _ hk (disjoint_left.mp xz hk))⟩)
  have s : {i} ∪ X ∪ (Z \ {i}) ⊆ W := by intro j h; simp [W] at h ⊢; grind
  intro c hc u hu nu v hv nv
  have q := a _ (Laws.ancestors_seed_mono _ s hc)
  exact ⟨q _ hu nu _ hv nv,q _ hv nv _ hu nu⟩

theorem uncondition_last (d : DSep G X K (insert i Z)) (dx : Disjoint X Z) (dk : Disjoint K Z)
    (late : i ∉ ancestors G (X ∪ K ∪ Z)) : DSep G X K Z := by
  obtain ⟨P,l,r,e⟩ := moral_region _ d
  have n (j) (h : j ∈ X ∪ K ∪ Z) : j ≠ i := ne_of_mem_of_not_mem
    (seed_mem_ancestors _ _ h) late
  apply sep_coloring P
  · exact fun j h => l _ h (by simp [n j (by simp [h]),disjoint_left.mp dx h])
  · exact fun j h => r _ h (by simp [n j (by simp [h]),disjoint_left.mp dk h])
  intro c hc u hu nu v hv nv
  have q := e _ (Laws.ancestors_seed_mono _
    (union_subset_union Subset.rfl (subset_insert _ _)) hc)
  have p (a) (ha : a ∈ insert c (G c)) (na : a ∉ Z) : a ∉ insert i Z := by
    have b : a ∈ ancestors G (X ∪ K ∪ Z) := (mem_insert.mp ha).elim
      (fun r => r.symm ▸ hc) (ancestors_parent_closed _ _ hc)
    simp [ne_of_mem_of_not_mem b late,na]
  exact ⟨q _ hu (p _ hu nu) _ hv (p _ hv nv),q _ hv (p _ hv nv) _ hu (p _ hu nu)⟩

theorem uncut_prior (late : i ∉ ancestors G (X ∪ K ∪ Z))
    (d : DSep (under G {i}) X K Z) : DSep G X K Z := by
  apply SetTools.transferSep d
  rintro u v _ _ ⟨hu,hv,h⟩
  refine ⟨(prior_keep late _ hu).1,(prior_keep late _ hv).1,?_⟩
  rcases h with e|e|⟨c,hc,a,b⟩
  · exact Or.inl (by rwa [(prior_keep late _ hu).2])
  · exact Or.inr (Or.inl (by rwa [(prior_keep late _ hv).2]))
  exact Or.inr (Or.inr ⟨_,(prior_keep late _ hc).1,
    by rwa [(prior_keep late _ hc).2],by rwa [(prior_keep late _ hc).2]⟩)

theorem under_more (G : Graph (Fin n)) (A B : Finset (Fin n)) :
    under (under G A) B = under G (A ∪ B) := by
  funext i; ext j; simp [under]; tauto

theorem cut_under (G : Graph (Fin n)) (A B : Finset (Fin n)) :
    under (bar G A) B = bar (under G B) A := by
  funext i; by_cases h : i ∈ A <;> simp [bar,under,h]

theorem conditioned_uncut (zs : X ⊆ Z) (d : DSep (under G X) A B Z) : DSep G A B Z := by
  induction X using Finset.induction_on with
  | empty =>
    rwa [show under G ∅ = G by funext i; simp [under]] at d
  | @insert a X na ih =>
    obtain ⟨az,xz⟩ := insert_subset_iff.mp zs
    apply ih xz
    apply SetTools.uncutCond az
    rwa [under_more,union_singleton]

theorem pull_off (hG : Acyclic G) (ib : i ∉ B) (ix : i ∉ X) (iz : i ∉ Z)
    (xz : Disjoint X Z) (bz : Disjoint B Z)
    (sep : DSep G B (insert i Z) ∅) (d : DSep G {i} X (B ∪ Z)) : DSep G {i} X Z := by
  have a : DSep G {i} B Z := by
    rw [← singleton_union] at sep
    simpa using (Context.weak_union sep).symm
  have h : DSep G {i} (X ∪ B) Z := by
    apply completeSep (by simp [ib,ix]) (by simp [iz]) (jd xz bz)
    intro M w
    rw [union_assoc,globalMarkov hG M d,globalMarkov hG M a]
  exact Laws.sep_subset h Subset.rfl subset_union_left

theorem outer_free (xb : Disjoint X (ancestors G B)) (tb : t ∉ ancestors G B)
    (free : Disjoint (ancestors (under G X) U) (ancestors G B)) :
    DSep (bar G (X ∪ {t})) B (insert t (X ∪ U)) ∅ := by
  apply no_overlap
  refine disjoint_left.mpr ?_
  intro j bj a
  let J := bar G (X ∪ {t})
  have s := cutSub G (X ∪ {t})
  have bg := ancSub s B bj
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp a
  have no (i) (m : i ∈ X ∪ {t}) (r : Reach J j i) : False := by
    have e := into_root (show J i = ∅ from ite_eq_left m) r
    rcases mem_union.mp m with x|z
    · exact disjoint_left.mp xb x (e ▸ bg)
    exact tb (mem_singleton.mp z ▸ e ▸ bg)
  rcases mem_insert.mp hv with rfl|g
  · exact no _ (by simp) p
  rcases mem_union.mp g with x|u
  · exact no _ (mem_union_left _ x) p
  have r := reach_under_of_no_through X p (fun k m rr => no k (mem_union_left _ m) rr.1)
  have sj : (under J X).Sub (under G X) := fun c => sdiff_subset_sdiff (s c) Subset.rfl
  exact disjoint_right.mp free bg ((mem_ancestors_iff_reaches _ _ _).mpr
    ⟨_,u,reach_mono sj r⟩)

theorem context_leaf (hG : Acyclic G)
    (xu : Disjoint X U) (ab : Disjoint (X ∪ U) B)
    (ty : t ≠ y) (ya : y ∉ X ∪ U ∪ B)
    (pre : t ∉ ancestors G (X ∪ U ∪ B))
    (xb : Disjoint X (ancestors G B))
    (free : Disjoint (ancestors (under G X) U) (ancestors G B))
    (d : DSep (under (bar G {t}) X) X {t,y} (B ∪ U))
    (hi : i ∈ U)
    (sink : ∀ c ∈ ancestors (bar G {t}) (X ∪ {t,y} ∪ (B ∪ U)), i ∉ bar G {t} c) :
    D_1_1 1 n G (isolateRole (roles t y X U ∅) 1 i) := by
  have ta : t ∉ X ∪ U ∪ B := fun m => pre (seed_mem_ancestors _ _ m)
  simp only [mem_union,not_or] at ta ya
  obtain ⟨⟨tx,tu⟩,tb⟩ := ta
  obtain ⟨⟨yx,yu⟩,yb⟩ := ya
  have ix := disjoint_right.mp xu hi
  have ib := disjoint_left.mp ab (mem_union_right _ hi)
  have it := ne_of_mem_of_not_mem hi tu
  have iy := ne_of_mem_of_not_mem hi yu
  have bz := ab.symm.mono_right subset_union_right
  have xb' := ab.mono_left subset_union_left
  have ss := sub_under (bar G {t}) X
  have s := sink_side d (mem_union_right _ hi) ix (by simp [it,iy]) (dj xb' xu)
    (by simp [tb,tu,yb,yu])
    (fun c hc e => sink _ (ancSub ss _ hc) (ss _ e))
  have eq : (B ∪ U) \ {i} = B ∪ (U \ {i}) := by
    ext j; simp; grind
  rw [eq] at s
  have ui : insert i (U \ {i}) = U := by rw [← erase_eq,insert_erase hi]
  have no := avoid_sub pre (subset_union_right : B ⊆ X ∪ U ∪ B)
  rcases s with p|p
  · rw [cut_under] at p
    have k : DSep (under G X) {i} X (B ∪ (U \ {i})) := by
      apply unbar _ p
      simp only [disjoint_singleton_left]
      apply avoid_sub (np := fun m => pre (ancSub (sub_under G X) _ m))
      intro j h; simp at h ⊢; grind
    have f : DSep (under G X) B (insert i (U \ {i})) ∅ := by
      rw [ui]
      exact no_overlap (free.symm.mono_left (ancSub (sub_under G X) _))
    have g := pull_off (sub_ac hG (sub_under G X)) ib ix (by simp)
      (xu.mono_right sdiff_subset) (bz.mono_right sdiff_subset) f k
    apply Or.inr
    have nt := avoid_sub pre (show U ⊆ X ∪ U ∪ B from subset_union_right.trans subset_union_left)
    have nw := avoid_sub nt (sdiff_subset : U \ {i} ⊆ U)
    have ni := avoid_sub nt (singleton_subset_iff.mpr hi)
    simp [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,isolateRole,remove,snoc5,g,nw,ni]
    exact SetTools.sepEmpty _ _ _
  · have w := Context.weak_union (Y := {y}) (Z := {t})
      (show DSep (under (bar G {t}) X) {i} ({y} ∪ {t}) (X ∪ (B ∪ (U \ {i}))) by
        simpa [union_comm,insert_comm] using p)
    have r : DSep (bar G {t}) {i} {y} (B ∪ insert t (X ∪ (U \ {i}))) := by
      apply conditioned_uncut (X := X)
      · intro j hj; simp [hj]
      rw [union_insert,union_left_comm B X,← singleton_union]
      exact w
    have q := sepSub (cutSub (bar G {t}) X) r
    rw [barbar,union_comm {t}] at q
    have f : DSep (bar G (X ∪ {t})) B (insert i (insert t (X ∪ (U \ {i})))) ∅ := by
      rw [insert_comm,← union_insert,ui] 
      exact outer_free xb no free
    have g := pull_off (sub_ac hG (cutSub G (X ∪ {t}))) ib (by simp [iy])
      (by simp [it,ix]) (by simp [ty.symm,yx,yu]) (by simp [tb,xb'.symm,bz.mono_right
        (sdiff_subset : U \ {i} ⊆ U)]) f q
    apply Or.inl
    simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,isolateRole,remove,snoc5] using g.symm

theorem latest_vertex (hG : Acyclic G) (s : Disjoint X (ancestors G B)) (xa : X ⊆ A) (ne : X.Nonempty) :
    ∃ i ∈ A, (∀ c ∈ ancestors G (A ∪ B), i ∉ G c) ∧
      i ∉ ancestors G ((A \ {i}) ∪ B) := by
  obtain ⟨f,r⟩ := id hG
  obtain ⟨k,hk⟩ := ne
  let S := A.filter (· ∉ ancestors G B)
  have m0 : k ∈ S := mem_filter.mpr ⟨xa hk,disjoint_left.mp s hk⟩
  obtain ⟨i,hi,m⟩ := S.exists_max_image f ⟨k,m0⟩
  have ns := (mem_filter.mp hi).2
  have incl (j) (h : j ∈ A) (r : Reach G i j) : j ∈ S := by
    refine mem_filter.mpr ⟨h,?_⟩
    intro g
    obtain ⟨w,hw,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp g
    exact ns ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hw,r.trans q⟩)
  refine ⟨i,(mem_filter.mp hi).1,?_,?_⟩
  · intro c hc e
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases mem_union.mp hj with a|b
    · exact (m j (incl _ a (p.head e))).not_gt ((r _ _ e).trans_le (reach_rank r p))
    exact ns ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,b,p.head e⟩)
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  rcases mem_union.mp hj with a|b
  · exact (m j (incl _ (mem_sdiff.mp a).1 p)).not_gt
      (reach_rank_strict r p (by simpa [eq_comm] using (mem_sdiff.mp a).2))
  exact ns ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,b,p⟩)

theorem under_erase (G : Graph (Fin n)) (h : i ∈ X) :
    under (under G (X \ {i})) {i} = under G X := by
  rw [under_more,union_singleton,← erase_eq,insert_erase h]

theorem ends_empty (no : t ∉ ancestors G U) : Ends G t y ∅ U ∅ := by
  classical
  induction U using Finset.induction_on with
  | empty =>
    apply GraphCond.PrunedBy.base
    simp [C_1_1,Crit.sets,Crit.HoldsSets,roles]
  | @insert i U hi ih =>
    have ni := avoid_sub no (show ({i} : Finset _) ⊆ insert i U by simp)
    have nu := avoid_sub no (subset_insert i U)
    apply GraphCond.PrunedBy.step _ (1 : Fin 3) i (mem_insert_self _ _)
    · apply Or.inr
      simp [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,isolateRole,remove,
        snoc5,insert_diff hi,nu,ni,SetTools.sepEmpty]
    · have r := ih nu
      unfold Ends at r
      convert r using 1
      funext j; rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [roles,remove,insert_diff hi]

theorem ends_by_order (hG : Acyclic G)
    (xu : Disjoint X U) (ab : Disjoint (X ∪ U) B)
    (ty : t ≠ y) (ya : y ∉ X ∪ U ∪ B)
    (pre : t ∉ ancestors G (X ∪ U ∪ B))
    (nb : Disjoint (X ∪ U) (ancestors G B))
    (ny : Disjoint X (ancestors (bar G {t}) {t,y}))
    (free : Disjoint (ancestors (under G X) U) (ancestors G B))
    (d : DSep (under (bar G {t}) X) X {t,y} (B ∪ U)) : Ends G t y X U ∅ := by
  classical
  let J := bar G {t}
  have sj := cutSub G {t}
  have ac := sub_ac hG sj
  induction hm : (X ∪ U).card using Nat.strong_induction_on generalizing X U with
  | ind m ih =>
    by_cases ne : X.Nonempty
    · have s : Disjoint X (ancestors J ({t,y} ∪ B)) := by
        refine disjoint_left.mpr ?_
        intro j hj h
        obtain ⟨k,hk,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
        rcases mem_union.mp hk with z|z
        · exact disjoint_left.mp ny hj ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,z,p⟩)
        exact disjoint_left.mp nb (mem_union_left _ hj) ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,z,reach_mono sj p⟩)
      obtain ⟨i,hi,sink,late⟩ := latest_vertex ac s (subset_union_left : X ⊆ X ∪ U) ne
      have lt : ((X ∪ U) \ {i}).card < m := by rw [← hm,← erase_eq]; exact card_erase_lt_of_mem hi
      have sub : (X ∪ U) \ {i} ∪ B ⊆ X ∪ U ∪ B := union_subset_union sdiff_subset Subset.rfl
      have pre' := avoid_sub pre sub
      have ya' := fun h => ya (sub h)
      have ab' := ab.mono_left (sdiff_subset : (X ∪ U) \ {i} ⊆ X ∪ U)
      have nb' := nb.mono_left (sdiff_subset : (X ∪ U) \ {i} ⊆ X ∪ U)
      have lx : i ∉ ancestors G ((X ∪ U) \ {i}) := by
        intro a
        have n := avoid_sub pre (show (X ∪ U) \ {i} ⊆ X ∪ U ∪ B from sdiff_subset.trans subset_union_left)
        have bt : ∀ j ∈ ancestors G ((X ∪ U) \ {i}), j ∈ ancestors J ((X ∪ U) \ {i}) ∧
            j ∈ ancestors G ((X ∪ U) \ {i}) := by
          apply back_prop
          · exact fun _ h => ⟨seed_mem_ancestors _ _ h,seed_mem_ancestors _ _ h⟩
          intro j hj k e
          have jn := ne_of_mem_of_not_mem hj.2 n
          exact ⟨ancestors_parent_closed _ _ hj.1 (by simpa [J,bar,jn] using e),
            ancestors_parent_closed _ _ hj.2 e⟩
        exact late (Laws.ancestors_seed_mono _ subset_union_left (bt _ a).1)
      rcases mem_union.mp hi with hx|hu
      · have ni := disjoint_left.mp xu hx
        have eq : (X ∪ U) \ {i} = X \ {i} ∪ U := by ext j; simp; grind
        rw [eq] at lt pre' ya' ab' nb' late lx
        have dx : DSep (under J (X \ {i})) (X \ {i}) {t,y} (B ∪ U) := by
          apply uncut_prior
          · apply avoid_sub (np := fun h => late (ancSub (sub_under J (X \ {i})) _ h))
            rw [show X \ {i} ∪ {t,y} ∪ (B ∪ U) = X \ {i} ∪ U ∪ ({t,y} ∪ B) by ac_rfl]
          rw [under_erase J hx]
          exact Laws.sep_subset d sdiff_subset Subset.rfl
        have fx : Disjoint (ancestors (under G (X \ {i})) U) (ancestors G B) := by
          have nu := avoid_sub lx (subset_union_right : U ⊆ X \ {i} ∪ U)
          apply free.mono_left
          intro j hj
          have n : i ∉ ancestors (under G (X \ {i})) U :=
            fun h => nu (ancSub (sub_under _ _) _ h)
          have f := (prior_keep n _ hj).1
          rwa [under_erase G hx] at f
        have r := ih _ lt (xu.mono_left sdiff_subset) ab' ya' pre' nb' (ny.mono_left sdiff_subset) fx dx rfl
        have n : i ∉ ancestors (bar G (X \ {i} ∪ {t})) ({y} ∪ insert t (X \ {i} ∪ U)) := by
          intro a
          rw [union_comm,← barbar] at a
          apply late
          apply Laws.ancestors_seed_mono J _ (ancSub (cutSub _ _) _ a)
          intro j hj; simp at hj ⊢; grind
        have k := roots_given (disjoint_singleton_left.mpr n)
        rw [barbar,show X \ {i} ∪ {t} ∪ {i} = X ∪ {t} by ext j; simp; grind] at k
        apply GraphCond.PrunedBy.step _ (0 : Fin 3) i hx
        · apply Or.inl
          have nu := avoid_sub lx (subset_union_right : U ⊆ X \ {i} ∪ U)
          have nk : i ∉ ancestors G ∅ := avoid_sub nu (empty_subset _)
          simpa [nu,nk,insert_eq_of_mem hx,insert_comm,Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,
            isolateRole,remove,snoc5] using k
        · unfold Ends at r
          convert r using 1
          funext j; rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [roles,remove]
      · have ni := disjoint_right.mp xu hu
        have eq : (X ∪ U) \ {i} = X ∪ (U \ {i}) := by ext j; simp; grind
        rw [eq] at lt pre' ya' ab' nb' late
        have dy : DSep (under J X) X {t,y} (B ∪ U \ {i}) := by
          have ts : t ∉ X ∪ U ∪ B := fun g => pre (seed_mem_ancestors _ _ g)
          apply uncondition_last _ (dj (ab.mono_left subset_union_left) (xu.mono_right sdiff_subset))
          · simp at ts ya ⊢; grind
          · apply avoid_sub (np := fun h => late (ancSub (sub_under J X) _ h))
            rw [show X ∪ {t,y} ∪ (B ∪ U \ {i}) = X ∪ (U \ {i}) ∪ ({t,y} ∪ B) by ac_rfl]
          rw [← union_insert,← erase_eq,insert_erase hu]
          exact d
        have r := ih _ lt (xu.mono_right sdiff_subset) ab' ya' pre' nb' ny
          (free.mono_left (Laws.ancestors_seed_mono _ sdiff_subset)) dy rfl
        apply GraphCond.PrunedBy.step _ (1 : Fin 3) i hu
        · apply context_leaf hG xu ab ty ya pre (nb.mono_left subset_union_left) free d hu
          rwa [show X ∪ {t,y} ∪ (B ∪ U) = X ∪ U ∪ ({t,y} ∪ B) by ac_rfl]
        · unfold Ends at r
          convert r using 1
          funext j; rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [roles,remove]
    have z := not_nonempty_iff_eq_empty.mp ne
    subst X
    exact ends_empty (avoid_sub pre (subset_union_right.trans subset_union_left))

theorem leave_all (hG : Acyclic G) (hu : Disjoint X U)
    (hr : Binding (four t y (X ∪ U) B) t y)
    (hv : SetFormula.ValidAll (bar G X) (Shape32.F.bindSets (four t y (X ∪ U) B)) t y)
    (xb : Disjoint X (ancestors G B))
    (f : DSep (bar G X) (X ∪ U) B ∅)
    (z : Ends G t y X U ∅) : H_1 n G (roles t y X U B) := by
  classical
  have ac := sub_ac hG (cutSub G X)
  induction B using Finset.induction_on with
  | empty =>
    have d := Residual.inner_cut ac hr hv
    have eq : eraseNodes (bar G X) ∅ = bar G X := by
      funext i; simp [eraseNodes,under,bar]
    change DSep (under (eraseNodes (bar G X) ∅) {t}) {t} {y} (X ∪ U) at d
    rw [eq] at d
    simpa using middle_split (disjoint_empty_left ∅) (by simpa using d)
      (SetTools.sepEmpty _ _ _) (SetTools.sepEmpty _ _ _) (SetTools.sepEmpty _ _ _) z
  | @insert v B nv ih =>
    have s := xb.mono_right (Laws.ancestors_seed_mono G (subset_insert v B))
    have d : DSep (bar G X) (X ∪ U) {v} B := by
      rw [← singleton_union] at f
      simpa using Context.weak_union f
    let Q := four t y (X ∪ U) (insert v B)
    have dr : (Shape32.D 1).HoldsSets (bar G X) (isolateRole Q 1 v) :=
      (Shape32.dropB_iff _ hr _).mpr (Or.inr (by change DSep _ _ _ (insert v B \ {v})
                                                 rwa [insert_diff nv]))
    have er : remove Q (1 : Fin 2) v = four t y (X ∪ U) B := by
      funext j
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
      rcases this with rfl|rfl|rfl|rfl <;> simp [Q,four,remove,insert_diff nv]
    have b : Binding (four t y (X ∪ U) B) t y :=
      subbinding hr Subset.rfl (subset_insert _ _)
    have e := ih b (by
      rw [← er]
      intro card M x
      rw [← Shape32.removal_preserves ac hr 1 v (mem_insert_self _ _) dr, hv card M x])
      s (Laws.sep_subset f Subset.rfl (subset_insert _ _))
    apply GraphCond.PrunedBy.step _ (2 : Fin 3) v (mem_insert_self v B)
    · apply leave_step
      rw [insert_diff nv]
      exact leave_of_cut d s
    · have h : remove (roles t y X U (insert v B)) (2 : Fin 3) v = roles t y X U B := by
        funext j
        rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [roles,remove,insert_diff nv]
      rw [h]; exact e

theorem necessary_order (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (sp : R 2 = X ∪ U) (xu : Disjoint X U)
    (pre : t ∉ ancestors G (R 2 ∪ R 3))
    (nb : Disjoint (R 2) (ancestors G (R 3)))
    (ny : Disjoint X (ancestors (bar G {t}) {t,y}))
    (free : Disjoint (ancestors (under G X) U) (ancestors G (R 3)))
    (ex : DSep (under G X) X {t,y} (R 3 ∪ U)) : Shape32.H n G R := by
  have eq : R = four t y (X ∪ U) (R 3) := by
    funext j
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by revert j; decide
    rcases this with rfl|rfl|rfl|rfl <;> simp [four,hr.treatment,hr.outcome,sp]
  have b : Binding (four t y (X ∪ U) (R 3)) t y := eq ▸ hr
  have v : SetFormula.ValidAll (bar G X) (Shape32.F.bindSets (four t y (X ∪ U) (R 3))) t y := by
    intro card
    have e := (hv card).anti (cutSub G X)
    rw [eq] at e
    exact e
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have d : DSep (under (bar G {t}) X) X {t,y} (R 3 ∪ U) := by
    rw [cut_under]; exact sepSub (cutSub _ _) ex
  have n := avoid_sub pre (subset_union_right : R 3 ⊆ R 2 ∪ R 3)
  have xb := nb.mono_left (show X ⊆ R 2 by rw [sp]; exact subset_union_left)
  have f : DSep (bar G X) (X ∪ U) (R 3) ∅ := by
    have e := outer_free xb n free
    have p := Laws.sep_subset e Subset.rfl (subset_insert _ _)
    have s : Disjoint ({t} : Finset _) (ancestors (bar G X) (R 3 ∪ (X ∪ U) ∪ ∅)) := by
      rw [disjoint_singleton_left,union_empty,← sp,union_comm]
      exact fun h => pre (ancSub (cutSub G X) _ h)
    rw [← barbar] at p
    exact (unbar s p).symm
  have z := leave_all hG xu b v xb f (ends_by_order hG xu (by rwa [← sp]) ty
    (by rw [← sp]; simp [ya,yb]) (by rwa [← sp]) (by rwa [← sp]) ny free d)
  have he : X \ U = X := sdiff_eq_self_of_disjoint xu
  have hU : U ⊆ R 2 := by rw [sp]; exact subset_union_right
  apply GraphCond.Pruned.base
  refine Or.inr ⟨U,hU,?_,?_⟩
  · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,isolateSet,snoc4,
      hr.treatment,hr.outcome,sp,he,xu] using ex
  · have h : regroup ![[0],[1],[2],[4],[3]] (isolateSet R 0 U) = roles t y X U (R 3) := by
      funext j
      rcases five j with rfl|rfl|rfl|rfl|rfl <;>
        simp [regroup,roleUnion,isolateSet,snoc4,roles,hr.treatment,hr.outcome,sp,he,xu]
    rw [h]; exact z

/-- Directly shared ancestors select the part to exchange. Unbound
vertices and directed chains in the outer role are allowed. -/
theorem necessary_shared_input (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ct : Clear G (R 2 ∪ R 3) t)
    (nb : Disjoint (R 2) (ancestors G (R 3)))
    (ny : ∀ i ∈ R 2, ∀ b ∈ R 3, ∀ q, Reach (under G (R 2)) q i →
      Reach (under G (R 2)) q b → i ∉ ancestors (bar G {t}) {t,y}) : Shape32.H n G R := by
  classical
  let X := (R 2).filter fun i => ∃ b ∈ R 3, ∃ q,
    Reach (under G (R 2)) q i ∧ Reach (under G (R 2)) q b
  let U := R 2 \ X
  have xa : X ⊆ R 2 := filter_subset _ _
  have xu : Disjoint X U := disjoint_right.mpr fun _ m => (mem_sdiff.mp m).2
  have sp : R 2 = X ∪ U := (union_sdiff_of_subset xa).symm
  have ex := forced_exchange hG hr hv sp xu
    (under_active hr xa (fun i hi => (mem_filter.mp hi).2)) (clear_exchange ct sp)
  have n : Disjoint X (ancestors (bar G {t}) {t,y}) := by
    refine disjoint_left.mpr ?_
    intro i hi
    obtain ⟨b,hb,q,r,p⟩ := (mem_filter.mp hi).2
    exact ny _ (xa hi) b hb q r p
  apply necessary_order hG hr hv sp xu (clear_pre ct) nb n _ ex
  refine disjoint_left.mpr ?_
  intro q qu qb
  obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp qu
  obtain ⟨b,hb,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp qb
  have rb := reach_under_of_no_through (R 2) r (fun j hj g =>
    disjoint_left.mp nb hj ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hb,g.2⟩))
  obtain ⟨a,ha,w,z⟩ := first_in_set p (mem_sdiff.mp hi).1
  have k : (under (under G X) (R 2)).Sub (under G (R 2)) :=
    fun _ _ g => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp g).1).1,(mem_sdiff.mp g).2⟩
  have ax : a ∈ X := mem_filter.mpr ⟨ha,b,hb,q,reach_mono k w,rb⟩
  have e := reach_from_sink (fun _ g => (mem_sdiff.mp g).2 ax) z
  exact (mem_sdiff.mp hi).2 (e ▸ ax)

theorem necessary_nondirect (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ct : Clear G (R 2 ∪ R 3) t)
    (nb : Disjoint (R 2) (ancestors G (R 3)))
    (ny : Disjoint (R 2) (ancestors (bar G {t}) {t,y})) : Shape32.H n G R :=
  necessary_shared_input hG hr hv ct nb (fun _ h _ _ _ _ _ => disjoint_left.mp ny h)

/-- A residual instance must contain inner variables outside the
ancestral set that survives cutting outgoing arrows from A. The other
fields record tests which already force the requested criterion. -/
structure Unresolved (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop
    extends Residual.Remaining G t y A B where
  witness : ∃ b ∈ B, (¬ Reach (under G A) b t) ∧
    (Tip G (insert t (A ∪ B)) y b ∨
      ∃ h ∈ canopy G (insert t (A ∪ B)) y, Reach (under G (insert t (A ∪ B))) h b)
  zones : t ∉ ancestors G (A ∪ B) → Unshared G (A ∪ B) B t →
    ∃ h ∈ canopy G (insert t (A ∪ B)) y, h ∈ ancestors G (insert t (A ∪ B)) ∧
      ¬ Disjoint (band G (insert t (A ∪ B)) h) B
  noCut : ∀ K L, B = K ∪ L → Disjoint K L → DSep G {t} K (A ∪ L) →
    DSep G K L ∅ → ¬ L ⊆ ancestors (under G A) {t}
  downstream : Clear G (A ∪ B) t → Disjoint A (ancestors G B) →
    ∃ i ∈ A, ∃ b ∈ B, ∃ q, Reach (under G A) q i ∧ Reach (under G A) q b ∧
      i ∈ ancestors (bar G {t}) {t,y}
  test : ∀ i ∈ scope G (canopy G (insert t (A ∪ B)) y), i ∉ A → i ≠ t →
    DSep (under (eraseNodes G A) {t}) {i} {t} ∅
  noIndirect : ∀ a ∈ A, Reach (under G (A ∪ B)) t a →
    ∀ i ∈ A ∪ B, Tip G (insert t (A ∪ B)) y i → ¬ Reach G a i
  splitTest : ∀ K ⊆ B, ∀ L ⊆ B, DSep G {t} (B \ L) (A ∪ L) →
    DSep G {y} (B \ K) (insert t (A ∪ K)) → ¬ DSep G K L ∅
  firstStage : ∀ X U, A = X ∪ U → Disjoint X U →
    (∀ i ∈ X, ¬ DSep (under G X) {i} (insert t B) (A \ {i})) →
    DSep (under G X) X {t} (B ∪ U) → ¬ Middle G t y X U B

theorem necessary_of_unresolved
    (solve : ∀ n (G : Graph (Fin n)), Acyclic G →
      (∀ J : Graph (Fin n), J.Sub G → J ≠ G →
        ∀ (Q : Fin 4 → Finset (Fin n)) (s r : Fin n), Binding Q s r →
          SetFormula.ValidAll J (Shape32.F.bindSets Q) s r → Shape32.H n J Q) →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (Shape32.F.bindSets R) t y → Unresolved G t y (R 2) (R 3) →
        Shape32.H n G R) :
    Formula.SetNecessary Shape32.F Shape32.H := by
  apply Residual.necessary_of_remaining
  intro n G hG smaller R t y hr hv left
  by_contra fail
  apply fail
  refine solve n G hG smaller R t y hr hv
    ⟨left,downstream_witness hG hr hv rfl left.depY,?_,?_,?_,?_,?_,?_,?_⟩
  · intro pre up
    by_contra! no
    exact fail (necessary_zones hG hr hv rfl rfl pre up no)
  · exact fun _ _ sp d dt kl up => fail (necessary_cut hG hr hv sp d dt kl up)
  · intro ct nb
    by_contra no
    exact fail (necessary_shared_input hG hr hv ct nb
      (fun i hi b hb q p r m => no ⟨i,hi,b,hb,q,p,r,m⟩))
  · exact fun _ hp ia it => deleted_sep hG hr hv rfl hp ia it
  · exact fun _ a p _ i g => no_outer_first hG hr hv rfl a p i g
  · exact fun _ k _ l dt dy kl => fail (necessary_screens hG hr hv k l kl dt dy)
  · exact fun _ _ sp d a dt mid => fail (necessary_exchange hG hr hv sp d a dt mid)

end
end Normalized
end ProductAverage

namespace ProductAverage.Normalized.Ports
open Context
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
variable {n : ℕ} {G J : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
variable {R : Fin 4 → Finset (Fin n)} {m : ℕ}
variable {V H U : Finset (Fin n)} {h i j a : Fin n}
def Inner (G : Graph (Fin n)) (V B : Finset (Fin n)) (i : Fin n) :=
  i ∉ V ∧ ∃ h ∈ ancestors G V, i ∈ band G V h ∧ Disjoint (scope G (band G V h)) B

def Side (G : Graph (Fin n)) (V A B : Finset (Fin n)) (i : Fin n) :=
  i ∈ A ∨ Inner G V B i

theorem side_sep (ev : V = A ∪ B) (hx : ∀ i ∈ H, Inner G V B i) :
    DSep G H B A := by
  have sub : H ⊆ ancestors G V := by
    intro i hi
    obtain ⟨_,_,h,b,_⟩ := hx _ hi
    exact clan_sub h (in_band.mp b)
  apply sep_coloring (Inner G V B) hx (fun i hi h => h.1 (ev ▸ mem_union_right _ hi))
  intro c hc i hi ni j hj nj
  have ca : c ∈ ancestors G V := by
    apply back_prop G (H ∪ B ∪ A) (· ∈ ancestors G V) _ (fun _ ha _ e =>
      ancestors_parent_closed G _ ha e) c hc
    intro k hk
    rcases mem_union.mp hk with u|a
    · rcases mem_union.mp u with h|b
      · exact sub h
      exact seed_mem_ancestors _ _ (ev ▸ mem_union_right _ b)
    exact seed_mem_ancestors _ _ (ev ▸ mem_union_left _ a)
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) :
      Inner G V B k ↔ ∃ h ∈ ancestors G V, c ∈ band G V h ∧ Disjoint (scope G (band G V h)) B := by
    have eq (h) (nv : k ∉ V) : k ∈ band G V h ↔ c ∈ band G V h := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      rw [in_band,in_band]; exact clan_edge ca e nv
    constructor
    · rintro ⟨nv,h,ah,b,d⟩
      exact ⟨h,ah,(eq h nv).mp b,d⟩
    rintro ⟨h,ah,b,d⟩
    have nv : k ∉ V := by
      rw [ev]
      exact fun v => disjoint_left.mp d (in_scope.mpr ⟨_,b,hk⟩) ((mem_union.mp v).resolve_left nk)
    exact ⟨nv,h,ah,(eq h nv).mpr b,d⟩
  exact (aux i hi ni).trans (aux j hj nj).symm

theorem band_of_mem (ha : a ∈ band G V h) : band G V a = band G V h := by
  ext i; rw [in_band,in_band]
  have ah : Clan G V a h :=
    (in_band.mp ha (fun j => Clan G V j h) clan_self fun c hc p e np =>
      ⟨fun f P pc cl => f P ((cl c hc p e np).mpr pc) cl,
       fun f P pp cl => f P ((cl c hc p e np).mp pp) cl⟩)
  exact ⟨fun f P ph cl => f P (in_band.mp ha _ ph cl) cl,
    fun f P pa cl => f P (ah _ pa cl) cl⟩

theorem band_hit (hh : h ∈ ancestors G V) : ∃ a ∈ V, a ∈ band G V h := by
  rw [← cut_anc] at hh
  obtain ⟨a,ha,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
  have f (j) (p : Reach (under G V) h j) (q : Reach (under G V) j a) : Clan G V h j := by
    induction p with
    | refl => exact clan_self
    | tail p e ih =>
      obtain ⟨g,n⟩ := mem_sdiff.mp e
      exact (clan_edge ((mem_ancestors_iff_reaches G V _).mpr
        ⟨_,ha,reach_mono (sub_under _ _) q⟩) g n).mp (ih (q.head e))
  exact ⟨a,ha,in_band.mpr (f a r .refl)⟩

def MixedBand (G : Graph (Fin n)) (V A B : Finset (Fin n)) (h : Fin n) :=
  ¬ Disjoint (scope G (band G V h)) A ∧ ¬ Disjoint (scope G (band G V h)) B

def YInput (G : Graph (Fin n)) (V A B : Finset (Fin n)) (t y i : Fin n) :=
  i ∈ scope G (canopy G (insert t V) y) ∧ t ≠ i ∧ Side G V A B i

def TInput (G : Graph (Fin n)) (V A B : Finset (Fin n)) (t i : Fin n) :=
  Side G V A B i ∧ (i ∈ scope G (canopy G V t) ∨
    ∃ h ∈ canopy G V t, h ∈ ancestors G V ∧ MixedBand G V A B h ∧ i ∈ scope G (band G V h))

def Top (G : Graph (Fin n)) (V : Finset (Fin n)) (t y i : Fin n) :=
  i ∈ canopy G V t ∨ i ∈ canopy G (insert t V) y

def Zone (G : Graph (Fin n)) (V : Finset (Fin n)) (t y i : Fin n) :=
  Top G V t y i ∨ ∃ h, Top G V t y h ∧ h ∈ ancestors G V ∧ i ∈ band G V h

theorem head_top (hc : Top G V t y j) (e : i ∈ G j) (ni : i ∉ V) :
    Top G V t y i := by
  by_cases it : i = t
  · subst i; exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
  exact hc.imp (fun h => ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,ni⟩))
    (fun h => ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,by simp [ni,it]⟩))

theorem top_cover (hc : i ∈ ancestors G ({t,y} ∪ V)) :
    Top G V t y i ∨ i ∈ ancestors G V := by
  apply back_prop _ _ (fun i => Top G V t y i ∨ i ∈ ancestors G V) _ _ i hc
  · intro j hj
    rcases mem_union.mp hj with h|h
    · rcases mem_insert.mp h with rfl|e
      · exact Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)))
      obtain rfl := mem_singleton.mp e
      exact Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _)))
    exact Or.inr (seed_mem_ancestors _ _ h)
  intro j hj k e
  by_cases kv : k ∈ V
  · exact Or.inr (seed_mem_ancestors _ _ kv)
  exact hj.imp (fun h => head_top h e kv) (fun h => ancestors_parent_closed _ _ h e)

theorem zone_edge (hc : j ∈ ancestors G ({t,y} ∪ V)) (e : i ∈ G j)
    (ni : i ∉ V) : Zone G V t y i ↔ Zone G V t y j := by
  have top (h : Top G V t y j) := head_top h e ni
  rcases top_cover hc with h|h
  · exact iff_of_true (Or.inl (top h)) (Or.inl h)
  constructor
  · rintro (hi|⟨v,hv,av,bi⟩)
    · exact Or.inr ⟨i,hi,ancestors_parent_closed _ _ h e,
        in_band.mpr ((clan_edge h e ni).mp clan_self)⟩
    exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mp (in_band.mp bi))⟩
  rintro (hj|⟨v,hv,av,bj⟩)
  · exact Or.inl (top hj)
  exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mpr (in_band.mp bj))⟩

def An (J : Graph (Fin n)) (P : Fin n → Prop) (i : Fin n) :=
  ∃ a, P a ∧ Reach J i a

theorem an_self {P : Fin n → Prop} (hi : P i) : An G P i := ⟨_,hi,.refl⟩

theorem an_up {P : Fin n → Prop} (r : Reach G i j) (h : An G P j) : An G P i := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨_,ha,r.trans p⟩

theorem an_mono {P : Fin n → Prop} (s : J.Sub G) (h : An J P i) : An G P i := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨_,ha,reach_mono s p⟩

theorem sub_bar (G : Graph (Fin n)) (X : Finset (Fin n)) : (bar G X).Sub G := by
  intro i; unfold bar; split; exact empty_subset _; exact Subset.rfl

theorem bar_avoid {X : Finset (Fin n)} (e : i ∈ bar G X j) : j ∉ X := by
  intro h; simp [bar,h] at e

theorem anc_sub (s : J.Sub G) {X Z : Finset (Fin n)} (h : X ⊆ Z) :
    ancestors J X ⊆ ancestors G Z := by
  intro i hi
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,h hv,reach_mono s p⟩

theorem scope_band_self (G : Graph (Fin n)) (V : Finset (Fin n)) (i) :
    i ∈ scope G (band G V i) := self_scope (in_band.mpr clan_self)

theorem color_sep {X Y Z : Finset (Fin n)} (P Q : Fin n → Prop)
    (cp : ∀ i, P i → ∀ j ∈ G i, P j) (cq : ∀ i, Q i → ∀ j ∈ G i, Q j)
    (d : ∀ i, P i → Q i → False) (px : ∀ i ∈ X, P i) (qy : ∀ i ∈ Y, Q i)
    (z : ∀ i ∈ Z, P i ∨ Q i) : DSep G X Y Z := by
  apply sep_coloring P px (fun i h p => d i p (qy _ h))
  intro c hc i hi _ j hj _
  have f : P c ∨ Q c := by
    apply back_prop _ _ (fun i => P i ∨ Q i) _ _ c hc
    · intro k h
      rcases mem_union.mp h with x|x
      · exact (mem_union.mp x).imp (px _) (qy _)
      exact z k x
    exact fun i h j e => h.imp (fun p => cp _ p _ e) (fun q => cq _ q _ e)
  have aux (k) (h : k ∈ insert c (G c)) : P k ↔ P c := by
    rcases mem_insert.mp h with rfl|e
    · rfl
    exact ⟨fun p => f.resolve_right (fun q => d _ p (cq _ q _ e)),fun p => cp _ p _ e⟩
  exact (aux _ hi).trans (aux _ hj).symm

theorem no_emit (ac : Acyclic J) (no : a ∉ ancestors J H)
    (hc : i ∈ ancestors J (insert a H)) : a ∉ J i := by
  intro e
  obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hv with rfl|h
  · obtain ⟨k,f⟩ := ac
    exact (f _ _ e).not_ge (reach_rank f r)
  exact no ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,h,r.head e⟩)

theorem barrier {X Z : Finset (Fin n)} (ac : Acyclic G) (sub : J.Sub G)
    (av : a ∈ V) (ax : a ∉ X) (iv : X ∪ Z ⊆ V) (na : a ∉ ancestors J (X ∪ Z))
    (shield : ∀ c ∈ ancestors J (insert a (X ∪ Z)), c ∈ band G V a →
      ∀ i ∈ insert c (J c), i ∈ V → i ≠ a → i ∈ Z) :
    DSep J {a} X Z := by
  apply sep_coloring (fun i => i ∈ band G V a ∧ (i = a ∨ i ∉ V))
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨in_band.mpr clan_self,Or.inl rfl⟩
  · intro i hi p
    exact p.2.elim (ne_of_mem_of_not_mem hi ax) (fun n => n (iv (mem_union_left _ hi)))
  rw [union_assoc,singleton_union]
  intro c hc i hi ni j hj nj
  have cg := anc_sub sub (insert_subset av iv) hc
  have aux (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      (k ∈ band G V a ∧ (k = a ∨ k ∉ V)) ↔ c ∈ band G V a := by
    by_cases kv : k ∈ V
    · by_cases ka : k = a
      · subst k
        have e := (mem_insert.mp hk).resolve_right (no_emit (sub_ac ac sub) na hc)
        rw [← e]; simp
      exact iff_of_false (by simp [ka,kv]) (fun b => nk (shield _ hc b k hk kv ka))
    rw [or_iff_right (ne_of_mem_of_not_mem av kv).symm,and_iff_left kv]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    rw [in_band,in_band]; exact clan_edge cg (sub _ e) kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm


/-- Ancestry tests on the inputs of the outcome and treatment. -/
structure Plan (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) : Prop where
  ac : Acyclic G
  bind : Binding (four t y A B) t y
  eq : V = A ∪ B
  pure : ∀ i ∈ canopy G (insert t V) y, i ∈ ancestors G V →
    Disjoint (scope G (band G V i)) A ∨
    (Disjoint (scope G (band G V i)) B ∧ Disjoint (band G V i) (canopy G V t))
  apartY : ∀ i, An G (YInput G V B A t y) i → An G (YInput G V A B t y) i → False
  apartT : ∀ i, An G (YInput G V B A t y) i → An G (TInput G V B A t) i → False
  preY : ¬ An G (YInput G V A B t y) t
  preB : ¬ An G (YInput G V B A t y) t
  noBoth : ∀ i ∈ canopy G (insert t V) y, i ∉ canopy G V t

namespace Plan
variable (s : Plan G V t y A B)
include s
theorem ab : Disjoint A B := (apart s.bind).2.2.2.2.2
theorem nt : t ∉ V := by
  rw [s.eq]; exact fun h => (mem_union.mp h).elim (apart s.bind).2.1 (apart s.bind).2.2.1
theorem ny : y ∉ V := by
  rw [s.eq]; exact fun h => (mem_union.mp h).elim (apart s.bind).2.2.2.1 (apart s.bind).2.2.2.2.1
theorem yt : y ≠ t := (apart s.bind).1.symm
theorem av : A ⊆ V := by rw [s.eq]; exact subset_union_left
theorem bv : B ⊆ V := by rw [s.eq]; exact subset_union_right
theorem casesV (iv : i ∈ V) : i ∈ A ∨ i ∈ B := mem_union.mp (s.eq ▸ iv)
theorem top_out (top : Top G V t y i) : i ∉ V :=
  top.elim (hidden_top s.nt) (fun h v => hidden_top (by simp [s.ny,s.yt]) h (mem_insert_of_mem v))

abbrev Y (_s : Plan G V t y A B) := An G (YInput G V B A t y)
abbrev Z (_s : Plan G V t y A B) := An G (YInput G V A B t y)
abbrev T (_s : Plan G V t y A B) := An G (TInput G V B A t)
def Relevant (s : Plan G V t y A B) (i : Fin n) := s.Y i ∨ s.Z i
def Other (s : Plan G V t y A B) (i : Fin n) := s.Z i ∨ s.T i
theorem exclusive (p : s.Y i) (q : s.Other i) : False :=
  q.elim (s.apartY i p) (s.apartT i p)
theorem rel_up (r : Reach G i j) (q : s.Relevant j) : s.Relevant i := q.imp (an_up r) (an_up r)
theorem other_up (r : Reach G i j) (q : s.Other j) : s.Other i := q.imp (an_up r) (an_up r)
theorem pre (r : s.Relevant t) : False := r.elim s.preB s.preY

omit s in
def X (s : Plan G V t y A B) := by
  classical
  exact A.filter fun i => ¬s.Relevant i ∧ ¬ Zone G V t y i
def rem (s : Plan G V t y A B) := A \ s.X
omit s in
def K (s : Plan G V t y A B) := by
  classical
  exact B.filter s.Y
omit s in
def L (s : Plan G V t y A B) := by
  classical
  exact B.filter s.Other
def keep (s : Plan G V t y A B) := A ∪ (s.K ∪ s.L)
theorem x_iff : i ∈ s.X ↔ i ∈ A ∧ ¬s.Relevant i ∧ ¬ Zone G V t y i := by classical simp [X]
theorem k_iff : i ∈ s.K ↔ i ∈ B ∧ s.Y i := by classical simp [K]
theorem l_iff : i ∈ s.L ↔ i ∈ B ∧ s.Other i := by classical simp [L]
theorem xa : s.X ⊆ A := fun _ h => (s.x_iff.mp h).1
theorem kb : s.K ⊆ B := fun _ h => (s.k_iff.mp h).1
theorem lb : s.L ⊆ B := fun _ h => (s.l_iff.mp h).1
theorem split : s.X ∪ s.rem = A := union_sdiff_of_subset s.xa
theorem xu : Disjoint s.X s.rem := disjoint_right.mpr fun _ h => (mem_sdiff.mp h).2
theorem kl : Disjoint s.K s.L := disjoint_left.mpr fun _ h k =>
  s.exclusive (s.k_iff.mp h).2 (s.l_iff.mp k).2
theorem ind : DSep G s.K s.L ∅ :=
  color_sep s.Y s.Other (fun _ h _ e => an_up (.single e) h)
    (fun _ h _ e => s.other_up (.single e) h) (fun _ => s.exclusive)
    (fun _ h => (s.k_iff.mp h).2) (fun _ h => (s.l_iff.mp h).2) (by simp)
theorem keep_sub : s.keep ⊆ V := union_subset s.av ((union_subset s.kb s.lb).trans s.bv)
theorem ka : A ⊆ s.keep := subset_union_left
theorem X_sub : s.X ⊆ s.keep := s.xa.trans s.ka
theorem no_X (ix : i ∈ s.X) : ¬ Zone G V t y i := (s.x_iff.mp ix).2.2
theorem keep_B (bi : i ∈ B) : i ∈ s.keep ↔ s.Y i ∨ s.Other i := by
  simp [keep,s.k_iff,s.l_iff,disjoint_right.mp s.ab bi,bi]
theorem keep_rel (iv : i ∈ V) (r : s.Relevant i) : i ∈ s.keep := by
  rcases s.casesV iv with aa|bb
  · exact s.ka aa
  exact (s.keep_B bb).mpr (r.imp_right Or.inl)

theorem mix (zi : Zone G V t y i) (ai : i ∈ ancestors G V)
    (ba : a ∈ B) (as' : a ∈ scope G (band G V i))
    (aj : j ∈ A) (js : j ∈ scope G (band G V i)) : s.T a := by
  obtain ⟨h,top,ah,b⟩ : ∃ h, Top G V t y h ∧ h ∈ ancestors G V ∧ i ∈ band G V h :=
    zi.elim (fun z => ⟨_,z,ai,in_band.mpr clan_self⟩) id
  rw [band_of_mem b] at as' js
  have na : ¬ Disjoint (scope G (band G V h)) A := fun d => disjoint_left.mp d js aj
  have nb : ¬ Disjoint (scope G (band G V h)) B := fun d => disjoint_left.mp d as' ba
  rcases top with ht|hy
  · exact an_self ⟨Or.inl ba,Or.inr ⟨h,ht,ah,⟨nb,na⟩,as'⟩⟩
  exact (nb (((s.pure _ hy ah).resolve_left na).1)).elim

theorem yrel (iv : i ∈ V) (hc : j ∈ canopy G (insert t V) y) (e : i ∈ G j) :
    s.Relevant i := by
  have z := in_scope.mpr ⟨j,hc,mem_insert_of_mem e⟩
  have n := (ne_of_mem_of_not_mem iv s.nt).symm
  rcases s.casesV iv with aa|bb
  · exact Or.inr (an_self ⟨z,n,Or.inl aa⟩)
  exact Or.inl (an_self ⟨z,n,Or.inl bb⟩)

theorem top_keep (iv : i ∈ V) (hc : Top G V t y j) (e : i ∈ G j) : i ∈ s.keep := by
  rcases hc with f|g
  · rcases s.casesV iv with a|b
    · exact s.ka a
    exact (s.keep_B b).mpr (Or.inr (Or.inr (an_self
      ⟨Or.inl b,Or.inl (in_scope.mpr ⟨j,f,mem_insert_of_mem e⟩)⟩)))
  exact s.keep_rel iv (s.yrel iv g e)

theorem ctx_keep (iv : i ∈ V) (hj : j ∈ s.keep) (nj : j ∉ s.X)
    (r : Reach G i j) (si : i ∈ scope G (band G V j)) : i ∈ s.keep := by
  rcases s.casesV iv with a|b
  · exact s.ka a
  rcases s.casesV (s.keep_sub hj) with aa|bb
  · by_cases u : s.Relevant j
    · exact s.keep_rel iv (s.rel_up r u)
    have z : Zone G V t y j := by_contra fun n => nj (s.x_iff.mpr ⟨aa,u,n⟩)
    exact (s.keep_B b).mpr (Or.inr (Or.inr
      (s.mix z (seed_mem_ancestors _ _ (s.av aa)) b si aa (scope_band_self _ _ _))))
  exact (s.keep_B b).mpr (((s.keep_B bb).mp hj).imp (an_up r) (s.other_up r))
def ToContext (s : Plan G V t y A B) (i : Fin n) :=
  ∃ v ∈ s.keep, v ∉ s.X ∧ Reach G i v ∧ i ∈ band G V v

theorem ctx_anc (h : s.ToContext i) : i ∈ ancestors G V := by
  obtain ⟨v,k,_,r,_⟩ := h
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,s.keep_sub k,r⟩

theorem ctx_up (h : s.ToContext j) (e : i ∈ G j) :
    i ∈ s.keep ∨ (i ∉ V ∧ s.ToContext i) := by
  have ca := s.ctx_anc h
  obtain ⟨v,k,n,r,b⟩ := h
  by_cases iv : i ∈ V
  · exact Or.inl (s.ctx_keep iv k n (r.head e) (in_scope.mpr ⟨j,b,mem_insert_of_mem e⟩))
  exact Or.inr ⟨iv,v,k,n,r.head e,in_band.mpr ((clan_edge ca e iv).mpr (in_band.mp b))⟩

theorem ctx_start (h : i ∈ s.keep) (nx : i ∉ s.X) : s.ToContext i :=
  ⟨i,h,nx,.refl,in_band.mpr clan_self⟩

theorem classify (sub : J.Sub (bar G s.X)) (hi : i ∈ ancestors J ({t,y} ∪ s.keep)) :
    i ∈ s.keep ∨ Top G V t y i ∨ (i ∉ V ∧ s.ToContext i) := by
  apply back_prop J _ (fun i => i ∈ s.keep ∨ Top G V t y i ∨ (i ∉ V ∧ s.ToContext i)) _ _ i hi
  · intro k h
    rcases mem_union.mp h with h|h
    · right; left; rcases mem_insert.mp h with rfl|e
      · exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
      obtain rfl := mem_singleton.mp e
      exact Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))
    exact Or.inl h
  intro c hc k e
  have g := sub_bar _ _ _ (sub _ e)
  rcases hc with h|h|h
  · exact (s.ctx_up (s.ctx_start h (bar_avoid (sub _ e))) g).imp_right Or.inr
  · by_cases kv : k ∈ V
    · exact Or.inl (s.top_keep kv h g)
    exact Or.inr (Or.inl (head_top h g kv))
  exact (s.ctx_up h.2 g).imp_right Or.inr

theorem closed (iv : i ∈ V) (hi : i ∈ ancestors (bar G s.X) ({t,y} ∪ s.keep)) :
    i ∈ s.keep := by
  rcases s.classify (J := bar G s.X) (fun _ => Subset.rfl) hi with k|h|h
  · exact k
  · exact (s.top_out h iv).elim
  exact (h.1 iv).elim

theorem W1 :
    DSep (under G s.X) s.X {t,y} (V \ s.X) := by
  apply DSep.symm
  apply sep_coloring (fun i => Zone G V t y i ∧ i ∉ V)
  · intro k h; rcases mem_insert.mp h with rfl|e
    · exact ⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),s.nt⟩
    obtain rfl := mem_singleton.mp e
    exact ⟨Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))),s.ny⟩
  · exact fun i hi h => s.no_X hi h.1
  intro c hc i hi ni j hj nj
  have cg : c ∈ ancestors G ({t,y} ∪ V) := by
    refine anc_sub (sub_under _ _) ?_ hc
    exact union_subset (union_subset subset_union_left ((s.X_sub.trans s.keep_sub).trans subset_union_right))
      (sdiff_subset.trans subset_union_right)
  have aux (k) (hk : k ∈ insert c (under G s.X c)) (nk : k ∉ V \ s.X) :
      (Zone G V t y k ∧ k ∉ V) ↔ Zone G V t y c := by
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,fun v => nk (mem_sdiff.mpr ⟨v,fun x => s.no_X x z⟩)⟩⟩
    obtain ⟨e,nx⟩ := mem_sdiff.mp e
    have nv : k ∉ V := fun v => nk (mem_sdiff.mpr ⟨v,nx⟩)
    rw [and_iff_left nv]
    exact zone_edge cg e nv
  exact (aux _ hi ni).trans (aux _ hj nj).symm


def Glow (_s : Plan G V t y A B) (F : Finset (Fin n)) (P : Fin n → Prop) (i : Fin n) :=
  i ∈ F ∨ ∃ h ∈ F, h ∈ ancestors G V ∧ i ∈ band G V h ∧
    (Disjoint (scope G (band G V h)) A → P i)

theorem glow_edge (F : Finset (Fin n)) (P Q : Fin n → Prop)
    (up : ∀ i j, Reach G i j → P j → P i)
    (uq : ∀ i j, Reach G i j → Q j → Q i)
    (d : ∀ i, P i → Q i → False)
    (cv : ∀ i ∈ B, i ∈ s.keep → P i ∨ Q i)
    (init : ∀ i ∈ F, i ∈ ancestors G V → Disjoint (scope G (band G V i)) A → P i)
    (cj : s.ToContext j) (e : i ∈ G j) (ni : i ∉ V) :
    s.Glow F P i ↔ s.Glow F P j := by
  have aj := s.ctx_anc cj
  have ai := ancestors_parent_closed _ _ aj e
  have step (k) (ak : k ∈ ancestors G V) :
      s.Glow F P k ↔ ∃ h ∈ F, h ∈ ancestors G V ∧ k ∈ band G V h ∧
        (Disjoint (scope G (band G V h)) A → P k) :=
    ⟨fun x => x.elim (fun f => ⟨_,f,ak,in_band.mpr clan_self,init _ f ak⟩) id,Or.inr⟩
  rw [step i ai,step j aj]
  have b (h) : i ∈ band G V h ↔ j ∈ band G V h := by
    rw [in_band,in_band]; exact clan_edge aj e ni
  constructor
  · rintro ⟨h,hf,ah,bi,k⟩
    refine ⟨h,hf,ah,(b h).mp bi,fun z => ?_⟩
    obtain ⟨v,kv,_,r,bj⟩ := cj
    rw [← band_of_mem ((b h).mp bi),band_of_mem bj] at z
    have vb := (s.casesV (s.keep_sub kv)).resolve_left (disjoint_left.mp z (scope_band_self _ _ _))
    rw [← band_of_mem bj,band_of_mem ((b h).mp bi)] at z
    exact up _ _ r ((cv _ vb kv).resolve_right (fun u => d i (k z) (uq _ _ (r.head e) u)))
  rintro ⟨h,hf,ah,bj,k⟩
  exact ⟨h,hf,ah,(b h).mpr bj,fun z => up _ _ (.single e) (k z)⟩

theorem screen {F D Z : Finset (Fin n)} (u : Fin n) (P : Fin n → Prop)
    (uf : u ∈ F) (uv : u ∉ V) (dv : D ⊆ V)
    (sub : {u} ∪ D ∪ Z ⊆ {t,y} ∪ s.keep)
    (obs : ∀ i ∈ s.keep, i ∉ Z → i ∈ D)
    (adj : ∀ c ∈ ancestors (bar G s.X) ({u} ∪ D ∪ Z), ∀ i ∈ G c, i ∉ V → i ∉ Z →
       c ∉ s.X → (s.Glow F P i ↔ s.Glow F P c))
    (block : ∀ c, s.Glow F P c → ∀ i ∈ insert c (G c), i ∈ D → False) :
    DSep (bar G s.X) {u} D Z := by
  apply sep_coloring (fun i => s.Glow F P i ∧ i ∉ V)
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨Or.inl uf,uv⟩
  · exact fun i hi p => p.2 (dv hi)
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (bar G s.X c)) (nk : k ∉ Z) :
      (s.Glow F P k ∧ k ∉ V) ↔ s.Glow F P c := by
    have f (z : s.Glow F P c) : k ∉ V := by
      intro kv
      have m : k ∈ ancestors (bar G s.X) ({u} ∪ D ∪ Z) :=
        (mem_insert.mp hk).elim (fun e => e.symm ▸ hc) (ancestors_parent_closed _ _ hc)
      exact block c z k (mem_insert.mpr ((mem_insert.mp hk).imp_right (fun e => sub_bar _ _ _ e)))
        (obs _ (s.closed kv (Laws.ancestors_seed_mono _ sub m)) nk)
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    have g := sub_bar _ _ _ e
    exact ⟨fun z => (adj _ hc _ g z.2 nk (bar_avoid e)).mp z.1,
      fun z => ⟨(adj _ hc _ g (f z) nk (bar_avoid e)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem ti (tc : i ∈ canopy G V t) (ai : i ∈ ancestors G V)
    (d : Disjoint (scope G (band G V i)) A) : s.T i :=
  an_self ⟨Or.inr ⟨hidden_top s.nt tc,_,ai,in_band.mpr clan_self,d⟩,Or.inl (self_scope tc)⟩
theorem yi (yc : i ∈ canopy G (insert t V) y) (ai : i ∈ ancestors G V)
    (d : Disjoint (scope G (band G V i)) A) : s.Y i :=
  an_self ⟨self_scope yc,ne_of_mem_of_not_mem (mem_insert_self _ _)
    (hidden_top (by simp [s.ny,s.yt]) yc),Or.inr ⟨s.top_out (Or.inr yc),_,ai,in_band.mpr clan_self,d⟩⟩

theorem Wt : DSep (bar G s.X) {t} s.K (A ∪ s.L) := by
  have eq : {t} ∪ s.K ∪ (A ∪ s.L) = insert t s.keep := by
    rw [← singleton_union,keep]; ac_rfl
  apply s.screen (F := canopy G V t) t s.Other (seed_mem_ancestors _ _ (mem_singleton_self _))
    s.nt (s.kb.trans s.bv)
  · rw [eq]; simp
  · intro i hi; simp only [keep,mem_union] at hi ⊢; tauto
  · intro c hc k g nv _ nx
    have z : c ∈ s.keep ∨ c ∈ canopy G V t ∨ (c ∉ V ∧ s.ToContext c) := by
      rw [eq] at hc
      apply back_prop _ _ (fun i => i ∈ s.keep ∨ i ∈ canopy G V t ∨ (i ∉ V ∧ s.ToContext i)) _ _ c hc
      · intro i h; rcases mem_insert.mp h with rfl|h
        · exact Or.inr (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)))
        exact Or.inl h
      intro j hj k e
      have p := sub_bar _ _ _ e
      rcases hj with m|m|m
      · exact (s.ctx_up (s.ctx_start m (bar_avoid e)) p).imp_right Or.inr
      · by_cases kv : k ∈ V
        · exact Or.inl (s.top_keep kv (Or.inl m) p)
        exact Or.inr (Or.inl (ancestors_parent_closed _ _ m (mem_sdiff.mpr ⟨p,kv⟩)))
      exact (s.ctx_up m.2 p).imp_right Or.inr
    have edge := s.glow_edge (canopy G V t) s.Other s.Y (fun _ _ => s.other_up)
      (fun _ _ => an_up) (fun _ a b => s.exclusive b a)
      (fun _ b k => ((s.keep_B b).mp k).symm) (fun _ h m d => Or.inr (s.ti h m d)) (i := k) (j := c)
    rcases z with m|m|m
    · exact edge (s.ctx_start m nx) g nv
    · exact iff_of_true (Or.inl (ancestors_parent_closed _ _ m (mem_sdiff.mpr ⟨g,nv⟩))) (Or.inl m)
    exact edge m.2 g nv
  intro c z k e kk
  obtain ⟨kb,ky⟩ := s.k_iff.mp kk
  apply s.exclusive ky
  rcases z with m|⟨h,th,ah,bc,p⟩
  · exact Or.inr (an_self ⟨Or.inl kb,Or.inl (in_scope.mpr ⟨_,m,e⟩)⟩)
  by_cases d : Disjoint (scope G (band G V h)) A
  · exact s.other_up ((mem_insert.mp e).elim (fun r => r ▸ Relation.ReflTransGen.refl)
      (fun f => .single f)) (p d)
  exact Or.inr (an_self ⟨Or.inl kb,Or.inr ⟨h,th,ah,
    ⟨fun u => disjoint_left.mp u (in_scope.mpr ⟨_,bc,e⟩) kb,d⟩,in_scope.mpr ⟨_,bc,e⟩⟩⟩)

theorem dark (tc : i ∈ canopy G V t) : ¬ s.Glow (canopy G (insert t V) y) s.Y i := by
  rintro (yc|⟨h,yh,ah,b,p⟩)
  · exact s.noBoth _ yc tc
  have d := (s.pure _ yh ah).resolve_right (fun k => disjoint_left.mp k.2 b tc)
  exact s.apartT _ (p d) (s.ti tc (clan_sub ah (in_band.mp b)) (by rwa [band_of_mem b]))

theorem Wy : DSep (bar G s.X) {y} s.L (insert t (A ∪ s.K)) := by
  have eq : {y} ∪ s.L ∪ insert t (A ∪ s.K) = {t,y} ∪ s.keep := by
    rw [← singleton_union,← singleton_union t {y},keep]; ac_rfl
  apply s.screen (F := canopy G (insert t V) y) y s.Y
    (seed_mem_ancestors _ _ (mem_singleton_self _)) s.ny (s.lb.trans s.bv) eq.subset
  · intro i hi; simp only [keep,mem_union,mem_insert] at hi ⊢; tauto
  · intro c hc k g nv nz nx
    have edge := s.glow_edge (canopy G (insert t V) y) s.Y s.Other (fun _ _ => an_up)
      (fun _ _ => s.other_up) (fun _ => s.exclusive)
      (fun _ b => (s.keep_B b).mp) (fun _ => s.yi) (i := k) (j := c)
    rw [eq] at hc
    rcases s.classify (fun _ => Subset.rfl) hc with m|(m|m)|m
    · exact edge (s.ctx_start m nx) g nv
    · exact iff_of_false (s.dark (ancestors_parent_closed _ _ m (mem_sdiff.mpr ⟨g,nv⟩))) (s.dark m)
    · exact iff_of_true (Or.inl (ancestors_parent_closed _ _ m (mem_sdiff.mpr
        ⟨g,fun h => (mem_insert.mp h).elim (fun q => nz (mem_insert.mpr (Or.inl q))) nv⟩))) (Or.inl m)
    exact edge m.2 g nv
  intro c z k e kk
  obtain ⟨kb,ko⟩ := s.l_iff.mp kk
  refine s.exclusive ?_ ko
  rcases z with m|⟨h,yh,ah,bc,p⟩
  · exact an_self ⟨in_scope.mpr ⟨_,m,e⟩,(ne_of_mem_of_not_mem (s.bv kb) s.nt).symm,Or.inl kb⟩
  have d := (s.pure _ yh ah).resolve_right
    (fun u => disjoint_left.mp u.1 (in_scope.mpr ⟨_,bc,e⟩) kb)
  exact an_up ((mem_insert.mp e).elim (fun r => r ▸ Relation.ReflTransGen.refl)
    (fun f => .single f)) (p d)
structure Stage (s : Plan G V t y A B) (U : Finset (Fin n)) : Prop where
  lower : s.keep ⊆ U
  upper : U ⊆ V
  order : ∀ i ∈ V, i ∉ U → ∀ j ∈ U, j ∉ s.keep → ¬ Reach G i j

theorem stage_anc (q : s.Stage U) (iv : i ∈ V)
    (hi : i ∈ ancestors (bar G s.X) ({t,y} ∪ U)) : i ∈ U := by
  by_contra ni
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  have f (k : j ∈ {t,y} ∪ s.keep) := ni (q.lower (s.closed iv
    ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,k,p⟩)))
  rcases mem_union.mp hj with m|m
  · exact f (mem_union_left _ m)
  exact q.order _ iv ni _ m (fun h => f (mem_union_right _ h)) (reach_mono (sub_bar _ _) p)

theorem drop_inactive (q : s.Stage U) (q' : s.Stage (insert a U))
    (av : a ∈ V) (na : a ∉ U) (nz : ¬ Zone G V t y a) :
    DSep (bar G s.X) {t,y} {a} U := by
  apply sep_coloring (fun i => Zone G V t y i ∧ i ∉ V)
  · intro k h; rcases mem_insert.mp h with rfl|e
    · exact ⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),s.nt⟩
    obtain rfl := mem_singleton.mp e
    exact ⟨Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))),s.ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact fun h => nz h.1
  rw [union_assoc,singleton_union a,union_insert]
  intro c hc i hi ni j hj nj
  have no : a ∉ ancestors (bar G s.X) ({t,y} ∪ U) := fun h => na (s.stage_anc q av h)
  have sink := no_emit (sub_ac s.ac (sub_bar _ _)) no hc
  rw [← union_insert] at hc
  have cg := anc_sub (sub_bar _ _) (union_subset_union Subset.rfl q'.upper) hc
  have aux (k) (hk : k ∈ insert c (bar G s.X c)) (nk : k ∉ U) :
      (Zone G V t y k ∧ k ∉ V) ↔ Zone G V t y c := by
    have f (z : Zone G V t y c) : k ∉ V := by
      intro kv
      have h : k ∈ ancestors (bar G s.X) ({t,y} ∪ insert a U) := by
        rcases mem_insert.mp hk with rfl|e
        · exact hc
        exact ancestors_parent_closed _ _ hc e
      have e := (mem_insert.mp (s.stage_anc q' kv h)).resolve_right nk
      subst k
      have ec := (mem_insert.mp hk).resolve_right sink
      exact nz (ec.symm ▸ z)
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    have g := sub_bar _ _ _ e
    exact ⟨fun z => (zone_edge cg g z.2).mp z.1,fun z => ⟨(zone_edge cg g (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem stage_step (q : s.Stage U) (ne : U ≠ s.keep) :
    ∃ a ∈ U, a ∉ s.keep ∧ s.Stage (U.erase a) := by
  have h : (U \ s.keep).Nonempty := by
    obtain ⟨i,hi,k⟩ := not_subset.mp (show ¬ U ⊆ s.keep from fun e => ne (Subset.antisymm e q.lower))
    exact ⟨_,mem_sdiff.mpr ⟨hi,k⟩⟩
  obtain ⟨r,rk⟩ := s.ac
  obtain ⟨a,ha,mx⟩ := exists_max_image _ r h
  obtain ⟨au,ak⟩ := mem_sdiff.mp ha
  refine ⟨a,au,ak,⟨fun i hi => mem_erase.mpr ⟨ne_of_mem_of_not_mem hi ak,q.lower hi⟩,
    (erase_subset _ _).trans q.upper,?_⟩⟩
  intro i iv ni j hj jk p
  by_cases e : i = a
  · subst i
    exact (reach_rank_strict rk p (ne_of_mem_erase hj).symm).not_ge
      (mx j (mem_sdiff.mpr ⟨mem_of_mem_erase hj,jk⟩))
  exact q.order i iv (fun h => ni (mem_erase.mpr ⟨e,h⟩)) j (mem_of_mem_erase hj) jk p


theorem stage_own (q : s.Stage U) (bi : i ∈ B) (ni : i ∉ U)
    (bj : j ∈ B) (ju : j ∈ U) (r : Reach G i j) : False := by
  by_cases k : j ∈ s.keep
  · exact ni (q.lower ((s.keep_B bi).mpr (((s.keep_B bj).mp k).imp (an_up r) (s.other_up r))))
  exact q.order _ (s.bv bi) ni _ ju k r

theorem union_stage (q : s.Stage U) : A ∪ (B ∩ U) = U := by
  exact Subset.antisymm (union_subset (s.ka.trans q.lower) inter_subset_right)
    (fun i hi => mem_union.mpr ((s.casesV (q.upper hi)).imp_right fun b => mem_inter.mpr ⟨b,hi⟩))

theorem active_sep {D : Finset (Fin n)} (q : s.Stage U) (q' : s.Stage (insert a U))
    (aa : a ∈ B) (na : a ∉ U) (z : Zone G V t y a)
    (sub : J.Sub G) (da : D ⊆ A)
    (late : ∀ i ∈ B, i ∉ U → i ∉ ancestors J (D ∪ (B ∩ U))) :
    DSep J {a} D (B ∩ U) := by
  have av := s.bv aa
  have ev := seed_mem_ancestors G V av
  have nk : a ∉ s.keep := fun h => na (q.lower h)
  have d : Disjoint (scope G (band G V a)) A :=
    disjoint_left.mpr fun _ b ib => nk ((s.keep_B aa).mpr (Or.inr (Or.inr
      (s.mix z ev aa (scope_band_self _ _ _) ib b))))
  have dv := union_subset (da.trans s.av) (inter_subset_left.trans s.bv : B ∩ U ⊆ V)
  apply barrier s.ac sub av (fun h => disjoint_right.mp s.ab aa (da h)) dv (late a aa na)
  intro c hc bc k hk kv ne
  have ka := (s.casesV kv).resolve_left (disjoint_left.mp d (in_scope.mpr
    ⟨_,bc,mem_insert.mpr ((mem_insert.mp hk).imp_right fun e => sub _ e)⟩))
  have ku : k ∈ U := by
    by_contra nu
    have ha : k ∈ ancestors J (insert a (D ∪ (B ∩ U))) := by
      rcases mem_insert.mp hk with rfl|e
      · exact hc
      exact ancestors_parent_closed _ _ hc e
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ha
    rcases mem_insert.mp hv with rfl|v'
    · exact q'.order k kv (by simp [nu,ne]) _ (mem_insert_self _ _) nk (reach_mono sub p)
    exact late _ ka nu ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,v',p⟩)
  exact mem_inter.mpr ⟨ka,ku⟩

theorem drop (q : s.Stage U) (q' : s.Stage (insert a U)) (ab : a ∈ B) (na : a ∉ U) :
    Leave G t y s.X s.rem (B ∩ U) a := by
  by_cases z : Zone G V t y a
  case neg =>
    left
    rw [s.split,s.union_stage q]
    exact s.drop_inactive q q' (s.bv ab) na z
  let D := B ∩ U
  let E := s.X ∩ ancestors G D
  have own (i) (bi : i ∈ B) (ni : i ∉ U) : i ∉ ancestors G D := by
    intro h
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact s.stage_own q bi ni (mem_inter.mp hj).1 (mem_inter.mp hj).2 p
  right
  rw [s.split]
  refine ⟨DSep.symm (s.active_sep q q' ab na z (sub_bar _ _) Subset.rfl ?_),
    E,inter_subset_left,s.active_sep q q' ab na z (fun _ => Subset.rfl) (inter_subset_left.trans s.xa) ?_,
    disjoint_left.mpr (fun i h m => (mem_sdiff.mp h).2 (mem_inter.mpr ⟨(mem_sdiff.mp h).1,m⟩)),
    s.active_sep q q' ab na z (sub_bar _ _) (sdiff_subset.trans s.xa) ?_⟩
  · rw [s.union_stage q]
    exact fun i bi ni h => ni (s.stage_anc q (s.bv bi) (Laws.ancestors_seed_mono _ subset_union_right h))
  · intro i bi ni h
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    rcases mem_union.mp hj with e|d
    · obtain ⟨k,hk,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp (mem_inter.mp e).2
      exact own i bi ni ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,hk,p.trans r⟩)
    exact own i bi ni ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,d,p⟩)
  · intro i bi ni h
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    rcases mem_union.mp hj with x|d
    · rcases p.cases_tail with e|⟨_,_,e⟩
      · exact disjoint_right.mp s.ab bi (e.symm ▸ s.xa (mem_sdiff.mp x).1)
      exact bar_avoid e x
    exact own i bi ni ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,d,reach_mono (sub_bar _ _) p⟩)

theorem stage_done (q : s.Stage U)
    (final : SetFormula.ValidAll (bar G s.X)
        (Shape32.F.bindSets (four t y A (s.K ∪ s.L))) t y →
        H_1 n G (roles t y s.X s.rem (s.K ∪ s.L)))
    (v : SetFormula.ValidAll (bar G s.X) (Shape32.F.bindSets (four t y A (B ∩ U))) t y) :
    H_1 n G (roles t y s.X s.rem (B ∩ U)) := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases ne : U = s.keep
    · have e : B ∩ U = s.K ∪ s.L := by
        rw [ne,keep,inter_union_distrib_left,disjoint_iff_inter_eq_empty.mp s.ab.symm,
          empty_union,inter_eq_right.mpr (union_subset s.kb s.lb)]
      rw [e] at v ⊢; exact final v
    obtain ⟨a,au,nk,p⟩ := s.stage_step q ne
    have ab := (s.casesV (q.upper au)).resolve_left fun h => nk (s.ka h)
    have q' : s.Stage (insert a (U.erase a)) := by rwa [insert_erase au]
    have d := s.drop p q' ab (notMem_erase _ _)
    have e : (B ∩ U) \ {a} = B ∩ U.erase a := by ext; simp only [mem_inter,mem_sdiff,mem_erase,mem_singleton]; grind
    rw [← e] at d
    apply GraphCond.PrunedBy.step _ (2 : Fin 3) a (mem_inter.mpr ⟨ab,au⟩) (leave_step d)
    have h : remove (roles t y s.X s.rem (B ∩ U)) (2 : Fin 3) a =
        roles t y s.X s.rem (B ∩ U.erase a) := by
      funext j; rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [roles,remove,e]
    rw [h]
    apply ih _ (erase_ssubset au) p
    let Q := four t y A (B ∩ U)
    have hr : Binding Q t y := subbinding s.bind Subset.rfl inter_subset_left
    have dr : (Shape32.D 1).HoldsSets (bar G s.X) (isolateRole Q 1 a) := by
      apply (Shape32.dropB_iff _ hr _).mpr
      unfold Leave at d; rw [s.split] at d
      exact d.imp_right And.left
    have er : remove Q 1 a = four t y A (B ∩ U.erase a) := by
      funext j
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by revert j; decide) with rfl|rfl|rfl|rfl <;>
        simp [Q,four,remove,e]
    rw [← er]
    intro card M x
    rw [← Shape32.removal_preserves (sub_ac s.ac (cutSub _ _)) hr 1 a
      (mem_inter.mpr ⟨ab,au⟩) dr,v card M x]

/-- The last stage discards unneeded members of A, in reverse causal order.
Until all descendants of treatment are gone we only discard descendants. -/
structure Last (s : Plan G V t y A B) (H : Finset (Fin n)) : Prop where
  sub : H ⊆ A
  rel : ∀ i ∈ A, s.Relevant i → i ∈ H
  close : ∀ i ∈ A, i ∈ ancestors G H → i ∈ H
  post : t ∈ ancestors G H → ∀ i ∈ A, i ∉ H → Reach G t i

theorem krel (m : i ∈ ancestors G s.K) : s.Relevant i := by
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp m
  exact Or.inl (an_up p (s.k_iff.mp hj).2)

theorem ancY (iv : i ∈ V) (m : i ∈ ancestors (bar G {t}) {t,y}) : s.Relevant i := by
  have f : ∀ i ∈ ancestors (bar G {t}) {t,y},
      s.Relevant i ∨ i ∈ canopy G (insert t V) y ∨ i = t := by
    apply back_prop
    · intro j hj
      rcases mem_insert.mp hj with rfl|e
      · exact Or.inr (Or.inr rfl)
      obtain rfl := mem_singleton.mp e
      exact Or.inr (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)))
    intro c hc k e
    have g := sub_bar _ _ _ e
    rcases hc with h|h|h
    · exact Or.inl (s.rel_up (.single g) h)
    · by_cases kv : k ∈ V
      · exact Or.inl (s.yrel kv h g)
      by_cases kt : k = t
      · exact Or.inr (Or.inr kt)
      exact Or.inr (Or.inl (ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨g,by simp [kt,kv]⟩)))
    exact (bar_avoid e (mem_singleton.mpr h)).elim
  exact (f _ m).resolve_right fun h => h.elim (fun u => s.top_out (Or.inr u) iv)
    (ne_of_mem_of_not_mem iv s.nt)

theorem last_step (q : s.Last H) (ne : ∃ i ∈ H, ¬ s.Relevant i) :
    ∃ i ∈ H, ¬ s.Relevant i ∧ s.Last (H.erase i) ∧ i ∉ ancestors G (H.erase i) ∧
      (t ∉ ancestors G H ∨ Reach G t i) := by
  classical
  obtain ⟨r,rk⟩ := s.ac
  let E := H.filter fun i => ¬ s.Relevant i ∧ (t ∉ ancestors G H ∨ Reach G t i)
  have e : E.Nonempty := by
    by_cases t0 : t ∈ ancestors G H
    · obtain ⟨i,h,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp t0
      exact ⟨i,mem_filter.mpr ⟨h,fun u => s.pre (s.rel_up p u),Or.inr p⟩⟩
    obtain ⟨i,h,f⟩ := ne
    exact ⟨i,mem_filter.mpr ⟨h,f,Or.inl t0⟩⟩
  obtain ⟨a,ha,m⟩ := E.exists_max_image r e
  obtain ⟨ah,n,u⟩ := mem_filter.mp ha
  have na : a ∉ ancestors G (H.erase a) := by
    intro h
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact (m _ (mem_filter.mpr ⟨mem_of_mem_erase hi,fun z => n (s.rel_up p z),
      u.imp_right (fun g => g.trans p)⟩)).not_gt (reach_rank_strict rk p (ne_of_mem_erase hi).symm)
  refine ⟨a,ah,n,⟨(erase_subset _ _).trans q.sub,?_,?_,?_⟩,na,u⟩
  · intro i ia g; exact mem_erase.mpr ⟨by rintro rfl; contradiction,q.rel _ ia g⟩
  · intro i ia h
    exact mem_erase.mpr ⟨ne_of_mem_of_not_mem h na,
      q.close _ ia (Laws.ancestors_seed_mono _ (erase_subset _ _) h)⟩
  · intro ht i ia ni
    have j := Laws.ancestors_seed_mono _ (erase_subset _ _) ht
    by_cases h : i = a
    · subst i; exact u.resolve_left (not_not.mpr j)
    exact q.post j _ ia (fun k => ni (mem_erase.mpr ⟨h,k⟩))

theorem notAnc (n : ¬ s.Relevant a) (aa : a ∈ A) (no : a ∉ ancestors G H) :
    a ∉ ancestors (bar G {t}) ({t,y} ∪ (H ∪ s.K)) := by
  intro h
  obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  rcases mem_union.mp hi with k|k
  · exact n (s.ancY (s.av aa) ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,k,p⟩))
  rcases mem_union.mp k with r|r
  · exact no ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,r,reach_mono (sub_bar _ _) p⟩)
  exact n (Or.inl (an_up (reach_mono (sub_bar _ _) p) (s.k_iff.mp r).2))

theorem trimmed (q : s.Last H) (hc : i ∈ ancestors (bar G ((s.X ∩ H) ∪ {t}))
    ({t,y} ∪ (H ∪ s.K))) :
    i ∈ ancestors (bar G s.X) ({t,y} ∪ s.keep) ∧ (i ∈ A → i ∈ H) := by
  let J := bar G ((s.X ∩ H) ∪ {t})
  have sub : J.Sub (bar G {t}) := by unfold J; rw [union_comm,← barbar]; exact sub_bar _ _
  have k (i) (u : i ∈ ancestors J ({t,y} ∪ (H ∪ s.K))) (ia : i ∈ A) : i ∈ H := by
    by_contra ni
    exact s.notAnc (fun z => ni (q.rel i ia z)) ia (fun z => ni (q.close _ ia z)) (ancSub sub _ u)
  refine ⟨?_,k _ hc⟩
  suffices ∀ i ∈ ancestors J ({t,y} ∪ (H ∪ s.K)),
      i ∈ ancestors (bar G s.X) ({t,y} ∪ s.keep) ∧ i ∈ ancestors J ({t,y} ∪ (H ∪ s.K)) from
    (this _ hc).1
  apply back_prop
  · intro i hi
    exact ⟨seed_mem_ancestors _ _ (union_subset_union Subset.rfl
      (union_subset_union q.sub (subset_union_left : s.K ⊆ s.K ∪ s.L)) hi),seed_mem_ancestors _ _ hi⟩
  intro c hc i e
  have nx : c ∉ s.X := fun h => bar_avoid e (mem_union_left _ (mem_inter.mpr ⟨h,k _ hc.2 (s.xa h)⟩))
  exact ⟨ancestors_parent_closed _ _ hc.1 (by simpa [bar,nx] using sub_bar _ _ _ e),
    ancestors_parent_closed _ _ hc.2 e⟩

abbrev lit (s : Plan G V t y A B) := s.Glow (canopy G (insert t V) y) s.Y

theorem lit_edge (hc : j ∈ ancestors (bar G s.X) ({t,y} ∪ s.keep))
    (g : i ∈ G j) (nv : i ∉ V) (nz : i ≠ t) (nx : j ∉ s.X) : s.lit i ↔ s.lit j := by
  have edge := s.glow_edge (canopy G (insert t V) y) s.Y s.Other (fun _ _ => an_up)
    (fun _ _ => s.other_up) (fun _ => s.exclusive)
    (fun _ b => (s.keep_B b).mp) (fun _ => s.yi) (i := i) (j := j)
  rcases s.classify (fun _ => Subset.rfl) hc with m|(m|m)|m
  · exact edge (s.ctx_start m nx) g nv
  · exact iff_of_false (s.dark (ancestors_parent_closed _ _ m (mem_sdiff.mpr ⟨g,nv⟩))) (s.dark m)
  · exact iff_of_true (Or.inl (ancestors_parent_closed _ _ m (mem_sdiff.mpr
      ⟨g,fun h => (mem_insert.mp h).elim (fun q => nz q) nv⟩))) (Or.inl m)

  exact edge m.2 g nv

theorem lit_block (z : s.lit i) (e : j ∈ insert i (G i)) (kk : j ∈ s.L) : False := by
  obtain ⟨kb,ko⟩ := s.l_iff.mp kk
  refine s.exclusive ?_ ko
  rcases z with m|⟨h,yh,ah,bc,p⟩
  · exact an_self ⟨in_scope.mpr ⟨_,m,e⟩,(ne_of_mem_of_not_mem (s.bv kb) s.nt).symm,Or.inl kb⟩
  have d := (s.pure _ yh ah).resolve_right
    (fun u => disjoint_left.mp u.1 (in_scope.mpr ⟨_,bc,e⟩) kb)
  exact an_up ((mem_insert.mp e).elim (fun r => r ▸ Relation.ReflTransGen.refl)
    (fun f => .single f)) (p d)

theorem trimmed_dark (q : s.Last H) (ah : a ∈ H) (n : ¬ s.Relevant a)
    (na : a ∉ ancestors G (H.erase a)) (d : ¬ s.lit a) :
    DSep (bar G ((s.X ∩ H) ∪ {t})) {y} {a} (insert t (H.erase a ∪ s.K)) := by
  let J := bar G ((s.X ∩ H) ∪ {t})
  have aa := q.sub ah
  have sub : J.Sub (bar G {t}) := by unfold J; rw [union_comm,← barbar]; exact sub_bar _ _
  have no : a ∉ ancestors J ({t,y} ∪ (H.erase a ∪ s.K)) :=
    fun h => s.notAnc n aa na (ancSub sub _ h)
  have eq : {y} ∪ {a} ∪ insert t (H.erase a ∪ s.K) = {t,y} ∪ (H ∪ s.K) := by
    rw [← singleton_union,← singleton_union t {y}]
    conv_rhs => rw [← insert_erase ah]
    rw [← singleton_union a]
    ac_rfl
  apply sep_coloring (fun i => s.lit i ∧ i ∉ V)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)),s.ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact fun h => d h.1
  rw [eq]
  intro c hc i hi ni j hj nj
  have sink : a ∉ J c := by
    apply no_emit (sub_ac s.ac (sub_bar _ _)) no
    rwa [← union_insert,← insert_union,insert_erase ah]
  have aux (k) (hk : k ∈ insert c (J c)) (nk : k ∉ insert t (H.erase a ∪ s.K)) :
      (s.lit k ∧ k ∉ V) ↔ s.lit c := by
    have h : k ∈ ancestors J ({t,y} ∪ (H ∪ s.K)) :=
      (mem_insert.mp hk).elim (fun e => e.symm ▸ hc) (ancestors_parent_closed _ _ hc)
    have f (z : s.lit c) : k ∉ V := by
      intro kv
      have r := s.trimmed q h
      rcases mem_union.mp (s.closed kv r.1) with ka|u
      · have e : k = a := by_contra fun ne => nk (mem_insert_of_mem
          (mem_union_left _ (mem_erase.mpr ⟨ne,r.2 ka⟩)))
        subst k
        exact d (((mem_insert.mp hk).resolve_right sink).symm ▸ z)
      exact s.lit_block z (mem_insert.mpr ((mem_insert.mp hk).imp_right fun e => sub_bar _ _ _ e))
        ((mem_union.mp u).resolve_left (fun e => nk (mem_insert_of_mem (mem_union_right _ e))))
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    have r := s.trimmed q hc
    have nx : c ∉ s.X := fun u => bar_avoid e (mem_union_left _ (mem_inter.mpr ⟨u,r.2 (s.xa u)⟩))
    have step := fun nv => s.lit_edge r.1 (sub_bar _ _ _ e) nv
      (fun p => nk (mem_insert.mpr (Or.inl p))) nx
    exact ⟨fun z => (step z.2).mp z.1,fun z => ⟨(step (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem lit_pure (aa : a ∈ A) (z : s.lit a) :
    Disjoint (scope G (band G V a)) B ∧ Disjoint (band G V a) (canopy G V t) := by
  rcases z with m|⟨h,yh,ah,b,_⟩
  · exact (s.top_out (Or.inr m) (s.av aa)).elim
  rw [band_of_mem b]
  exact (s.pure _ yh ah).resolve_left (fun d => disjoint_left.mp d (self_scope b) aa)

theorem extend_band (aa : a ∈ A) (z : s.lit a) :
    band G (insert t V) a ⊆ band G V a := by
  have d := (s.lit_pure aa z).2
  intro k hk
  refine in_band.mp hk (· ∈ band G V a) (in_band.mpr clan_self) ?_
  intro c hc p e np
  have nv : p ∉ V := fun h => np (mem_insert_of_mem h)
  rcases anc_piece hc with m|m
  · exact iff_of_false (disjoint_right.mp d (ancestors_parent_closed _ _ m (mem_sdiff.mpr ⟨e,nv⟩)))
      (disjoint_right.mp d m)
  rw [in_band,in_band]; exact clan_edge m e nv

theorem lit_outer (q : s.Last H) (ah : a ∈ H) (na : a ∉ ancestors G (H.erase a))
    (z : s.lit a) (X U : Finset (Fin n)) (e : H.erase a = X ∪ U) (xs : X ⊆ s.X) :
    DSep (under G X) {a} X U := by
  have aa := q.sub ah
  have d := (s.lit_pure aa z).1
  have nx : a ∉ X := by rw [e] at na; exact fun h => na (seed_mem_ancestors _ _ (mem_union_left _ h))
  have f : X ∪ U ⊆ V := by rw [← e]; exact (erase_subset _ _).trans (q.sub.trans s.av)
  apply barrier s.ac (sub_under _ _) (s.av aa) nx f (by rw [← e]; exact fun h => na (ancSub (sub_under _ _) _ h))
  intro c hc bc k hk kv ne
  have ka := (s.casesV kv).resolve_right (disjoint_left.mp d (in_scope.mpr
    ⟨_,bc,mem_insert.mpr ((mem_insert.mp hk).imp_right fun p => sub_under _ _ _ p)⟩))
  have m : k ∈ ancestors (under G X) (insert a (X ∪ U)) :=
    (mem_insert.mp hk).elim (fun h => h.symm ▸ hc) (ancestors_parent_closed _ _ hc)
  rw [← e,insert_erase ah] at m
  have ku := mem_erase.mpr ⟨ne,q.close k ka (ancSub (sub_under _ _) _ m)⟩
  rw [e] at ku
  apply (mem_union.mp ku).resolve_left
  intro kx
  rcases mem_insert.mp hk with rfl|p
  · apply s.no_X (xs kx)
    rcases z with m|⟨h,yh,ah,b,_⟩
    · exact (s.top_out (Or.inr m) (s.av aa)).elim
    exact Or.inr ⟨_,Or.inr yh,ah,by rwa [band_of_mem b] at bc⟩
  exact (mem_sdiff.mp p).2 kx

theorem lit_inner (q : s.Last H) (ah : a ∈ H) (n : ¬ s.Relevant a)
    (na : a ∉ ancestors G (H.erase a)) (z : s.lit a)
    (sub : J.Sub G)
    (tt : J t = ∅ ∨ (Reach G t a ∧ t ∈ ancestors G H)) :
    DSep J {a} (insert t s.K) (H.erase a) := by
  have aa := q.sub ah
  have d := s.lit_pure aa z
  have at' := ne_of_mem_of_not_mem (s.av aa) s.nt
  have ab := disjoint_left.mp s.ab aa
  have ap : ∀ i ∈ A, Reach J i t → i ∈ H := by
    intro i ia p
    have ne := ne_of_mem_of_not_mem (s.av ia) s.nt
    rcases tt with rt|u
    · exact (ne (SetTools.root_source rt p)).elim
    by_contra ni
    obtain ⟨r,f⟩ := s.ac
    exact (reach_rank_strict f (reach_mono sub p) ne).not_ge (reach_rank f (q.post u.2 i ia ni))
  have no : ¬ Reach J a t := by
    intro p
    rcases tt with rt|u
    · exact at' (SetTools.root_source rt p)
    obtain ⟨r,f⟩ := s.ac
    exact (reach_rank_strict f (reach_mono sub p) at').not_ge (reach_rank f u.1)
  have av : a ∈ insert t V := mem_insert_of_mem (s.av aa)
  have f := (erase_subset a H).trans (q.sub.trans s.av)
  have iv : insert t s.K ∪ H.erase a ⊆ insert t V := by
    rw [insert_union]; exact insert_subset_insert _ (union_subset (s.kb.trans s.bv) f)
  apply barrier s.ac sub av (by simp [at',show a ∉ s.K from fun h => ab (s.kb h)]) iv
  · intro h
    obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    rcases mem_union.mp hi with m|m
    · rcases mem_insert.mp m with rfl|m
      · exact no p
      exact n (Or.inl (an_up (reach_mono sub p) (s.k_iff.mp m).2))
    exact na ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,m,reach_mono sub p⟩)
  intro c hc bc k hk kv ne
  have b := s.extend_band aa z bc
  have kg := mem_insert.mpr ((mem_insert.mp hk).imp_right fun p => sub _ p)
  have v : k ∈ V := by
    rcases mem_insert.mp kv with kt|v
    · subst k
      have h : t ∈ band G V a := by
        rcases mem_insert.mp kg with rfl|e
        · exact b
        exact in_band.mpr ((clan_edge (clan_sub (seed_mem_ancestors _ _ (s.av aa))
          (in_band.mp b)) e s.nt).mpr (in_band.mp b))
      exact (disjoint_left.mp d.2 h (seed_mem_ancestors _ _ (mem_singleton_self _))).elim
    exact v
  have ka := (s.casesV v).resolve_right (disjoint_left.mp d.1 (in_scope.mpr ⟨_,b,kg⟩))
  have m : k ∈ ancestors J (insert a (insert t s.K ∪ H.erase a)) :=
    (mem_insert.mp hk).elim (fun u => u.symm ▸ hc) (ancestors_parent_closed _ _ hc)
  rw [union_comm,← insert_union,insert_erase ah] at m
  obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp m
  refine mem_erase.mpr ⟨ne,?_⟩
  rcases mem_union.mp hi with u|u
  · exact q.close _ ka ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,u,reach_mono sub p⟩)
  rcases mem_insert.mp u with rfl|u
  · exact ap _ ka p
  exact q.rel _ ka (Or.inl (an_up (reach_mono sub p) (s.k_iff.mp u).2))

def J0 (s : Plan G V t y A B) := bar G (s.X ∪ {t})
theorem jsub : s.J0.Sub (bar G ((s.X ∩ H) ∪ {t})) := by
  intro i
  unfold J0 bar
  split
  · exact empty_subset _
  next p =>
    rw [ite_eq_right (fun h => p (union_subset_union inter_subset_left Subset.rfl h))]
theorem end_step (q : s.Last H) (ah : a ∈ H) (nr : ¬ s.Relevant a)
    (na : a ∉ ancestors G (H.erase a)) (post : t ∉ ancestors G H ∨ Reach G t a) :
    ((ProductAverage.D 0).HoldsSets s.J0 (isolateRole (four t y H s.K) 0 a)) ∧
    (Ends G t y (s.X ∩ H.erase a) (H.erase a \ s.X) s.K →
     Ends G t y (s.X ∩ H) (H \ s.X) s.K) := by
  have b : Binding (four t y H s.K) t y := subbinding s.bind q.sub s.kb
  have av := s.av (q.sub ah)
  let X := s.X ∩ H
  let U := H \ s.X
  let J := bar G (X ∪ {t})
  have dark := fun h => s.trimmed_dark q ah nr na h
  have lit := fun z => s.lit_inner q ah nr na z (sub_bar G (X ∪ {t})) (Or.inl (by simp [bar]))
  constructor
  · apply (ProductAverage.dropA_iff _ b _).mpr
    change DSep s.J0 (insert t s.K) {a} (H \ {a}) ∨ DSep s.J0 {y} {a} (insert t ((H \ {a}) ∪ s.K))
    rw [← erase_eq]
    by_cases z : s.lit a
    · exact Or.inl (sepSub s.jsub (lit z).symm)
    exact Or.inr (sepSub s.jsub (dark z))
  intro ih
  by_cases ax : a ∈ s.X
  · have hx : a ∈ X := mem_inter.mpr ⟨ax,ah⟩
    have nx : ¬ s.lit a := by
      rintro (m|⟨i,hy,ai,ba,_⟩)
      · exact s.top_out (Or.inr m) av
      exact s.no_X ax (Or.inr ⟨_,Or.inr hy,ai,ba⟩)
    have e : X \ {a} = s.X ∩ H.erase a := by ext; simp [X]; grind
    have f : X \ {a} ∪ (U ∪ s.K) = H.erase a ∪ s.K := by
      ext; simp [X,U]; grind
    have m : DSep J {y} {a} (insert t (X \ {a} ∪ (U ∪ s.K))) := by rw [f]; exact dark nx
    apply GraphCond.PrunedBy.step _ (0 : Fin 3) a hx
    · apply Or.inl
      have nu : a ∉ ancestors G U := avoid_sub na (fun i h => mem_erase.mpr
        ⟨ne_of_mem_of_not_mem hx (show i ∉ X from fun b => (mem_sdiff.mp h).2 (mem_inter.mp b).1) |>.symm,
          (mem_sdiff.mp h).1⟩)
      have nk : a ∉ ancestors G s.K := fun h => nr (s.krel h)
      change a ∈ s.X ∩ H at hx
      unfold U at nu
      simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,isolateRole,remove,snoc5,J,
        insert_eq_of_mem hx,insert_comm,X,U,nu,nk] using m
    have er : remove (roles t y X U s.K) (0 : Fin 3) a =
        roles t y (s.X ∩ H.erase a) (H.erase a \ s.X) s.K := by
      have r : H.erase a \ s.X = U := by ext; simp [U]; grind
      rw [r]
      funext j; rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [remove,roles,e]
    rw [er]; exact ih
  have hu : a ∈ U := mem_sdiff.mpr ⟨ah,ax⟩
  have f : H.erase a = X ∪ (U \ {a}) := by ext; simp [X,U]; grind
  apply GraphCond.PrunedBy.step _ (1 : Fin 3) a hu
  · by_cases z : s.lit a
    · have k := s.lit_outer q ah na z X (U \ {a}) f inter_subset_left
      have g := lit z
      rw [show insert t s.K = s.K ∪ {t} by simp,f] at g
      have l : DSep J {a} s.K (X ∪ (U \ {a} ∪ {t})) := by
        rw [← union_assoc,union_comm]; exact weak_union g
      have r : (t ∉ ancestors G (U \ {a}) ∧ t ∉ ancestors G {a}) ∨
          DSep (bar G X) {a} {t} (X ∪ (U \ {a})) := by
        by_cases nt : t ∉ ancestors G H
        · exact Or.inl ⟨avoid_sub nt (sdiff_subset.trans (sdiff_subset : U ⊆ H)),
            avoid_sub nt (singleton_subset_iff.mpr ah)⟩
        have j := s.lit_inner q ah nr na z (sub_bar G X)
          (Or.inr ⟨post.resolve_left nt,by simpa using nt⟩)
        rw [f] at j
        exact Or.inr (Laws.sep_subset j Subset.rfl (by simp))
      apply Or.inr
      simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,isolateRole,remove,snoc5,J,X,U]
        using And.intro k (And.intro r l)
    apply Or.inl
    have g := dark z
    rw [f,union_assoc] at g
    simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,roles,isolateRole,remove,snoc5] using g
  have er : remove (roles t y X U s.K) (1 : Fin 3) a =
      roles t y (s.X ∩ H.erase a) (H.erase a \ s.X) s.K := by
    have e : X = s.X ∩ H.erase a := by ext; simp [X]; grind
    have r : H.erase a \ s.X = U \ {a} := by ext; simp [U]; grind
    rw [r,← e]
    funext j; rcases five j with rfl|rfl|rfl|rfl|rfl <;> simp [remove,roles]
  rw [er]; exact ih

theorem ends (q : s.Last H) (m : Average s.J0 t y H s.K) :
    Ends G t y (s.X ∩ H) (H \ s.X) s.K := by
  have ac := sub_ac s.ac (sub_bar G (s.X ∪ {t}))
  induction H using Finset.strongInduction with
  | H H ih =>
    have b : Binding (four t y H s.K) t y := subbinding s.bind q.sub s.kb
    by_cases ne : ∃ i ∈ H, ¬ s.Relevant i
    · obtain ⟨a,ah,n,p,f,u⟩ := s.last_step q ne
      obtain ⟨d,h⟩ := s.end_step q ah n f u
      apply h
      apply ih _ (erase_ssubset ah) p
      simpa [four,remove,erase_eq,J0] using average_drop ac b m 0 a ah d
    have r (i) (hi : i ∈ H) : s.Relevant i := by_contra (fun n => ne ⟨i,hi,n⟩)
    have dis : Disjoint s.X H := disjoint_right.mpr fun i h x => (s.x_iff.mp x).2.1 (r _ h)
    rw [disjoint_iff_inter_eq_empty.mp dis,sdiff_eq_self_of_disjoint dis.symm]
    have pre : t ∉ ancestors G (H ∪ s.K) := by
      intro z
      obtain ⟨i,hi,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp z
      exact s.pre (s.rel_up p ((mem_union.mp hi).elim (r i) (fun k => Or.inl (s.k_iff.mp k).2)))
    have no : Disjoint s.X (ancestors (bar G {t}) ({t,y} ∪ (H ∪ s.K))) := by
      refine disjoint_left.mpr ?_
      intro i hi
      exact s.notAnc (s.x_iff.mp hi).2.1 (s.xa hi) (fun z => disjoint_left.mp dis hi
        (q.close _ (s.xa hi) z))
    apply root_project ac (by simp [bar]) b m pre
    intro T Y Z incl d
    rw [union_comm,← barbar] at d
    exact unbar (no.mono_right (Laws.ancestors_seed_mono _ incl)) d

theorem finish (hv : SetFormula.ValidAll (bar G s.X)
    (Shape32.F.bindSets (four t y A (s.K ∪ s.L))) t y) :
    H_1 n G (roles t y s.X s.rem (s.K ∪ s.L)) := by
  have ac := sub_ac s.ac (cutSub G s.X)
  have b : Binding (four t y A (s.K ∪ s.L)) t y := subbinding s.bind Subset.rfl (union_subset s.kb s.lb)
  have eq := fun {card : Fin n → ℕ} (M : Model (bar G s.X) (fun i => Fin (card i))) =>
    cancel_split ac b rfl s.kl s.Wt s.Wy (sepSub (cutSub _ _) s.ind) M
  have m : Average (bar G s.X) t y A s.K := by
    intro card M x
    have e := hv card M x
    rw [eval_shape b] at e
    exact (congrFun (eq M).1 x).symm.trans e
  have p : Average (bar G s.X) t y A (s.K ∪ s.L) :=
    fun card M x => (congrFun (eq M).2 x).trans (m card M x)
  have hd := ProductAverage.backdoor ac b (product_valid b p) rfl
  have mm := average_sub m (cutSub _ {t})
  rw [barbar] at mm
  have endp := s.ends (H := A) ⟨Subset.rfl,fun _ h _ => h,fun _ h _ => h,
    fun _ _ h n => (n h).elim⟩ mm
  rw [inter_eq_left.mpr s.xa] at endp
  exact middle_split s.kl (by rw [s.split]; exact hd) (by rw [s.split]; exact s.Wt)
    (by rw [s.split]; exact s.Wy) s.ind endp

theorem solve (hr : Binding R t y) (ea : R 2 = A) (eb : R 3 = B)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y) : Shape32.H n G R := by
  have h : R = four t y A B := by
    funext i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by revert i; decide) with rfl|rfl|rfl|rfl <;>
      simp [four,hr.treatment,hr.outcome,ea,eb]
  have v : SetFormula.ValidAll (bar G s.X) (Shape32.F.bindSets (four t y A (B ∩ V))) t y := by
    rw [inter_eq_left.mpr s.bv,← h]
    exact fun card => (hv card).anti (cutSub _ _)
  have e := s.stage_done (U := V) ⟨s.keep_sub,Subset.rfl,fun _ m n => (n m).elim⟩ s.finish v
  rw [inter_eq_left.mpr s.bv] at e
  have ex := s.W1
  have g : V \ s.X = B ∪ s.rem := by
    conv_lhs => lhs; rw [s.eq]
    rw [union_sdiff_distrib,sdiff_eq_self_of_disjoint (s.ab.symm.mono_right s.xa),union_comm]; rfl
  rw [g] at ex
  have he : A \ s.rem = s.X := by
    conv_lhs => lhs; rw [← s.split]
    rw [union_sdiff_distrib,sdiff_self,bot_eq_empty,union_empty,sdiff_eq_self_of_disjoint s.xu]
  apply GraphCond.Pruned.base
  refine Or.inr ⟨s.rem,show s.rem ⊆ R 2 by rw [ea]; exact sdiff_subset,?_,?_⟩
  · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,isolateSet,snoc4,
      hr.treatment,hr.outcome,ea,eb,he] using ex
  have f : regroup ![[0],[1],[2],[4],[3]] (isolateSet R 0 s.rem) = roles t y s.X s.rem B := by
    funext j
    rcases five j with rfl|rfl|rfl|rfl|rfl <;>
      simp [regroup,roleUnion,isolateSet,snoc4,roles,hr.treatment,hr.outcome,ea,eb,he]
  rw [f]; exact e
end Plan

theorem to_larger_band (nt : t ∉ band G V h) :
    band G V h ⊆ band G (insert t V) h := by
  intro i hi
  apply in_band.mpr
  refine in_band.mp hi (fun k => k ∈ band G V h → Clan G (insert t V) h k)
    (fun _ => clan_self) ?_ hi
  intro c hc p e np
  have eq : p ∈ band G V h ↔ c ∈ band G V h := by rw [in_band,in_band]; exact clan_edge hc e np
  have ed (b : p ∈ band G V h) := clan_edge (h := h)
    (Laws.ancestors_seed_mono _ (subset_insert t V) hc) e
    (show p ∉ insert t V by simp [np,ne_of_mem_of_not_mem b nt])
  exact ⟨fun f b => (ed (eq.mpr b)).mp (f (eq.mpr b)),fun f b => (ed b).mpr (f (eq.mp b))⟩

theorem scope_sub {D : Finset (Fin n)} (d : H ⊆ D) : scope G H ⊆ scope G D := by
  intro i h; obtain ⟨j,hj,e⟩ := in_scope.mp h
  exact in_scope.mpr ⟨j,d hj,e⟩

theorem ht_in (tc : i ∈ canopy G V t) (it : i ∈ band G V h) :
    t ∈ band G (insert t V) h ∨ t ∈ band G V h := by
  by_cases u : t ∈ band G V h
  · exact Or.inr u
  left
  have p := (mem_ancestors_singleton_iff _ _ _).mp tc
  have k (j) (q : Reach (under G V) i j) (r : Reach (under G V) j t) :
      j ∈ band G (insert t V) h ∨ t ∈ band G (insert t V) h := by
    induction q with
    | refl => exact Or.inl (to_larger_band u it)
    | @tail a b p e ih =>
      rcases ih (r.head e) with m|m
      · by_cases at' : a = t
        · exact Or.inr (at' ▸ m)
        exact Or.inl (in_band.mpr ((clan_edge
          ((mem_ancestors_iff_reaches _ _ _).mpr ⟨t,mem_insert_self _ _,reach_mono (sub_under _ _) r⟩)
          (mem_sdiff.mp e).1 (by simp [at',(mem_sdiff.mp e).2])).mp (in_band.mp m)))
      exact Or.inr m
  exact (k _ p .refl).elim id id

theorem y_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y) (ev : V = R 2 ∪ R 3)
    (yc : h ∈ canopy G (insert t V) y) (ha : h ∈ ancestors G V)
    (nt : t ∉ band G V h) :
    Disjoint (scope G (band G V h)) (R 2) ∨
      (Disjoint (scope G (band G V h)) (R 3) ∧ Disjoint (band G V h) (canopy G V t)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ insert t V := by simp [ev,ty.symm,ya,yb]
  have ev' : insert t V = insert t (R 2 ∪ R 3) := by rw [ev]
  have sub := to_larger_band nt
  have scope' := scope_sub (G := G) sub
  have hh := Laws.ancestors_seed_mono _ (subset_insert t V) ha
  have second (d : Disjoint (scope G (band G (insert t V) h)) (insert t (R 3))) :
      Disjoint (scope G (band G V h)) (R 3) ∧ Disjoint (band G V h) (canopy G V t) := by
    refine ⟨d.mono scope' (subset_insert _ _),disjoint_left.mpr ?_⟩
    intro i b tc
    exact disjoint_left.mp d (self_scope ((ht_in tc b).resolve_right nt)) (mem_insert_self _ _)
  rcases component_test hG hr hv ev' hh yc with d|⟨b,bb,mb,_,k⟩
  · exact Or.inr (second d)
  by_cases x : t ∈ band G (insert t V) h
  case neg => exact Or.inl ((k x).mono_left scope')
  let J := bar G {t}
  have sv : ({t} : Finset _) ⊆ insert t V := by simp
  have sj := sub_bar G {t}
  have top := cut_top ny yc sv
  have anc (i) (m : i ∈ band G V h) : i ∈ ancestors J (insert t V) := by
    have w := clan_sub ha (in_band.mp m)
    rw [← cut_anc] at w
    obtain ⟨j,jv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp w
    have f (k) (r : Reach (under G V) i k) (q : Reach (under G V) k j) :
        k ∈ band G V h ∧ k ∈ ancestors J (insert t V) := by
      have b : k ∈ band G V h := by
        induction r with
        | refl => exact m
        | tail r e ih =>
          exact in_band.mpr ((clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
            ⟨_,jv,reach_mono (sub_under _ _) q⟩) (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp
            (in_band.mp (ih (q.head e))))
      refine ⟨b,?_⟩
      clear b
      induction q using Relation.ReflTransGen.head_induction_on with
      | refl => exact seed_mem_ancestors _ _ (mem_insert_of_mem jv)
      | @head a c e q ih =>
        have bc : c ∈ band G V h := by
          have z := r.tail e
          have u (l) (g : Reach (under G V) i l) (w : Reach (under G V) l j) :
              l ∈ band G V h := by
            induction g with
            | refl => exact m
            | tail _ ee ih =>
              exact in_band.mpr ((clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
                ⟨_,jv,reach_mono (sub_under _ _) w⟩) (mem_sdiff.mp ee).1 (mem_sdiff.mp ee).2).mp
                (in_band.mp (ih (w.head ee))))
          exact u c z q
        exact ancestors_parent_closed _ _ (ih (r.tail e))
          (by simp [J,bar,ne_of_mem_of_not_mem bc nt,(mem_sdiff.mp e).1])
    exact (f i .refl p).2
  have sb : band G V h ⊆ band J (insert t V) h := by
    intro i hi
    refine in_band.mpr (in_band.mp hi (fun k => k ∈ band G V h → Clan J (insert t V) h k)
      (fun _ => clan_self) ?_ hi)
    intro c hc p e np
    have eq : p ∈ band G V h ↔ c ∈ band G V h := by rw [in_band,in_band]; exact clan_edge hc e np
    have ed (b : p ∈ band G V h) := clan_edge (h := h) (anc c (eq.mp b))
      (show p ∈ J c by simp [J,bar,ne_of_mem_of_not_mem (eq.mp b) nt,e])
      (show p ∉ insert t V by simp [np,ne_of_mem_of_not_mem b nt])
    exact ⟨fun f b => (ed (eq.mpr b)).mp (f (eq.mpr b)),fun f b => (ed b).mpr (f (eq.mp b))⟩
  have sc : scope G (band G V h) ⊆ scope J (band J (insert t V) h) := by
    intro i hi
    obtain ⟨j,b,e⟩ := in_scope.mp hi
    exact in_scope.mpr ⟨j,sb b,by simpa [J,bar,ne_of_mem_of_not_mem b nt] using e⟩
  have no : t ∉ band J (insert t V) h := root_outside (by simp [J,bar]) (mem_insert_self _ _) (hidden_top ny yc)
  rcases component_test (sub_ac hG sj) hr (fun card => (hv card).anti sj) ev'
    (anc h (in_band.mpr clan_self)) top with d|⟨_,_,_,_,l⟩
  · right
    refine second ?_
    have w := component_test hG hr hv ev' hh yc
    have g := clan_sub ha (clan_self (h := h))
    rw [← cut_anc] at g
    obtain ⟨v,vv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp g
    have vb := band_path p vv (in_band.mpr clan_self)
    have va := (mem_union.mp (ev ▸ vv)).resolve_right
      (fun u => disjoint_left.mp d (self_scope (sb vb)) (mem_insert_of_mem u))
    have k (i) (q : Reach (under G V) h i) (r : Reach (under G V) i v) :
        i ∈ band G V h ∧ Reach (under G (insert t V)) h i := by
      induction q with
      | refl => exact ⟨in_band.mpr clan_self,.refl⟩
      | tail _ e ih =>
        obtain ⟨m,f⟩ := ih (r.head e)
        exact ⟨in_band.mpr ((clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
          ⟨_,vv,reach_mono (sub_under _ _) r⟩) (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp (in_band.mp m)),
          f.tail (mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,by simp [ne_of_mem_of_not_mem m nt,(mem_sdiff.mp e).2]⟩)⟩
    exact outer_component hG hr hv ev' yc va (k _ p .refl).2
  exact Or.inl ((l no).mono_left sc)
def adjusted (M : Model J (fun _ => Fin 4)) (A B X : Finset (Fin n)) (x : State n) :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z * (cond M.joint B ∅ z *
    probAt M.joint X x (A ∪ B) z)

theorem adjusted_pair (ac : Acyclic J) (M : Model J (fun _ => Fin 4))
    (ab : Disjoint A B) (x : State n) (X Y : Finset (Fin n))
    (one : X ⊆ A ∪ B ∨ Y ⊆ A ∪ B)
    (ex : ∀ z, probAt M.joint X x (A ∪ B) z = probAt M.joint X x A z)
    (ey : ∀ z, probAt M.joint Y x (A ∪ B) z = probAt M.joint Y x B z) :
    adjusted M A B (X ∪ Y) x = marg M.joint X x * marg M.joint Y x := by
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]

  have pair (z) : cond M.joint A ∅ z * (cond M.joint B ∅ z *
      probAt M.joint (X ∪ Y) x (A ∪ B) z) =
      marg (restricted M.joint X x) A z * marg (restricted M.joint Y x) B z := by
    rw [event_product _ _ _ _ _ _ one,ex,ey,probAt,probAt,cond,cond,union_empty,union_empty,norm,div_one,div_one]
    rw [mul_left_comm (marg M.joint B z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',
      ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have total (U S : Finset (Fin n)) :
      ∑ z ∈ off S x, marg (restricted M.joint U x) S z = marg M.joint U x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint U x) (show Disjoint S ∅ by simp) x
  unfold adjusted
  rw [split_sum ab,← total X A,← total Y B,mul_sum]
  simp only [pair]
  apply sum_congr rfl
  intro z hz
  rw [sum_mul]
  have e (w : State n) (hw : w ∈ off A z) :
      marg (restricted M.joint Y x) B w = marg (restricted M.joint Y x) B z := by
    simp only [off,mem_filter] at hw
    exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
  rw [sum_congr rfl (fun w hw => congrArg (marg (restricted M.joint X x) A w * ·) (e w hw))]
  have zs : ∑ w ∈ off A z, marg (restricted M.joint X x) A w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint A ∅ by simp) z
  rw [← sum_mul,← sum_mul,zs,total]

theorem adjusted_one (ac : Acyclic J) (M : Model J (fun _ => Fin 4))
    (ab : Disjoint A B) (x : State n) (X : Finset (Fin n))
    (ex : ∀ z, probAt M.joint X x (A ∪ B) z = probAt M.joint X x A z) :
    adjusted M A B X x = marg M.joint X x := by
  have e := adjusted_pair ac M ab x X ∅ (.inr (empty_subset _)) ex
    (fun z => event_less ac M (.inl (empty_subset _)) _ _)
  rw [union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint ac,mul_one,M.doJoint_empty] at e
  exact e

theorem side_event (ac : Acyclic J) (sj : J.Sub G) (M : Model J (fun _ => Fin 4))
    (ev : V = A ∪ B) (hx : ∀ i ∈ H, Side G V A B i) (x z : State n) :
    probAt M.joint H x V z = probAt M.joint H x A z := by
  let D := H ∩ A
  let X := H \ A
  have da : D ⊆ A := inter_subset_right
  have dv : D ⊆ V := da.trans (ev ▸ subset_union_left)
  have inn (i) (hi : i ∈ X) := (hx i (mem_sdiff.mp hi).1).resolve_left (mem_sdiff.mp hi).2
  have ds := sepSub sj (side_sep ev inn)
  have d : Disjoint X V := disjoint_left.mpr (fun i hi => (inn i hi).1)
  have f (Y) (hy : Y ⊆ A ∨ (Disjoint Y V ∧ DSep J Y B A)) :
      probAt M.joint Y x V z = probAt M.joint Y x A z := by
    have e : V = B ∪ A := ev.trans (union_comm _ _)
    rw [e] at hy ⊢
    exact event_less ac M hy _ _
  have e : H = D ∪ X := by ext i; simp only [D,X,mem_union,mem_inter,mem_sdiff]; tauto
  rw [e,event_product _ _ _ _ _ _ (.inl dv),event_product _ _ _ _ _ A (.inl da),
    f D (.inl da),f X (.inr ⟨d,ds⟩)]

theorem side_marg (ac : Acyclic J) (sj : J.Sub G) (M : Model J (fun _ => Fin 4))
    (ab : Disjoint A B) (ev : V = A ∪ B) (hx : ∀ i ∈ H, Side G V A B i) (x : State n) :
    adjusted M A B H x = marg M.joint H x :=
  adjusted_one ac M ab x H (fun z => ev ▸ side_event ac sj M ev hx x z)

theorem inner_sep (ev : V = A ∪ B) (u : Inner G V B i) (v : Inner G V A j) :
    DSep G {i} {j} V := by
  obtain ⟨ni,h,hh,ih,dh⟩ := u
  obtain ⟨nj,k,hk,jk,dk⟩ := v
  have n : j ∉ band G V h := by
    intro jh
    obtain ⟨a,ha,b⟩ := band_hit hh
    rw [← band_of_mem jk,band_of_mem jh] at dk
    exact (mem_union.mp (ev ▸ ha)).elim (disjoint_left.mp dk (self_scope b))
      (disjoint_left.mp dh (self_scope b))
  apply sep_coloring (· ∈ band G V h) (by simpa) (by simpa)
  intro c hc p hp np q hq nq
  have ca : c ∈ ancestors G V := by
    apply back_prop _ _ (· ∈ ancestors G V) _ (fun _ ha _ e =>
      ancestors_parent_closed _ _ ha e) c hc
    simp only [forall_mem_union,mem_singleton,forall_eq]
    exact ⟨⟨clan_sub hh (in_band.mp ih),clan_sub hk (in_band.mp jk)⟩,
      fun _ h => seed_mem_ancestors _ _ h⟩
  have aux (l) (hl : l ∈ insert c (G c)) (nl : l ∉ V) :
      l ∈ band G V h ↔ c ∈ band G V h := by
    rcases mem_insert.mp hl with rfl|e
    · rfl
    rw [in_band,in_band]; exact clan_edge ca e nl
  exact (aux _ hp np).trans (aux _ hq nq).symm

theorem event_sep (ac : Acyclic J) (M : Model J (fun _ => Fin 4))
    (x z : State n) (ds : DSep J A B V) (av : Disjoint A V) (bv : Disjoint B V) :
    probAt M.joint (A ∪ B) x V z = probAt M.joint A x V z * probAt M.joint B x V z := by
  let u (i : Fin n) := if i ∈ V then z i else x i
  have eq (X) (d : Disjoint X V) : probAt M.joint X x V z = cond M.joint X V u := by
    have eu (i) (hi : i ∈ V) : u i = z i := ite_eq_left hi
    rw [probAt,cond,marg_congr M.joint V eu]
    congr 1
    simp only [marg,sum_filter,restricted,forall_mem_union]
    apply sum_congr rfl; intro w _
    have a : (∀ i ∈ X, w i = u i) ↔ ∀ i ∈ X, w i = x i :=
      forall₂_congr fun i hi => by simp [u,disjoint_left.mp d hi]
    have b : (∀ i ∈ V, w i = u i) ↔ ∀ i ∈ V, w i = z i :=
      forall₂_congr fun i hi => by rw [eu _ hi]
    simp only [a,b]; split_ifs <;> tauto
  rw [eq _ (disjoint_union_left.mpr ⟨av,bv⟩),eq _ av,eq _ bv,← SetTools.markov ac M ds]
  unfold cond
  rw [union_assoc,div_mul_div_cancel₀ (positive_margin _ _ _).ne']

theorem adjusted_both (ac : Acyclic J) (M : Model J (fun _ => Fin 4))
    (ab : Disjoint A B) (x : State n) (X Y : Finset (Fin n))
    (one : ∀ z, probAt M.joint (X ∪ Y) x (A ∪ B) z =
      probAt M.joint X x (A ∪ B) z * probAt M.joint Y x (A ∪ B) z)
    (ex : ∀ z, probAt M.joint X x (A ∪ B) z = probAt M.joint X x A z)
    (ey : ∀ z, probAt M.joint Y x (A ∪ B) z = probAt M.joint Y x B z) :
    adjusted M A B (X ∪ Y) x = marg M.joint X x * marg M.joint Y x := by
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]

  have pair (z) : cond M.joint A ∅ z * (cond M.joint B ∅ z *
      probAt M.joint (X ∪ Y) x (A ∪ B) z) =
      marg (restricted M.joint X x) A z * marg (restricted M.joint Y x) B z := by
    rw [one,ex,ey,probAt,probAt,cond,cond,union_empty,union_empty,norm,div_one,div_one]
    rw [mul_left_comm (marg M.joint B z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',
      ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have total (U S : Finset (Fin n)) :
      ∑ z ∈ off S x, marg (restricted M.joint U x) S z = marg M.joint U x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint U x) (show Disjoint S ∅ by simp) x
  unfold adjusted
  rw [split_sum ab,← total X A,← total Y B,mul_sum]
  simp only [pair]
  apply sum_congr rfl
  intro z hz
  rw [sum_mul]
  have e (w : State n) (hw : w ∈ off A z) :
      marg (restricted M.joint Y x) B w = marg (restricted M.joint Y x) B z := by
    simp only [off,mem_filter] at hw
    exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
  rw [sum_congr rfl (fun w hw => congrArg (marg (restricted M.joint X x) A w * ·) (e w hw))]
  have zs : ∑ w ∈ off A z, marg (restricted M.joint X x) A w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint A ∅ by simp) z

  rw [← sum_mul,← sum_mul,zs,total]


theorem sink_event (ac : Acyclic J) (M : Model J (fun _ => Fin 4))
    (sink : ∀ i, t ∉ J i) (root : J t = ∅) (nx : t ∉ H) (nv : t ∉ V)
    (x z : State n) :
    probAt M.joint H x (insert t V) z = probAt M.joint H x V z := by
  let D := H ∩ V
  let X := H \ V
  have da : D ⊆ V := inter_subset_right
  have dv := da.trans (subset_insert t V)
  have sep : DSep J {t} (X ∪ V) ∅ := by
    apply sep_isolated_set _ _ (by simp [X,nx,nv])
    · simpa using root
    simpa using sink
  have ds : DSep J X {t} V := by simpa using (weak_union sep).symm
  have d : Disjoint X ({t} ∪ V) := by
    refine disjoint_left.mpr fun i h => ?_
    intro g
    exact (mem_union.mp g).elim (ne_of_mem_of_not_mem (mem_sdiff.mp h).1 nx ∘ mem_singleton.mp)
      (mem_sdiff.mp h).2
  have e : H = D ∪ X := by ext i; simp only [D,X,mem_union,mem_inter,mem_sdiff]; tauto
  rw [e,event_product _ _ _ _ _ _ (.inl dv),event_product _ _ _ _ _ V (.inl da),← singleton_union,
    event_less ac M (.inl da),event_less ac M (.inr ⟨d,ds⟩)]

theorem sink_tilt {k : ℕ} (ac : Acyclic J) (M : Model J (fun _ => Fin k))
    (ab : Disjoint A B) (sink : ∀ i, t ∉ J i) (root : J t = ∅) (nt : t ∉ A ∪ B)
    (w : Vec n k) : tilt M t A B w = 1 := by
  have ds : DSep J {t} (A ∪ B) ∅ := by
    apply sep_isolated_set _ _ (by simp [nt])
    · simpa using root
    simpa using sink
  have e : P M {t} (A ∪ B) = P M {t} ∅ := funext fun z => by
    simpa [P] using globalMarkov ac M ds z
  have eq : q M {t} A B = P M {t} ∅ := by
    rw [q,e]
    have tb : t ∉ B := fun h => nt (mem_union_right _ h)
    exact av_const M (disjoint_empty_right _) (Pfree M (by simp [tb]))
  rw [tilt,eq,e,div_self (Ppos M _ _ _).ne']

theorem cut_reach (p : Reach G a i) (n : ¬ Reach G t i) : Reach (eraseNodes G {t}) a i := by
  have aux (j) (r : Reach G a j) (w : Reach G j i) : Reach (eraseNodes G {t}) a j := by
    induction r with
    | refl => exact .refl
    | @tail k j p e ih =>
      have jt : j ≠ t := by rintro rfl; exact n w
      have kt : k ≠ t := by rintro rfl; exact n (w.head e)
      exact (ih (w.head e)).tail (by simp [eraseNodes,under,bar,kt,jt,e])
  exact aux _ p .refl

theorem y_disjoint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = R 2 ∪ R 3)
    (hi : YInput G V (R 2) (R 3) t y i) (hj : YInput G V (R 3) (R 2) t y j)
    (ni : ¬ Reach G t i) (nj : ¬ Reach G t j) (p : Reach G a i) (q : Reach G a j) : False := by
  subst V
  let J := eraseNodes G {t}
  have sub := eraseNodes_sub G {t}
  have ac := sub_ac hG sub
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have sink (i) : t ∉ J i := by simp [J,eraseNodes,under]
  have root : J t = ∅ := by simp [J,eraseNodes,bar,under]
  have is := hi.2.2
  have js := hj.2.2
  have ne : i ≠ j := by
    rintro rfl
    rcases is with m|m
    · exact js.elim (disjoint_left.mp ab m) (fun k => k.1 (mem_union_left _ m))
    rcases js with k|k
    · exact m.1 (mem_union_right _ k)
    obtain ⟨_,h,ah,b,d⟩ := m
    obtain ⟨_,v,av,c,f⟩ := k
    rw [← band_of_mem c,band_of_mem b] at f
    obtain ⟨x,xv,xh⟩ := band_hit ah
    exact (mem_union.mp xv).elim (disjoint_left.mp f (self_scope xh)) (disjoint_left.mp d (self_scope xh))
  apply clash ac _ ne (cut_reach p ni) (cut_reach q nj)
  intro M x
  have cv := union_subset (singleton_subset_iff.mpr hi.1) (singleton_subset_iff.mpr hj.1)
  have z := event_test hG hr hv rfl sub M x _ cv
  have nt : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have nx : t ∉ ({i} ∪ {j} : Finset _) := by simp [hi.2.1,hj.2.1]
  rw [action_sink ac M sink nx] at z
  simp only [sink_tilt ac M ab sink root nt,one_mul,sink_event ac M sink root nx nt] at z
  rw [← z]
  apply adjusted_both ac M ab
  · intro u
    rcases is with m|m
    · exact event_product _ _ _ _ _ _ (.inl (singleton_subset_iff.mpr (mem_union_left _ m)))
    rcases js with k|k
    · exact event_product _ _ _ _ _ _ (.inr (singleton_subset_iff.mpr (mem_union_right _ k)))
    exact event_sep ac _ _ _ (sepSub sub (inner_sep rfl m k))
      (disjoint_singleton_left.mpr m.1) (disjoint_singleton_left.mpr k.1)
  · exact side_event ac sub M rfl (by simpa using is) x
  exact side_event ac sub M (union_comm _ _) (by simpa using js) x

/-- Conditional averages of a function of a single outcome input. -/
theorem single_test (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ha : a ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (M : Model G (fun _ => Fin m)) (p : Fin m → ℝ) (bd : ∀ v, |p v| ≤ 1)
    (x : Vec n m) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * (tilt M t (R 2) (R 3) z *
        (marg (fun w => p (w a) * M.joint w) (insert t (R 2 ∪ R 3)) z /
          marg M.joint (insert t (R 2 ∪ R 3)) z)))) =
      ∑ w, p (w a) * M.doJoint {t} x w := by
  classical
  let V := insert t (R 2 ∪ R 3)
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [V,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  obtain ⟨c,hc,g⟩ := in_scope.mp ha
  have ch : c ∈ N.H := by rw [en]; exact hc
  let K (i : Fin n) (w : Vec n m) : ℝ := if i = c then p (w a) else 1
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    by_cases q : i = c
    · subst i; simp [K,h a g]
    simp [K,q]
  let U : Test G := ⟨m,M,x,K,loc,by intro i w; unfold K; split; exact bd _; simp⟩
  have et : t ∉ N.H := fun h => avoid _ h (mem_insert_self _ _)
  have k := tensor_reduction hG hr hv N
    (fun i hi => (avoid i (mem_inter.mp hi).1 (mem_inter.mp hi).2).elim) U
  have eq (w : Vec n m) : (∏ i ∈ N.H, K i w) = p (w a) := by simp [K,prod_ite_eq',ch]
  simpa only [lhsV,rhsV,U,eq,ite_eq_right et,mul_comm (M.joint _) (p _),
    mul_comm (M.doJoint _ _ _) (p _)] using k

def CenterB (M : Model G (fun _ => Fin m)) (t : Fin n) (A B : Finset (Fin n))
    (p : Vec n m → ℝ) : Prop :=
  ∀ z, ∑ w ∈ off B z, cond M.joint B ∅ w * (tilt M t A B w *
    (marg (fun w => p w * M.joint w) (insert t (A ∪ B)) w / marg M.joint (insert t (A ∪ B)) w)) = 0

theorem center_zero (M N : Model G (fun _ => Fin m)) (ab : Disjoint A B)
    (p : Vec n m → ℝ) (cen : CenterB M t A B p)
    (st : ∀ S ⊆ A ∪ B, ∀ z, marg N.joint S z = marg M.joint S z)
    (x : Vec n m) :
    (∑ z ∈ off (A ∪ B) x, cond N.joint A ∅ z * (cond N.joint B ∅ z *
      (tilt N t A B z * (marg (fun w => p w * M.joint w) (insert t (A ∪ B)) z /
      marg N.joint (insert t (A ∪ B)) z)))) = 0 := by
  let F (U : Model G (fun _ => Fin m)) (z : Vec n m) :=
    marg (fun w => p w * M.joint w) (insert t (A ∪ B)) z / marg U.joint (insert t (A ∪ B)) z
  have cz (w : Vec n m) :
      cond N.joint B ∅ w * (tilt N t A B w * F N w) =
      q M {t} A B w / q N {t} A B w * (cond M.joint B ∅ w * (tilt M t A B w * F M w)) := by
    have nx := (positive_margin N (insert t (A ∪ B)) w).ne'
    have mx := (positive_margin M (insert t (A ∪ B)) w).ne'
    have qx := (q_pos M {t} A B w).ne'
    simp only [tilt,P,cond,singleton_union,union_empty,F,st _ subset_union_right,
      st _ (empty_subset _),st _ Subset.rfl]
    have cut {u : ℝ} (nu : u ≠ 0) (v r b : ℝ) : u/v/r*(b/u) = b/v/r := by
      rw [show u/v/r*(b/u) = u*(b/u)/v/r by ring,mul_div_cancel₀ _ nu]
    rw [cut nx,cut mx]
    rw [show ∀ v r b : ℝ, q M {t} A B w / r * (v * (b / q M {t} A B w)) = v * (b / r) by
      intro v r b
      rw [show q M {t} A B w / r * (v * (b / q M {t} A B w)) =
        v * ((q M {t} A B w * (b / q M {t} A B w)) / r) by ring,mul_div_cancel₀ _ qx]]
  have fc (U : Model G (fun _ => Fin m)) : Free B (q U {t} A B) := total_free _ _
  rw [show off (A ∪ B) x = off (B ∪ A) x by rw [union_comm],split_sum ab.symm]
  apply sum_eq_zero
  intro z _
  have aux (w : Vec n m) (hw : w ∈ off B z) :
      cond N.joint A ∅ w * (cond N.joint B ∅ w * (tilt N t A B w * F N w)) =
      (cond N.joint A ∅ z * (q M {t} A B z / q N {t} A B z)) *
      (cond M.joint B ∅ w * (tilt M t A B w * F M w)) := by
    have eq : cond N.joint A ∅ w = cond N.joint A ∅ z :=
      Pfree N (de ab.symm) z w hw
    rw [cz,eq,fc M z w hw,fc N z w hw,mul_assoc]
  rw [sum_congr rfl aux,← mul_sum]
  exact mul_eq_zero_of_right _ (cen z)

theorem probe_transfer (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ha : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ) (bd : ∀ v, |g v| ≤ 1)
    (x : Vec n m) (H : Finset (Fin n)) (ht : t ∈ H)
    (L : Fin n → Vec n m → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (cen : CenterB M t (R 2) (R 3) (fun w => g (w i)))
    (stable : ∀ S : Finset (Fin n), S ≠ ∅ → ∀ K ⊆ R 2 ∪ R 3, ∀ z,
      marg (fun w => M.joint w * ∏ i ∈ S, L i w (w i)) K z = 0)
    (zero : ∀ S : Finset (Fin n), S ≠ H → S ≠ ∅ → ∀ z,
      marg (fun w => g (w i) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), t ∉ S → S ≠ ∅ →
      ∑ w, g (w i) * M.doJoint {t} x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (tilt M t (R 2) (R 3) z * (marg (fun w => g (w i) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (insert t (R 2 ∪ R 3)) z)))) = 0 := by
  classical
  let D : Finset (Fin n) := {t}
  have ab := (apart hr).2.2.2.2.2
  have c0 := center_zero M M ab _ cen (by intros; rfl) x
  rw [single_test hG hr hv ha M g bd x] at c0
  have neH : H ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,ht⟩
  let f (w : Vec n m) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : Vec n m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : Vec n m) := M.joint w * ∏ i, K s w i
  let q (z : Vec n m) :=
    marg (fun w => g (w i) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2 ∪ R 3)) z
  have expn (s : ℝ) (w : Vec n m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have st (s : ℝ) (T : Finset (Fin n)) (tv : T ⊆ R 2 ∪ R 3) (z : Vec n m) :
      marg (P s) T z = marg M.joint T z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp
    intro J _ ne
    have h := congrArg ((1-s)^J.card * ·) (stable J ne T tv z)
    simp only [marg,mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * ∏ i ∈ J, f w i)
    ring
  have signed (s : ℝ) (z : Vec n m) :
      marg (fun w => g (w i) * P s w) (insert t (R 2 ∪ R 3)) z =
        marg (fun w => g (w i) * M.joint w) (insert t (R 2 ∪ R 3)) z + (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _)),
      sum_eq_single_of_mem H (mem_erase.mpr ⟨neH,mem_powerset.mpr (subset_univ _)⟩)]
    · simp only [q,marg,mul_sum,prod_empty,card_empty,pow_zero,mul_one,one_mul]
      congr 1
      apply sum_congr rfl
      intro w _
      ring
    · intro J hj ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne (mem_erase.mp hj).1 z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  let goal := (0 : ℝ)
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun _ => Fin m), N.joint = P s ∧
        ∑ w, g (w i) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun _ => Fin m) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]
    rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp only [card_empty,pow_zero,prod_empty,one_mul,mul_one,goal,mul_zero,D]
      exact c0
    intro J hj ne
    have dj : t ∉ J := fun v => (mem_sdiff.mp (mem_powerset.mp hj v)).2 (mem_singleton_self _)
    have h := congrArg ((1-s)^J.card * ·) (target J dj ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3

  let numer (z : Vec n m) (s : ℝ) :=
    marg (P s) a z * (marg (P s) b z * (Pole.innerDenom (P s) a b z * q z))
  let denom (z : Vec n m) (s : ℝ) :=
    marg (P s) ∅ z * (marg (P s) (a ∪ b) z * Pole.innerNumer (P s) {t} a b z)
  have pol (S : Finset (Fin n)) (z : Vec n m) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  have frac (z s) (N : Model G (fun _ => Fin m)) (e : N.joint = P s) :
      numer z s / denom z s = cond N.joint a ∅ z *
        (cond N.joint b ∅ z * (tilt N t a b z * (q z / marg N.joint (insert t (a ∪ b)) z))) := by
    unfold numer denom
    rw [← e,tilt_eq]
    simp only [cond,union_empty]
    have hx := (positive_margin N ∅ z).ne'
    have hy := (positive_margin N (insert t (a ∪ b)) z).ne'
    have hz := (positive_margin N (a ∪ b) z).ne'
    have hq := (Pole.innerNumer_pos N {t} a b z).ne'
    rw [← mul_div_mul_right _ _ (mul_ne_zero hx hy)]
    ring
  have hn (z) : Pol (fun s => Pole.innerNumer (P s) {t} a b z) := by
    unfold Pole.innerNumer
    apply pol_sum _ (fun w s => marg (P s) b w * marg (P s) ({t} ∪ (a ∪ b)) w *
        ∏ v ∈ (off b z).erase w, marg (P s) (a ∪ b) v)
    intro w
    exact pol_mul (pol_mul (pol _ _) (pol _ _)) (pol_prod _ (fun v s => marg (P s) (a ∪ b) v) (pol _))
  have hg (z) : Pol (fun s => Pole.innerDenom (P s) a b z) :=
    pol_prod _ (fun w s => marg (P s) (a ∪ b) w) (pol _)
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol_mul (hg _) ⟨0,deg_const _ _⟩)))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (hn _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := single_test hG hr hv ha N g bd x
      have c := center_zero M N ab _ cen (by rw [e]; exact st s) x
      rw [he] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,← zero_add ((1-s)^H.card * _),← c,mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro z _
      rw [frac z s N e,e,signed]
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (Pole.innerNumer_pos N _ _ _ _))
  have ep : M.joint = P 1 := by funext w; simp [P,K]
  simp only [fun z => frac z 1 M ep] at h
  exact h

theorem prop_zero (N : Network G V t t) (out : ∀ e ∈ N.E, e.1 ≠ t)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H) (ne' : S ≠ ∅)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ insert t V, ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ insert t V, ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, P w * ∏ i ∈ S, marked N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [marked,ni]),mul_zero]
  have h : ∃ e ∈ N.E, ¬ (e.1 ∈ S ↔ e.2 ∈ S) := by
    by_contra hn
    have same (e) (he : e ∈ N.E) : e.1 ∈ S ↔ e.2 ∈ S := by_contra fun u => hn ⟨e,he,u⟩
    by_cases b : t ∈ S
    · exact ne (N.connected _ sub b same)
    have q := N.connected (N.H \ S) sdiff_subset (mem_sdiff.mpr ⟨N.start,b⟩)
      (fun e he => by simp [(N.edge _ he).1,(N.edge _ he).2.1,same e he])
    obtain ⟨u,hu⟩ := nonempty_iff_ne_empty.mpr ne'
    exact (mem_sdiff.mp (show u ∈ N.H \ S by rw [q]; exact sub hu)).2 hu
  obtain ⟨⟨i,j⟩,e,cut⟩ := h
  have ni : i ≠ t := out _ e
  have nv : i ∉ insert t V := fun h => (mem_insert.mp h).elim ni (N.edge _ e).2.2.1
  apply vanish D _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) (hD i nv j)
  intro w
  have r := reverse_prop w i j
  have tt : (t,t) ≠ (i,j) := fun h => ni (congrArg Prod.fst h.symm)
  rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP i nv, r.2.1, r.2.2.2 _ _ tt,
    sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
  ring

theorem wide_ratio (M : Model G (fun _ => Fin m)) (V : Finset (Fin n))
    (k : Vec n m → ℝ) (u : Scene n m) :
    marg (fun w => (wide M).joint w * k (core ∘ w)) V u / marg (wide M).joint V u =
    marg (fun w => M.joint w * k w) V (core ∘ u) / marg M.joint V (core ∘ u) := by
  have h := wide_marg M V u (fun _ => 1)
  simp only [mul_one] at h
  rw [wide_marg,h]
  apply mul_div_mul_left
  intro hz
  rw [hz,zero_mul] at h
  exact (positive_margin _ _ _).ne' h

theorem wide_center (M : Model G (fun _ => Fin m)) (k : Vec n m → ℝ) (c : CenterB M t A B k) :
    CenterB (wide M) t A B (fun w => k (core ∘ w)) := by
  intro z
  let V := insert t (A ∪ B)
  let f (w : Vec n m) := tilt M t A B w * (marg (fun w => M.joint w * k w) V w / marg M.joint V w)
  have avg := projected_adjust (A := ∅) M z (notMem_empty t) (disjoint_empty_left B) f
  have em {l : ℕ} (Q : Model G (fun _ => Fin l)) (z : Vec n l) :
      cond Q.joint ∅ ∅ z = 1 := by rw [cond,empty_union,div_self (positive_margin _ _ _).ne']
  simp only [empty_union,em,one_mul] at avg
  have r := c (core ∘ z)
  simp only [mul_comm (k _) (M.joint _)] at r
  simp only [wide_tilt,mul_comm (k _) ((wide M).joint _),wide_ratio M _ k]
  exact avg.trans r

theorem probe_moment (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ha : a ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (N : Network G (R 2 ∪ R 3) t t) (out : ∀ e ∈ N.E, e.1 ≠ t)
    (M : Model G (fun _ => Fin m)) (x : Vec n m)
    (K : Fin n → Vec n m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ R 2 ∪ R 3 → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (p : Fin m → ℝ) (bd : ∀ u, |p u| ≤ 1) (cen : CenterB M t (R 2) (R 3) (fun w => p (w a))) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (tilt M t (R 2) (R 3) z * (marg (fun w => M.joint w * (p (w a) * ∏ i ∈ N.H, K i w))
        (insert t (R 2 ∪ R 3)) z / marg M.joint (insert t (R 2 ∪ R 3)) z)))) = 0 := by
  classical
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let V := R 2 ∪ R 3
  let W := insert t V
  have nt : t ∉ V := by simp [V,ta,tb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => true)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have tintz : tint (z t) t = 1 := by simp [z,tint]
  have invj (i j) (w : Scene n m) : (wide M).joint (reverseBit w i j) = (wide M).joint w :=
    prod_congr rfl fun a _ => inv _ _ _ _
  have mem (U : Finset (Fin n)) (u : U ⊆ W) (v : Scene n m) (i) (hi : i ∉ W) (j w)
      (hw : w ∈ agree U v) : reverseBit w i j ∈ agree U v := by
    refine mem_agree.mpr ?_
    intro k hk
    rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem (u hk) hi),mem_agree.mp hw k hk]
  have stable (S : Finset (Fin n)) (ns : S ≠ ∅) (U : Finset (Fin n)) (u : U ⊆ V) (v : Scene n m) :
      marg (fun w => (wide M).joint w * ∏ i ∈ S, L i w (w i)) U v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    by_cases e : S = N.H
    case neg =>
      exact prop_zero N out K S e ns _ (wide M).joint (mem U (u.trans (subset_insert _ _)) v)
        (fun i _ j w => invj i j w)
    subst S
    apply vanish _ _ (fun w => reverseBit w t t) (fun w => (reverse_prop w t t).1)
    · intro w hw; apply mem_agree.mpr
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem (u hk) nt),mem_agree.mp hw k hk]
    intro w
    have r := reverse_prop w t t
    have he := marked_all N K (reverseBit w t t)
    rw [r.2.1,r.2.2.1,← marked_all N K w,neg_mul] at he
    have nz : tint (w t) t ≠ 0 := by unfold tint; split <;> norm_num
    rw [invj,← mul_neg]
    congr 1
    apply mul_left_cancel₀ nz
    rw [mul_neg,← he,neg_neg]
  let g (v : Colors n m) := p (core v)
  have invg (i j) (w : Scene n m) : g (reverseBit w i j a) = g (w a) :=
    congrArg p (congrFun (reverse_prop w i j).2.1 a)
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (ns : S ≠ ∅) (v : Scene n m) :
      marg (fun w => g (w a) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) W v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply prop_zero N out K S ne ns _ _ (mem W Subset.rfl v)
    intro i _ j w; rw [invg,invj]
  have target (S : Finset (Fin n)) (ds : t ∉ S) (ns : S ≠ ∅) :
      ∑ w, g (w a) * (wide M).doJoint {t} z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply prop_zero N out K S (fun e => ds (by rw [e]; exact N.start)) ns _ _ (fun _ _ _ _ _ => mem_univ _)
    intro i hi j w
    have ne : t ≠ i := ne_of_mem_of_not_mem (mem_insert_self _ _) hi
    rw [invg]
    simp only [Model.doJoint,mem_singleton,forall_eq,inv,
      show reverseBit w i j t = w t by simp [reverseBit,ne]]
  have e := probe_transfer hG hr hv ha (wide M) g (fun v => bd (core v)) z N.H N.start L ll
    (marked_norm hG N M K norm) (fun i w v => marked_bound N bound i _)
    (wide_center M (fun w => p (w a)) cen) stable zero target
  let k (w : Vec n m) := p (w a) * ∏ i ∈ N.H, K i w
  have val (u : Scene n m) (hu : u ∈ off V z) :
      marg (fun w => g (w a) * (wide M).joint w * ∏ i ∈ N.H, L i w (w i)) W u =
        marg (fun w => (wide M).joint w * k (core ∘ w)) W u := by
    rw [marg_eq_agree,marg_eq_agree]
    apply sum_congr rfl
    intro w hw
    have et : tint (w t) t = 1 := by
      simp only [off,mem_filter] at hu
      rw [(mem_agree.mp hw) t (mem_insert_self _ _),hu.2 t nt,tintz]
    simp only [L,Function.update_eq_self,k]
    rw [← marked_all N K w,et,one_mul]
    unfold g
    rw [Function.comp_apply,mul_comm (p _) _,mul_assoc]
  have avg := projected_adjust M z ta ab (fun w => tilt M t (R 2) (R 3) w *
    (marg (fun v => M.joint v * k v) W w / marg M.joint W w))
  rw [zx] at avg
  refine avg.symm.trans (Eq.trans ?_ e)
  apply sum_congr rfl
  intro u hu
  rw [wide_tilt,val u hu,wide_ratio]

def integrand (P : Test G) (A B : Finset (Fin n)) (t : Fin n) (f : Vec n P.k → ℝ)
    (w : Vec n P.k) :=
  cond P.M.joint B ∅ w * (tilt P.M t A B w * (marg (fun z => P.M.joint z * f z) (insert t (A ∪ B)) w /
    marg P.M.joint (insert t (A ∪ B)) w))

theorem pair_values (P Q : Test G) (A B : Finset (Fin n)) (t : Fin n)
    (f : Vec n P.k → ℝ) (g : Vec n Q.k → ℝ) (w : Fin n → Zip P.k Q.k) :
    integrand (pairTest P Q) A B t (fun u => f (fstV u) * g (sndV u)) w =
    integrand P A B t f (fstV w) * integrand Q A B t g (sndV w) ∧
    cond (pairTest P Q).M.joint A ∅ w = cond P.M.joint A ∅ (fstV w) * cond Q.M.joint A ∅ (sndV w) := by
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :
      marg (fun z => (pairTest P Q).M.joint z * (f (fstV z) * g (sndV z))) (insert t (A ∪ B)) w =
      marg (fun z => P.M.joint z * f z) (insert t (A ∪ B)) (fstV w) *
      marg (fun z => Q.M.joint z * g z) (insert t (A ∪ B)) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t (A ∪ B)) w) (funext fun z => ?_)

    rw [val]
    ring
  have qt (w : Fin n → Zip P.k Q.k) :
      q (pairTest P Q).M {t} A B w = q P.M {t} A B (fstV w) * q Q.M {t} A B (sndV w) := by
    let g (U : Test G) := Shape32.P U.M B ∅ * Shape32.P U.M {t} (A ∪ B)
    have v (U : Test G) (x : Vec n U.k) : q U.M {t} A B x = marg (g U) Bᶜ x := by
      simp [q,av,total,g,marg,off]
    have e : g (pairTest P Q) = fun z => g P (fstV z) * g Q (sndV z) := by
      funext z
      simp only [g,Pi.mul_apply,Shape32.P,cond,mv,← div_mul_div_comm]
      ring
    rw [v,v,v,e,zipSum]
  constructor
  · simp only [integrand,tilt,Shape32.P,cond,mv,mk,qt,← div_mul_div_comm]
    ring
  simp only [cond,mv,← div_mul_div_comm]

theorem pair_centerB (P Q : Test G) (f : Vec n P.k → ℝ) (c : CenterB P.M t A B f) :
    CenterB (pairTest P Q).M t A B (fun w => f (fstV w)) := by
  intro z
  let v := integrand P A B t f
  let u := integrand Q A B t (fun _ => 1)
  have eq (w) : integrand (pairTest P Q) A B t (fun w => f (fstV w)) w = v (fstV w) * u (sndV w) := by
    simpa only [mul_one] using (pair_values P Q A B t f (fun _ => 1) w).1
  have e : marg v Bᶜ (fstV z) = 0 := by
    simpa [marg,off,v,integrand,mul_comm (f _) (P.M.joint _)] using c (fstV z)
  have he := zipSum z Bᶜ v u
  rw [e,zero_mul] at he
  simp only [← eq] at he
  simpa [integrand,marg,off,mul_comm (f _) ((pairTest P Q).M.joint _)] using he

def Live (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t : Fin n) :=
  ∀ a ∈ H ∩ (A ∪ B), ¬ Muted G H A B t a

theorem live_probe (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ha : a ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (N : Network G (R 2 ∪ R 3) t t) (out : ∀ e ∈ N.E, e.1 ≠ t)
    (hn : Live G N.H (R 2) (R 3) t)
    (P : Test G) (p : Fin P.k → ℝ) (bd : ∀ u, |p u| ≤ 1)
    (cen : CenterB P.M t (R 2) (R 3) (fun w => p (w a))) :
    ∑ z ∈ off (R 2 ∪ R 3) P.x, cond P.M.joint (R 2) ∅ z *
      integrand P (R 2) (R 3) t (fun w => p (w a) * ∏ i ∈ N.H, P.K i w) z = 0 := by
  let L := lhsV (G := G) N.H (R 2) (R 3) t
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (R 2 ∪ R 3)) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 2 ∪ R 3)) x / marg P.M.joint (insert t (R 2 ∪ R 3)) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        simpa only [mul_one] using tilt_one P.M t (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  let U := pairTest P Q
  let r (v : Zip P.k Q.k) := p ((zipVal P.k Q.k).symm v).1
  have eq := probe_moment hG hr hv ha N out U.M U.x U.K U.loc U.bd
    (fun i hi h => pair_center P Q i (Or.inr (cq i (mem_inter.mpr ⟨hi,h⟩))))
    r (fun v => bd ((zipVal P.k Q.k).symm v).1) (pair_centerB P Q (fun w => p (w a)) cen)
  let f (w : Vec n P.k) := p (w a) * ∏ i ∈ N.H, P.K i w
  let g (w : Vec n Q.k) := ∏ i ∈ N.H, Q.K i w
  let F (w : Vec n P.k) := cond P.M.joint (R 2) ∅ w * integrand P (R 2) (R 3) t f w
  let W (w : Vec n Q.k) := cond Q.M.joint (R 2) ∅ w * integrand Q (R 2) (R 3) t g w
  have val (w : Fin n → Zip P.k Q.k) :
      cond U.M.joint (R 2) ∅ w * integrand U (R 2) (R 3) t
        (fun z => r (z a) * ∏ i ∈ N.H, U.K i z) w = F (fstV w) * W (sndV w) := by
    have s : (fun z => r (z a) * ∏ i ∈ N.H, U.K i z) =
        (fun z => f (fstV z) * g (sndV z)) := by
      funext z
      simp only [U,f,g,pairTest,prod_mul_distrib,mul_assoc]
      rfl
    obtain ⟨iv,cv⟩ := pair_values P Q (R 2) (R 3) t f g w
    unfold U at s ⊢
    rw [s,iv,cv]
    unfold F W
    ring
  have h := zipSum (zipV P.x Q.x) (R 2 ∪ R 3)ᶜ F W
  rw [fz,sz] at h
  have he : marg (fun w => F (fstV w) * W (sndV w)) (R 2 ∪ R 3)ᶜ (zipV P.x Q.x) = 0 := by
    simp only [← val]
    simpa [integrand,marg,off] using eq
  rw [he] at h
  apply mul_right_cancel₀ nq
  rw [zero_mul]
  simpa [marg,F,W,integrand,g,f,off,L,lhsV] using h.symm

theorem product_event (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (sj : J.Sub G) (sink : ∀ a, t ∉ J a) (root : J t = ∅)
    (N : Network G (R 2 ∪ R 3) t t) (out : ∀ e ∈ N.E, e.1 ≠ t)
    (hn : Live G N.H (R 2) (R 3) t)
    (hi : YInput G (R 2 ∪ R 3) (R 3) (R 2) t y i)
    (hj : j ∈ scope G N.H) (nj : t ≠ j) (side : Side G (R 2 ∪ R 3) (R 3) (R 2) j)
    (M : Model J (fun _ => Fin 4)) (x : State n) :
    marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let V := R 2 ∪ R 3
  have nt : t ∉ V := by simp [V,ta,tb]
  have ni := hi.2.1
  classical
  obtain ⟨c,hc,jc⟩ := in_scope.mp hj
  let K (a : Fin n) (w : State n) : ℝ := if a = c then (if w j = x j then 1 else 0) else 1
  have loc (a w z) (h : ∀ k ∈ insert a (G a), w k = z k) : K a w = K a z := by
    by_cases e : a = c
    · subst a; simp [K,h j jc]
    simp [K,e]
  let P : Test G := ⟨4,M.lift sj,x,K,loc,by intro i w; unfold K; split_ifs <;> simp⟩
  let d := marg M.joint {i} x
  let p (v : Fin 4) : ℝ := (if v = x i then 1 else 0) - d
  have ac := sub_ac hG sj
  have norm : (∑ w, M.joint w) = 1 := by rw [← M.doJoint_empty x,M.sum_doJoint ac]
  have pb (v) : |p v| ≤ 1 := by
    have pos : 0 < d := positive_margin _ _ _
    have le : d ≤ 1 := by
      rw [← norm]
      unfold d
      rw [marg_eq_agree]
      apply sum_le_sum_of_subset_of_nonneg
      · exact subset_univ _
      exact (fun i _ _ => (joint_pos _ _).le)
    unfold p; rw [abs_le]; split <;> constructor <;> linarith
  have cen : CenterB M t (R 2) (R 3) (fun w => p (w i)) := by
    intro u
    have pe (w : State n) : p (w i) * M.joint w =
        restricted M.joint {i} x w - d * M.joint w := by
      simp only [p,restricted,mem_singleton,forall_eq]
      split <;> ring
    have part (w) :
        marg (fun w => p (w i) * M.joint w) (insert t V) w / marg M.joint (insert t V) w =
          probAt M.joint {i} x (R 3) w - d := by
      have e : marg (fun w => p (w i) * M.joint w) (insert t V) w =
          marg (restricted M.joint {i} x) (insert t V) w - d * marg M.joint (insert t V) w := by
        simp only [marg_eq_agree,pe,sum_sub_distrib,mul_sum]
      rw [e,sub_div,mul_div_cancel_right₀ _ (positive_margin _ _ _).ne']
      exact congrArg (· - d) ((sink_event ac M sink root (by simp [ni]) nt x w).trans
        (side_event ac sj M (union_comm _ _) (by simpa using hi.2.2) x w))
    have norm0 (v : State n) : marg M.joint ∅ v = 1 := by rw [marg_empty,norm]
    have eq (w) : cond M.joint (R 3) ∅ w * (probAt M.joint {i} x (R 3) w - d) =
        marg (restricted M.joint {i} x) (R 3) w - d * marg M.joint (R 3) w := by
      rw [cond,union_empty,norm0,div_one,mul_sub,probAt,mul_div_cancel₀ _ (positive_margin _ _ _).ne',
        mul_comm _ d]
    dsimp only [V] at part
    simp only [sink_tilt ac M ab sink root nt,one_mul,part,eq,sum_sub_distrib,← mul_sum]
    have sum (f : State n → ℝ) : ∑ w ∈ off (R 3) u, marg f (R 3) w = marg f ∅ u := by
      simpa using sum_marg_set f (show Disjoint (R 3) ∅ by simp) u
    rw [sum,sum,norm0,mul_one,sub_eq_zero]
    simp [marg_empty,restricted,d,marg,sum_filter]
  have l := live_probe hG hr hv hi.1 N out hn P p pb cen
  have pr (w : State n) :
      M.joint w * (p (w i) * ∏ a ∈ N.H, K a w) =
      restricted M.joint ({i} ∪ {j}) x w - d * restricted M.joint {j} x w := by
    simp only [p,K,prod_ite_eq',ite_eq_left hc,restricted,forall_mem_union,mem_singleton,forall_eq]
    split_ifs <;> first | tauto | ring
  change (∑ z ∈ off V x, cond M.joint (R 2) ∅ z *
    (cond M.joint (R 3) ∅ z * (tilt M t (R 2) (R 3) z *
      (marg (fun w => M.joint w * (p (w i) * ∏ a ∈ N.H, K a w))
      (insert t V) z / marg M.joint (insert t V) z)))) = 0 at l
  have avg (S : Finset (Fin n)) (ns : t ∉ S) (h : ∀ k ∈ S, Side G V (R 3) (R 2) k) :
      ∑ z ∈ off V x, cond M.joint (R 2) ∅ z * (cond M.joint (R 3) ∅ z *
        probAt M.joint S x (insert t V) z) = marg M.joint S x := by
    rw [← side_marg ac sj M ab.symm (union_comm _ _) h x]
    unfold adjusted
    rw [union_comm (R 3) (R 2)]
    apply sum_congr rfl
    intro z _
    rw [sink_event ac M sink root ns nt,mul_left_comm]
  rw [← avg ({i} ∪ {j}) (by simp [ni,nj]) (by simp only [forall_mem_union,mem_singleton,forall_eq]; exact ⟨hi.2.2,side⟩)]
  change _ = d * _
  rw [← avg {j} (by simp [nj]) (by simpa using side)]
  apply sub_eq_zero.mp
  rw [← l,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  have r : marg (fun w => M.joint w * (p (w i) * ∏ a ∈ N.H, K a w)) (insert t V) z =
      marg (restricted M.joint ({i} ∪ {j}) x) (insert t V) z -
        d * marg (restricted M.joint {j} x) (insert t V) z := by
    simp only [marg_eq_agree,pr,sum_sub_distrib,mul_sum]
  rw [r,sink_tilt ac M ab sink root nt]
  unfold probAt
  ring

theorem no_trek (ac : Acyclic J) (p : Reach J a i) (q : Reach J a j)
    (h : ∀ (M : Model J (fun _ => Fin 4)) (x : State n),
      marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x) : False := by
  by_cases e : i = j
  case neg => exact clash ac h e p q
  subst j
  let M : Model J (fun _ => Fin 4) := {
    cpt := fun _ _ _ => 1 / 4
    pos := by intros; norm_num
    local_ := by intros; rfl
    norm := by intros; norm_num
  }
  let x : State n := fun _ => 0
  have eq := h M x
  rw [union_idempotent] at eq
  have pos := positive_margin M {i} x
  have lt : marg M.joint {i} x < 1 := by
    have norm : (∑ w, M.joint w) = 1 := by rw [← M.doJoint_empty x,M.sum_doJoint ac]
    rw [← norm,marg,sum_filter]
    apply sum_lt_sum
    · intro w _; split
      · exact le_rfl
      exact (joint_pos _ _).le
    refine ⟨fun _ => 1,mem_univ _,?_⟩
    simp only [mem_singleton,forall_eq,x]
    rw [ite_eq_right (by decide)]
    exact joint_pos _ _
  exact (mul_lt_mul_of_pos_left lt pos).ne (by rw [mul_one]; exact eq.symm)

def ReachableInput (G : Graph (Fin n)) (V A B : Finset (Fin n)) (t i : Fin n) :=
  i ∈ scope G (canopy G V t) ∨
  ∃ h ∈ canopy G V t, h ∈ ancestors G V ∧ MixedBand G V B A h ∧
    i ∈ scope G (band G V h) ∧ t ∉ band G V h

theorem t_live (hG : Acyclic G) (hr : Binding R t y)
    (ev : V = R 2 ∪ R 3) (hj : ReachableInput G V (R 2) (R 3) t j) :
    ∃ N : Network G (R 2 ∪ R 3) t t, Live G N.H (R 2) (R 3) t ∧ j ∈ scope G N.H ∧
      ∀ e ∈ N.E, e.1 ≠ t := by
  subst V
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have nt : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have sink (i) (hi : i ∈ canopy G (R 2 ∪ R 3) t) (e : t ∈ G i) : False := by
    obtain ⟨r,rank⟩ := hG
    exact (rank _ _ e).not_ge (reach_rank rank
      (reach_mono (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp hi)))
  rcases hj with top|⟨h,ht,hh,mix,bj,no⟩
  · obtain ⟨N,en⟩ := top_net G (R 2 ∪ R 3) t t ∅ (by simp) (by simp)
    rw [union_empty] at en
    refine ⟨N,?_,by rw [en]; exact top,?_⟩
    · intro a ha
      rw [en] at ha
      exact (hidden_top nt (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim
    intro e he et
    obtain ⟨_,u,_,g⟩ := N.edge _ he
    rw [en] at u
    exact sink _ u (et ▸ g)
  obtain ⟨N,en⟩ := band_net t hh ht
  refine ⟨N,?_,?_,?_⟩
  case refine_3 =>
    intro e he et
    obtain ⟨_,u,_,g⟩ := N.edge _ he
    rw [en] at u
    have b := (mem_union.mp u).resolve_left (fun ht => sink _ ht (et ▸ g))
    exact no (in_band.mpr ((clan_edge (clan_sub hh (in_band.mp b))
      (show t ∈ G e.2 from et ▸ g) nt).mpr (in_band.mp b)))
  case refine_2 =>
    obtain ⟨c,hc,e⟩ := in_scope.mp bj
    exact in_scope.mpr ⟨c,by rw [en]; exact mem_union_right _ hc,e⟩
  intro a h1 weak
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top nt h av)
  have contra : ¬ (Disjoint (scope G (band G (R 2 ∪ R 3) h)) (R 3) ∨
      Disjoint (scope G (band G (R 2 ∪ R 3) h)) (R 2)) := by
    exact not_or.mpr mix
  apply contra
  let E := band G (R 2 ∪ R 3) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have d := weak_sep hG ta tb ab (H := N.H) (a := a) (by rw [en]; exact ah) (fun P c => Or.inl (weak P c)) s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)

  rcases mem_union.mp av with aa|bb
  · left
    have dj := ab.symm
    refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
      ?_ keep (d.1 aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_sdiff]; tauto
  right
  have dj := ab
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (d.2 bb)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_sdiff]; tauto

theorem side_anc (ev : V = A ∪ B) (s : Side G V A B i) : i ∈ ancestors G V := by
  rcases s with u|⟨_,h,ha,b,_⟩
  · exact seed_mem_ancestors _ _ (ev ▸ mem_union_left _ u)
  exact clan_sub ha (in_band.mp b)

theorem input_exclusion (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = R 2 ∪ R 3)
    (hi : YInput G V (R 3) (R 2) t y i) (hj : Side G V (R 3) (R 2) j)
    (ex : ReachableInput G V (R 2) (R 3) t j)
    (ni : ¬ Reach G t i) (nj : ¬ Reach G t j)
    (p : Reach G a i) (q : Reach G a j) : False := by
  subst V
  obtain ⟨N,hn,sc,out⟩ := t_live hG hr rfl ex
  have sub := eraseNodes_sub G {t}
  exact no_trek (sub_ac hG sub) (cut_reach p ni) (cut_reach q nj)
    (product_event hG hr hv sub (by simp [eraseNodes,under]) (by simp [eraseNodes,under,bar])
      N out hn hi sc (by rintro rfl; exact nj .refl) hj)

theorem no_common_top (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = R 2 ∪ R 3)
    (yc : i ∈ canopy G (insert t V) y) (tc : i ∈ canopy G V t) : False := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ni := hidden_top (show y ∉ insert t V by simp [ev,ty.symm,ya,yb]) yc
  have ht : (under G V).Sub (under G (R 2)) := by
    intro k u e
    obtain ⟨e,h⟩ := mem_sdiff.mp e
    exact mem_sdiff.mpr ⟨e,fun m => h (ev ▸ mem_union_left _ m)⟩
  exact hidden_not_up hG hr hv (congrArg (insert t) ev) (self_scope yc)
    (fun m => ni (mem_insert_of_mem (ev ▸ mem_union_left _ m))) (fun h => ni (mem_insert.mpr (.inl h)))
    (reach_mono ht ((mem_ancestors_singleton_iff _ _ _).mp tc))

theorem solve_inputs (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = R 2 ∪ R 3)
    (pure : ∀ i ∈ canopy G (insert t V) y, i ∈ ancestors G V →
      t ∈ band G V i → Disjoint (scope G (band G V i)) (R 2))
    (preY : ¬ An G (YInput G V (R 2) (R 3) t y) t)
    (preB : ¬ An G (YInput G V (R 3) (R 2) t y) t)
    (rest : ∀ a i j, YInput G V (R 3) (R 2) t y i → TInput G V (R 3) (R 2) t j →
      Reach G a i → Reach G a j → (Reach G t j ∨ ¬ ReachableInput G V (R 2) (R 3) t j) → False) :
    Shape32.H n G R := by
  suffices Plan G V t y (R 2) (R 3) from this.solve hr rfl rfl hv
  refine ⟨hG,subbinding hr Subset.rfl Subset.rfl,ev,?_,?_,?_,preY,preB,fun _ =>
    no_common_top hG hr hv ev⟩
  · intro i cy av
    by_cases et : t ∈ band G V i
    · exact Or.inl (pure i cy av et)
    exact y_pure hG hr hv ev cy av et
  · rintro a ⟨i,hi,p⟩ ⟨j,hj,q⟩
    exact y_disjoint hG hr hv ev hj hi (fun r => preY ⟨j,hj,r⟩) (fun r => preB ⟨i,hi,r⟩) q p
  rintro a ⟨i,hi,p⟩ ⟨j,hj,q⟩
  apply rest a i j hi hj p q
  by_cases tj : Reach G t j
  · exact Or.inl tj
  exact Or.inr fun u => input_exclusion hG hr hv ev hi hj.1 u (fun r => preB ⟨i,hi,r⟩) tj p q

theorem side_pre (ev : V = A ∪ B) (nt : t ∉ ancestors G V) (s : Side G V A B i) :
    ¬ Reach G t i := by
  intro p
  obtain ⟨u,h,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp (side_anc ev s)
  exact nt ((mem_ancestors_iff_reaches _ _ _).mpr ⟨u,h,p.trans r⟩)

theorem necessary_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (pre : t ∉ ancestors G (R 2 ∪ R 3)) : Shape32.H n G R := by
  apply solve_inputs hG hr hv rfl
  · exact fun _ _ h b => (pre (clan_sub h (in_band.mp b))).elim
  · rintro ⟨i,s,p⟩
    exact side_pre rfl pre s.2.2 p
  · rintro ⟨i,s,p⟩
    exact side_pre (union_comm _ _) pre s.2.2 p
  intro a i j _ hj _ _ r
  apply r.resolve_left (side_pre (union_comm _ _) pre hj.1)
  rcases hj.2 with u|⟨h,tc,ah,mix,sc⟩
  · exact Or.inl u
  exact Or.inr ⟨_,tc,ah,mix,sc,fun b => pre (clan_sub ah (in_band.mp b))⟩

/-- When treatment has summed descendants, cutting its outgoing arrows
preserves all treks that avoid treatment. -/
theorem avoid_to_cut (p : Reach (under G {t}) a i) (nt : t ≠ i) : Reach (eraseNodes G {t}) a i := by
  have aux (j) (q : Reach (under G {t}) a j) (r : Reach (under G {t}) j i) :
      Reach (eraseNodes G {t}) a j := by
    induction q with
    | refl => exact .refl
    | @tail k j p e ih =>
      have ne : j ≠ t := by
        rintro rfl
        exact nt (reach_from_sink (fun _ h => (mem_sdiff.mp h).2 (mem_singleton_self _)) r)
      exact (ih (r.head e)).tail (by simpa [eraseNodes,under,bar,ne] using e)
  exact aux _ p .refl
theorem y_disjoint_cut (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = R 2 ∪ R 3)
    (hi : YInput G V (R 2) (R 3) t y i) (hj : YInput G V (R 3) (R 2) t y j)
    (p : Reach (under G {t}) a i) (q : Reach (under G {t}) a j) : False := by
  subst V
  let J := eraseNodes G {t}
  have sub := eraseNodes_sub G {t}
  have ac := sub_ac hG sub
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have sink (i) : t ∉ J i := by simp [J,eraseNodes,under]
  have root : J t = ∅ := by simp [J,eraseNodes,bar,under]
  have is := hi.2.2
  have js := hj.2.2
  have ne : i ≠ j := by
    rintro rfl
    rcases is with m|m
    · exact js.elim (disjoint_left.mp ab m) (fun k => k.1 (mem_union_left _ m))
    rcases js with k|k
    · exact m.1 (mem_union_right _ k)
    obtain ⟨_,h,ah,b,d⟩ := m
    obtain ⟨_,v,av,c,f⟩ := k
    rw [← band_of_mem c,band_of_mem b] at f
    obtain ⟨x,xv,xh⟩ := band_hit ah
    exact (mem_union.mp xv).elim (disjoint_left.mp f (self_scope xh)) (disjoint_left.mp d (self_scope xh))
  apply clash ac _ ne (avoid_to_cut p hi.2.1) (avoid_to_cut q hj.2.1)
  intro M x
  have cv := union_subset (singleton_subset_iff.mpr hi.1) (singleton_subset_iff.mpr hj.1)
  have z := event_test hG hr hv rfl sub M x _ cv
  have nt : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have nx : t ∉ ({i} ∪ {j} : Finset _) := by simp [hi.2.1,hj.2.1]
  rw [action_sink ac M sink nx] at z
  simp only [sink_tilt ac M ab sink root nt,one_mul,sink_event ac M sink root nx nt] at z
  rw [← z]
  apply adjusted_both ac M ab
  · intro u
    rcases is with m|m
    · exact event_product _ _ _ _ _ _ (.inl (singleton_subset_iff.mpr (mem_union_left _ m)))
    rcases js with k|k
    · exact event_product _ _ _ _ _ _ (.inr (singleton_subset_iff.mpr (mem_union_right _ k)))
    exact event_sep ac _ _ _ (sepSub sub (inner_sep rfl m k))
      (disjoint_singleton_left.mpr m.1) (disjoint_singleton_left.mpr k.1)
  · exact side_event ac sub M rfl (by simpa using is) x
  exact side_event ac sub M (union_comm _ _) (by simpa using js) x

theorem zone_cover (nt : t ∉ V) (ny : y ∉ V) (ha : a ∈ V)
    (sep : ¬ DSep G {t,y} {a} (V \ {a})) :
    ∃ c, Zone G V t y c ∧ a ∈ insert c (G c) := by
  by_contra hn
  apply sep
  apply sep_coloring (fun i => Zone G V t y i ∧ i ∉ V)
  · intro i hi
    rcases mem_insert.mp hi with rfl|e
    · exact ⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),nt⟩
    obtain rfl := mem_singleton.mp e
    exact ⟨Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))),ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => h.2 ha
  rw [union_assoc,singleton_union a,← erase_eq,insert_erase ha,erase_eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ {a}) :
      (Zone G V t y k ∧ k ∉ V) ↔ Zone G V t y c := by
    have f (z : Zone G V t y c) : k ∉ V := by
      intro kv
      have e : k = a := by_contra fun ne => nk (mem_sdiff.mpr ⟨kv,by simp [ne]⟩)
      exact hn ⟨c,z,e ▸ hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => (zone_edge hc e z.2).mp z.1,fun z => ⟨(zone_edge hc e (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm
theorem terminal_reach (hG : Acyclic G) (hi : i ∈ ancestors G V) :
    ∃ a ∈ V, Reach G i a ∧ ∀ c ∈ ancestors G V, a ∉ G c := by
  classical
  obtain ⟨r,rk⟩ := hG
  let S := V.filter (Reach G i)
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  obtain ⟨a,ha,mx⟩ := exists_max_image S r ⟨v,mem_filter.mpr ⟨hv,p⟩⟩
  obtain ⟨av,q⟩ := mem_filter.mp ha
  refine ⟨_,av,q,?_⟩
  intro c hc e
  obtain ⟨w,hw,d⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  exact ((rk _ _ e).trans_le (reach_rank rk d)).not_ge (mx w (mem_filter.mpr ⟨hw,(q.tail e).trans d⟩))

theorem under_self (hG : Acyclic G) (p : Reach G i t) : Reach (under G {t}) i t := by
  obtain ⟨r,rk⟩ := hG
  have aux (j) (q : Reach G i j) (s : Reach G j t) : Reach (under G {t}) i j := by
    induction q with
    | refl => exact .refl
    | tail q e ih =>
      have ne := ne_of_apply_ne r ((rk _ _ e).trans_le (reach_rank rk s)).ne
      exact (ih (s.head e)).tail (mem_sdiff.mpr ⟨e,by simp [ne]⟩)
  exact aux _ p .refl


theorem band_to_top (ht : t ∈ ancestors G V) (p : i ∈ canopy G V t) : i ∈ band G V t := by
  have f (j) (q : Reach (under G V) j t) : j ∈ band G V t ∧ j ∈ ancestors G V := by
    induction q using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨in_band.mpr clan_self,ht⟩
    | head e q ih =>
      obtain ⟨e,n⟩ := mem_sdiff.mp e
      exact ⟨in_band.mpr ((clan_edge ih.2 e n).mpr (in_band.mp ih.1)),ancestors_parent_closed _ _ ih.2 e⟩
  exact (f _ ((mem_ancestors_singleton_iff _ _ _).mp p)).1

theorem side_separate (ev : V = A ∪ B) (nt : t ∉ V) (ht : t ∈ ancestors G V)
    (d : Disjoint (scope G (band G V t)) A) : DSep G {t} A B :=
  side_sep (ev.trans (union_comm _ _)) (by
    intro k hk; obtain rfl := mem_singleton.mp hk
    exact ⟨nt,_,ht,in_band.mpr clan_self,d⟩)

theorem red_zone (hr : Binding R t y) (red : Shape32.Reduced G t y (R 2) (R 3))
    (ev : V = R 2 ∪ R 3) (av : a ∈ V) :
    ∃ c, Zone G V t y c ∧ a ∈ insert c (G c) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  apply zone_cover (by simp [ev,ta,tb]) (by simp [ev,ya,yb]) av
  rcases mem_union.mp (ev ▸ av) with aa|bb
  · have e : V \ {a} = R 2 \ {a} ∪ R 3 := by
      have := disjoint_left.mp ab aa
      ext; simp [ev]; grind
    rw [e]; exact (red.1 _ aa).1
  have e : V \ {a} = R 2 ∪ R 3 \ {a} := by
    have := disjoint_right.mp ab bb
    ext; simp [ev]; grind
  rw [e]; exact (red.2 _ bb).1

theorem red_touch (hr : Binding R t y) (red : Shape32.Reduced G t y (R 2) (R 3))
    (ev : V = R 2 ∪ R 3) (ht : t ∈ ancestors G V)
    (av : a ∈ V) (sink : ∀ c ∈ ancestors G V, a ∉ G c) :
    (a ∈ R 2 → ¬ Disjoint (scope G (band G V a)) (insert t (R 3))) ∧
    (a ∈ R 3 → ¬ Disjoint (scope G (band G V a)) (R 2)) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have anc (c) (hc : c ∈ ancestors G (insert a (insert t (R 3) ∪ R 2 \ {a}))) :
      c ∈ ancestors G V := by
    apply back_prop G _ (· ∈ ancestors G V) _ (fun _ h _ e => ancestors_parent_closed _ _ h e) c hc
    intro k hk
    rcases mem_insert.mp hk with e|h
    · subst k; exact seed_mem_ancestors _ _ av
    rcases mem_union.mp h with m|m
    · rcases mem_insert.mp m with rfl|g
      · exact ht
      exact seed_mem_ancestors _ _ (ev ▸ mem_union_right _ g)
    exact seed_mem_ancestors _ _ (ev ▸ mem_union_left _ (mem_sdiff.mp m).1)
  constructor
  · intro aa d
    apply (red.1 _ aa).2
    apply sep_coloring (fun i => i ∈ band G V a ∧ (i = a ∨ i ∉ V))
    · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨in_band.mpr clan_self,.inl rfl⟩
    · exact fun i hi p => disjoint_left.mp d (self_scope p.1) hi
    rw [union_assoc,singleton_union]
    intro c hc i hi ni j hj nj
    have cv := anc c hc
    have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ R 2 \ {a}) :
        (k ∈ band G V a ∧ (k = a ∨ k ∉ V)) ↔ c ∈ band G V a := by
      by_cases kv : k ∈ V
      · by_cases ka : k = a
        · subst k
          have e := (mem_insert.mp hk).resolve_right (sink _ cv)
          rw [← e]; simp
        have b := (mem_union.mp (ev ▸ kv)).resolve_left (fun g => nk (mem_sdiff.mpr ⟨g,by simp [ka]⟩))
        exact iff_of_false (by simp [ka,kv]) (fun h => disjoint_left.mp d
          (in_scope.mpr ⟨_,h,hk⟩) (mem_insert_of_mem b))
      simp only [kv,not_false_eq_true,or_true,and_true,in_band]
      rcases mem_insert.mp hk with rfl|e
      · rfl
      exact clan_edge cv e kv
    exact (aux _ hi ni).trans (aux _ hj nj).symm
  intro bb d
  apply (red.2 _ bb).2
  have e : R 3 \ {a} = V \ insert a (R 2) := by
    ext i
    have : i ∈ R 3 → i ∉ R 2 := fun h => disjoint_right.mp ab h
    rw [ev]; simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [e]
  exact sink_block (seed_mem_ancestors _ _ av) (in_band.mpr clan_self) av sink
    (by rw [ev]; exact subset_union_left) d

structure Pure (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) (t y : Fin n)
    (V : Finset (Fin n)) : Prop where
  ac : Acyclic G
  bind : Binding R t y
  val : SetFormula.ValidAll G (Shape32.F.bindSets R) t y
  red : Shape32.Reduced G t y (R 2) (R 3)
  ev : V = R 2 ∪ R 3
  ht : t ∈ ancestors G V
  d : Disjoint (scope G (band G V t)) (R 2)

namespace Pure
variable (s : Pure G R t y V)
include s
theorem nt : t ∉ V := by rw [s.ev]; simp [(apart s.bind).2.1,(apart s.bind).2.2.1]
theorem ny : y ∉ insert t V := by
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart s.bind
  simp [s.ev,ty.symm,ya,yb]
theorem top_band (top : Top G V t y h) (ah : h ∈ ancestors G V) :
    Disjoint (scope G (band G V h)) (R 2) ∨
    (Disjoint (scope G (band G V h)) (R 3) ∧ t ∉ band G V h ∧ h ∈ canopy G (insert t V) y) := by
  by_cases b : t ∈ band G V h
  · exact Or.inl (by rw [← band_of_mem b]; exact s.d)
  have cy := top.resolve_left fun p => b (by
    rw [band_of_mem (band_to_top s.ht p)]
    exact in_band.mpr clan_self)
  exact (y_pure s.ac s.bind s.val s.ev cy ah b).imp_right fun h => ⟨h.1,b,cy⟩

theorem terminal (av : a ∈ V) (sink : ∀ c ∈ ancestors G V, a ∉ G c) :
    a ∈ scope G (canopy G (insert t V) y) := by
  obtain ⟨c,z,e⟩ := red_zone s.bind s.red s.ev av
  rcases z with (tc|yc)|⟨h,top,ah,b⟩
  · have ca := clan_sub s.ht (in_band.mp (band_to_top s.ht tc))
    have eq := (mem_insert.mp e).resolve_right (sink _ ca)
    exact (hidden_top s.nt tc (eq ▸ av)).elim
  · exact in_scope.mpr ⟨_,yc,e⟩
  have eq := (mem_insert.mp e).resolve_right (sink _ (clan_sub ah (in_band.mp b)))
  subst c
  have m := red_touch s.bind s.red s.ev s.ht av sink
  rw [band_of_mem b] at m
  rcases s.top_band top ah with d|⟨d,nt,_⟩
  · rcases mem_union.mp (s.ev ▸ av) with aa|bb
    · exact (disjoint_left.mp d (self_scope b) aa).elim
    exact (m.2 bb d).elim
  have aa := (mem_union.mp (s.ev ▸ av)).resolve_right (disjoint_left.mp d (self_scope b))
  apply (m.1 aa (disjoint_insert_right.mpr ⟨?_,d⟩)).elim
  intro h
  obtain ⟨c,bc,e⟩ := in_scope.mp h
  rcases mem_insert.mp e with rfl|e
  · exact nt bc
  exact nt (in_band.mpr ((clan_edge (clan_sub ah (in_band.mp bc)) e s.nt).mpr (in_band.mp bc)))

abbrev Blue (_s : Pure G R t y V) (k : Fin n) :=
  ∃ b ∈ R 3, b ∈ scope G (canopy G (insert t V) y) ∧ Reach (under G {t}) k b

theorem separate (p : s.Blue i) (r : Reach (under G {t}) i j)
    (u : YInput G V (R 2) (R 3) t y j) : False := by
  obtain ⟨v,b,c,q⟩ := p
  exact y_disjoint_cut s.ac s.bind s.val s.ev u
    ⟨c,(ne_of_mem_of_not_mem b (apart s.bind).2.2.1).symm,.inl b⟩ r q

theorem before (p : s.Blue i) (q : Reach G i t) : False := by
  obtain ⟨v,b,c,r⟩ := p
  have sj := sub_under G {t}
  have tb := (apart s.bind).2.2.1
  have nt : t ∉ ancestors (under G {t}) {v} := by
    rw [mem_ancestors_singleton_iff]; intro f
    exact ne_of_mem_of_not_mem b tb
      (reach_from_sink (fun _ h => (mem_sdiff.mp h).2 (mem_singleton_self _)) f).symm
  have sep := inner_avoid s.ac s.bind s.val (congrArg (insert t) s.ev) sj
    (sepSub sj (side_separate s.ev s.nt s.ht s.d)) nt (singleton_subset_iff.mpr c)
    (.inl (singleton_subset_iff.mpr (mem_insert_of_mem b)))
  exact SetTools.not_sep_of_common_source _ _ (show (under G {t}).Sub (under G {t}) from fun _ => Subset.rfl)
    v t ∅ (notMem_empty _) (notMem_empty _) (fun _ _ _ u => notMem_empty _ u) i r (under_self s.ac q) sep

theorem forward (p : s.Blue i) (e : Reach (under G {t}) i j) (aj : j ∈ ancestors G V) : s.Blue j := by
  obtain ⟨a,av,q,f⟩ := terminal_reach s.ac aj
  have cp := s.terminal av f
  have r := reach_under_of_no_through {t} q (by
    simp only [mem_singleton,forall_eq]
    exact fun h => s.before p ((reach_mono (sub_under _ _) e).trans h.1))
  rcases mem_union.mp (s.ev ▸ av) with aa|bb
  · exact (s.separate p (e.trans r)
      ⟨cp,(ne_of_mem_of_not_mem aa (apart s.bind).2.1).symm,.inl aa⟩).elim
  exact ⟨_,bb,cp,r⟩

theorem within (ah : h ∈ ancestors G V) (nt : t ∉ band G V h)
    (bi : i ∈ band G V h) (bj : j ∈ band G V h) (p : s.Blue i) : s.Blue j := by
  refine (clan_ind ah s.Blue ?_ bi bj).mp p
  intro c hc k e nk
  have ck : k ∈ band G V h :=
    in_band.mpr ((clan_edge (clan_sub ah (in_band.mp hc)) e nk).mpr (in_band.mp hc))
  have r : Reach (under G {t}) k c :=
    .single (mem_sdiff.mpr ⟨e,by simp [ne_of_mem_of_not_mem ck nt]⟩)
  refine ⟨fun m => s.forward m r (clan_sub ah (in_band.mp hc)),?_⟩
  rintro ⟨b,hb,sc,q⟩
  exact ⟨_,hb,sc,r.trans q⟩

theorem outer (aa : a ∈ R 2) (p : s.Blue a) : False := by
  have at' := ne_of_mem_of_not_mem aa (apart s.bind).2.1
  obtain ⟨c,z,e⟩ := red_zone s.bind s.red s.ev (show a ∈ V by rw [s.ev]; exact mem_union_left _ aa)
  have r : Reach (under G {t}) a c := by
    rcases mem_insert.mp e with rfl|e
    · exact .refl
    exact .single (mem_sdiff.mpr ⟨e,by simp [at']⟩)
  rcases z with (tc|yc)|⟨h,top,ah,b⟩
  · exact disjoint_left.mp s.d (in_scope.mpr ⟨_,band_to_top s.ht tc,e⟩) aa
  · exact s.separate p .refl ⟨in_scope.mpr ⟨_,yc,e⟩,at'.symm,.inl aa⟩
  obtain ⟨d,nt,cy⟩ := (s.top_band top ah).resolve_left
    (fun d => disjoint_left.mp d (in_scope.mpr ⟨_,b,e⟩) aa)
  have hc := s.forward p r (clan_sub ah (in_band.mp b))
  have hh := s.within ah nt b (in_band.mpr clan_self) hc
  have nv := hidden_top s.ny cy
  exact s.separate hh .refl ⟨self_scope cy,ne_of_mem_of_not_mem (mem_insert_self _ _) nv,
    .inr ⟨fun v => nv (mem_insert_of_mem v),_,ah,in_band.mpr clan_self,d⟩⟩

theorem impossible : False := by
  obtain ⟨a,av,p,k⟩ := terminal_reach s.ac s.ht
  have z := s.terminal av k
  have at' := ne_of_mem_of_not_mem av s.nt
  rcases mem_union.mp (s.ev ▸ av) with aa|bb
  · apply tip_pre s.ac s.bind s.val (congrArg (insert t) s.ev) _ aa p
    obtain ⟨c,cy,e⟩ := in_scope.mp z
    have u : a ∈ insert t V := mem_insert_of_mem av
    exact ⟨u,c,cy,(mem_insert.mp e).resolve_left (ne_of_mem_of_not_mem u (hidden_top s.ny cy))⟩
  obtain ⟨b,sc,ba⟩ := not_disjoint_iff.mp ((red_touch s.bind s.red s.ev s.ht av k).2 bb)
  have nt : t ∉ band G V a := fun e => disjoint_left.mp s.d (by rwa [band_of_mem e]) ba
  obtain ⟨c,bc,e⟩ := in_scope.mp sc
  have bl := s.within (seed_mem_ancestors _ _ av) nt (in_band.mpr clan_self) bc
    ⟨_,bb,z,.refl⟩
  apply s.outer ba
  rcases mem_insert.mp e with e|g
  · exact e.symm ▸ bl
  obtain ⟨j,hj,cj,r⟩ := bl
  exact ⟨j,hj,cj,r.head (mem_sdiff.mpr ⟨g,by simp [ne_of_mem_of_not_mem ba (apart s.bind).2.1]⟩)⟩

end Pure

theorem necessary_unmixed (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (red : Shape32.Reduced G t y (R 2) (R 3))
    (no : ¬ MixedBand G (R 2 ∪ R 3) (R 2) (R 3) t) : Shape32.H n G R := by
  by_cases ht : t ∈ ancestors G (R 2 ∪ R 3)
  case neg => exact necessary_pre hG hr hv ht
  have nt : t ∉ R 2 ∪ R 3 := by simp [(apart hr).2.1,(apart hr).2.2.1]
  by_cases d : Disjoint (scope G (band G (R 2 ∪ R 3) t)) (R 2)
  · exact (Pure.impossible ⟨hG,hr,hv,red,rfl,ht,d⟩).elim
  have db := of_not_not fun n => no ⟨d,n⟩
  have sep := side_separate (union_comm _ _) nt ht db
  exact necessary_cancel hG hr hv sep

theorem necessary_of_mixed_descendant
    (solve : ∀ n (G : Graph (Fin n)), Acyclic G →
      (∀ J : Graph (Fin n), J.Sub G → J ≠ G →
        ∀ (Q : Fin 4 → Finset (Fin n)) (s r : Fin n), Binding Q s r →
          SetFormula.ValidAll J (Shape32.F.bindSets Q) s r → Shape32.H n J Q) →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (Shape32.F.bindSets R) t y → Unresolved G t y (R 2) (R 3) →
        t ∈ ancestors G (R 2 ∪ R 3) → MixedBand G (R 2 ∪ R 3) (R 2) (R 3) t →
        Shape32.H n G R) :
    Formula.SetNecessary Shape32.F Shape32.H := by
  apply necessary_of_unresolved
  intro n G hG smaller R t y hr hv u
  by_cases ht : t ∈ ancestors G (R 2 ∪ R 3)
  case neg => exact necessary_pre hG hr hv ht
  by_cases d : MixedBand G (R 2 ∪ R 3) (R 2) (R 3) t
  · exact solve n G hG smaller R t y hr hv u ht d
  exact necessary_unmixed hG hr hv u.reduced d

/-- Signs carried by the edges of a whole component with treatment
inside it. The diagonal bit at treatment switches off all incident
tables at the treatment level used for the effect. -/
structure Switch (G : Graph (Fin n)) (V : Finset (Fin n)) (t : Fin n)
    (D : Finset (Fin n)) where
  net : Network G V t t
  ac : Acyclic G
  nt : t ∉ V
  out : ∃ c, (t,c) ∈ net.E
  dv : D ⊆ V
  cover : ∀ i ∈ net.H, i ∈ V → i ∈ D
  point : Fin n → Fin n
  atH : ∀ i ∈ D, point i ∈ net.H
  localP : ∀ i ∈ D, i ∈ insert (point i) (G (point i))
  self : ∀ i ∈ D, i ∈ net.H → point i = i

variable {D : Finset (Fin n)}

theorem switches (ac : Acyclic G) (nt : t ∉ V) (ht : t ∈ ancestors G V)
    (dv : D ⊆ V) (cov : band G V t ∩ V ⊆ D)
    (sc : D ⊆ scope G (band G V t)) : Nonempty (Switch G V t D) := by
  classical
  have b : t ∈ band G V t := in_band.mpr clan_self
  obtain ⟨N,en⟩ := build_net G V (band G V t) t t b
    (fun i hi ni _ => band_child ht hi ni) (by
      intro P u k i hi
      exact (clan_ind ht P (fun c hc p e np => k c hc p e np
        (in_band.mpr ((clan_edge (clan_sub ht (in_band.mp hc)) e np).mpr (in_band.mp hc)))) b hi).mp u)
  have pick (i) : ∃ j, i ∈ D → j ∈ N.H ∧ i ∈ insert j (G j) ∧ (i ∈ N.H → j = i) := by
    by_cases id : i ∈ D
    case neg => exact ⟨i,fun g => (id g).elim⟩
    by_cases ih : i ∈ N.H
    · exact ⟨i,fun _ => ⟨ih,mem_insert_self _ _,fun _ => rfl⟩⟩
    obtain ⟨c,hc,e⟩ := in_scope.mp (sc id)
    exact ⟨c,fun _ => ⟨by rwa [en],e,fun h => (ih h).elim⟩⟩
  let f i := (pick i).choose
  have hf (i) := (pick i).choose_spec
  obtain ⟨c,hc,e⟩ := band_child ht b nt
  let N' : Network G V t t := {
    N with
    E := insert (t,c) N.E
    edge := by
      intro a ha; rcases mem_insert.mp ha with rfl|g
      · exact ⟨N.start,by rw [en]; exact hc,nt,e⟩
      exact N.edge a g
    exit := by
      intro i hi ni it; obtain ⟨j,hj⟩ := N.exit _ hi ni it
      exact ⟨_,mem_insert_of_mem hj⟩
    connected := fun S hs u k => N.connected S hs u (fun a ha => k a (mem_insert_of_mem ha))
  }
  exact ⟨⟨N',ac,nt,⟨c,mem_insert_self _ _⟩,dv,fun i hi vi =>
    cov (mem_inter.mpr ⟨en ▸ (show i ∈ N.H from hi),vi⟩),f,fun i hi => (hf i hi).1,
    fun i hi => (hf i hi).2.1,fun i hi => (hf i hi).2.2⟩⟩

namespace Switch
variable (s : Switch G V t D)
abbrev Bit (n : ℕ) := Fin n → Fin n → ℝ

def gate (t : Fin n) (w : Scene n m) : ℝ := if tint (w t) t = 1 then 1 else 0

def guard (G : Graph (Fin n)) (t i : Fin n) (w : Scene n m) :=
  if t ∈ insert i (G i) then gate t w else 1

def ann (k : Fin n → Fin m → ℝ) (i : Fin n) (w : Scene n m) :=
  ∏ j ∈ D, if s.point j = i then tint (w j) j * k j (core (w j)) else 1

def row (k : Fin n → Fin m → ℝ) (i : Fin n) (w : Scene n m) :=
  if i ∈ s.net.H then (guard G t i w * s.ann k i w) * signs s.net.E (tint ∘ w) i else 0

theorem row_local (k : Fin n → Fin m → ℝ) (i) (w u : Scene n m)
    (e : ∀ j ∈ insert i (G i), w j = u j) : s.row k i w = s.row k i u := by
  have a : s.ann k i w = s.ann k i u := by
    apply prod_congr rfl; intro j hj; split
    next eq => rw [e j (eq ▸ s.localP j hj)]
    rfl
  have b : guard G t i w = guard G t i u := by
    unfold guard; split
    next h => rw [gate,gate,e _ h]
    rfl
  have c : signs s.net.E (tint ∘ w) i = signs s.net.E (tint ∘ u) i := by
    apply prod_congr rfl
    intro v hv
    simp only [Function.comp_apply]
    by_cases h : i = v.1
    · rw [e _ (by rw [h]; exact mem_insert_self _ _)]
    by_cases g : i = v.2
    · rw [e _ (by rw [g]; exact mem_insert_of_mem (s.net.edge _ hv).2.2.2)]
    simp [g,h]
  unfold row
  rw [a,b,c]

theorem abs_tint (v : Colors n m) (i) : |tint v i| = 1 := by unfold tint; split <;> norm_num

theorem absprod {ι : Type} (S : Finset ι) (f : ι → ℝ)
    (b : ∀ i ∈ S, |f i| ≤ 1) : |∏ i ∈ S, f i| ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S ni ih =>
    rw [prod_insert ni,abs_mul]
    exact mul_le_one₀ (b i (mem_insert_self _ _)) (abs_nonneg _)
      (ih fun j hj => b _ (mem_insert_of_mem hj))

theorem row_bound {k : Fin n → Fin m → ℝ} (bd : ∀ j v, |k j v| ≤ 1) (i w) :
    |s.row k i w| ≤ 1 := by
  unfold row; split
  case isFalse => simp
  rw [abs_mul,abs_mul]
  refine mul_le_one₀ ?_ (abs_nonneg _) ?_
  · refine mul_le_one₀ ?_ (abs_nonneg _) ?_
    · unfold guard gate; split_ifs <;> norm_num
    apply absprod; intro j _
    split
    · rw [abs_mul,abs_tint,one_mul]; exact bd _ _
    simp
  apply absprod; intro e _
  rw [abs_mul]
  split_ifs <;> simp [abs_tint]

theorem ann_rev (k : Fin n → Fin m → ℝ) (i) (w : Scene n m)
    (ne : a ≠ j) : s.ann k i (reverseBit w a j) = s.ann k i w := by
  apply prod_congr rfl
  intro l hl
  have h : (l,l) ≠ (a,j) := by simp; grind
  have r := reverse_prop w a j
  rw [r.2.2.2 _ _ h,show core (reverseBit w a j l) = core (w l) from congrFun r.2.1 l]

theorem guard_rev (G : Graph (Fin n)) (t i) (w : Scene n m) (ne : a ≠ j) :
    guard G t i (reverseBit w a j) = guard G t i w := by
  have h : (t,t) ≠ (a,j) := by simp; grind
  unfold guard gate
  rw [(reverse_prop w a j).2.2.2 _ _ h]

theorem rev_tail (k : Fin n → Fin m → ℝ) (i j) (e : (i,j) ∈ s.net.E) (w : Scene n m) :
    s.row k i (reverseBit w i j) = -s.row k i w := by
  have ne : j ≠ i := fun f => not_loop s.ac s.net i (f ▸ e)
  have r := reverse_prop w i j
  have sig := sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w)
    {i} e (by simp [ne]) r.2.2.1 r.2.2.2
  rw [prod_singleton,prod_singleton] at sig
  simp only [row,guard_rev G t i w ne.symm,s.ann_rev k i w ne.symm,sig]
  split <;> ring

theorem rev_diag (k : Fin n → Fin m → ℝ) (i) (hi : i ∈ s.net.H) (iv : i ∈ V) (w : Scene n m) :
    s.row k i (reverseBit w i i) = -s.row k i w := by
  have r := reverse_prop w i i
  have tn := ne_of_mem_of_not_mem iv s.nt
  have id := s.cover i hi iv
  have g : guard G t i (reverseBit w i i) = guard G t i w := by
    unfold guard gate
    rw [r.2.2.2 _ _ (by simp [tn.symm])]
  have y : signs s.net.E (tint ∘ reverseBit w i i) i = signs s.net.E (tint ∘ w) i := by
    apply prod_congr rfl
    intro e he
    have h : (e.1,e.2) ≠ (i,i) := fun h => not_loop s.ac s.net i (h ▸ he)
    simp only [Function.comp_apply,r.2.2.2 _ _ h]
  have b : s.ann k i (reverseBit w i i) = -s.ann k i w := by
    unfold ann
    rw [← mul_prod_erase _ _ id,← mul_prod_erase D _ id]
    simp only [s.self _ id hi,ite_true,r.2.2.1,
      show core (reverseBit w i i i) = core (w i) from congrFun r.2.1 i,neg_mul]
    congr 2
    apply prod_congr rfl
    intro u hu
    have u' := (mem_erase.mp hu).1
    rw [r.2.2.2 _ _ (by simp [u']),show core (reverseBit w i i u) = core (w u) from congrFun r.2.1 u]
  simp [row,hi,y,g,b]

theorem row_norm (M : Model G (fun _ => Fin m)) (k : Fin n → Fin m → ℝ) (i w) :
    ∑ v, (wide M).cpt i w v * s.row k i (Function.update w i v) = 0 := by
  by_cases hi : i ∈ s.net.H
  case neg => simp [row,hi]
  obtain ⟨j,h⟩ : ∃ j, ∀ z, s.row k i (reverseBit z i j) = -s.row k i z := by
    by_cases v : i ∈ V
    · exact ⟨_,s.rev_diag k i hi v⟩
    have f : ∃ j, (i,j) ∈ s.net.E := by
      by_cases it : i = t
      · subst i; exact s.out
      exact s.net.exit i hi v it
    obtain ⟨j,e⟩ := f
    exact ⟨_,s.rev_tail k i j e⟩
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  have e : Function.update w i (toggle v j) = reverseBit (Function.update w i v) i j := by
    simp [reverseBit]
  rw [e,h]
  simp only [wide,(toggled v j).2.1,mul_neg]

def model (M : Model G (fun _ => Fin m)) (k : Fin n → Fin m → ℝ) (bd : ∀ i v, |k i v| ≤ 1) :
    Model G (fun _ => Colors n m) where
  cpt i w v := (wide M).cpt i w v * (1 + 1/2 * s.row k i (Function.update w i v))
  pos := by
    intro i w v
    apply mul_pos ((wide M).pos _ _ _)
    linarith [(abs_le.mp (s.row_bound bd i (Function.update w i v))).1]
  local_ := by
    intro i w u e
    funext v
    rw [(wide M).local_ _ _ _ e]
    have h : s.row k i (Function.update w i v) = s.row k i (Function.update u i v) := by
      apply s.row_local
      intro j hj
      by_cases eq : j = i
      · simp [eq]
      rw [Function.update_of_ne eq,Function.update_of_ne eq,e _ ((mem_insert.mp hj).resolve_left eq)]
    rw [h]
  norm := by
    intro i w
    simp only [mul_add,mul_one,mul_left_comm ((wide M).cpt i w _) (1/2),sum_add_distrib,
      ← mul_sum,s.row_norm,(wide M).norm,mul_zero,add_zero]

theorem prod_rows (k : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (ss : S ⊆ s.net.H) (w : Scene n m) :
    (∏ i ∈ S, s.row k i w) =
      (∏ i ∈ S, guard G t i w * s.ann k i w) * ∏ i ∈ S, signs s.net.E (tint ∘ w) i := by
  rw [← prod_mul_distrib]
  exact prod_congr rfl (fun i hi => ite_eq_left (ss hi))

theorem boundary (S : Finset (Fin n)) (ss : S ⊆ s.net.H) (ne : S ≠ s.net.H) (ns : S ≠ ∅) :
    ∃ e ∈ s.net.E, ¬ (e.1 ∈ S ↔ e.2 ∈ S) := by
  by_contra hn
  have same (e) (he : e ∈ s.net.E) : e.1 ∈ S ↔ e.2 ∈ S := by_contra fun u => hn ⟨e,he,u⟩
  by_cases b : t ∈ S
  · exact ne (s.net.connected _ ss b same)
  have q := s.net.connected (s.net.H \ S) sdiff_subset (mem_sdiff.mpr ⟨s.net.start,b⟩)
    (fun e he => by simp [(s.net.edge _ he).1,(s.net.edge _ he).2.1,same e he])
  obtain ⟨u,hu⟩ := ne_empty_iff_nonempty.mp ns
  exact (mem_sdiff.mp (show u ∈ s.net.H \ S by rw [q]; exact ss hu)).2 hu

theorem edge_flip (k : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (ss : S ⊆ s.net.H)
    (e : (i,j) ∈ s.net.E) (cut : ¬ (i ∈ S ↔ j ∈ S)) (w : Scene n m) :
    (∏ a ∈ S, s.row k a (reverseBit w i j)) = -(∏ a ∈ S, s.row k a w) := by
  have r := reverse_prop w i j
  have ne : i ≠ j := fun f => not_loop s.ac s.net _ (f ▸ e)
  rw [s.prod_rows k S ss,s.prod_rows k S ss,sign_cut (bit' := tint ∘ reverseBit w i j)
    (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
  simp only [guard_rev _ _ _ _ ne,s.ann_rev k _ _ ne,mul_neg]

def sig (D : Finset (Fin n)) (k : Fin n → Fin m → ℝ) (w : Scene n m) :=
  ∏ j ∈ D, tint (w j) j * k j (core (w j))

theorem total_rows (k : Fin n → Fin m → ℝ) (w : Scene n m) :
    (∏ i ∈ s.net.H, s.row k i w) = gate t w * sig D k w := by
  have e : (∏ i ∈ s.net.H, signs s.net.E (tint ∘ w) i) = 1 := by
    rw [signs_prod]
    apply prod_eq_one
    intro v hv
    rw [ite_eq_left (s.net.edge v hv).1,ite_eq_left (s.net.edge v hv).2.1]
    simp only [Function.comp_apply,tint]; split <;> norm_num
  have a : (∏ i ∈ s.net.H, s.ann k i w) = sig D k w := by
    unfold ann sig
    rw [prod_comm]
    apply prod_congr rfl
    intro i hi
    simp [prod_ite_eq,s.atH _ hi]
  have b : (∏ i ∈ s.net.H, guard G t i w) = gate t w := by
    by_cases h : tint (w t) t = 1
    · simp [guard,gate,h]
    rw [prod_eq_zero s.net.start (by simp [guard,gate,h])]
    simp [gate,h]
  rw [s.prod_rows k _ Subset.rfl,e,mul_one,prod_mul_distrib,a,b]

theorem dead (k : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (w : Scene n m)
    (h : gate t w = 0) (f : ∃ i ∈ S, t ∈ insert i (G i)) :
    (∏ i ∈ S, s.row k i w) = 0 := by
  obtain ⟨i,hi,g⟩ := f
  exact prod_eq_zero hi (by simp [row,guard,g,h])

theorem partial_zero (k : Fin n → Fin m → ℝ) (S : Finset (Fin n)) (ns : S ≠ ∅)
    (ne : S ≠ s.net.H) (T : Finset (Scene n m)) (P : Scene n m → ℝ)
    (keep : ∀ i ∉ V, i ≠ t → ∀ j w, w ∈ T → reverseBit w i j ∈ T)
    (inv : ∀ i ∉ V, i ≠ t → ∀ j w, P (reverseBit w i j) = P w)
    (onT : (∀ j w, w ∈ T → reverseBit w t j ∈ T) ∧
        (∀ j w, P (reverseBit w t j) = P w) ∨
      ∀ w ∈ T, gate t w = 0 ∨ P w = 0) :
    ∑ w ∈ T, P w * ∏ i ∈ S, s.row k i w = 0 := by
  by_cases sub : S ⊆ s.net.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [row,ni]),mul_zero]
  obtain ⟨⟨i,j⟩,e,c⟩ := s.boundary S sub ne ns
  have nv : i ∉ V := (s.net.edge _ e).2.2.1
  have go (mem : ∀ w ∈ T, reverseBit w i j ∈ T)
      (eq : ∀ w, P (reverseBit w i j) = P w) :
      ∑ w ∈ T, P w * ∏ i ∈ S, s.row k i w = 0 := by
    apply vanish _ _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) mem
    intro w
    rw [eq,s.edge_flip k _ sub e c,mul_neg]
  by_cases it : i = t
  case neg => exact go (keep i nv it j) (inv i nv it j)
  subst i
  rcases onT with ⟨mem,eq⟩|off
  · exact go (mem j) (eq j)
  apply sum_eq_zero; intro w hw
  rcases off w hw with h|h
  · rw [s.dead k S w h,mul_zero]
    by_cases u : t ∈ S
    · exact ⟨_,u,mem_insert_self _ _⟩
    have v : j ∈ S := by_contra fun n => c (iff_of_false u n)
    exact ⟨j,v,mem_insert_of_mem (s.net.edge _ e).2.2.2⟩
  rw [h,zero_mul]

variable {k : Fin n → Fin m → ℝ}

def scale (s : Switch G V t D) : ℝ := (1/2 : ℝ)^s.net.H.card / 2

theorem scale_pos : 0 < s.scale := div_pos (pow_pos (by norm_num) _) (by norm_num)
theorem scale_lt : s.scale < 1 := by
  have h : (1/2 : ℝ)^s.net.H.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold scale; linarith

theorem expand (k : Fin n → Fin m → ℝ) (T : Finset (Scene n m)) (P : Scene n m → ℝ)
    (U : Finset (Fin n)) (keep : ∀ i ∉ V, i ≠ t → ∀ j w, w ∈ T → reverseBit w i j ∈ T)
    (inv : ∀ i ∉ V, i ≠ t → ∀ j w, P (reverseBit w i j) = P w)
    (onT : (∀ j w, w ∈ T → reverseBit w t j ∈ T) ∧
        (∀ j w, P (reverseBit w t j) = P w) ∨
      ∀ w ∈ T, gate t w = 0 ∨ P w = 0) :
    (∑ w ∈ T, P w * ∏ i ∈ U, (1 + 1/2 * s.row k i w)) =
    (∑ w ∈ T, P w) + if s.net.H ⊆ U then
      (1/2 : ℝ)^s.net.H.card * ∑ w ∈ T, P w * (gate t w * sig D k w) else 0 := by
  have ex (w : Scene n m) : (∏ i ∈ U, (1 + 1/2 * s.row k i w)) =
      ∑ S ∈ U.powerset, (1/2 : ℝ)^S.card * ∏ i ∈ S, s.row k i w := by
    simp only [add_comm (1 : ℝ) _,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  rw [sum_congr rfl (fun w _ => congrArg (P w * ·) (ex w))]
  simp only [mul_sum]
  rw [sum_comm,← add_sum_erase _ _ (mem_powerset.mpr (empty_subset _))]
  simp only [card_empty,pow_zero,prod_empty,one_mul,mul_one]
  apply congrArg (_ + ·)
  have ne : s.net.H ≠ ∅ := ne_empty_iff_nonempty.mpr ⟨_,s.net.start⟩
  have z (S) (hs : S ∈ U.powerset.erase ∅) (sn : S ≠ s.net.H) :
      (∑ w ∈ T, P w * ((1/2 : ℝ)^S.card * ∏ i ∈ S, s.row k i w)) = 0 := by
    simp only [mul_left_comm (P _) ((1/2 : ℝ)^S.card),← mul_sum,
      s.partial_zero k S (mem_erase.mp hs).1 sn T P keep inv onT,mul_zero]
  split
  next h =>
    rw [sum_eq_single_of_mem _ (mem_erase.mpr ⟨ne,mem_powerset.mpr h⟩) z]
    apply sum_congr rfl
    intro w _
    rw [s.total_rows,mul_left_comm]
  next h => exact sum_eq_zero fun S hs => z S hs (by rintro rfl; exact h (mem_powerset.mp (mem_erase.mp hs).2))

theorem sig_reverse (i) (hi : i ∈ D) (k : Fin n → Fin m → ℝ) (w : Scene n m) :
    sig D k (reverseBit w i i) = -sig D k w := by
  have r := reverse_prop w i i
  unfold sig
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase D _ hi]
  simp only [r.2.2.1,show core (reverseBit w i i i) = core (w i) from congrFun r.2.1 i,neg_mul]
  congr 2
  apply prod_congr rfl
  intro j hj
  have n := (mem_erase.mp hj).1
  rw [r.2.2.2 _ _ (by simp [n]),show core (reverseBit w i i j) = core (w j) from congrFun r.2.1 j]

theorem inv_mass (M : Model G (fun _ => Fin m)) (i j) (w : Scene n m) :
    (wide M).joint (reverseBit w i j) = (wide M).joint w := by
  apply prod_congr rfl
  intro a _
  have e := (reverse_prop w i j).2.1
  have h : core (reverseBit w i j a) = core (w a) := congrFun e a
  simp only [wide,e,h]

theorem inv_mem (x : Scene n m) (i) (ni : i ∉ U) (j w)
    (h : w ∈ agree U x) : reverseBit w i j ∈ agree U x := by
  refine mem_agree.mpr fun a ha => ?_
  rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha ni),mem_agree.mp h a ha]

theorem joint (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1) (w : Scene n m) :
    (s.model M k bd).joint w = (wide M).joint w * ∏ i, (1 + 1/2 * s.row k i w) := by
  simp only [Model.joint,model,prod_mul_distrib,Function.update_eq_self]

theorem marg_sub (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1)
    (x : Scene n m) (uv : U ⊆ V) (miss : ¬ D ⊆ U) :
    marg (s.model M k bd).joint U x = marg (wide M).joint U x := by
  simp only [marg_eq_agree,s.joint M bd]
  rw [s.expand k _ _ _ (fun i ni _ => inv_mem x i (fun h => ni (uv h)))
    (fun i _ _ => inv_mass M i) (Or.inl ⟨inv_mem x t (fun h => s.nt (uv h)),inv_mass M t⟩),
    ite_eq_left (subset_univ _)]
  obtain ⟨i,hi,ni⟩ := not_subset.mp miss
  have ne := ne_of_mem_of_not_mem (s.dv hi) s.nt
  have e : (∑ w ∈ agree U x, (wide M).joint w * (gate t w * sig D k w)) = 0 := by
    apply vanish _ _ (fun w => reverseBit w i i) (fun w => (reverse_prop w i i).1) (inv_mem x i ni i)
    intro w
    have g : gate t (reverseBit w i i) = gate t w := by
      unfold gate; rw [(reverse_prop w i i).2.2.2 _ _ (by simp [ne.symm])]
    rw [inv_mass,g,sig_reverse _ hi,mul_neg,mul_neg]
  rw [e,mul_zero,add_zero]

theorem marg_V (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1) (x : Scene n m) :
    marg (s.model M k bd).joint V x =
      marg (wide M).joint V x * (1 + s.scale * sig D k x) := by
  simp only [marg_eq_agree,s.joint M bd]
  rw [s.expand k _ _ _ (fun i ni _ => inv_mem x i ni)
    (fun i _ _ => inv_mass M i) (Or.inl ⟨inv_mem x t s.nt,inv_mass M t⟩),ite_eq_left (subset_univ _)]
  have eq (w : Scene n m) (hw : w ∈ agree V x) : sig D k w = sig D k x :=
    prod_congr rfl (fun j hj => by rw [mem_agree.mp hw j (s.dv hj)])
  have p := vanish (agree V x) (fun w => (wide M).joint w * (gate t w - 1/2))
    (fun w => reverseBit w t t) (fun w => (reverse_prop w t t).1) (inv_mem x t s.nt t) (by
      intro w
      rw [inv_mass,gate,gate,(reverse_prop w t t).2.2.1]
      unfold tint; split <;> norm_num <;> ring)
  simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_eq_zero] at p
  rw [sum_congr rfl (fun w hw => show (wide M).joint w * (gate t w * sig D k w) =
    (wide M).joint w * gate t w * sig D k x by rw [eq w hw,mul_assoc]),← sum_mul,p]
  unfold scale; ring

theorem marg_W (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1)
    (x : Scene n m) (hx : gate t x = 0) (f : Vec n m → ℝ) :
    marg (fun w => (s.model M k bd).joint w * f (core ∘ w)) (insert t V) x =
    marg (fun w => (wide M).joint w * f (core ∘ w)) (insert t V) x := by
  let W := insert t V
  let P (w : Scene n m) := (wide M).joint w * f (core ∘ w)
  have off (w) (h : w ∈ agree W x) : gate t w = 0 := by
    rw [gate,mem_agree.mp h t (mem_insert_self _ _)]
    exact hx
  have e := s.expand k (agree W x) P univ
    (fun i ni ne => inv_mem x i (by simp [W,ni,ne]))
    (by intro i ni ne j w; unfold P; rw [inv_mass,(reverse_prop w i j).2.1])
    (Or.inr (fun w hw => Or.inl (off w hw)))
  have z : ∑ w ∈ agree W x, P w * (gate t w * sig D k w) = 0 :=
    sum_eq_zero (fun w hw => by rw [off w hw,zero_mul,mul_zero])
  rw [ite_eq_left (subset_univ _),z,mul_zero,add_zero] at e
  rw [marg_eq_agree,marg_eq_agree,← e]
  apply sum_congr rfl; intro w _
  rw [s.joint M bd,mul_right_comm]

theorem plain_W (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1)
    (x : Scene n m) (hx : gate t x = 0) :
    marg (s.model M k bd).joint (insert t V) x = marg (wide M).joint (insert t V) x := by
  simpa only [mul_one] using s.marg_W M bd x hx (fun _ => 1)

theorem effect (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1)
    (x : Scene n m) (hx : gate t x = 0) (f : Vec n m → ℝ) :
    (∑ w, (s.model M k bd).doJoint {t} x w * f (core ∘ w)) =
    ∑ w, M.doJoint {t} (core ∘ x) w * f w := by
  let P (w : Scene n m) := (wide M).doJoint {t} x w * f (core ∘ w)
  let U := univ \ ({t} : Finset (Fin n))
  have onT (w : Scene n m) (_ : w ∈ univ) : gate t w = 0 ∨ P w = 0 := by
    by_cases ht : w t = x t
    · left; rw [gate,ht]; exact hx
    right; simp [P,Model.doJoint,ht]
  have inv (i) (_ : i ∉ V) (it : i ≠ t) (j w) : P (reverseBit w i j) = P w := by
    have r := reverse_prop w i j
    have g (a) : (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) =
        (wide M).cpt a w (w a) := by
      simp only [wide,r.2.1,show core (reverseBit w i j a) = core (w a) from congrFun r.2.1 a]
    simp only [P,Model.doJoint,mem_singleton,forall_eq,r.2.1,g,
      show reverseBit w i j t = w t by simp [reverseBit,it.symm]]
  have n : ¬ s.net.H ⊆ U := fun h => (mem_sdiff.mp (h s.net.start)).2 (mem_singleton_self _)
  have e := s.expand k univ P U (fun _ _ _ _ _ _ => mem_univ _) inv (Or.inr onT)
  rw [ite_eq_right n,add_zero] at e
  rw [← projected_do s.ac,← e]
  apply sum_congr rfl
  intro w _
  simp only [P,Model.doJoint,model,Function.update_eq_self,prod_mul_distrib]
  split
  · rw [mul_right_comm]
  simp

theorem core_mean (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1)
    (x : Scene n m) (hx : gate t x = 0) (f : Vec n m → ℝ) :
    marg (fun w => (s.model M k bd).joint w * f (core ∘ w)) (insert t V) x /
      marg (s.model M k bd).joint (insert t V) x =
    marg (fun w => M.joint w * f w) (insert t V) (core ∘ x) / marg M.joint (insert t V) (core ∘ x) := by
  rw [s.marg_W M bd x hx,s.plain_W M bd x hx,wide_ratio]

theorem sign_square (k : Fin n → Fin m → ℝ) (w : Scene n m) :
    sig D k w * sig D k w = ∏ i ∈ D, (k i (core (w i)) * k i (core (w i))) := by
  unfold sig
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  unfold tint; split <;> ring


def boost (D : Finset (Fin n)) (k : Fin n → Fin m → ℝ) (l : ℝ) (u : Vec n m) :=
  1 / (1 - l*l * ∏ i ∈ D, (k i (u i) * k i (u i)))

theorem twice {k : Fin n → Fin m → ℝ} (bd : ∀ i v, |k i v| ≤ 1) (w : Scene n m) :
    1 / (1 + s.scale * sig D k w) + 1 / (1 - s.scale * sig D k w) =
      2 * boost D k s.scale (core ∘ w) := by
  let u := s.scale * sig D k w
  have sq : u*u = s.scale*s.scale * ∏ i ∈ D, k i (core (w i)) * k i (core (w i)) := by
    unfold u; rw [mul_mul_mul_comm,sign_square]
  have h : |u| < 1 := by
    unfold u; rw [abs_mul,abs_of_pos s.scale_pos]
    refine lt_of_le_of_lt (mul_le_of_le_one_right s.scale_pos.le ?_) s.scale_lt
    apply absprod
    intro i _; rw [abs_mul,abs_tint,one_mul]; exact bd _ _
  have a : 0 < 1+u := by linarith [(abs_lt.mp h).1]
  have b : 0 < 1-u := by linarith [(abs_lt.mp h).2]
  change 1 / (1+u) + 1 / (1-u) = _
  rw [div_add_div _ _ a.ne' b.ne',show (1+u)*(1-u) = 1-u*u by ring,
    show 1*(1-u) + (1+u)*1 = 2 by ring,sq]
  simp only [boost,Function.comp_apply]; ring

theorem average_bit (jd : j ∈ D) (jb : j ∈ B) (bd : ∀ i v, |k i v| ≤ 1) (x : Scene n m)
    (F : Scene n m → ℝ) (same : ∀ w, F (reverseBit w j j) = F w) :
    (∑ w ∈ off B x, F w * (1 / (1 + s.scale * sig D k w))) =
    ∑ w ∈ off B x, F w * boost D k s.scale (core ∘ w) := by
  let g (w : Scene n m) := F w * (1 / (1 + s.scale * sig D k w))
  have mem (w : Scene n m) (hw : w ∈ off B x) : reverseBit w j j ∈ off B x := by
    simp only [off,mem_filter,mem_univ,true_and] at hw ⊢
    intro a ha
    rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem jb ha).symm,hw _ ha]
  have flip : ∑ w ∈ off B x, g (reverseBit w j j) = ∑ w ∈ off B x, g w :=
    sum_nbij' (fun w => reverseBit w j j) (fun w => reverseBit w j j) mem mem
      (fun w _ => (reverse_prop w j j).1) (fun w _ => (reverse_prop w j j).1) (fun _ _ => rfl)
  apply mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs => lhs; rw [← flip]
  rw [← sum_add_distrib,mul_sum]
  apply sum_congr rfl; intro w _
  unfold g
  rw [same,sig_reverse _ jd,mul_neg,← sub_eq_add_neg,add_comm,← mul_add,s.twice bd,mul_left_comm]

theorem weight_eq (ev : V = A ∪ B) (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1)
    (x : Scene n m) (hx : gate t x = 0) :
    tilt (s.model M k bd) t A B x =
      q (wide M) {t} A B x / q (s.model M k bd) {t} A B x *
      (tilt M t A B (core ∘ x) * (1 / (1 + s.scale * sig D k x))) := by
  rw [← wide_tilt M t A B x]
  have qx := (q_pos (wide M) {t} A B x).ne'
  rw [tilt,tilt,P,P,cond,cond,← ev,singleton_union,s.plain_W M bd x hx,s.marg_V M bd]
  have e {a b c d f : ℝ} (h : f ≠ 0) :
      a/(b*c)/d = f/d * (a/b/f*(1/c)) := by
    rw [show f/d * (a/b/f*(1/c)) = (f*(a/b/f))*(1/c)/d by ring,mul_div_cancel₀ _ h]
    ring
  exact e qx

theorem cond_invariant (ev : V = A ∪ B) (M : Model G (fun _ => Fin m))
    (bd : ∀ i v, |k i v| ≤ 1) (miss : ¬ D ⊆ B) (x : Scene n m) :
    cond (s.model M k bd).joint B ∅ x = cond (wide M).joint B ∅ x := by
  rw [cond,cond,union_empty,s.marg_sub M bd x (by rw [ev]; exact subset_union_right) miss,
    s.marg_sub M bd x (empty_subset _) (fun h => miss (h.trans (empty_subset _)))]

theorem inner_change (ev : V = A ∪ B) (M : Model G (fun _ => Fin m))
    (miss : ¬ D ⊆ B) (jd : j ∈ D) (jb : j ∈ B)
    (bd : ∀ i v, |k i v| ≤ 1) (f : Vec n m → ℝ) (x : Scene n m) (offx : gate t x = 0)
    (center : (∑ w ∈ off B (core ∘ x), cond M.joint B ∅ w *
      (tilt M t A B w * (f w * boost D k s.scale w))) = 0) :
    let N := s.model M k bd
    ∑ w ∈ off B x, cond N.joint B ∅ w * (tilt N t A B w * f (core ∘ w)) = 0 := by
  let N := s.model M k bd
  let r (u : Scene n m) := q (wide M) {t} A B u / q N {t} A B u
  let F (w : Scene n m) := cond (wide M).joint B ∅ w *
    (tilt M t A B (core ∘ w) * f (core ∘ w))
  have same (w) : F (reverseBit w j j) = F w := by
    have m (S) : marg (wide M).joint S (reverseBit w j j) = marg (wide M).joint S w := by
      have e (u : Scene n m) := wide_marg M S u (fun _ => 1)
      simp only [mul_one] at e
      rw [e,e,(reverse_prop w j j).2.1]
    unfold F; rw [cond,cond,m,m,(reverse_prop w j j).2.1]
  have rf : Free B r := (show Free B (q (wide M) {t} A B) from total_free _ _).div (total_free _ _)
  have part (w : Scene n m) (hw : w ∈ off B x) :
      cond N.joint B ∅ w * (tilt N t A B w * f (core ∘ w)) =
      r x * (F w * (1 / (1 + s.scale * sig D k w))) := by
    have nt : t ∉ B := fun h => s.nt (ev ▸ mem_union_right _ h)
    have h : gate t w = 0 := by
      simp only [off,mem_filter] at hw
      rw [gate,hw.2 t nt]; exact offx
    rw [← rf x w hw]
    unfold r F N
    rw [s.cond_invariant ev M _ miss,s.weight_eq ev M _ w h]
    ring
  have avg := projected_adjust (A := ∅) M x (notMem_empty t) (disjoint_empty_left B)
    (fun w => tilt M t A B w * (f w * boost D k s.scale w))
  have em {l : ℕ} (Q : Model G (fun _ => Fin l)) (z : Vec n l) :
      cond Q.joint ∅ ∅ z = 1 := by rw [cond,empty_union,div_self (positive_margin _ _ _).ne']
  simp only [empty_union,em,one_mul,center] at avg
  dsimp only
  rw [sum_congr rfl part,← mul_sum,s.average_bit jd jb bd _ _ same]
  apply mul_eq_zero_of_right
  simpa only [F,mul_assoc] using avg

theorem inner_unit (M : Model G (fun _ => Fin m)) (t : Fin n) (A B : Finset (Fin n)) (x : Vec n m) :
    ∑ w ∈ off B x, cond M.joint B ∅ w * tilt M t A B w = 1 := by
  have f : Free B (q M {t} A B) := total_free _ _
  rw [← div_self (q_pos M {t} A B x).ne']
  conv_rhs => lhs; unfold q av total
  rw [sum_div]
  apply sum_congr rfl
  intro w hw
  rw [tilt,f x w hw,← mul_div_assoc]; rfl

theorem outer_change (ev : V = A ∪ B) (ab : Disjoint A B) (M : Model G (fun _ => Fin m))
    (miss : ¬ D ⊆ B) (jd : j ∈ D) (jb : j ∈ B)
    (bd : ∀ i v, |k i v| ≤ 1) (f h : Vec n m → ℝ) (x : Scene n m) (hx : gate t x = 0)
    (center : ∀ u ∈ off A (core ∘ x), ∑ w ∈ off B u, cond M.joint B ∅ w *
      (tilt M t A B w * ((f w - h u) * boost D k s.scale w)) = 0) :
    let N := s.model M k bd
    (∑ z ∈ off (A ∪ B) x, cond N.joint A ∅ z * (cond N.joint B ∅ z *
      (tilt N t A B z * f (core ∘ z)))) =
    ∑ z ∈ off A (core ∘ x), cond M.joint A ∅ z * h z := by
  let N := s.model M k bd
  have ta : t ∉ A := fun m => s.nt (ev ▸ mem_union_left _ m)
  have ma : ¬ D ⊆ A := fun h => disjoint_right.mp ab jb (h jd)
  have avg := projected_adjust (A := ∅) M x (notMem_empty t) (disjoint_empty_left A) h
  have em {l : ℕ} (Q : Model G (fun _ => Fin l)) (z : Vec n l) :
      cond Q.joint ∅ ∅ z = 1 := by rw [cond,empty_union,div_self (positive_margin _ _ _).ne']
  simp only [empty_union,em,one_mul] at avg
  dsimp only
  rw [← avg,show off (A ∪ B) x = off (B ∪ A) x by rw [union_comm],split_sum ab.symm]
  apply sum_congr rfl
  intro u hu
  have ue : core ∘ u ∈ off A (core ∘ x) := by
    simp only [off,mem_filter,mem_univ,true_and,Function.comp_apply] at hu ⊢
    exact fun i hi => congrArg core (hu i hi)
  have g : gate t u = 0 := by
    simp only [off,mem_filter] at hu
    rw [gate,hu.2 t ta]; exact hx
  have c := s.inner_change ev M miss jd jb bd (fun w => f w - h (core ∘ u)) u g (center _ ue)
  dsimp only at c
  have r := inner_unit N t A B u
  simp only [mul_sub,sum_sub_distrib,← mul_assoc,← sum_mul,sub_eq_zero] at c
  have p : ∑ w ∈ off B u, cond N.joint B ∅ w * (tilt N t A B w * f (core ∘ w)) =
      h (core ∘ u) := by
    simp only [← mul_assoc]
    exact c.trans (by rw [r,one_mul])
  rw [← p,← s.cond_invariant (ev.trans (union_comm _ _)) M bd ma,mul_sum]
  apply sum_congr rfl
  intro w hw
  have q : cond N.joint A ∅ w = cond N.joint A ∅ u := Pfree N (de ab.symm) u w hw
  rw [q]

def flag (U : Finset (Fin n)) (x w : Vec n m) (z : ℝ) : ℝ :=
  if ∀ i ∈ U, w i = x i then 1 else 1 - z*z

def mask (U : Finset (Fin n)) (x : Vec n m) (j : Fin n) (r : ℝ) (i : Fin n) (v : Fin m) : ℝ :=
  if i ∈ U ∧ v ≠ x i then 0 else if i = j then r else 1

theorem mask_bd (U : Finset (Fin n)) (x : Vec n m) (j : Fin n) {r : ℝ}
    (h : |r| ≤ 1) (i v) : |mask U x j r i v| ≤ 1 := by
  unfold mask; split_ifs <;> simp [h]

theorem flag_eq (d : U ⊆ D) (jd : j ∈ D) (x w : Vec n m) (z : ℝ) (hz : 0 < z) (zl : z < s.scale) :
    boost D (mask U x j (z / s.scale)) s.scale w = (1 / (1-z*z)) * flag U x w z := by
  have lt := zl.trans s.scale_lt
  have ne := (sub_pos.mpr ((mul_lt_mul_of_pos_left lt hz).trans (by simpa using lt))).ne'
  unfold boost flag
  split
  next h =>
    have a (i) : mask U x j (z / s.scale) i (w i) = if i = j then z / s.scale else 1 := by
      simp [mask,show ¬ (i ∈ U ∧ w i ≠ x i) from fun g => g.2 (h i g.1)]
    simp only [a]
    have e : (∏ i ∈ D, (if i = j then z / s.scale else 1) * (if i = j then z / s.scale else 1)) =
        (z / s.scale) * (z / s.scale) := by rw [prod_mul_distrib]; simp [prod_ite_eq',jd]
    rw [e,mul_mul_mul_comm,mul_div_cancel₀ _ s.scale_pos.ne',mul_one]
  next h =>
    obtain ⟨i,hi,ne'⟩ : ∃ i ∈ U, w i ≠ x i := by
      by_contra hn; exact h fun i hi => by_contra fun u => hn ⟨i,hi,u⟩
    rw [prod_eq_zero (d hi) (by simp [mask,hi,ne']),mul_zero,sub_zero,div_mul_cancel₀ _ ne]
    norm_num

theorem pol_flag (x w : Vec n m) (U : Finset (Fin n)) : Pol (flag U x w) := by
  have id : Pol (fun z => z) := ⟨1,fun a => ⟨_,deg_const 0 1,by intro z; ring⟩⟩
  by_cases h : ∀ i ∈ U, w i = x i
  · exact ⟨0,by intro a b; simp only [flag,ite_eq_left h]⟩
  have e : flag U x w = fun z => 1 + (-1) * (z*z) := by
    funext z; simp [flag,h,sub_eq_add_neg]
  rw [e]
  exact pol_add ⟨0,deg_const 0 _⟩ (pol_mul ⟨0,deg_const 0 _⟩ (pol_mul id id))

def term (M : Model G (fun _ => Fin m)) (t : Fin n) (A B : Finset (Fin n)) (w : Vec n m) :=
  cond M.joint B ∅ w * tilt M t A B w

theorem term_pos (M : Model G (fun _ => Fin m)) (t : Fin n) (A B : Finset (Fin n)) (w : Vec n m) :
    0 < term M t A B w :=
  mul_pos (Ppos M B ∅ w) (div_pos (Ppos M _ _ _) (q_pos M _ _ _ _))

theorem pos_total (M : Model G (fun _ => Fin m)) (t : Fin n) (A : Finset (Fin n)) (ub : U ⊆ B)
    (x u : Vec n m) (z : ℝ) (hz : 0 < z) (zl : z ≤ 1) :
    0 < ∑ w ∈ off B u, term M t A B w * flag U x w z := by
  apply sum_pos'
  · intro w _
    refine mul_nonneg (term_pos _ _ _ _ _).le ?_
    unfold flag; split
    · exact zero_le_one
    exact sub_nonneg.mpr (pow_two z ▸ (show z^2 ≤ 1 from pow_le_one₀ hz.le zl))
  let w (i) := if i ∈ U then x i else u i
  have mem : w ∈ off B u := by
    simp only [off,mem_filter,mem_univ,true_and]
    intro i ni; exact ite_eq_right fun h => ni (ub h)
  refine ⟨w,mem,?_⟩
  rw [flag,ite_eq_left (by intro i hi; exact ite_eq_left hi),mul_one]
  exact term_pos _ _ _ _ _

def switched (s : Switch G V t D) (A B : Finset (Fin n)) (M : Model G (fun _ => Fin m))
    (x : Vec n m) (f : Vec n m → ℝ) (d : ℝ) :=
  ∀ (k : Fin n → Fin m → ℝ) (bd : ∀ i v, |k i v| ≤ 1) (u : Scene n m),
    core ∘ u = x → gate t u = 0 →
    let N := s.model M k bd
    (∑ w ∈ off (A ∪ B) u, cond N.joint A ∅ w *
      (cond N.joint B ∅ w * (tilt N t A B w * f (core ∘ w)))) = d

theorem concentrate (ev : V = A ∪ B) (ab : Disjoint A B) (M : Model G (fun _ => Fin m))
    (miss : ¬ D ⊆ B) (jd : j ∈ D) (jb : j ∈ B) (ud : U ⊆ D) (ub : U ⊆ B)
    (x : Vec n m) (f : Vec n m → ℝ) (d val : ℝ)
    (valid : s.switched A B M x f d)
    (pin : ∀ u ∈ off A x,
      (∑ w ∈ off B u, term M t A B w * flag U x w 1 * (f w - val)) = 0) :
    val = d := by
  let num (u : Vec n m) (z : ℝ) := ∑ w ∈ off B u, term M t A B w * flag U x w z * f w
  let den (u : Vec n m) (z : ℝ) := ∑ w ∈ off B u, term M t A B w * flag U x w z
  let h (z : ℝ) (u : Vec n m) := num u z / den u z
  have pos (u z) (hu : 0 < z) (hz : z ≤ 1) : 0 < den u z := pos_total M t A ub x u z hu hz
  have eq (u z) (hu : 0 < z) (hz : z ≤ 1) :
      ∑ w ∈ off B u, term M t A B w * flag U x w z * (f w - h z u) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    exact sub_eq_zero.mpr (mul_div_cancel₀ (num u z) (pos u z hu hz).ne').symm
  have pp (w) : Pol (fun z => term M t A B w * flag U x w z) :=
    pol_mul ⟨0,deg_const 0 _⟩ (pol_flag x w U)
  have endpt : ∑ u ∈ off A x, (cond M.joint A ∅ u * num u 1) / den u 1 = d := by
    apply interpolate_sum _ (fun u z => cond M.joint A ∅ u * num u z) den (fun _ => d)
      (fun u => pol_mul ⟨0,deg_const 0 _⟩ (pol_sum _ (fun w z => term M t A B w * flag U x w z * f w)
        (fun w => pol_mul (pp w) ⟨0,deg_const 0 _⟩)))
      (fun u => pol_sum _ (fun w z => term M t A B w * flag U x w z) pp)
      ⟨0,deg_const 0 d⟩ pos s.scale_pos s.scale_lt.le
    intro z hz zl
    let k := mask U x j (z / s.scale)
    have bd : ∀ i v, |k i v| ≤ 1 :=
      mask_bd _ _ _ (by rw [abs_of_pos (div_pos hz s.scale_pos)]; exact (div_lt_one s.scale_pos).mpr zl |>.le)
    let u : Scene n m := fun i => paint n m (x i,fun _ => false)
    have ux : core ∘ u = x := by funext i; simp [u,core]
    have offu : gate t u = 0 := by norm_num [gate,tint,u]
    have c (a) (_ : a ∈ off A (core ∘ u)) :
        ∑ w ∈ off B a, cond M.joint B ∅ w * (tilt M t A B w *
          ((f w - h z a) * boost D k s.scale w)) = 0 := by
      rw [← mul_zero (1 / (1-z*z)),← eq a z hz (zl.trans s.scale_lt).le,mul_sum]
      apply sum_congr rfl; intro w _
      rw [s.flag_eq ud jd x w z hz zl,term]; ring
    have he := (s.outer_change ev ab M miss jd jb bd f (h z) u offu c).symm.trans (valid k bd u ux offu)
    rw [ux] at he
    simpa only [h,mul_div_assoc] using he
  have fix (u) (hu : u ∈ off A x) : (cond M.joint A ∅ u * num u 1) / den u 1 =
      cond M.joint A ∅ u * val := by
    have r := pin u hu
    simp only [mul_sub,sum_sub_distrib,← sum_mul,sub_eq_zero] at r
    rw [mul_div_assoc,show num u 1 = den u 1 * val from r,mul_div_cancel_left₀ _ (pos u 1 zero_lt_one le_rfl).ne']
  rw [sum_congr rfl fix] at endpt
  have e := congrFun (av_const M (disjoint_empty_right A)
    (show Free A (fun _ => val) from fun _ _ _ => rfl)) x
  exact e.symm.trans endpt

theorem core_norm (M : Model G (fun _ => Fin m)) (bd : ∀ i v, |k i v| ≤ 1) (i) (w : Scene n m)
    (p : Fin m → ℝ) (h : ∑ v, M.cpt i (core ∘ w) v * p v = 0) :
    ∑ v, (s.model M k bd).cpt i w v * p (core v) = 0 := by
  have aux : ∑ v, (wide M).cpt i w v * p (core v) = 0 := by
    rw [← (paint n m).sum_comp,Fintype.sum_prod_type]
    have hs : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [wide,core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
      mul_div_cancel₀ _ hs]
    exact h
  have z : ∑ v, (wide M).cpt i w v * s.row k i (Function.update w i v) * p (core v) = 0 := by
    by_cases hi : i ∈ s.net.H
    case neg => simp [row,hi]
    obtain ⟨j,h⟩ : ∃ j, ∀ z, s.row k i (reverseBit z i j) = -s.row k i z := by
      by_cases v : i ∈ V
      · exact ⟨_,s.rev_diag k i hi v⟩
      have f : ∃ j, (i,j) ∈ s.net.E := by
        by_cases it : i = t
        · subst i; exact s.out
        exact s.net.exit i hi v it
      obtain ⟨j,e⟩ := f
      exact ⟨_,s.rev_tail k i j e⟩
    apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
    intro v
    have e : Function.update w i (toggle v j) = reverseBit (Function.update w i v) i j := by
      simp [reverseBit]
    rw [e,h]
    simp only [wide,(toggled v j).2.1,mul_neg,neg_mul]
  simp only [model,mul_add,mul_one,add_mul,sum_add_distrib,aux,zero_add]
  rw [← mul_zero (1/2 : ℝ),← z,mul_sum]
  apply sum_congr rfl; intro v _; ring

include s in
theorem no_weak (ev : V = A ∪ B) (ab : Disjoint A B) (miss : ¬ D ⊆ B)
    (jd : j ∈ D) (jb : j ∈ B) (jh : j ∈ H) : ¬ Weak G H A B t j := by
  intro weak
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun _ _ _ => 1 / 2
    pos := by intros; norm_num
    local_ := by intros; rfl
    norm := by intros; norm_num
  }
  let x : Vec n 2 := fun _ => 0
  let p (v : Fin 2) : ℝ := if v = 0 then 1 else -1
  have sw : s.switched A B M x (fun w => p (w j)) 0 := by
    intro k bd u ux hu
    let N := s.model M k bd
    let K (i : Fin n) (w : Scene n 2) : ℝ := if i = j then p (core (w j)) else 1
    have loc (i w z) (h : ∀ l ∈ insert i (G i), w l = z l) : K i w = K i z := by
      by_cases e : i = j
      · subst i; simp [K,h j (mem_insert_self _ _)]
      simp [K,e]
    let Q : Test G := ⟨_,N,u,K,loc,by intro i w; unfold K p; split_ifs <;> norm_num⟩
    have c : Center Q j := by
      intro w
      change ∑ v, N.cpt j w v * K j (Function.update w j v) = 0
      simp only [K,ite_true,Function.update_self]
      exact s.core_norm M bd _ w p (by norm_num [M,p,Fin.sum_univ_two])
    have pr (w : Scene n 2) : (∏ i ∈ H, K i w) = p (core (w j)) := by simp [K,prod_ite_eq',jh]
    have val : lhsV H A B t Q = 0 := by
      rcases weak Q c with z|⟨_,e⟩
      · exact z
      rw [e]
      change ∑ w, N.doJoint {t} u w * ∏ i ∈ H, K i w = 0
      simp only [pr]
      refine (s.effect M bd u hu (fun w => p (w j))).trans ?_
      have jt := ne_of_mem_of_not_mem (s.dv jd) s.nt
      let flip (w : Vec n 2) := Function.update w j (if w j = 0 then (1 : Fin 2) else 0)
      apply vanish _ _ flip _ (fun _ _ => mem_univ _)
      · intro w
        have a : M.doJoint {t} (core ∘ u) (flip w) = M.doJoint {t} (core ∘ u) w := by
          simp [Model.doJoint,M,flip,jt.symm]
        rw [a]; by_cases h : w j = 0 <;> norm_num [flip,p,h]
      intro w
      have e : w j = 0 ∨ w j = 1 := by omega
      have f : (if flip w j = 0 then (1 : Fin 2) else 0) = w j := by
        rcases e with e|e <;> simp [flip,e]
      change Function.update (flip w) j _ = _
      rw [f]
      simp [flip,Function.update_idem]
    have q (z : Scene n 2) : marg (fun w => N.joint w * ∏ i ∈ H, K i w) (insert t (A ∪ B)) z /
        marg N.joint (insert t (A ∪ B)) z = p (core (z j)) := by
      have e : marg (fun w => N.joint w * ∏ i ∈ H, K i w) (insert t (A ∪ B)) z =
          marg N.joint (insert t (A ∪ B)) z * p (core (z j)) := by
        rw [marg_eq_agree,marg_eq_agree,sum_mul]
        apply sum_congr rfl; intro w hw
        rw [pr,mem_agree.mp hw j (mem_insert_of_mem (mem_union_right _ jb))]
      rw [e,mul_div_cancel_left₀ _ (positive_margin _ _ _).ne']
    simpa only [lhsV,Q,q,Function.comp_apply] using val
  have e := s.concentrate ev ab M miss jd jb (singleton_subset_iff.mpr jd)
    (singleton_subset_iff.mpr jb) x _ 0 1 sw (by
      intro u _
      apply sum_eq_zero; intro w _
      by_cases h : w j = 0 <;> simp [flag,x,p,h])
  exact one_ne_zero e

theorem switched_event (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (Shape32.F.bindSets R) t y)
    (ev : V = R 2 ∪ R 3) (M : Model G (fun _ => Fin 4))
    (hi : i ∈ scope G (canopy G (insert t V) y)) (x r : State n) :
    s.switched (R 2) (R 3) M x (probAt M.joint {i} r (insert t V))
      (marg (M.doJoint {t} x) {i} r) := by
  subst V
  intro k bd u ux hu
  let N := s.model M k bd
  let p (v : Fin 4) : ℝ := if v = r i then 1 else 0
  let f (w : State n) := p (w i)
  have val := single_test hG hr hv hi N (fun v => p (core v))
    (by intro v; unfold p; split <;> simp) u
  have de : (∑ w, p (core (w i)) * N.doJoint {t} u w) = marg (M.doJoint {t} x) {i} r := by
    have q := s.effect M bd u hu f
    rw [ux] at q
    simp only [mul_comm (p _) (N.doJoint _ _ _)]
    refine q.trans ?_
    simp only [f,p,marg,sum_filter,mem_singleton,forall_eq,mul_ite,mul_one,mul_zero]
  dsimp only
  rw [← de,← val]
  apply sum_congr rfl; intro w hw
  have offw : gate t w = 0 := by
    simp only [off,mem_filter] at hw
    rw [gate,hw.2 _ s.nt]; exact hu
  have e : restricted M.joint {i} r = fun w => M.joint w * f w := by
    funext w
    simp only [f,p,restricted,mem_singleton,forall_eq,mul_ite,mul_one,mul_zero]
  rw [probAt,e,← s.core_mean M bd w offw f]
  simp only [mul_comm (p _) (N.joint _)]
  rfl

theorem flag_total (ub : U ⊆ B) (x u : State n) (f : State n → ℝ) :
    ∑ w ∈ off B u, flag U x w 1 * marg f B w = marg f U x := by
  have e (w) : flag U x w 1 * marg f B w = marg (restricted f U x) B w := by
    rw [marg_eq_agree,marg_eq_agree,mul_sum]
    apply sum_congr rfl
    intro z hz
    have h : (∀ i ∈ U, z i = x i) ↔ ∀ i ∈ U, w i = x i :=
      forall₂_congr fun i hi => by rw [mem_agree.mp hz i (ub hi)]
    simp only [flag,restricted,h]; split <;> simp
  simp only [e]
  simpa [marg_empty,restricted,marg,sum_filter] using
    sum_marg_set (restricted f U x) (show Disjoint B ∅ by simp) u

theorem pin_total (M : Model G (fun _ => Fin 4))
    (ab : Disjoint A B) (ub : U ⊆ B) (tb : t ∉ B)
    (sep : DSep G {t} (B \ U) (A ∪ U)) (ac : Acyclic G)
    (x u r : State n) (i : Fin n) (f : State n → ℝ)
    (read : ∀ w, f w = probAt M.joint {i} r B w) :
    (∑ w ∈ off B u, term M t A B w * flag U x w 1 * (f w - probAt M.joint {i} r U x)) = 0 := by
  let v (i : Fin n) := if i ∈ U then x i else u i
  let e := cond M.joint {t} (A ∪ U) v / q M {t} A B u
  let val := probAt M.joint {i} r U x
  have tilt' (w) (hw : w ∈ off B u) (h : ∀ i ∈ U, w i = x i) :
      tilt M t A B w = e := by
    have eq : B \ U ∪ (A ∪ U) = A ∪ B := by
      rw [← union_assoc,union_comm (B \ U),union_assoc,sdiff_union_of_subset ub]
    have q := globalMarkov ac M sep w
    rw [eq] at q
    have same (i) (hi : i ∈ {t} ∪ (A ∪ U)) : w i = v i := by
      by_cases m : i ∈ U
      · simp [v,m,h _ m]
      have ni : i ∉ B := by
        rcases mem_union.mp hi with p|p
        · rwa [mem_singleton.mp p]
        exact disjoint_left.mp ab ((mem_union.mp p).resolve_right m)
      simp only [off,mem_filter] at hw
      rw [hw.2 _ ni]; simp [v,m]
    have fr : Free B (Shape32.q M {t} A B) := total_free _ _
    rw [tilt,P,fr u w hw,q,cond,marg_congr M.joint _ same,marg_congr M.joint (A ∪ U)
      (fun i hi => same i (mem_union_right _ hi))]
    rfl
  have norm (w) : marg M.joint ∅ w = 1 := by
    rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint ac]
  have aux (w) (hw : w ∈ off B u) :
      term M t A B w * flag U x w 1 * (f w - val) =
        e * (flag U x w 1 * marg (restricted M.joint {i} r) B w -
          flag U x w 1 * marg M.joint B w * val) := by
    by_cases h : ∀ i ∈ U, w i = x i
    case neg => simp [flag,h]
    rw [term,tilt' w hw h,read,probAt,cond,union_empty,norm,div_one]
    have c := mul_div_cancel₀ (marg (restricted M.joint {i} r) B w) (positive_margin M B w).ne'
    rw [show ∀ a b c d e : ℝ, a * b * c * (d/a-e) = b * (c*(a*(d/a))-c*a*e) by intros; ring,c]
  rw [sum_congr rfl aux,← mul_sum,sum_sub_distrib,← sum_mul,flag_total ub,flag_total ub]
  unfold val probAt
  rw [mul_div_cancel₀ _ (positive_margin _ _ _).ne',sub_self,mul_zero]

theorem event_drop (ac : Acyclic G) (M : Model G (fun _ => Fin 4)) (ub : U ⊆ B)
    (tb : t ∉ B) (i : Fin n)
    (hit : ∀ x r, probAt M.joint {i} r U x = marg (M.doJoint {t} x) {i} r) (r : State n) :
    marg (M.doJoint {t} r) {i} r = marg M.joint {i} r := by
  let d := marg (M.doJoint {t} r) {i} r
  have h (w) (hw : w ∈ off U r) : marg (restricted M.joint {i} r) U w = d * marg M.joint U w := by
    have e := hit w r
    have et : M.doJoint {t} w = M.doJoint {t} r := by
      simp only [off,mem_filter] at hw
      funext v
      simp only [Model.doJoint,mem_singleton,forall_eq,hw.2 t (fun m => tb (ub m))]
    rw [et,probAt,div_eq_iff (positive_margin _ _ _).ne'] at e
    exact e
  have q := sum_congr rfl h
  have f (g : State n → ℝ) : ∑ w ∈ off U r, marg g U w = marg g ∅ r := by
    simpa using sum_marg_set g (show Disjoint U ∅ by simp) r
  rw [← mul_sum,f,f,show marg M.joint ∅ r = 1 by
    rw [marg_empty,← M.doJoint_empty r,M.sum_doJoint ac],mul_one] at q
  simpa [d,marg_empty,restricted,marg,sum_filter] using q.symm

theorem event_factor (M : Model G (fun _ => Fin 4)) (ju : j ∈ U)
    (r : State n) (h : ∀ w, probAt M.joint {i} r U w = marg M.joint {i} r) :
    marg M.joint ({i} ∪ {j}) r = marg M.joint {i} r * marg M.joint {j} r := by
  have e (w) : marg (restricted M.joint {i} r) U w =
      marg M.joint {i} r * marg M.joint U w :=
    (div_eq_iff (positive_margin _ _ _).ne').mp (h w)
  have f (g : State n → ℝ) : ∑ w ∈ off (U \ {j}) r, marg g U w = marg g {j} r := by
    simpa [sdiff_union_of_subset (singleton_subset_iff.mpr ju)] using
      sum_marg_set g (show Disjoint (U \ {j}) {j} by simp) r
  have q := sum_congr (s₁ := off (U \ {j}) r) rfl fun w _ => e w
  rw [← mul_sum,f,f] at q
  rw [← q]
  simp only [marg,sum_filter,restricted,forall_mem_union]
  apply sum_congr rfl; intro w _; split_ifs <;> tauto

end Switch

theorem band_sep (ht : t ∈ ancestors G V) (nt : t ∉ V)
    (iv : i ∉ V) (hi : i ∈ ancestors G V) (ix : i ∉ U)
    (sub : U ∪ H ⊆ insert t V)
    (protect : ∀ j ∈ scope G (band G V i), j ∈ V → j ∈ H)
    (avoid : ∀ j ∈ U, j ∉ band G V i) : DSep G {i} U H := by
  apply sep_coloring (fun j => j ∈ band G V i ∧ j ∉ V)
  · intro j hj; rw [mem_singleton.mp hj]; exact ⟨in_band.mpr clan_self,iv⟩
  · exact fun j hj u => avoid _ hj u.1
  intro c hc p hp np q hq nq
  have ca : c ∈ ancestors G V := by
    apply back_prop G _ (· ∈ ancestors G V) _ (fun _ m _ e => ancestors_parent_closed _ _ m e) c hc
    intro k hk
    rw [union_assoc,singleton_union] at hk
    rcases mem_insert.mp hk with e|h
    · exact e.symm ▸ hi
    rcases mem_insert.mp (sub h) with e|u
    · exact e.symm ▸ ht
    exact seed_mem_ancestors _ _ u
  have f (j) (e : j ∈ insert c (G c)) (nj : j ∉ H) :
      (j ∈ band G V i ∧ j ∉ V) ↔ c ∈ band G V i := by
    have nv (m : c ∈ band G V i) : j ∉ V :=
      fun v => nj (protect _ (in_scope.mpr ⟨_,m,e⟩) v)
    rcases mem_insert.mp e with rfl|g
    · exact ⟨And.left,fun m => ⟨m,nv m⟩⟩
    rw [in_band,in_band]
    exact ⟨fun m => (clan_edge ca g m.2).mp m.1,
      fun m => ⟨(clan_edge ca g (nv (in_band.mpr m))).mpr m,nv (in_band.mpr m)⟩⟩
  exact (f _ hp np).trans (f _ hq nq).symm

structure Mixed (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) (t y : Fin n)
    (V : Finset (Fin n)) : Prop where
  ac : Acyclic G
  bind : Binding R t y
  val : SetFormula.ValidAll G (Shape32.F.bindSets R) t y
  ev : V = R 2 ∪ R 3
  ht : t ∈ ancestors G V
  mix : MixedBand G V (R 2) (R 3) t

namespace Mixed
variable (s : Mixed G R t y V)
include s

theorem nt : t ∉ V := by rw [s.ev]; simp [(apart s.bind).2.1,(apart s.bind).2.2.1]
theorem ny : y ∉ insert t V := by
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart s.bind
  simp [s.ev,ty.symm,ya,yb]
theorem ab : Disjoint (R 2) (R 3) := (apart s.bind).2.2.2.2.2
def cover (_s : Mixed G R t y V) := scope G (band G V t) ∩ V
def pins (s : Mixed G R t y V) := s.cover ∩ R 3
theorem pin_mem : j ∈ s.pins ↔ j ∈ scope G (band G V t) ∧ j ∈ R 3 := by
  simp only [pins,cover,mem_inter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,s.ev ▸ mem_union_right _ h.2⟩,h.2⟩⟩
theorem pins_ne : s.pins.Nonempty := by
  obtain ⟨j,m,b⟩ := not_disjoint_iff.mp s.mix.2
  exact ⟨j,s.pin_mem.mpr ⟨m,b⟩⟩
theorem miss : ¬ s.cover ⊆ R 3 := by
  obtain ⟨j,m,a⟩ := not_disjoint_iff.mp s.mix.1
  exact fun h => disjoint_left.mp s.ab a (h (mem_inter.mpr ⟨m,s.ev ▸ mem_union_left _ a⟩))
def device (s : Mixed G R t y V) := Classical.choice
  (switches s.ac s.nt s.ht (show s.cover ⊆ V from inter_subset_right)
    (fun i h => mem_inter.mpr ⟨self_scope (mem_inter.mp h).1,(mem_inter.mp h).2⟩) inter_subset_left)

theorem screen : DSep G {t} (R 3 \ s.pins) (R 2 ∪ s.pins) := by
  have tb := (apart s.bind).2.2.1
  apply band_sep s.ht s.nt s.nt s.ht (by simp [tb])
  · exact fun i hi => mem_insert_of_mem (by
      rw [s.ev]
      rcases mem_union.mp hi with u|u
      · exact mem_union_right _ (mem_sdiff.mp u).1
      exact mem_union.mpr ((mem_union.mp u).imp_right fun p => (s.pin_mem.mp p).2))
  · intro i e v
    exact (mem_union.mp (s.ev ▸ v)).elim (mem_union_left _)
      (fun m => mem_union_right _ (s.pin_mem.mpr ⟨e,m⟩))
  intro j hj b
  exact (mem_sdiff.mp hj).2 (s.pin_mem.mpr ⟨self_scope b,(mem_sdiff.mp hj).1⟩)

theorem hidden_sep {A B : Finset (Fin n)} (ev : V = A ∪ B)
    (u : Inner G V B i) (mix : ¬ Disjoint (scope G (band G V t)) B) :
    DSep G {i} (insert t B) A := by
  obtain ⟨iv,h,ha,b,d⟩ := u
  rw [← band_of_mem b] at d
  have nt : t ∉ band G V i := fun m => mix (by rwa [band_of_mem m])
  have same : i ∈ band G V i := in_band.mpr clan_self
  apply band_sep s.ht s.nt iv (clan_sub ha (in_band.mp b))
    (show i ∉ insert t B by
      intro p
      rcases mem_insert.mp p with e|g
      · exact nt (e ▸ same)
      exact disjoint_left.mp d (self_scope same) g)
  · rw [insert_union,union_comm B,← ev]
  · exact fun j e v => (mem_union.mp (ev ▸ v)).resolve_right (disjoint_left.mp d e)
  intro j hj m
  rcases mem_insert.mp hj with e|g
  · exact nt (e ▸ m)
  exact disjoint_left.mp d (self_scope m) g

theorem hit (hi : YInput G V (R 3) (R 2) t y i)
    (M : Model G (fun _ => Fin 4)) (x r : State n) :
    probAt M.joint {i} r s.pins x = marg (M.doJoint {t} x) {i} r := by
  obtain ⟨j,b⟩ := s.pins_ne
  have ub : s.pins ⊆ R 3 := inter_subset_right
  apply s.device.concentrate s.ev s.ab M s.miss (mem_inter.mp b).1 (ub b)
    inter_subset_left ub x (probAt M.joint {i} r (insert t V)) _ _
    (s.device.switched_event s.ac s.bind s.val s.ev M hi.1 x r)
  intro u _
  apply Switch.pin_total M s.ab ub (apart s.bind).2.2.1 s.screen s.ac
  intro w
  rw [show insert t V = insert t (R 2) ∪ R 3 by rw [insert_union,← s.ev]]
  apply event_less s.ac M
  rcases hi.2.2 with m|m
  · exact Or.inl (singleton_subset_iff.mpr m)
  exact Or.inr ⟨by rw [insert_union,← s.ev]; simp [hi.2.1.symm,m.1],
    s.hidden_sep (s.ev.trans (union_comm _ _)) m s.mix.1⟩

theorem avoid (hi : YInput G V (R 3) (R 2) t y i)
    (jb : j ∈ s.pins) (p : Reach G a i) (q : Reach G a j) : False := by
  apply no_trek s.ac p q
  intro M r
  apply Switch.event_factor M jb r
  intro w
  let z (l) := if l ∈ s.pins then w l else r l
  have tb := (apart s.bind).2.2.1
  have nt : t ∉ s.pins := fun h => tb (mem_inter.mp h).2
  have e : M.doJoint {t} z = M.doJoint {t} r := by
    funext v; simp only [Model.doJoint,mem_singleton,forall_eq,show z t = r t from ite_eq_right nt]
  have eq (l) (hl : l ∈ s.pins) : w l = z l := (ite_eq_left hl).symm
  rw [probAt,marg_congr _ _ eq,marg_congr M.joint _ eq]
  exact (s.hit hi M z r).trans (e ▸ Switch.event_drop s.ac M
    (show s.pins ⊆ R 3 from inter_subset_right) tb i (s.hit hi M) r)

omit s in
theorem prior_of_event (hG : Acyclic G) (it : t ≠ i)
    (obs0 : ∀ (M : Model G (fun _ => Fin 4)) (x : State n),
      marg (M.doJoint {t} x) {i} x = marg M.joint {i} x) : ¬ Reach G t i := by
  intro p
  let J := bar G {t}
  have s : J.Sub G := by intro j; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  obtain ⟨r,rank⟩ := id hG
  have p' : Reach J t i := by
    clear it obs0
    induction p with
    | refl => exact .refl
    | @tail v w q e ih =>
      have ne : w ≠ t := ne_of_apply_ne r ((reach_rank rank q).trans_lt (rank _ _ e)).ne'
      exact ih.tail (by simpa [J,bar,ne] using e)

  apply clash (sub_ac hG s) _ it.symm p' (Relation.ReflTransGen.refl)
  intro M x
  have obs : marg (M.doJoint {t} x) {i} x = marg M.joint {i} x := obs0 (M.lift s) x
  have fac (w : State n) :
      (if ∀ k ∈ ({i} ∪ {t} : Finset _), w k = x k then M.joint w else 0) =
      (if ∀ k ∈ ({i} : Finset _), w k = x k then M.doJoint {t} x w else 0) * M.cpt t x (x t) := by
    have e := M.local_ t w x (by simp [J,bar])
    by_cases h : w t = x t
    · simp only [Model.doJoint,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),
        forall_mem_union,mem_singleton,forall_eq,h,e,ite_true,and_true]
      split <;> simp [mul_comm]
    simp [Model.doJoint,h]
  have ft : marg M.joint {t} x = M.cpt t x (x t) := by
    have eq (w : State n) : (if ∀ j ∈ ({t} : Finset _), w j = x j then M.joint w else 0) =
        M.doJoint {t} x w * M.cpt t x (x t) := by
      by_cases e : w t = x t
      · have et := M.local_ t w x (by simp [J,bar])
        simp [Model.doJoint,e,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),et,mul_comm]
      simp [Model.doJoint,e]
    rw [marg,sum_filter]
    simp only [mem_singleton,forall_eq] at eq ⊢
    simp only [eq,← sum_mul,M.sum_doJoint (sub_ac hG s),one_mul]
  rw [ft,← obs]
  simp only [marg,sum_filter,sum_mul]
  exact sum_congr rfl fun w _ => fac w


theorem priorB (hi : YInput G V (R 3) (R 2) t y i) : ¬ Reach G t i :=
  prior_of_event s.ac hi.2.1 (fun M x => Switch.event_drop s.ac M
    (show s.pins ⊆ R 3 from inter_subset_right) (apart s.bind).2.2.1 i (s.hit hi M) x)

theorem priorA (hi : YInput G V (R 2) (R 3) t y i) : ¬ Reach G t i := by
  apply prior_of_event s.ac hi.2.1
  intro M x
  apply outer_moment s.ac s.bind s.val (congrArg (insert t) s.ev) (show G.Sub G from fun _ => Subset.rfl)
    M x {i} (singleton_subset_iff.mpr hi.1)
  rcases hi.2.2 with u|u
  · exact Or.inl (singleton_subset_iff.mpr u)
  exact Or.inr ⟨by simp [hi.2.1.symm,u.1],s.hidden_sep s.ev u s.mix.2⟩

theorem larger_anc : ancestors G (insert t V) ⊆ ancestors G V := by
  apply back_prop
  · intro i hi
    rcases mem_insert.mp hi with e|h
    · exact e.symm ▸ s.ht
    exact seed_mem_ancestors _ _ h
  exact fun _ a _ e => ancestors_parent_closed _ _ a e

theorem smaller_band (h) : band G (insert t V) h ⊆ band G V h := by
  intro j hj
  apply in_band.mpr
  exact in_band.mp hj (Clan G V h) clan_self (fun c hc i e ni => clan_edge
    (s.larger_anc hc) e (fun v => ni (mem_insert_of_mem v)))

theorem overlap (h : Fin n) (b : t ∈ band G V h) :
    t ∈ scope G (band G (insert t V) h) := by
  by_contra no
  have ne : t ∉ band G (insert t V) h := fun q => no (self_scope q)
  have k (c) (hc : c ∈ ancestors G V) (i) (e : i ∈ G c) (ni : i ∉ V) :
      i ∈ band G (insert t V) h ↔ c ∈ band G (insert t V) h := by
    by_cases u : i = t
    · subst i
      exact iff_of_false ne (fun q => no (in_scope.mpr ⟨_,q,mem_insert_of_mem e⟩))
    rw [in_band,in_band]
    exact clan_edge (Laws.ancestors_seed_mono _ (subset_insert _ _) hc) e (by simp [u,ni])
  exact ne (in_band.mp b (fun i => i ∈ band G (insert t V) h) (in_band.mpr clan_self) k)

theorem no_overlap (cy : h ∈ canopy G (insert t V) y) (ah : h ∈ ancestors G V)
    (b : t ∈ band G V h) : False := by
  have hh := Laws.ancestors_seed_mono G (subset_insert t V) ah
  have ev := congrArg (insert t) s.ev
  have hG := s.ac
  have hr := s.bind
  have hv := s.val
  have top := s.overlap _ b
  have sub := s.smaller_band h
  rw [← band_of_mem b] at sub
  let W := insert t V
  have res : Disjoint (scope G (band G W h)) (insert t (R 3)) := by
    have aux {V : Finset (Fin n)} (ev : V = insert t (R 2 ∪ R 3)) (hh : h ∈ ancestors G V)
        (ht : h ∈ canopy G V y) (sub : band G V h ⊆ band G (R 2 ∪ R 3) t) :
        Disjoint (scope G (band G V h)) (insert t (R 3)) := by
      obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
      have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
      obtain ⟨N,en⟩ := band_net t hh ht
      have non : (N.H ∩ V).Nonempty := by
        rw [← cut_anc] at hh
        obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
        have b (i) (r : Reach (under G V) h i) (q : Reach (under G V) i v) : Clan G V h i := by
          induction r with
          | refl => exact clan_self
          | tail _ e ih =>
            exact (clan_edge ((mem_ancestors_iff_reaches _ _ _).mpr
              ⟨v,hv,reach_mono (sub_under _ _) q⟩) (mem_sdiff.mp e).1 (mem_sdiff.mp e).2).mp (ih (q.head e))
        rw [en]
        exact ⟨v,mem_inter.mpr ⟨mem_union_right _ (in_band.mpr (b _ p .refl)),hv⟩⟩
      subst V
      obtain ⟨a,h1,weak⟩ := weak_exists hG hr hv N non
      obtain ⟨ah,av⟩ := mem_inter.mp h1
      have ne : a ≠ t := by rintro rfl; exact weak_t hG ta tb ah weak
      rw [en] at ah
      have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top ny h av)
      rcases mem_union.mp ((mem_insert.mp av).resolve_left ne) with aa|bb
      case inr =>
        have m : a ∈ s.cover := by
          exact mem_inter.mpr ⟨self_scope (by rw [s.ev]; exact sub ha),s.ev ▸ mem_union_right _ bb⟩
        exact (s.device.no_weak s.ev s.ab s.miss m bb (H := N.H) (by rw [en]; exact ah) weak).elim
      let E := band G (insert t (R 2 ∪ R 3)) h
      let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
      have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
      have sj : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
      have d := weak_left hG ta tb ab (by rw [en]; exact ah) weak sj
        (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
        (by intro i; unfold J; split <;> simp)
      have dj := disjoint_insert_left.mpr ⟨ta,ab.symm⟩
      refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
        ?_ keep (d aa)
      ext i
      have : i = a → i ∈ R 2 := by rintro rfl; exact aa
      simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]; tauto
    exact aux ev hh cy (by conv_rhs => rw [← s.ev]
                           exact sub)
  exact disjoint_left.mp res top (mem_insert_self _ _)

theorem pin_t (hj : TInput G V (R 3) (R 2) t j) : j ∈ s.pins := by
  have sc : j ∈ scope G (band G V t) := by
    rcases hj.2 with g|⟨h,c,_,_,w⟩
    · exact scope_sub (fun i u => band_to_top s.ht u) g
    rw [band_of_mem (band_to_top s.ht c)] at w
    exact w
  apply s.pin_mem.mpr
  refine ⟨sc,?_⟩
  rcases hj.1 with g|⟨nv,h,_,jh,d⟩
  · exact g
  obtain ⟨c,bc,e⟩ := in_scope.mp sc
  have jt : j ∈ band G V t := by
    rcases mem_insert.mp e with rfl|g
    · exact bc
    exact in_band.mpr ((clan_edge (clan_sub s.ht (in_band.mp bc)) g nv).mpr (in_band.mp bc))
  rw [← band_of_mem jh,band_of_mem jt] at d
  exact (s.mix.1 d).elim

theorem solve : Shape32.H n G R := by
  apply solve_inputs s.ac s.bind s.val s.ev
  · exact fun _ c h m => (s.no_overlap c h m).elim
  · rintro ⟨i,hi,r⟩; exact s.priorA hi r
  · rintro ⟨i,hi,r⟩; exact s.priorB hi r
  exact fun _ _ _ hi hj p q _ => s.avoid hi (s.pin_t hj) p q

end Mixed
end
end ProductAverage.Normalized.Ports

theorem necessary : Formula.SetNecessary F H := by
  apply ProductAverage.Normalized.Ports.necessary_of_mixed_descendant
  intro n G hG _ R t y hr hv _ ht mix
  exact ProductAverage.Normalized.Ports.Mixed.solve ⟨hG,hr,hv,rfl,ht,mix⟩

end IdTheory.Discovered.Shape32

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape32.F IdTheory.Discovered.Shape32.H :=
  IdTheory.Discovered.Shape32.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape32.F IdTheory.Discovered.Shape32.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape32.necessary

#print axioms IdTheory.Discovered.Shape32.necessary
