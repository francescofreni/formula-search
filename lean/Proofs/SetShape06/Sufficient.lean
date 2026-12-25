import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula

namespace IdTheory.Discovered.Shape06

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) P(y | a)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2}))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {A} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); from B: (({T} ⊥ {C} | {B} in G) ∨ ({A} ⊥ {C} | {B, T} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [3, 0]))]
section GraphLemmas

variable {ι : Type*}

private theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ ⦃U W⦄, U ⊆ W → f U ⊆ g W)
    {U W : Finset ι} (hUW : U ⊆ W) (k : ℕ) :
    f^[k] U ⊆ g^[k] W := by
  induction k with
  | zero => exact hUW
  | succ k ih => simpa only [Function.iterate_succ_apply'] using h ih

private theorem iterate_stays {f : Finset ι → Finset ι} {S U : Finset ι}
    (h : ∀ ⦃R⦄, R ⊆ U → f R ⊆ U) (hS : S ⊆ U) (k : ℕ) :
    f^[k] S ⊆ U := by
  induction k with
  | zero => exact hS
  | succ k ih => simpa only [Function.iterate_succ_apply'] using h ih

variable [Fintype ι] [DecidableEq ι]

private theorem addParents_subset {G H : Graph ι} (hGH : G.Sub H)
    {U W : Finset ι} (hUW : U ⊆ W) : addParents G U ⊆ addParents H W := by
  intro j hj
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj with hj | ⟨i, hi, hji⟩
  · exact Or.inl (hUW hj)
  · exact Or.inr ⟨i, hUW hi, hGH i hji⟩

private theorem neighbours_subset {G H : Graph ι} (hGH : G.Sub H)
    {U W Z R Q : Finset ι} (hUW : U ⊆ W) (hRQ : R ⊆ Q) :
    addNeighbours G U Z R ⊆ addNeighbours H W Z Q := by
  intro j hj
  simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj with hj | ⟨hjZ, i, hiR, hi, hj, hEdge⟩
  · exact Or.inl (hRQ hj)
  refine Or.inr ⟨hjZ, i, hRQ hiR, hUW hi, hUW hj, ?_⟩
  rcases hEdge with hjG | hiG | ⟨c, hc, hic, hjc⟩
  · exact Or.inl (hGH i hjG)
  · exact Or.inr (Or.inl (hGH j hiG))
  · exact Or.inr (Or.inr ⟨c, hUW hc, hGH c hic, hGH c hjc⟩)

private theorem dsep_of_sub {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z : Finset ι} (hsep : DSep H X Y Z) : DSep G X Y Z := by
  have dir {U W : Finset ι} (hd : DSepDir H U W Z) : DSepDir G U W Z := by
    have hAnc : ancestors G (U ∪ W ∪ Z) ⊆ ancestors H (U ∪ W ∪ Z) :=
      iterate_subset (fun _ _ h => addParents_subset hGH h) Subset.rfl _
    exact Finset.disjoint_of_subset_left
      (iterate_subset (fun _ _ h => neighbours_subset hGH hAnc h) Subset.rfl _) hd
  exact ⟨dir hsep.1, dir hsep.2⟩

private theorem addParents_ancestors (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have step (k : ℕ) : f^[k] S ⊆ f^[k + 1] S := by
    rw [Function.iterate_succ_apply']
    exact subset_union_left
  change f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S
  by_contra h
  -- If the closure still grows at the cardinality bound, every earlier step was strict.
  have strict (k : ℕ) (hk : k ≤ Fintype.card ι) : f^[k] S ⊂ f^[k + 1] S := by
    apply ssubset_of_subset_of_ne (step k)
    intro he
    have hFix : f (f^[k] S) = f^[k] S := by
      rw [← Function.iterate_succ_apply' f k S]
      exact he.symm
    apply h
    have hStable : f^[Fintype.card ι] S = f^[k] S := by
      rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply, Function.iterate_fixed hFix]
    rwa [hStable]
  have size (k : ℕ) (hk : k ≤ Fintype.card ι + 1) : k ≤ (f^[k] S).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hl := Finset.card_lt_card (strict k (by omega))
      have hp := ih (by omega)
      omega
  have hl := size (Fintype.card ι + 1) le_rfl
  have hu := Finset.card_le_univ (f^[Fintype.card ι + 1] S)
  omega

private theorem seed_subset_ancestors (G : Graph ι) (S : Finset ι) :
    S ⊆ ancestors G S := by
  have grow (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans subset_union_left
  exact grow _

private theorem parent_mem_ancestors {G : Graph ι} {S : Finset ι} {i j : ι}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  rw [← addParents_ancestors G S]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem dsep_bar_of_not_ancestor {G : Graph ι} {t : ι} {S : Finset ι}
    (ht : t ∉ ancestors G S) : DSep (bar G {t}) S {t} ∅ := by
  let H := bar G {t}
  let U := ancestors G S
  let A := ancestors H (S ∪ {t} ∪ ∅)
  have hs : S ⊆ U := seed_subset_ancestors G S
  -- The mutilated ancestral graph can only contain the ancestors of S and the root t.
  have hA : A ⊆ insert t U := by
    apply iterate_stays
    · intro R hR j hj
      simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | ⟨i, hi, hji⟩
      · exact hR hj
      have hit : i ≠ t := by
        intro e
        subst i
        simp [H, bar] at hji
      have hiU := (mem_insert.mp (hR hi)).resolve_left hit
      exact mem_insert_of_mem (parent_mem_ancestors hiU (by simpa [H, bar, hit] using hji))
    · exact union_subset (union_subset (hs.trans (subset_insert _ _))
        (singleton_subset_iff.mpr (mem_insert_self t U))) (empty_subset _)
  have noParents : H t = ∅ := by simp [H, bar]
  have noChild {i : ι} (hi : i ∈ A) : t ∉ H i := by
    rcases mem_insert.mp (hA hi) with rfl | hiU
    · simp [noParents]
    · intro hti
      have hit : i ≠ t := fun e => ht (e ▸ hiU)
      exact ht (parent_mem_ancestors hiU (by simpa [H, bar, hit] using hti))
  have isolated (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hti | hit | ⟨c, hc, htc, _⟩⟩
    · simp [noParents] at hti
    · exact noChild hi hit
    · exact noChild hc htc
  have isolated' (i : ι) : ¬ moralAdj H A i t := by
    rintro ⟨hi, _, hit | hti | ⟨c, hc, _, htc⟩⟩
    · exact noChild hi hit
    · simp [noParents] at hti
    · exact noChild hc htc
  have hts : t ∉ S := fun h => ht (hs h)
  have forward : (addNeighbours H A ∅)^[Fintype.card ι] S ⊆ univ.erase t := by
    apply iterate_stays _ (fun i hi => mem_erase.mpr ⟨by rintro rfl; exact hts hi, mem_univ _⟩)
    intro R hR j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with hj | ⟨_, i, _, hij⟩
    · exact hR hj
    · refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      exact isolated' i hij
  have backward : (addNeighbours H A ∅)^[Fintype.card ι] {t} ⊆ {t} := by
    apply iterate_stays _ Subset.rfl
    intro R hR j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with hj | ⟨_, i, hi, hij⟩
    · exact hR hj
    · have e := mem_singleton.mp (hR hi)
      subst i
      exact (isolated j hij).elim
  constructor
  · unfold DSepDir
    simp only [sdiff_empty]
    exact Finset.disjoint_of_subset_left forward (by simp)
  · unfold DSepDir
    simp only [sdiff_empty, union_comm ({t} : Finset ι) S]
    exact Finset.disjoint_of_subset_left backward (by simp [hts])

end GraphLemmas

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

/- Splitting a sum and marginalizing a block of variables. -/
private theorem sum_blocks {S L : Finset ι} (hd : Disjoint S L)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (S ∪ L) x, f z = ∑ z ∈ off S x, ∑ w ∈ off L z, f w := by
  induction L using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i L hi ih =>
    obtain ⟨hiS, hSL⟩ := disjoint_insert_right.mp hd
    rw [union_insert, sum_off_insert (by simp [hiS, hi]), ih hSL]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

private theorem sum_block_marg (f : (∀ j, V j) → ℝ) {S U : Finset ι}
    (hd : Disjoint S U) (x : ∀ j, V j) :
    ∑ z ∈ off S x, marg f (S ∪ U) z = marg f U x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiU, hSU⟩ := disjoint_insert_left.mp hd
    rw [insert_union, sum_off_insert hi]
    have hn : i ∉ S ∪ U := by simp [hi, hiU]
    simp only [sum_marg_insert f hn]
    exact ih hSU

private theorem agree_off {S U : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (hd : Disjoint S U) : ∀ i ∈ U, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp hd.symm hi)

variable (M : Model G V)

/-- Conditional of a block under an intervention at the current assignment. -/
private def p (X U W : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) U W z

private theorem p_off {X U W S : Finset ι} {x z : ∀ j, V j}
    (hz : z ∈ off S x) (hX : Disjoint S X) (hU : Disjoint S U) (hW : Disjoint S W) :
    p M X U W z = p M X U W x := by
  unfold p
  rw [M.doJoint_congr X (agree_off hz hX)]
  exact cond_congr _ _ _ (agree_off hz (disjoint_union_right.mpr ⟨hU, hW⟩))

private theorem p_chain (X U S W : Finset ι) (z : ∀ j, V j) :
    p M X (U ∪ S) W z = p M X S W z * p M X U (S ∪ W) z := by
  unfold p cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg _ W z),
    mul_div_mul_left _ _ (M.marg_doJoint_pos X (S ∪ W) z).ne']

private theorem p_sum {S X U W : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X (S ∪ U) W z = p M X U W x := by
  unfold p cond
  rw [union_assoc, ← sum_block_marg (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hU, hW⟩) x, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (agree_off hz hX), marg_congr _ W (agree_off hz hW)]

private theorem p_total {S X U W : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X S W z * p M X U (S ∪ W) z = p M X U W x := by
  simp only [← p_chain, union_comm U S]
  exact p_sum M hX hU hW x

private theorem p_one {S W : Finset ι} (hW : Disjoint S W) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M ∅ S W z = 1 := by
  have h := p_sum M (X := ∅) (U := ∅) (by simp) (by simp) hW x
  rw [union_empty] at h
  rw [h]
  unfold p cond
  rw [empty_union, div_self (M.marg_doJoint_pos ∅ W x).ne']

variable (dc : DoCalculus ι V) (hG : Acyclic G)

section Rules
include dc hG

private theorem obs {U Z W : Finset ι} (hu : Disjoint U Z) (hw : Disjoint U W)
    (hz : Disjoint Z W) (hs : DSep G U Z W) (x : ∀ j, V j) :
    p M ∅ U (Z ∪ W) x = p M ∅ U W x :=
  dc.rule1 G hG M ∅ U Z W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu hw hz (by simpa using hs)

private theorem exch {U T W : Finset ι} (hu : Disjoint U T) (hw : Disjoint U W)
    (ht : Disjoint T W) (hs : DSep (under G T) U T W) (x : ∀ j, V j) :
    p M ∅ U (T ∪ W) x = p M T U W x := by
  have h := dc.rule2 G hG M ∅ U T W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu hw ht (by simpa using hs)
  rw [empty_union] at h
  exact h

private theorem drop_do {U : Finset ι} {t : ι} (hu : Disjoint U {t})
    (ht : t ∉ ancestors G U) (x : ∀ j, V j) :
    p M {t} U ∅ x = p M ∅ U ∅ x := by
  have h := dc.rule3 G hG M ∅ U {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hu (by simp) (by simp)
    (by simpa using dsep_bar_of_not_ancestor ht)
  rw [empty_union] at h
  exact h

end Rules

private theorem p_average {S X U : Finset ι} (hX : Disjoint S X)
    (hU : Disjoint S U) (x : ∀ j, V j) :
    ∑ z ∈ off S x, p M X S ∅ z * p M X U S z = p M X U ∅ x := by
  simpa only [union_empty] using p_total M hX hU (W := ∅) (by simp) x

private def mix (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, p M ∅ A (T ∪ B) z * (p M ∅ B ∅ z * p M ∅ Y A z)

/-- If the outcome factor is constant in A, sum out A first, then B. -/
private theorem mix_constant {T Y A B : Finset ι}
    (hat : Disjoint A T) (hay : Disjoint A Y) (hby : Disjoint B Y)
    (hab : Disjoint A B) (hy : ∀ z, p M ∅ Y A z = p M ∅ Y ∅ z)
    (x : ∀ j, V j) :
    mix M T Y A B x = p M ∅ Y ∅ x := by
  unfold mix
  rw [union_comm A B, sum_blocks hab.symm]
  calc
    _ = ∑ z ∈ off B x, p M ∅ B ∅ z * p M ∅ Y ∅ x := by
      refine sum_congr rfl fun z hz => ?_
      have hn := p_one M (disjoint_union_right.mpr ⟨hat, hab⟩) z
      rw [← one_mul (p M ∅ B ∅ z * _), ← hn, Finset.sum_mul]
      refine sum_congr rfl fun w hw => ?_
      rw [hy, p_off M hw (by simp) hab (by simp),
        p_off M hw (by simp) hay (by simp), p_off M hz (by simp) hby (by simp)]
    _ = _ := by rw [← Finset.sum_mul, p_one M (by simp), one_mul]

/-- First sum out B to recover the distribution of A, then average over A. -/
private theorem mix_reduce {T Y A B X : Finset ι}
    (hax : Disjoint A X) (hay : Disjoint A Y) (hby : Disjoint B Y)
    (hab : Disjoint A B)
    (ha : ∀ z, ∑ w ∈ off B z, p M ∅ B ∅ w * p M ∅ A (T ∪ B) w = p M X A ∅ z)
    (hy : ∀ z, p M ∅ Y A z = p M X Y A z)
    (x : ∀ j, V j) :
    mix M T Y A B x = p M X Y ∅ x := by
  unfold mix
  rw [sum_blocks hab, ← p_average M hax hay x]
  refine sum_congr rfl fun z _ => ?_
  rw [← ha z, ← hy z, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [p_off M hw (by simp) hby hab.symm]
  ring

section Base
include dc hG

private theorem base_cases {t y : ι} {A B : Finset ι}
    (hty : Disjoint ({t} : Finset ι) {y}) (hat : Disjoint A {t}) (hbt : Disjoint B {t})
    (hay : Disjoint A {y}) (hby : Disjoint B {y}) (hab : Disjoint A B)
    (hc :
      (t ∉ ancestors G {y} ∧ DSep G A {y} ∅) ∨
      (t ∉ ancestors G {y} ∧ DSep G A {t} B) ∨
      (t ∈ ancestors G {y} ∧ DSep G {y} {t} A ∧ t ∉ ancestors G B ∧
        DSep (under G {t}) A {t} B) ∨
      (t ∈ ancestors G {y} ∧ DSep G {y} {t} A ∧ t ∈ ancestors G B ∧
        DSep G A B {t} ∧ DSep (under G {t}) A {t} ∅))
    (x : ∀ j, V j) :
    mix M {t} {y} A B x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  change _ = p M {t} {y} ∅ x
  have outcome (hs : DSep G {y} {t} A) (z : ∀ j, V j) :
      p M ∅ {y} A z = p M {t} {y} A z :=
    (obs M dc hG hty.symm hay.symm hat.symm hs z).symm.trans
      (exch M dc hG hty.symm hay.symm hat.symm
        (dsep_of_sub (fun _ => sdiff_subset) hs) z)
  rcases hc with ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨_, hy, hn, hs⟩ | ⟨_, hy, _, hs, ha⟩
  · rw [drop_do M dc hG hty.symm hn]
    apply mix_constant M hat hay hby hab _ x
    intro z
    simpa only [union_empty] using
      obs M dc hG hay.symm (by simp) (by simp) hs.symm z
  · rw [drop_do M dc hG hty.symm hn]
    refine mix_reduce M (by simp) hay hby hab ?_ (fun _ => rfl) x
    intro z
    simp only [obs M dc hG hat hab hbt.symm hs]
    exact p_average M (by simp) hab.symm z
  · refine mix_reduce M hat hay hby hab ?_ (outcome hy) x
    intro z
    simp only [exch M dc hG hat hab hbt.symm hs, ← drop_do M dc hG hbt hn]
    exact p_average M hbt hab.symm z
  · refine mix_reduce M hat hay hby hab ?_ (outcome hy) x
    intro z
    have e (w : ∀ j, V j) : p M ∅ A ({t} ∪ B) w = p M {t} A ∅ w := by
      rw [union_comm, obs M dc hG hab hat hbt hs]
      simpa only [union_empty] using exch M dc hG hat (by simp) (by simp) ha w
    simp only [e]
    calc
      _ = ∑ w ∈ off B z, p M ∅ B ∅ w * p M {t} A ∅ z := by
        refine sum_congr rfl fun w hw => ?_
        rw [p_off M hw hbt hab.symm (by simp)]
      _ = _ := by rw [← Finset.sum_mul, p_one M (by simp), one_mul]

end Base

section Removal
include dc hG

/-- Removing L from the first summed role. The two alternatives respectively
make the outcome constant in L, or give the right weights to average it. -/
private theorem pruneA {T Y A B L : Finset ι}
    (hlt : Disjoint L T) (hly : Disjoint L Y)
    (hla : Disjoint L A) (hlb : Disjoint L B)
    (hat : Disjoint A T) (hay : Disjoint A Y) (hab : Disjoint A B)
    (hs : DSep G Y L A ∨ DSep G L (T ∪ B) A)
    (x : ∀ j, V j) :
    mix M T Y (L ∪ A) B x = mix M T Y A B x := by
  have hltb := disjoint_union_right.mpr ⟨hlt, hlb⟩
  have avg (z : ∀ j, V j) :
      ∑ w ∈ off L z, p M ∅ L (A ∪ (T ∪ B)) w * p M ∅ Y (L ∪ A) w =
        p M ∅ Y A z := by
    rcases hs with hy | hl
    · simp only [obs M dc hG hly.symm hay.symm hla hy]
      calc
        _ = ∑ w ∈ off L z, p M ∅ L (A ∪ (T ∪ B)) w * p M ∅ Y A z := by
          refine sum_congr rfl fun w hw => ?_
          rw [p_off M hw (by simp) hly hla]
        _ = _ := by
          rw [← Finset.sum_mul, p_one M (disjoint_union_right.mpr ⟨hla, hltb⟩), one_mul]
    · have htba := disjoint_union_left.mpr ⟨hat.symm, hab.symm⟩
      simp only [union_comm A (T ∪ B), obs M dc hG hltb hla htba hl]
      exact p_total M (by simp) hly hla z
  unfold mix
  rw [union_assoc, union_comm L (A ∪ B),
    sum_blocks (disjoint_union_left.mpr ⟨hla.symm, hlb.symm⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← avg z, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [p_chain M ∅ L A (T ∪ B), p_off M hw (by simp) hla hltb,
    p_off M hw (by simp) hlb (by simp)]
  ring

/-- Removing L from the second summed role. Either conditioning on T
preserves the weights of L, or L drops out of the conditional of A. -/
private theorem pruneB {T Y A B L : Finset ι}
    (hlt : Disjoint L T) (hly : Disjoint L Y)
    (hla : Disjoint L A) (hlb : Disjoint L B)
    (hat : Disjoint A T) (hbt : Disjoint B T) (hab : Disjoint A B)
    (hs : DSep G T L B ∨ DSep G A L (B ∪ T))
    (x : ∀ j, V j) :
    mix M T Y A (L ∪ B) x = mix M T Y A B x := by
  have hltb := disjoint_union_right.mpr ⟨hlt, hlb⟩
  have avg (z : ∀ j, V j) :
      ∑ w ∈ off L z, p M ∅ L B w * p M ∅ A (L ∪ (T ∪ B)) w =
        p M ∅ A (T ∪ B) z := by
    rcases hs with ht | ha
    · simp only [← obs M dc hG hlt hlb hbt.symm ht.symm]
      exact p_total M (by simp) hla hltb z
    · rw [union_comm B T] at ha
      simp only [obs M dc hG hla.symm (disjoint_union_right.mpr ⟨hat, hab⟩) hltb ha]
      calc
        _ = ∑ w ∈ off L z, p M ∅ L B w * p M ∅ A (T ∪ B) z := by
          refine sum_congr rfl fun w hw => ?_
          rw [p_off M hw (by simp) hla hltb]
        _ = _ := by rw [← Finset.sum_mul, p_one M hlb, one_mul]
  unfold mix
  rw [union_left_comm A L B, union_comm L (A ∪ B),
    sum_blocks (disjoint_union_left.mpr ⟨hla.symm, hlb.symm⟩)]
  refine sum_congr rfl fun z _ => ?_
  rw [← avg z, Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  rw [union_left_comm T L B, p_chain M ∅ L B ∅, union_empty,
    p_off M hw (by simp) hlb (by simp), p_off M hw (by simp) hly hla]
  ring

end Removal

private theorem eval_mix (R : Fin 4 → Finset ι) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = mix M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, mix, p,
    M.doJoint_empty, off]

end

section Bindings
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem base_valid (dc : DoCalculusAll) (hG : Acyclic G)
    (hR : Binding R t y) (hc : C.HoldsSets G R) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  intro card M x
  have ht : R 0 = {t} := hR.treatment
  have hy : R 1 = {y} := hR.outcome
  rw [eval_mix, ht, hy]
  have hty := hR.disjoint 0 1 (by decide)
  have hat := hR.disjoint 2 0 (by decide)
  have hbt := hR.disjoint 3 0 (by decide)
  have hay := hR.disjoint 2 1 (by decide)
  have hby := hR.disjoint 3 1 (by decide)
  rw [ht, hy] at hty
  rw [ht] at hat hbt
  rw [hy] at hay hby
  apply base_cases M (dc n card) hG hty hat hbt hay hby (hR.disjoint 2 3 (by decide)) _ x
  simpa only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty, ht, hy, mem_singleton, exists_eq_left] using hc

private theorem fixed_roles : ∀ i : Fin 2, 0 ≠ i.succ.succ ∧ 1 ≠ i.succ.succ := by
  decide

private theorem remove_binding (hR : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases e : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact sdiff_subset
    · rw [remove, Function.update_of_ne e]
  constructor
  · rw [remove, Function.update_of_ne (fixed_roles i).1]
    exact hR.treatment
  · rw [remove, Function.update_of_ne (fixed_roles i).2]
    exact hR.outcome
  · intro j k hjk
    exact disjoint_of_subset_left (sub j)
      (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))

private theorem remove_valid (dc : DoCalculusAll) (hG : Acyclic G)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) (hd : (D i).HoldsSets G (isolateRole R i v))
    (hr : SetFormula.ValidAll G (F.bindSets (remove R i v)) t y) :
    SetFormula.ValidAll G (F.bindSets R) t y := by
  intro card M x
  rw [← hr card M x, eval_mix, eval_mix]
  have hS := remove_binding hR i v
  have hl (j : Fin 4) : Disjoint {v} (remove R i v j) := by
    by_cases e : j = i.succ.succ
    · subst j
      rw [remove, Function.update_self]
      exact disjoint_sdiff
    · rw [remove, Function.update_of_ne e]
      exact disjoint_singleton_left.mpr (disjoint_left.mp (hR.disjoint _ _ (Ne.symm e)) hv)
  have h0 : isolateRole R i v 0 = remove R i v 0 := by
    exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) {v} (remove R i v) (0 : Fin 4)
  have h1 : isolateRole R i v 1 = remove R i v 1 := by
    exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) {v} (remove R i v) (1 : Fin 4)
  have h2 : isolateRole R i v 2 = remove R i v 2 := by
    exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) {v} (remove R i v) (2 : Fin 4)
  have h3 : isolateRole R i v 3 = remove R i v 3 := by
    exact Fin.snoc_castSucc (α := fun _ => Finset (Fin n)) {v} (remove R i v) (3 : Fin 4)
  have h4 : isolateRole R i v 4 = {v} := by
    exact Fin.snoc_last (α := fun _ => Finset (Fin n)) {v} (remove R i v)
  have same (j : Fin 4) (h : j ≠ i.succ.succ) : R j = remove R i v j :=
    (Function.update_of_ne h _ _).symm
  have restore : R i.succ.succ = {v} ∪ remove R i v i.succ.succ := by
    rw [remove, Function.update_self, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
  rw [same 0 (fixed_roles i).1, same 1 (fixed_roles i).2]
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · change R 2 = {v} ∪ remove R 0 v 2 at restore
    rw [restore, same 3 (by decide)]
    apply pruneA M (dc n card) hG (hl 0) (hl 1) (hl 2) (hl 3)
      (hS.disjoint 2 0 (by decide)) (hS.disjoint 2 1 (by decide))
      (hS.disjoint 2 3 (by decide)) _ x
    simpa [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4] using hd
  · change R 3 = {v} ∪ remove R 1 v 3 at restore
    rw [same 2 (by decide), restore]
    apply pruneB M (dc n card) hG (hl 0) (hl 1) (hl 2) (hl 3)
      (hS.disjoint 2 0 (by decide)) (hS.disjoint 3 0 (by decide))
      (hS.disjoint 2 3 (by decide)) _ x
    simpa [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0, h1, h2, h3, h4] using hd

end Bindings

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hc
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R h => exact base_valid dc hG hR h
  | step R i v hv hd _ ih =>
    exact remove_valid dc hG hR i v hv hd (ih (remove_binding hR i v))

end IdTheory.Discovered.Shape06

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape06.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape06.C IdTheory.Discovered.Shape06.D) :=
  IdTheory.Discovered.Shape06.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape06.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape06.C IdTheory.Discovered.Shape06.D) :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape06.sufficient

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape06.F IdTheory.Discovered.Shape06.C.sets :=
  IdTheory.Formula.SetSufficient.of_pruned IdTheory.Discovered.Shape06.sufficient

#print axioms IdTheory.Discovered.Shape06.sufficient
