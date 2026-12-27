import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula

namespace IdTheory.Discovered.Shape05

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) P(y | a, b)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.prob 1 {2, 3}))))

/-- The criterion: (((T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G))). -/
def C : Crit 4 := (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [3] []) (.dsep ⟨[], []⟩ [0] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [2] []) (.dsep ⟨[], []⟩ [0] [3] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [3] [2])))))))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); from B: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]
section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem iterate_finset_subset (f : Finset ι → Finset ι) {S U : Finset ι}
    (hS : S ⊆ U) (hf : ∀ R ⊆ U, f R ⊆ U) (n : ℕ) :
    (f^[n]) S ⊆ U := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hf _ ih

private theorem iterate_finset_fixed (f : Finset ι → Finset ι)
    (hf : ∀ S, S ⊆ f S) (S : Finset ι) :
    f ((f^[Fintype.card ι]) S) = (f^[Fintype.card ι]) S := by
  have h : ∀ n, f ((f^[n]) S) = (f^[n]) S ∨ n ≤ ((f^[n]) S).card := by
    intro n
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | hcard
      · exact Or.inl (congrArg f e)
      · by_cases e : f (f ((f^[n]) S)) = f ((f^[n]) S)
        · exact Or.inl e
        · by_cases e' : f ((f^[n]) S) = (f^[n]) S
          · exact False.elim (e (congrArg f e'))
          · have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne (hf _) (Ne.symm e'))
            exact Or.inr (Nat.lt_of_le_of_lt hcard hlt)
  rcases h (Fintype.card ι) with e | hcard
  · exact e
  · by_contra hne
    have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne (hf _) (Ne.symm hne))
    exact (not_lt_of_ge (Finset.card_le_univ _)) (Nat.lt_of_le_of_lt hcard hlt)

private theorem dsep_bar_of_not_ancestor {G : Graph ι} {t y : ι}
    (hty : t ≠ y) (ht : t ∉ ancestors G {y}) :
    DSep (bar G {t}) {y} {t} ∅ := by
  let H := bar G {t}
  let U := ancestors G {y}
  let A := ancestors H ({y} ∪ {t} ∪ ∅)
  have hy : y ∈ U := by
    change y ∈ ((addParents G)^[Fintype.card ι]) {y}
    generalize Fintype.card ι = n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have hclosed : addParents G U = U :=
    iterate_finset_fixed (addParents G) (fun _ _ hi => mem_union_left _ hi) {y}
  have hparent {i j : ι} (hi : i ∈ U) (hj : j ∈ G i) : j ∈ U := by
    rw [← hclosed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨i, hi, hj⟩⟩)
  have Ht : H t = ∅ := by simp [H, bar]
  have HA : A ⊆ insert t U := by
    apply iterate_finset_subset
    · intro i hi
      simp only [union_empty, mem_union, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact mem_insert_of_mem hy
      · exact mem_insert_self _ _
    · intro R hR j hj
      rcases mem_union.mp hj with hj | hj
      · exact hR hj
      · obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
        rcases Finset.mem_insert.mp (hR hi) with rfl | hi'
        · simp [Ht] at hp
        · apply mem_insert_of_mem
          apply hparent hi'
          by_cases e : i = t
          · subst i
            simp [Ht] at hp
          · simpa [H, bar, e] using hp
  have Hno {i : ι} (hi : i ∈ A) : t ∉ H i := by
    intro hp
    rcases Finset.mem_insert.mp (HA hi) with rfl | hi'
    · simp [Ht] at hp
    · apply ht (hparent hi' ?_)
      by_cases e : i = t
      · subst i
        simp [Ht] at hp
      · simpa [H, bar, e] using hp
  have no_adj_in (i : ι) : ¬ moralAdj H A i t := by
    rintro ⟨hi, _, hp | hp | ⟨c, hc, _, hp⟩⟩
    · exact Hno hi hp
    · simp [Ht] at hp
    · exact Hno hc hp
  have no_adj_out (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hp | hp | ⟨c, hc, hp, _⟩⟩
    · simp [Ht] at hp
    · exact Hno hi hp
    · exact Hno hc hp
  constructor
  · change Disjoint (((addNeighbours H A ∅)^[Fintype.card ι]) ({y} \ ∅)) ({t} \ ∅)
    simp only [sdiff_empty, disjoint_singleton_right]
    have hreach : ((addNeighbours H A ∅)^[Fintype.card ι]) {y} ⊆ univ.erase t := by
      apply iterate_finset_subset
      · simp [hty.symm]
      · intro R hR j hj
        rcases mem_union.mp hj with hj | hj
        · exact hR hj
        · obtain ⟨i, _, hji⟩ := (mem_filter.mp hj).2.2
          exact mem_erase.mpr ⟨fun e => no_adj_in i (e ▸ hji), mem_univ _⟩
    exact fun hj => (notMem_erase t univ) (hreach hj)
  · change Disjoint
      (((addNeighbours H (ancestors H ({t} ∪ {y} ∪ ∅)) ∅)^[Fintype.card ι])
        ({t} \ ∅)) ({y} \ ∅)
    rw [union_comm ({t} : Finset ι) {y}]
    change Disjoint (((addNeighbours H A ∅)^[Fintype.card ι]) ({t} \ ∅)) ({y} \ ∅)
    have hfixed : addNeighbours H A ∅ {t} = {t} := by
      apply subset_antisymm
      · intro j hj
        rcases mem_union.mp hj with hj | hj
        · exact hj
        · obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2.2
          obtain rfl := mem_singleton.mp hi
          exact False.elim (no_adj_out j hji)
      · exact fun _ hj => mem_union_left _ hj
    simp [Function.iterate_fixed hfixed, hty]

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem obs_drop {G : Graph ι} (dc : DoCalculus ι V) (hG : Acyclic G)
    (M : Model G V) {Y Z W : Finset ι} (hYZ : Disjoint Y Z)
    (hYW : Disjoint Y W) (hZW : Disjoint Z W) (h : DSep G Y Z W) (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ W) z = cond M.joint Y W z := by
  simpa only [bar_empty, empty_union, M.doJoint_empty] using
    dc.rule1 G hG M ∅ Y Z W z z (fun _ _ => rfl)
      (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _) hYZ hYW hZW
      (by simpa only [bar_empty, empty_union] using h)

/-- Split the sum over a union, with the values of the outer block fixed
during the inner sum. Both blocks may be empty. -/
private theorem sum_off_union {A B : Finset ι} (hAB : Disjoint A B)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z =
      ∑ w ∈ off B x, ∑ z ∈ off A w, f z := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | insert a A ha ih =>
    obtain ⟨haB, hAB'⟩ := disjoint_insert_left.mp hAB
    have ha' : a ∉ A ∪ B := by simp [ha, haB]
    rw [insert_union, sum_off_insert ha', ih hAB']
    simp only [sum_off_insert ha]

private theorem sum_marg_union (P : (∀ i, V i) → ℝ) {A B : Finset ι}
    (hAB : Disjoint A B) (x : ∀ j, V j) :
    ∑ z ∈ off A x, marg P (A ∪ B) z = marg P B x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | insert a A ha ih =>
    obtain ⟨haB, hAB'⟩ := disjoint_insert_left.mp hAB
    have ha' : a ∉ A ∪ B := by simp [ha, haB]
    rw [insert_union, sum_off_insert ha]
    simp only [sum_marg_insert P ha']
    exact ih hAB'

private theorem agree_off {A S : Finset ι} (h : Disjoint A S)
    {x z : ∀ j, V j} (hz : z ∈ off A x) : ∀ i ∈ S, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_right.mp h hi)

/-- Marginalize the first part of a joint conditional. -/
private theorem sum_cond_union (P : (∀ i, V i) → ℝ) {A B K : Finset ι}
    (hAB : Disjoint A B) (hAK : Disjoint A K) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond P (A ∪ B) K z = cond P B K x := by
  unfold cond
  rw [union_assoc, ← sum_marg_union P (disjoint_union_right.mpr ⟨hAB, hAK⟩) x,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [marg_congr P K (agree_off hAK hz)]

private theorem chain (P : (∀ i, V i) → ℝ) (hp : ∀ S z, 0 < marg P S z)
    (A B K : Finset ι) (z : ∀ i, V i) :
    cond P A (K ∪ B) z * cond P B K z = cond P (A ∪ B) K z := by
  unfold cond
  rw [union_comm K B, ← union_assoc, ← mul_div_assoc, div_mul_cancel₀ _ (hp _ _).ne']

private theorem total (P : (∀ i, V i) → ℝ) (hp : ∀ S z, 0 < marg P S z)
    {A Y K : Finset ι} (hAY : Disjoint A Y) (hAK : Disjoint A K) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond P A K z * cond P Y (K ∪ A) z = cond P Y K x := by
  refine Eq.trans ?_ (sum_cond_union P hAY hAK x)
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [mul_comm, chain P hp, union_comm Y A]

/-- After the chain rule, only the union of the summed roles matters. -/
private noncomputable def avg (P : (∀ i, V i) → ℝ) (T Y S : Finset ι)
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off S x, cond P S T z * cond P Y S z

variable {G : Graph ι}

private theorem joint_pos (M : Model G V) (S : Finset ι) (z : ∀ i, V i) :
    0 < marg M.joint S z := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S z

private theorem eval_avg (M : Model G V) (R : Fin 4 → Finset ι) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = avg M.joint (R 0) (R 1) (R 2 ∪ R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, avg, off,
    ← mul_assoc, chain M.joint (joint_pos M)]

private theorem avg_empty (M : Model G V) (T Y : Finset ι) (x : ∀ i, V i) :
    avg M.joint T Y ∅ x = cond M.joint Y ∅ x := by
  rw [avg, off_empty, sum_singleton, cond, empty_union, div_self (joint_pos M _ _).ne',
    one_mul]

/-- Rule 1 allows a whole block A to be summed out if, given the
remaining block B, either the treatment or the outcome is independent of A. -/
private theorem avg_drop (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {T Y A B : Finset ι} (hTA : Disjoint T A) (hTB : Disjoint T B)
    (hYA : Disjoint Y A) (hYB : Disjoint Y B) (hAB : Disjoint A B)
    (h : DSep G T A B ∨ DSep G Y A B) (x : ∀ i, V i) :
    avg M.joint T Y (A ∪ B) x = avg M.joint T Y B x := by
  unfold avg
  rw [sum_off_union hAB]
  refine Finset.sum_congr rfl fun w _ => ?_
  rcases h with h | h
  · have ha := obs_drop dc hG M hTA.symm hAB hTB h.symm
    have ht := total M.joint (joint_pos M) hYA.symm hAB w
    rw [union_comm B A] at ht
    rw [← ht, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    have hb := cond_congr M.joint B T
      (agree_off (disjoint_union_right.mpr ⟨hAB, hTA.symm⟩) hz)
    rw [← chain M.joint (joint_pos M) A B T, ha, hb, mul_comm (cond M.joint A B z),
      mul_assoc]
  · have hy := obs_drop dc hG M hYA hYB hAB h
    rw [← sum_cond_union M.joint hAB hTA.symm w, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [hy, cond_congr M.joint Y B
      (agree_off (disjoint_union_right.mpr ⟨hYA.symm, hAB⟩) hz)]

end

section

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem base_case (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hR : Binding R t y) (hc : C.HoldsSets G R)
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  have hty := hR.disjoint 0 1 (by decide)
  have hta := hR.disjoint 0 2 (by decide)
  have htb := hR.disjoint 0 3 (by decide)
  have hya := hR.disjoint 1 2 (by decide)
  have hyb := hR.disjoint 1 3 (by decide)
  have hab := hR.disjoint 2 3 (by decide)
  rw [hR.treatment, hR.outcome] at hty
  rw [hR.treatment] at hta htb
  rw [hR.outcome] at hya hyb
  have ht := disjoint_union_right.mpr ⟨hta, htb⟩
  have hy := disjoint_union_right.mpr ⟨hya, hyb⟩
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty, hR.treatment, hR.outcome, mem_singleton, exists_eq_left] at hc
  rw [eval_avg, hR.treatment, hR.outcome, M.effect_eq_cond hG]
  have no_effect (hn : t ∉ ancestors G {y}) :
      cond (M.doJoint {t} x) {y} ∅ x = cond M.joint {y} ∅ x := by
    simpa only [bar_empty, empty_union, ancestors_empty, sdiff_empty, M.doJoint_empty] using
      dc.rule3 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
        (by simp) (by simp) (by simp) hty.symm (by simp) (by simp)
        (by simpa only [bar_empty, empty_union, ancestors_empty, sdiff_empty] using
          dsep_bar_of_not_ancestor (disjoint_singleton.mp hty) hn)
  have finish_block {S : Finset (Fin n)} (htS : Disjoint {t} S) (hyS : Disjoint {y} S)
      (h : DSep G {t} S ∅ ∨ DSep G {y} S ∅) :
      avg M.joint {t} {y} S x = cond M.joint {y} ∅ x := by
    simpa only [union_empty, avg_empty] using
      avg_drop dc hG M htS (disjoint_empty_right _) hyS (disjoint_empty_right _)
        (disjoint_empty_right _) h x
  rcases hc with ⟨_, hs, hi⟩ | ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hn, hs, hi⟩ |
    ⟨hn, hs, hi⟩ | ⟨hn, hs, hi⟩ | ⟨hn, hs, hi⟩
  · have exchange : cond M.joint {y} {t} x = cond (M.doJoint {t} x) {y} ∅ x := by
      simpa only [bar_empty, empty_union, union_empty, M.doJoint_empty] using
        dc.rule2 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
          (by simp) (by simp) (by simp) hty.symm (by simp) (by simp)
          (by simpa only [bar_empty, empty_union] using hs.symm)
    rw [← exchange]
    have he := total M.joint (joint_pos M) hy.symm ht.symm x
    simp only [obs_drop dc hG M hty.symm hy ht hi.symm] at he
    exact he
  · rw [no_effect hn]
    exact finish_block ht hy (.inl hs)
  · rw [no_effect hn]
    exact finish_block ht hy (.inr hs)
  · rw [no_effect hn, avg_drop dc hG M hta htb hya hyb hab (.inl hi)]
    exact finish_block htb hyb (.inr hs)
  · rw [no_effect hn, avg_drop dc hG M hta htb hya hyb hab (.inr hi)]
    exact finish_block htb hyb (.inl hs)
  · rw [no_effect hn, union_comm (R 2) (R 3),
      avg_drop dc hG M htb hta hyb hya hab.symm (.inl hi)]
    exact finish_block hta hya (.inr hs)
  · rw [no_effect hn, union_comm (R 2) (R 3),
      avg_drop dc hG M htb hta hyb hya hab.symm (.inr hi)]
    exact finish_block hta hya (.inl hs)

private theorem binding_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin 4) : remove R i v j ⊆ R j := by
    unfold remove
    by_cases e : j = i.succ.succ
    · subst j
      rw [Function.update_self]
      exact sdiff_subset
    · rw [Function.update_of_ne e]
  constructor
  · rw [remove, Function.update_of_ne (Fin.succ_ne_zero i.succ).symm]
    exact hR.treatment
  · have h1 : (1 : Fin 4) ≠ i.succ.succ :=
      fun e => Fin.succ_ne_zero i (Fin.succ_inj.mp e.symm)
    rw [remove, Function.update_of_ne h1]
    exact hR.outcome
  · intro j k hjk
    exact disjoint_of_subset_left (sub j)
      (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))

private theorem split_remove (hR : Binding R t y) (i : Fin 2) (v : Fin n)
    (hv : v ∈ R i.succ.succ) :
    R 2 ∪ R 3 = {v} ∪ (remove R i v 2 ∪ remove R i v 3) ∧
      Disjoint {v} (remove R i v 2 ∪ remove R i v 3) := by
  have hab := hR.disjoint 2 3 (by decide)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change R 2 ∪ R 3 = {v} ∪ (R 2 \ {v} ∪ R 3) ∧ Disjoint {v} (R 2 \ {v} ∪ R 3)
    rw [← union_assoc, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
    exact ⟨rfl, disjoint_union_right.mpr
      ⟨disjoint_sdiff, disjoint_singleton_left.mpr (disjoint_left.mp hab hv)⟩⟩
  · change v ∈ R 3 at hv
    change R 2 ∪ R 3 = {v} ∪ (R 2 ∪ R 3 \ {v}) ∧ Disjoint {v} (R 2 ∪ R 3 \ {v})
    rw [union_left_comm, union_sdiff_of_subset (singleton_subset_iff.mpr hv)]
    exact ⟨rfl, disjoint_union_right.mpr
      ⟨disjoint_singleton_left.mpr (disjoint_right.mp hab hv), disjoint_sdiff⟩⟩

private theorem drop_condition (i : Fin 2) (v : Fin n)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    DSep G (remove R i v 0) {v} (remove R i v 2 ∪ remove R i v 3) ∨
    DSep G (remove R i v 1) {v} (remove R i v 2 ∪ remove R i v 3) := by
  have he : D i = D 0 := by
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> rfl
  rw [he] at hd
  simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hd
  exact hd

private theorem eval_remove (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hR : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hR' := binding_remove hR i v
  obtain ⟨he, hvS⟩ := split_remove hR i v hv
  have ht := disjoint_union_right.mpr
    ⟨hR.disjoint 0 2 (by decide), hR.disjoint 0 3 (by decide)⟩
  have hy := disjoint_union_right.mpr
    ⟨hR.disjoint 1 2 (by decide), hR.disjoint 1 3 (by decide)⟩
  rw [he, disjoint_union_right, hR.treatment] at ht
  rw [he, disjoint_union_right, hR.outcome] at hy
  have hs := drop_condition i v hd
  rw [hR'.treatment, hR'.outcome] at hs
  rw [eval_avg, eval_avg, hR.treatment, hR.outcome, hR'.treatment, hR'.outcome, he]
  exact avg_drop dc hG M ht.1 ht.2 hy.1 hy.2 hvS hs x

end

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hR hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R hc => exact base_case (dc n card) hG hR hc M x
  | step R i v hv hd _ ih =>
    exact (eval_remove (dc n card) hG hR i v hv hd M x).trans
      (ih (binding_remove hR i v))

end IdTheory.Discovered.Shape05

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape05.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape05.C IdTheory.Discovered.Shape05.D) :=
  IdTheory.Discovered.Shape05.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape05.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape05.C IdTheory.Discovered.Shape05.D) :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape05.sufficient

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape05.F IdTheory.Discovered.Shape05.C.sets :=
  IdTheory.Formula.SetSufficient.of_pruned IdTheory.Discovered.Shape05.sufficient

#print axioms IdTheory.Discovered.Shape05.sufficient
