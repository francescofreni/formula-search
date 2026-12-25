import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape03

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) P(y | a, t)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.prob 1 {0, 2}))))

/-- The criterion: ((({Y} ⊥ {A} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({A} ⊥ {T} | {B} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({B} ⊥ {T} | {} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [3] [0] []))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); from B: (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a, b} P(a | b) P(b | t) P(y | a): ({Y} ⊥ {T} | {A} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({B} ⊥ {A} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(Y) in G[bar B]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (B ∈ An(A) in G) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {A} | {} in G[under B]) ∧ ({A} ⊥ {Y} | {} in G[under A]))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.anc ⟨[], []⟩ 3 2) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[], [3]⟩ [3] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] []))))))))))

/-- Its removals: (({B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {A} in G)); (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({A} ⊥ {T} | {B} in G). -/
def W_1_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_1_1 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_1_1 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_1.sets
    (GraphCond.viaWhole W_1_1 ![[0], [1], [2]] (C_1_1.pruned D_1_1))) D_1

/-- A step to the effect: P(y | a, do(t)) averaged: ({T} ⊥ {Y} | {A} in G[under T]). -/
def W_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2])

/-- Its criterion: ¬(A ∈ An(A) in G). -/
def C_2 : Crit 4 := (.not (.anc ⟨[], []⟩ 2 2))

/-- Its removals: ((({C} ⊥ {B} | {A} in G) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A} in G[bar T])); (({A} ⊥ {C} | {B} in G) ∨ ({T} ⊥ {C} | {B} in G)). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2])), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [0] [4] [3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1)
    (GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
/- The step W_1 leads to Shape00. We adapt its set proof here, with
the criteria and removal rules numbered as in H_1. -/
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

/-- The weights may condition on S instead of W if the two weights
agree, or if the outcome ignores the variable being averaged out. -/
private theorem average_between {Y A W S : Finset ι}
    (hYA : Disjoint Y A) (hYW : Disjoint Y W) (hAW : Disjoint A W)
    (hAS : Disjoint A S)
    (hs : DSep G Y A W ∨ ∀ z, cond M.joint A S z = cond M.joint A W z)
    (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A S z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  rcases hs with hy | he
  · calc
      _ = ∑ z ∈ off A x, cond M.joint A S z * cond M.joint Y W x := by
        refine sum_congr rfl fun z hz => ?_
        rw [obs_rule1 M dc hG hYA hYW hAW hy z,
          cond_congr M.joint Y W (fixed_off (disjoint_union_right.mpr ⟨hYA.symm, hAW⟩) hz)]
      _ = _ := by rw [← Finset.sum_mul, weights_one M hAS, one_mul]
  · simp only [he]
    exact total M hYA.symm hAW x

private theorem average {T Y A W : Finset ι}
    (hTA : Disjoint T A) (hYA : Disjoint Y A) (hTW : Disjoint T W)
    (hYW : Disjoint Y W) (hAW : Disjoint A W)
    (hs : DSep G T A W ∨ DSep G Y A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A (T ∪ W) z * cond M.joint Y (A ∪ W) z =
      cond M.joint Y W x := by
  apply average_between M dc hG hYA hYW hAW (disjoint_union_right.mpr ⟨hTA.symm, hAW⟩)
  exact hs.symm.imp_right fun ht => obs_rule1 M dc hG hTA.symm hAW hTW ht.symm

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

private noncomputable def weighted (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off A x, cond M.joint A B z * cond M.joint Y (T ∪ A) z

/-- Split P(v,A | B) by the chain rule and average over v first. -/
private theorem weighted_remove {T Y A B : Finset ι} {v : ι}
    (hv : v ∉ A) (ht : Disjoint T ({v} ∪ A)) (hy : Disjoint Y ({v} ∪ A))
    (hb : Disjoint B ({v} ∪ A)) (hyt : Disjoint Y T)
    (hs : DSep G Y {v} (T ∪ A) ∨
      ∀ z, cond M.joint {v} (B ∪ A) z = cond M.joint {v} (T ∪ A) z)
    (x : ∀ j, V j) :
    weighted M T Y ({v} ∪ A) B x = weighted M T Y A B x := by
  obtain ⟨htv, _⟩ := disjoint_union_right.mp ht
  obtain ⟨hyv, hya⟩ := disjoint_union_right.mp hy
  obtain ⟨hbv, _⟩ := disjoint_union_right.mp hb
  have hva : Disjoint {v} A := disjoint_singleton_left.mpr hv
  have hvb : Disjoint {v} (B ∪ A) := disjoint_union_right.mpr ⟨hbv.symm, hva⟩
  have hav := average_between M dc hG hyv (disjoint_union_right.mpr ⟨hyt, hya⟩)
    (disjoint_union_right.mpr ⟨htv.symm, hva⟩) hvb hs
  unfold weighted
  rw [split_off hv, union_left_comm T {v} A]
  refine sum_congr rfl fun z _ => ?_
  rw [← hav z, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e := cond_congr M.joint A B (fixed_off (disjoint_union_right.mpr ⟨hva, hbv.symm⟩) hw)
  rw [← e, union_comm B A, ← mul_assoc, chain, union_comm A {v}]

private theorem adjust_remove {T Y A : Finset ι} {v : ι}
    (hv : v ∉ A) (ht : Disjoint T ({v} ∪ A)) (hy : Disjoint Y ({v} ∪ A))
    (hs : DSep G T {v} A ∨ DSep G Y {v} A) (x : ∀ j, V j) :
    adjust M T Y ({v} ∪ A) x = adjust M T Y A x := by
  obtain ⟨htv, hta⟩ := disjoint_union_right.mp ht
  have hva : Disjoint {v} A := disjoint_singleton_left.mpr hv
  simpa only [weighted, adjust, empty_union] using
    weighted_remove M dc hG hv (disjoint_empty_left _) hy ht (disjoint_empty_right _)
      (by rw [empty_union]; exact hs.symm.imp_right fun h =>
        obs_rule1 M dc hG htv.symm hva hta h.symm) x

private theorem adjust_erase {T Y A : Finset ι} {v : ι}
    (hv : v ∈ A) (ht : Disjoint T A) (hy : Disjoint Y A)
    (hs : DSep G T {v} (A \ {v}) ∨ DSep G Y {v} (A \ {v})) (x : ∀ j, V j) :
    adjust M T Y A x = adjust M T Y (A \ {v}) x := by
  have eu : {v} ∪ (A \ {v}) = A := by
    rw [sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
  have e := adjust_remove M dc hG (v := v) (A := A \ {v}) (by simp)
    (by rw [eu]; exact ht) (by rw [eu]; exact hy) hs x
  rwa [eu] at e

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

private theorem binding_remove {k n : ℕ} {R : Fin (k + 2) → Finset (Fin n)}
    {t y : Fin n} (hb : Binding R t y) (i : Fin k) (v : Fin n) :
    Binding (remove R i v) t y := by
  have sub (j : Fin (k + 2)) : remove R i v j ⊆ R j := by
    unfold remove
    by_cases hj : j = i.succ.succ
    · subst j
      rw [Function.update_self]
      exact sdiff_subset
    · rw [Function.update_of_ne hj]
  refine ⟨?_, ?_, fun j l hjl => disjoint_of_subset_left (sub j)
    (disjoint_of_subset_right (sub l) (hb.disjoint j l hjl))⟩
  · unfold remove
    rw [Function.update_of_ne (show (0 : Fin (k+2)) ≠ i.succ.succ by
      intro e
      have he := congrArg Fin.val e
      change 0 = i.val + 1 + 1 at he
      omega)]
    exact hb.treatment
  · unfold remove
    rw [Function.update_of_ne (show (1 : Fin (k+2)) ≠ i.succ.succ by
      intro e
      have he := congrArg Fin.val e
      change 1 = i.val + 1 + 1 at he
      omega)]
    exact hb.outcome

private theorem simpler (dc : DoCalculusAll) {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {R : Fin 3 → Finset (Fin n)} {t y : Fin n} (hb : Binding R t y)
    (hp : C_1_1.pruned D_1_1 n G R) (card : Fin n → ℕ)
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    adjust M (R 0) (R 1) (R 2) x = M.effect t y x := by
  change Crit.Pruned C_1_1 D_1_1 G R at hp
  induction hp with
  | base R hc =>
    have hty := hb.disjoint 0 1 (by decide)
    have hta := hb.disjoint 0 2 (by decide)
    have hya := hb.disjoint 1 2 (by decide)
    simp [C_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
    simp only [hb.treatment, hb.outcome] at hty hta hya hc ⊢
    exact adjust_base M (dc n card) hG hty hta hya hc x
  | step R i v hv hd _ ih =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    change v ∈ R 2 at hv
    have hs : DSep G (R 0) {v} (R 2 \ {v}) ∨ DSep G (R 1) {v} (R 2 \ {v}) := by
      simp [D_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    rw [adjust_erase M (dc n card) hG hv (hb.disjoint 0 2 (by decide))
      (hb.disjoint 1 2 (by decide)) hs x]
    exact ih (binding_remove hb 0 v)

section GraphLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem iterate_fixed_card (f : Finset ι → Finset ι) (S : Finset ι)
    (hf : ∀ U, U ⊆ f U) :
    f ((f^[Fintype.card ι]) S) = (f^[Fintype.card ι]) S := by
  have lower : ∀ m, f ((f^[m]) S) ≠ (f^[m]) S → m ≤ ((f^[m]) S).card := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro hn
      have hm : f ((f^[m]) S) ≠ (f^[m]) S := fun e => hn (by rw [e, e])
      have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hf ((f^[m]) S), Ne.symm hm⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm) ht)
  by_contra h
  have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hf ((f^[Fintype.card ι]) S), Ne.symm h⟩)
  exact (not_lt_of_ge (Finset.card_le_univ _)) (lt_of_le_of_lt (lower _ h) ht)

private theorem mem_ancestors_iff {G : Graph ι} {S : Finset ι} {u : ι} :
    u ∈ ancestors G S ↔ ∃ v ∈ S, Relation.ReflTransGen (fun i j => j ∈ G i) v u := by
  have grow (m : ℕ) : ∀ i ∈ (addParents G)^[m] S,
      ∃ v ∈ S, Relation.ReflTransGen (fun i j => j ∈ G i) v i := by
    induction m with
    | zero => exact fun i hi => ⟨i, hi, .refl⟩
    | succ m ih =>
      intro i hi
      rw [Function.iterate_succ_apply', addParents, mem_union, mem_filter] at hi
      rcases hi with hi | ⟨_, j, hj, he⟩
      · exact ih i hi
      · obtain ⟨v, hv, hp⟩ := ih j hj
        exact ⟨v, hv, hp.tail he⟩
  refine ⟨grow _ u, ?_⟩
  rintro ⟨v, hv, hp⟩
  have base (m : ℕ) : S ⊆ (addParents G)^[m] S := by
    induction m with
    | zero => exact Subset.rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (subset_union_left)
  have fixed : addParents G (ancestors G S) = ancestors G S :=
    iterate_fixed_card (addParents G) S (fun _ => subset_union_left)
  induction hp with
  | refl => exact base _ hv
  | tail _ he ih =>
    rw [← fixed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, _, ih, he⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem path_from_root {G : Graph ι} {v u : ι}
    (hr : G v = ∅) (hp : Relation.ReflTransGen (fun i j => j ∈ G i) v u) : u = v := by
  induction hp with
  | refl => rfl
  | tail _ he ih => simp [ih, hr] at he

private theorem ancestors_roots_sub {G H : Graph ι} (hGH : G.Sub H)
    {U S : Finset ι} (hr : ∀ v ∈ S, G v = ∅) :
    ancestors G (U ∪ S) ⊆ ancestors H U ∪ S := by
  intro u hu
  obtain ⟨v, hv, hp⟩ := mem_ancestors_iff.mp hu
  rcases mem_union.mp hv with hv | hv
  · exact mem_union_left _ (mem_ancestors_iff.mpr
      ⟨v, hv, Relation.ReflTransGen.mono (fun i _ he => hGH i he) _ _ hp⟩)
  · exact mem_union_right _ ((path_from_root (hr v hv) hp).symm ▸ hv)

/-- Adding roots to the conditioning set preserves separation. In the
ancestral graph this adds at most the roots themselves, which have no
parents to join by moralization. -/
private theorem dsep_add_roots {G H : Graph ι} (hGH : G.Sub H)
    {X Y S Z : Finset ι} (hr : ∀ v ∈ S, G v = ∅) (hd : DSep H X Y Z) :
    DSep G X Y (S ∪ Z) := by
  have go (U W : Finset ι) (h : DSepDir H U W Z) : DSepDir G U W (S ∪ Z) := by
    let D := ancestors G (U ∪ W ∪ (S ∪ Z))
    let E := ancestors H (U ∪ W ∪ Z)
    have hDE : D ⊆ E ∪ S := by
      unfold D E
      rw [union_comm S Z, ← union_assoc]
      exact ancestors_roots_sub hGH hr
    have edge {i j : ι} (hi : i ∉ S) (hj : j ∉ S) (he : moralAdj G D i j) :
        moralAdj H E i j := by
      refine ⟨(mem_union.mp (hDE he.1)).resolve_right hi,
        (mem_union.mp (hDE he.2.1)).resolve_right hj, ?_⟩
      rcases he.2.2 with hij | hji | ⟨c, hc, hic, hjc⟩
      · exact Or.inl (hGH i hij)
      · exact Or.inr (Or.inl (hGH j hji))
      · have hcS : c ∉ S := fun h => by simp [hr c h] at hic
        exact Or.inr (Or.inr ⟨c, (mem_union.mp (hDE hc)).resolve_right hcS,
          hGH c hic, hGH c hjc⟩)
    have reach (m : ℕ) : ∀ j ∈ (addNeighbours G D (S ∪ Z))^[m] (U \ (S ∪ Z)),
        j ∉ S ∧ j ∈ (addNeighbours H E Z)^[m] (U \ Z) := by
      induction m with
      | zero =>
        intro j hj
        obtain ⟨hu, hn⟩ := mem_sdiff.mp hj
        exact ⟨fun hs => hn (mem_union_left _ hs),
          mem_sdiff.mpr ⟨hu, fun hz => hn (mem_union_right _ hz)⟩⟩
      | succ m ih =>
        intro j hj
        rw [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter] at hj
        rw [Function.iterate_succ_apply']
        rcases hj with hj | ⟨_, hjS, i, hi, hij⟩
        · exact ⟨(ih j hj).1, mem_union_left _ (ih j hj).2⟩
        · rw [mem_union, not_or] at hjS
          exact ⟨hjS.1, mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _, hjS.2, i, (ih i hi).2, edge (ih i hi).1 hjS.1 hij⟩)⟩
    apply Finset.disjoint_left.mpr
    intro j h1 h2
    obtain ⟨hw, hn⟩ := mem_sdiff.mp h2
    exact Finset.disjoint_left.mp h (reach _ j h1).2
      (mem_sdiff.mpr ⟨hw, fun hz => hn (mem_union_right _ hz)⟩)
  exact ⟨go X Y hd.1, go Y X hd.2⟩

private theorem dsep_with_roots {G H : Graph ι} (hGH : G.Sub H)
    {X Y S : Finset ι} (hr : ∀ v ∈ S, G v = ∅) (hd : DSep H X Y ∅) :
    DSep G X Y S := by
  simpa only [union_empty] using dsep_add_roots hGH hr hd

private theorem dsep_root {G : Graph ι} {u : ι} {V : Finset ι} (hu : G u = ∅)
    (hn : u ∉ ancestors G V) : DSep G V {u} ∅ := by
  have iso (W : Finset ι) (hW : W ⊆ V ∪ {u}) (i : ι) :
      ¬ moralAdj G (ancestors G W) u i := by
    have noChild {c : ι} (hc : c ∈ ancestors G W) (he : u ∈ G c) : False := by
      obtain ⟨w, hw, hp⟩ := mem_ancestors_iff.mp hc
      rcases mem_union.mp (hW hw) with hv | hw'
      · exact hn (mem_ancestors_iff.mpr ⟨w, hv, hp.tail he⟩)
      · have e := (path_from_root (v := w) (by rw [mem_singleton.mp hw', hu]) hp).trans
          (mem_singleton.mp hw')
        simp [e, hu] at he
    rintro ⟨_, hi, he | he | ⟨c, hc, he, _⟩⟩
    · simp [hu] at he
    · exact noChild hi he
    · exact noChild hc he
  have dir (X Y : Finset ι) (hXY : X ∪ Y ⊆ V ∪ {u}) (hd : Disjoint X Y)
      (hside : X = {u} ∨ Y = {u}) : DSepDir G X Y ∅ := by
    let W := ancestors G (X ∪ Y ∪ ∅)
    have hi (i : ι) : ¬ moralAdj G W u i := iso _ (by simpa only [union_empty] using hXY) i
    have hj (i : ι) : ¬ moralAdj G W i u := by
      rintro ⟨h1, h2, he | he | ⟨c, hc, hci, hcu⟩⟩
      · exact hi i ⟨h2, h1, Or.inr (Or.inl he)⟩
      · exact hi i ⟨h2, h1, Or.inl he⟩
      · exact hi i ⟨h2, h1, Or.inr (Or.inr ⟨c, hc, hcu, hci⟩)⟩
    rcases hside with rfl | rfl
    · have fixed : addNeighbours G W ∅ {u} = {u} := by
        ext i
        simp [addNeighbours, hi]
      unfold DSepDir
      change Disjoint ((addNeighbours G W ∅)^[Fintype.card ι] ({u} \ ∅)) (Y \ ∅)
      simpa only [sdiff_empty, Function.iterate_fixed fixed] using hd
    · have hnX : u ∉ X := disjoint_singleton_right.mp hd
      have reach (m : ℕ) : u ∉ (addNeighbours G W ∅)^[m] (X \ ∅) := by
        induction m with
        | zero => simpa using hnX
        | succ m ih => simpa [Function.iterate_succ_apply', addNeighbours, hj] using ih
      unfold DSepDir
      simpa only [sdiff_empty, disjoint_singleton_right] using (show
        u ∉ (addNeighbours G W ∅)^[Fintype.card ι] (X \ ∅) from reach _)
  have hd : Disjoint V {u} := disjoint_singleton_right.mpr fun huv =>
    hn (mem_ancestors_iff.mpr ⟨u, huv, .refl⟩)
  exact ⟨dir _ _ Subset.rfl hd (Or.inr rfl),
    dir _ _ (by rw [union_comm]) hd.symm (Or.inl rfl)⟩

omit [Fintype ι] in
private theorem bar_sub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  by_cases h : i ∈ S <;> simp [bar, h]


private theorem dsep_drop {G : Graph ι} {t : ι} {U : Finset ι}
    (hn : t ∉ ancestors G U) : DSep (bar G {t}) U {t} ∅ := by
  apply dsep_root (by simp [bar])
  intro ht
  obtain ⟨v, hv, hp⟩ := mem_ancestors_iff.mp ht
  exact hn (mem_ancestors_iff.mpr
    ⟨v, hv, Relation.ReflTransGen.mono (fun i _ h => bar_sub G {t} i h) _ _ hp⟩)

private theorem dsep_drop_after {G : Graph ι} {t : ι} {W U : Finset ι}
    (hn : t ∉ ancestors (bar G W) U) :
    DSep (bar (bar G W) {t}) U {t} W := by
  refine dsep_with_roots (fun _ => Subset.rfl) ?_ (dsep_drop hn)
  intro i hi
  simp [bar, hi]

private theorem dsep_exchange {G : Graph ι} {T W U : Finset ι}
    (hs : DSep (under G W) U W ∅) :
    DSep (under (bar G T) W) U W T := by
  refine dsep_with_roots (G := under (bar G T) W) (H := under G W) ?_ ?_ hs
  · intro i j hj
    exact mem_sdiff.mpr ⟨bar_sub G T i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  intro i hi
  simp [bar, under, hi]

/-- With no conditioning, moral reachability from X includes its ancestors
and cannot meet the ancestors of a separated set Y. -/
private theorem no_common {G : Graph ι} {X Y : Finset ι}
    (hs : DSep G X Y ∅) : Disjoint (ancestors G X) (ancestors G Y) := by
  let D := ancestors G (X ∪ Y ∪ ∅)
  let f := addNeighbours G D ∅
  let R := f^[Fintype.card ι] (X \ ∅)
  have start (m : ℕ) : X ⊆ f^[m] (X \ ∅) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans subset_union_left
  have stop : Disjoint R (Y \ ∅) := hs.1
  have fixed : f R = R := iterate_fixed_card f _ (fun _ => subset_union_left)
  have step {i j : ι} (hi : i ∈ R) (he : moralAdj G D i j) : j ∈ R := by
    rw [← fixed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, notMem_empty _, i, hi, he⟩)
  have same {v u : ι} (hv : v ∈ X ∪ Y ∪ ∅)
      (p : Relation.ReflTransGen (fun i j => j ∈ G i) v u) :
      u ∈ R ↔ v ∈ R := by
    induction p with
    | refl => exact Iff.rfl
    | @tail i j p he ih =>
      have hi : i ∈ D := mem_ancestors_iff.mpr ⟨v, hv, p⟩
      have hj : j ∈ D := mem_ancestors_iff.mpr ⟨v, hv, p.tail he⟩
      exact Iff.trans ⟨fun h => step h ⟨hj, hi, .inr (.inl he)⟩,
        fun h => step h ⟨hi, hj, .inl he⟩⟩ ih
  refine disjoint_left.mpr ?_
  intro u hx hy
  obtain ⟨v, hv, pv⟩ := mem_ancestors_iff.mp hx
  obtain ⟨w, hw, pw⟩ := mem_ancestors_iff.mp hy
  have hu : u ∈ R := (same (mem_union_left _ (mem_union_left _ hv)) pv).mpr (start _ hv)
  have hwr := (same (mem_union_left _ (mem_union_right _ hw)) pw).mp hu
  exact disjoint_left.mp stop hwr (by simpa using hw)

/-- Follow a path backwards. Each ancestor either still reaches the target
after cutting incoming edges to B, or reaches B without leaving B again. -/
private theorem cut_path {G : Graph ι} {t : ι} {B Y : Finset ι}
    (ht : t ∈ ancestors G Y) :
    t ∈ ancestors (bar G B) Y ∨ t ∈ ancestors (under G B) B := by
  obtain ⟨y, hy, p⟩ := mem_ancestors_iff.mp ht
  clear ht
  induction p with
  | refl => exact .inl (mem_ancestors_iff.mpr ⟨y, hy, .refl⟩)
  | @tail i j p he ih =>
    by_cases hj : j ∈ B
    · exact .inr (mem_ancestors_iff.mpr ⟨j, hj, .refl⟩)
    have e : j ∈ under G B i := mem_sdiff.mpr ⟨he, hj⟩
    by_cases hi : i ∈ B
    · exact .inr (mem_ancestors_iff.mpr ⟨i, hi, .single e⟩)
    rcases ih with h | h
    · obtain ⟨v, hv, q⟩ := mem_ancestors_iff.mp h
      exact .inl (mem_ancestors_iff.mpr ⟨v, hv, q.tail (by simpa [bar, hi] using he)⟩)
    · obtain ⟨v, hv, q⟩ := mem_ancestors_iff.mp h
      exact .inr (mem_ancestors_iff.mpr ⟨v, hv, q.tail e⟩)

/-- A path to A in the graph with incoming edges to B cut would make
t a common ancestor of B and A in the graph with outgoing edges cut. -/
private theorem cut_middle {G : Graph ι} {t : ι} {A B Y : Finset ι}
    (htb : t ∉ B) (hy : t ∈ ancestors G Y) (hby : t ∉ ancestors (bar G B) Y)
    (hs : DSep (under G B) B A ∅) : t ∉ ancestors (bar G B) A := by
  have ht := (cut_path (B := B) hy).resolve_left hby
  intro hpath
  apply disjoint_left.mp (no_common hs) ht
  obtain ⟨a, ha, p⟩ := mem_ancestors_iff.mp hpath
  refine mem_ancestors_iff.mpr ⟨a, ha, ?_⟩
  clear hy hby ht hpath
  induction p with
  | refl => exact .refl
  | @tail i j p he ih =>
    have hi : i ∉ B := fun h => by simp [bar, h] at he
    exact (ih hi).tail (mem_sdiff.mpr ⟨bar_sub G B i he, htb⟩)

end GraphLemmas


section Serial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

private theorem sum_off_union {A B : Finset ι} (hab : Disjoint A B)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ w ∈ off (A ∪ B) x, f w = ∑ z ∈ off B x, ∑ w ∈ off A z, f w := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert v A hv ih =>
    obtain ⟨hvb, hab'⟩ := disjoint_insert_left.mp hab
    have hv' : v ∉ A ∪ B := by simp [hv, hvb]
    rw [insert_union, sum_off_insert hv', ih hab']
    exact sum_congr rfl fun z _ => (sum_off_insert hv z f).symm

/-- The two formulas differ only in the additional conditioning set U
of the outcome. U is T for F, and empty after applying W_1. -/
private noncomputable def twoStage (T Y A B U : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A B z *
    (cond M.joint B T z * cond M.joint Y (U ∪ A) z)

private theorem twoStage_sum_B {T Y A B U : Finset ι} (hab : Disjoint A B)
    (hyb : Disjoint Y B) (hub : Disjoint U B) (x : ∀ j, V j) :
    twoStage M T Y A B U x =
      ∑ z ∈ off A x, adjust M T A B z * cond M.joint Y (U ∪ A) z := by
  unfold twoStage adjust
  rw [union_comm A B, sum_off_union hab.symm]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have hd : Disjoint B (Y ∪ (U ∪ A)) :=
    disjoint_union_right.mpr ⟨hyb.symm, disjoint_union_right.mpr ⟨hub.symm, hab.symm⟩⟩
  rw [cond_congr M.joint Y (U ∪ A) (fixed_off hd hw), ← mul_assoc,
    mul_comm (cond M.joint A B w)]

private theorem twoStage_sum_A {T Y A B U : Finset ι} (hab : Disjoint A B)
    (hta : Disjoint T A) (x : ∀ j, V j) :
    twoStage M T Y A B U x =
      ∑ z ∈ off B x, cond M.joint B T z * weighted M U Y A B z := by
  unfold twoStage weighted
  rw [sum_off_union hab]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [cond_congr M.joint B T (fixed_off (disjoint_union_right.mpr ⟨hab, hta.symm⟩) hw),
    mul_left_comm]

private noncomputable def serial (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  twoStage M T Y A B ∅ x

private theorem sum_B {T Y A B : Finset ι} (hab : Disjoint A B) (hyb : Disjoint Y B)
    (x : ∀ j, V j) :
    serial M T Y A B x =
      ∑ z ∈ off A x, adjust M T A B z * cond M.joint Y A z := by
  simpa only [serial, empty_union] using
    twoStage_sum_B M (T := T) hab hyb (disjoint_empty_left _) x

private theorem sum_A {T Y A B : Finset ι} (hab : Disjoint A B) (hta : Disjoint T A)
    (x : ∀ j, V j) :
    serial M T Y A B x =
      ∑ z ∈ off B x, cond M.joint B T z * adjust M B Y A z := by
  simpa only [serial, weighted, adjust, empty_union] using
    twoStage_sum_A M (Y := Y) (U := ∅) hab hta x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem adjust_cond {T A B : Finset ι}
    (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hs : DSep G A T B) (x : ∀ j, V j) :
    adjust M T A B x = cond M.joint A T x := by
  have e := total M hab.symm htb.symm x
  rw [union_comm B T] at e
  simp only [obs_rule1 M dc hG hta.symm hab htb hs] at e
  exact e

private theorem via_adjust {T Y A B : Finset ι} (hta : Disjoint T A)
    (htb : Disjoint T B) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G A T B) (x : ∀ j, V j) :
    serial M T Y A B x = adjust M T Y A x := by
  rw [sum_B M hab hyb]
  simp only [adjust_cond M dc hG hta htb hab hs]
  rfl

private theorem adjust_ignore {T Y A : Finset ι}
    (hta : Disjoint T A) (hya : Disjoint Y A)
    (hs : DSep G T A ∅ ∨ DSep G Y A ∅) (x : ∀ j, V j) :
    adjust M T Y A x = cond M.joint Y ∅ x := by
  simpa only [adjust, union_empty] using average M dc hG hta hya
    (disjoint_empty_right _) (disjoint_empty_right _) (disjoint_empty_right _) hs x

private theorem serial_ignore {T Y A B : Finset ι}
    (hta : Disjoint T A) (htb : Disjoint T B) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G T B ∅ ∨ DSep G B A ∅ ∨ DSep G A Y ∅) (x : ∀ j, V j) :
    serial M T Y A B x = cond M.joint Y ∅ x := by
  rcases or_assoc.mpr hs with hs | hs
  · have hd : DSep G T B ∅ ∨ DSep G A B ∅ := hs.imp_right DSep.symm
    rw [sum_B M hab hyb]
    simp only [adjust_ignore M dc hG htb hab hd]
    simpa only [union_empty] using total M hya.symm (disjoint_empty_right _) x
  · rw [sum_A M hab hta]
    have const (z : ∀ j, V j) (hz : z ∈ off B x) :
        adjust M B Y A z = cond M.joint Y ∅ x := by
      rw [adjust_ignore M dc hG hab.symm hya (.inr hs.symm)]
      exact cond_congr _ _ _ (fixed_off (by simpa using hyb.symm) hz)
    calc
      _ = ∑ z ∈ off B x, cond M.joint B T z * cond M.joint Y ∅ x :=
        sum_congr rfl fun z hz => by rw [const z hz]
      _ = _ := by rw [← Finset.sum_mul, weights_one M htb.symm, one_mul]


/- Total probability under an intervention. The assignments summed over
agree on the intervention, so they all give the same truncated law. -/
omit dc hG in
private theorem do_total_given {T A U W : Finset ι} (hta : Disjoint T A)
    (hau : Disjoint A U) (haw : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond (M.doJoint T z) A W z * cond (M.doJoint T z) U (A ∪ W) z =
      cond (M.doJoint T x) U W x := by
  unfold cond
  rw [← sum_marg_set (M.doJoint T x) (disjoint_union_right.mpr ⟨hau, haw⟩) x,
    Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  have he := M.doJoint_congr T (fixed_off hta.symm hz)
  have hn := (M.marg_doJoint_pos T (A ∪ W) z).ne'
  rw [he] at hn ⊢
  rw [marg_congr _ W (fixed_off haw hz), union_left_comm U A W, div_mul_div_comm,
    mul_comm (marg (M.doJoint T x) W x), mul_div_mul_left _ _ hn]

omit dc hG in
private theorem do_total {T A U : Finset ι} (hta : Disjoint T A) (hau : Disjoint A U)
    (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond (M.doJoint T z) A ∅ z * cond (M.doJoint T z) U A z =
      cond (M.doJoint T x) U ∅ x := by
  simpa only [union_empty] using do_total_given M hta hau (disjoint_empty_right _) x

private theorem exchange_obs {T U : Finset ι} (htu : Disjoint T U)
    (hs : DSep (under G T) T U ∅) (z : ∀ j, V j) :
    cond M.joint U T z = cond (M.doJoint T z) U ∅ z := by
  have h := dc.rule2 G hG M ∅ U T ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) htu.symm (by simp) (by simp) (by simpa using hs.symm)
  simpa only [union_empty, empty_union, Model.doJoint_empty] using h

/-- Intervene on the conditioning set W, drop t, then return to
observations. This works for an arbitrary set of targets U. -/
private theorem serial_exchange {t : ι} {W U : Finset ι}
    (htw : Disjoint {t} W) (htu : Disjoint {t} U) (hwu : Disjoint W U)
    (hs : DSep (under G W) W U ∅) (hn : t ∉ ancestors (bar G W) U)
    (z : ∀ j, V j) :
    cond M.joint U W z = cond (M.doJoint {t} z) U W z := by
  have hin := dc.rule2 G hG M {t} U W ∅ z z (fun _ _ => rfl)
    htu htw (by simp) hwu.symm (by simp) (by simp)
    (by simpa only [union_empty] using dsep_exchange (T := {t}) hs.symm)
  have hdrop := dc.rule3 G hG M W U {t} ∅ z z (fun _ _ => rfl)
    hwu htw.symm (by simp) htu.symm (by simp) (by simp)
    (by simpa using dsep_drop_after hn)
  rw [union_empty, union_comm {t} W, hdrop] at hin
  exact (exchange_obs M dc hG hwu hs z).trans hin.symm

private theorem serial_causal {t : ι} {Y A B : Finset ι}
    (hty : Disjoint {t} Y) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hy : t ∈ ancestors G Y) (hby : t ∉ ancestors (bar G B) Y)
    (hay : t ∉ ancestors (bar G A) Y)
    (hsTB : DSep (under G {t}) {t} B ∅) (hsBA : DSep (under G B) B A ∅)
    (hsAY : DSep (under G A) A Y ∅) (x : ∀ j, V j) :
    serial M {t} Y A B x = cond (M.doJoint {t} x) Y ∅ x := by
  have hba := cut_middle (disjoint_singleton_left.mp htb) hy hby hsBA
  have ha (z : ∀ j, V j) : adjust M {t} A B z = cond (M.doJoint {t} z) A ∅ z := by
    unfold adjust
    simp only [exchange_obs M dc hG htb hsTB, serial_exchange M dc hG htb hta hab.symm hsBA hba]
    exact do_total M htb hab.symm z
  rw [sum_B M hab hyb]
  simp only [ha, serial_exchange M dc hG hta hty hya.symm hsAY hay]
  exact do_total M hta hya.symm x

private theorem serial_null {t : ι} {Y A B : Finset ι}
    (hty : Disjoint {t} Y) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hn : t ∉ ancestors G Y)
    (hs : DSep G {t} B ∅ ∨ DSep G B A ∅ ∨ DSep G A Y ∅)
    (x : ∀ j, V j) :
    serial M {t} Y A B x = cond (M.doJoint {t} x) Y ∅ x := by
  rw [serial_ignore M dc hG hta htb hya hyb hab hs]
  have h := dc.rule3 G hG M ∅ Y {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hty.symm (by simp) (by simp) (by simpa using dsep_drop hn)
  simpa only [empty_union, Model.doJoint_empty] using h.symm

end Serial


section BindingProofs

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
variable (M : Model G (fun i => Fin (card i))) (dc : DoCalculusAll) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hb : Binding R t y)
include dc hG hb

private theorem serial_direct_case (hc : C_1.sets n G R) (x : ∀ j, Fin (card j)) :
    serial M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  have hty := hb.disjoint 0 1 (by decide)
  have hta := hb.disjoint 0 2 (by decide)
  have htb := hb.disjoint 0 3 (by decide)
  have hya := hb.disjoint 1 2 (by decide)
  have hyb := hb.disjoint 1 3 (by decide)
  have hab := hb.disjoint 2 3 (by decide)
  simp only [hb.treatment, hb.outcome] at hty hta htb hya hyb ⊢
  rw [M.effect_eq_cond hG]
  simp [Crit.sets, C_1, Crit.HoldsSets, Mut.graphSets, roleUnion, hb.treatment, hb.outcome] at hc
  have drop := serial_null M (dc n card) hG hty hta htb hya hyb hab
  rcases hc with ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hy, hby, hay, _, hsTB, hsBA, hsAY⟩
  · exact drop hn (.inl hs) x
  · exact drop hn (.inr (.inl hs)) x
  · exact drop hn (.inr (.inr hs)) x
  · exact serial_causal M (dc n card) hG hty hta htb hya hyb hab
      hy hby hay hsTB hsBA hsAY x

private theorem serial_via_case
    (hc : GraphCond.viaWhole W_1_1 ![[0], [1], [2]] (C_1_1.pruned D_1_1) n G R)
    (x : ∀ j, Fin (card j)) :
    serial M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  obtain ⟨hw, hp⟩ := hc
  simp [W_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hw
  rw [via_adjust M (dc n card) hG (hb.disjoint 0 2 (by decide))
    (hb.disjoint 0 3 (by decide)) (hb.disjoint 1 3 (by decide))
    (hb.disjoint 2 3 (by decide)) hw]
  let S : Fin 3 → Finset (Fin n) := fun i => R i.castSucc
  have he : regroup ![[0], [1], [2]] R = S := by
    funext i
    have hi := (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i
    rcases hi with rfl | rfl | rfl <;> simp [regroup, roleUnion, S]
  rw [he] at hp
  have hb' : Binding S t y :=
    ⟨hb.treatment, hb.outcome, fun i j hij =>
      hb.disjoint i.castSucc j.castSucc (fun e => hij (Fin.castSucc_injective _ e))⟩
  exact simpler dc hG hb' hp card M x

private theorem serial_remove_case (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_1 i).HoldsSets G (isolateRole R i v)) (x : ∀ j, Fin (card j)) :
    serial M (R 0) (R 1) (R 2) (R 3) x =
      serial M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  have hb' := binding_remove hb i v
  have hab := hb.disjoint 2 3 (by decide)
  have hab' := hb'.disjoint 2 3 (by decide)
  have hi := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases hi with rfl | rfl
  · change v ∈ R 2 at hv
    have hs : DSep G (R 3) {v} (R 2 \ {v}) ∨ DSep G (R 1) {v} (R 2 \ {v}) := by
      simp [D_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    rw [sum_A M hab (hb.disjoint 0 2 (by decide)),
      sum_A M hab' (hb'.disjoint 0 2 (by decide))]
    refine sum_congr rfl fun z _ => ?_
    rw [adjust_erase M (dc n card) hG hv hab.symm (hb.disjoint 1 2 (by decide)) hs]
    rfl
  · change v ∈ R 3 at hv
    have hs : DSep G (R 2) {v} (R 3 \ {v}) ∨ DSep G (R 0) {v} (R 3 \ {v}) := by
      simp [D_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    rw [sum_B M hab (hb.disjoint 1 3 (by decide)),
      sum_B M hab' (hb'.disjoint 1 3 (by decide))]
    refine sum_congr rfl fun z _ => ?_
    rw [adjust_erase M (dc n card) hG hv (hb.disjoint 0 3 (by decide)) hab hs.symm]
    rfl

end BindingProofs

private theorem serial_sufficient (dc : DoCalculusAll) {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hb : Binding R t y)
    (hp : H_1 n G R) (card : Fin n → ℕ)
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    serial M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  unfold H_1 at hp
  induction hp with
  | base R hc =>
    rcases hc with hc | hc
    · exact serial_direct_case M dc hG hb hc x
    · exact serial_via_case M dc hG hb hc x
  | step R i v hv hd _ ih =>
    exact (serial_remove_case M dc hG hb i v hv hd x).trans (ih (binding_remove hb i v))

section Shape03Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

/-- When the outcome ignores A given T, the inner average is constant
on all assignments of B. -/
private theorem outcome_ignores_A {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hs : DSep G Y A T) (x : ∀ j, V j) :
    twoStage M T Y A B T x = cond M.joint Y T x := by
  rw [twoStage_sum_A M hab hta]
  have hav (z : ∀ j, V j) : weighted M T Y A B z = cond M.joint Y T z := by
    unfold weighted
    rw [union_comm T A]
    exact average_between M dc hG hya hty.symm hta.symm hab (.inl hs) z
  calc
    _ = ∑ z ∈ off B x, cond M.joint B T z * cond M.joint Y T x := by
      refine sum_congr rfl fun z hz => ?_
      rw [hav, cond_congr M.joint Y T
        (fixed_off (disjoint_union_right.mpr ⟨hyb.symm, htb.symm⟩) hz)]
    _ = _ := by rw [← Finset.sum_mul, weights_one M htb.symm, one_mul]

/-- When B screens A from T, the B sum gives P(A | T). -/
private theorem screened {T Y A B : Finset ι}
    (hta : Disjoint T A) (htb : Disjoint T B) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hab : Disjoint A B) (hs : DSep G A T B)
    (x : ∀ j, V j) :
    twoStage M T Y A B T x = cond M.joint Y T x := by
  rw [twoStage_sum_B M hab hyb htb]
  simp only [adjust_cond M dc hG hta htb hab hs]
  rw [union_comm T A]
  exact total M hya.symm hta.symm x

/-- In the last two branches the B sum gives P(A). Rule 3 identifies
this with the law of A under intervention, and Rule 2 identifies the
conditional outcome law under that same intervention. -/
private theorem adjusted {T Y A B : Finset ι}
    (hty : Disjoint T Y) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hyt : DSep (under G T) Y T A) (hat : DSep (bar G T) A T ∅)
    (hs : DSep G T B ∅ ∨ DSep G A B ∅) (x : ∀ j, V j) :
    twoStage M T Y A B T x = cond (M.doJoint T x) Y ∅ x := by
  have ha (z : ∀ j, V j) : adjust M T A B z = cond (M.doJoint T z) A ∅ z := by
    rw [adjust_ignore M dc hG htb hab hs]
    have h := dc.rule3 G hG M ∅ A T ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hta.symm (by simp) (by simp) (by simpa using hat)
    simpa only [empty_union, Model.doJoint_empty] using h.symm
  have hy (z : ∀ j, V j) : cond M.joint Y (T ∪ A) z = cond (M.doJoint T z) Y A z := by
    have h := dc.rule2 G hG M ∅ Y T A z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) hty.symm hya hta (by simpa using hyt)
    simpa only [empty_union, Model.doJoint_empty] using h
  rw [twoStage_sum_B M hab hyb htb]
  simp only [ha, hy]
  exact do_total M hta hya.symm x

/-- The second removal rule for A equates the weights on v given
B and the remaining A, and given T and the remaining A. -/
private theorem weighted_erase {T Y A B : Finset ι} {v : ι}
    (hv : v ∈ A) (hta : Disjoint T A) (hya : Disjoint Y A)
    (hba : Disjoint B A) (hyt : Disjoint Y T)
    (hs : DSep G Y {v} (T ∪ (A \ {v})) ∨
      (DSep G B {v} (A \ {v}) ∧ DSep G T {v} (A \ {v})))
    (x : ∀ j, V j) :
    weighted M T Y A B x = weighted M T Y (A \ {v}) B x := by
  have eu : {v} ∪ (A \ {v}) = A := by
    rw [sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
  have drop {S : Finset ι} (hsa : Disjoint S A) (h : DSep G S {v} (A \ {v}))
      (z : ∀ j, V j) :
      cond M.joint {v} (S ∪ (A \ {v})) z = cond M.joint {v} (A \ {v}) z :=
    obs_rule1 M dc hG (disjoint_singleton_left.mpr (disjoint_right.mp hsa hv))
      disjoint_sdiff (disjoint_of_subset_right sdiff_subset hsa) h.symm z
  have e := weighted_remove M dc hG (v := v) (A := A \ {v}) (by simp)
    (by rw [eu]; exact hta) (by rw [eu]; exact hya) (by rw [eu]; exact hba) hyt
    (hs.imp_right fun h z => (drop hba h.1 z).trans (drop hta h.2 z).symm) x
  rwa [eu] at e

end Shape03Probability

/- W_2 changes only the outcome factor. During the subsequent removals
we keep that factor under intervention, even if W_2 ceases to hold. -/
section InterventionalAverage

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

private noncomputable def doAverage (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off A x, adjust M T A B z * cond (M.doJoint T z) Y A z

private noncomputable def doWeighted (T Y A B : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off A x, cond M.joint A B z * cond (M.doJoint T z) Y A z

/-- Sum over A first so a variable of A can be integrated out at fixed B. -/
private theorem doAverage_sum_A {T Y A B : Finset ι}
    (hta : Disjoint T A) (htb : Disjoint T B) (hyb : Disjoint Y B)
    (hab : Disjoint A B) (x : ∀ j, V j) :
    doAverage M T Y A B x =
      ∑ z ∈ off B x, cond M.joint B T z * doWeighted M T Y A B z := by
  unfold doAverage adjust doWeighted
  calc
    _ = ∑ w ∈ off (B ∪ A) x, cond M.joint B T w *
        (cond M.joint A B w * cond (M.doJoint T w) Y A w) := by
      rw [sum_off_union hab.symm]
      refine sum_congr rfl fun z _ => ?_
      rw [Finset.sum_mul]
      refine sum_congr rfl fun w hw => ?_
      rw [M.doJoint_congr T (fixed_off htb.symm hw),
        cond_congr _ Y A (fixed_off (disjoint_union_right.mpr ⟨hyb.symm, hab.symm⟩) hw),
        mul_assoc]
    _ = _ := by
      rw [union_comm B A, sum_off_union hab]
      refine sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine sum_congr rfl fun w hw => ?_
      rw [cond_congr M.joint B T (fixed_off (disjoint_union_right.mpr ⟨hab, hta.symm⟩) hw)]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem unchanged_marg {t : ι} {U : Finset ι}
    (htu : Disjoint {t} U) (hu : t ∉ ancestors G U) (z : ∀ j, V j) :
    marg M.joint U z = marg (M.doJoint {t} z) U z := by
  have h := dc.rule3 G hG M ∅ U {t} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) htu.symm (by simp) (by simp)
    (by simpa using dsep_drop hu)
  simp only [empty_union, cond, union_empty, marg_empty, M.sum_doJoint hG, div_one] at h
  simpa only [Model.doJoint_empty] using h.symm

/-- In the first case of D_2, Rule 1 drops B and Rule 3 preserves
both margins in the conditional weight. In the second case Rule 1
under intervention makes the outcome independent of the removed block. -/
private theorem integrate_block {t : ι} {Y A B U : Finset ι}
    (hty : Disjoint {t} Y) (hta : Disjoint {t} A) (htu : Disjoint {t} U)
    (hya : Disjoint Y A) (hyu : Disjoint Y U) (hba : Disjoint B A)
    (hbu : Disjoint B U) (hua : Disjoint U A)
    (hs : (DSep G U B A ∧ t ∉ ancestors G A ∧ t ∉ ancestors G U) ∨
      DSep (bar G {t}) U Y A) (x : ∀ j, V j) :
    ∑ z ∈ off U x, cond M.joint U (B ∪ A) z *
      cond (M.doJoint {t} z) Y (U ∪ A) z = cond (M.doJoint {t} x) Y A x := by
  rcases hs with ⟨hs, ha, hu⟩ | hs
  · have hn : t ∉ ancestors G (U ∪ A) := by
      intro h
      obtain ⟨i, hi, hp⟩ := mem_ancestors_iff.mp h
      rcases mem_union.mp hi with hi | hi
      · exact hu (mem_ancestors_iff.mpr ⟨i, hi, hp⟩)
      · exact ha (mem_ancestors_iff.mpr ⟨i, hi, hp⟩)
    have he (z : ∀ j, V j) : cond M.joint U (B ∪ A) z =
        cond (M.doJoint {t} z) U A z := by
      rw [obs_rule1 M dc hG hbu.symm hua hba hs]
      unfold cond
      rw [unchanged_marg M dc hG (disjoint_union_right.mpr ⟨htu, hta⟩) hn,
        unchanged_marg M dc hG hta ha]
    simp only [he]
    exact do_total_given M htu hyu.symm hua x
  · have hd : DSep (bar G {t}) Y U ({t} ∪ A) :=
      dsep_add_roots (fun _ => Subset.rfl) (by intro i hi; simp [bar, hi]) hs.symm
    calc
      _ = ∑ z ∈ off U x, cond M.joint U (B ∪ A) z * cond (M.doJoint {t} x) Y A x := by
        refine sum_congr rfl fun z hz => ?_
        rw [dc.rule1 G hG M {t} Y U A z z (fun _ _ => rfl)
            hty htu hta hyu hya hua hd,
          M.doJoint_congr {t} (fixed_off htu.symm hz),
          cond_congr _ Y A (fixed_off (disjoint_union_right.mpr ⟨hyu.symm, hua⟩) hz)]
      _ = _ := by
        rw [← Finset.sum_mul, weights_one M (disjoint_union_right.mpr ⟨hbu.symm, hua⟩), one_mul]

private theorem doWeighted_erase {t v : ι} {Y A B : Finset ι}
    (hv : v ∈ A) (hty : Disjoint {t} Y) (hta : Disjoint {t} A)
    (hya : Disjoint Y A) (hba : Disjoint B A)
    (hs : (DSep G {v} B (A \ {v}) ∧ t ∉ ancestors G (A \ {v}) ∧ t ∉ ancestors G {v}) ∨
      DSep (bar G {t}) {v} Y (A \ {v})) (x : ∀ j, V j) :
    doWeighted M {t} Y A B x = doWeighted M {t} Y (A \ {v}) B x := by
  let S := A \ {v}
  have eu : {v} ∪ S = A := by
    unfold S
    rw [sdiff_singleton_eq_erase, singleton_union, insert_erase hv]
  have split {D : Finset ι} (hd : Disjoint D A) : Disjoint D {v} ∧ Disjoint D S :=
    disjoint_union_right.mp (by rw [eu]; exact hd)
  obtain ⟨htv, hts⟩ := split hta
  obtain ⟨hyv, hys⟩ := split hya
  obtain ⟨hbv, hbs⟩ := split hba
  have hvs : Disjoint {v} S := disjoint_sdiff
  have hav := integrate_block M dc hG hty hts htv hys hyv hbs hbv hvs hs
  change doWeighted M {t} Y A B x = doWeighted M {t} Y S B x
  conv_lhs => rw [← eu]
  unfold doWeighted
  rw [split_off (show v ∉ S by simp [S])]
  refine sum_congr rfl fun z _ => ?_
  rw [← hav z, Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e := cond_congr M.joint S B (fixed_off (disjoint_union_right.mpr ⟨hvs, hbv.symm⟩) hw)
  rw [← e, union_comm B S, ← mul_assoc, chain, union_comm S {v}]

end InterventionalAverage

section Shape03Binding

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
variable (M : Model G (fun i => Fin (card i))) (dc : DoCalculusAll) (hG : Acyclic G)
variable {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hb : Binding R t y)
include dc hG hb

private theorem direct_case (hc : C.sets n G R) (x : ∀ j, Fin (card j)) :
    twoStage M (R 0) (R 1) (R 2) (R 3) (R 0) x = M.effect t y x := by
  have hty := hb.disjoint 0 1 (by decide)
  have hta := hb.disjoint 0 2 (by decide)
  have htb := hb.disjoint 0 3 (by decide)
  have hya := hb.disjoint 1 2 (by decide)
  have hyb := hb.disjoint 1 3 (by decide)
  have hab := hb.disjoint 2 3 (by decide)
  simp [Crit.sets, C, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
  simp only [hb.treatment, hb.outcome] at hty hta htb hya hyb hc ⊢
  rw [M.effect_eq_cond hG]
  rcases hc with ⟨hYA, hYT⟩ | ⟨hAT, hYT⟩ | ⟨hYT, hAT, hAB⟩ | ⟨hYT, hAT, hBT⟩
  · exact (outcome_ignores_A M (dc n card) hG hty hta htb hya hyb hab hYA x).trans
      (exchange_obs M (dc n card) hG hty hYT.symm x)
  · exact (screened M (dc n card) hG hta htb hya hyb hab hAT x).trans
      (exchange_obs M (dc n card) hG hty hYT.symm x)
  · exact adjusted M (dc n card) hG hty hta htb hya hyb hab hYT hAT (.inr hAB) x
  · exact adjusted M (dc n card) hG hty hta htb hya hyb hab hYT hAT (.inl hBT.symm) x

omit dc hG hb in
private theorem regroup_identity : regroup ![[0], [1], [2], [3]] R = R := by
  funext i
  have hi := (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i
  rcases hi with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

private theorem via_case
    (hc : GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] H_1 n G R)
    (x : ∀ j, Fin (card j)) :
    twoStage M (R 0) (R 1) (R 2) (R 3) (R 0) x = M.effect t y x := by
  obtain ⟨hw, hp⟩ := hc
  rw [regroup_identity] at hp
  simp [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion] at hw
  refine Eq.trans ?_ (serial_sufficient dc hG hb hp card M x)
  have drop := obs_rule1 M (dc n card) hG (hb.disjoint 1 0 (by decide))
    (hb.disjoint 1 2 (by decide)) (hb.disjoint 0 2 (by decide)) hw
  simp only [serial, twoStage, empty_union, drop]

private theorem remove_case (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) (x : ∀ j, Fin (card j)) :
    twoStage M (R 0) (R 1) (R 2) (R 3) (R 0) x =
      twoStage M (remove R i v 0) (remove R i v 1) (remove R i v 2)
        (remove R i v 3) (remove R i v 0) x := by
  have hb' := binding_remove hb i v
  have hab := hb.disjoint 2 3 (by decide)
  have hab' := hb'.disjoint 2 3 (by decide)
  have hi := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases hi with rfl | rfl
  · change v ∈ R 2 at hv
    have hs : DSep G (R 1) {v} (R 0 ∪ (R 2 \ {v})) ∨
        (DSep G (R 3) {v} (R 2 \ {v}) ∧ DSep G (R 0) {v} (R 2 \ {v})) := by
      simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    rw [twoStage_sum_A M hab (hb.disjoint 0 2 (by decide)),
      twoStage_sum_A M hab' (hb'.disjoint 0 2 (by decide))]
    refine sum_congr rfl fun z _ => ?_
    rw [weighted_erase M (dc n card) hG hv (hb.disjoint 0 2 (by decide))
      (hb.disjoint 1 2 (by decide)) hab.symm (hb.disjoint 1 0 (by decide)) hs]
    rfl
  · change v ∈ R 3 at hv
    have hs : DSep G (R 2) {v} (R 3 \ {v}) ∨ DSep G (R 0) {v} (R 3 \ {v}) := by
      simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    rw [twoStage_sum_B M hab (hb.disjoint 1 3 (by decide)) (hb.disjoint 0 3 (by decide)),
      twoStage_sum_B M hab' (hb'.disjoint 1 3 (by decide)) (hb'.disjoint 0 3 (by decide))]
    refine sum_congr rfl fun z _ => ?_
    rw [adjust_erase M (dc n card) hG hv (hb.disjoint 0 3 (by decide)) hab hs.symm]
    rfl

private theorem doAverage_remove_case (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_2 i).HoldsSets G (isolateRole R i v)) (x : ∀ j, Fin (card j)) :
    doAverage M (R 0) (R 1) (R 2) (R 3) x =
      doAverage M (remove R i v 0) (remove R i v 1) (remove R i v 2) (remove R i v 3) x := by
  have hab := hb.disjoint 2 3 (by decide)
  have hi := (show ∀ j : Fin 2, j = 0 ∨ j = 1 by decide) i
  rcases hi with rfl | rfl
  · change v ∈ R 2 at hv
    have hs : (DSep G {v} (R 3) (R 2 \ {v}) ∧
        (∀ j ∈ R 0, j ∉ ancestors G (R 2 \ {v})) ∧ (∀ j ∈ R 0, j ∉ ancestors G {v})) ∨
        DSep (bar G (R 0)) {v} (R 1) (R 2 \ {v}) := by
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    have hty := hb.disjoint 0 1 (by decide)
    have hta := hb.disjoint 0 2 (by decide)
    have htb := hb.disjoint 0 3 (by decide)
    have hyb := hb.disjoint 1 3 (by decide)
    change doAverage M (R 0) (R 1) (R 2) (R 3) x =
      doAverage M (R 0) (R 1) (R 2 \ {v}) (R 3) x
    rw [doAverage_sum_A M hta htb hyb hab,
      doAverage_sum_A M (disjoint_of_subset_right sdiff_subset hta) htb hyb
        (disjoint_of_subset_left sdiff_subset hab)]
    simp only [hb.treatment, mem_singleton, forall_eq] at hty hta hs ⊢
    refine sum_congr rfl fun z _ => ?_
    rw [doWeighted_erase M (dc n card) hG hv hty hta (hb.disjoint 1 2 (by decide)) hab.symm hs]
  · change v ∈ R 3 at hv
    have hs : DSep G (R 2) {v} (R 3 \ {v}) ∨ DSep G (R 0) {v} (R 3 \ {v}) := by
      simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hd
      exact hd
    unfold doAverage
    refine sum_congr rfl fun z _ => ?_
    rw [adjust_erase M (dc n card) hG hv (hb.disjoint 0 3 (by decide)) hab hs.symm]
    rfl

private theorem doAverage_sufficient (hp : C_2.pruned D_2 n G R) (x : ∀ j, Fin (card j)) :
    doAverage M (R 0) (R 1) (R 2) (R 3) x = M.effect t y x := by
  change Crit.Pruned C_2 D_2 G R at hp
  induction hp with
  | base R hc =>
    -- Every member of A is its own ancestor, so C_2 forces A to be empty.
    simp [C_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hc
    have ha : R 2 = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
      hc j hj (mem_ancestors_iff.mpr ⟨j, hj, .refl⟩)
    have he (z : ∀ j, Fin (card j)) : cond M.joint ∅ (R 3) z = 1 := by
      rw [cond, empty_union, div_self (marg_ne M _ _)]
    simp only [doAverage, ha, off_empty, sum_singleton, adjust, he, mul_one,
      weights_one M (hb.disjoint 3 0 (by decide)), one_mul]
    rw [hb.treatment, hb.outcome, M.effect_eq_cond hG]
  | step R i v hv hd _ ih =>
    exact (doAverage_remove_case M dc hG hb i v hv hd x).trans (ih (binding_remove hb i v))

private theorem via_intervention
    (hc : GraphCond.viaWhole W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2) n G R)
    (x : ∀ j, Fin (card j)) :
    twoStage M (R 0) (R 1) (R 2) (R 3) (R 0) x = M.effect t y x := by
  obtain ⟨hw, hp⟩ := hc
  rw [regroup_identity] at hp
  simp [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion] at hw
  refine Eq.trans ?_ (doAverage_sufficient M dc hG hb hp x)
  rw [twoStage_sum_B M (hb.disjoint 2 3 (by decide))
    (hb.disjoint 1 3 (by decide)) (hb.disjoint 0 3 (by decide))]
  unfold doAverage
  refine sum_congr rfl fun z _ => ?_
  have h := (dc n card).rule2 G hG M ∅ (R 1) (R 0) (R 2) z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (hb.disjoint 1 0 (by decide))
    (hb.disjoint 1 2 (by decide)) (hb.disjoint 0 2 (by decide)) (by simpa using hw.symm)
  simp only [empty_union, Model.doJoint_empty] at h
  rw [h]

end Shape03Binding

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hb hp card M x
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion]
  change twoStage M (R 0) (R 1) (R 2) (R 3) (R 0) x = M.effect t y x
  unfold H at hp
  induction hp with
  | base R hc =>
    rcases hc with hc | hc | hc
    · exact direct_case M dc hG hb hc x
    · exact via_case M dc hG hb hc x
    · exact via_intervention M dc hG hb hc x
  | step R i v hv hd _ ih =>
    exact (remove_case M dc hG hb i v hv hd x).trans (ih (binding_remove hb i v))

end IdTheory.Discovered.Shape03

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape03.F IdTheory.Discovered.Shape03.H :=
  IdTheory.Discovered.Shape03.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape03.F IdTheory.Discovered.Shape03.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape03.sufficient

#print axioms IdTheory.Discovered.Shape03.sufficient
