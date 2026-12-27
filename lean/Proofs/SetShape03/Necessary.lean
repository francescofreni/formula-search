import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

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
open SetTools
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A B z * (cond P B {t} z * cond P {y} (insert t A) z)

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


private def dropB (G : Graph (Fin n)) (t _y v : Fin n) (A B : Finset (Fin n)) :=
  DSep G A {v} B ∨ DSep G {t} {v} B

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {y} {v} (insert t A) ∨ DSep G B {v} A ∧ DSep G {t} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have h := eliminatePair M (A := A) (D := B) (Y := {y}) (E := insert t A)
    (c := v) (by simp [ha,hb]) (by simp [ha,ht,hy])
  simp only [condEq M.joint (show v ∉ B ∪ {t} by simp [ht,hb]) z,
    insert_comm t v,mul_left_comm (cond M.joint _ B _) (cond M.joint B {t} z),← mul_sum]
  refine congrArg (cond M.joint B {t} z * ·) (h ?_ z)
  rcases hd with hd|⟨hb',ht'⟩
  · left; intro w; rw [← singleton_union,markov hG M hd]
  · right; intro w; rw [union_comm,markov hG M hb'.symm,← singleton_union,markov hG M ht'.symm]

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : dropB G t y v A B) (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  unfold score
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have h := eliminatePair M (A := B) (D := {t}) (Y := A) (E := B)
    (c := v) (by simp [ht,hb]) (by simp [ha,hb])
  simp only [condEq M.joint (show v ∉ {y} ∪ insert t A by simp [ht,hy,ha]) z,
    ← mul_assoc]
  simp only [mul_comm (cond M.joint A _ _),← sum_mul]
  refine congrArg (· * cond M.joint {y} (insert t A) z) (h ?_ z)
  rcases hd with hd|hd
  · left; intro w; rw [← singleton_union,markov hG M hd]
  · right; intro w; rw [union_comm,markov hG M hd.symm]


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
    DSep G {y} {v} (insert t (R 2 \ {v})) ∨ DSep G (R 3) {v} (R 2 \ {v}) ∧ DSep G {t} {v} (R 2 \ {v}) := by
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
    dropB G t y v (R 2) (R 3 \ {v}) := by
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
  simp [D,dropB, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

-- Every alternative for either role gives equality for every
-- model, even when the set left after deleting the variable is empty.
private theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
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

private def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G {y} {v} (insert t (A \ {v})) ∧ ¬ (DSep G B {v} (A \ {v}) ∧ DSep G {t} {v} (A \ {v}))) ∧
  (∀ v ∈ B, ¬ dropB G t y v A (B \ {v}))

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

private theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → H n G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    H n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩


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

end Sets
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

private theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

private theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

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
    (ha : t ∉ A) (tb : t ∉ B) (hab : Disjoint A B) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) z, cond P A B w * cond P B {t} w = 1 := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) : cond P ∅ B w = 1 := by
      simp only [cond, empty_union]
      exact div_self (marg_pos (fun v => (hp v).le) _ (hp w)).ne'
    simp only [he, one_mul, empty_union]
    clear he hab
    induction B using Finset.induction_on with
    | empty => simp [off_empty, cond, (marg_pos (fun v => (hp v).le) {t} (hp z)).ne']
    | @insert v B hv ih =>
      have hvt : v ≠ t := by rintro rfl; exact tb (mem_insert_self _ _)
      rw [sum_off_insert hv]
      simp only [sum_cond_added P B {t} hv (by simp [hvt])]
      exact ih (fun h => tb (mem_insert_of_mem h))
  | @insert v A hv ih =>
    rw [disjoint_insert_left] at hab
    have hvt : v ≠ t := by rintro rfl; exact ha (mem_insert_self _ _)
    rw [insert_union, sum_off_insert (by simp [hv,hab.1])]
    simp only [const_cond P hab.1 (show v ∉ ({t} : Finset _) by simp [hvt]), ← sum_mul,
      sum_cond_added P A B hv hab.1]
    exact ih (fun h => ha (mem_insert_of_mem h)) hab.2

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

variable {a : Fin n} {H : Finset (Fin n)}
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


private theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (tb : t ∉ B) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A B z *
      (cond (wide M).joint B {t} z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A B z *
      (cond M.joint B {t} z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ B) / r B) * (r (B ∪ {t}) / r {t}) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A B z *
        (cond (wide M).joint B {t} z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A B z *
        (cond M.joint B {t} z * g z) := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [wc,wc]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,weight_sum _ (joint_pos _) ha tb hab] at one
  rw [expand,← one,one_mul]

private theorem wvalid (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2)) z / marg M.joint (insert t (R 2)) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
        (cond M.joint (R 3) {t} z *
          (marg M.joint (insert y (insert t (R 2))) (Function.update z y v) /
            marg M.joint (insert t (R 2)) z))) =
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
      rw [cm (R 2) _ (by simp [ya,yb]),cm (R 3) _ (by simp [yb,Ne.symm ty])]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (insert t (R 2)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi (by simp [ya,Ne.symm ty])) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g (by simp [ya,Ne.symm ty]) z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem transfer3 (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n)) (ht : t ∈ H) (hd : D = {t})
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2)) z /
        marg M.joint (insert t (R 2)) z))) =
      0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2)) z
  let goal := (0:ℝ)
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2)) z = (1-s)^H.card * q z := by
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
    rw [show goal = 0 from rfl,mul_zero]
    apply sum_eq_zero
    intro J hJ
    have ne : J ≠ H := by
      rintro rfl
      exact (mem_sdiff.mp (mem_powerset.mp hJ ht)).2 (by simp [hd])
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
  let d := b
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ {t}) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) {t} z * marg (P s) (insert t a) z)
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
        (cond (P s) b {t} z * (q z / marg (P s) (insert t a) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv N g x
      subst D; rw [he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b {t} z * (_ / marg (P s) (insert t a) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

structure Group3 (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

private noncomputable def flag3 (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

private theorem flag3_prod (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, flag3 N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold flag3
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

private theorem flag3_all (N : Group3 G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, flag3 N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [flag3_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

private theorem no_loop8 (hG : Acyclic G) (N : Group3 G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

private theorem flag3_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Group3 G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)
    (S : Finset (Fin n)) (ne : S ≠ N.H)
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, flag3 N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [flag3,ni]),mul_zero]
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
    have yy : (y,y) ≠ (i,j) := fun h => no_loop8 hG N y (h.symm ▸ e)
    rw [flag3_prod _ _ _ sub,flag3_prod N K S sub w, hP i ia it, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt y)
    intro w
    have r := reverse_prop w y y
    rw [flag3_prod _ _ _ sub,flag3_prod N K S sub w, hP y hy yt, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => no_loop8 hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

private theorem flag3_local (N : Group3 G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    flag3 N K i w = flag3 N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold flag3
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

private theorem flag3_bound (N : Group3 G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ flag3 N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |flag3 N K i w| ≤ 1 from ?_)).1
  unfold flag3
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

private theorem flag3_norm (hG : Acyclic G) (N : Group3 G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * flag3 N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [flag3,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [flag3,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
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
  change _ = -(_ * flag3 N K i z)
  simp only [flag3,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => no_loop8 hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => no_loop8 hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

theorem network3 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 2)) t y) (ht : t ∈ N.H)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ insert t (R 2) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2)) z /
        marg M.joint (insert t (R 2)) z))) =
      0 := by
  classical
  obtain ⟨_,ta,_,ya,_,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := {t}
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i hi it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun e => hi (mem_insert.mpr (.inl (mem_singleton.mp e)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := transfer3 hr hv (wide M) g z N.H L ll (flag3_norm hG N M K norm)
    (fun i w v => flag3_bound N bound i _) D ht rfl zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2)) u / marg (wide M).joint (insert t (R 2)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2)) (core ∘ u) / marg M.joint (insert t (R 2)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 2)) v /
    marg M.joint (insert t (R 2)) v),zx] at e
  exact e

private noncomputable def adjusted (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t : Fin n) (x : Vec n m) :=
  ∑ z ∈ off B x, cond M.joint A B z * cond M.joint B {t} z

private noncomputable def left3 (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A B z * (cond P.M.joint B {t} z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t A) z / marg P.M.joint (insert t A) z))

private theorem pair3 (P Q : Test G) (H : Finset (Fin n)) :
    left3 H A B t (pairTest P Q) = left3 H A B t P * left3 H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A B z * (cond U.M.joint B {t} z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t A) z / marg U.M.joint (insert t A) z))
  have e (U : Test G) : left3 H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold left3 marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (insert t A) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (insert t A) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (insert t A) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (insert t A) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Silent (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → left3 H A B t P = 0


theorem hasSilent (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 2)) t y) (ht : t ∈ N.H) :
    ∃ a ∈ N.H ∩ R 2, Silent G N.H (R 2) (R 3) t a := by
  by_contra! hn
  let P : Test G := ⟨2,Binary.fair G,fun _ => 0,
    fun i w => if i = t then -bitSign (w t) else 1, by
      intro i z w h
      by_cases e : i = t
      · subst i; simp [h _ (mem_insert_self _ _)]
      simp [e],by intro i z; unfold bitSign; split_ifs <;> norm_num⟩
  have pc : Center P t := by
    intro z
    simp only [P,Binary.fair,ite_true,Function.update_self]
    norm_num [Fin.sum_univ_two,bitSign]
  let L := left3 (G := G) N.H (R 2) (R 3) t
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 2) :
      ∃ Q : Test G, L Q ≠ 0 ∧ (∀ a ∈ S, Center Q a) ∧ Center Q t := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨P,?_,by simp,pc⟩
      have eq : L P = 1 := by
        have h (z : Fin n → Fin 2) (hz : z ∈ off (R 2 ∪ R 3) P.x) :
            marg (fun w => P.M.joint w * ∏ i ∈ N.H, P.K i w) (insert t (R 2)) z =
              marg P.M.joint (insert t (R 2)) z := by
          apply sum_congr rfl
          intro w hw
          simp only [off, mem_filter] at hw hz
          have wt : w t = 0 := (hw.2 t (mem_insert_self _ _)).trans
            (hz.2 t (by simp [(apart hr).2.1,(apart hr).2.2.1]))
          simp [P,wt,bitSign]
        apply Eq.trans _ (weight_sum _ (joint_pos P.M) (apart hr).2.1 (apart hr).2.2.1 (apart hr).2.2.2.2.2 P.x)
        refine sum_congr rfl fun z hz => ?_
        rw [h _ hz,div_self (positive_margin _ _ _).ne',mul_one]
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ,ct⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_,pair_center U Q _ (.inr ct)⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq,qt⟩ := work _ Subset.rfl
  apply nq
  apply network3 hG hr hv N ht Q.M Q.x Q.K Q.loc Q.bd
  intro i hi ha
  rcases mem_insert.mp ha with rfl|ha
  · exact qt
  · exact cq i (mem_inter.mpr ⟨hi,ha⟩)
private theorem silent_leaf (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (hab : Disjoint A B)
    (ah : a ∈ H) (mu : Silent G H A B t a) :
    ∀ i ∈ H, a ∉ G i := by
  classical
  intro i hi e
  obtain ⟨r,h⟩ := hG
  have ne : i ≠ a := (ne_of_apply_ne r (ne_of_lt (h i a e))).symm
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun _ _ _ => 1/2
    local_ := by intros; rfl
    pos := by intros; norm_num
    norm := by intros; norm_num
  }
  let K (j : Fin n) (w : Vec n 2) : ℝ :=
    if j ∈ ({a,i} : Finset (Fin n)) then if w a = 0 then 1 else -1 else 1
  have loc (j z w) (hj : ∀ k ∈ insert j (G j), z k = w k) : K j z = K j w := by
    by_cases hh : j ∈ ({a,i} : Finset (Fin n))
    · have ha : a ∈ insert j (G j) := by
        simp only [mem_insert,mem_singleton] at hh
        rcases hh with rfl|rfl
        · simp
        exact mem_insert_of_mem e
      simp only [K,hj _ ha]
    simp only [K,ite_eq_right hh]
  let P : Test G := ⟨2,M,fun _ => 0,K,loc,by intros; unfold K; split_ifs <;> norm_num⟩
  have cen : Center P a := by
    intro z
    change (∑ v : Fin 2, (1/2 : ℝ) * K a (Function.update z a v)) = 0
    norm_num [Fin.sum_univ_two,K]
  have val (w) : ∏ j ∈ H, K j w = 1 := by
    rw [← mul_prod_erase H _ ah, ← mul_prod_erase (H.erase a) _ (mem_erase.mpr ⟨ne,hi⟩)]
    have p : ∏ j ∈ (H.erase a).erase i, K j w = 1 := by
      apply prod_eq_one
      intro j hj
      simp only [mem_erase] at hj
      simp [K,hj.1,hj.2.1]
    rw [p]; simp [K]; split <;> norm_num
  have div (z : Vec n 2) : marg M.joint (insert t A) z / marg M.joint (insert t A) z = 1 :=
    div_self (positive_margin M (insert t A) z).ne'
  have h0 := mu P cen
  simp only [left3,P,val,mul_one,div,weight_sum _ (joint_pos M) ht tb hab] at h0
  exact one_ne_zero h0

private noncomputable def ratio3 (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t a : Fin n) (x : Vec n m) :=
  adjusted M A B t x * (marg (M.doJoint {a} x) (insert t A) x / marg M.joint (insert t A) x)

private theorem evalRatio3 (ha : a ∈ A) (ab : Disjoint A B) (_at : t ∉ A) (tb : t ∉ B)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (hu : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A B z * (cond M.joint B {t} z *
      (marg (fun w => if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0)
        (insert t A) z / marg M.joint (insert t A) z))) = ratio3 M A B t a u := by
  classical
  let g (w : Vec n m) := if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0
  have eq : marg g (insert t A) u = marg (M.doJoint {a} u) (insert t A) u := by
    simp only [marg_eq_agree]
    apply sum_congr rfl
    intro w hw
    have ww := mem_agree.mp hw
    have hwa : ∀ i ∈ ({a} : Finset (Fin n)), w i = u i := by simpa using ww _ (mem_insert_of_mem ha)
    rw [Model.doJoint,ite_eq_left hwa, show g w = M.joint w / M.cpt a w (w a) from ite_eq_left (fun j h => ww j (mem_insert_of_mem h))]
    rw [Model.joint, ← prod_sdiff (subset_univ ({a} : Finset (Fin n))), prod_singleton,
      mul_div_cancel_right₀ _ (M.pos _ _ _).ne']
  unfold ratio3 adjusted
  rw [sum_mul]
  symm
  have sub : off B u ⊆ off (A ∪ B) x := by
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz ⊢
    exact fun i hi => (hz i hi.2).trans (hu i hi.1)
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz
    have ze : ∀ i ∈ insert t A, z i = u i := fun i hi => hz i (disjoint_left.mp (disjoint_insert_left.mpr ⟨tb,ab⟩) hi)
    rw [mul_assoc, marg_congr M.joint (insert t A) ze, marg_congr g (insert t A) ze,eq]
  · intro z hz nz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz nz
    have e : marg g (insert t A) z = 0 := by
      rw [marg_eq_agree]
      apply sum_eq_zero
      intro w hw
      apply ite_eq_right
      intro h
      apply nz
      intro i hi
      by_cases hia : i ∈ A
      · exact (mem_agree.mp hw i (mem_insert_of_mem hia)).symm.trans (h i hia)
      exact (hz i ⟨hia,hi⟩).trans (hu i hia).symm
    change _ * (_ * (marg g (insert t A) z / _)) = _
    rw [e,zero_div,mul_zero,mul_zero]


-- The remaining constraint contains neither Y nor the outcome component.
private def Stable3 (G : Graph (Fin n)) (A B : Finset (Fin n)) (t a : Fin n) : Prop :=
  ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (x u : Vec n m),
    (∀ i, i ≠ a → u i = x i) → ratio3 M A B t a x = ratio3 M A B t a u

private theorem silent_stable (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A) (mu : Silent G H A B t a) : Stable3 G A B t a := by
  classical
  intro m M x u hx
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
        exact ⟨fun g j hj n e => (h j e).symm.trans (g _ hj n e),
          fun g j hj n e => (h j e).trans (g _ hj n e)⟩
      simp only [L,hh]
    by_cases ei : i = a
    · subst i
      simp only [K,e,r,δ,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,e,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have h : |r w / C| ≤ 1 := by
      rw [abs_div,abs_of_pos cp,div_le_one cp]
      exact le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _) (mem_univ w))
    unfold K L
    split_ifs <;> simp [h]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have eq (v) : M.cpt a z v * K a (Function.update z a v) =
        (L a z / C) * ((if v = x a then 1 else 0) - (if v = u a then 1 else 0)) := by
      have el : L a (Function.update z a v) = L a z := by
        unfold L
        congr 1
        apply propext
        apply forall_congr'; intro j
        apply forall_congr'; intro _
        apply forall_congr'; intro ne
        rw [Function.update_of_ne ne]
      have em : M.cpt a (Function.update z a v) = M.cpt a z := by
        apply M.local_
        obtain ⟨rank,hh⟩ := hG
        exact fun j hj => Function.update_of_ne (ne_of_apply_ne rank (ne_of_lt (hh _ _ hj))) _ _
      simp only [K,el,r,δ,ite_true,Function.update_self,em]
      rw [mul_left_comm,← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
      ring
    simp only [eq,← mul_sum,sum_sub_distrib]
    simp
  let f (z w : Vec n m) := if ∀ j ∈ A, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ A, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ A, w j = z j) ↔ w a = z a := by
        refine ⟨fun hh => hh _ ha,fun he j hj => ?_⟩
        by_cases ne : j = a
        · exact ne.symm ▸ he
        exact (h j hj ne).trans (hz j ne).symm
      rw [px,one_mul,mul_left_comm,mul_div_cancel₀ _ cp.ne']
      simp only [f,p x (fun _ _ => rfl),p u hx,r,δ]
      split_ifs <;> ring
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hj'⟩ := not_imp.mp hj
    obtain ⟨ne,no⟩ := not_imp.mp hj'
    obtain ⟨c,hc,e⟩ := cover j hj
    have l : L c w = 0 := ite_eq_right fun h => no (h j hj ne e)
    have fx : f x w = 0 := ite_eq_right fun h => no (h j hj)
    have fu : f u w = 0 := ite_eq_right fun h => no ((h j hj).trans (hx j ne))
    rw [prod_eq_zero hc l,fx,fu]; ring
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) (insert t A) z =
      marg (f x) (insert t A) z - marg (f u) (insert t A) z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]
  apply sub_eq_zero.mp
  rw [← evalRatio3 ha ab ht tb M x x (fun _ _ => rfl),
    ← evalRatio3 ha ab ht tb M x u (fun i hi => hx i (fun e => hi (e.symm ▸ ha))),
    ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  unfold left3
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C, mul_left_comm C, ← mul_div_assoc C, mm]
  unfold f
  ring


private theorem anti3 (s : Stable3 G A B t a) {J : Graph (Fin n)} (h : J.Sub G) :
    Stable3 J A B t a :=
  fun m M => s m (M.lift h)
private theorem fullTransfer (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n)) (ht : Disjoint H D)
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2)) z /
        marg M.joint (insert t (R 2)) z))) =
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2)) z
  let goal := ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2)) z = (1-s)^H.card * q z := by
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
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,mul_sum]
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
  let d := b
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ {t}) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) {t} z * marg (P s) (insert t a) z)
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
        (cond (P s) b {t} z * (q z / marg (P s) (insert t a) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b {t} z * (_ / marg (P s) (insert t a) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

theorem fullIdentity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 2)) t y) (ht : t ∉ N.H)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ insert t (R 2) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2)) z /
        marg M.joint (insert t (R 2)) z))) =
      ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨_,ta,_,ya,_,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := {t}
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya,Ne.symm (apart hr).1]) N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i hi it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun e => hi (mem_insert.mpr (.inl (mem_singleton.mp e)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := fullTransfer hr hv (wide M) g z N.H L ll (flag3_norm hG N M K norm)
    (fun i w v => flag3_bound N bound i _) D (disjoint_singleton_right.mpr ht) (fun _ => rfl) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 2)) u / marg (wide M).joint (insert t (R 2)) u =
        marg (fun w => M.joint w * k w) (insert t (R 2)) (core ∘ u) / marg M.joint (insert t (R 2)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 2)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 2)) v /
    marg M.joint (insert t (R 2)) v),zx] at e
  exact e

private theorem fullTensor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 2)) t y) (ht : t ∉ N.H)
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Silent G N.H (R 2) (R 3) t a)
    (P : Test G) :
    left3 N.H (R 2) (R 3) t P =
      rhsV N.H {t} P := by
  let L := left3 (G := G) N.H (R 2) (R 3) t
  let J := rhsV (G := G) N.H {t}
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 2) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 2)) x / marg P.M.joint (insert t (R 2)) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,left3,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ R 2, Center U a) : L U = J U :=
    fullIdentity hG hr hv N ht U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,(mem_insert.mp ha).resolve_left (fun h => ht (h ▸ hi))⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair3,pair_rhs,← eq] at e
  exact mul_right_cancel₀ nq e


end Obstacles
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

private theorem jointChain (A Y W : Finset ι) (z : ∀ j, V j) :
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
  simp only [jointChain]
  exact sum_cond_set M hAY hAW x

private theorem weights_one {A W : Finset ι} (hAW : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, cond M.joint A W z = 1 := by
  simpa [cond, div_self (marg_ne M W x)] using
    sum_cond_set M (disjoint_empty_right A) hAW x

end Probability
private theorem memOff3 {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {x z : ∀ i, V i} {S : Finset ι} (h : z ∈ off S x) : ∀ i ∉ S, z i = x i := (mem_filter.mp h).2
section Alternatives
variable {n m : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y a : Fin n} {A B H : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private def Pass (G : Graph (Fin n)) (t y : Fin n) (B : Finset (Fin n)) :=
  ∀ m (M : Model G (fun _ => Fin m)) (x : Vec n m),
    (∑ z ∈ off B x, cond M.joint B {t} z * cond M.joint {y} B z) = M.effect t y x

private theorem passOfTensor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 2)) t y) (ht : t ∉ N.H)
    (cover : ∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c))
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Silent G N.H (R 2) (R 3) t a)
    (ha : a ∈ R 2) : Pass G t a (R 3) := by
  classical
  intro k M x
  obtain ⟨_,ta,_,_,_,ab⟩ := apart hr
  obtain ⟨c,hc,ac⟩ := cover a ha
  let δ (w : Vec n k) : ℝ := if w a = x a then 1 else 0
  let K (i : Fin n) (w : Vec n k) : ℝ := if i = c then δ w else 1
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    by_cases h : i = c
    · subst i; simp [K,δ,he a ac]
    simp [K,h]
  let P : Test G := ⟨k,M,x,K,loc,by intros; unfold K δ; split_ifs <;> simp⟩
  have val (w) : ∏ i ∈ N.H, K i w = δ w := by simp [K,prod_ite_eq',hc]
  have e := fullTensor hG hr hv N ht hn P
  have rhs : rhsV N.H {t} P = M.effect t a x := by
    simp only [rhsV,P,val,Model.effect,δ,marg,sum_filter,mem_singleton,forall_eq,mul_ite,mul_one,mul_zero]
  rw [rhs] at e
  have one (z : Vec n k) :
      marg (fun w => M.joint w * δ w) (insert t (R 2)) z / marg M.joint (insert t (R 2)) z = δ z := by
    apply (div_eq_iff (massPos M _ _)).mpr
    rw [mul_comm,marg_eq_agree,marg_eq_agree,sum_mul]
    exact sum_congr rfl fun w hw => by
      simp only [δ,(mem_agree.mp hw) a (mem_insert_of_mem ha)]
  rw [← e]
  simp only [P,left3,val,one]
  rw [union_comm (R 2) (R 3),splitSum ab.symm]
  apply sum_congr rfl
  intro z hz
  have eq (w : Vec n k) (hw : w ∈ off (R 2) z) :
      cond M.joint (R 3) {t} w = cond M.joint (R 3) {t} z :=
    cond_congr _ _ _ fun i hi => (memOff3 hw) i
      (disjoint_right.mp (disjoint_union_right.mpr ⟨ab,disjoint_singleton_right.mpr ta⟩) hi)
  have az := (memOff3 hz) a (disjoint_left.mp ab ha)
  have mulEq : ∀ w ∈ off (R 2) z, cond M.joint (R 2) (R 3) w *
        (cond M.joint (R 3) {t} w * δ w) =
        cond M.joint (R 3) {t} z * (cond M.joint (R 2) (R 3) w * δ w)
        := fun w hw => by rw [eq w hw,mul_left_comm]
  rw [sum_congr rfl mulEq]
  rw [← mul_sum]
  congr 1
  have step (S : Finset (Fin n)) (as' : a ∈ S) (ds : Disjoint S (R 3)) :
      (∑ w ∈ off S z, cond M.joint S (R 3) w * δ w) = cond M.joint {a} (R 3) z := by
    induction S using Finset.induction_on with
    | empty => simp at as'
    | @insert v S h ih =>
      obtain ⟨vb,sb⟩ := disjoint_insert_left.mp ds
      rw [sum_off_insert h]
      rcases mem_insert.mp as' with rfl|hh
      · have u (w : Vec n k) :
            (∑ i, cond M.joint (insert a S) (R 3) (Function.update w a i) *
              δ (Function.update w a i)) =
            cond M.joint (insert a S) (R 3) (Function.update w a (x a)) := by simp [δ]
        apply Eq.trans (sum_congr rfl fun _ _ => u _)
        have ee (w : Vec n k) (hw : w ∈ off S z) : Function.update w a (x a) = w := by
          rw [← az,← (memOff3 hw) a h,Function.update_eq_self]
        apply Eq.trans (sum_congr rfl (g := fun w => cond M.joint (insert a S) (R 3) w)
          fun w hw => by rw [ee w hw])
        rw [← singleton_union,union_comm]
        exact sum_cond_set M (disjoint_singleton_right.mpr h) sb z
      have ne := ne_of_mem_of_not_mem hh h
      have u (w : Vec n k) (i : Fin k) : δ (Function.update w v i) = δ w :=
        by simp [δ,Function.update_of_ne ne]
      simp only [u,← sum_mul,sumCond M (show v ∉ S ∪ R 3 by simp [h,vb])]
      exact ih hh sb
  exact (step _ ha ab).symm

-- Noisy binary copying in a subgraph, with one-point spaces on U.
private theorem enough_mass (n : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k : ℕ, k ≤ n → (15 / 16 : ℝ) < q ^ k := by
  let e : ℝ := 1 / (16 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hd : 0 < 16 * ((n : ℝ) + 1) := by linarith
  have he : 0 < e := one_div_pos.mpr hd
  have heHalf : e ≤ 1 / 2 := by
    dsimp [e]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨1 - e, by linarith, by linarith, ?_⟩
  intro k hk
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hke : (k : ℝ) * e < 1 / 16 := by
    dsimp [e]
    rw [mul_one_div, div_lt_iff₀ hd]
    linarith
  have hpow : ∀ j : ℕ, 1 - (j : ℝ) * e ≤ (1 - e) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have heq := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - e by linarith)
      have hnonneg : 0 ≤ (j : ℝ) * e * e :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he.le) he.le
      nlinarith only [heq, hnonneg]
  linarith [hpow k]

private theorem binary_copy (G : Graph (Fin n)) (a : Fin n) :
    ∃ (M : Model G (fun _ => Fin 2)) (x : Fin 2 → Vec n 2),
      (∀ i, Reach G a i → x 0 i ≠ x 1 i) ∧
      ∀ b, (15 / 16 : ℝ) < M.doJoint {a} (x b) (x b) := by
  classical
  let U := fun i => Reach G a i
  have step (i : Fin n) (hi : U i ∧ i ≠ a) : ∃ p ∈ G i, U p := by
    rcases hi.1.cases_tail with h | ⟨p, hp, he⟩
    · exact (hi.2 h).elim
    exact ⟨p, he, hp⟩
  let x (b : Fin 2) (i : Fin n) := if U i then b else 0
  let prediction (i : Fin n) (z : Vec n 2) :=
    if hi : U i ∧ i ≠ a then z (step i hi).choose else 0
  obtain ⟨q,hq,hq1,hlarge⟩ := enough_mass n
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun i z v => (if v = prediction i z then q else 0) + (1-q)/2
    local_ := by
      intro i z w e
      have h : prediction i z = prediction i w := by
        unfold prediction
        split
        next hi => exact e _ (step _ hi).choose_spec.1
        · rfl
      rw [h]
    pos := by intros; split <;> linarith
    norm := by
      intros
      rw [sum_add_distrib]
      simp
      ring
  }
  refine ⟨M,x,fun i hi => by simp [x,show U i from hi],?_⟩
  intro b
  apply (hlarge (univ \ {a} : Finset (Fin n)).card
    (by simpa using card_le_univ (univ \ {a} : Finset (Fin n)))).trans_le
  rw [Model.doJoint,ite_eq_left (fun _ _ => rfl),← prod_const]
  refine prod_le_prod₀ (fun _ _ => hq.le) fun i hi => ?_
  have ne : i ≠ a := by simpa using hi
  have e : prediction i (x b) = x b i := by
    by_cases h : U i
    · simp [prediction,x,h,ne,(step i ⟨h,ne⟩).choose_spec.2]
    simp [prediction,x,h]
  simp only [M,e,ite_true]
  linarith

private theorem marginal_lt_of_outside {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hout : ¬ ∀ i ∈ S, w i = z i) {c : ℝ} (hc : c < f w) :
    marg f S z < 1 - c := by
  classical
  let D := univ.filter (fun v : ∀ i, Fin (card i) => ∀ i ∈ S, v i = z i)
  have hd : (∑ v ∈ D, f v) = marg f S z := by
    unfold D marg
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    simp only [Finset.mem_filter]
  rw [← hd]
  have hw : w ∉ D := by simpa [D] using hout
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert w D)) (fun v _ _ => hf v)
  rw [Finset.sum_insert hw, hn] at hsum
  linarith

private theorem cond_large_of_two_points {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S D : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hz : (15 / 32 : ℝ) < f z) (hw : (15 / 32 : ℝ) < f w)
    (hout : ¬ ∀ i ∈ D, w i = z i) :
    (3 / 4 : ℝ) < cond f S D z := by
  classical
  have hD := marginal_lt_of_outside f hf hn D z w hout hw
  have hp := marg_pos hf D (show 0 < f z by linarith)
  have hSD : f z ≤ marg f (S ∪ D) z := by
    unfold marg
    exact Finset.single_le_sum (fun v _ => hf v) (by simp)
  rw [cond, lt_div_iff₀ hp]
  linarith

private theorem sep_by_ancestors
    (neg : ∀ i ∈ A, ¬ Reach G i t)
    (closed : ∀ c ∈ ancestors G (A ∪ Z), ¬ Reach G c t →
      ∀ i ∈ G c, ¬ Reach G i t) : DSep G {t} A Z := by
  refine sep_coloring (fun i => Reach G i t) ?_ neg ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact .refl
  intro c hc i hi _ j hj _
  by_cases h : Reach G c t
  · have all (k) (hk : k ∈ insert c (G c)) : Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact h.head hk
    exact iff_of_true (all _ hi) (all _ hj)
  · have ca : c ∈ ancestors G (A ∪ Z) := by
      rw [union_assoc] at hc
      obtain ⟨u,hu,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_union.mp hu with hu | hu
      · obtain rfl := mem_singleton.mp hu
        exact (h p).elim
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,p⟩
    have none (k) (hk : k ∈ insert c (G c)) : ¬ Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact closed c ca h k hk
    exact iff_of_false (none _ hi) (none _ hj)

-- The common-ancestor argument for marginal separation in Shape14,
-- with a set as the second endpoint.
private theorem marginal_sep (h : ∀ i, Reach G i t → i ∉ ancestors G A) :
    DSep G {t} A ∅ := by
  apply sep_by_ancestors
  · exact fun i hi p => h i p (seed_mem_ancestors _ _ hi)
  rw [union_empty]
  exact fun c hc _ i hi p => h i p (ancestors_parent_closed _ _ hc hi)

private theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim
private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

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


private theorem adjusted_null (hG : Acyclic G) (ab : Disjoint A B)
    (d : DSep G B {t} ∅) (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M A B t x = marg M.joint A x := by
  have a (z) : cond M.joint B {t} z = marg M.joint B z := by
    simpa only [union_empty,cond,marg_empty,← M.doJoint_empty z,M.sum_doJoint hG,div_one]
      using markov hG M d z
  rw [adjusted,← sumMargSet M.joint ab.symm x]
  exact sum_congr rfl fun z _ => by rw [a,cond,div_mul_cancel₀ _ (massPos M _ _),union_comm]
private theorem sink3 (hG : Acyclic G) (ht : t ∉ A) (ab : Disjoint A B)
    (_ha : a ∈ A) (tb : t ∉ B) (hs : Stable3 G A B t a) {j : Fin n} (hj : j ∈ A)
    (p : Reach (under G {t}) a j) : a = j := by
  classical
  let J := bar (under G {t}) {t}
  have sub : J.Sub G := by
    intro i
    unfold J bar
    split
    · exact empty_subset _
    exact sub_under G _ _
  have ac : Acyclic J := by
    obtain ⟨r,h⟩ := hG
    exact ⟨r,fun i k hk => h _ _ (sub _ hk)⟩
  have jt : ∀ i, t ∉ J i := by
    intro i
    by_cases e : i = t <;> simp [J,bar,under,e]
  have sep : DSep J A {t} B := by
    refine sep_coloring (fun i => i ≠ t) (fun i hi => ne_of_mem_of_not_mem hi ht)
      (fun i hi => not_not.mpr (mem_singleton.mp hi)) ?_
    intro c _ i hi _ j hj _
    have iff (k) (hk : k ∈ insert c (J c)) : k = t ↔ c = t := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      exact iff_of_false (fun he => jt c (he ▸ e)) (fun he => by simp [J,bar,he] at e)
    exact not_congr ((iff i hi).trans (iff j hj).symm)
  have path : Reach J a j := by
    have lift {v : Fin n} (q : Reach (under G {t}) a v) (ne : v ≠ t) : Reach J a v := by
      induction q with
      | refl => exact .refl
      | @tail u v _ e ih =>
        have nt : u ≠ t := by simpa using (mem_sdiff.mp e).2
        exact (ih nt).tail (by simpa [J,bar,ne] using e)
    exact lift p (ne_of_mem_of_not_mem hj ht)
  by_contra ne
  obtain ⟨M,x,d,h⟩ := binary_copy J a
  let u := Function.update (x 0) a (x 1 a)
  have eq := anti3 hs sub 2 M (x 0) u (fun _ h => Function.update_of_ne h _ _)
  have rep (w) : ratio3 M A B t a w = marg (M.doJoint {a} w) A w := by
    have split (W : Model J (fun _ => Fin 2)) (z) :
        marg W.joint (insert t A) z = marg W.joint A z * W.cpt t z (z t) := by
      have rel := sepIsolated jt (by simp [J,bar]) ht
      have m := markov ac W rel z
      rw [cond,cond,union_empty,union_empty,union_comm,singleton_union,marg_empty,
        ← W.doJoint_empty z,W.sum_doJoint ac,div_one,W.doJoint_empty,div_eq_iff (positive_margin _ _ _).ne'] at m
      rw [m]
      congr 1
      have hh : ∀ i ∈ ({t} : Finset (Fin n)), J i ⊆ {t} := by
        intro i h; rw [mem_singleton.mp h]; simp [J,bar]
      unfold Model.joint
      rw [ancestral ac W.cpt W.local_ W.norm hh _ Subset.rfl]
      simp [off_empty]
    have d := split M w
    have e : marg (M.doJoint {a} w) (insert t A) w = marg (M.doJoint {a} w) A w * M.cpt t w (w t) := by
      let L (i : Fin n) (z : Fin n → Fin 2) (v : Fin 2) :=
        if i = a then (if v = w a then (1:ℝ) else 0) else M.cpt i z v
      have hl (i z z') (h : ∀ j ∈ J i, z j = z' j) : L i z = L i z' := by
        funext v; simp [L,M.local_ i z z' h]
      have hn (i z) : ∑ v, L i z v = 1 := by by_cases ne : i = a <;> simp [L,ne,M.norm]
      have h : M.doJoint {a} w = fun z => ∏ i, L i z (z i) := by
        funext z
        rw [Model.doJoint,← erase_eq,← mul_prod_erase _ _ (mem_univ a)]
        have he : ∏ i ∈ univ.erase a, L i z (z i) = ∏ i ∈ univ.erase a, M.cpt i z (z i) :=
          prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
        simp only [he,L,ite_eq_left rfl,mem_singleton,forall_eq]
        split_ifs <;> simp
      rw [h]
      let U := ancestors J A
      have cu (i) (hi : i ∈ U) : J i ⊆ U := paClosed _ _ hi
      have nt : t ∉ U := by
        intro b
        obtain ⟨i,hi,q⟩ := anc_iff_reaches.mp b
        exact ht ((reach_from_sink jt q).symm ▸ hi)
      have ct (i) (hi : i ∈ insert t U) : J i ⊆ insert t U := by
        rcases mem_insert.mp hi with rfl|hi
        · simp [J,bar]
        exact (cu i hi).trans (subset_insert _ _)
      rw [ancestral ac L hl hn ct _ (insert_subset_insert _ (ancSelf _ _)),ancestral ac L hl hn cu _ (ancSelf _ _)]
      have ee : insert t U \ insert t A = U \ A := by ext j; by_cases je : j = t <;> simp [je,nt]
      rw [ee,sum_mul]
      apply sum_congr rfl; intro z hz0; rw [prod_insert nt, show L t z (z t) = M.cpt t w (w t) by
        have hz : z t = w t := by simp only [off,mem_filter] at hz0; exact hz0.2 t (by simp [nt])
        simp [L, Ne.symm (ne_of_mem_of_not_mem _ha ht),hz,M.local_ t z w (by simp [J,bar])],mul_comm]
      -- simp [prod_insert nt,L,Ne.symm (ne_of_mem_of_not_mem _ha ht),mul_comm]
    rw [ratio3,adjusted_null ac ab (sepIsolated jt (by simp [J,bar]) tb),d,e,mul_div_mul_right _ _ (M.pos _ _ _).ne',mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  rw [rep,rep,M.doJoint_congr {a} (x0 := u) (x0' := x 1) (by simp [u])] at eq
  have low : (15/16 : ℝ) < marg (M.doJoint {a} (x 0)) A (x 0) := by
    refine (h 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {a} (x 1)) (M.sum_doJoint ac _ _)
    A u (x 1) (fun g => d j path ((g _ hj).trans (Function.update_of_ne (Ne.symm ne) _ _)).symm) (h 1)
  linarith



-- High-weight entries have weight 1 and other entries have weight e.
-- The two assignments give at least eL mass to (A,t) and (A,y).
-- Every assignment contributing to either denominator or to the
-- interventional outcome needs a low-weight entry. Thus validity
-- would imply (eL)^2 ≤ (Ne)^3.
private abbrev State (n : ℕ) := Fin n → Fin 3

private theorem rare_obstruction (hr : t ≠ y ∧ t ∉ B ∧ y ∉ B)
    (hv : Pass G t y B)
    (good : Fin n → State n → Fin 3 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₁ w₂ : State n)
    (hA : ∀ i ∈ B, w₂ i = w₁ i)
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ B, x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/3 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 3) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 0)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 3 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 3) := {
    cpt := fun i x v => f i x v / d i x
    local_ := by
      intro i x x' h
      simp only [d, f, hlocal i x x' h]
    pos := fun i x v => div_pos (fp i x v) (dp i x)
    norm := by
      intro i x
      rw [← sum_div]
      exact div_self (dp i x).ne'
  }
  have hi (i x) : M.cpt i x (x i) ≤ 1 :=
    (div_le_one (dp i x)).mpr ((fle _ _ _).trans (dlo i x))
  have low (i x) (h : good i x (x i)) : 1 / 3 ≤ M.cpt i x (x i) := by
    change _ ≤ f i x _ / d i x
    rw [show f i x (x i) = 1 from ite_eq_left h]
    exact one_div_le_one_div_of_le (dp _ _) (dhi _ _)
  have upper (x : State n) (S : Finset (Fin n)) (h : ¬ ∀ i ∈ S, good i x (x i)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e := by
    obtain ⟨i, hin⟩ := not_forall.mp h
    obtain ⟨hiS,hbad⟩ := not_imp.mp hin
    rw [← mul_prod_erase _ _ hiS]
    apply le_trans (mul_le_of_le_one_right (M.pos i x _).le
      (prod_le_one₀ (fun j _ => (M.pos j x _).le) (fun j _ => hi j x)))
    change f i x _ / d i x ≤ e
    rw [show f i x (x i) = e from ite_eq_right hbad]
    exact div_le_self ep.le (dlo i x)
  have lower (x : State n) (k : Fin n) (h : ∀ i, i ≠ k → good i x (x i)) :
      e * L ≤ M.joint x := by
    have eq : L = ∏ _i : Fin n, (1/3 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨hty,_,hya⟩ := hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ B) := hz i (ne_of_mem_of_not_mem h hya)
  have zT (i) (h : i ∈ ({t} : Finset (Fin n))) : z i = w₁ i := by
    obtain rfl := mem_singleton.mp h
    exact ht
  have u₁ : marg M.joint {t} z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (fun i hi => (hw i hi).trans (zT _ hi)) (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (B) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₂ w
      (fun i hi => (hw i hi).trans (zA _ hi)) (fun i => h i (mem_univ _))
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w ((hh t (by simp)).trans ht)
        ((hw y (by simp)).trans hy) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)
  have l₁ : e * L ≤ marg M.joint (B ∪ {t}) z := by
    apply (lower w₁ p h₁).trans
    apply lm
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (fun h => (zT i h).symm)
  have l₂ : e * L ≤ marg M.joint ({y} ∪ B) z := by
    apply (lower w₂ q h₂).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain rfl := mem_singleton.mp h
      exact hy.symm
    · exact (hA i h).trans (zA i h).symm
  have hval := hv 3 M z
  have one : cond M.joint (B) {t} z * cond M.joint {y} (B) z ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
    exact single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (nn _ _ w)) (by simp [off])
  rw [cond,cond,div_mul_div_comm,
    div_le_iff₀ (mul_pos (positive_margin M _ _) (positive_margin M _ _))] at one
  have lo := mul_le_mul l₁ l₂ (mul_pos ep hl).le (positive_margin M _ _).le
  have up' := mul_le_mul_of_nonneg_left (mul_le_mul u₁ u₂
    (positive_margin M _ _).le (mul_pos hn ep).le) (mul_pos hn ep).le
  have bad := lo.trans (one.trans up')
  have hh := mul_lt_mul_of_pos_right small (mul_pos ep ep)
  linarith only [hh,bad]

private theorem reach_cut_last {Z : Finset (Fin n)} {u v : Fin n}
    (p : Reach G u v) : Reach (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,hui⟩)

private def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

private theorem out_bridge (hr : t ≠ y ∧ t ∉ B ∧ y ∉ B) (ht : t ∈ ancestors G (B))
    (hf : ¬ DSep G {y} {t} (B)) :
    ∃ u, u ∉ B ∧ Reach (under G (B)) u y ∧
      ∀ P, P t → ClosedOn G (B) P → P u := by
  classical
  let A := B
  let L := ancestors G A
  let W (i : Fin n) := ∀ P, P t → ClosedOn G A P → P i
  let H (i : Fin n) := i ∈ L ∧ W i
  by_contra hn
  have hy : ∀ i, i ∉ A → Reach (under G A) i y → ¬ H i :=
    fun i h p hi => hn ⟨i,h,p,hi.2⟩
  have hj (c : Fin n) (hc : c ∈ ancestors G ({t} ∪ {y} ∪ A)) :
      c ∈ L ∨ Reach (under G A) c y := by
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    simp only [mem_union, mem_singleton] at hv
    rcases hv with (rfl|rfl)|hv
    · left
      obtain ⟨a,ha,pa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,p.trans pa⟩
    · exact (reach_cut_last p).symm
    · exact Or.inl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,p⟩)
  apply hf
  apply DSep.symm
  refine sep_coloring H ?_ ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht, fun _ h _ => h⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact hy _ (hr).2.2 .refl
  · intro c hc i hi ia j hji ja
    rcases hj c hc with h | h
    · have hs : insert c (G c) ⊆ L :=
        insert_subset h (fun _ he => ancestors_parent_closed G _ h he)
      exact ⟨fun h' => ⟨hs hji, fun P hP hh => (hh c h i hi ia j hji ja).mp (h'.2 P hP hh)⟩,
        fun h' => ⟨hs hi, fun P hP hh => (hh c h i hi ia j hji ja).mpr (h'.2 P hP hh)⟩⟩
    · have neg (i) (hi : i ∈ insert c (G c)) (ha : i ∉ A) : ¬ H i := by
        apply hy i ha
        rcases mem_insert.mp hi with rfl | hi
        · exact h
        · exact h.head (mem_sdiff.mpr ⟨hi,ha⟩)
      exact iff_of_false (neg _ hi ia) (neg _ hji ja)

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- Conditioning on A forces a choice of 2 versus a different value to
-- agree across each ancestral family outside A. ClosedOn records this
-- propagation, including propagation between parents of a collider in A.
private theorem no_color_bridge (hr : t ≠ y ∧ t ∉ B ∧ y ∉ B)
    (hv : Pass G t y B)
    {p u : Fin n} (hp : p ∈ ancestors (under G (B)) {t})
    (hs : p ∈ ancestors G (B))
    (huy : Reach (under G (B)) u y)
    (hu : ∀ P, P p → ClosedOn G (B) P → P u) : False := by
  classical
  obtain ⟨_,htA,hyA⟩ := id hr
  let A := B
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ A then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 3) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 3) :=
    v = 0 ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₂ (i) : w₂ i = (if i ∈ A then 1 else 2) := rfl
  have aux : ∀ i ∈ ancestors (under G A) {t}, i ∉ A := by
    apply back_prop
    · simpa using htA
    exact fun _ _ _ hj => (mem_sdiff.mp hj).2
  have pa : p ∉ A := aux p hp
  have noT (x : State n) (h : good p x (x p)) : x p ≠ 1 := by
    rcases h with h | h | h
    · rw [h]
      decide
    · exact (h.1 rfl).elim
    · rw [h.2.1,h₂,ite_eq_right pa]
      decide
  have noU (x : State n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ u ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h
    · exact (by rw [hh] at h; contradiction)
    · have e : (2 : Fin 3) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hr hv good _ (fun _ _ => Or.inl rfl) w₁ w₂
    (fun _ h => ite_eq_left h) p u
    (fun _ h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · intro x h hx
    apply noT x (hx p)
    have hs' : ∀ i ∈ ancestors (under G A) {t}, i ∉ A ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨htA,h _ (mem_singleton_self _)⟩
      intro i hi j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      refine ⟨hn,?_⟩
      rcases hx i with hd | h1 | h2
      · rw [hi.2] at hd
        contradiction
      · exact h1.2.2 _ hj
      · have e := hi.2.symm.trans h2.2.1
        simp [w₂,hi.1] at e
    exact (hs' p hp).2
  · intro x h hx
    have nonzero : ∀ i ∈ ancestors G A, x i = 1 ∨ x i = 2 := by
      refine back_prop _ _ _ (fun i hi => Or.inl (h i hi)) ?_
      intro i hi j hj
      rcases hx i with hd | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    have xt : x p = 2 := (nonzero p hs).resolve_left (noT _ (hx p))
    have xp : ClosedOn G A (fun i => x i = 2) := by
      intro c hc i hi ia j hj ja
      change x i = 2 ↔ x j = 2
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h1|h2
      · rcases nonzero c hc with he|he <;> rw [hd] at he <;> contradiction
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂,ite_eq_right ia,ite_eq_right ja]
    exact (noU x u (hx u) (hu _ xt xp)).1 rfl
  · intro x hxt hxy hx
    have ht' : x t = 1 := hxt
    have step : ∀ i ∈ ancestors (under G A) {y}, i ∉ A ∧ x i = 2 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨hyA,hxy.trans (ite_eq_right hyA)⟩
      intro i hi j hj
      have hit : i ≠ t := by
        rintro rfl
        have e := ht'.symm.trans hi.2
        contradiction
      have hp := (noU x i (hx i hit) hi.2).2.2 j (mem_sdiff.mp hj).1
      exact ⟨(mem_sdiff.mp hj).2,hp.trans (ite_eq_right (mem_sdiff.mp hj).2)⟩
    have xu := (step u ((mem_ancestors_singleton_iff _ _ _).mpr huy)).2
    have hut : u ≠ t := by
      rintro rfl
      rw [ht'] at xu
      contradiction
    exact (noU x u (hx u hut) xu).1 rfl
  · intro i x x' h
    funext v
    have e (w : State n) : fits i x w v = fits i x' w v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]

-- At a sink a in A, a connection given the rest of A has to use a
-- parent of a. Follow its moral component to a directed path to v.
private theorem sink_contact {a v : Fin n} (ha : a ∈ A) (hv : v ∉ A)
    (sink : ∀ c ∈ ancestors G (insert v A), a ∉ G c)
    (h : ¬ DSep G {v} {a} (A \ {a})) :
    ∃ u, u ∉ A ∧ u ∈ ancestors G A ∧ Reach (under G A) u v ∧
      ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P u := by
  classical
  let W (i : Fin n) := ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P i
  let P (i : Fin n) := i = a ∨ (i ∈ ancestors G A ∧ W i)
  by_contra hn
  have neg (i) (ia : i ∉ A) (p : Reach (under G A) i v) : ¬ P i := by
    rintro (rfl|⟨hi,hw⟩)
    · exact ia ha
    exact hn ⟨i,ia,hi,p,hw⟩
  have hu : {a} ∪ {v} ∪ (A \ {a}) = insert v A := by
    rw [union_comm {a},union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase ha]
  apply h
  apply DSep.symm
  refine sep_coloring P (fun _ hi => Or.inl (mem_singleton.mp hi)) ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact neg _ hv .refl
  rw [hu]
  intro c hc i hi ia j hj ja
  by_cases ce : c = a
  · subst c
    have yes (i) (hi : i ∈ insert a (G a)) (ia : i ∉ A \ {a}) : P i := by
      by_cases e : i = a
      · exact Or.inl e
      have hia : i ∉ A := fun hh => ia (mem_sdiff.mpr ⟨hh,by simp [e]⟩)
      have he := (mem_insert.mp hi).resolve_left e
      exact Or.inr ⟨ancestors_parent_closed G _ (seed_mem_ancestors _ _ ha) he,
        fun _ _ hp => hp i he hia⟩
    exact iff_of_true (yes _ hi ia) (yes _ hj ja)
  have ne (i) (hi : i ∈ insert c (G c)) (ia : i ∉ A \ {a}) : i ≠ a ∧ i ∉ A := by
    have e : i ≠ a := by
      rintro rfl
      exact (mem_insert.mp hi).elim (Ne.symm ce) (sink _ hc)
    exact ⟨e, fun h => ia (mem_sdiff.mpr ⟨h,by simp [e]⟩)⟩
  obtain ⟨ei,ni⟩ := ne _ hi ia
  obtain ⟨ej,nj⟩ := ne _ hj ja
  by_cases hl : c ∈ ancestors G A
  · have hs : insert c (G c) ⊆ ancestors G A :=
      insert_subset hl (fun _ he => ancestors_parent_closed G _ hl he)
    simp only [P,ei,ej,hs hi,hs hj,true_and,false_or]
    exact ⟨fun ii Q hq q => (hq c hl i hi ni j hj nj).mp (ii Q hq q),
      fun jj Q hq q => (hq c hl i hi ni j hj nj).mpr (jj Q hq q)⟩
  · have hp : Reach (under G A) c v := by
      obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_insert.mp hz with rfl | hz
      · exact (reach_cut_last p).resolve_right hl
      · exact (hl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨z,hz,p⟩)).elim
    have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ¬ P k := by
      apply neg k nk
      rcases mem_insert.mp hk with rfl | hk
      · exact hp
      · exact hp.head (mem_sdiff.mpr ⟨hk,nk⟩)
    exact iff_of_false (no _ hi ni) (no _ hj nj)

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


private theorem sepOne (hg : Acyclic G) {X Y Z : Finset (Fin n)}
    (h : ∀ i ∈ X, ∀ j ∈ Y, DSep G {i} {j} Z) : DSep G X Y Z := by
  apply Binary.complete hg
  intro i hi j hj M
  have e := markov hg M (h _ hi _ hj) (Binary.nil _)
  rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos M _ _),singleton_union,singleton_union,
    singleton_union] at e
  exact sub_eq_zero.mpr e

private theorem pass_active (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hv : ∀ i ∈ A, Pass G t i B) (ht : t ∈ ancestors G B) : DSep G A {t} B := by
  apply sepOne hg
  intro i hi j hj
  obtain rfl := mem_singleton.mp hj
  have hr := And.intro (ne_of_mem_of_not_mem hi ta).symm (And.intro tb (disjoint_left.mp ab hi))
  by_contra hf
  obtain ⟨u,_,huy,hu⟩ := out_bridge hr ht hf
  exact no_color_bridge hr (hv i hi) (seed_mem_ancestors _ _ (mem_singleton_self _)) ht huy hu

private theorem pass_anti (h : Pass G t y B) {J : Graph (Fin n)} (s : J.Sub G) :
    Pass J t y B := fun m M => h m (M.lift s)

private theorem noForward (hg : Acyclic G) (ty : t ≠ y) (hv : Pass G t y B)
    (ht : t ∉ ancestors G B) : ¬ Reach G t y := by
  intro p
  let J := bar G {t}
  have s : J.Sub G := by intro i; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  have d : DSep J B {t} ∅ := by
    apply DSep.symm
    apply marginal_sep
    intro i pi ib
    have eq := root_source (G := J) (by simp [J,bar]) pi
    subst i
    obtain ⟨b,hb,r⟩ := anc_iff_reaches.mp ib
    exact ht (anc_iff_reaches.mpr ⟨b,hb,reaches_sub s r⟩)
  have ac := acyclic_subgraph hg s
  obtain ⟨M,x,diff,high⟩ := binary_copy J t
  let z := Function.update (x 0) y (x 1 y)
  have hzy : z y = x 1 y := Function.update_self _ _ _
  have hzt : z t = x 0 t := Function.update_of_ne ty _ _
  have eq (w) : M.effect t y w = marg M.joint {y} w := by
    rw [← pass_anti hv s _ M w]
    have yb : y ∉ B := fun hy => ht (anc_iff_reaches.mpr ⟨y,hy,p⟩)
    rw [← adjusted_null ac (disjoint_singleton_left.mpr yb) d M w]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have low := marginal_lt_of_outside _ (M.doJoint_nonneg {t} (x 0)) (M.sum_doJoint ac _ _)
    {y} z (x 0) (fun h => diff y (bar_reaches_from hg p) ((h _ (mem_singleton_self _)).trans hzy)) (high 0)
  rw [← M.doJoint_congr {t} (x0 := z) (by simpa using hzt : ∀ i ∈ ({t} : Finset _), z i = x 0 i)] at low
  have up : (15/16 : ℝ) < M.effect t y (x 1) := by
    refine (high 1).trans_le ?_
    rw [Model.effect,marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  change M.effect t y z < _ at low
  rw [eq,marg_congr M.joint {y} (by simpa using hzy : ∀ i ∈ ({y} : Finset _), z i = x 1 i),← eq] at low
  linarith

private theorem fair_copy (G : Graph (Fin n)) (a : Fin n) :
    ∃ (M : Model G (fun _ => Fin 2)) (x : Fin 2 → Vec n 2),
      (∀ i, Reach G a i → x 0 i ≠ x 1 i) ∧
      ∀ b, (15 / 32 : ℝ) < M.joint (x b) := by
  classical
  let U := fun i => Reach G a i
  have step (i : Fin n) (hi : U i ∧ i ≠ a) : ∃ p ∈ G i, U p := by
    rcases hi.1.cases_tail with h | ⟨p, hp, he⟩
    · exact (hi.2 h).elim
    exact ⟨p, he, hp⟩
  let x (b : Fin 2) (i : Fin n) := if U i then b else 0
  let prediction (i : Fin n) (z : Vec n 2) :=
    if hi : U i ∧ i ≠ a then z (step i hi).choose else 0
  obtain ⟨q,hq,hq1,hlarge⟩ := enough_mass n
  let M : Model G (fun _ => Fin 2) := {
    cpt := fun i z v => if i = a then 1/2 else (if v = prediction i z then q else 0) + (1-q)/2
    local_ := by
      intro i z w e
      have h : prediction i z = prediction i w := by
        unfold prediction
        split
        next hi => exact e _ (step _ hi).choose_spec.1
        · rfl
      rw [h]
    pos := by intros; split_ifs <;> linarith
    norm := by
      intro i z
      by_cases h : i = a
      · norm_num [h]
      simp only [ite_eq_right h]
      rw [sum_add_distrib]
      simp
      ring
  }
  refine ⟨M,x,fun i hi => by simp [x,show U i from hi],?_⟩
  intro b
  have hi : M.cpt a (x b) (x b a) = 1 / 2 := by simp [M]
  rw [Model.joint,← mul_prod_erase _ _ (mem_univ a),hi,erase_eq]
  rw [show (15 / 32 : ℝ) = 1 / 2 * (15/16) by norm_num]
  apply mul_lt_mul_of_pos_left _ (by norm_num)
  apply (hlarge (univ \ {a} : Finset (Fin n)).card
    (by simpa using card_le_univ (univ \ {a} : Finset (Fin n)))).trans_le
  rw [← prod_const]
  refine prod_le_prod₀ (fun _ _ => hq.le) fun i hi => ?_
  have ne : i ≠ a := by simpa using hi
  have e : prediction i (x b) = x b i := by
    by_cases h : U i
    · simp [prediction,x,h,ne,(step i ⟨h,ne⟩).choose_spec.2]
    simp [prediction,x,h]
  simp only [M,ite_eq_right ne,e,ite_true]
  linarith

-- After cutting the arrows out of t, no single source may feed all
-- three of t, y and a member of A.
private theorem no_common_source (hG : Acyclic G) (hr : t ≠ y ∧ t ∉ B ∧ y ∉ B)
    (hv : Pass G t y B) (s : Fin n) :
    let H := under G {t}
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (B) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  obtain ⟨hty,_,_⟩ := hr
  let A := B
  let H := under G {t}
  obtain ⟨a, haA, hpa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ha
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have htH (j : Fin n) : t ∉ H j := fun h => (mem_sdiff.mp h).2 (by simp)
  obtain ⟨M,x,diff,obs⟩ := fair_copy H s
  have hdt : x 0 t ≠ x 1 t :=
    diff t ((mem_ancestors_singleton_iff _ _ _).mp ht)
  have hda : x 0 a ≠ x 1 a :=
    diff a hpa
  have hdy : x 0 y ≠ x 1 y :=
    diff y ((mem_ancestors_singleton_iff _ _ _).mp hy)
  have hf (w : Vec n 2) : 0 ≤ M.joint w :=
    Finset.prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0), M.sum_doJoint hH]
  have hA : (3 / 4 : ℝ) < cond M.joint A {t} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (obs 1) (obs 0) (fun h => hdt (h t (by simp)))
  have hY : (3 / 4 : ℝ) < cond M.joint {y} A (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (obs 1) (obs 0) (fun h => hda (h a haA))
  have hformula : (9 / 16 : ℝ) < ∑ z ∈ off A (x 1), cond M.joint A {t} z * cond M.joint {y} A z := by
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint A {t} w * cond M.joint {y} A w) ?_ ?_)
    · have h := mul_lt_mul hA hY.le (by norm_num) (by linarith : 0 ≤ cond M.joint A {t} (x 1))
      linarith
    · intro w _
      have hnonneg (S D : Finset (Fin n)) : 0 ≤ cond M.joint S D w := by
        unfold cond
        exact div_nonneg (Finset.sum_nonneg fun v _ => hf v)
          (Finset.sum_nonneg fun v _ => hf v)
      exact mul_nonneg (hnonneg _ _) (hnonneg _ _)
    · simp [off]
  let z := Function.update (x 0) t (x 1 t)
  have hproduct : M.doJoint {t} (x 1) z =
      ∏ i ∈ univ \ {t}, M.cpt i (x 0) (x 0 i) := by
    unfold Model.doJoint
    rw [ite_eq_left (by simp [z])]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hit : i ≠ t := by simpa using hi
    have hlocal : M.cpt i z = M.cpt i (x 0) := by
      apply M.local_
      intro j hj
      apply Function.update_of_ne
      intro e
      subst j
      exact htH i hj
    rw [hlocal]
    exact congrArg (M.cpt i (x 0)) (Function.update_of_ne hit _ _)
  have hmass : (15 / 32 : ℝ) < M.doJoint {t} (x 1) z := by
    apply (obs 0).trans_le
    have hjoint : M.joint (x 0) = M.cpt t (x 0) (x 0 t) * M.doJoint {t} (x 1) z := by
      unfold Model.joint
      rw [hproduct, ← Finset.erase_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ t)).symm
    have hle : M.cpt t (x 0) (x 0 t) ≤ 1 := by
      rw [← M.norm t (x 0)]
      exact Finset.single_le_sum (fun v _ => (M.pos t (x 0) v).le) (Finset.mem_univ _)
    rw [hjoint]
    exact mul_le_of_le_one_left (M.doJoint_nonneg _ _ _) hle
  have heffect : M.effect t y (x 1) < 1 - (15 / 32 : ℝ) := by
    exact marginal_lt_of_outside (M.doJoint {t} (x 1)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} (x 1) z
      (fun h => hdy ((Function.update_of_ne hty.symm _ _).symm.trans (h y (by simp)))) hmass
  have hvalid := pass_anti hv hsub 2 M (x 1)
  change _ = M.effect t y (x 1) at hvalid
  linarith



private theorem pass_upstream (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hv : ∀ i ∈ A, Pass G t i B) (ht : t ∉ ancestors G B)
    (red : ∀ v ∈ B, ¬ dropB G t y v A (B \ {v})) : B = ∅ := by
  classical
  have hr (a) (ha : a ∈ A) : t ≠ a ∧ t ∉ B ∧ a ∉ B :=
    ⟨(ne_of_mem_of_not_mem ha ta).symm,tb,disjoint_left.mp ab ha⟩
  have no (i) (it' : Reach G i t) (ib : i ∈ ancestors G B) (a) (ha : a ∈ A) (ia : Reach G i a) :
      False := by
    obtain ⟨rank,le⟩ := hg
    apply no_common_source ⟨rank,le⟩ (hr a ha) (hv _ ha) i
    refine ⟨(mem_ancestors_singleton_iff _ _ _).mpr ?_,?_,
      (mem_ancestors_singleton_iff _ _ _).mpr ?_⟩
    · exact reach_under_of_rank le _ it' (fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
    · obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ib
      refine (mem_ancestors_iff_reaches _ _ _).mpr ⟨b,hb,reach_under_of_no_through _ p ?_⟩
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨b,hb,q⟩)
    · apply reach_under_of_no_through _ ia
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact noForward ⟨rank,le⟩ (hr a ha).1 (hv _ ha) ht q
  have paths (b) (hb : b ∈ B) : Reach G b t ∨ ∃ a ∈ A, Reach G b a := by
    obtain ⟨r,le⟩ := hg
    let K := B.filter fun i => ¬ (Reach G i t ∨ ∃ a ∈ A, Reach G i a)
    by_contra hn
    obtain ⟨v,hk,hm⟩ := K.exists_max_image r ⟨b,mem_filter.mpr ⟨hb,hn⟩⟩
    obtain ⟨hv',hno⟩ := mem_filter.mp hk
    have sink (w) (he : w = t ∨ w ∈ A) : ∀ c ∈ ancestors G (insert w B), v ∉ G c := by
      intro c hc e
      obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      have q : Reach G v z := p.head e
      rcases mem_insert.mp hz with rfl|hz
      · apply hno
        rcases he with rfl|h
        · exact Or.inl q
        · exact Or.inr ⟨_,h,q⟩
      apply (not_lt_of_ge (hm z _)) ((le c v e).trans_le (reach_rank le p))
      refine mem_filter.mpr ⟨hz,fun h => hno ?_⟩
      rcases h with h|⟨j,hj,f⟩
      · exact Or.inl (q.trans h)
      exact Or.inr ⟨j,hj,q.trans f⟩
    obtain ⟨p,_,ph,pt,pc⟩ := sink_contact hv' tb (sink t (Or.inl rfl))
      (fun e => red v hv' (.inr e))
    apply red _ hv'
    left
    apply sepOne ⟨r,le⟩
    intro i hi j hj
    obtain rfl := mem_singleton.mp hj
    by_contra hn
    obtain ⟨u,_,_,uy,uc⟩ := sink_contact hv' (disjoint_left.mp ab hi) (sink i (Or.inr hi)) hn
    apply no_color_bridge (hr _ hi) (hv _ hi) ((mem_ancestors_singleton_iff _ _ _).mpr pt) ph uy
    intro P hp hc
    apply uc P hc
    intro k hk ka
    by_contra hn
    apply pc (fun j => ¬ P j) (fun c h i hi ni j hj nj => not_congr (hc c h i hi ni j hj nj)) _ hp
    exact fun j hj ja hh => hn ((hc _ (seed_mem_ancestors _ _ hv') j
      (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)
  have toA (v) (hv' : v ∈ B) : ∃ a ∈ A, Reach G v a := by
    by_contra hn
    apply red _ hv'
    left

    apply DSep.symm
    let Q (i) := ∃ a ∈ A, Reach G i a
    apply sep_coloring (fun i => ¬ Q i) (by simpa [Q] using hn)
      (fun i hi h => h ⟨i,hi,.refl⟩)
    rw [union_comm {v},union_assoc,← insert_eq,← erase_eq,insert_erase hv']
    intro c hc i hi _ j hj _
    have e (k) (hk : k ∈ insert c (G c)) : Q k ↔ Q c := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      constructor
      · rintro ⟨a,ha,ka⟩
        obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
        rcases mem_union.mp hb with hb|hb
        · exact ⟨b,hb,p⟩
        rcases paths b hb with q|⟨l,hl,q⟩
        · exact (no k ((p.trans q).head e) (anc_iff_reaches.mpr ⟨_,hb,p.head e⟩) a ha ka).elim
        exact ⟨l,hl,p.trans q⟩
      rintro ⟨a,ha,r⟩
      exact ⟨a,ha,r.head e⟩
    exact not_congr ((e i hi).trans (e j hj).symm)
  have d : DSep G {t} B ∅ := by
    apply marginal_sep
    intro i it ib
    obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ib
    obtain ⟨a,ha,q⟩ := toA _ hb
    exact no _ it ib a ha (p.trans q)
  exact eq_empty_iff_forall_notMem.mpr fun b hb => red b hb (.inr (by
    simpa only [erase_eq,union_empty] using sepMove d hb))
theorem anyGroup    (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3)) :
    ∃ N : Group3 G (insert t (R 2)) t y,
      (∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      (∀ c ∈ N.H, ∀ i ∈ G c, i ∉ insert t (R 2) → i ∈ N.H) ∧
      (t ∉ N.H → DSep (under G {t}) {y} {t} (R 2)) := by
  classical
  let A := insert t (R 2)
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (seed_mem_ancestors _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (ancestors_parent_closed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]

  obtain ⟨ty,ta,_,ya,_,_⟩ := apart hr
  have yA : y ∉ A := by simp [A,Ne.symm ty,ya]
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := (mem_ancestors_iff_reaches _ _ _).mpr ⟨d,hd,r⟩
    exact ⟨j,(em i j).mpr ⟨(edge uj e ni).mp hi,ni,e⟩⟩
  have conn (S : Finset (Fin n)) (ss : S ⊆ H) (sy : y ∈ S)
      (he : ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) : S = H := by
    refine Subset.antisymm ss ?_
    intro v hv
    apply (mem _).mp hv (fun i => i ∈ S) sy
    intro c hc j e nj
    by_cases h : c ∈ H
    · exact he (j,c) ((em _ _).mpr ⟨h,nj,e⟩)
    exact iff_of_false (fun h' => h ((edge hc e nj).mp (ss h'))) fun h' => h (ss h')
  let N : Group3 G A t y := {
    H := H, E := E, start := ym, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }

  have cover (a) (ha : a ∈ A) (bad : ¬ DSep G {y} {a} (A \ {a})) :
      ∃ c ∈ N.H, a ∈ insert c (G c) := by
    by_contra hn
    apply bad
    have hu : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
      rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
    apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ym,yA⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 ha
    rw [hu]
    intro c hc i hi ni j hj nj
    have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {a}) :
        (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
      have ne (h : c ∈ H) : k ∉ A := by
        intro m
        have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
        exact hn ⟨c,h,e ▸ hk⟩
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
      exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
    exact (prop i hi ni).trans (prop j hj nj).symm
  refine ⟨N,?_,fun c hc i e ni => (edge (sub hc) e ni).mpr hc,?_⟩
  · intro a ha
    have ne := ne_of_mem_of_not_mem ha ta
    apply cover _ (mem_insert_of_mem ha)

    rw [show A \ {a} = insert t (R 2 \ {a}) by ext; simp [A]; grind]
    exact (red.1 _ ha).1
  intro nt
  apply sep_coloring (fun i => i ∈ H) (by simpa using ym) (by simpa using nt)
  rw [union_assoc, singleton_union, singleton_union]
  intro c hc i hi ni j hj nj
  have cu : c ∈ U := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨v,hv,reaches_sub (sub_under _ _) p⟩
  have step (k) (hk : k ∈ insert c (under G {t} c)) (nk : k ∉ R 2) : k ∈ H ↔ c ∈ H := by
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact edge cu (mem_sdiff.mp e).1 (by simp [A,nk,show k ≠ t by simpa using (mem_sdiff.mp e).2])
  exact (step _ hi ni).trans (step _ hj nj).symm

end Alternatives

namespace Adjustment
open SetTools.Binary
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {X Y Z L : Finset ι}

theorem ofSep (h : DSep G X Y Z) :
    Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  let R := (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)
  have hR : X \ Z ⊆ R :=
    subset_iterate_finset (addNeighbours G A Z) (fun _ => subset_union_left) _ _
  have hd : Disjoint R (Y \ Z) := h.1
  have hcl : addNeighbours G A Z R = R :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  refine ⟨fun i => i ∈ R,fun i hi he => hR (mem_sdiff.mpr ⟨hi,he⟩),
    fun j hj he u => disjoint_left.mp hd u (mem_sdiff.mpr ⟨hj,he⟩),?_⟩
  intro k hk i hi j hj a b
  have step (u) (hu : u ∈ insert k (G k)) (v) (hv : v ∈ insert k (G k))
      (hne : v ∉ Z) (hru : u ∈ R) : v ∈ R := by
    by_cases e : u = v
    · exact e ▸ hru
    rw [← hcl]
    have hs : insert k (G k) ⊆ A := insert_subset hk (paClosed G _ hk)
    refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hne,u,hru,hs hu,hs hv,?_⟩)
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
    · exfalso
      exact False.elim (by contradiction)
    · exact .inl hv
    · exact .inr (.inl hu)
    · exact .inr (.inr ⟨_,hk,hu,hv⟩)
  exact ⟨step i hi j hj b,step j hj i hi a⟩

theorem ancMon (h : X ⊆ ancestors G Y) : ancestors G X ⊆ ancestors G Y := by
  intro i hi
  obtain ⟨j,hj,hij⟩ := anc_iff_reaches.mp hi
  obtain ⟨k,hk,hjk⟩ := anc_iff_reaches.mp (h hj)
  exact anc_iff_reaches.mpr ⟨k,hk,hij.trans hjk⟩

theorem paintSep (h : Painting G L X Y Z) (hs : ancestors G (X ∪ Y ∪ Z) ⊆ L) :
    DSep G X Y Z := by
  obtain ⟨P,x,y,k⟩ := h
  have h' : Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z :=
    ⟨P,x,y,fun i hi => k i (hs hi)⟩
  refine ⟨paintedSep h',paintedSep ?_⟩
  rw [union_comm Y X]
  exact mirror h'

end
section
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {X Y Z U : Finset ι}

theorem sepPart (h : DSep G X Y Z) (hu : U ⊆ Y) : DSep G X U Z := by
  obtain ⟨P,x,y,k⟩ := ofSep h
  refine paintSep (L := ancestors G (X ∪ Y ∪ Z))
    ⟨P,x,fun j hj => y _ (hu hj),k⟩ ?_
  exact ancMon ((union_subset_union (union_subset_union Subset.rfl hu) Subset.rfl).trans (ancSelf _ _))

theorem sepContract (hg : Acyclic G) {t b : ι} (ht : t ≠ b)
    (hb : b ∉ X) (hz : b ∉ Z)
    (he : DSep G {t} X (insert b Z))
    (hv : DSep G {t} {b} Z ∨ DSep G X {b} (Z ∪ {t})) :
    DSep G {t} X Z := by
  rcases hv with hv|hv
  · apply complete hg
    intro i hi j hj M
    obtain rfl := mem_singleton.mp hi
    let z := nil ι
    let D := {j} ∪ Z
    have hjb : b ≠ j := fun e => hb (e ▸ hj)
    have hd : b ∉ D := by simp [D,hjb,hz]
    have hd' : b ∉ {i} ∪ Z := by simp [Ne.symm ht,hz]
    have p (S : Finset ι) (x : ι → Fin 2) : 0 < marg M.joint S x :=
      marg_pos (fun w => (prod_pos fun k _ => M.pos k w (w k)).le) S
        (prod_pos fun k _ => M.pos k x (x k))
    have hc (w) : cond M.joint {i} (insert b D) w = cond M.joint {i} Z w := by
      have e := markov hg M (sepPart he (singleton_subset_iff.mpr hj)) w
      have a := markov hg M hv w
      rw [singleton_union] at a
      rw [singleton_union,insert_comm] at e
      rw [show D = insert j Z from singleton_union _ _,e,a]
    have h := cond_total M.joint hd ht z (fun _ => p _ _)
    simp only [hc,condEq M.joint hd',← sum_mul,sum_cond_one M.joint hd z (p D z),one_mul] at h
    unfold D at h
    rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos M _ _),singleton_union,
      singleton_union,singleton_union] at h
    rw [cross,sub_eq_zero]
    exact h
  · obtain ⟨P,x,y,k⟩ := ofSep he.symm
    obtain ⟨Q,u,v,l⟩ := ofSep hv
    have e : X ∪ {b} ∪ (Z ∪ {t}) = X ∪ {t} ∪ insert b Z := by
      ext; simp; tauto
    rw [e] at l
    apply DSep.symm
    refine paintSep (L := ancestors G (X ∪ {t} ∪ insert b Z)) ⟨fun i => P i ∧ Q i,?_,?_,?_⟩ ?_
    · intro i hi hz'
      by_cases h : i = t
      · subst i
        exact (y t (mem_singleton_self _) (by simp [ht,hz'])
          (x t hi (by simp [ht,hz']))).elim
      exact ⟨x _ hi (by simp [show i ≠ b by rintro rfl; contradiction,hz']),
        u _ hi (by simp [h,hz'])⟩
    · intro i hi hz' w
      obtain rfl := mem_singleton.mp hi
      exact y i (mem_singleton_self _) (by simp [ht,hz']) w.1
    · intro c hc i hi j hj ni nj
      have step (i) (hi : i ∈ insert c (G c)) (j) (hj : j ∈ insert c (G c))
          (a : i ∉ Z) (d : j ∉ Z) (w : P i ∧ Q i) : P j ∧ Q j := by
        have it : i ≠ t := by
          rintro rfl
          exact y i (mem_singleton_self _) (by simp [ht,a]) w.1
        have ib : i ≠ b := by
          rintro rfl
          exact v i (mem_singleton_self _) (by simp [it,a]) w.2
        have jt : j ≠ t := by
          rintro rfl
          exact y j (mem_singleton_self _) (by simp [ht,d])
            ((k c hc i hi j hj (by simp [ib,a]) (by simp [ht,d])).mp w.1)
        have qq := (l c hc i hi j hj (by simp [it,a]) (by simp [jt,d])).mp w.2
        have jb : j ≠ b := by
          rintro rfl
          exact v j (mem_singleton_self _) (by simp [jt,d]) qq
        exact ⟨(k c hc i hi j hj (by simp [ib,a]) (by simp [jb,d])).mp w.1,qq⟩
      exact ⟨step i hi j hj ni nj,step j hj i hi nj ni⟩
    · exact ancMon ((union_subset_union Subset.rfl (subset_insert _ _)).trans (ancSelf _ _))

end
namespace Relay
open Lines
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {A B : Finset ι} {t v y : ι}

def Regular (f : ℝ → ℝ) : Prop :=
  ∃ p q : ℝ → ℝ, Poly p ∧ Poly q ∧ ∀ s, (0 ≤ s ∧ s ≤ 1) ∨ s = 2 →
    q s ≠ 0 ∧ f s * q s = p s

variable {f g : ℝ → ℝ}
theorem polynomial (hp : Poly f) : Regular f :=
  ⟨_,_,hp,const 1,fun _ _ => by simp⟩

theorem ratio (hp : Poly f) (hq : Poly g) (h : ∀ s, (0 ≤ s ∧ s ≤ 1) ∨ s = 2 → g s ≠ 0) :
    Regular (fun s => f s / g s) :=
  ⟨_,_,hp,hq,fun s hs => ⟨h s hs,div_mul_cancel₀ _ (h s hs)⟩⟩

theorem Regular.add (hf : Regular f) (hg : Regular g) : Regular (fun s => f s + g s) := by
  obtain ⟨p,q,hp,hq,u⟩ := hf
  obtain ⟨r,d,hr,hd,w⟩ := hg
  refine ⟨_,_,(hp.mul hd).add (hr.mul hq),hq.mul hd,fun s hs =>
    ⟨mul_ne_zero (u s hs).1 (w s hs).1,?_⟩⟩
  dsimp only
  rw [← (u s hs).2,← (w s hs).2]; ring

theorem Regular.mul (hf : Regular f) (hg : Regular g) : Regular (fun s => f s * g s) := by
  obtain ⟨p,q,hp,hq,u⟩ := hf
  obtain ⟨r,d,hr,hd,w⟩ := hg
  refine ⟨_,_,hp.mul hr,hq.mul hd,fun s hs =>
    ⟨mul_ne_zero (u s hs).1 (w s hs).1,?_⟩⟩
  dsimp only
  rw [← (u s hs).2,← (w s hs).2]; ring

theorem sumRegular {κ : Type} (S : Finset κ) (p : κ → ℝ → ℝ)
    (h : ∀ i ∈ S, Regular (p i)) : Regular (fun s => ∑ i ∈ S, p i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact polynomial (const _)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Regular.atTwo (hf : Regular f) (hg : Poly g)
    (he : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f s = g s) : f 2 = g 2 := by
  obtain ⟨p,q,hp,hq,u⟩ := hf
  have e := (hp.sub (hg.mul hq)).zero infiniteLine (fun s hs =>
    sub_eq_zero.mpr (by rw [← he s hs.1 hs.2]; exact (u s (.inl hs)).2.symm)) 2
  exact mul_right_cancel₀ (u 2 (.inr rfl)).1 ((u 2 (.inr rfl)).2.trans (sub_eq_zero.mp e))


open Lines
theorem affine (a b : ℝ) : Poly (fun s => a+s*b) :=
  (const a).add ((show Poly (fun s => s) from ⟨1,fun r =>
    ⟨_,dc 0 1,fun _ => by ring⟩⟩).mul (const b))

end Relay
namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

abbrev LawOn (G : Graph ι) (V : Type) [Fintype V] := Model G (fun _ => V)

structure Device (G : Graph ι) (L : Finset ι) (V : Type) [Fintype V] where
  law : LawOn G V
  mass : V → ℝ
  read : V → ℝ
  sq : ∀ u, read u * read u = 1
  positive : ∀ u, 0 < mass u
  total : ∑ u, mass u = 1
  balance : ∑ u, mass u * read u = 0
  blank : ∀ i ∉ L, ∀ z, law.cpt i z = mass
  only : ∀ i z w, (∀ j ∈ L, z j = w j) → law.cpt i z = law.cpt i w

noncomputable def base (G : Graph ι) (L : Finset ι) : Device G L (Fin 2) where
  law := fair G
  mass _ := 1/2
  read := bitSign
  sq := bitSign_sq
  positive _ := by norm_num
  total := by rw [Fin.sum_univ_two]; norm_num
  balance := by rw [Fin.sum_univ_two]; norm_num [bitSign]
  blank _ _ _ := rfl
  only _ _ _ _ := rfl

noncomputable def moment (M : LawOn G V) (Z : Finset ι) (x : ι → V)
    (f : (ι → V) → ℝ) := marg (fun w => M.joint w * f w) Z x

def Good (f : V → ℝ) := ∀ u, |f u| ≤ 1

theorem goodRead (D : Device G L V) : Good D.read := by
  intro u
  have h := D.sq u
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

noncomputable def delta (M : LawOn G V) (Z : Finset ι) (i j : ι) (f g : V → ℝ)
    (x : ι → V) :=
  moment M Z x (fun w => f (w i)*g (w j)) * moment M Z x (fun _ => 1) -
  moment M Z x (fun w => f (w i)) * moment M Z x (fun w => g (w j))

def Link (G : Graph ι) (L Z : Finset ι) (i j : ι) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Nonempty V)
    (D : Device G L V) (f g : V → ℝ), Good f ∧ Good g ∧
      ∀ x, 0 < delta D.law Z i j f g x

theorem reverse (h : Link G L Z i j) : Link G L Z j i := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  refine ⟨V,F,E,H,D,g,f,hg,hf,fun x => ?_⟩
  have hx := u x
  unfold delta at hx ⊢
  simp only [mul_comm] at hx ⊢
  exact hx

def join (z : (ι → V) × (ι → W)) := fun i => (z.1 i,z.2 i)

def unzip (ι V W : Type) : ((ι → V) × (ι → W)) ≃ (ι → V × W) where
  toFun := join
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

def tensor (M : LawOn G V) (N : LawOn G W) : LawOn G (V × W) where
  cpt i z u := M.cpt i (fun j => (z j).1) u.1 * N.cpt i (fun j => (z j).2) u.2
  local_ i z w h := by
    funext a
    rw [M.local_ i _ (fun j => (w j).1) (fun j hj => by rw [h j hj]),
        N.local_ i _ (fun j => (w j).2) (fun j hj => by rw [h j hj])]
  pos _ _ _ := mul_pos (M.pos _ _ _) (N.pos _ _ _)
  norm i z := by rw [Fintype.sum_prod_type]; simp only [← mul_sum,N.norm i _,mul_one]; exact M.norm _ _

noncomputable def dual (D : Device G L V) (E : Device G L W) : Device G L (V × W) where
  law := tensor D.law E.law
  mass u := D.mass u.1 * E.mass u.2
  read u := D.read u.1
  sq _ := D.sq _
  positive _ := mul_pos (D.positive _) (E.positive _)
  total := by rw [Fintype.sum_prod_type]; simp [← mul_sum,D.total,E.total]
  balance := by
    rw [Fintype.sum_prod_type]
    simp only [← sum_mul,← mul_sum,E.total,mul_one,D.balance]
  blank i hi z := by funext; simp [tensor,D.blank i hi,E.blank i hi]
  only i z w h := by
    funext a
    simp only [tensor]
    rw [D.only i _ (fun j => (w j).1) (fun j hj => by rw [h j hj]),
        E.only i _ (fun j => (w j).2) (fun j hj => by rw [h j hj])]

theorem tensorM (M : LawOn G V) (N : LawOn G W) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    moment (tensor M N) Z x (fun w => f (fun i => (w i).1)*g (fun i => (w i).2)) =
      moment M Z (fun i => (x i).1) f * moment N Z (fun i => (x i).2) g := by
  unfold moment marg
  simp only [sum_filter]
  rw [← (unzip ι V W).sum_comp,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have e : (∀ i ∈ Z, unzip ι V W (z,w) i = x i) ↔
      (∀ i ∈ Z, z i = (x i).1) ∧ (∀ i ∈ Z, w i = (x i).2) := by
    rw [show unzip ι V W (z,w) = fun k => (z k,w k) from rfl]; simp [Prod.ext_iff,forall_and]
  simp only [e]
  rw [show unzip ι V W (z,w) = fun k => (z k,w k) from rfl]
  split_ifs <;> simp only [Model.joint,tensor,prod_mul_distrib,mul_zero,zero_mul] <;> first | rfl | tauto | ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

def Reads (L : Finset ι) (f : (ι → V) → ℝ) := ∀ w z, (∀ i ∈ L, w i = z i) → f w = f z

theorem Reads.mono {f : (ι → V) → ℝ} (h : Reads L f) (hs : L ⊆ X) :
    Reads X f := fun w z e => h w z fun i hi => e _ (hs hi)

theorem linkExtend (hs : L ⊆ X) (h : Link G L Z i j) : Link G X Z i j := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  exact ⟨V,F,E,H,{D with
    blank := fun k hk => D.blank k (fun e => hk (hs e))
    only := fun k z w h => D.only k z w (fun j hj => h _ (hs hj))},f,g,hf,hg,u⟩

theorem blankMoment (D : Device G L V) (hm : m ∉ L) (hn : m ∉ Z)
    (f : (ι → V) → ℝ) (hf : Reads L f) (x : ι → V) :
    moment D.law (insert m Z) x f = D.mass (x m) * moment D.law Z x f := by
  let P (w : ι → V) := D.law.joint w * f w
  have cv (w : ι → V) (a : V) :
      D.mass (x m) * P (Function.update w m a) = D.mass a * P (Function.update w m (x m)) := by
    have e (b : V) : P (Function.update w m b) = D.mass b *
        ((∏ k ∈ univ.erase m, D.law.cpt k w (w k)) * f w) := by
      have r (i) (hi : i ∈ L) : Function.update w m b i = w i :=
        Function.update_of_ne (fun e : i = m => hm (e ▸ hi)) _ _
      unfold P Model.joint
      rw [← mul_prod_erase _ _ (mem_univ m),D.blank m hm, Function.update_self, hf _ _ r,mul_assoc]
      congr 2
      exact prod_congr rfl fun k hk => by rw [D.only k _ _ r,Function.update_of_ne (ne_of_mem_erase hk)]
    rw [e,e,mul_left_comm]
  change marg P (insert m Z) x = D.mass (x m) * marg P Z x
  rw [← sum_marg_insert P hn x,mul_sum]
  have e (a : V) : D.mass (x m) * marg P (insert m Z) (Function.update x m a) =
      D.mass a * marg P (insert m Z) x := by
    rw [marg,marg,mul_sum,mul_sum]
    refine sum_nbij' (fun w => Function.update w m (x m)) (fun w => Function.update w m a)
      ?_ ?_ ?_ ?_ ?_
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      by_cases hi' : i = m
      · subst i; simp
      rw [Function.update_of_ne hi',(mem_filter.mp hw).2 _ hi,Function.update_of_ne hi']
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      by_cases hi' : i = m
      · subst i; simp
      rw [Function.update_of_ne hi',(mem_filter.mp hw).2 _ hi,Function.update_of_ne hi']
    · intro w hw
      have h : w m = a := by simpa using (mem_filter.mp hw).2 m (mem_insert_self _ _)
      rw [Function.update_idem,← h,Function.update_eq_self]
    · intro w hw
      rw [Function.update_idem,← (mem_filter.mp hw).2 m (mem_insert_self _ _),Function.update_eq_self]
    · intro w hw
      have h : w m = a := by simpa using (mem_filter.mp hw).2 m (mem_insert_self _ _)
      simpa only [← h,Function.update_eq_self] using cv w a
  simp only [e,← sum_mul,D.total,one_mul]

def modify (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1) :
    Device G (insert m L) V where
  law := {
    cpt := fun i z u => if i = m then D.mass u * (1 + D.read u * f z) else D.law.cpt i z u
    local_ := by
      intro i z w e
      funext u
      by_cases hi : i = m
      · subst i; simp [hf z w e]
      · simp [hi,D.law.local_ i z w e]
    pos := by
      intro i z u
      split
      · have a := abs_lt.mp (show |D.read u * f z| < 1 by
          rw [abs_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (goodRead D u)) (hb z))
        exact mul_pos (D.positive _) (by linarith)
      · exact D.law.pos i z u
    norm := by
      intro i z
      by_cases hi : i = m
      · simp only [hi,ite_true,mul_add,mul_one,← mul_assoc,sum_add_distrib,← sum_mul,D.total,D.balance]
        ring
      · simp only [hi,ite_false]; exact D.law.norm _ _ }
  mass := D.mass
  read := D.read
  sq := D.sq
  positive := D.positive
  total := D.total
  balance := D.balance
  blank := by
    intro i hi z
    have a := not_or.mp (mt mem_insert.mpr hi)
    simp [a.1,D.blank i a.2 z]
  only := by
    intro i z w e
    have h : ∀ j ∈ L, z j = w j := fun j hj => e _ (mem_insert_of_mem hj)
    simp only [D.only i z w h,hf z w (fun j hj => h j (hp hj))]

theorem modifyJoint (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1) (w) :
    (modify D hm hp f hf hb).law.joint w = D.law.joint w * (1 + D.read (w m)*f w) := by
  unfold Model.joint
  rw [← mul_prod_erase _ _ (mem_univ m),← mul_prod_erase _ (fun i => D.law.cpt i w (w i)) (mem_univ m)]
  have e : ∀ k ∈ univ.erase m, (modify D hm hp f hf hb).law.cpt k w (w k) =
      D.law.cpt k w (w k) := fun k hk => by simp [modify,ne_of_mem_erase hk]
  rw [prod_congr rfl e,D.blank m hm]
  simp [modify]; ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    (f : (ι → V) → ℝ) (hf : Reads (G m) f) (hb : ∀ z, |f z| < 1)

theorem modifyAt (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V)
    (g : V → ℝ) :
    moment (modify D hm hp f hf hb).law (insert m Z) x (fun w => g (w m)*k w) =
      D.mass (x m) * g (x m) * (moment D.law Z x k +
        D.read (x m) * moment D.law Z x (fun w => f w*k w)) := by
  have hu : Reads L (fun w => f w * k w) :=
    fun w z e => by dsimp only; rw [hf.mono hp w z e,hk w z e]
  rw [mul_comm (D.mass _),mul_assoc,mul_add (D.mass _),mul_left_comm (D.mass _) (D.read _),
    ← blankMoment D hm hz k hk x,← blankMoment D hm hz _ hu x]
  unfold moment marg
  rw [mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  dsimp only
  rw [modifyJoint,(mem_filter.mp hw).2 _ (mem_insert_self _ _)]
  ring

theorem modifyFree (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V)
    (g : V → ℝ) :
    moment (modify D hm hp f hf hb).law Z x (fun w => g (w m)*k w) =
      (∑ u, D.mass u*g u) * moment D.law Z x k +
      (∑ u, D.mass u*g u*D.read u) * moment D.law Z x (fun w => f w*k w) := by
  have e (u : V) (a : (ι → V) → ℝ) :
      moment D.law Z (Function.update x m u) a = moment D.law Z x a := by
    apply marg_congr
    intro i hi
    exact Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _
  conv_lhs => rw [moment,← sum_marg_insert _ hz]
  rw [sum_mul,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [← moment,modifyAt D hm hp f hf hb hz k hk,Function.update_self,e,e]
  ring

theorem freeSimple (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V) :
    moment (modify D hm hp f hf hb).law Z x k = moment D.law Z x k ∧
    moment (modify D hm hp f hf hb).law Z x (fun w => D.read (w m)*k w) =
      moment D.law Z x (fun w => f w*k w) := by
  constructor
  · simpa only [mul_one,one_mul,D.balance,D.total,zero_mul,add_zero] using
      modifyFree D hm hp f hf hb hz k hk x (fun _ => 1)
  · simpa only [mul_assoc,D.sq,D.balance,mul_one,D.total,zero_mul,one_mul,zero_add] using
      modifyFree D hm hp f hf hb hz k hk x D.read

theorem atSimple (hz : m ∉ Z) (k : (ι → V) → ℝ) (hk : Reads L k) (x : ι → V) :
    moment (modify D hm hp f hf hb).law (insert m Z) x k =
      D.mass (x m) * (moment D.law Z x k +
        D.read (x m) * moment D.law Z x (fun w => f w*k w)) := by
  simpa only [mul_one,one_mul] using modifyAt D hm hp f hf hb hz k hk x (fun _ => 1)

theorem selfLink (G : Graph ι) (Z L : Finset ι) (hn : m ∉ Z) : Link G L Z m m := by
  let B := base G (∅ : Finset ι)
  refine linkExtend (empty_subset L) ⟨_,inferInstance,inferInstance,inferInstance,
    B,B.read,B.read,goodRead B,goodRead B,fun x => ?_⟩
  have h : moment B.law Z x (fun w => B.read (w m)) = 0 := by
    rw [moment,← sum_marg_insert _ hn]
    have e (u : Fin 2) :
        marg (fun w => B.law.joint w * B.read (w m)) (insert m Z) (Function.update x m u) =
          B.mass u * B.read u * moment B.law Z x (fun _ => 1) := by
      have q := blankMoment B (notMem_empty m) hn (fun _ => 1) (fun _ _ _ => rfl) (Function.update x m u)
      have a : moment B.law Z (Function.update x m u) (fun _ => 1) = moment B.law Z x (fun _ => 1) :=
        marg_congr _ _ (fun i hi => Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _)
      rw [a,Function.update_self] at q
      rw [mul_right_comm,← q,moment,marg,marg,sum_mul]
      exact sum_congr rfl fun w hw => by
        rw [(mem_filter.mp hw).2 m (mem_insert_self _ _),Function.update_self,mul_one]
    simp only [e,← sum_mul,B.balance,zero_mul]
  have hm : moment B.law Z x (fun _ => 1) ≠ 0 := by
    simpa only [moment,mul_one] using massPos B.law Z x
  simp only [delta,B.sq,h,mul_zero,sub_zero]
  exact mul_self_pos.mpr hm

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

theorem readLocal (hi : i ∈ L) (a : V → ℝ) : Reads L (fun w => a (w i)) :=
  fun _ _ e => congrArg a (e _ hi)

theorem readsMul {a b : (ι → V) → ℝ} (ha : Reads L a) (hb : Reads L b) :
    Reads L (fun w => a w * b w) := fun z w e => congrArg₂ (· * ·) (ha z w e) (hb z w e)

theorem readsOne : Reads L (fun _ : ι → V => 1) := fun _ _ _ => rfl

theorem propagate (hm : m ∉ L) (hz : m ∉ Z) (hp : G m ⊆ L) (hi : i ∈ L) (hq : q ∈ G m)
    (h : Link G L Z q i) : Link G (insert m L) Z m i := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  let k (w : ι → V) := f (w q) / 2
  have kr : Reads (G m) k := fun z w e => by simp [k,e q hq]
  have kb (w) : |k w| < 1 := by
    simp only [k,abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hf (w q)]
  let R := modify D hm hp k kr kb
  refine ⟨V,F,E,H,R,D.read,g,goodRead D,hg,fun x => ?_⟩
  obtain ⟨e1,e2⟩ := freeSimple D hm hp k kr kb hz _ (readsOne) x
  obtain ⟨e3,e4⟩ := freeSimple D hm hp k kr kb hz _ (readLocal hi g) x
  simp only [mul_one] at e2
  have h1 : moment D.law Z x k = moment D.law Z x (fun w => f (w q)) / 2 := by
    unfold moment marg k
    rw [sum_div]; exact sum_congr rfl fun _ _ => by dsimp; ring
  have h2 : moment D.law Z x (fun w => k w * g (w i)) =
      moment D.law Z x (fun w => f (w q)*g (w i)) / 2 := by
    unfold moment marg k
    rw [sum_div]; exact sum_congr rfl fun _ _ => by dsimp; ring
  rw [delta,e4,e1,e2,e3,h1,h2]
  have a := u x
  unfold delta at a
  linarith only [a]

theorem subtractM (D : Device G L V) (E : Device G L W) (f a : (ι → V) → ℝ)
    (g b : (ι → W) → ℝ) (x : ι → V × W) :
    let l := fun i => (x i).1
    let r := fun i => (x i).2
    moment (dual D E).law Z x (fun w =>
      ((f (fun i => (w i).1)-g (fun i => (w i).2))/4) *
        (a (fun i => (w i).1)*b (fun i => (w i).2))) =
      (moment D.law Z l (fun w => f w*a w) * moment E.law Z r b -
       moment D.law Z l a * moment E.law Z r (fun w => g w*b w))/4 := by
  dsimp only
  rw [← tensorM,← tensorM]
  unfold moment marg
  rw [← sum_sub_distrib,sum_div]
  refine sum_congr rfl fun w _ => ?_
  simp only [dual]
  ring

noncomputable def opp (f : V → ℝ) (g : W → ℝ) (p q : ι) (w : ι → V × W) : ℝ :=
  (f (w p).1 - g (w q).2)/4

theorem oppLocal (f : V → ℝ) (g : W → ℝ) (hp : p ∈ G m) (hq : q ∈ G m) :
    Reads (G m) (opp f g p q) := fun z w e => by simp [opp,e _ hp,e _ hq]

theorem oppBound {f : V → ℝ} {g : W → ℝ} (hf : Good f) (hg : Good g)
    (w : ι → V × W) : |opp f g p q w| < 1 := by
  unfold opp
  rw [abs_lt]
  constructor <;> linarith [abs_le.mp (hf (w p).1),abs_le.mp (hg (w q).2)]

theorem oppMoment (D : Device G L V) (E : Device G L W) (hm : m ∉ L)
    (hz : m ∉ Z) (hp : G m ⊆ L) (pp : p ∈ G m) (pq : q ∈ G m)
    {f : V → ℝ} {g : W → ℝ} (hf : Good f) (hg : Good g)
    (a : (ι → V) → ℝ) (b : (ι → W) → ℝ) (ha : Reads L a) (hb : Reads L b)
    (x : ι → V × W) :
    let l := fun i => (x i).1
    let r := fun i => (x i).2
    let T := modify (dual D E) hm hp _ (oppLocal f g pp pq) (oppBound hf hg)
    moment T.law (insert m Z) x (fun w => a (fun i => (w i).1)*b (fun i => (w i).2)) =
      (dual D E).mass (x m) * (moment D.law Z l a * moment E.law Z r b +
      (dual D E).read (x m) * ((moment D.law Z l (fun w => f (w p)*a w) * moment E.law Z r b -
       moment D.law Z l a * moment E.law Z r (fun w => g (w q)*b w))/4)) := by
  dsimp only
  have e : Reads L (fun w : ι → V × W => a (fun i => (w i).1)*b (fun i => (w i).2)) :=
    fun z w h => congrArg₂ (· * ·) (ha _ _ (fun i hi => by rw [h i hi]))
      (hb _ _ (fun i hi => by rw [h i hi]))
  rw [atSimple _ _ _ _ _ _ hz _ e x,← subtractM D E (fun w => f (w p)) a (fun w => g (w q)) b x]
  exact congrArg (fun u => (dual D E).mass (x m) * (u + _)) (tensorM D.law E.law x a b)

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

theorem posCross {a b c d e f g h u v : ℝ} (hs : v*v = 1) (hu : 0 < u)
    (h1 : 0 < a*d-c*b) (h2 : 0 < e*h-g*f) :
    0 < u * (b*f + v*((a*f-b*e)/4)) * (u*(d*h+v*((c*h-d*g)/4))) -
      u * (b*h + v*((a*h-b*g)/4)) * (u*(d*f+v*((c*f-d*e)/4))) := by
  have l : 0 < (v*v)*u*u*(a*d-c*b)*(e*h-g*f)/16 := by
    rw [hs]
    exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos one_pos hu) hu) h1) h2) (by norm_num)
  convert l using 1
  ring

set_option maxHeartbeats 150000 in
theorem collide (hm : m ∉ L) (hz : m ∉ Z) (hp : G m ⊆ L) (pp : p ∈ G m)
    (pq : q ∈ G m) (hi : i ∈ L) (hj : j ∈ L)
    (h1 : Link G L Z p i) (h2 : Link G L Z q j) : Link G (insert m L) (insert m Z) i j := by
  obtain ⟨V,F,DV,H,D,f,a,hf,ha,u⟩ := h1
  obtain ⟨W,E,DW,I,K,g,b,hg,hb,w⟩ := h2
  let T := modify (dual D K) hm hp _ (oppLocal f g pp pq) (oppBound hf hg)
  refine ⟨V × W,inferInstance,inferInstance,inferInstance,T,fun x => a x.1,fun x => b x.2,
    fun x => ha _,fun x => hb _,fun x => ?_⟩
  have e := oppMoment D K hm hz hp pp pq hf hg
  have e1 := e _ _ (readLocal hi a) (readLocal hj b) x
  have e2 := e _ _ (readLocal hi a) readsOne x
  have e3 := e _ _ readsOne (readLocal hj b) x
  have e4 := e _ _ readsOne readsOne x
  simp only [one_mul,mul_one] at e1 e2 e3 e4
  dsimp only [delta,T]
  rw [e1,e4,e2,e3]
  exact posCross ((dual D K).sq (x m)) ((dual D K).positive (x m)) (u (fun i => (x i).1)) (w (fun i => (x i).2))

theorem retain (hm : m ∉ L) (hz : m ∉ Z) (hi : i ∈ L) (hj : j ∈ L)
    (h : Link G L Z i j) : Link G (insert m L) (insert m Z) i j := by
  obtain ⟨V,F,E,H,D,f,g,hf,hg,u⟩ := h
  apply linkExtend (subset_insert _ _)
  refine ⟨V,F,E,H,D,f,g,hf,hg,fun x => ?_⟩
  have e := blankMoment D hm hz
  rw [delta,e _ (readsMul (readLocal hi f) (readLocal hj g)),e _ readsOne,
    e _ (readLocal hi f),e _ (readLocal hj g)]
  convert mul_pos (mul_pos (D.positive (x m)) (D.positive (x m))) (u x) using 1
  unfold delta
  ring

def Apart (G : Graph ι) (L X Y Z : Finset ι) :=
  ∀ i ∈ X, ∀ j ∈ Y, ¬ Link G L Z i j

theorem turnApart (h : Apart G L X Y Z) : Apart G L Y X Z :=
  fun i hi j hj u => h _ hj _ hi (reverse u)

theorem eraseLeft (ht : Tip G L m) (hy : Y ⊆ L) (hm : m ∈ X) (hz : m ∉ Z)
    (h : Apart G L X Y Z) :
    m ∉ Y ∧ Apart G (L.erase m) (X.erase m ∪ G m) (Y.erase m) (Z.erase m) := by
  have hs : G m ⊆ L.erase m := fun _ e => mem_erase.mpr
    ⟨by rintro rfl; exact ht.last _ ht.mem e,ht.closed _ ht.mem e⟩
  rw [erase_eq_of_notMem hz]
  refine ⟨fun e => h m hm m e (selfLink G _ _ hz),?_⟩
  intro i hi j hj e
  have hyj := mem_of_mem_erase hj
  rcases mem_union.mp hi with hi|hi
  · exact h _ (mem_of_mem_erase hi) _ hyj (linkExtend (erase_subset _ _) e)
  · apply h m hm j hyj
    simpa only [insert_erase ht.mem] using propagate (notMem_erase m L) hz hs
      (mem_erase.mpr ⟨ne_of_mem_erase hj,hy hyj⟩) hi e

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

theorem lower (ht : Tip G L m) (hx : X ⊆ L) (hy : Y ⊆ L) (hs : m ∈ X ∪ Y ∪ Z)
    (h : Apart G L X Y Z) :
    ((m ∉ Y ∨ m ∈ Z) ∧ Apart G (L.erase m) (X.erase m ∪ G m) (Y.erase m) (Z.erase m)) ∨
    ((m ∉ X ∨ m ∈ Z) ∧ Apart G (L.erase m) (Y.erase m ∪ G m) (X.erase m) (Z.erase m)) := by
  by_cases hz : m ∈ Z
  · have hs : G m ⊆ L.erase m := fun _ e => mem_erase.mpr
      ⟨by rintro rfl; exact ht.last _ ht.mem e,ht.closed _ ht.mem e⟩
    have hxy : Apart G (L.erase m) (X.erase m) (Y.erase m) (Z.erase m) := by
      intro i hi j hj e
      apply h i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
      simpa only [insert_erase ht.mem,insert_erase hz] using
        retain (notMem_erase m L) (notMem_erase m Z) (erase_subset_erase m hx hi)
          (erase_subset_erase m hy hj) e
    by_cases hp : Apart G (L.erase m) (G m) (Y.erase m) (Z.erase m)
    · exact .inl ⟨.inr hz,fun i hi => (mem_union.mp hi).elim (hxy i) (hp i)⟩
    unfold Apart at hp
    push Not at hp
    obtain ⟨p,pp,j,hj,u⟩ := hp
    refine .inr ⟨.inr hz,?_⟩
    intro q hq i hi w
    rcases mem_union.mp hq with hq|hq
    · exact turnApart hxy _ hq _ hi w
    apply h _ (mem_of_mem_erase hi) _ (mem_of_mem_erase hj)
    simpa only [insert_erase ht.mem,insert_erase hz] using
      collide (notMem_erase m L) (notMem_erase m Z) hs hq pp
        (erase_subset_erase m hx hi) (erase_subset_erase m hy hj) w u
  rcases mem_union.mp ((mem_union.mp hs).resolve_right hz) with e|e
  · obtain ⟨a,b⟩ := eraseLeft ht hy e hz h
    exact .inl ⟨.inl a,b⟩
  · obtain ⟨a,b⟩ := eraseLeft ht hx e hz (turnApart h)
    exact .inr ⟨.inl a,b⟩

theorem color (hg : Acyclic G) (hL : L = ancestors G (X ∪ Y ∪ Z))
    (h : Apart G L X Y Z) : Painting G L X Y Z := by
  induction L using Finset.strongInduction generalizing X Y Z with
  | H L ih =>
    have hu : X ∪ Y ∪ Z ⊆ L := hL.symm ▸ ancSelf G _
    have hx : X ⊆ L := fun _ hi => hu (mem_union_left _ (mem_union_left _ hi))
    have hy : Y ⊆ L := fun _ hi => hu (mem_union_left _ (mem_union_right _ hi))
    have hz : Z ⊆ L := subset_union_right.trans hu
    obtain ⟨r,hr⟩ := hg
    by_cases he : L.Nonempty
    · obtain ⟨m,hm,hmax⟩ := L.exists_max_image r he
      have ht : Tip G L m := ⟨hm,fun i hi => by rw [hL] at hi ⊢; exact paClosed G _ hi,
        fun i hi hj => (not_lt_of_ge (hmax _ hi)) (hr i m hj)⟩
      obtain ⟨hs,e⟩ := ancShrink hL ht
      rcases lower ht hx hy hs h with ⟨hn,h'⟩|⟨hn,h'⟩
      · refine grow ht hn (ih _ (erase_ssubset hm) ?_ h')
        rw [e]; congr 1; ext; simp; tauto
      · refine mirror (grow ht hn (ih _ (erase_ssubset hm) ?_ h'))
        rw [e]; congr 1; ext; simp; tauto
    · exact ⟨fun _ => True,fun _ _ _ => trivial,fun i hi => (he ⟨i,hy hi⟩).elim,
        fun k hk => (he ⟨k,hk⟩).elim⟩


/-- A single strictly positive model witnesses dependence with the same
strict sign in every stratum of the conditioning variables. -/
theorem uniformWitness (hg : Acyclic G) (h : ¬ DSep G X Y Z) :
    ∃ i ∈ X, ∃ j ∈ Y, Link G (ancestors G (X ∪ Y ∪ Z)) Z i j := by
  by_contra! hn
  have e := color hg (X := X) (Y := Y) (Z := Z) rfl hn
  exact h ⟨paintedSep e,paintedSep (by rw [union_comm Y X]; exact mirror e)⟩

theorem singleton (hg : Acyclic G) (h : ¬ DSep G {i} {j} Z) :
    Link G (ancestors G ({i} ∪ {j} ∪ Z)) Z i j := by
  simpa only [mem_singleton,exists_eq_left] using uniformWitness hg h

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

def Adjust (G : Graph ι) (B : Finset ι) (t y : ι) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : LawOn G V) (x : ι → V),
    ∑ z ∈ off B x, marg M.joint B z * cond M.joint {y} (B ∪ {t}) z = M.effect t y x

noncomputable def mean (M : LawOn G V) (Z : Finset ι) (g : (ι → V) → ℝ) (x : ι → V) :=
  moment M Z x g / marg M.joint Z x

theorem oneMoment (M : LawOn G V) (Z : Finset ι) (x : ι → V) :
    moment M Z x (fun _ => 1) = marg M.joint Z x := by simp [moment]

theorem pos (M : LawOn G V) (Z : Finset ι) (x : ι → V) :
    0 < marg M.joint Z x :=
  marg_pos (fun w => (prod_pos fun i _ => M.pos i w (w i)).le) Z (prod_pos fun i _ => M.pos i x (x i))

theorem sumScore (P : (ι → V) → ℝ) (S : Finset ι) (hy : y ∉ S)
    (g : V → ℝ) (x : ι → V) :
    ∑ u, marg P (insert y S) (Function.update x y u) * g u =
    marg (fun w => P w*g (w y)) S x := by
  rw [← sum_marg_insert _ hy]
  refine sum_congr rfl fun u _ => ?_
  rw [marg,marg,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  simp only [(mem_filter.mp hw).2 y (mem_insert_self _ _),Function.update_self]

theorem offUpdate (hy : y ∉ B) (x : ι → V) (u : V) (k : (ι → V) → ℝ) :
    ∑ z ∈ off B (Function.update x y u), k z =
    ∑ z ∈ off B x, k (Function.update z y u) := by
  symm
  refine sum_nbij' (fun w => Function.update w y u) (fun w => Function.update w y (x y))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro w hw
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases e : i = y
    · subst i; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,(mem_filter.mp hw).2 i hi]
  · intro w hw
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases e : i = y
    · subst i; simp
    rw [Function.update_of_ne e,(mem_filter.mp hw).2 i hi,Function.update_of_ne e]
  · intro w hw
    rw [Function.update_idem,← (mem_filter.mp hw).2 _ hy,Function.update_eq_self]
  · intro w hw
    have h : w y = u := by simpa using (mem_filter.mp hw).2 _ hy
    rw [Function.update_idem,← h,Function.update_eq_self]

theorem adjScore (h : Adjust G B t y) (hy : y ∉ B) (hyt : y ≠ t)
    (M : LawOn G V) (g : V → ℝ) (x : ι → V) :
    ∑ z ∈ off B x, marg M.joint B z * mean M (B ∪ {t}) (fun w => g (w y)) z =
    ∑ u, M.effect t y (Function.update x y u) * g u := by
  have hn : y ∉ B ∪ {t} := by simp [hy,hyt]
  have e (z : ι → V) (u : V) (S : Finset ι) (a : y ∉ S) :
      marg M.joint S (Function.update z y u) = marg M.joint S z :=
    marg_congr _ _ (fun i hi => Function.update_of_ne (show i ≠ y by rintro rfl; contradiction) _ _)
  simp only [← h V M,offUpdate hy,sum_mul]
  rw [sum_comm (s := (univ : Finset V))]
  refine sum_congr rfl fun z hz => ?_
  simp only [cond,e _ _ B hy,e _ _ _ hn,singleton_union,mul_assoc,← mul_sum,div_mul_eq_mul_div,
    ← sum_div,sumScore _ _ hn]
  rfl


end Signed
namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem antiAdjust {H : Graph ι} (hs : H.Sub G) (h : Adjust G B t y) : Adjust H B t y :=
  fun _ _ _ M x => h _ (M.lift hs) x

end Signed
section
open Binary Signed
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y m : Fin n}
variable {B : Finset (Fin n)}

theorem adjustBlocked (hg : Acyclic G) (h : Adjust G B t y) (ht : t ∉ B) (hy : y ≠ t)
    (hs : DSep G {t} {y} B) (p : Reaches G t y) : False := by
  let M := signalModel G t
  let x : Fin n → Fin 2 := fun _ => 0
  let w := Function.update x t (1 : Fin 2)
  have e : M.effect t y x = M.effect t y w := by
    rw [← h _ M,← h _ M,offUpdate ht]
    refine sum_congr rfl fun z hz => ?_
    have hc (u) : cond M.joint {y} (B ∪ {t}) u = cond M.joint {y} B u := by
      rw [union_comm]
      exact markov hg M hs.symm _
    have nt : t ∉ {y} ∪ B := by simp [Ne.symm hy,ht]
    have g (i) (hi : i ∈ {y} ∪ B) : Function.update z t (1 : Fin 2) i = z i :=
      Function.update_of_ne (show i ≠ t by rintro rfl; contradiction) _ _
    rw [hc,hc,marg_congr M.joint B (fun i hi => g i (mem_union_right _ hi)),
      cond_congr M.joint {y} B g]
  have e1 : M.doJoint {t} w = doAt G t 1 := by
    funext z
    unfold M w doAt
    simp [Model.doJoint]
  unfold Model.effect at e
  rw [e1,show M.doJoint {t} x = doAt G t 0 from rfl,
    do_single G t hg 0 y hy,do_single G t hg 1 y hy,firstMoment_zero G hg,
    show w y = 0 by simp [w,hy,x],show bitSign 0 = -1 by simp [bitSign]] at e
  linarith [firstMoment_pos G hg t y p]

theorem noThrough (hg : Acyclic G) (h : Adjust G B t y) (ht : t ∉ B) (hy : y ≠ t)
    (hb : y ∉ B) (hm : m ∈ B) (p : Reaches G t m) (q : Reaches G m y) : False := by
  classical
  let W (i) := Reaches G m i ∧ i ≠ m
  let H : Graph (Fin n) := fun i => if W i then (G i).filter (Reaches G m) else G i
  have hs : H.Sub G := fun i => by unfold H; split; exact filter_subset _ _; exact Subset.rfl
  have nn : ¬ Reaches G m t := reaches_asymm_of_ne hg p (fun e => ht (e ▸ hm))
  have first {i j} (a : Reaches G i j) (b : Reaches G j m) : Reaches H i j := by
    induction a with
    | refl => exact .refl
    | @tail i j _ e ih =>
      have n : ¬ W j := fun u => reaches_asymm_of_ne hg u.1 u.2 b
      exact (ih (b.head e)).tail (by simpa [H,n] using e)
  have second {j} (a : Reaches G m j) : Reaches H m j := by
    induction a with
    | refl => exact .refl
    | @tail i j d e ih =>
      exact ih.tail (by by_cases hw : W j <;> simp [H,hw,e,d])
  apply adjustBlocked (acyclic_subgraph hg hs) (antiAdjust hs h) ht hy _
    ((first p .refl).trans (second q))
  have eq (i j) (hj : j ∈ insert i (H i)) (hn : j ∉ B) : W i ↔ W j := by
    rcases mem_insert.mp hj with rfl|e
    · rfl
    have g := hs _ e
    refine ⟨fun hi => ⟨?_,fun a => hn (a.symm ▸ hm)⟩,fun u => ⟨u.1.tail g,?_⟩⟩
    · rw [show H i = (G i).filter (Reaches G m) by simp [H,hi]] at e
      exact (mem_filter.mp e).2
    · rintro rfl; exact mem_parent_no_reverse hg g u.1
  apply DSep.symm
  exact paintSep (L := univ) ⟨W,fun i hi _ => by
      rw [mem_singleton.mp hi]
      exact ⟨q,fun e => hb (e.symm ▸ hm)⟩,
    fun i hi _ u => nn (mem_singleton.mp hi ▸ u.1),
    fun k _ i hi j hj a b => (eq _ _ hi a).symm.trans (eq _ _ hj b)⟩ (subset_univ _)

end
namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

noncomputable def gap (M : LawOn G V) (B : Finset ι) (t : ι) (f : (ι → V) → ℝ)
    (x : ι → V) := mean M B f x - mean M (B ∪ {t}) f x

noncomputable def cv (M : LawOn G V) (Z : Finset ι) (f g : (ι → V) → ℝ)
    (x : ι → V) := mean M Z (fun w => f w * g w) x - mean M Z f x * mean M Z g x

noncomputable def test (M : LawOn G V) (B : Finset ι) (t : ι) (g : (ι → V) → ℝ)
    (x : ι → V) := ∑ z ∈ off B x, marg M.joint B z * mean M (B ∪ {t}) g z

theorem cvPos (M : LawOn G V) {f g : V → ℝ} {x : ι → V}
    (h : 0 < delta M Z p y f g x) :
    0 < cv M Z (fun z => f (z p)) (fun z => g (z y)) x := by
  rw [delta,oneMoment] at h
  unfold cv mean
  dsimp only
  rw [div_mul_div_comm,div_sub_div _ _ (massPos _ _ _) (mul_ne_zero (massPos _ _ _) (massPos _ _ _))]
  apply div_pos _ (mul_pos (pos M _ _) (mul_pos (pos M _ _) (pos M _ _)))
  convert mul_pos h (pos M Z x) using 1
  ring

theorem momentScale (M : LawOn G V) (Z : Finset ι) (f : (ι → V) → ℝ) (x) (r : ℝ) :
    moment M Z x (fun w => r * f w) = r * moment M Z x f := by
  simp only [moment,marg,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem meanReads (M : LawOn G V) (S : Finset ι) (g : (ι → V) → ℝ) :
    Reads S (mean M S g) := fun x z e => by
  rw [mean,mean,moment,moment,marg_congr _ S e,marg_congr M.joint S e]

theorem meanCongr (M : LawOn G V) (Z : Finset ι) (f : (ι → V) → ℝ)
    (x : ι → V) (hn : m ∉ Z) (u : V) :
    mean M Z f (Function.update x m u) = mean M Z f x :=
  meanReads _ _ _ _ _ (fun i hi => Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _)

noncomputable def scaling (s : ℝ) := (2-s)/8

theorem scaleBound {f : (ι → V) → ℝ} (hf : ∀ w, |f w| ≤ 2) (s : ℝ)
    (hs : 0 ≤ s) (he : s ≤ 2) (w : ι → V) : |scaling s * f w| < 1 := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ scaling s by unfold scaling; linarith)]
  unfold scaling
  nlinarith [hf w,abs_nonneg (f w)]

theorem scaleRead {f : (ι → V) → ℝ} (hf : Reads (G m) f) (s : ℝ) :
    Reads (G m) (fun w => scaling s * f w) :=
  fun z w e => congrArg _ (hf z w e)

variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    {f : (ι → V) → ℝ} (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2)

noncomputable def tune (hm : m ∉ L) (hp : G m ⊆ L)
    (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2) :=
  modify D hm hp _ (scaleRead hf s) (scaleBound hb s hs he)

include hf hb in
theorem tunedMoment (hz : m ∉ Z) (x : ι → V) (u : V) (g : (ι → V) → ℝ) (hg : Reads L g) :
    moment (tune D hm hp hf hb s hs he).law (insert m Z) (Function.update x m u) g =
      D.mass u * marg D.law.joint Z x *
       (mean D.law Z g x + scaling s * D.read u * mean D.law Z (fun w => f w * g w) x) := by
  have e (k : (ι → V) → ℝ) :
      moment D.law Z (Function.update x m u) k = moment D.law Z x k :=
    marg_congr _ _ fun i hi => Function.update_of_ne (show i ≠ m by rintro rfl; contradiction) _ _
  unfold tune
  rw [atSimple _ _ _ _ _ _ hz _ hg,e,e,Function.update_self]
  simp only [mul_assoc (scaling s),momentScale]
  unfold mean
  have a := massPos D.law Z x
  rw [mul_assoc (D.mass u) (marg _ _ _),mul_add (marg _ _ _),mul_div_cancel₀ _ a,
    mul_left_comm (marg _ _ _) (scaling s),mul_left_comm (marg _ _ _) (D.read u),mul_div_cancel₀ _ a]
  ring

theorem tunedMass (hz : m ∉ Z) (x : ι → V) (u : V) :
    marg (tune D hm hp hf hb s hs he).law.joint (insert m Z) (Function.update x m u) =
      D.mass u * marg D.law.joint Z x * (1 + scaling s * D.read u * mean D.law Z f x) := by
  have e := tunedMoment D hm hp hf hb s hs he hz x u _ readsOne
  have a : mean D.law Z (fun _ => 1) x = 1 := by rw [mean,oneMoment,div_self (massPos _ _ _)]
  simpa only [oneMoment,mul_one,a] using e

include hm hp hf hb hs he in
theorem denomNe (hz : m ∉ Z) (x : ι → V) (u : V) :
    1 + scaling s * D.read u * mean D.law Z f x ≠ 0 := by
  have ne := massPos (tune D hm hp hf hb s hs he).law (insert m Z) (Function.update x m u)
  rw [tunedMass D hm hp hf hb s hs he hz] at ne
  exact right_ne_zero_of_mul ne

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

open Relay Lines
theorem splitScalar (m p r a b c d s : ℝ) (hs : r*r = 1) (hp : p ≠ 0)
    (hne : 1+s*r*b ≠ 0) :
    m*p*(1+s*r*a)*((c+s*r*d)/(1+s*r*b)) =
    m*(p*c)+(m*r)*(p*s*(a*c+(d-b*c))) +
      s^2 * (m*(p*(a-b)*(d-b*c))/(1+s*r*b)) := by
  rw [← mul_div_assoc,← mul_div_assoc]
  symm
  rw [eq_div_iff hne,add_mul,div_mul_cancel₀ _ hne]
  symm
  have w : m*p*(1+s*r*a)*(c+s*r*d) =
      (m*(p*c)+(m*r)*(p*s*(a*c+(d-b*c))))*(1+s*r*b) + s^2*(m*(p*(a-b)*(d-b*c))) := by
    linarith only [congrArg (fun u => u*(m*p*s^2*(a-b)*(d-b*c))) hs]
  exact w

variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    {f : (ι → V) → ℝ} (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    {g : (ι → V) → ℝ} (hg : Reads L g)
    (hn : m ∉ B) (ht : m ≠ t) (x : ι → V)

noncomputable def coefficient (D : Device G L V) (B : Finset ι) (t : ι)
    (f g : (ι → V) → ℝ) (x : ι → V) (z : ι → V) (u : V) (s : ℝ) :=
  D.mass u * (marg D.law.joint B z * gap D.law B t f z *
    cv D.law (B ∪ {t}) f g z) / (1+scaling s * D.read u * mean D.law (B ∪ {t}) f z)

include hg hn ht in
theorem expansion (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2) :
    test (tune D hm hp hf hb s hs he).law (insert m B) t g x =
    test D.law B t g x + scaling s ^ 2 *
      (∑ z ∈ off B x, ∑ u, coefficient D B t f g x z u s) := by
  have nz : m ∉ B ∪ {t} := by simp [hn,ht]
  rw [test,test,sum_off_insert hn,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  let p := marg D.law.joint B z
  let a := mean D.law B f z
  let c := mean D.law (B ∪ {t}) g z
  let b := mean D.law (B ∪ {t}) f z
  let d := mean D.law (B ∪ {t}) (fun w => f w*g w) z
  let r := scaling s
  let l (u : V) := D.mass u*(p*c)+D.mass u*D.read u*(p*r*(a*c+(d-b*c)))
  have sl : (∑ u, l u) = p*c := by
    simp only [l,sum_add_distrib,← sum_mul,D.total,D.balance,one_mul,zero_mul,add_zero]
  change _ = p*c + _
  rw [← sl,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  rw [insert_union,mean,tunedMoment D hm hp hf hb s hs he nz z u g hg,
    tunedMass D hm hp hf hb s hs he nz,tunedMass D hm hp hf hb s hs he hn,
    mul_div_mul_left _ _ (mul_ne_zero (D.positive _).ne' (massPos _ _ _))]
  exact splitScalar _ p _ a b c d r (D.sq u) (massPos _ _ _)
    (denomNe D hm hp hf hb s hs he nz z u)

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}
open Lines Relay
def Fixed (G : Graph ι) (L B : Finset ι) (m t y : ι) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Device G L V)
    (hm : m ∉ L) (hp : G m ⊆ L) (f : (ι → V) → ℝ) (hf : Reads (G m) f)
    (hb : ∀ w, |f w| ≤ 2) (g : V → ℝ) (hg : Good g) (x : ι → V) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2),
    test (tune D hm hp hf hb s hs he).law (insert m B) t (fun w => g (w y)) x =
    test D.law B t (fun w => g (w y)) x
variable (D : Device G L V) (hm : m ∉ L) (hp : G m ⊆ L)
    {f : (ι → V) → ℝ} (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    {g : (ι → V) → ℝ} (hg : Reads L g)
    (hn : m ∉ B) (ht : m ≠ t) (x : ι → V)

include hm hp hf hb hn ht hg in
theorem response
    (h : ∀ (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2),
      test (tune D hm hp hf hb s hs he).law (insert m B) t g x = test D.law B t g x) :
    ∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t f z * cv D.law (B ∪ {t}) f g z = 0 := by
  let a (s) := ∑ z ∈ off B x, ∑ u, coefficient D B t f g x z u s
  have ps : Poly scaling := by
    rw [show scaling = fun s => 1/4+s*(-1/8) by funext; unfold scaling; ring]
    exact affine _ _
  have pa : Regular a := by
    refine sumRegular _ (fun z s => ∑ u, coefficient D B t f g x z u s) (fun z _ =>
      sumRegular _ _ (fun u _ => ?_))
    refine ratio (const _) ((const 1).add ((ps.mul (const _)).mul (const _))) ?_
    intro s hs
    exact denomNe D hm hp hf hb s (by rcases hs with h|h; exact h.1; linarith)
      (by rcases hs with h|h; linarith [h.2]; linarith) (by simp [hn,ht]) z u
  have e : a 2 = 0 := by
    apply pa.atTwo (const 0)
    intro s hs h1
    have he : s ≤ 2 := by linarith
    have eq := h s hs he
    rw [expansion D hm hp hf hb hg hn ht x s hs he,add_eq_left] at eq
    exact (mul_eq_zero.mp eq).resolve_left (pow_ne_zero _ (by unfold scaling; linarith))
  simpa only [a,coefficient,show scaling 2 = 0 by unfold scaling; norm_num,zero_mul,
    add_zero,div_one,← sum_mul,D.total,one_mul] using e

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem doSum (M : LawOn G V) (ht : m ≠ t)
    (h : ∀ i w u, M.cpt i (Function.update w m u) = M.cpt i w)
    (w x : ι → V) :
    ∑ u, M.doJoint {t} x (Function.update w m u) =
    if w t = x t then ∏ i ∈ (univ \ {t}).erase m, M.cpt i w (w i) else 0 := by
  simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne (Ne.symm ht)]
  split
  · rename_i hw
    have e (u : V) : ∏ i ∈ univ \ {t}, M.cpt i (Function.update w m u) (Function.update w m u i) =
        M.cpt m w u * ∏ i ∈ (univ \ {t}).erase m, M.cpt i w (w i) := by
      rw [← mul_prod_erase _ _ (show m ∈ univ \ {t} by simp [ht]),h,Function.update_self]
      exact congrArg _ (prod_congr rfl fun i hi => by rw [h,Function.update_of_ne (ne_of_mem_erase hi)])
    simp only [e,← sum_mul,M.norm m w,one_mul]
  · rename_i hw; simp [hw]

theorem tipEff (M N : LawOn G V) (ht : m ≠ t) (hy : y ≠ m)
    (h : ∀ i w u, M.cpt i (Function.update w m u) = M.cpt i w)
    (k : ∀ i w u, N.cpt i (Function.update w m u) = N.cpt i w)
    (e : ∀ i, i ≠ m → M.cpt i = N.cpt i) (x : ι → V) :
    M.effect t y x = N.effect t y x := by
  have eq (R : LawOn G V) : R.effect t y x =
      ∑ w ∈ off (({y} : Finset ι)ᶜ.erase m) x, ∑ u, R.doJoint {t} x (Function.update w m u) := by
    rw [← sum_off_insert (notMem_erase _ _),insert_erase (by simp [Ne.symm hy])]
    simp [Model.effect,marg,off]
  rw [eq M,eq N]
  refine sum_congr rfl fun w _ => ?_
  rw [doSum M ht h,doSum N ht k]
  split
  · exact prod_congr rfl fun i hi => by rw [e i (ne_of_mem_erase hi)]
  · rfl

theorem sameTip (h : Adjust G (insert m B) t y) (hy : y ∉ insert m B)
    (hyt : y ≠ t) (hn : m ∉ B) (ht : m ≠ t) (hyl : y ∈ L) : Fixed G L B m t y := by
  intro V _ _ D hm hp f hf hb g _ x s hs he
  let R (r) (hr : 0 ≤ r) (hu : r ≤ 2) := tune D hm hp hf hb r hr hu
  have e (r : ℝ) (hr : 0 ≤ r) (hu : r ≤ 2) := adjScore h hy hyt (R r hr hu).law g x
  have e0 := e 2 (by norm_num) le_rfl
  have eq : ∀ w, (R s hs he).law.effect t y w =
      (R 2 (by norm_num) le_rfl).law.effect t y w := by
    have a (r hr hu i w u) : (R r hr hu).law.cpt i (Function.update w m u) = (R r hr hu).law.cpt i w := by
      have eg (j) (hj : j ∈ L) : Function.update w m u j = w j :=
        Function.update_of_ne (show j ≠ m by rintro rfl; contradiction) _ _
      funext v
      simp only [R,tune,modify,D.only i _ _ eg,hf.mono hp _ _ eg]
    intro w
    exact tipEff _ _ ht (fun e => hy (mem_insert.mpr (.inl e))) (a _ _ _) (a _ _ _)
      (fun i hi => by simp [R,tune,modify,hi]) w
  have e1 := e s hs he
  simp only [eq] at e1
  have ez := expansion D hm hp hf hb (readLocal hyl g) hn ht x 2 (by norm_num) le_rfl
  rw [show scaling 2 = 0 by unfold scaling; norm_num,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at ez
  exact (e1.trans e0.symm).trans ez

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem dualMoment (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    moment (dual D E).law Z x (fun w => f (fun i => (w i).1)*g (fun i => (w i).2)) =
      moment D.law Z (fun i => (x i).1) f * moment E.law Z (fun i => (x i).2) g :=
  tensorM _ _ _ _ _

theorem dualMass (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W) :
    marg (dual D E).law.joint Z x = marg D.law.joint Z (fun i => (x i).1) *
      marg E.law.joint Z (fun i => (x i).2) := by
  simpa only [mul_one,oneMoment] using dualMoment D E Z x (fun _ => 1) (fun _ => 1)

theorem dualMean (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    mean (dual D E).law Z (fun w => f (fun i => (w i).1)*g (fun i => (w i).2)) x =
      mean D.law Z f (fun i => (x i).1) * mean E.law Z g (fun i => (x i).2) := by
  rw [mean,mean,mean,dualMoment,dualMass,div_mul_div_comm]

theorem meanOne (M : LawOn G V) (Z : Finset ι) (x : ι → V) :
    mean M Z (fun _ => 1) x = 1 := by rw [mean,oneMoment,div_self (massPos _ _ _)]

theorem dualGap (D : Device G L V) (E : Device G L W) (B : Finset ι) (t : ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) :
    gap (dual D E).law B t (fun w => f (fun i => (w i).1)) x =
      gap D.law B t f (fun i => (x i).1) := by
  have e (Z) := dualMean D E Z x f (fun _ => 1)
  simp only [mul_one,meanOne] at e
  rw [gap,e,e]; rfl

theorem cvLeft (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    cv (dual D E).law Z (fun w => f (fun i => (w i).1)) (fun w => g (fun i => (w i).2)) x = 0 := by
  have a := dualMean D E Z x f (fun _ => 1)
  have b := dualMean D E Z x (fun _ => 1) g
  simp only [mul_one,one_mul,meanOne] at a b
  rw [cv,dualMean D E Z x f g,a,b,sub_self]

theorem cvRight (D : Device G L V) (E : Device G L W) (Z : Finset ι) (x : ι → V × W)
    (f g : (ι → W) → ℝ) :
    cv (dual D E).law Z (fun w => f (fun i => (w i).2)) (fun w => g (fun i => (w i).2)) x =
    cv E.law Z f g (fun i => (x i).2) := by
  have e (k : (ι → W) → ℝ) := dualMean D E Z x (fun _ => 1) k
  simp only [one_mul,meanOne] at e
  rw [cv,cv,e (fun w => f w*g w),e f,e g]

theorem meanAdd (M : LawOn G V) (Z : Finset ι) (x : ι → V) (f g : (ι → V) → ℝ) :
    mean M Z (fun w => f w + g w) x = mean M Z f x + mean M Z g x := by
  simp only [mean,moment,marg,mul_add,sum_add_distrib,add_div]

theorem pullSum (B : Finset ι) (x : ι → V) (y : ι → W)
    (f : (ι → V) → ℝ) (g : (ι → W) → ℝ) :
    ∑ z ∈ off B (join (x,y)), f (fun i => (z i).1)*g (fun i => (z i).2) =
      (∑ z ∈ off B x, f z) * ∑ w ∈ off B y, g w := by
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product' (f := fun z w => f z * g w)]
  symm
  refine sum_nbij' (unzip ι V W) (unzip ι V W).symm ?_ ?_ (fun _ _ => Equiv.symm_apply_apply _ _)
    (fun _ _ => Equiv.apply_symm_apply _ _) (fun _ _ => rfl)
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => Prod.ext ((mem_filter.mp a).2 i hi)
       ((mem_filter.mp b).2 i hi)⟩
  · intro z hz
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun i hi => congrArg Prod.fst ((mem_filter.mp hz).2 i hi)⟩,
      mem_filter.mpr ⟨mem_univ _,fun i hi => congrArg Prod.snd ((mem_filter.mp hz).2 i hi)⟩⟩

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

def Null (G : Graph ι) (L B : Finset ι) (t y : ι) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (D : Device G L V)
    (f : V → ℝ), Good f → ∀ x : ι → V,
    ∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t (fun w => f (w y)) z = 0

theorem polar (h : Fixed G L B m t y) (hm : m ∉ L) (hp : G m ⊆ L)
    (hn : m ∉ B) (ht : m ≠ t) (hy : y ∈ L)
    (D : Device G L V) (g : V → ℝ) (hg : Good g) (x : ι → V)
    (f k : (ι → V) → ℝ) (hf : Reads (G m) f) (hk : Reads (G m) k)
    (bf : ∀ z, |f z| ≤ 1) (bk : ∀ z, |k z| ≤ 1)
    (e : ∀ z, cv D.law (B ∪ {t}) f (fun w => g (w y)) z = 0) :
    ∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t f z *
      cv D.law (B ∪ {t}) k (fun w => g (w y)) z = 0 := by
  let a (w) := f w + k w
  have ha : Reads (G m) a := fun z w u => by simp [a,hf z w u,hk z w u]
  have ba (w) : |a w| ≤ 2 := by unfold a; exact (abs_add_le _ _).trans (by linarith [bf w,bk w])
  have c (u) (r : Reads (G m) u) (b : ∀ z, |u z| ≤ 2) :=
    response D hm hp r b (readLocal hy g) hn ht x (h V D hm hp _ r b g hg x)
  have u := c a ha ba
  have v := c k hk (fun z => by linarith [bk z])
  rw [← u]; conv_rhs => rw [show _ = _ - (0 : ℝ) from (sub_zero (∑ z ∈ off B x, marg D.law.joint B z * gap D.law B t a z * cv D.law (B ∪ {t}) a (fun w => g (w y)) z)).symm,← v,← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  have he := e z
  unfold cv at he
  simp only [a,gap,cv,add_mul,meanAdd]
  rw [sub_eq_zero.mp he]
  ring

theorem fixedNull (h : Fixed G L B m t y) (hm : m ∉ L) (hp : G m ⊆ L)
    (hn : m ∉ B) (ht : m ≠ t) (hy : y ∈ L) (hp' : p ∈ G m) (hq : q ∈ G m)
    (w : Link G L (B ∪ {t}) q y) : Null G L B t p := by
  intro V _ _ D f hf x
  obtain ⟨W,F,E,⟨u⟩,K,k,g,hk,hg,r⟩ := w
  let l (z : ι → V) := f (z p)
  let a (z : ι → W) := k (z q)
  let b (z : ι → W) := g (z y)
  let P (z : ι → V) := marg D.law.joint B z * gap D.law B t l z
  let Q (z : ι → W) := marg K.law.joint B z * cv K.law (B ∪ {t}) a b z
  let x' : ι → W := fun _ => u
  have ne : 0 < ∑ z ∈ off B x', Q z :=
    sum_pos (fun z _ => mul_pos (pos _ _ _) (cvPos K.law (r z)))
      ⟨x',mem_filter.mpr ⟨mem_univ _,fun _ _ => rfl⟩⟩
  have e := polar h hm hp hn ht hy (dual D K) (fun u => g u.2) (fun x => hg _) (join (x,x'))
    (fun w => l (fun i => (w i).1)) (fun w => a (fun i => (w i).2))
    (fun z w e => by simp [l,e _ hp']) (fun z w e => by simp [a,e _ hq])
    (fun z => hf _) (fun z => hk _) (fun z => cvLeft D K _ z l b)
  apply (mul_eq_zero.mp (show (∑ z ∈ off B x, P z) * (∑ z ∈ off B x', Q z) = 0 from ?_)).resolve_right ne.ne'
  rw [← pullSum,← e]
  refine sum_congr rfl fun z _ => ?_
  rw [dualMass,dualGap D K B t z l,cvRight D K _ z a b]
  unfold P Q
  ring

theorem nullTest (h : Null G L B t y) (D : Device G L V) (f : V → ℝ) (hf : Good f)
    (x : ι → V) :
    test D.law B t (fun w => f (w y)) x = moment D.law ∅ x (fun w => f (w y)) := by
  have e := h V D f hf x
  simp only [gap,mul_sub,sum_sub_distrib,sub_eq_zero] at e
  rw [test,← e]
  have u := sumMargSet (fun w => D.law.joint w * f (w y)) (A := ∅) (B := B) (by simp) x
  rw [union_empty] at u
  rw [moment,← u]
  refine sum_congr rfl fun z _ => ?_
  exact mul_div_cancel₀ _ (massPos D.law B z)

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem Null.untune (h : Null G (insert m L) (insert m B) t y) (hm : m ∉ L)
    (hp : G m ⊆ L) (hn : m ∉ B) (ht : m ≠ t) (hy : y ∈ L)
    (D : Device G L V) (f) (hf : Reads (G m) f) (hb : ∀ w, |f w| ≤ 2)
    (g) (hg : Good g) (x : ι → V) (s hs he) :
    test (tune D hm hp hf hb s hs he).law (insert m B) t (fun w => g (w y)) x =
    moment D.law ∅ x (fun w => g (w y)) := by
  rw [nullTest h _ g hg]
  exact (freeSimple D hm hp _ (scaleRead hf s) (scaleBound hb s hs he) (notMem_empty _)
    _ (readLocal hy g) x).1

theorem Null.shrink (h : Null G (insert m L) (insert m B) t y) (hm : m ∉ L)
    (hp : G m ⊆ L) (hn : m ∉ B) (ht : m ≠ t) (hy : y ∈ L) :
    Null G L B t y ∧ Fixed G L B m t y := by
  have id (V : Type) [Fintype V] [DecidableEq V] (D : Device G L V) (g) (hg : Good g) (x : ι → V) :
      test D.law B t (fun w => g (w y)) x = moment D.law ∅ x (fun w => g (w y)) := by
    have er : Reads (G m) (fun _ : ι → V => 0) := fun _ _ _ => rfl
    have eb (w : ι → V) : |(0 : ℝ)| ≤ 2 := by norm_num
    have u := h.untune hm hp hn ht hy D _ er eb g hg x 2 (by norm_num) le_rfl
    rw [expansion D hm hp er eb (readLocal hy g) hn ht x,show scaling 2 = 0 by unfold scaling; norm_num,
      zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] at u
    exact u
  constructor
  · intro V _ _ D g hg x
    simp only [gap,mul_sub,sum_sub_distrib,sub_eq_zero]
    rw [← test,id V D g hg]
    have u := sumMargSet (fun w => D.law.joint w * g (w y)) (A := ∅) (B := B) (by simp) x
    rw [union_empty] at u
    rw [moment,← u]
    exact sum_congr rfl fun z _ => mul_div_cancel₀ _ (massPos D.law B z)
  · intro V _ _ D hm hp f hf hb g hg x s hs he
    rw [id V D g hg]
    exact h.untune hm hp hn ht hy D f hf hb g hg x s hs he

theorem noLinkEmpty (h : Null G L ∅ t y) : ¬ Link G L ∅ t y := by
  rintro ⟨V,F,E,⟨a⟩,D,f,g,hf,hg,u⟩
  let x : ι → V := fun _ => a
  let k (w : ι → V) := g (w y)
  let M := D.law
  let P (w) := M.joint w * k w
  have h1 (b : V) := nullTest h D g hg (Function.update x t b)
  have e (b : V) : marg P {t} (Function.update x t b) * marg M.joint ∅ x =
      moment M ∅ x k * marg M.joint {t} (Function.update x t b) := by
    have c := h1 b
    rw [test,off_empty,sum_singleton,empty_union,mean,← mul_div_assoc,div_eq_iff (massPos _ _ _)] at c
    unfold moment at c
    simp only [marg_empty] at c
    rw [mul_comm,marg_empty,show moment M ∅ x k = _ from marg_empty _ _]
    exact c
  have o := sumScore M.joint ∅ (notMem_empty t) f x
  have w := sumScore P ∅ (notMem_empty t) f x
  have h0 : moment M ∅ x (fun z => f (z t)*g (z y)) =
      marg (fun z => P z * f (z t)) ∅ x := by
    refine sum_congr rfl fun z _ => ?_
    dsimp [P,k]; ring
  have z := u x
  change 0 < delta M ∅ t y f g x at z
  rw [delta,oneMoment,h0,← w,moment,← o,sum_mul,sum_mul,sub_pos] at z
  apply z.not_ge
  apply le_of_eq
  refine sum_congr rfl fun b _ => ?_
  rw [mul_right_comm,LawfulSingleton.insert_empty_eq, e b]
  change _ = _ * moment M ∅ x k
  ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem collect (hg : Acyclic G) (hs : ∀ i ∈ X, DSep G {i} {y} Z) : DSep G X {y} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hj
  have h := markov hg M (hs i hi) (nil _)
  rw [cond,cond,div_eq_div_iff (massPos _ _ _) (massPos _ _ _),singleton_union,
    singleton_union,singleton_union] at h
  exact sub_eq_zero.mpr h

theorem shut (hg : Acyclic G) (h : DSep G {t} {y} B)
    (hn : m ∉ B) (ht : m ≠ t) (hy : y ≠ m)
    (hs : ∀ i ∈ ancestors G ({t} ∪ {y} ∪ insert m B), m ∉ G i)
    (hc : ∀ p ∈ G m, DSep G {p} {y} B) : DSep G {t} {y} (insert m B) := by
  let U := ancestors G ({t} ∪ {y} ∪ insert m B)
  have tip : Tip G U m := ⟨ancSelf _ _ (by simp),fun _ hi => paClosed G _ hi,hs⟩
  obtain ⟨_,e⟩ := ancShrink rfl tip
  have q : DSep G ({t} ∪ G m) {y} B := collect hg fun i hi => by
    rcases mem_union.mp hi with hi|hi
    · rwa [mem_singleton.mp hi]
    · exact hc i hi
  have u : Painting G U {t} {y} (insert m B) := by
    apply grow tip (.inr (mem_insert_self _ _))
    rw [e,erase_eq_of_notMem (show m ∉ ({t} : Finset ι) by simp [ht]),
        erase_eq_of_notMem (show m ∉ ({y} : Finset ι) by simp [Ne.symm hy]),erase_insert hn]
    rw [show ({t} ∪ {y} ∪ insert m B).erase m ∪ G m =
        ({t} ∪ G m) ∪ {y} ∪ B by
          ext i
          by_cases he : i = m
          · simp [he,ht,Ne.symm hy,hn]
          · simp [he]; tauto]
    exact ofSep q
  exact paintSep u Subset.rfl

theorem inside (hc : ∀ i ∈ L, G i ⊆ L) (hu : X ⊆ L) : ancestors G X ⊆ L := by
  intro i hi
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
  suffices ∀ {k}, Reaches G i k → k ∈ L → i ∈ L from this p (hu hj)
  intro k e
  induction e with
  | refl => exact id
  | tail _ q ih => exact fun hk => ih (hc _ hk q)

theorem useFixed (hg : Acyclic G) (hc : ∀ i ∈ L, G i ⊆ L)
    (hyl : y ∈ L) (htl : t ∈ L) (hbl : B ⊆ L)
    (hm : m ∉ L) (hp : G m ⊆ L) (f : Fixed G L B m t y) :
    (∀ p ∈ G m, Null G L B t p) ∨ (∀ q ∈ G m, DSep G {q} {y} (B ∪ {t})) := by
  by_cases h : ∀ q ∈ G m, DSep G {q} {y} (B ∪ {t})
  · exact .inr h
  push Not at h
  obtain ⟨q,hq,w⟩ := h
  have u := linkExtend (inside hc (union_subset
    (union_subset (singleton_subset_iff.mpr (hp hq)) (singleton_subset_iff.mpr hyl))
    (union_subset hbl (singleton_subset_iff.mpr htl)))) (singleton hg w)
  exact .inl fun p h' => fixedNull f hm hp (fun e => hm (hbl e))
    (fun e => hm (e.symm ▸ htl)) hyl h' hq u

theorem nullSepSink (hg : Acyclic G) (hc : ∀ i ∈ L, G i ⊆ L)
    (hyl : y ∈ L) (htl : t ∈ L) (hbl : B ⊆ L)
    (ho : ∀ m ∈ B, ∀ i ∈ L, m ∉ G i)
    (ht : t ∉ B) (h : Null G L B t y) : DSep G {t} {y} B := by
  induction B using Finset.induction_on generalizing y L with
  | empty =>
    by_contra e
    exact noLinkEmpty h (linkExtend (inside hc (by simp [insert_subset_iff,htl,hyl])) (singleton hg e))
  | @insert m B hm ih =>
    by_cases hy : y ∈ insert m B
    · exact paintSep (L := univ)
        ⟨fun _ => True,fun _ _ _ => trivial,fun i hi he =>
          (he ((mem_singleton.mp hi).symm ▸ hy)).elim,fun _ _ _ _ _ _ _ _ => Iff.rfl⟩ (subset_univ _)
    have mt : m ≠ t := fun e => ht (mem_insert.mpr (.inl e.symm))
    have my : m ≠ y := fun e => hy (mem_insert.mpr (.inl e.symm))
    have ml := hbl (mem_insert_self _ _)
    have htl' := mem_erase.mpr ⟨Ne.symm mt,htl⟩
    have hyl' := mem_erase.mpr ⟨Ne.symm my,hyl⟩
    have hbl' : B ⊆ L.erase m := fun i hi =>
      mem_erase.mpr ⟨by rintro rfl; contradiction,hbl (mem_insert_of_mem hi)⟩
    have ho' := ho m (mem_insert_self _ _)
    have incl (i) (hi : i ∈ L) : G i ⊆ L.erase m := fun j hj =>
      mem_erase.mpr ⟨by rintro rfl; exact ho' i hi hj,hc i hi hj⟩
    have hc' (i) (hi : i ∈ L.erase m) := incl _ (mem_of_mem_erase hi)
    have sn : ∀ p ∈ B, ∀ i ∈ L.erase m, p ∉ G i :=
      fun p h i hi => ho p (mem_insert_of_mem h) _ (mem_of_mem_erase hi)
    have nt : t ∉ B := fun e => ht (mem_insert_of_mem e)
    have h' : Null G (insert m (L.erase m)) (insert m B) t y := by rwa [insert_erase ml]
    obtain ⟨nh,nf⟩ := h'.shrink (notMem_erase m L) (incl _ ml) hm mt hyl'
    have old := ih hc' hyl' htl' hbl' sn nt nh
    rcases useFixed hg hc' hyl' htl' hbl' (notMem_erase m L) (incl _ ml) nf with e|e
    · have new := shut hg old.symm hm my (Ne.symm mt) (fun i hi => ho' i
        (inside hc (union_subset (by simp [insert_subset_iff,htl,hyl]) hbl) hi))
        (fun p hp => (ih hc' (incl m ml hp) htl' hbl' sn nt (e p hp)).symm)
      exact new.symm
    apply shut hg old hm mt (Ne.symm my)
      (fun i hi => ho' _ (inside hc (union_subset (by simp [insert_subset_iff,htl,hyl]) hbl) hi))
    intro p hp
    by_cases pt : p = t
    · rwa [pt]
    have ne : y ≠ t := by
      rintro rfl
      exact (noSelf (i := y) nt (fair G) (by
        have q := markov hg (fair G) old (nil _)
        rw [cond,cond,div_eq_div_iff (massPos _ _ _) (massPos _ _ _),singleton_union,
          singleton_union] at q
        exact sub_eq_zero.mpr q)).elim
    apply DSep.symm
    apply sepContract hg ne (by simp [Ne.symm pt]) nt _ (.inl old.symm)
    rw [← singleton_union,union_comm]
    exact (e _ hp).symm

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}
variable {B : Finset ι} {t y : ι}

theorem uncutSet {U : Finset ι} (h : U ⊆ Z) (e : DSep (under G U) X Y Z) :
    DSep G X Y Z := by
  induction U using Finset.induction_on generalizing G with
  | empty => rwa [under_empty] at e
  | @insert i U hi ih =>
    have eq : under G (insert i U) = under (under G {i}) U := by
      funext k; ext j; simp [under]; tauto
    rw [eq] at e
    exact uncutCond (h (mem_insert_self _ _)) (ih ((subset_insert i U).trans h) e)

theorem nullSep (hg : Acyclic G) (hc : ∀ i ∈ L, G i ⊆ L)
    (hyl : y ∈ L) (htl : t ∈ L) (hbl : B ⊆ L)
    (ht : t ∉ B) (h : Null G L B t y) : DSep G {t} {y} B := by
  have hs : (under G B).Sub G := fun _ _ e => (mem_sdiff.mp e).1
  apply uncutSet (Subset.rfl : B ⊆ B)
  refine nullSepSink (by obtain ⟨r,hr⟩ := hg; exact ⟨r,fun i j hj => hr i j (hs i hj)⟩) (fun i hi j hj => hc i hi (hs i hj))
    hyl htl hbl (fun i hi j _ e => (mem_sdiff.mp e).2 hi) ht ?_
  intro V _ _ D f hf x
  let K : Device G L V :=
    ⟨D.law.lift hs,D.mass,D.read,D.sq,D.positive,D.total,D.balance,D.blank,D.only⟩
  exact h V K f hf x

theorem leaves (hg : Acyclic G) (hn : m ∉ Z) (hy : y ≠ m)
    (ho : ∀ i ∈ ancestors G ({m} ∪ {y} ∪ Z), m ∉ G i)
    (h : ∀ q ∈ G m, DSep G {q} {y} Z) : DSep G {m} {y} Z := by
  let U := ancestors G ({m} ∪ {y} ∪ Z)
  have tip : Tip G U m := ⟨ancSelf _ _ (by simp),fun _ hi => paClosed G _ hi,ho⟩
  obtain ⟨_,e⟩ := ancShrink rfl tip
  apply paintSep (L := U) _ Subset.rfl
  apply grow tip (.inl (by simp [Ne.symm hy]))
  rw [erase_singleton,empty_union,erase_eq_of_notMem (show m ∉ ({y} : Finset ι)
    by simp [Ne.symm hy]),erase_eq_of_notMem hn,e]
  rw [show ({m} ∪ {y} ∪ Z).erase m ∪ G m = G m ∪ {y} ∪ Z by
    ext i; by_cases hi : i = m
    · simp [hi,Ne.symm hy,hn]
    · simp [hi]; tauto]
  exact ofSep (collect hg h)

/-- In an adjustment formula a terminal covariate must be removable on
at least one side. -/
theorem adjustLeaf (hg : Acyclic G) (h : Adjust G (insert m B) t y)
    (hy : y ∉ insert m B) (hyt : y ≠ t)
    (hn : m ∉ B) (ht : m ≠ t) (hnt : t ∉ B)
    (ho : ∀ i ∈ ancestors G ({m} ∪ {y} ∪ (B ∪ {t})), m ∉ G i) :
    DSep G {t} {m} B ∨ DSep G {m} {y} (B ∪ {t}) := by
  let U := ancestors G ({m} ∪ {y} ∪ (B ∪ {t}))
  have u : {m} ∪ {y} ∪ (B ∪ {t}) ⊆ U := ancSelf G _
  have inc (i) (hi : i ∈ U) : G i ⊆ U.erase m := fun j hj =>
    mem_erase.mpr ⟨by rintro rfl; exact ho i hi hj,paClosed G _ hi hj⟩
  have hp := inc m (u (by simp))
  have hc (i) (hi : i ∈ U.erase m) : G i ⊆ U.erase m := inc _ (mem_of_mem_erase hi)
  have yl : y ∈ U.erase m :=
    mem_erase.mpr ⟨fun e => hy (mem_insert.mpr (.inl e)),u (by simp)⟩
  have tl : t ∈ U.erase m := mem_erase.mpr ⟨Ne.symm ht,u (by simp)⟩
  have bl : B ⊆ U.erase m := fun i hi =>
    mem_erase.mpr ⟨by rintro rfl; contradiction,u (by simp [hi])⟩
  have nf := sameTip h hy hyt hn ht yl
  rcases useFixed hg hc yl tl bl (notMem_erase _ _) hp nf with e|e
  · left
    apply DSep.symm
    refine leaves hg hn (Ne.symm ht) (fun i hi => ho i ?_) (fun p hp' =>
      (nullSep hg hc (hp hp') tl bl hnt (e p hp')).symm)
    apply ancMon _ hi
    exact union_subset (union_subset (singleton_subset_iff.mpr (u (by simp)))
      (singleton_subset_iff.mpr (mem_of_mem_erase tl))) (bl.trans (erase_subset _ _))
  · exact .inr (leaves hg (by simp [hn,ht]) (ne_of_mem_erase yl) ho e)

end Signed

section
open Binary Signed
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y m : Fin n}
variable {B : Finset (Fin n)}

theorem adjustDesc (hg : Acyclic G) (h : Adjust G B t y) (hy : y ∉ B) (ht : t ∉ B)
    (hyt : y ≠ t) (p : t ∈ ancestors G B) :
    ∃ m ∈ B, Reaches G t m ∧
      (DSep G {t} {m} (B.erase m) ∨ DSep G {m} {y} (B.erase m ∪ {t})) := by
  classical
  obtain ⟨b,hb,w⟩ := anc_iff_reaches.mp p
  let U := B.filter (Reaches G t)
  obtain ⟨r,hr⟩ := hg
  have hg : Acyclic G := ⟨r,hr⟩
  obtain ⟨d,hd,mx⟩ := U.exists_max_image r ⟨b,mem_filter.mpr ⟨hb,w⟩⟩
  obtain ⟨db,td⟩ := mem_filter.mp hd
  have dt : d ≠ t := fun e => ht (e ▸ db)
  refine ⟨d,db,td,adjustLeaf hg (by rwa [insert_erase db]) (by rwa [insert_erase db]) hyt
    (notMem_erase _ _) dt (fun e => ht (mem_of_mem_erase e)) ?_⟩
  intro i hi he
  obtain ⟨j,hj,u⟩ := anc_iff_reaches.mp hi
  have z : r d < r j := (hr _ _ he).trans_le (rank_le_reaches hr u)
  rcases mem_union.mp hj with e|e
  · rcases mem_union.mp e with e|e
    · obtain rfl := mem_singleton.mp e
      exact (lt_irrefl _ z)
    · obtain rfl := mem_singleton.mp e
      exact noThrough hg h ht hyt hy db td (u.head he)
  · rcases mem_union.mp e with e|e
    · exact z.not_ge (mx _ (mem_filter.mpr ⟨mem_of_mem_erase e,td.trans (u.head he)⟩))
    · obtain rfl := mem_singleton.mp e
      exact z.not_ge (rank_le_reaches hr td)


end

end Adjustment
namespace Relay

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {A B : Finset ι} {t v y : ι}

variable {U : ι → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

def changeSpace (e : ∀ i, V i ≃ U i) : (∀ i, V i) ≃ (∀ i, U i) where
  toFun x i := e i (x i)
  invFun z i := (e i).symm (z i)
  left_inv := by intro x; funext i; simp
  right_inv := by intro x; funext i; simp

def convertModel (M : Model G V) (e : ∀ i, V i ≃ U i) : Model G U where
  cpt i z u := M.cpt i ((changeSpace e).symm z) ((e i).symm u)
  local_ i z w h := by
    funext a
    rw [M.local_ i ((changeSpace e).symm z) ((changeSpace e).symm w)
      (fun j hj => congrArg (e j).symm (h j hj))]
  pos i z u := M.pos _ _ _
  norm i z := ((e i).symm.sum_comp (M.cpt i ((changeSpace e).symm z))).trans (M.norm _ _)

theorem changeValid (e : ∀ i, V i ≃ U i) (hv : SetFormula.Valid G U (.sum A (.mul (.prob A ∅) (.prob {y} (A ∪ {t})))) t y) :
    SetFormula.Valid G V (.sum A (.mul (.prob A ∅) (.prob {y} (A ∪ {t})))) t y := by
  intro M x
  let N := convertModel M e
  let E := changeSpace e
  have eq (z w : ∀ i, V i) (i) : E z i = E w i ↔ z i = w i := (e i).injective.eq_iff
  have ct (z : ∀ i, V i) (i) : N.cpt i (E z) (E z i) = M.cpt i z (z i) := by
    change M.cpt i (E.symm (E z)) ((e i).symm (e i (z i))) = _
    simp
  have mg (P : (∀ i, V i) → ℝ) (Q : (∀ i, U i) → ℝ) (h : ∀ z, Q (E z) = P z)
      (S : Finset ι) (w) : marg P S w = marg Q S (E w) := by
    rw [marg,marg,sum_filter,sum_filter,← E.sum_comp]
    exact sum_congr rfl fun z _ => by simp only [eq,h]
  have pc (S W : Finset ι) (w) : cond M.joint S W w = cond N.joint S W (E w) := by
    have hm := mg M.joint N.joint (fun z => prod_congr rfl fun i _ => ct z i)
    rw [cond,cond,hm,hm]
  have ef : M.effect t y x = N.effect t y (E x) := by
    apply mg
    intro z
    simp only [Model.doJoint,eq,ct]
  rw [ef,← hv N]
  simp only [SetFormula.eval, sum_filter]
  rw [← E.sum_comp]
  exact sum_congr rfl fun z _ => by simp only [eq,pc]

end Relay

section Finale
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B J : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}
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

private theorem do_sink (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (nt : a ∉ ancestors G (A.erase a)) (w : Vec n m) :
    marg (M.doJoint {a} w) A w = marg M.joint (A.erase a) w := by
  rw [← marg_no_source hG M nt]
  rw [marg,sum_filter,marg,sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases eq : z a = w a
  · have c : (∀ j ∈ A,z j = w j) ↔ (∀ j ∈ A.erase a,z j = w j) := by
      exact ⟨fun h j hj => h j (mem_of_mem_erase hj),fun h j hj => by
        by_cases ja : j = a
        · rwa [ja]
        exact h _ (mem_erase.mpr ⟨ja,hj⟩)⟩
    split_ifs <;> first | rfl | tauto
  simp [Model.doJoint,eq]

private theorem screened (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (d : DSep G (R 2) {t} (R 3)) : H n G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have h : DSep (under G {t}) {t} {y} ∅ := by
    apply noObsBias hg ty.symm
    intro M x
    rw [← hv (fun _ => 2) M x,eval_score hr,score,splitSum ab]
    symm
    refine Eq.trans ?_ (total M (disjoint_singleton_right.mpr ya) (disjoint_singleton_right.mpr ta) x)
    refine sum_congr rfl fun z _ => ?_
    rw [union_comm (R 2) {t},singleton_union]
    have e := total M ab.symm (disjoint_singleton_right.mpr tb) z
    rw [union_comm (R 3) {t}] at e
    simp only [markov hg M d] at e
    rw [← e,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    have u := cond_congr M.joint {y} (insert t (R 2)) (fixed_off
      (disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr yb,
        disjoint_insert_right.mpr ⟨tb,ab.symm⟩⟩) hw)
    rw [u,← mul_assoc,mul_comm (cond M.joint (R 2) _ _)]
  apply GraphCond.Pruned.base
  left
  simp [Crit.sets,C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  exact .inr (.inl ⟨d,h.symm⟩)

private theorem noB (hr : Binding R t y) (hb : R 3 = ∅)
    (ht : t ∉ ancestors G (R 2)) (d : DSep (under G {t}) {y} {t} (R 2)) :
    H n G R := by
  have h : DSep (bar G {t}) {t} (R 2) ∅ := by
    apply marginal_sep
    intro i p h
    have e := root_source (G := bar G {t}) (by simp [bar]) p
    subst i
    obtain ⟨a,ha,f⟩ := anc_iff_reaches.mp h
    have sub : (bar G {t}).Sub G := by intro c; unfold bar; split; exact empty_subset _; exact Subset.rfl
    exact ht (anc_iff_reaches.mpr ⟨_,ha,reaches_sub sub f⟩)
  apply GraphCond.Pruned.base
  left
  simp [Crit.sets,C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  exact .inr (.inr (.inl ⟨d,h.symm,hb.symm ▸ sepEmpty _ _ _⟩))

private theorem adjustOfEmpty (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hb : R 3 = ∅) :
    Adjustment.Signed.Adjust G (R 2) t y := by
  intro V inst dec M x
  let L : SetFormula (Fin n) := .sum (R 2) (.mul (.prob (R 2) ∅) (.prob {y} (R 2 ∪ {t})))
  have h : SetFormula.Valid G (fun _ => Fin (Fintype.card V)) L t y := by
    intro N w
    rw [← hv _ N w,eval_score hr,score,hb,union_empty]
    simp only [L,SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob]
    refine sum_congr rfl fun z _ => ?_
    rw [union_comm (R 2) {t},singleton_union,show cond N.joint ∅ {t} z = 1 by
      simp [cond,div_self (marg_ne N {t} z)],one_mul]
  have e := Relay.changeValid (fun _ => Fintype.equivFin V) h M x
  simp only [SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun z _ => ?_
  have k : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint hg]
  simp only [cond,union_empty,k,div_one]

private theorem noDescEmpty (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (hb : R 3 = ∅) : t ∉ ancestors G (R 2) := by
  obtain ⟨ty,ta,_,ya,_,_⟩ := apart hr
  intro h
  obtain ⟨i,hi,_,e|e⟩ := Adjustment.adjustDesc hg (adjustOfEmpty hg hr hv hb) ya ta ty.symm h
  · exact (red.1 i hi).2 ⟨by rw [hb]; exact (sepEmpty _ _ _).symm,by rwa [erase_eq] at e⟩
  rw [union_comm,singleton_union,erase_eq] at e
  exact (red.1 i hi).1 e.symm

private theorem leafCut (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : a ∈ A) (ah : a ∈ J) (mu : Silent G J A B t a) (st : Stable3 G A B t a)
    (cl : ∀ c ∈ J, ∀ i ∈ G c, i ∉ insert t A → i ∈ J) (ht : t ∈ J) :
    ¬ Reach G a t := by
  intro p
  obtain ⟨r,le⟩ := hg
  have q := reach_under_of_rank le {t} p (fun i hi => Or.inl (by rw [mem_singleton.mp hi]))
  have kill : ∀ v, Reach (under G {t}) a v → v ∈ J → a ≠ v → False := by
    intro v f
    induction f with
    | refl => exact fun _ h => h rfl
    | @tail w v f e ih =>
      intro h _
      obtain ⟨e,nt⟩ := mem_sdiff.mp e
      have ne : a ≠ w := by rintro rfl; exact silent_leaf ⟨r,le⟩ ta tb ab ah mu v h e
      refine ih (cl v h w e ?_) ne
      intro hw
      rcases mem_insert.mp hw with hw|hw
      · exact nt (mem_singleton.mpr hw)
      exact ne (sink3 ⟨r,le⟩ ta ab ha tb st hw f)
  exact kill _ q ht (ne_of_mem_of_not_mem ha ta)

private theorem noSourceStable (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (st : Stable3 G A B t a) (nt : ¬ Reach G a t) :
    a ∉ ancestors G ((insert t A).erase a) := by
  intro h
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp h
  obtain ⟨ne,hj⟩ := mem_erase.mp hj
  rcases mem_insert.mp hj with rfl|hj
  · exact nt p
  exact ne (sink3 hg ta ab ha tb st hj (reach_under_of_no_through {t} p (by
    rintro i hi ⟨u,_⟩
    obtain rfl := mem_singleton.mp hi
    exact nt u))).symm

private theorem adjPositive (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n)) (t : Fin n)
    (z : Vec n m) : 0 < adjusted M A B t z := by
  have p (X Y) (w : Vec n m) : 0 < cond M.joint X Y w :=
    div_pos (positive_margin M _ _) (positive_margin M _ _)
  exact sum_pos (fun _ _ => mul_pos (p _ _ _) (p _ _ _))
    ⟨z,by simp [off]⟩

private theorem stableSep (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : a ∈ A) (st : Stable3 G A B t a) (nt : ¬ Reach G a t)
    (d : DSep G B {a} (A \ {a})) : DSep G {t} {a} (A \ {a}) := by
  rw [← erase_eq] at d ⊢
  let z := Binary.nil (Fin n)
  let u := Function.update z a 1
  refine Binary.distinguish hg ta ha (z := u) (by simp [u]) ?_
  intro M
  have at' := ne_of_mem_of_not_mem ha ta
  have nb := disjoint_left.mp ab ha
  have ns := noSourceStable hg ta tb ab ha st nt
  let S := A.erase a
  have fac (w : Vec n 2) : adjusted M A B t w =
      cond M.joint {a} S w * adjusted M S B t w := by
    rw [adjusted,adjusted,mul_sum]
    refine sum_congr rfl fun v h => ?_
    have e := chain M S B a v
    rw [show insert a S = A from insert_erase ha, union_comm S B,markov hg M d.symm] at e
    have eq : cond M.joint {a} S v = cond M.joint {a} S w :=
      cond_congr _ _ _ (fixed_off (by simpa [S,ha] using ab.symm) h)
    rw [e,eq,mul_assoc]
  have iden (w : Vec n 2) :
      ratio3 M A B t a w * cond M.joint {t} A w =
        adjusted M S B t w * marg M.joint ((insert t A).erase a) w / marg M.joint S w := by
    rw [ratio3,do_sink hg M ns,fac,cond,cond,singleton_union,singleton_union,
      show insert a S = A from insert_erase ha]
    have h1 := massPos M A w
    have h2 := massPos M (insert t A) w
    have h3 := massPos M S w
    rw [mul_assoc _ (_ / _) (_ / _),div_mul_div_cancel₀ h2,mul_comm (_ / _) (adjusted _ _ _ _ _),
      mul_assoc,mul_comm (_ / _) (_ / _),div_mul_div_cancel₀ h1,mul_div_assoc]
  have eq : adjusted M S B t u = adjusted M S B t z := by
    unfold adjusted u
    rw [Adjustment.Signed.offUpdate nb]
    refine sum_congr rfl fun w _ => ?_
    have eq (U V : Finset (Fin n)) (h : a ∉ U ∪ V) :
        cond M.joint U V (Function.update w a 1) = cond M.joint U V w :=
      cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
    rw [eq S B (by simp [S,nb]),eq B {t} (by simp [nb,at'])]
  have mg (U : Finset (Fin n)) (h : a ∉ U) : marg M.joint U u = marg M.joint U z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
  have q := iden u
  rw [eq,mg _ (notMem_erase _ _),mg S (notMem_erase _ _),← iden z,
    ← st 2 M z u (fun i h => Function.update_of_ne h _ _)] at q
  have hp : 0 < ratio3 M A B t a z :=
    mul_pos (adjPositive M _ _ _ _) (div_pos (M.marg_doJoint_pos _ _ _) (positive_margin M _ _))
  exact mul_left_cancel₀ hp.ne' q.symm

private theorem allTested (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    (N : Group3 G (insert t (R 2)) t y)
    (cov : ∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c))
    (sep : t ∉ N.H → DSep (under G {t}) {y} {t} (R 2))
    (hn : ¬ ∃ a ∈ N.H ∩ R 2, Silent G N.H (R 2) (R 3) t a) :
    H n G R := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have nt : t ∉ N.H := fun h => hn (hasSilent hg hr hv N h)
  push Not at hn
  have pass (a) (ha : a ∈ R 2) := passOfTensor hg hr hv N nt cov hn ha
  by_cases dt : t ∈ ancestors G (R 3)
  · exact screened hg hr hv (pass_active hg ta tb ab pass dt)
  refine noB hr (pass_upstream hg ta tb ab pass dt red.2) ?_ (sep nt)
  intro p
  obtain ⟨a,ha,q⟩ := anc_iff_reaches.mp p
  exact noForward hg (ne_of_mem_of_not_mem ha ta).symm (pass _ ha) dt q

private theorem reducedEmpty (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (hb : R 3 = ∅) :
    H n G R := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨N,cov,cl,sep⟩ := anyGroup hr red
  apply noB hr hb (noDescEmpty hg hr hv red hb)
  apply sep
  intro ht
  obtain ⟨a,ha,mu⟩ := hasSilent hg hr hv N ht
  obtain ⟨ah,ha⟩ := mem_inter.mp ha
  have st := silent_stable hg ta tb ab cov ah ha mu
  have nt := leafCut hg ta tb ab ha ah mu st cl ht
  have d : DSep G (R 3) {a} (R 2 \ {a}) := by rw [hb]; exact (sepEmpty _ _ _).symm
  exact (red.1 _ ha).2 ⟨d,stableSep hg ta tb ab ha st nt d⟩

theorem necessary_emptyB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hb : R 3 = ∅) : H n G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply GraphCond.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ ?_ rfl
      · intro card M x
        rw [← removal_preserves hg hr i v hin hd, hv card M x]
      · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
        · simpa [remove] using hb
        · change v ∈ R 3 at hin
          simp [hb] at hin
    · refine reducedEmpty hg hr hv ⟨?_,?_⟩ hb
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · simp [hb]

end Finale

namespace Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t y a d : Fin n} {A B J X Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}
private abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

private def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

private noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

-- Polynomial inequalities which can be witnessed separately can also
-- be witnessed simultaneously, including by strictly positive tables.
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


private theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx

private theorem distinct_color (hm : 3 ≤ m) (x y : Fin m) :
    ∃ d : Fin m, d ≠ x ∧ d ≠ y := by
  by_contra hn
  have su : univ ⊆ ({x,y} : Finset (Fin m)) := by
    intro d _
    by_cases h : d = x
    · simp [h]
    exact mem_insert_of_mem (mem_singleton.mpr (by_contra fun e => hn ⟨d,h,e⟩))
  have h := (card_le_card su).trans (card_insert_le x {y})
  simp only [card_univ,Fintype.card_fin,card_singleton] at h
  omega

private theorem single_pole {ι : Type} [DecidableEq ι] (S : Finset ι)
    (f g : ι → ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hn : ∀ i ∈ S, ∀ z, 0 < z → z < 1 → g i z ≠ 0)
    (h : ∀ z, 0 < z → z < 1 → ∑ i ∈ S, f i z / g i z = 0)
    (i : ι) (hi : i ∈ S) (b : ℝ) (hb : g i b = 0)
    (he : ∀ j ∈ S.erase i, g j b ≠ 0) : f i b = 0 := by
  let F (z : ℝ) := ∑ j ∈ S, f j z * ∏ k ∈ S.erase j, g k z
  have hp : Pol F := pol_sum S (fun j x => f j x * ∏ k ∈ S.erase j, g k x)
    (fun j => pol_mul (hf j) (pol_prod _ _ hg))
  have hh : F b = 0 := by
    refine pol_zero hp ?_ b
    intro z hz hz'
    have q := congrArg (· * (∏ j ∈ S, g j z)) (h z hz hz')
    rw [sum_mul,zero_mul] at q
    refine Eq.trans (sum_congr rfl ?_) q
    intro j hj
    rw [← mul_prod_erase _ _ hj, ← mul_assoc, div_mul_cancel₀ _ (hn j hj z hz hz')]
  unfold F at hh
  rw [sum_eq_single_of_mem i hi] at hh
  · exact (mul_eq_zero.mp hh).resolve_right (prod_ne_zero_iff.mpr he)
  intro j _ ne
  rw [prod_eq_zero (mem_erase.mpr ⟨ne.symm,hi⟩) hb,mul_zero]

private noncomputable def skipLaw (a : Fin n) (Q : Tables n m) (w : Vec n m) :=
  ∏ i ∈ univ.erase a, Q i w (w i)

theorem skip_eq (M : Model G (fun _ => Fin m)) (ha : a ∈ A) (w : Vec n m) :
    marg (skipLaw a M.cpt) A w = marg (M.doJoint {a} w) A w := by
  rw [marg_eq_agree,marg_eq_agree]
  apply sum_congr rfl
  intro z hz
  have e := mem_agree.mp hz a ha
  simp [skipLaw, Model.doJoint,e,← erase_eq]

private theorem skip_alg (a : Fin n) (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (skipLaw a P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => skipLaw a (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

private def Safe (K : Graph (Fin n)) (d : Fin n) (X Z : Finset (Fin n)) : Prop :=
  ∃ P : Fin n → Prop, (∀ i ∈ X, P i) ∧
    (∀ c ∈ ancestors K (X ∪ Z), ∀ i ∈ insert c (K c), i ∉ Z →
      ∀ j ∈ insert c (K c), j ∉ Z → (P i ↔ P j)) ∧
    (d ∈ ancestors K (X ∪ Z) → ∀ i ∈ insert d (K d), i ∉ Z → ¬ P i)

private def Twin (d : Fin n) (P Q : Tables n m) :=
    ∀ i, i ≠ d → P i = Q i

private theorem pairedSupport {j : Fin n} (h : ¬ Safe G j X Z)
    (x u d : Vec n m) (dv : ∀ i, d i ≠ x i ∧ d i ≠ u i)
    (dif : ∀ i ∉ Z, x i ≠ u i) :
    ∃ P Q : Tables n m, Normal G P ∧ Normal G Q ∧ Twin j P Q ∧
      0 < law P x ∧ 0 < law Q u ∧
      (j ∉ Z → ∀ w, Q j w (x j) = 0) ∧
      ∀ w, (∀ i ∈ X, w i = x i) →
        (∀ i ∈ Z, w i = x i ∨ w i = u i) →
        marg (law Q) (X ∪ Z) w = 0 := by
  classical
  let ok (b : Bool) (i : Fin n) (w : Vec n m) (v : Fin m) :=
    v = d i ∨ ((b = true ∨ i ≠ j) ∧ v = x i ∧ ∀ j ∈ G i, w j = x j) ∨
      (v = u i ∧ ∀ j ∈ G i, w j = u j)
  let f (b : Bool) (i w v) : ℝ := if ok b i w v then 1 else 0
  let c (b : Bool) (i w) := ∑ v, f b i w v
  let P (b : Bool) : Tables n m := fun i w v => f b i w v / c b i w
  have nn (b i w v) : 0 ≤ f b i w v := by unfold f; split <;> simp
  have cp (b i w) : 0 < c b i w := by
    apply lt_of_lt_of_le _ (single_le_sum (f := f b i w) (fun _ _ => nn _ _ _ _) (mem_univ (d i)))
    simp [f,ok]
  have norm (b) : Normal G (P b) := by
    refine ⟨?_,fun i w v => div_nonneg (nn _ _ _ _) (cp _ _ _).le,?_⟩
    · intro i w z he
      have e : f b i w = f b i z := by
        funext v
        have eq (s : Vec n m) : (∀ j ∈ G i, w j = s j) ↔ (∀ j ∈ G i, z j = s j) :=
          forall₂_congr fun j hj => by rw [he j hj]
        simp only [f,ok,eq]
      funext v
      simp only [P,c,e]
    · intro i z
      simp only [P,← sum_div]
      exact div_self (cp _ _ _).ne'
  have pos (b w) (h : ∀ i, ok b i w (w i)) : 0 < law (P b) w :=
    prod_pos fun i _ => div_pos (by simp [f,h]) (cp _ _ _)
  refine ⟨P true,P false,norm _,norm _,?_,pos _ x (fun i => Or.inr (Or.inl ⟨Or.inl rfl,rfl,fun _ _ => rfl⟩)),
    pos _ u (fun i => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)),?_,?_⟩
  · intro i ne
    funext z v
    simp [P,c,f,ok,ne]
  · intro hj w; simp [P,f,ok,(dv j).1.symm,dif j hj]
  intro w hx hz
  rw [marg_eq_agree]
  refine sum_eq_zero fun v hv => ?_
  have vw := mem_agree.mp hv
  have xx (i) (hi : i ∈ X) := (vw i (mem_union_left _ hi)).trans (hx i hi)
  by_contra hn
  have fits (i) : ok false i v (v i) := by
    by_contra he
    exact hn (prod_eq_zero (mem_univ i) (by simp [P,f,he]))
  have nd : ∀ i ∈ ancestors G (X ∪ Z), v i ≠ d i := by
    apply back_prop
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rw [xx i h]; exact (dv i).1.symm
      rw [vw i (mem_union_right _ h)]
      exact (hz i h).elim (fun e => e.symm ▸ (dv i).1.symm) (fun e => e.symm ▸ (dv i).2.symm)
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2.2 _ hj]; exact (dv j).1.symm
    rw [h.2 _ hj]; exact (dv j).2.symm
  apply h
  refine ⟨(fun i => i ∈ X ∨ (i ∉ Z ∧ v i = x i)), fun i hi => .inl hi, ?_, ?_⟩
  case refine_2 =>
    intro hj i hi ni pi
    have e := (fits j).resolve_left (nd j hj)
    have z := e.resolve_left (by simp)
    have u' : v i = u i := (mem_insert.mp hi).elim (fun e => e.symm ▸ z.1) (z.2 i)
    exact dif i ni ((pi.elim (xx i) And.right).symm.trans u')
  intro c hc i hi ni j hj nj
  have step (k) (_hk : k ∈ insert c (G c)) (nk : k ∉ Z) :
      (k ∈ X ∨ (k ∉ Z ∧ v k = x k)) ↔ v k = x k :=
    ⟨fun e => e.elim (xx k) And.right,fun e => Or.inr ⟨nk,e⟩⟩
  dsimp only
  rw [step i hi ni,step j hj nj]
  have all (s : Vec n m) (h : v c = s c ∧ ∀ j ∈ G c, v j = s j) :
      ∀ k ∈ insert c (G c), v k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ hc) with h|h
  · exact iff_of_true (all _ h.2 _ hi) (all _ h.2 _ hj)
  rw [all _ h _ hi,all _ h _ hj]
  exact iff_of_false (dif i ni).symm (dif j nj).symm



private def DuoAlg (f : Tables n m → Tables n m → ℝ) :=
  ∀ P Q U V, Pol (fun s => f (segment P U s) (segment Q V s))

private theorem duoLeft (S : Finset (Fin n)) (x : Vec n m) :
    DuoAlg (fun P _ => marg (law P) S x) := fun _ _ _ _ => alg_margin _ _ _ _
private theorem duoRight (S : Finset (Fin n)) (x : Vec n m) :
    DuoAlg (fun _ Q => marg (law Q) S x) := fun _ _ _ _ => alg_margin _ _ _ _
private theorem duoMul {f g : Tables n m → Tables n m → ℝ} (hf : DuoAlg f) (hg : DuoAlg g) :
    DuoAlg (fun P Q => f P Q * g P Q) := fun _ _ _ _ => pol_mul (hf _ _ _ _) (hg _ _ _ _)
private theorem duoSub {f g : Tables n m → Tables n m → ℝ} (hf : DuoAlg f) (hg : DuoAlg g) :
    DuoAlg (fun P Q => f P Q - g P Q) := by
  intro P Q U V
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q U V) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q U V))

private theorem duoExists (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → Tables n m → ℝ) (hf : ∀ i, DuoAlg (f i))
    (wit : ∀ i ∈ S, ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧ f i P Q ≠ 0) :
    ∃ M N : Model G (fun _ => Fin m), Twin d M.cpt N.cpt ∧ ∀ i ∈ S, f i M.cpt N.cpt ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨M,_⟩ := algebraic_exists (G := G) hm (∅ : Finset ℕ) (fun _ => fun P => marg (law P) ∅ (fun _ => ⟨0,hm⟩))
      (fun _ => alg_margin _ _) (by simp)
    exact ⟨M,M,fun _ _ => rfl,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨M,N,twin,ok⟩ := ih (fun j hj => wit j (mem_insert_of_mem hj))
    obtain ⟨U,V,nu,nv,pair,nzQ⟩ := wit i (mem_insert_self _ _)
    let F (s : ℝ) := ∏ j ∈ S, f j (segment M.cpt U s) (segment N.cpt V s)
    let g (s : ℝ) := f i (segment M.cpt U s) (segment N.cpt V s)
    have pf : Pol F := pol_prod _ _ (fun j => hf j _ _ _ _)
    have pg : Pol g := hf _ _ _ _ _
    have nz : F 0 ≠ 0 := by
      have e (P Q : Tables n m) : segment P Q 0 = P := by funext i w v; simp [segment]
      unfold F; rw [e,e]
      exact prod_ne_zero_iff.mpr ok
    have ng : g 1 ≠ 0 := by
      have e (P Q : Tables n m) : segment P Q 1 = Q := by funext i w v; simp [segment]
      unfold g; rw [e,e]; exact nzQ
    by_contra h
    apply ng
    refine pol_cancel pf pg (pol_zero (pol_mul pf pg) ?_) nz 1
    intro s hs he
    let W (L : Model G (fun _ => Fin m)) (Q : Tables n m) (nq : Normal G Q) : Model G (fun _ => Fin m) := {
      cpt := segment L.cpt Q s
      local_ := by intro i w z e; funext v; simp only [segment,L.local_ i w z e,nq.1 i w z e]
      pos := fun j w v => add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr he) (L.pos _ _ _)) (mul_nonneg hs.le (nq.2.1 _ _ _))
      norm := by
        intro j w
        simp only [segment,sum_add_distrib,← mul_sum,L.norm,nq.2.2]
        ring
    }
    by_contra hn
    apply h
    refine ⟨W M U nu,W N V nv,?_,?_⟩
    · intro k ne; funext w v; simp only [W,segment,pair k ne,twin k ne]
    intro j hj
    rcases mem_insert.mp hj with rfl|hj
    · exact right_ne_zero_of_mul hn
    exact prod_ne_zero_iff.mp (show F s ≠ 0 from left_ne_zero_of_mul hn) _ hj

private theorem duoForce (hm : 0 < m) {ι : Type} (S : Finset ι)
    (f : ι → Tables n m → Tables n m → ℝ) (hf : ∀ i, DuoAlg (f i))
    (wit : ∀ i ∈ S, ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧ f i P Q ≠ 0)
    (g : Tables n m → Tables n m → ℝ) (hg : DuoAlg g)
    (h : ∀ M N : Model G (fun _ => Fin m), Twin d M.cpt N.cpt →
      (∀ i ∈ S, f i M.cpt N.cpt ≠ 0) → g M.cpt N.cpt = 0)
    (P Q : Tables n m) (pn : Normal G P) (qn : Normal G Q) (pq : Twin d P Q) : g P Q = 0 := by
  classical
  by_contra hn
  let F : Option ι → Tables n m → Tables n m → ℝ := fun i => i.elim g f
  obtain ⟨M,N,tw,e⟩ := duoExists (G := G) (d := d) hm (insert none (S.image some)) F
    (by intro i; cases i; exact hg; exact hf _) (by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact ⟨P,Q,pn,qn,pq,hn⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact wit j hj)
  exact e none (mem_insert_self _ _) (h M N tw fun i hi => e (some i)
    (mem_insert_of_mem (mem_image_of_mem _ hi)))
private theorem distinguishD (hm : 3 ≤ m) 
    (red : ∀ i ∈ B, ¬ Safe G d {i} (B \ {i}))
    (x z : Vec n m) (hz : z ∈ (off B x).erase x) :
    ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧
      marg (law P) B x * marg (law Q) B z -
      marg (law P) B z * marg (law Q) B x ≠ 0 := by
  classical
  obtain ⟨ne,hz⟩ := mem_erase.mp hz
  simp only [off,mem_filter,mem_univ,true_and] at hz
  obtain ⟨i,hi,ei⟩ : ∃ i ∈ B, x i ≠ z i := by
    by_contra hn
    apply ne
    funext i
    by_cases h : i ∈ B
    · exact Eq.symm (by_contra fun e => hn ⟨i,h,e⟩)
    exact hz i h
  let u : Vec n m := fun j => if j ∈ B then z j else
    (distinct_color hm (x j) (x j)).choose
  let v : Vec n m := fun j => (distinct_color hm (x j) (u j)).choose
  have hu (j) (hj : j ∈ B) : u j = z j := ite_eq_left hj
  have dif (j) (hj : j ∉ (B \ {i})) : x j ≠ u j := by
    by_cases h : j ∈ B
    · have e : j = i := by simp at h hj; tauto
      subst j; rw [hu _ h]; exact ei
    unfold u; rw [ite_eq_right h]
    exact (distinct_color hm _ _).choose_spec.1.symm
  obtain ⟨P,Q,pn,qn,pq,px,pu,_,zero⟩ := pairedSupport (red i hi) x u v
    (fun _ => (distinct_color hm _ _).choose_spec) dif
  have h := zero x (fun _ _ => rfl) (fun _ _ => .inl rfl)
  rw [singleton_union,← erase_eq,insert_erase hi] at h
  refine ⟨P,Q,pn,qn,pq,?_⟩
  rw [h,mul_zero,sub_zero,marg_congr (law Q) B (z := z) (z' := u)
    (fun j hj => (hu _ hj).symm)]
  exact (mul_pos (normal_law pn px _) (normal_law qn pu _)).ne'


private theorem forbidSafe (h : ¬ DSep G A {t} B) (ht : t ∈ ancestors G B)
    (tb : t ∉ B) : ¬ Safe G t A B := by
  rintro ⟨P,pa,cl,no⟩
  have sub : {t} ⊆ ancestors G (A ∪ B) := by
    apply singleton_subset_iff.mpr
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp ht
    exact anc_iff_reaches.mpr ⟨_,mem_union_right _ hb,p⟩
  apply h
  apply sep_coloring P pa (by simpa using no (singleton_subset_iff.mp sub) t (mem_insert_self _ _) tb)
  intro c hc
  apply cl
  apply Adjustment.ancMon _ hc
  rw [union_right_comm]
  exact union_subset (seed_mem_ancestors _ _) sub

private theorem allNear (ht : t ∈ ancestors G B) (tb : t ∉ B)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i})) :
    ∀ i ∈ B, ¬ Safe G t {i} (B \ {i}) := by
  intro i hi
  rintro ⟨P,pa,cl,no⟩
  rw [singleton_union,← erase_eq,insert_erase hi] at cl no
  rw [erase_eq] at cl no
  apply red i hi
  apply DSep.symm
  refine sep_coloring P pa (by simpa using no ht t (mem_insert_self _ _) (by simp [tb])) ?_
  intro c hc
  apply cl
  apply Adjustment.ancMon _ hc
  rw [union_right_comm,singleton_union,← erase_eq,insert_erase hi]
  exact union_subset (seed_mem_ancestors _ _) (singleton_subset_iff.mpr ht)

private noncomputable def det (B : Finset (Fin n)) (x : Vec n m) (P Q : Tables n m)
    (f : Tables n m → ℝ) :=
  f P * marg (law Q) B x - f Q * marg (law P) B x

private noncomputable def term (A B : Finset (Fin n)) (t a : Fin n)
    (P Q : Tables n m) (x u : Vec n m) :=
  det B x P Q (fun W => marg (law W) (A ∪ B) x) *
  det B x P Q (fun W => marg (skipLaw a W) (insert t A) x) *
  det B x P Q (fun W => marg (law W) (insert t A) u) *
  det B x P Q (fun W => marg (law W) (insert t B) x)

private theorem termAlg (A B : Finset (Fin n)) (t a : Fin n) (x u : Vec n m) :
    DuoAlg (fun P Q => term A B t a P Q x u) := by
  have h (f : Tables n m → ℝ) (hf : Algebraic f) : DuoAlg (fun P Q => det B x P Q f) :=
    duoSub (duoMul (show DuoAlg (fun P _ => f P) from fun _ _ _ _ => hf _ _) (duoRight _ _))
      (duoMul (show DuoAlg (fun _ Q => f Q) from fun _ _ _ _ => hf _ _) (duoLeft _ _))
  exact duoMul (duoMul (duoMul (h _ (alg_margin _ _)) (h _ (skip_alg _ _ _)))
    (h _ (alg_margin _ _))) (h _ (alg_margin _ _))


private theorem mixedSkip (M N : Model G (fun _ => Fin m)) (tw : Twin t M.cpt N.cpt)
    (ta : t ≠ a) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) :
    skipLaw a (mixedTable M N t s hs he).cpt =
      fun z => blend s (skipLaw a M.cpt z) (skipLaw a N.cpt z) := by
  funext z
  let L := mixedTable M N t s hs he
  let rest (K : Model G (fun _ => Fin m)) := ∏ i ∈ (univ.erase a).erase t, K.cpt i z (z i)
  have e (K : Model G (fun _ => Fin m)) :
      skipLaw a K.cpt z = K.cpt t z (z t) * rest K :=
    (mul_prod_erase _ (fun i => K.cpt i z (z i)) (mem_erase.mpr ⟨ta,mem_univ _⟩)).symm
  have hm : rest L = rest M := prod_congr rfl fun i hi => by simp [L,mixedTable,ne_of_mem_erase hi]
  have hn' : rest N = rest M := prod_congr rfl fun i hi => by rw [tw i (ne_of_mem_erase hi)]
  change skipLaw a L.cpt z = _
  rw [e L,e M,e N,hm,hn']
  simp only [L,mixedTable,ite_true,blend]
  ring

private theorem pole3 (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (ha : a ∈ A)
    (st : Stable3 G A B t a) (M N : Model G (fun _ => Fin m)) (tw : Twin t M.cpt N.cpt)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (dist : ∀ z ∈ (off B x).erase x,
      marg M.joint B x * marg N.joint B z - marg M.joint B z * marg N.joint B x ≠ 0) :
    term A B t a M.cpt N.cpt x u = term A B t a M.cpt N.cpt u x := by
  classical
  let p := marg M.joint
  let l := marg N.joint
  let v (z : Vec n m) := Function.update z a (u a)
  let r (S z s) := p S z + s * l S z
  let k (z : Vec n m) (s : ℝ) := marg (skipLaw a M.cpt) (insert t A) z +
    s * marg (skipLaw a N.cpt) (insert t A) z
  let d (z : Vec n m) := r B z
  let f (z : Vec n m) (s : ℝ) :=
    (r (A ∪ B) z s * k x s * r (insert t A) u s -
      r (A ∪ B) (v z) s * k u s * r (insert t A) x s) * r (insert t B) z s
  have pos (S z) : 0 < p S z := positive_margin M _ z
  have pos' (S z) : 0 < l S z := positive_margin N _ z
  have hv (z) : (∀ i ∈ insert t B, v z i = z i) := by
    intro i hi
    exact Function.update_of_ne (ne_of_mem_of_not_mem hi (show a ∉ insert t B by
      simp [ne_of_mem_of_not_mem ha ht,disjoint_left.mp ab ha])) _ _
  have same (S : Finset (Fin n)) (hs : S ⊆ insert t B) (z s) :
      r S (v z) s = r S z s := by
    unfold r p l
    have eq := fun i hi => hv z i (hs hi)
    rw [marg_congr M.joint _ eq,marg_congr N.joint _ eq]
  have vb (z s) := same B (subset_insert _ _) z s
  have vt (z s) := same _ Subset.rfl z s
  have vx : v x = u := by
    funext i
    by_cases h : i = a
    · simp [v,h]
    exact (Function.update_of_ne h _ _).trans (e i h).symm
  have h (s) (ps : 0 < s) (_ : s < 1) :
      (∑ z ∈ off B x, f z s / d z s) = 0 := by
    have dn : 0 < 1 + s := by positivity
    have lo : 0 ≤ s / (1+s) := by positivity
    have up : s / (1+s) ≤ 1 := (div_le_one dn).mpr (by linarith)
    let W := mixedTable M N t (s/(1+s)) lo up
    have bl (p q : ℝ) : blend (s/(1+s)) p q = (p + s*q) / (1+s) := by
      unfold blend
      apply (eq_div_iff dn.ne').mpr
      rw [add_mul, mul_right_comm (s / _) _ (1+s), div_mul_cancel₀ _ dn.ne',
        mul_right_comm (1-_) _ (1+s),sub_mul, div_mul_cancel₀ _ dn.ne']
      ring
    have eq (S z) : marg W.joint S z = r S z s / (1+s) := by
      rw [mixedLaw M N t _ lo up tw,margBlend,bl]
    have kd (z) : marg (W.doJoint {a} z) (insert t A) z = k z s / (1+s) := by
      rw [← skip_eq W (mem_insert_of_mem ha),mixedSkip M N tw (ne_of_mem_of_not_mem ha ht).symm,
        margBlend,bl]
    have step (z) (hz : z t = x t) :
        cond W.joint A B z * cond W.joint B {t} z =
         r (A ∪ B) z s / r B z s * (r (insert t B) z s / r {t} x s) := by
      have ew : ∀ i ∈ ({t} : Finset (Fin n)), z i = x i := by simpa
      rw [cond,cond,marg_congr W.joint _ ew,union_comm B {t},singleton_union,eq,eq,eq,eq,
        div_div_div_cancel_right₀ dn.ne', div_div_div_cancel_right₀ dn.ne']
    have q := st m W x u e
    rw [ratio3,ratio3,← mul_div_assoc,← mul_div_assoc,div_eq_div_iff (massPos W _ _) (massPos W _ _),
      kd,kd,eq,eq] at q
    simp only [← mul_div_assoc,div_mul_eq_mul_div,div_left_inj₀ dn.ne'] at q
    unfold adjusted at q
    rw [← vx,Adjustment.Signed.offUpdate (disjoint_left.mp ab ha)] at q
    change _ = (∑ z ∈ off B x, cond W.joint A B (v z) * cond W.joint B {t} (v z)) *
        k (v x) s * r (insert t A) x s at q
    rw [vx] at q
    simp only [sum_mul] at q
    have nz : r {t} x s ≠ 0 := (add_pos (pos _ _) (mul_pos ps (pos' _ _))).ne'
    refine Eq.trans ?_ (show (_ - _) * r {t} x s = 0 from mul_eq_zero.mpr (Or.inl (sub_eq_zero.mpr q)))
    rw [← sum_sub_distrib,sum_mul]
    apply sum_congr rfl
    intro z hz
    have zt := memOff3 hz t tb
    rw [step z zt,step (v z) ((hv z _ (mem_insert_self _ _)).trans zt),vb,vt]
    unfold f d
    simp only [div_eq_mul_inv]
    generalize r (A ∪ B) z s = c, r (A ∪ B) (v z) s = c', (r B z s)⁻¹ = b,
      r (insert t B) z s = g, k x s = m₁, k u s = m₂, r (insert t A) u s = n₁,
      r (insert t A) x s = n₂
    conv_lhs => rw [← mul_one ((c * m₁ * n₁ - c' * m₂ * n₂) * g * b),← inv_mul_cancel₀ nz]
    ring
  have lin (r w : ℝ) : Pol (fun z => r + z*w) := by
    refine ⟨1,fun _ => ⟨_,deg_const 0 w,?_⟩⟩
    intro z; ring
  let b := -(p B x / l B x)
  have bx := (pos' B x).ne'
  have db : d x b = 0 := by simp [d,r,b,neg_mul,div_mul_cancel₀ _ bx]
  have ne (z) (hz : z ∈ (off B x).erase x) : d z b ≠ 0 := by
    intro zero
    apply dist z hz
    change p B x * l B z - p B z * l B x = 0
    have v := congrArg (· * l B x) zero
    simp only [d,r,b,add_mul,neg_mul,zero_mul,mul_right_comm (_ / _) _ (l B x),
      div_mul_cancel₀ _ bx] at v
    linarith
  have fp (z) : Pol (f z) := by
    have c (z w u) : Pol (fun s => r (A ∪ B) z s * k w s * r (insert t A) u s) :=
      pol_mul (pol_mul (lin _ _) (lin _ _)) (lin _ _)
    have neg := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) (c (v z) u x)
    apply pol_mul _ (show Pol (r (insert t B) z) from lin _ _)
    simpa only [sub_eq_add_neg,neg_one_mul] using pol_add (c z x u) neg
  have zero := single_pole _ f d fp (fun _ => lin _ _)
    (fun z _ s ps _ => (add_pos (pos _ _) (mul_pos ps (pos' _ _))).ne') h x
    (by simp [off]) b db ne
  have de (w : Vec n m) (he : ∀ i ∈ B, w i = x i) (f : Tables n m → ℝ) :
      det B w M.cpt N.cpt f = (f M.cpt + b * f N.cpt) * l B x := by
    change f _ * marg N.joint B w - f _ * marg M.joint B w = _
    rw [marg_congr N.joint _ he,marg_congr M.joint _ he]
    unfold b
    rw [add_mul,mul_right_comm (-(_ / _)) _ (l B x),neg_mul,div_mul_cancel₀ _ bx]
    unfold p l; ring
  have ue : ∀ i ∈ B, u i = x i := fun i hi => e _ (ne_of_mem_of_not_mem hi (disjoint_left.mp ab ha))
  unfold term
  simp only [de x (fun _ _ => rfl),de u ue]
  change r (A ∪ B) x b * _ * (k x b * _) * (r (insert t A) u b * _) * (r (insert t B) x b * _) =
    r (A ∪ B) u b * _ * (k u b * _) * (r (insert t A) x b * _) * (r (insert t B) u b * _)
  rw [← vx,vt,vx]
  unfold f at zero
  rw [vx] at zero
  linarith only [congrArg (· * (l B x)^4) zero]
private theorem double_table {k : ℕ} {P : Tables n m} {Q : Tables n k}
    {L : Tables n m} {R : Tables n k}
    (np : Normal G P) (nq : Normal G Q) (nl : Normal G L) (nr : Normal G R)
    (a : Fin n) (pl : Twin d P L) (qr : Twin d Q R) :
    ∃ W U : Tables n (Fintype.card (Fin m × Fin k)), Normal G W ∧ Normal G U ∧ Twin d W U ∧
      (∀ S x z, marg (law W) S (zipV x z) = marg (law P) S x * marg (law Q) S z) ∧
      (∀ S x z, marg (skipLaw a W) S (zipV x z) = marg (skipLaw a P) S x * marg (skipLaw a Q) S z) ∧
      (∀ S x z, marg (skipLaw a U) S (zipV x z) = marg (skipLaw a L) S x * marg (skipLaw a R) S z) ∧
      (∀ S x z, marg (law U) S (zipV x z) = marg (law L) S x * marg (law R) S z) := by
  let W (P : Tables n m) (Q : Tables n k) (i : Fin n) (z : Fin n → Zip m k) (v : Zip m k) :=
    P i (fstV z) ((zipVal m k).symm v).1 * Q i (sndV z) ((zipVal m k).symm v).2
  have both (P : Tables n m) (Q : Tables n k) (np : Normal G P) (nq : Normal G Q) :
      Normal G (W P Q) ∧ ∀ S x z, marg (law (W P Q)) S (zipV x z) = marg (law P) S x * marg (law Q) S z := by
    refine ⟨⟨?_,fun _ _ _ => mul_nonneg (np.2.1 _ _ _) (nq.2.1 _ _ _),?_⟩,?_⟩
    · intro i z w e
      funext v
      unfold W
      rw [np.1 i (fstV z) (fstV w) (by intro j hj; simp [fstV,e _ hj]),
        nq.1 i (sndV z) (sndV w) (by intro j hj; simp [sndV,e _ hj])]
    · intro i z
      unfold W
      rw [zipOne,np.2.2,nq.2.2,mul_one]
    intro S x z
    have eq : law (W P Q) = fun w => law P (fstV w) * law Q (sndV w) := by
      funext w
      simp only [law,W,prod_mul_distrib,fstV,sndV]
    rw [eq,zipSum,fz,sz]
  
  have sk (P : Tables n m) (Q : Tables n k) (S x z) :
      marg (skipLaw a (W P Q)) S (zipV x z) = marg (skipLaw a P) S x * marg (skipLaw a Q) S z := by
    have eq : skipLaw a (W P Q) = fun w => skipLaw a P (fstV w) * skipLaw a Q (sndV w) := by
      funext w
      simp only [skipLaw,W,prod_mul_distrib,fstV,sndV]
    rw [eq,zipSum,fz,sz]
  refine ⟨_,_,(both P Q np nq).1,(both L R nl nr).1,?_,(both P Q np nq).2,sk P Q,sk L R,(both L R nl nr).2⟩
  intro i ne; funext z v; simp [W,pl i ne,qr i ne]

private theorem identity3 (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (ha : a ∈ A)
    (hs : Stable3 G A B t a) (dt : t ∈ ancestors G B)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i}))
    (hm : 3 ≤ m) (P Q : Tables n m) (np : Normal G P) (nq : Normal G Q) (tw : Twin t P Q)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    term A B t a P Q x u = term A B t a P Q u x := by
  apply sub_eq_zero.mp
  apply duoForce (G := G) (d := t) (by omega : 0 < m) ((off B x).erase x)
    (fun z U V => marg (law U) B x * marg (law V) B z - marg (law U) B z * marg (law V) B x)
    _ (distinguishD hm (allNear dt tb red) x)
    (fun U V => term A B t a U V x u - term A B t a U V u x)
    (duoSub (termAlg _ _ _ _ _ _) (termAlg _ _ _ _ _ _)) _ P Q np nq tw
  · intro z
    exact duoSub (duoMul (duoLeft _ _) (duoRight _ _)) (duoMul (duoLeft _ _) (duoRight _ _))
  intro M N mn dist
  exact sub_eq_zero.mpr (pole3 ht tb ab ha hs M N mn x u e dist)

private theorem residue (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B) (ha : a ∈ A)
    (hs : Stable3 G A B t a) (dt : t ∈ ancestors G B)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i})) (nt : ¬ DSep G A {t} B)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    marg M.joint (A ∪ B) x * (marg (M.doJoint {a} x) (insert t A) x * marg M.joint (insert t A) u) =
    marg M.joint (A ∪ B) u * (marg (M.doJoint {a} u) (insert t A) u * marg M.joint (insert t A) x) := by
  let w : Vec n 4 := fun _ => 0
  let z : Vec n 4 := fun i => if i ∈ B then 0 else 1
  obtain ⟨P,Q,np,nq,pq,px,pu,qt,zero⟩ := pairedSupport (forbidSafe nt dt tb) w z (fun _ => 3)
    (by intro i; simp [w,z]; split <;> decide)
    (by intro i ni; simp only [w,z,ite_eq_right ni]; decide)
  have qb : 0 < marg (law Q) B w := by
    rw [marg_congr (law Q) B (z := w) (z' := z) (by intro i hi; exact (ite_eq_left hi).symm)]
    exact normal_law nq pu _
  have qa := zero w (fun _ _ => rfl) (fun _ _ => .inl rfl)
  have q0 (S : Finset (Fin n)) : marg (law Q) (insert t S) w = 0 := by
    rw [marg_eq_agree]
    exact sum_eq_zero fun v hv => prod_eq_zero (mem_univ t)
      ((congrArg (Q t v) (mem_agree.mp hv _ (mem_insert_self _ _))).trans (qt tb v))
  have qs : marg (skipLaw a Q) (insert t A) w = 0 := by
    rw [marg_eq_agree]
    exact sum_eq_zero fun v hv => prod_eq_zero
      (mem_erase.mpr ⟨(ne_of_mem_of_not_mem ha ht).symm,mem_univ _⟩)
      ((congrArg (Q t v) (mem_agree.mp hv _ (mem_insert_self _ _))).trans (qt tb v))
  have ps : 0 < marg (skipLaw a P) (insert t A) w := by
    apply marg_pos (fun v => prod_nonneg fun i _ => np.2.1 _ _ _)
    exact prod_pos fun i hi => lt_of_le_of_ne (np.2.1 _ _ _) (fun h =>
      px.ne' (prod_eq_zero (mem_univ i) h.symm))
  have nm : Normal G M.cpt := ⟨M.local_,fun _ _ _ => (M.pos _ _ _).le,M.norm⟩
  obtain ⟨U,V,nu,nv,uv,um,us,vs,vm⟩ := double_table np nm nq nm a pq (fun _ _ => rfl)
  have hm : 3 ≤ Fintype.card (Fin 4 × Fin m) := by
    have pos := (x t).isLt
    simp; omega
  have h := identity3 ht tb ab ha hs dt red hm U V nu nv uv (zipV w x) (zipV w u)
    (fun i hi => by simp [zipV,e i hi])
  let C := marg (law P) (A ∪ B) w * marg (skipLaw a P) (insert t A) w *
    marg (law P) (insert t A) w * marg (law P) (insert t B) w *
    (marg (law Q) B w * marg M.joint B x)^4 * marg M.joint (insert t B) x
  have cp : 0 < C := mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
    (normal_law np px _) ps) (normal_law np px _)) (normal_law np px _))
      (pow_pos (mul_pos qb (positive_margin M _ _)) _)) (positive_margin M _ _)
  have ex (v : Vec n m) (hv : ∀ i, i ≠ a → v i = x i) (l : Vec n m) :
      term A B t a U V (zipV w v) (zipV w l) =
      marg M.joint (A ∪ B) v * (marg (M.doJoint {a} v) (insert t A) v *
        marg M.joint (insert t A) l) * C := by
    have eq (S : Finset (Fin n)) (hs : S ⊆ insert t B) :
        marg (law M.cpt) S v = marg M.joint S x := marg_congr _ _ fun i hi =>
      hv _ (ne_of_mem_of_not_mem (hs hi) (by simp [ne_of_mem_of_not_mem ha ht,disjoint_left.mp ab ha]))
    simp only [term,det,um,vm,us,vs,qa,q0,qs,zero_mul,sub_zero,
      eq B (subset_insert _ _),eq _ Subset.rfl,skip_eq M (mem_insert_of_mem ha)]
    unfold C
    change _ = marg (law M.cpt) _ _ * (marg _ _ _ * marg (law M.cpt) _ _) * _
    ring
  rw [ex x (fun _ _ => rfl),ex u e] at h
  exact mul_right_cancel₀ cp.ne' h

private theorem noReach (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : a ∈ A) (hs : Stable3 G A B t a) (dt : t ∈ ancestors G B)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i})) (nt : ¬ DSep G A {t} B) :
    ¬ Reach G a t := by
  intro p
  obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp dt
  have ne : a ≠ j := (ne_of_mem_of_not_mem hj (disjoint_left.mp ab ha)).symm
  let J := bar G {a}
  have sub : J.Sub G := by intro i; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  have ac := acyclic_subgraph hg sub
  obtain ⟨M,x,d,h⟩ := binary_copy J a
  let u := Function.update (x 0) a (x 1 a)
  have q := residue ht tb ab ha hs dt red nt (M.lift sub) (x 0) u
    (fun _ h => Function.update_of_ne h _ _)
  let S := A ∪ B
  let L := insert t A
  have root (K : Finset (Fin n)) (h : a ∈ K) (z : Vec n 2) :
      marg (M.lift sub).joint K z = M.cpt a z (z a) * marg (M.doJoint {a} z) K z := by
    rw [marg_eq_agree,marg_eq_agree,mul_sum]
    apply sum_congr rfl
    intro w hw
    have e := mem_agree.mp hw a h
    change M.joint w = _
    rw [Model.doJoint,ite_eq_left (by simpa using e),← erase_eq,Model.joint,
      ← mul_prod_erase _ _ (mem_univ a),M.local_ a w z (by simp [J,bar]),e]
  rw [root S (mem_union_left _ ha),root S (mem_union_left _ ha),
    root L (mem_insert_of_mem ha),root L (mem_insert_of_mem ha)] at q
  have eq : marg (M.doJoint {a} (x 0)) S (x 0) = marg (M.doJoint {a} u) S u := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (M.pos a (x 0) (x 0 a)).ne'
      (M.pos a u (u a)).ne') (mul_ne_zero (M.marg_doJoint_pos {a} L (x 0)).ne'
      (M.marg_doJoint_pos {a} L u).ne'))
    change M.cpt a (x 0) (x 0 a) * marg (M.doJoint {a} (x 0)) S (x 0) *
        (marg (M.doJoint {a} (x 0)) L (x 0) * (M.cpt a u (u a) * marg (M.doJoint {a} u) L u)) =
      M.cpt a u (u a) * marg (M.doJoint {a} u) S u *
        (marg (M.doJoint {a} u) L u * (M.cpt a (x 0) (x 0 a) * marg (M.doJoint {a} (x 0)) L (x 0))) at q
    linarith only [q]
  rw [M.doJoint_congr {a} (x0 := u) (x0' := x 1) (by simp [u])] at eq
  have low : (15/16 : ℝ) < marg (M.doJoint {a} (x 0)) S (x 0) := by
    refine (h 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {a} (x 1)) (M.sum_doJoint ac _ _)
    S u (x 1) (fun g => d j (bar_reaches_from hg (p.trans r))
      ((g _ (mem_union_right _ hj)).trans (Function.update_of_ne (Ne.symm ne) _ _)).symm) (h 1)
  linarith

private theorem separated (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (ha : a ∈ A) (hs : Stable3 G A B t a) (dt : t ∈ ancestors G B)
    (red : ∀ i ∈ B, ¬ DSep G {t} {i} (B \ {i})) (nt : ¬ DSep G A {t} B) :
    DSep G B {a} (A \ {a}) := by
  apply sepOne hg
  intro i hi j hj
  have je := mem_singleton.mp hj
  subst j
  rw [← erase_eq]
  have ia := disjoint_right.mp ab hi
  let x := Binary.nil (Fin n)
  let u := Function.update x a 1
  refine Binary.distinguish hg ia ha (z := u) (by simp [u]) ?_
  intro M
  let C (z w : Vec n 2) :=
    marg (M.doJoint {a} z) (insert t A) z * marg M.joint (insert t A) w
  have pos (z w) : 0 < C z w :=
    mul_pos (M.marg_doJoint_pos _ _ _) (positive_margin M _ _)
  have keep (D : Finset (Fin n)) (db : D ⊆ B) (z w : Vec n 2) (h : z ∈ off D w) :
      marg (M.doJoint {a} z) (insert t A) z = marg (M.doJoint {a} w) (insert t A) w ∧
      marg M.joint (insert t A) z = marg M.joint (insert t A) w := by
    have eq := fixed_off ((disjoint_insert_left.mpr ⟨tb,ab⟩).symm.mono_left db) h
    rw [M.doJoint_congr {a} (x0 := z) (x0' := w) (by simpa using eq a (mem_insert_of_mem ha))]
    exact ⟨marg_congr _ _ eq,marg_congr _ _ eq⟩
  have basic (D U : Finset (Fin n)) (db : D ⊆ B) (du : Disjoint D U) (eu : D ∪ U = A ∪ B) :
      marg M.joint U x * C x u = marg M.joint U u * C u x := by
    have nd : a ∉ D := fun h => disjoint_left.mp ab ha (db h)
    rw [← sumMargSet _ du,← sumMargSet M.joint du u,eu,show u = Function.update x a 1 from rfl,
      Adjustment.Signed.offUpdate nd,sum_mul,sum_mul]
    apply sum_congr rfl
    intro z hz
    let v := Function.update z a 1
    have hv : v ∈ off D u := by
      simp only [off,mem_filter,mem_univ,true_and]
      intro k hk
      by_cases e : k = a
      · simp [v,u,e]
      simp [v,u,Function.update_of_ne e,memOff3 hz k hk]
    have q := residue ht tb ab ha hs dt red nt M z v (fun i h => Function.update_of_ne h _ _)
    rw [(keep D db z x hz).1,(keep D db z x hz).2,(keep D db v u hv).1,(keep D db v u hv).2] at q
    exact q
  have p := basic B A Subset.rfl ab.symm (union_comm _ _)
  have q := basic (B.erase i) (insert i A) (erase_subset _ _)
    (disjoint_insert_right.mpr ⟨notMem_erase _ _,ab.symm.mono_left (erase_subset _ _)⟩)
    (by rw [union_insert,← insert_union,insert_erase hi,union_comm])
  rw [cond,cond,singleton_union,div_eq_div_iff (massPos _ _ _) (massPos _ _ _)]
  apply mul_right_cancel₀ (pos x u).ne'
  rw [mul_right_comm,q,mul_assoc _ (marg _ A x),p]
  ring

theorem downstream (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (dt : t ∈ ancestors G (R 3)) : H n G R := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨N,cov,_,sep⟩ := anyGroup hr red
  by_cases sc : DSep G (R 2) {t} (R 3)
  · exact screened hg hr hv sc
  apply allTested hg hr hv red N cov sep
  rintro ⟨a,ha,mu⟩
  obtain ⟨ah,ha⟩ := mem_inter.mp ha
  have st := silent_stable hg ta tb ab cov ah ha mu
  have nb (i) (hi : i ∈ R 3) : ¬ DSep G {t} {i} (R 3 \ {i}) :=
    fun h => red.2 i hi (.inr h)
  have nt := noReach hg ta tb ab ha st dt nb sc
  have d := separated hg ta tb ab ha st dt nb sc
  exact (red.1 _ ha).2 ⟨d,stableSep hg ta tb ab ha st nt d⟩

end Pole

namespace Bridge
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B H Z : Finset (Fin n)}

private def Equal (G : Graph (Fin n)) (y : Fin n) (A B Z : Finset (Fin n)) :=
  ∀ m (M : Model G (fun _ => Fin m)) (x : Vec n m) (g : Fin m → ℝ),
    (∑ z ∈ off A x, cond M.joint A B z *
      (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)) =
    ∑ z ∈ off A x, cond M.joint A Z z *
      (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)

private theorem transfer (hv : Equal G y A B Z)
    (M : Model G (fun _ => Fin m)) (g : Fin m → ℝ)
    (x : ∀ i, Fin m) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) A z = 0) :
    (∑ z ∈ off A x, cond M.joint A B z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) A z /
        marg M.joint A z)) =
    ∑ z ∈ off A x, cond M.joint A Z z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) A z /
        marg M.joint A z) := by
  classical
  let f (w : ∀ i, Fin m) (i : Fin n) := L i w (w i)
  let K (s : ℝ) (w : ∀ i, Fin m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin m) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin m) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) A z
  have expn (s : ℝ) (w : ∀ i, Fin m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin m) :
      marg (fun w => g (w y) * P s w) A z = (1-s)^H.card * q z := by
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
      ∃ N : Model G (fun _ => Fin m), N.joint = P s := by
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
    refine ⟨N,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin m) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  let num (z : Vec n m) (s : ℝ) := (marg (P s) (A ∪ B) z * marg (P s) Z z -
    marg (P s) (A ∪ Z) z * marg (P s) B z) * q z
  let den (z : Vec n m) (s : ℝ) := (marg (P s) B z * marg (P s) Z z) * marg (P s) A z
  have frac (z s) (hs : 0 < s) (he : s ≤ 1) : num z s / den z s =
      cond (P s) A B z * (q z / marg (P s) A z) -
      cond (P s) A Z z * (q z / marg (P s) A z) := by
    obtain ⟨W,e⟩ := ex s hs he
    unfold num den cond
    rw [← e,← div_mul_div_comm,← sub_mul,div_sub_div _ _ (massPos W _ _) (massPos W _ _),mul_comm (marg _ (A ∪ Z) z)]
  have pn (z) : Pol (num z) := by
    have p := pol_mul (pol _ z) (pol _ z) (f := fun s => marg (P s) (A ∪ B) z)
      (g := fun s => marg (P s) Z z)
    have p' := pol_mul (pol _ z) (pol _ z) (f := fun s => marg (P s) (A ∪ Z) z)
      (g := fun s => marg (P s) B z)
    have neg := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) p'
    apply pol_mul _ (show Pol (fun _ => q z) from ⟨0,deg_const 0 _⟩)
    simpa only [sub_eq_add_neg,neg_one_mul] using pol_add p neg
  have h : ∑ z ∈ off A x, num z 1 / den z 1 = 0 := by
    apply interpolate_sum _ num den (fun _ => 0) pn
      (fun z => pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs he
      obtain ⟨N,e⟩ := ex s hs he.le
      have eq := hv m N x g
      rw [e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr he) H.card).ne'
      rw [mul_zero,← sub_eq_zero.mpr eq,← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [frac z s hs he.le,signed]
      ring
    intro z s hs he
    obtain ⟨N,e⟩ := ex s hs he
    unfold den
    rw [← e]
    exact mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [fun z => frac z 1 zero_lt_one le_rfl,ep,sum_sub_distrib,sub_eq_zero] at h
  exact h


private theorem projected (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off A x, cond (wide M).joint A B z * f (core ∘ z)) =
    ∑ z ∈ off A (core ∘ x), cond M.joint A B z * f z := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ B) / r B) * (tagSet Aᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off A x, cond (wide M).joint A B z * g (core ∘ z)) =
      c * ∑ z ∈ off A (core ∘ x), cond M.joint A B z * g z := by
    unfold c
    rw [mul_assoc _ ((tagSet Aᶜ).card : ℝ),← expand_off, mul_sum]
    exact sum_congr rfl fun z _ => by rw [wc,mul_assoc]
  have one := expand (fun _ => 1)
  simp only [mul_one,weights_one _ ab] at one
  rw [expand,← one,one_mul]

private noncomputable def left (H A B : Finset (Fin n)) (P : Test G) :=
  ∑ z ∈ off A P.x, cond P.M.joint A B z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) A z / marg P.M.joint A z)

private theorem identity (hG : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B) (az : Disjoint A Z)
    (hv : Equal G y A B Z) (N : Group3 G A t y) (P : Test G)
    (norm : ∀ a ∈ N.H ∩ A, Center P a) : left N.H A B P = left N.H A Z P := by
  classical
  let M := P.M
  let x := P.x
  let K := P.K
  have loc := P.loc
  have bound := P.bd
  let z : Scene n P.k := fun i => paint n P.k (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n P.k) (v : Colors n P.k) := flag3 N K i (Function.update w i v)
  let g (v : Colors n P.k) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n P.k) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n P.k) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) A v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  have e := transfer hv (wide M) g z N.H L ll (flag3_norm hG N M K
    (fun i hi ia => norm i (mem_inter.mpr ⟨hi,ia⟩)))
    (fun i w v => flag3_bound N bound i _) zero
  let k (w : Fin n → Fin P.k) := ∏ i ∈ N.H, K i w
  have e' (W : Scene n P.k → ℝ) (w : Scene n P.k) :
      g (w y) * W w * ∏ i ∈ N.H, L i w (w i) = W w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n P.k) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) A u / marg (wide M).joint A u =
        marg (fun w => M.joint w * k w) A (core ∘ u) / marg M.joint A (core ∘ u) := by
    have h := wide_marg M A u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected M z ab (fun v => marg (fun w => M.joint w * k w) A v / marg M.joint A v),
    projected M z az (fun v => marg (fun w => M.joint w * k w) A v / marg M.joint A v),zx] at e
  exact e
private theorem pair3 (P Q : Test G) (H : Finset (Fin n)) :
    left H A B (pairTest P Q) = left H A B P * left H A B Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A B z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) A z / marg U.M.joint A z)
  have e (U : Test G) : left H A B U = marg (f U) Aᶜ U.x := by
    unfold left marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) A w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) A (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) A (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g A w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]


private def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (a : Fin n) :=
  ∀ P : Test G, Center P a → left H A B P = 0

private noncomputable def value (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (a : Fin n) (z : Vec n m) :=
  cond M.joint A B z * (marg (M.doJoint {a} z) A z / marg M.joint A z)

private theorem eval (ha : a ∈ A) (M : Model G (fun _ => Fin m))
    (x u : Vec n m) (hu : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off A x, cond M.joint A B z *
      (marg (fun w => if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0)
        A z / marg M.joint A z)) = value M A B a u := by
  classical
  let g (w : Vec n m) := if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0
  have eq : marg g A u = marg (M.doJoint {a} u) A u := by
    simp only [marg_eq_agree]
    apply sum_congr rfl
    intro w hw
    have ww := mem_agree.mp hw
    have hwa : ∀ i ∈ ({a} : Finset (Fin n)), w i = u i := by simpa using ww _ ha
    rw [Model.doJoint,ite_eq_left hwa, show g w = M.joint w / M.cpt a w (w a) from ite_eq_left (fun j h => ww j h)]
    rw [Model.joint, ← prod_sdiff (subset_univ ({a} : Finset (Fin n))), prod_singleton,
      mul_div_cancel_right₀ _ (M.pos _ _ _).ne']

  rw [sum_eq_single_of_mem u (by simpa [off] using hu)]
  · unfold value
    rw [eq]
  intro z hz ne
  have e : marg g A z = 0 := by
    rw [marg_eq_agree]
    refine sum_eq_zero fun w hw => ite_eq_right ?_
    intro h
    apply ne
    funext i
    by_cases hi : i ∈ A
    · exact (mem_agree.mp hw _ hi).symm.trans (h _ hi)
    exact (memOff3 hz i hi).trans (hu i hi).symm
  rw [e,zero_div,mul_zero]

private theorem invariant (hG : Acyclic G) (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A) (mu : Muted G H A B a)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (hx : ∀ i, i ≠ a → u i = x i) :
    value M A B a x = value M A B a u := by
  classical
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
        exact ⟨fun g j hj n e => (h j e).symm.trans (g _ hj n e),
          fun g j hj n e => (h j e).trans (g _ hj n e)⟩
      simp only [L,hh]
    by_cases ei : i = a
    · subst i
      simp only [K,e,r,δ,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,e,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have h : |r w / C| ≤ 1 := by
      rw [abs_div,abs_of_pos cp,div_le_one cp]
      exact le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _) (mem_univ w))
    unfold K L
    split_ifs <;> simp [h]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have eq (v) : M.cpt a z v * K a (Function.update z a v) =
        (L a z / C) * ((if v = x a then 1 else 0) - (if v = u a then 1 else 0)) := by
      have el : L a (Function.update z a v) = L a z := by
        unfold L
        congr 1
        apply propext
        apply forall_congr'; intro j
        apply forall_congr'; intro _
        apply forall_congr'; intro ne
        rw [Function.update_of_ne ne]
      have em : M.cpt a (Function.update z a v) = M.cpt a z := by
        apply M.local_
        obtain ⟨rank,hh⟩ := hG
        exact fun j hj => Function.update_of_ne (ne_of_apply_ne rank (ne_of_lt (hh _ _ hj))) _ _
      simp only [K,el,r,δ,ite_true,Function.update_self,em]
      rw [mul_left_comm,← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
      ring
    simp only [eq,← mul_sum,sum_sub_distrib]
    simp
  let f (z w : Vec n m) := if ∀ j ∈ A, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ A, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ A, w j = z j) ↔ w a = z a := by
        refine ⟨fun hh => hh _ ha,fun he j hj => ?_⟩
        by_cases ne : j = a
        · exact ne.symm ▸ he
        exact (h j hj ne).trans (hz j ne).symm
      rw [px,one_mul,mul_left_comm,mul_div_cancel₀ _ cp.ne']
      simp only [f,p x (fun _ _ => rfl),p u hx,r,δ]
      split_ifs <;> ring
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hj'⟩ := not_imp.mp hj
    obtain ⟨ne,no⟩ := not_imp.mp hj'
    obtain ⟨c,hc,e⟩ := cover j hj
    have l : L c w = 0 := ite_eq_right fun h => no (h j hj ne e)
    have fx : f x w = 0 := ite_eq_right fun h => no (h j hj)
    have fu : f u w = 0 := ite_eq_right fun h => no ((h j hj).trans (hx j ne))
    rw [prod_eq_zero hc l,fx,fu]; ring
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) A z =
      marg (f x) A z - marg (f u) A z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]
  apply sub_eq_zero.mp
  rw [← eval (B := B) ha M x x (fun _ _ => rfl),
    ← eval (B := B) ha M x u (fun i hi => hx i (fun e => hi (e.symm ▸ ha))),
    ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  unfold left
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C, ← mul_div_assoc C, mm]
  unfold f
  ring

private theorem group (hy : y ∉ A) (red : ∀ a ∈ A, ¬ DSep G {y} {a} (A \ {a})) :
    ∃ N : Group3 G A y y, ∀ a ∈ A, ∃ c ∈ N.H, a ∈ insert c (G c) := by
  classical
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (seed_mem_ancestors _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (ancestors_parent_closed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]

  have yA := hy
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := (mem_ancestors_iff_reaches _ _ _).mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := (mem_ancestors_iff_reaches _ _ _).mpr ⟨d,hd,r⟩
    exact ⟨j,(em i j).mpr ⟨(edge uj e ni).mp hi,ni,e⟩⟩
  have conn (S : Finset (Fin n)) (ss : S ⊆ H) (sy : y ∈ S)
      (he : ∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) : S = H := by
    refine Subset.antisymm ss ?_
    intro v hv
    apply (mem _).mp hv (fun i => i ∈ S) sy
    intro c hc j e nj
    by_cases h : c ∈ H
    · exact he (j,c) ((em _ _).mpr ⟨h,nj,e⟩)
    exact iff_of_false (fun h' => h ((edge hc e nj).mp (ss h'))) fun h' => h (ss h')
  let N : Group3 G A y y := {
    H := H, E := E, start := ym, exit := out, connected := conn
    edge := by
      rintro ⟨i,j⟩ he
      obtain ⟨hj,ni,e⟩ := (em _ _).mp he
      exact ⟨(edge (sub hj) e ni).mpr hj,hj,ni,e⟩
  }

  have cover (a) (ha : a ∈ A) (bad : ¬ DSep G {y} {a} (A \ {a})) :
      ∃ c ∈ N.H, a ∈ insert c (G c) := by
    by_contra hn
    apply bad
    have hu : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
      rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase ha]
    apply sep_coloring (fun i => i ∈ H ∧ i ∉ A)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ym,yA⟩
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact fun h => h.2 ha
    rw [hu]
    intro c hc i hi ni j hj nj
    have prop (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A \ {a}) :
        (k ∈ H ∧ k ∉ A) ↔ c ∈ H := by
      have ne (h : c ∈ H) : k ∉ A := by
        intro m
        have e : k = a := by_contra fun h => nk (mem_sdiff.mpr ⟨m,by simp [h]⟩)
        exact hn ⟨c,h,e ▸ hk⟩
      rcases mem_insert.mp hk with rfl|e
      · exact ⟨And.left,fun h => ⟨h,ne h⟩⟩
      exact ⟨fun h => (edge hc e h.2).mp h.1,fun h => ⟨(edge hc e (ne h)).mpr h,ne h⟩⟩
    exact (prop i hi ni).trans (prop j hj nj).symm
  exact ⟨N,fun a ha => cover a ha (red _ ha)⟩

private theorem unmutes (hg : Acyclic G) (ab : Disjoint A B)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c)) (ah : a ∈ H) (ha : a ∈ A)
    (mu : Muted G H A B a) : DSep G B {a} (A \ {a}) := by
  apply sepOne hg
  intro i hi j hj
  have e := mem_singleton.mp hj
  subst j
  rw [← erase_eq]
  let x := Binary.nil (Fin n)
  let u := Function.update x a 1
  refine Binary.distinguish hg (disjoint_right.mp ab hi) ha (z := u) (by simp [u]) ?_
  intro M
  have na := disjoint_left.mp ab ha
  let D (z) := marg (M.doJoint {a} z) A z
  have calc1 (w) : value M A B a w * marg M.joint B w = cond M.joint B A w * D w := by
    unfold value D cond
    rw [union_comm B A,mul_right_comm,div_mul_cancel₀ _ (massPos M _ _)]
    ring
  have inv (w) :
      cond M.joint B A w * D w = cond M.joint B A (Function.update w a 1) * D (Function.update w a 1) := by
    rw [← calc1,← calc1,invariant hg cover ah ha mu M w (Function.update w a 1)
      (fun i h => Function.update_of_ne h _ _),marg_congr M.joint B
      (z := Function.update w a 1) (z' := w) (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi na) _ _)]
  have keep (S : Finset (Fin n)) (sb : S ⊆ B) (z w) (hw : w ∈ off S z) : D w = D z := by
    have h := fixed_off (ab.symm.mono_left sb) hw
    unfold D
    rw [M.doJoint_congr {a} (x0 := w) (x0' := z) (by simpa using h a ha)]
    exact marg_congr _ _ h
  have eq (S U : Finset (Fin n)) (sb : S ⊆ B) (su : Disjoint S U) (eu : S ∪ U = B) :
      cond M.joint U A x * D x = cond M.joint U A u * D u := by
    rw [← sum_cond_set M su (ab.symm.mono_left sb),← sum_cond_set M su (ab.symm.mono_left sb) u,
      eu,show u = Function.update x a 1 from rfl,Adjustment.Signed.offUpdate (fun h => na (sb h)),
      sum_mul,sum_mul]
    refine sum_congr rfl fun z hz => ?_
    have hv : Function.update z a 1 ∈ off S u := by
      simp only [off,mem_filter,mem_univ,true_and]
      intro k hk
      by_cases e : k = a
      · simp [u,e]
      simp [u,Function.update_of_ne e,memOff3 hz k hk]
    have q := inv z
    rw [keep S sb _ _ hz,keep S sb _ _ hv] at q
    exact q
  have h := eq B ∅ Subset.rfl (by simp) (union_empty _)
  simp only [cond,empty_union,div_self (massPos M A _),one_mul] at h
  have g := eq (B.erase i) {i} (erase_subset _ _) (by simp)
    (by rw [union_comm,singleton_union,insert_erase hi])
  rw [h] at g
  exact mul_right_cancel₀ (M.marg_doJoint_pos _ _ _).ne' g

private theorem tensor (hg : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B) (az : Disjoint A Z)
    (hv : Equal G y A B Z) (N : Group3 G A t y)
    (cov : ∀ a ∈ A, ∃ c ∈ N.H, a ∈ insert c (G c))
    (red : ∀ a ∈ A, ¬ DSep G B {a} (A \ {a})) (P : Test G) :
    left N.H A B P = left N.H A Z P := by
  have hn : ∀ a ∈ N.H ∩ A, ¬ Muted G N.H A B a := by
    intro a ha mu
    obtain ⟨ah,ha⟩ := mem_inter.mp ha
    exact red a ha (unmutes hg ab cov ah ha mu)
  let L := left (G := G) N.H A B
  let J := left (G := G) N.H A Z
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ A) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint A x / marg P.M.joint A x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,left,prod_const_one,mul_one,h]
        exact weights_one P.M ab P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ A, Center U a) : L U = J U :=
    identity hg hy ab az hv N U c
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair3,pair3,← eq] at e
  exact mul_right_cancel₀ nq e


private noncomputable def smooth (M : Model G (fun _ => Fin m)) (y : Fin n)
    (A B : Finset (Fin n)) (x : Vec n m) :=
  ∑ z ∈ off A x, cond M.joint A B z * cond M.joint {y} A z

private theorem equal_of (ya : y ∉ A) (yb : y ∉ B) (yz : y ∉ Z)
    (hv : ∀ m (M : Model G (fun _ => Fin m)) (x : Vec n m),
      smooth M y A B x = smooth M y A Z x) : Equal G y A B Z := by
  intro m M x g
  have aux (B : Finset (Fin n)) (yb : y ∉ B) :
      (∑ z ∈ off A x, cond M.joint A B z *
        (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)) =
      ∑ v, g v * smooth M y A B (Function.update x y v) := by
    simp only [smooth,Adjustment.Signed.offUpdate ya,mul_sum]
    rw [sum_comm (s := univ) (t := off _ _)]
    apply sum_congr rfl
    intro z _
    rw [← test_marginal M.joint y g ya z,sum_div,mul_sum]
    apply sum_congr rfl
    intro v _
    rw [cond_congr M.joint A B (z := Function.update z y v) (z' := z)
      (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi (by simp [ya,yb])) _ _),
      cond,cond,singleton_union,marg_congr M.joint A (z := Function.update z y v) (z' := z)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ya) _ _)]
    ring
  rw [aux _ yb,aux _ yz]
  exact sum_congr rfl fun _ _ => by rw [hv]

private theorem detect (hg : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B) (az : Disjoint A Z)
    (hv : Equal G y A B Z)
    (rd : ∀ a ∈ A, ¬ DSep G {y} {a} (A \ {a}))
    (red : ∀ a ∈ A, ¬ DSep G B {a} (A \ {a})) (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    cond M.joint A B x = cond M.joint A Z x := by
  obtain ⟨N,cov⟩ := group hy rd
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : (∀ j ∈ A, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ A, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun h j hj ji => (he j ji).symm.trans (h j hj ji),
        fun h j hj ji => (he j ji).trans (h j hj ji)⟩
    simp only [K,e]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split_ifs <;> simp⟩
  have ex (U : Finset (Fin n)) : left N.H A U P = cond M.joint A U x := by
    let f (w : Vec n m) := M.joint w * ∏ i ∈ N.H, K i w
    unfold left
    dsimp only [P]
    rw [sum_eq_single_of_mem x (by simp [off])]
    · have e : marg f A x = marg M.joint A x := by
        rw [marg_eq_agree,marg_eq_agree]
        refine sum_congr rfl fun w hw => ?_
        have h : ∏ i ∈ N.H, K i w = 1 :=
          prod_eq_one fun i _ => ite_eq_left fun j hj _ => mem_agree.mp hw j hj
        simp only [f,h,mul_one]
      rw [e,div_self (massPos _ _ _),mul_one]
    intro z hz ne
    have e : marg f A z = 0 := by
      rw [marg_eq_agree]
      refine sum_eq_zero fun w hw => ?_
      have g : ∏ i ∈ N.H, K i w = 0 := by
        obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
        have ja : j ∈ A := by_contra fun h => hj (memOff3 hz _ h)
        obtain ⟨c,hc,jc⟩ := cov _ ja
        exact prod_eq_zero hc (ite_eq_right fun h =>
          hj ((mem_agree.mp hw _ ja).symm.trans (h _ ja jc)))
      simp only [f,g,mul_zero]
    rw [e,zero_div,mul_zero]
  exact (ex B).symm.trans ((tensor hg hy ab az hv N cov red P).trans (ex Z))

theorem complete (hg : Acyclic G) (hy : y ∉ A) (yb : y ∉ B) (ab : Disjoint A B)
    (ha : a ∈ B) (rd : ∀ v ∈ A, ¬ DSep G {y} {v} (A \ {v}))
    (red : ∀ v ∈ A, ¬ DSep G B {v} (A \ {v}))
    (hv : ∀ m (M : Model G (fun _ => Fin m)) (x : Vec n m),
      smooth M y A B x = smooth M y A (B.erase a) x) :
    DSep G A {a} (B.erase a) := by
  have h := equal_of hy yb (show y ∉ B.erase a from fun h => yb (mem_of_mem_erase h)) hv
  have az := ab.mono_right (erase_subset a B)
  apply sepOne hg
  intro i hi j hj
  have e := mem_singleton.mp hj
  subst j
  let x := Binary.nil (Fin n)
  let u := Function.update x a 1
  have nb := disjoint_left.mp ab hi
  refine Binary.distinguish hg nb ha (z := u) (by simp [u]) ?_
  intro M
  have step (S : Finset (Fin n)) (as' : Disjoint A S) (z) :
      (∑ w ∈ off (A.erase i) z, cond M.joint A S w) = cond M.joint {i} S z := by
    have q := sum_cond_set M (disjoint_singleton_right.mpr (notMem_erase i A))
      (as'.mono_left (erase_subset i A)) z
    rwa [union_comm (A.erase i),singleton_union,insert_erase hi] at q
  have reduce (z) : cond M.joint {i} B z = cond M.joint {i} (B.erase a) z := by
    rw [← step _ ab,← step _ az]
    exact sum_congr rfl fun w _ => detect hg hy ab az h rd red M w
  rw [reduce,reduce]
  exact cond_congr _ _ _ fun k hk => (Function.update_of_ne
    (ne_of_mem_of_not_mem hk (show a ∉ {i} ∪ B.erase a by simp [(ne_of_mem_of_not_mem ha nb)])) _ _).symm

end Bridge

namespace Serial
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B H Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {card : Fin n → ℕ}

private noncomputable def run (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond P A B z * (cond P B {t} z * cond P {y} A z)

private def Valid (G : Graph (Fin n)) (t y : Fin n) (R : Fin 4 → Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)),
    run M.joint t y (R 2) (R 3) x = marg M.joint {y} x

private theorem wvalid (hr : Binding R t y) (hv : Valid G t y R)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => g (w y) * M.joint w) (R 2) z / marg M.joint (R 2) z))) =
      ∑ w, g (w y) * M.doJoint ∅ x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
        (cond M.joint (R 3) {t} z *
          (marg M.joint (insert y (R 2)) (Function.update z y v) /
            marg M.joint (R 2) z))) =
      marg (M.doJoint ∅ x) (insert y ∅) (Function.update x y v) := by
    have e := hv card M (Function.update x y v)
    rw [M.doJoint_empty,insert_empty,← e,run]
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
      rw [cm (R 2) _ (by simp [ya,yb]),cm (R 3) _ (by simp [yb,Ne.symm ty])]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (R 2) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi (by simp [ya])) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g (by simp [ya]) z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

private theorem fullTransfer (hr : Binding R t y) (hv : Valid G t y R)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n)) (ht : Disjoint H D)
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint ∅ x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (R 2) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (R 2) z /
        marg M.joint (R 2) z))) =
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (R 2) z
  let goal := ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (R 2) z = (1-s)^H.card * q z := by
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
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,mul_sum]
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
  let d := b
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ {t}) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) {t} z * marg (P s) a z)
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
        (cond (P s) b {t} z * (q z / marg (P s) a z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b {t} z * (_ / marg (P s) a z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

theorem fullIdentity (hG : Acyclic G) (hr : Binding R t y)
    (hv : Valid G t y R)
    (N : Group3 G (R 2) y y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ R 2 → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) (R 3) z *
      (cond M.joint (R 3) {t} z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (R 2) z /
        marg M.joint (R 2) z))) =
      ∑ w, M.doJoint ∅ x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨_,ta,_,ya,_,ab⟩ := apart hr
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := flag3 N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (R 2) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya]) N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := ∅
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG (by simp [ya]) N K S ne _ _ (fun _ _ _ _ _ _ => mem_univ _)
    intro i hi it j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D by simp [D]))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := fullTransfer hr hv (wide M) g z N.H L ll (flag3_norm hG N M K norm)
    (fun i w v => flag3_bound N bound i _) D (by simp [D]) (fun _ => rfl) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (R 2) u / marg (wide M).joint (R 2) u =
        marg (fun w => M.joint w * k w) (R 2) (core ∘ u) / marg M.joint (R 2) (core ∘ u) := by
    have h := wide_marg M (R 2) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) (R 2) v /
    marg M.joint (R 2) v),zx] at e
  exact e

private noncomputable def left3 (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A B z * (cond P.M.joint B {t} z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) A z / marg P.M.joint A z))

private theorem pair3 (P Q : Test G) (H : Finset (Fin n)) :
    left3 H A B t (pairTest P Q) = left3 H A B t P * left3 H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A B z * (cond U.M.joint B {t} z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) A z / marg U.M.joint A z))
  have e (U : Test G) : left3 H A B t U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold left3 marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) A w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) A (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) A (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g A w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Silent (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → left3 H A B t P = 0


private noncomputable def ratio3 (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t a : Fin n) (x : Vec n m) :=
  adjusted M A B t x * (marg (M.doJoint {a} x) A x / marg M.joint A x)

private theorem evalRatio3 (ha : a ∈ A) (ab : Disjoint A B) (_at : t ∉ A) (tb : t ∉ B)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (hu : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A B z * (cond M.joint B {t} z *
      (marg (fun w => if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0)
        A z / marg M.joint A z))) = ratio3 M A B t a u := by
  classical
  let g (w : Vec n m) := if ∀ j ∈ A, w j = u j then M.joint w / M.cpt a w (w a) else 0
  have eq : marg g A u = marg (M.doJoint {a} u) A u := by
    simp only [marg_eq_agree]
    apply sum_congr rfl
    intro w hw
    have ww := mem_agree.mp hw
    have hwa : ∀ i ∈ ({a} : Finset (Fin n)), w i = u i := by simpa using ww _ ha
    rw [Model.doJoint,ite_eq_left hwa, show g w = M.joint w / M.cpt a w (w a) from ite_eq_left (fun j h => ww j h)]
    rw [Model.joint, ← prod_sdiff (subset_univ ({a} : Finset (Fin n))), prod_singleton,
      mul_div_cancel_right₀ _ (M.pos _ _ _).ne']
  unfold ratio3 adjusted
  rw [sum_mul]
  symm
  have sub : off B u ⊆ off (A ∪ B) x := by
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz ⊢
    exact fun i hi => (hz i hi.2).trans (hu i hi.1)
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz
    have ze : ∀ i ∈ A, z i = u i := fun i hi => hz i (disjoint_left.mp ab hi)
    rw [mul_assoc, marg_congr M.joint A ze, marg_congr g A ze,eq]
  · intro z hz nz
    simp only [off,mem_filter,mem_univ,true_and,mem_union,not_or] at hz nz
    have e : marg g A z = 0 := by
      rw [marg_eq_agree]
      apply sum_eq_zero
      intro w hw
      apply ite_eq_right
      intro h
      apply nz
      intro i hi
      by_cases hia : i ∈ A
      · exact (mem_agree.mp hw i hia).symm.trans (h i hia)
      exact (hz i ⟨hia,hi⟩).trans (hu i hia).symm
    change _ * (_ * (marg g A z / _)) = _
    rw [e,zero_div,mul_zero,mul_zero]


-- The remaining constraint contains neither Y nor the outcome component.
private def Stable3 (G : Graph (Fin n)) (A B : Finset (Fin n)) (t a : Fin n) : Prop :=
  ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (x u : Vec n m),
    (∀ i, i ≠ a → u i = x i) → ratio3 M A B t a x = ratio3 M A B t a u

private theorem silent_stable (hG : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (cover : ∀ i ∈ A, ∃ c ∈ H, i ∈ insert c (G c))
    (ah : a ∈ H) (ha : a ∈ A) (mu : Silent G H A B t a) : Stable3 G A B t a := by
  classical
  intro m M x u hx
  let δ (z w : Vec n m) : ℝ := if w a = z a then 1 else 0
  let r (w : Vec n m) := (δ x w - δ u w) / M.cpt a w (w a)
  let C := 1 + ∑ w, |r w|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  let L (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j then 1 else 0
  let K (i : Fin n) (w : Vec n m) := L i w * (if i = a then r w / C else 1)
  have loc (i z w) (h : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : L i z = L i w := by
      have hh : (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → z j = x j) ↔
          (∀ j ∈ A, j ≠ a → j ∈ insert i (G i) → w j = x j) := by
        exact ⟨fun g j hj n e => (h j e).symm.trans (g _ hj n e),
          fun g j hj n e => (h j e).trans (g _ hj n e)⟩
      simp only [L,hh]
    by_cases ei : i = a
    · subst i
      simp only [K,e,r,δ,h a (mem_insert_self _ _),M.local_ a z w
        (fun j hj => h j (mem_insert_of_mem hj))]
    simp only [K,e,ite_eq_right ei]
  have bd (i w) : |K i w| ≤ 1 := by
    have h : |r w / C| ≤ 1 := by
      rw [abs_div,abs_of_pos cp,div_le_one cp]
      exact le_add_of_nonneg_of_le zero_le_one
        (single_le_sum (f := fun z => |r z|) (fun _ _ => abs_nonneg _) (mem_univ w))
    unfold K L
    split_ifs <;> simp [h]
  let P : Test G := ⟨m,M,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have eq (v) : M.cpt a z v * K a (Function.update z a v) =
        (L a z / C) * ((if v = x a then 1 else 0) - (if v = u a then 1 else 0)) := by
      have el : L a (Function.update z a v) = L a z := by
        unfold L
        congr 1
        apply propext
        apply forall_congr'; intro j
        apply forall_congr'; intro _
        apply forall_congr'; intro ne
        rw [Function.update_of_ne ne]
      have em : M.cpt a (Function.update z a v) = M.cpt a z := by
        apply M.local_
        obtain ⟨rank,hh⟩ := hG
        exact fun j hj => Function.update_of_ne (ne_of_apply_ne rank (ne_of_lt (hh _ _ hj))) _ _
      simp only [K,el,r,δ,ite_true,Function.update_self,em]
      rw [mul_left_comm,← mul_div_assoc,mul_div_cancel₀ _ (M.pos _ _ _).ne']
      ring
    simp only [eq,← mul_sum,sum_sub_distrib]
    simp
  let f (z w : Vec n m) := if ∀ j ∈ A, w j = z j then M.joint w / M.cpt a w (w a) else 0
  have eq (w) : C * (M.joint w * ∏ i ∈ H, K i w) = f x w - f u w := by
    have e : (∏ i ∈ H, K i w) = (∏ i ∈ H, L i w) * (r w / C) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ah]
    rw [e]
    by_cases h : ∀ j ∈ A, j ≠ a → w j = x j
    · have px : (∏ i ∈ H, L i w) = 1 :=
        prod_eq_one fun i _ => ite_eq_left fun j hj ne _ => h j hj ne
      have p (z : Vec n m) (hz : ∀ i, i ≠ a → z i = x i) :
          (∀ j ∈ A, w j = z j) ↔ w a = z a := by
        refine ⟨fun hh => hh _ ha,fun he j hj => ?_⟩
        by_cases ne : j = a
        · exact ne.symm ▸ he
        exact (h j hj ne).trans (hz j ne).symm
      rw [px,one_mul,mul_left_comm,mul_div_cancel₀ _ cp.ne']
      simp only [f,p x (fun _ _ => rfl),p u hx,r,δ]
      split_ifs <;> ring
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨hj,hj'⟩ := not_imp.mp hj
    obtain ⟨ne,no⟩ := not_imp.mp hj'
    obtain ⟨c,hc,e⟩ := cover j hj
    have l : L c w = 0 := ite_eq_right fun h => no (h j hj ne e)
    have fx : f x w = 0 := ite_eq_right fun h => no (h j hj)
    have fu : f u w = 0 := ite_eq_right fun h => no ((h j hj).trans (hx j ne))
    rw [prod_eq_zero hc l,fx,fu]; ring
  have mm (z) : C * marg (fun w => M.joint w * ∏ i ∈ H, K i w) A z =
      marg (f x) A z - marg (f u) A z := by
    simp only [marg,mul_sum,eq,sum_sub_distrib]
  apply sub_eq_zero.mp
  rw [← evalRatio3 ha ab ht tb M x x (fun _ _ => rfl),
    ← evalRatio3 ha ab ht tb M x u (fun i hi => hx i (fun e => hi (e.symm ▸ ha))),
    ← sum_sub_distrib]
  refine Eq.trans ?_ ((congrArg (C * ·) (mu P cen)).trans (mul_zero _))
  unfold left3
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  dsimp only [P]
  rw [mul_left_comm C, mul_left_comm C, ← mul_div_assoc C, mm]
  unfold f
  ring


private theorem fullTensor (hG : Acyclic G) (hr : Binding R t y)
    (hv : Valid G t y R)
    (N : Group3 G (R 2) y y)
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Silent G N.H (R 2) (R 3) t a)
    (P : Test G) :
    left3 N.H (R 2) (R 3) t P =
      rhsV N.H ∅ P := by
  let L := left3 (G := G) N.H (R 2) (R 3) t
  let J := rhsV (G := G) N.H ∅
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 2) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (R 2) x / marg P.M.joint (R 2) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,left3,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ R 2, Center U a) : L U = J U :=
    fullIdentity hG hr hv N U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,ha⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair3,pair_rhs,← eq] at e
  exact mul_right_cancel₀ nq e

open Bridge

private theorem sumSmooth (M : Model G (fun _ => Fin m)) (tb : t ∉ B) (ta : t ∉ A) (ab : Disjoint A B)
    (x : Vec n m) :
    ∑ v, smooth M t B A (Function.update x t v) = 1 := by
  unfold smooth
  simp only [Adjustment.Signed.offUpdate tb,const_cond M.joint tb ta]
  rw [sum_comm]
  simp only [← mul_sum,sum_cond_one _ tb _ (positive_margin M _ _),mul_one]
  exact weights_one M ab.symm x

private theorem smoothAdj (M : Model G (fun _ => Fin m)) (ab : Disjoint A B)
    (tb : t ∉ B) (x : Vec n m) :
    adjusted M A B t x * marg M.joint {t} x =
      smooth M t B A x * marg M.joint A x := by
  unfold adjusted smooth
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro w hw
  have eq (S : Finset (Fin n)) (d : Disjoint B S) :
      marg M.joint S w = marg M.joint S x := marg_congr _ _ (fixed_off d hw)
  rw [← eq A ab.symm,← eq {t} (disjoint_singleton_right.mpr tb)]
  simp only [cond]
  rw [union_comm B A,union_comm B {t},mul_assoc,div_mul_cancel₀ _ (massPos M _ _),
    mul_right_comm (_ / _) (_ / _),div_mul_cancel₀ _ (massPos M _ _)]
  ring

theorem eraseSmooth (M : Model G (fun _ => Fin m)) (ta : t ∉ A) (ab : Disjoint A B)
    (ha : a ∈ A) (x : Vec n m)
    (hv : ∀ u, smooth M t B A x = smooth M t B A (Function.update x a u)) :
    smooth M t B A x = smooth M t B (A.erase a) x := by
  have nb := disjoint_left.mp ab ha
  have ne := ne_of_mem_of_not_mem ha ta
  let K := A.erase a
  have he := sum_cond_one M.joint (notMem_erase a A) x (positive_margin M _ _)
  calc
    _ = ∑ u, smooth M t B A (Function.update x a u) * cond M.joint {a} K (Function.update x a u) := by
      simp only [← hv,← mul_sum]
      rw [show (∑ u, cond M.joint {a} K (Function.update x a u)) = 1 from he,mul_one]
    _ = _ := by
      simp only [smooth,Adjustment.Signed.offUpdate nb,const_cond _ (show a ∉ ({t} : Finset _) by simp [ne]) nb,
        sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun z hz => ?_
      have eq : ∀ u, cond M.joint {a} K (Function.update x a u) =
          cond M.joint {a} K (Function.update z a u) := by
        intro u
        apply cond_congr
        intro j hj
        by_cases ja : j = a
        · simp [ja]
        rw [Function.update_of_ne ja,Function.update_of_ne ja]
        exact (memOff3 hz _ (disjoint_left.mp ab (mem_of_mem_erase
          ((mem_union.mp hj).resolve_left (by simpa using ja))))).symm
      have h := tot M B K nb (notMem_erase a A) z
      rw [show insert a K = A from insert_erase ha] at h
      simp only [eq,mul_right_comm _ (cond M.joint {t} B z),← sum_mul,h]
      rfl

private theorem mutedSep (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ A) (st : Stable3 G A B t a)
    (rd : ∀ v ∈ B, ¬ DSep G {t} {v} (B \ {v})) (red : ∀ v ∈ B, ¬ DSep G A {v} (B \ {v})) :
    DSep G B {a} (A \ {a}) := by
  rw [← erase_eq]
  apply Bridge.complete hg tb ta ab.symm ha rd red
  intro m M x
  apply eraseSmooth M ta ab ha
  intro v
  let u := Function.update x a v
  have at' := ne_of_mem_of_not_mem ha ta
  let D (z) := marg (M.doJoint {a} z) A z
  have eq (w) : ratio3 M A B t a w * marg M.joint {t} w = smooth M t B A w * D w := by
    unfold ratio3 D
    rw [mul_right_comm,smoothAdj M ab tb,mul_assoc,mul_div_cancel₀ _ (massPos M _ _)]
  have inv (z w : Vec n m) (h : ∀ i, i ≠ a → w i = z i) :
      smooth M t B A z * D z = smooth M t B A w * D w := by
    rw [← eq,← eq,st m M z w h,marg_congr M.joint {t} (z := w) (z' := z)
      (by simpa using h t at'.symm)]
  have keep (z) (j) : D (Function.update z t j) = D z := by
    unfold D
    rw [M.doJoint_congr {a} (x0' := z) (by simp [Function.update_of_ne at'])]
    exact marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _
  have h (j) : smooth M t B A (Function.update x t j) * D x =
      smooth M t B A (Function.update u t j) * D u := by
    rw [← keep x j,← keep u j]
    apply inv
    intro i hi
    by_cases e : i = t
    · simp [e]
    simp [u,Function.update_of_ne e,Function.update_of_ne hi]
  have e := sum_congr (s₁ := univ) rfl (fun j _ => h j)
  rw [← sum_mul,← sum_mul,sumSmooth M tb ta ab,sumSmooth M tb ta ab,one_mul,one_mul] at e
  have q := inv x u (fun i hi => Function.update_of_ne hi _ _)
  rw [e] at q
  exact mul_right_cancel₀ (M.marg_doJoint_pos _ _ _).ne' q
private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {y} {v} A ∨ DSep G B {v} A)
    (x : ∀ i, Fin (card i)) :
    run M.joint t y (insert v A) B x = run M.joint t y A B x := by
  unfold run
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have h := eliminatePair M (A := A) (D := B) (Y := {y}) (E := A)
    (c := v) (by simp [ha,hb]) (by simp [ha,ht,hy])
  simp only [condEq M.joint (show v ∉ B ∪ {t} by simp [ht,hb]) z,
    mul_left_comm (cond M.joint _ B _) (cond M.joint B {t} z),← mul_sum]
  refine congrArg (cond M.joint B {t} z * ·) (h ?_ z)
  rcases hd with hd|hb'
  · left; intro w; rw [← singleton_union,markov hG M hd]
  · right; intro w; rw [union_comm,markov hG M hb'.symm]

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : dropB G t y v A B) (x : ∀ i, Fin (card i)) :
    run M.joint t y A (insert v B) x = run M.joint t y A B x := by
  unfold run
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have h := eliminatePair M (A := B) (D := {t}) (Y := A) (E := B)
    (c := v) (by simp [ht,hb]) (by simp [ha,hb])
  simp only [condEq M.joint (show v ∉ {y} ∪ A by simp [ht,hy,ha]) z,
    ← mul_assoc]
  simp only [mul_comm (cond M.joint A _ _),← sum_mul]
  refine congrArg (· * cond M.joint {y} A z) (h ?_ z)
  rcases hd with hd|hd
  · left; intro w; rw [← singleton_union,markov hG M hd]
  · right; intro w; rw [union_comm,markov hG M hd.symm]

private theorem serialMass (hg : Acyclic G) (hr : Binding R t y)
    (hv : Valid G t y R) (N : Group3 G (R 2) y y)
    (cov : ∀ a ∈ R 2, ∃ c ∈ N.H, a ∈ insert c (G c))
    (hn : ∀ a ∈ N.H ∩ R 2, ¬ Silent G N.H (R 2) (R 3) t a)
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M (R 2) (R 3) t x = marg M.joint (R 2) x := by
  let A := R 2
  let B := R 3
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : (∀ j ∈ A, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ A, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun h j hj ji => (he j ji).symm.trans (h j hj ji),
        fun h j hj ji => (he j ji).trans (h j hj ji)⟩
    simp only [K,e]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split_ifs <;> simp⟩
  let f (w : Vec n m) := M.joint w * ∏ i ∈ N.H, K i w
  have val (w : Vec n m) : f w = if ∀ i ∈ A, w i = x i then M.joint w else 0 := by
    split
    next h =>
      have eq : ∏ i ∈ N.H, K i w = 1 := prod_eq_one fun i _ => ite_eq_left fun j hj _ => h _ hj
      simp [f,eq]
    next h =>
      push Not at h
      obtain ⟨i,hi,ne⟩ := h
      obtain ⟨c,hc,ci⟩ := cov _ hi
      have eq : ∏ j ∈ N.H, K j w = 0 := prod_eq_zero hc
        (ite_eq_right (fun h => ne (h i hi ci)))
      simp [f,eq]
  have mass (z : Vec n m) :
      marg f A z = if ∀ i ∈ A, z i = x i then marg M.joint A z else 0 := by
    rw [marg_eq_agree,marg_eq_agree,ite_sum_zero]
    exact sum_congr rfl fun w hw => by
      rw [val]; have e := mem_agree.mp hw
      simp only [show (∀ i ∈ A, w i = x i) ↔ ∀ i ∈ A, z i = x i from
        forall₂_congr fun i hi => by rw [e i hi]]
  have rhs : rhsV N.H ∅ P = marg M.joint A x := by
    simp only [rhsV,P,M.doJoint_empty]
    change ∑ w, f w = _
    simp only [val,marg,sum_filter]
  rw [← rhs,← fullTensor hg hr hv N hn P]
  change adjusted M A B t x = ∑ z ∈ off (A ∪ B) x, cond M.joint A B z *
      (cond M.joint B {t} z * (marg f A z / marg M.joint A z))
  have sub : off B x ⊆ off (A ∪ B) x := by
    intro z hz
    simp only [off,mem_filter] at hz ⊢
    exact ⟨mem_univ _,fun j hj => hz.2 _ (fun h => hj (mem_union_right _ h))⟩
  refine Eq.trans ?_ (sum_subset sub ?_)
  · apply sum_congr rfl
    intro z hz
    rw [mass,ite_eq_left (fixed_off (hr.disjoint 3 2 (by decide)) hz),div_self (massPos _ _ _),mul_one]
  intro z hz nz
  have ne : ¬ ∀ i ∈ A, z i = x i := by
    intro h
    apply nz
    simp only [off,mem_filter,mem_univ,true_and]
    intro i hi
    by_cases ia : i ∈ A
    · exact h _ ia
    exact memOff3 hz _ (by simp [ia,hi])
  rw [mass,ite_eq_right ne,zero_div,mul_zero,mul_zero]

private theorem serialDrop (hg : Acyclic G) (hr : Binding R t y)
    (hv : Valid G t y R)
    (ra : ∀ a ∈ R 2, ¬ DSep G {y} {a} (R 2 \ {a}) ∧ ¬ DSep G (R 3) {a} (R 2 \ {a}))
    (rb : ∀ b ∈ R 3, ¬ dropB G t y b (R 2) (R 3 \ {b})) : R 2 = ∅ := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have rd (b) (hb : b ∈ R 3) : ¬ DSep G {t} {b} (R 3 \ {b}) := fun h => rb b hb (.inr h)
  have red (b) (hb : b ∈ R 3) : ¬ DSep G (R 2) {b} (R 3 \ {b}) := fun h => rb b hb (.inl h)
  obtain ⟨N,cov⟩ := Bridge.group ya (fun i hi => (ra _ hi).1)
  have hn : ∀ a ∈ N.H ∩ R 2, ¬ Silent G N.H (R 2) (R 3) t a := by
    intro a ha mu
    obtain ⟨ah,ha⟩ := mem_inter.mp ha
    exact (ra _ ha).2 (mutedSep hg ta tb ab ha (silent_stable hg ta tb ab cov ah ha mu) rd red)
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  apply (ra _ ha).2
  rw [← erase_eq]
  apply Bridge.complete hg tb ta ab.symm ha rd red
  intro m M x
  apply eraseSmooth M ta ab ha
  intro v
  have h (w) : smooth M t (R 3) (R 2) w = marg M.joint {t} w := by
    have k := smoothAdj M ab tb w
    rw [serialMass hg hr hv N cov hn,mul_comm] at k
    exact mul_right_cancel₀ (massPos M _ _) k.symm
  rw [h,h]
  exact marg_congr _ _ fun i hi => (Function.update_of_ne
    (ne_of_mem_of_not_mem hi (by simp [ne_of_mem_of_not_mem ha ta])) _ _).symm

end Serial

namespace Serial
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B X Y Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {card : Fin n → ℕ}

private theorem upstream (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (h : a ∉ ancestors G A) (x : ∀ i, Fin (card i)) :
    marg (M.doJoint {a} x) A x = marg M.joint A x := by
  let K (i : Fin n) (z : ∀ i, Fin (card i)) (v : Fin (card i)) :=
    if i = a then (if v = x i then (1:ℝ) else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : ∀ i, Fin (card i)) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : ∀ i, Fin (card i)) : ∑ v, K i z v = 1 := by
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

private theorem stepB (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_2 1).HoldsSets G (isolateRole R 1 v) ↔
    dropB G t y v (R 2) (R 3 \ {v}) := by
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
  simp [D_2,dropB, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]
private theorem stepA (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D_2 0).HoldsSets G (isolateRole R 0 v) ↔
    (DSep G {v} (R 3) (R 2 \ {v}) ∧ t ∉ ancestors G (R 2 \ {v}) ∧ t ∉ ancestors G {v}) ∨
    DSep (bar G {t}) {v} {y} (R 2 \ {v}) := by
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
  simp [D_2, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]


private theorem upMono (ht : t ∉ ancestors G A) (h : B ⊆ A) : t ∉ ancestors G B := by
  intro k
  obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp k
  exact ht (anc_iff_reaches.mpr ⟨_,h hb,p⟩)

private theorem upUnion (ha : t ∉ ancestors G A) (hb : t ∉ ancestors G B) :
    t ∉ ancestors G (A ∪ B) := by
  intro h
  obtain ⟨b,hb',p⟩ := anc_iff_reaches.mp h
  exact (mem_union.mp hb').elim (fun i => ha (anc_iff_reaches.mpr ⟨_,i,p⟩))
    (fun i => hb (anc_iff_reaches.mpr ⟨_,i,p⟩))

private theorem liftSep (ht : t ∉ ancestors G (X ∪ Y ∪ Z))
    (h : DSep (under G {t}) X Y Z) : DSep G X Y Z := by
  have hm := ancCut (G := G) (t := t) (S := X ∪ Y ∪ Z) (Or.inr ht)
  have s (i) (hi : i ∈ ancestors G (X ∪ Y ∪ Z)) : G i ⊆ under G {t} i :=
    fun _ e => mem_sdiff.mpr ⟨e,fun q => ht (mem_singleton.mp q ▸ ancestors_parent_closed _ _ hi e)⟩
  apply transferSep h
  intro i j _ _ h
  obtain ⟨u,v,w⟩ := h
  refine ⟨hm u,hm v,?_⟩
  rcases w with e|e|⟨c,hc,p,q⟩
  · exact .inl (s _ u e)
  · exact .inr (.inl (s _ v e))
  exact .inr (.inr ⟨c,hm hc,s c hc p,s c hc q⟩)

private theorem toBar (hg : Acyclic G) (hy : y ≠ t) (ya : y ∉ A) (ha : a ∈ A)
    (ht : t ∉ ancestors G A)
    (h : DSep (under G {t}) {y} {a} (A \ {a})) : DSep (bar G {t}) {a} {y} (A \ {a}) := by
  obtain ⟨P,py,pa,cl⟩ := Adjustment.ofSep h
  have ty : t ∉ A := fun f => ht (seed_mem_ancestors _ _ f)
  have eq : {y} ∪ {a} ∪ (A \ {a}) = insert y A := by
    rw [union_assoc,singleton_union,singleton_union,← erase_eq,insert_erase ha]
  rw [eq] at cl
  let U := ancestors (under G {t}) (insert y A)
  have reach (i) (ni : i ≠ t) (hi : Reach G t i) (p : Reach G i y) : P i := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact py _ (mem_singleton_self _) (fun e => ya (mem_sdiff.mp e).1)
    | @head i j e q ih =>
      have tj := hi.tail e
      have jn : j ≠ t := by
        intro h
        subst j
        exact mem_parent_no_reverse hg e hi
      have un : Reach (under G {t}) j y := reach_under_of_no_through _ q (by
        rintro k hk ⟨r,_⟩
        obtain rfl := mem_singleton.mp hk
        exact reaches_asymm_of_ne hg tj jn r)
      have n (k) (r : Reach G t k) : k ∉ A \ {a} :=
        fun h => ht (anc_iff_reaches.mpr ⟨_,(mem_sdiff.mp h).1,r⟩)
      exact (cl j (anc_iff_reaches.mpr ⟨_,mem_insert_self _ _,un⟩) i
        (mem_insert_of_mem (mem_sdiff.mpr ⟨e,by simp [ni]⟩)) j (mem_insert_self _ _)
        (n _ hi) (n _ tj)).mpr (ih jn tj)
  apply DSep.symm
  refine sep_coloring (fun i => i = t ∨ P i) ?_ ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact Or.inr (py _ (mem_singleton_self _) (by simp [ya]))
  · intro i hi
    have e := mem_singleton.mp hi
    subst i
    exact not_or.mpr ⟨ne_of_mem_of_not_mem ha ty,pa _ (mem_singleton_self _) (by simp)⟩
  rw [eq]
  intro c hc i hi ni j hj nj
  by_cases ct : c = t
  · subst c
    simp [bar] at hi hj
    rw [hi,hj]
  have s : (bar G {t}).Sub G := by intro c; unfold bar; split; exact empty_subset _; exact Subset.rfl
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
  have pc := reaches_sub s p
  have cu : c ∈ U := by
    refine anc_iff_reaches.mpr ⟨_,hv,?_⟩
    clear pc hv
    induction p with
    | refl => exact .refl
    | @tail k l q e ih =>
      have kn : k ≠ t := by
        rintro rfl
        exact ct (root_source (G := bar G {k}) (by simp [bar]) q)
      exact ih.tail (mem_sdiff.mpr ⟨s _ e,by simp [kn]⟩)
  have f (i j) (hi : i ∈ insert c (bar G {t} c)) (ni : i ∉ A \ {a})
      (hj : j ∈ insert c (bar G {t} c)) (nj : j ∉ A \ {a}) :
      (i = t ∨ P i) → j = t ∨ P j := by
    by_cases jt : j = t
    · exact fun _ => .inl jt
    have incl (k) (hk : k ∈ insert c (bar G {t} c)) (kn : k ≠ t) :
        k ∈ insert c (under G {t} c) :=
      (mem_insert.mp hk).elim (fun h => mem_insert.mpr (.inl h))
        (fun e => mem_insert_of_mem (mem_sdiff.mpr ⟨s _ e,by simp [kn]⟩))
    intro pi
    right
    by_cases it : i = t
    · subst i
      have tc : Reach G t c := Relation.ReflTransGen.single (s c ((mem_insert.mp hi).resolve_left (Ne.symm ct)))
      rcases mem_insert.mp hv with h|h
      · subst v
        have nc : c ∉ A \ {a} := fun z => ht (anc_iff_reaches.mpr ⟨_,(mem_sdiff.mp z).1,tc⟩)
        exact (cl c cu c (mem_insert_self _ _) j (incl j hj jt) nc nj).mp (reach c ct tc pc)
      exact (ht (anc_iff_reaches.mpr ⟨v,h,tc.trans pc⟩)).elim
    exact (cl c cu i (incl i hi it) j (incl j hj jt) ni nj).mp (pi.resolve_left it)
  exact ⟨f i j hi ni hj nj,f j i hj nj hi ni⟩

private theorem pruned (hg : Acyclic G) (hr : Binding R t y)
    (ha : t ∉ ancestors G (R 2)) (hb : t ∉ ancestors G (R 3))
    (hv : Valid (under G {t}) t y R) : Crit.Pruned C_2 D_2 G R := by
  classical
  let K := under G {t}
  have hk := acyclic_subgraph hg (sub_under G {t})
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
    by_cases d : ∃ v ∈ R 2, DSep K {y} {v} (R 2 \ {v}) ∨ DSep K (R 3) {v} (R 2 \ {v})
    · obtain ⟨v,hv',d⟩ := d
      have vu : v ∈ R (0 : Fin 2).succ.succ := hv'
      refine Crit.Pruned.step R 0 v vu ((stepA G hr v).mpr ?_) ?_
      · rcases d with h|h
        · exact .inr (toBar hg ty.symm ya hv' ha h)
        exact .inl ⟨(liftSep (upUnion (upUnion hb (upMono ha (singleton_subset_iff.mpr hv')))
          (upMono ha sdiff_subset)) h).symm,upMono ha sdiff_subset,upMono ha (singleton_subset_iff.mpr hv')⟩
      refine ih _ ((size_remove 0 v vu).trans_eq hm) (removed hr 0 v) ?_ ?_ ?_ rfl
      · change t ∉ ancestors G (Function.update R 2 (R 2 \ {v}) 2)
        rw [Function.update_self]
        exact upMono ha sdiff_subset
      · change t ∉ ancestors G (Function.update R 2 (R 2 \ {v}) 3)
        rwa [Function.update_of_ne (by decide)]
      intro card M x
      rw [← hv card M x]
      change run _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _ = _
      rw [Function.update_self,Function.update_of_ne (by decide)]
      have e := delA hk M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp ab hv')
        (ne_of_mem_of_not_mem hv' ta) (ne_of_mem_of_not_mem hv' ya) d x
      rwa [← erase_eq,insert_erase hv',erase_eq,eq_comm] at e
    by_cases q : ∃ v ∈ R 3, dropB K t y v (R 2) (R 3 \ {v})
    · obtain ⟨v,hv',q⟩ := q
      have vu : v ∈ R (1 : Fin 2).succ.succ := hv'
      have h := upMono hb (singleton_subset_iff.mpr hv')
      refine Crit.Pruned.step R 1 v vu ((stepB G hr v).mpr ?_) ?_
      · rcases q with e|e
        · exact .inl (liftSep (upUnion (upUnion ha h) (upMono hb sdiff_subset)) e)
        exact .inr (uncutTreatment hg (upUnion h (upMono hb sdiff_subset)) e)
      refine ih _ ((size_remove 1 v vu).trans_eq hm) (removed hr 1 v) ?_ ?_ ?_ rfl
      · change t ∉ ancestors G (Function.update R 3 (R 3 \ {v}) 2)
        rwa [Function.update_of_ne (by decide)]
      · change t ∉ ancestors G (Function.update R 3 (R 3 \ {v}) 3)
        rw [Function.update_self]
        exact upMono hb sdiff_subset
      intro card M x
      rw [← hv card M x]
      change run _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _ = _
      rw [Function.update_self,Function.update_of_ne (by decide)]
      have e := delB hk M (disjoint_left.mp ab.symm hv') (by simp : v ∉ R 3 \ {v})
        (ne_of_mem_of_not_mem hv' tb) (ne_of_mem_of_not_mem hv' yb) q x
      rwa [← erase_eq,insert_erase hv',erase_eq,eq_comm] at e
    have emp := serialDrop hk hr hv (fun i hi => not_or.mp (fun e => d ⟨i,hi,e⟩))
      (fun i hi e => q ⟨i,hi,e⟩)
    apply Crit.Pruned.base
    simp [C_2,Crit.HoldsSets,Mut.graphSets,roleUnion,emp]

theorem sufficientStep (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ha : t ∉ ancestors G (R 2)) (hb : t ∉ ancestors G (R 3))
    (sep : DSep (under G {t}) {y} {t} (R 2)) : Shape03.H n G R := by
  apply GraphCond.Pruned.base
  right; right
  constructor
  · simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using sep.symm
  have eq : regroup ![[0], [1], [2], [3]] R = R := by
    funext i
    have hi := (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) i
    rcases hi with rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]
  rw [eq]
  apply pruned hg hr ha hb
  intro card M x
  have hk := acyclic_subgraph hg (sub_under G {t})
  have e := hv card (M.lift (sub_under G {t})) x
  rw [eval_score hr] at e
  change score M.joint t y (R 2) (R 3) x = M.effect t y x at e
  have nt : t ∉ ancestors (under G {t}) {y} := by
    intro h
    obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp h
    exact (apart hr).1 ((reach_from_sink (fun i => by simp [under]) p).trans (mem_singleton.mp hi))
  rw [Model.effect,upstream hk M nt,score] at e
  simp only [← singleton_union,markov hk M sep] at e
  exact e

end Serial

section FinalReduction
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem noDesc (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (ha : a ∈ A) (st : Stable3 G A B t a)
    (d : DSep G B {a} (A \ {a})) (p : Reach G a t) :
    t ∉ ancestors G A := by
  intro h
  obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp h
  have ne : a ≠ j := by
    rintro rfl
    exact reaches_asymm_of_ne hg p (ne_of_mem_of_not_mem ha ta).symm r
  have nb := disjoint_left.mp ab ha
  have at' := ne_of_mem_of_not_mem ha ta
  rw [← erase_eq] at d
  have corr (M : Model G (fun _ => Fin 2)) (z : Vec n 2) (v : Fin 2) :
      let u := Function.update z a v
      marg M.joint A z * (marg (M.doJoint {a} z) (insert t A) z * marg M.joint (insert t A) u) =
      marg M.joint A u * (marg (M.doJoint {a} u) (insert t A) u * marg M.joint (insert t A) z) := by
    let u := Function.update z a v
    let S := A.erase a
    have fac (w : Vec n 2) : adjusted M A B t w =
        cond M.joint {a} S w * adjusted M S B t w := by
      rw [adjusted,adjusted,mul_sum]
      refine sum_congr rfl fun v h => ?_
      have e := chain M S B a v
      rw [show insert a S = A from insert_erase ha, union_comm S B,markov hg M d.symm] at e
      have eq : cond M.joint {a} S v = cond M.joint {a} S w :=
        cond_congr _ _ _ (fixed_off (by simpa [S,ha] using ab.symm) h)
      rw [e,eq,mul_assoc]
    have eq : adjusted M S B t u = adjusted M S B t z := by
      unfold adjusted u
      rw [Adjustment.Signed.offUpdate nb]
      refine sum_congr rfl fun w _ => ?_
      have eq (U V : Finset (Fin n)) (h : a ∉ U ∪ V) :
          cond M.joint U V (Function.update w a v) = cond M.joint U V w :=
        cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      rw [eq S B (by simp [S,nb]),eq B {t} (by simp [nb,at'])]
    have mg (U : Finset (Fin n)) (h : a ∉ U) : marg M.joint U u = marg M.joint U z :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _

    have q := st 2 M z u (fun i h => Function.update_of_ne h _ _)
    rw [ratio3,ratio3,fac,fac,eq,cond,cond,singleton_union,insert_erase ha,
      mg S (notMem_erase _ _)] at q
    simp only [← mul_div_assoc,div_mul_eq_mul_div] at q
    rw [div_eq_div_iff (massPos _ _ _) (massPos _ _ _),div_mul_eq_mul_div,
      div_mul_eq_mul_div,div_left_inj₀ (massPos _ _ _)] at q
    apply mul_left_cancel₀ (adjPositive M S B t z).ne'
    linarith only [q]
  let J := bar G {a}
  have sub : J.Sub G := by intro i; unfold J bar; split; exact empty_subset _; exact Subset.rfl
  have ac := acyclic_subgraph hg sub
  obtain ⟨M,x,d,h⟩ := binary_copy J a
  let u := Function.update (x 0) a (x 1 a)
  have q := corr (M.lift sub) (x 0) (x 1 a)
  let S := A
  let L := insert t A
  have root (K : Finset (Fin n)) (h : a ∈ K) (z : Vec n 2) :
      marg (M.lift sub).joint K z = M.cpt a z (z a) * marg (M.doJoint {a} z) K z := by
    rw [marg_eq_agree,marg_eq_agree,mul_sum]
    apply sum_congr rfl
    intro w hw
    have e := mem_agree.mp hw a h
    change M.joint w = _
    rw [Model.doJoint,ite_eq_left (by simpa using e),← erase_eq,Model.joint,
      ← mul_prod_erase _ _ (mem_univ a),M.local_ a w z (by simp [J,bar]),e]
  dsimp only at q
  rw [root S ha,root S ha,
    root L (mem_insert_of_mem ha),root L (mem_insert_of_mem ha)] at q
  have eq : marg (M.doJoint {a} (x 0)) S (x 0) = marg (M.doJoint {a} u) S u := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (M.pos a (x 0) (x 0 a)).ne'
      (M.pos a u (u a)).ne') (mul_ne_zero (M.marg_doJoint_pos {a} L (x 0)).ne'
      (M.marg_doJoint_pos {a} L u).ne'))
    change M.cpt a (x 0) (x 0 a) * marg (M.doJoint {a} (x 0)) S (x 0) *
        (marg (M.doJoint {a} (x 0)) L (x 0) * (M.cpt a u (u a) * marg (M.doJoint {a} u) L u)) =
      M.cpt a u (u a) * marg (M.doJoint {a} u) S u *
        (marg (M.doJoint {a} u) L u * (M.cpt a (x 0) (x 0 a) * marg (M.doJoint {a} (x 0)) L (x 0))) at q
    linarith only [q]
  rw [M.doJoint_congr {a} (x0 := u) (x0' := x 1) (by simp [u])] at eq
  have low : (15/16 : ℝ) < marg (M.doJoint {a} (x 0)) S (x 0) := by
    refine (h 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {a} (x 1)) (M.sum_doJoint ac _ _)
    S u (x 1) (fun g => d j (bar_reaches_from hg (p.trans r))
      ((g _ hj).trans (Function.update_of_ne (Ne.symm ne) _ _)).symm) (h 1)
  linarith


/-- The remaining local statement about the treatment and the two summation sets. -/
private def UpstreamTest : Prop :=
  ∀ {n : ℕ} {G : Graph (Fin n)} {t a : Fin n} {A B : Finset (Fin n)},
    Acyclic G → t ∉ A → t ∉ B → Disjoint A B → a ∈ A →
    B.Nonempty → t ∉ ancestors G B →
    (∀ v ∈ B, ¬ DSep G {t} {v} (B \ {v})) →
    (∀ v ∈ B, ¬ DSep G A {v} (B \ {v})) →
    ¬ DSep G A {t} B → Stable3 G A B t a → DSep G B {a} (A \ {a})

theorem necessary_of_upstream (test : UpstreamTest) : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  refine reduce_necessary hg ?_ hr hv
  intro R hr hv red
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  by_cases dt : t ∈ ancestors G (R 3)
  · exact Pole.downstream hg hr hv red dt
  by_cases hb : R 3 = ∅
  · exact reducedEmpty hg hr hv red hb
  by_cases sc : DSep G (R 2) {t} (R 3)
  · exact screened hg hr hv sc
  obtain ⟨N,cov,cl,sep⟩ := anyGroup hr red
  by_cases h : ∃ a ∈ N.H ∩ R 2, Silent G N.H (R 2) (R 3) t a
  · obtain ⟨a,ha,mu⟩ := h
    obtain ⟨ah,ha⟩ := mem_inter.mp ha
    have st := silent_stable hg ta tb ab cov ah ha mu
    have d := test hg ta tb ab ha (ne_empty_iff_nonempty.mp hb) dt
      (fun i hi h => red.2 i hi (.inr h)) (fun i hi h => red.2 i hi (.inl h)) sc st
    have p : Reach G a t := by
      by_contra nt
      exact (red.1 _ ha).2 ⟨d,stableSep hg ta tb ab ha st nt d⟩
    have nt : t ∉ N.H := fun ht => leafCut hg ta tb ab ha ah mu st cl ht p
    exact Serial.sufficientStep hg hr hv (noDesc hg ta ab ha st d p) dt (sep nt)
  exact allTested hg hr hv red N cov sep h

end FinalReduction

namespace Dual
open Pole
variable {n m k : ℕ} {G : Graph (Fin n)} {t a : Fin n} {A B S : Finset (Fin n)}
private abbrev Net (G : Graph (Fin n)) (m : ℕ) := Model G (fun _ => Fin m)
private noncomputable def cross (A B : Finset (Fin n)) (t : Fin n)
    (M N : Net G m) (x : Vec n m) :=
  ∑ z ∈ off B x, cond M.joint A B z * marg N.joint (insert t B) z

private noncomputable def skip (A : Finset (Fin n)) (t a : Fin n)
    (N : Net G m) (x : Vec n m) := marg (skipLaw a N.cpt) (insert t A) x

private theorem skipPos (A : Finset (Fin n)) (t a : Fin n) (N : Net G m) (x : Vec n m) :
    0 < skip A t a N x :=
  marg_pos (fun _ => prod_nonneg fun _ _ => (N.pos _ _ _).le) _ (prod_pos fun _ _ => N.pos _ _ _)

private theorem crossPos (A B : Finset (Fin n)) (t : Fin n) (M N : Net G m) (x : Vec n m) :
    0 < cross A B t M N x := by
  apply sum_pos _ ⟨x,by simp [off]⟩
  intro z _
  exact mul_pos (div_pos (positive_margin M _ _) (positive_margin M _ _)) (positive_margin N _ _)

private theorem crossSelf (M : Net G m) (tb : t ∉ B) (x : Vec n m) :
    cross A B t M M x = adjusted M A B t x * marg M.joint {t} x := by
  rw [cross,adjusted,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [mul_assoc,← marg_congr M.joint {t} (z := z) (z' := x) (by simpa using memOff3 hz t tb)]
  simp only [cond,union_comm B {t},singleton_union,div_mul_cancel₀ _ (massPos M _ _)]

private theorem self (ta : t ∉ A) (tb : t ∉ B) (ha : a ∈ A) (st : Stable3 G A B t a)
    (M : Net G m) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    cross A B t M M x * skip A t a M x * marg M.joint (insert t A) u =
      cross A B t M M u * skip A t a M u * marg M.joint (insert t A) x := by
  have h := st m M x u e
  rw [ratio3,ratio3,← mul_div_assoc,← mul_div_assoc,div_eq_div_iff (massPos _ _ _) (massPos _ _ _)] at h
  rw [crossSelf M tb,crossSelf M tb,marg_congr M.joint {t} (z := u) (z' := x)
    (by simpa using e t (ne_of_mem_of_not_mem ha ta).symm),skip,skip,
    skip_eq M (mem_insert_of_mem ha),skip_eq M (mem_insert_of_mem ha)]
  linarith only [congrArg (· * marg M.joint {t} x) h]

private noncomputable def pair (M : Net G m) (N : Net G k) : Net G (Fintype.card (Fin m × Fin k)) where
  cpt := fun i z v => M.cpt i (fstV z) ((zipVal m k).symm v).1 *
    N.cpt i (sndV z) ((zipVal m k).symm v).2
  local_ := by
    intro i z w h
    rw [M.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      N.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
  pos := fun _ _ _ => mul_pos (M.pos _ _ _) (N.pos _ _ _)
  norm := by
    intro i z
    rw [zipOne,M.norm,N.norm,one_mul]

private theorem jointPair (M : Net G m) (N : Net G k) (w : Fin n → Zip m k) :
    (pair M N).joint w = M.joint (fstV w) * N.joint (sndV w) := by
  simp only [Model.joint,pair,prod_mul_distrib,fstV,sndV]

private theorem margPair (M : Net G m) (N : Net G k) (S) (w : Fin n → Zip m k) :
    marg (pair M N).joint S w = marg M.joint S (fstV w) * marg N.joint S (sndV w) := by
  rw [← zipSum]
  exact congrArg (fun f => marg f S w) (funext (jointPair M N))

private theorem skipPair (M : Net G m) (N : Net G k) (A t a) (w : Fin n → Zip m k) :
    skip A t a (pair M N) w = skip A t a M (fstV w) * skip A t a N (sndV w) := by
  unfold skip
  rw [← zipSum]
  refine congrArg (fun f => marg f _ w) (funext fun z => ?_)
  simp only [skipLaw,pair,prod_mul_distrib,fstV,sndV]

private theorem crossPair (M U : Net G m) (N V : Net G k) (A B t) (w : Fin n → Zip m k) :
    cross A B t (pair M N) (pair U V) w =
      cross A B t M U (fstV w) * cross A B t N V (sndV w) := by
  have e {l : ℕ} (P Q : Net G l) (x : Vec n l) :
      cross A B t P Q x =
        marg (fun z => cond P.joint A B z * marg Q.joint (insert t B) z) Bᶜ x := by
    simp [cross,marg,off]
  rw [e,e,e,← zipSum]
  refine congrArg (fun f => marg f _ w) (funext fun z => ?_)
  simp only [cond,margPair,← div_mul_div_comm]
  ring

private theorem pairTwin {M U : Net G m} {N V : Net G k} (h : Twin t M.cpt U.cpt)
    (g : Twin t N.cpt V.cpt) : Twin t (pair M N).cpt (pair U V).cpt := by
  intro i hi
  funext z v
  simp [pair,h i hi,g i hi]

private noncomputable def tag (t : Fin n) (M N : Net G m) :
    Net G (Fintype.card (Fin m × Fin 2)) where
  cpt := fun i z v =>
    if i = t ∧ ((zipVal m 2).symm v).2 ≠ 0 then
      N.cpt i (fstV z) ((zipVal m 2).symm v).1 * (1/2)
    else M.cpt i (fstV z) ((zipVal m 2).symm v).1 * (1/2)
  local_ := by
    intro i z w h
    rw [M.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      N.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj])]
  pos := by intro i z v; split <;> exact mul_pos (Model.pos _ _ _ _) (by norm_num)
  norm := by
    intro i z
    rw [← Equiv.sum_comp (zipVal m 2)]
    by_cases h : i = t <;>
      simp [Fintype.sum_prod_type,Fin.sum_univ_two,h,sum_add_distrib,← sum_mul,M.norm,N.norm]
    · ring
    rw [← mul_sum,M.norm]; norm_num

private theorem sameB (hg : Acyclic G) (nt : t ∉ ancestors G B)
    {M N : Net G m} (tw : Twin t M.cpt N.cpt) (x) :
    marg M.joint B x = marg N.joint B x := by
  have hc (i) (hi : i ∈ ancestors G B) : G i ⊆ ancestors G B :=
    fun _ e => ancestors_parent_closed _ _ hi e
  unfold Model.joint
  rw [ancestral hg M.cpt M.local_ M.norm hc _ (seed_mem_ancestors _ _),
    ancestral hg N.cpt N.local_ N.norm hc _ (seed_mem_ancestors _ _)]
  exact sum_congr rfl fun z _ => prod_congr rfl fun i hi => by rw [tw i (ne_of_mem_of_not_mem hi nt)]

private theorem mark (t : Fin n) (M N : Net G m) (z : Fin n → Zip m 2) (hz : sndV z t = 0)
    (i : Fin n) :
    (tag t M N).cpt i z (z i) = (pair M (Binary.fair G)).cpt i z (z i) := by
  by_cases e : i = t
  · subst i; simp [tag,pair,show ((zipVal m 2).symm (z t)).2 = 0 from hz,Binary.fair]
  simp [tag,pair,e,Binary.fair]

private theorem unmark (M N : Net G m) (tw : Twin t M.cpt N.cpt)
    (z : Fin n → Zip m 2) (hz : sndV z t ≠ 0)
    (i : Fin n) :
    (tag t M N).cpt i z (z i) = (pair N (Binary.fair G)).cpt i z (z i) := by
  by_cases e : i = t
  · subst i; simp [tag,pair,show ((zipVal m 2).symm (z t)).2 ≠ 0 from hz,Binary.fair]
  simp [tag,pair,e,Binary.fair,tw i e]

private theorem tagMarg {M N : Net G m} (tw : Twin t M.cpt N.cpt) (S)
    (x : Fin n → Zip m 2) :
    marg (tag t M N).joint (insert t S) x =
    if sndV x t = 0 then marg (pair M (Binary.fair G)).joint (insert t S) x
    else marg (pair N (Binary.fair G)).joint (insert t S) x := by
  simp only [marg_eq_agree]
  split
  · next h =>
      refine sum_congr rfl fun z hz => prod_congr rfl fun i _ => mark _ _ _ _ ?_ _
      simpa only [sndV,mem_agree.mp hz _ (mem_insert_self _ _)] using (show sndV x t = 0 from h)
  · next h =>
      refine sum_congr rfl fun z hz => prod_congr rfl fun i _ => unmark _ _ tw _ ?_ _
      simpa only [sndV,mem_agree.mp hz _ (mem_insert_self _ _)] using h

private theorem fairBit (ht : t ∉ S) (x : Vec n 2) (u : Fin 2) :
    marg (Binary.fair G).joint (insert t S) (Function.update x t u) =
      marg (Binary.fair G).joint S x / 2 := by
  have e (v : Fin 2) :
      marg (Binary.fair G).joint (insert t S) (Function.update x t v) =
      marg (Binary.fair G).joint (insert t S) (Function.update x t u) := by
    rw [marg_eq_agree,marg_eq_agree]
    refine sum_nbij' (fun z => Function.update z t u) (fun z => Function.update z t v)
      ?_ ?_ ?_ ?_ (fun _ _ => rfl)
    · intro w hw
      refine mem_agree.mpr fun i hi => ?_
      by_cases h : i = t
      · simp [h]
      simpa [Function.update_of_ne h] using mem_agree.mp hw i hi
    · intro w hw
      refine mem_agree.mpr fun i hi => ?_
      by_cases h : i = t
      · simp [h]
      simpa [Function.update_of_ne h] using mem_agree.mp hw i hi
    · intro w hw
      have h : w t = v := by simpa using mem_agree.mp hw t (mem_insert_self _ _)
      rw [Function.update_idem,← h,Function.update_eq_self]
    intro w hw
    have h : w t = u := by simpa using mem_agree.mp hw t (mem_insert_self _ _)
    rw [Function.update_idem,← h,Function.update_eq_self]
  rw [← sum_marg_insert _ ht x,Fin.sum_univ_two,e 0,e 1]
  ring

private theorem baseMarg {M N : Net G m} (tw : Twin t M.cpt N.cpt) (ht : t ∉ S)
    (x : Fin n → Zip m 2) :
    marg (tag t M N).joint S x =
    (marg (pair M (Binary.fair G)).joint S x + marg (pair N (Binary.fair G)).joint S x) / 2 := by
  have ef (i : Fin m) (j : Fin 2) : fstV (Function.update x t (zipVal m 2 (i,j))) =
      Function.update (fstV x) t i := by
    funext v; by_cases h : v = t <;> simp [h,fstV]
  have es (i : Fin m) (j : Fin 2) : sndV (Function.update x t (zipVal m 2 (i,j))) =
      Function.update (sndV x) t j := by
    funext v; by_cases h : v = t <;> simp [h,sndV]
  rw [← sum_marg_insert _ ht x,← Equiv.sum_comp (zipVal m 2)]
  simp only [Fintype.sum_prod_type,Fin.sum_univ_two,tagMarg tw,margPair,es,ef,Function.update_self,
    ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,fairBit ht,sum_add_distrib,← sum_mul]
  rw [sum_marg_insert M.joint ht (fstV x),sum_marg_insert N.joint ht (fstV x)]
  ring

private theorem markedCross (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    {M N : Net G m} (tw : Twin t M.cpt N.cpt) (x : Fin n → Zip m 2) (hz : sndV x t = 0) :
    cross A B t (tag t M N) (tag t M N) x =
      (cross A B t M M (fstV x) + cross A B t N M (fstV x)) *
        cross A B t (Binary.fair G) (Binary.fair G) (sndV x) / 2 := by
  let F := Binary.fair G
  have e (z) : marg (pair M F).joint B z = marg (pair N F).joint B z := by
    rw [margPair,margPair,sameB hg nt tw]
  rw [add_mul,← crossPair M M F F,← crossPair N M F F,
    cross,cross,cross,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro z h
  have c : sndV z t = 0 := by simp only [sndV,memOff3 h t tb] at *; exact hz
  rw [tagMarg tw,ite_eq_left c,cond,cond,cond,baseMarg tw (by simp [ht,tb] : t ∉ A ∪ B),baseMarg tw tb,e]
  change (_ / 2 / ((marg (pair N F).joint B z + marg (pair N F).joint B z) / 2)) * _ = _
  rw [show (marg (pair N F).joint B z + marg (pair N F).joint B z) / 2 =
    marg (pair N F).joint B z by ring]
  ring

private theorem balance (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    (ha : a ∈ A) (st : Stable3 G A B t a) {M N : Net G m} (tw : Twin t M.cpt N.cpt)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    cross A B t N M x * skip A t a M x * marg M.joint (insert t A) u =
      cross A B t N M u * skip A t a M u * marg M.joint (insert t A) x := by
  let f := Binary.fair G
  let z : Vec n 2 := fun _ => 0
  let W := tag t M N
  have hz (w : Vec n m) : sndV (zipV w z) t = 0 := by rw [sz]
  have mw (w : Vec n m) : marg W.joint (insert t A) (zipV w z) =
      marg M.joint (insert t A) w * marg f.joint (insert t A) z := by
    rw [tagMarg tw,ite_eq_left (hz w),margPair,fz,sz]
  have sw (w : Vec n m) :
      skip A t a W (zipV w z) = skip A t a M w * skip A t a f z := by
    refine Eq.trans ?_ (show skip A t a (pair M f) (zipV w z) = _ by rw [skipPair,fz,sz])
    rw [skip,skip,marg_eq_agree,marg_eq_agree]
    refine sum_congr rfl fun v hv => prod_congr rfl fun i _ => mark _ _ _ _ ?_ _
    have eq := mem_agree.mp hv t (mem_insert_self _ _)
    exact (congrArg (fun u => ((zipVal m 2).symm u).2) eq).trans (hz w)
  have cw (w : Vec n m) :
      cross A B t W W (zipV w z) = (cross A B t M M w + cross A B t N M w) *
        cross A B t f f z / 2 := by rw [markedCross hg ht tb nt tw _ (hz w),fz,sz]
  have q := self ht tb ha st W (zipV x z) (zipV u z) (fun i hi => by simp [zipV,e i hi])
  rw [cw,cw,sw,sw,mw,mw] at q
  let r := cross A B t f f z * skip A t a f z * marg f.joint (insert t A) z
  have pr : 0 < r := mul_pos (mul_pos (crossPos _ _ _ _ _ _) (skipPos _ _ _ _ _))
    (positive_margin _ _ _)
  apply mul_right_cancel₀ pr.ne'
  unfold r f
  unfold f at q
  linarith only [q,congrArg (· * (cross A B t (Binary.fair G) (Binary.fair G) z *
    skip A t a (Binary.fair G) z * marg (Binary.fair G).joint (insert t A) z)) (self ht tb ha st M x u e)]

private theorem reverseTw {M N : Net G m} (h : Twin t M.cpt N.cpt) : Twin t N.cpt M.cpt :=
  fun i hi => (h _ hi).symm

private theorem first {q r p u v w : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      blend s 1 q * blend s 1 r * blend s 1 p = blend s 1 u * blend s 1 v * blend s 1 w) :
    q + r + p = u + v + w := by
  have x := h 1 (by norm_num) (by norm_num)
  have y := h (1/2) (by norm_num) (by norm_num)
  have z := h (1/3) (by norm_num) (by norm_num)
  unfold blend at x y z
  linarith only [x,y,z]

private theorem ratioBlend (s v u : ℝ) (p : v ≠ 0) :
    blend s 1 (u/v) = blend s v u / v := by
  unfold blend
  rw [add_div,mul_div_cancel_right₀ _ p,mul_one,mul_div_assoc]

private theorem rule (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    (ha : a ∈ A) (st : Stable3 G A B t a) {M N L : Net G m}
    (h : Twin t L.cpt M.cpt) (g : Twin t L.cpt N.cpt)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    cross A B t L N x / cross A B t L M x + skip A t a N x / skip A t a M x +
        marg N.joint (insert t A) u / marg M.joint (insert t A) u =
      cross A B t L N u / cross A B t L M u + skip A t a N u / skip A t a M u +
        marg N.joint (insert t A) x / marg M.joint (insert t A) x := by
  apply first
  intro s lo hi
  let W := mixedTable M N t s lo hi
  have mw : Twin t W.cpt L.cpt := by
    intro i ne; funext z v; simp [W,mixedTable,ne,h i ne]
  have mn : Twin t M.cpt N.cpt := fun i ne => (h i ne).symm.trans (g i ne)
  have ma (S z) : blend s (marg M.joint S z) (marg N.joint S z) = marg W.joint S z := by
    rw [mixedLaw M N t _ lo hi mn,margBlend]
  have sk (z) : blend s (skip A t a M z) (skip A t a N z) = skip A t a W z := by
    unfold skip
    rw [mixedSkip M N mn (ne_of_mem_of_not_mem ha ht).symm _ lo hi,margBlend]
  have cr (z) : blend s (cross A B t L M z) (cross A B t L N z) = cross A B t L W z := by
    unfold cross
    simp only [← ma,blend,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [ratioBlend _ _ _ (crossPos _ _ _ _ _ _).ne',ratioBlend _ _ _ (skipPos _ _ _ _ _).ne',
    ratioBlend _ _ _ (massPos M _ _),ratioBlend _ _ _ (crossPos _ _ _ _ _ _).ne',
    ratioBlend _ _ _ (skipPos _ _ _ _ _).ne',ratioBlend _ _ _ (massPos M _ _),
    cr,cr,sk,sk,ma,ma,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    balance hg ht tb nt ha st mw x u e,balance hg ht tb nt ha st (reverseTw h) x u e]

private def Uniform (G : Graph (Fin n)) (A B : Finset (Fin n)) (t : Fin n) : Prop :=
  ∀ {m : ℕ} {L M N : Net G m}, Twin t L.cpt M.cpt → Twin t L.cpt N.cpt → ∀ x,
    cross A B t L N x / cross A B t L M x =
    marg N.joint (insert t A) x / marg M.joint (insert t A) x

private theorem twoScale {x y z b c d : ℝ} (h : x + y + z = 0)
    (h1 : b*x+c*y+d*z = 0) (h2 : b*b*x+c*c*y+d*d*z = 0) :
    (b-c)*(b-d)*x = 0 := by
  linarith only [congrArg (c*d * ·) h,congrArg ((c+d) * ·) h1,h2]

private theorem tagRule (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    (ha : a ∈ A) (st : Stable3 G A B t a) {M N L : Net G m}
    (h : Twin t L.cpt M.cpt) (g : Twin t L.cpt N.cpt)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    {P Q R : Net G k} (hp : Twin t P.cpt Q.cpt) (hr : Twin t P.cpt R.cpt) (z : Vec n k) :
    (cross A B t P R z / cross A B t P Q z) *
        (cross A B t L N x / cross A B t L M x - cross A B t L N u / cross A B t L M u) +
    (skip A t a R z / skip A t a Q z) * (skip A t a N x / skip A t a M x - skip A t a N u / skip A t a M u) +
    (marg R.joint (insert t A) z / marg Q.joint (insert t A) z) *
      (marg N.joint (insert t A) u / marg M.joint (insert t A) u -
       marg N.joint (insert t A) x / marg M.joint (insert t A) x) = 0 := by
  have f := rule hg ht tb nt ha st (pairTwin hp h) (pairTwin hr g) (zipV z x) (zipV z u)
    (fun i hi => by simp [zipV,e i hi])
  simp only [crossPair,skipPair,margPair,fz,sz,← div_mul_div_comm] at f
  linarith only [f]

private theorem splitDual (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    (ha : a ∈ A) (st : Stable3 G A B t a) (nu : ¬ Uniform G A B t)
    {M N L : Net G m} (h : Twin t L.cpt M.cpt) (g : Twin t L.cpt N.cpt)
    (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i) :
    cross A B t L N x / cross A B t L M x = cross A B t L N u / cross A B t L M u := by
  unfold Uniform at nu
  push Not at nu
  obtain ⟨k,P,Q,R,hp,hr,z,ne⟩ := nu
  let b := cross A B t P R z / cross A B t P Q z
  let c := skip A t a R z / skip A t a Q z
  let d := marg R.joint (insert t A) z / marg Q.joint (insert t A) z
  let i := cross A B t L N x / cross A B t L M x - cross A B t L N u / cross A B t L M u
  let j := skip A t a N x / skip A t a M x - skip A t a N u / skip A t a M u
  let l := marg N.joint (insert t A) u / marg M.joint (insert t A) u -
       marg N.joint (insert t A) x / marg M.joint (insert t A) x
  have r := tagRule hg ht tb nt ha st h g x u e hp hr z
  have e0 : i+j+l=0 := by unfold i j l; linarith only [rule hg ht tb nt ha st h g x u e]
  have e1 : b*i+c*j+d*l=0 := r
  have e2 : b*b*i+c*c*j+d*d*l=0 := by
    have f := tagRule hg ht tb nt ha st h g x u e (pairTwin hp hp) (pairTwin hr hr) (zipV z z)
    simp only [crossPair,skipPair,margPair,fz,sz,← div_mul_div_comm] at f
    exact f
  apply sub_eq_zero.mp
  change i = 0
  by_contra ni
  have bd : b - d ≠ 0 := sub_ne_zero.mpr ne
  have bc := sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp (twoScale e0 e1 e2)).resolve_right ni)).resolve_right bd)
  have l0 : l = 0 := by
    apply (mul_eq_zero.mp (show (b-d)*l=0 from ?_)).resolve_left bd
    rw [← bc] at e1
    linarith only [e1,congrArg (b * ·) e0]
  have ji : j = -i := by linarith only [e0,l0]
  have eq (z : Vec n m) : cross A B t L N z / cross A B t L M z =
      skip A t a N z / skip A t a M z := by
    have q := tagRule hg ht tb nt ha st h g x u e h g z
    change _ * i + _ * j + _ * l = 0 at q
    rw [ji,l0,mul_zero,add_zero,mul_neg,← sub_eq_add_neg,← sub_mul] at q
    exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_right ni)
  have ij : i = j := by unfold i j; rw [eq,eq]
  exact ni (by linarith only [ji,ij])

private noncomputable def blank (t : Fin n) (M : Net G m) (x : Vec n m) : Net G m where
  cpt i z := if i = t then M.cpt i x else M.cpt i z
  local_ := by intro i z w h; rw [M.local_ i z w h]
  pos := by intro i z v; split <;> apply M.pos
  norm := by intro i z; split <;> apply M.norm

private theorem blankTwin (t : Fin n) (M : Net G m) (x : Vec n m) :
    Twin t M.cpt (blank t M x).cpt := by
  intro i ne; funext z; simp [blank,ne]

private theorem blankMass (hg : Acyclic G) (nt : t ∉ ancestors G B)
    (M : Net G m) (x w : Vec n m) :
    marg (blank t M x).joint (insert t B) w =
    marg M.joint B w * marg (blank t M x).joint {t} w := by
  let K := bar G {t}
  let W := blank t M x
  let N : Net K m := {
    cpt := W.cpt
    local_ := by
      intro i v u h
      by_cases e : i = t
      · simp [W,blank,e]
      exact W.local_ i v u (by simpa [K,bar,e] using h)
    pos := W.pos
    norm := W.norm }
  have sub : K.Sub G := by intro i; unfold K bar; split; exact empty_subset _; exact Subset.rfl
  have ac := acyclic_subgraph hg sub
  have d : DSep K {t} B ∅ := by
    apply marginal_sep
    intro i p h
    have b := root_source (G := K) (by simp [K,bar]) p
    subst i
    obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp h
    exact nt (anc_iff_reaches.mpr ⟨_,hj,reaches_sub sub r⟩)
  have q := markov ac N d w
  rw [cond,cond,singleton_union,union_empty,union_empty,marg_empty,← N.doJoint_empty w,
    N.sum_doJoint ac,div_one,N.doJoint_empty,div_eq_iff (massPos N _ _),mul_comm] at q
  rw [sameB hg nt (blankTwin t M x)]
  exact q

private theorem crossBlank (hg : Acyclic G) (ab : Disjoint A B)
    (nt : t ∉ ancestors G B) (tb : t ∉ B)
    (M : Net G m) (x w : Vec n m) :
    cross A B t M (blank t M x) w = marg M.joint A w * marg (blank t M x).joint {t} w := by
  rw [cross,← sumMargSet _ ab.symm w,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  rw [blankMass hg nt,cond,← mul_assoc,div_mul_cancel₀ _ (massPos M _ _),union_comm,
    marg_congr (blank t M x).joint {t} (z := z) (z' := w) (by simpa using memOff3 hz t tb)]

private theorem crossSmooth (M : Net G m) (ab : Disjoint A B) (tb : t ∉ B) (w) :
    cross A B t M M w = Bridge.smooth M t B A w * marg M.joint A w :=
  (crossSelf M tb _).trans (Serial.smoothAdj M ab tb w)

private theorem reduce (hg : Acyclic G) (ht : t ∉ A) (tb : t ∉ B) (nt : t ∉ ancestors G B)
    (ab : Disjoint A B) (ha : a ∈ A) (st : Stable3 G A B t a) (nu : ¬ Uniform G A B t)
    (rd : ∀ v ∈ B, ¬ DSep G {t} {v} (B \ {v})) (red : ∀ v ∈ B, ¬ DSep G A {v} (B \ {v})) :
    DSep G B {a} (A \ {a}) := by
  rw [← erase_eq]
  apply Bridge.complete hg tb ht ab.symm ha rd red
  intro m M x
  apply Serial.eraseSmooth M ht ab ha
  intro v
  let u := Function.update x a v
  have h := splitDual hg ht tb nt ha st nu (blankTwin t M x) (fun _ _ => rfl : Twin t M.cpt M.cpt)
    x u (fun i hi => Function.update_of_ne hi _ _)
  have eq (z) : cross A B t M M z / cross A B t M (blank t M x) z =
      Bridge.smooth M t B A z / marg (blank t M x).joint {t} z := by
    rw [crossSmooth M ab tb,crossBlank hg ab nt tb,mul_comm (marg M.joint A z),
      mul_div_mul_right _ _ (massPos _ _ _)]
  rw [eq,eq,marg_congr (blank t M x).joint {t} (z := u) (z' := x)
    (by simp [u,Function.update_of_ne (ne_of_mem_of_not_mem ha ht).symm]),
    div_left_inj₀ (massPos _ _ _)] at h
  exact h

end Dual

namespace Dual
open Pole Adjustment.Signed
variable {n m : ℕ} {G : Graph (Fin n)} {t a : Fin n} {A B S : Finset (Fin n)}

private theorem factorMass (hg : Acyclic G) (ab : Disjoint A B)
    (nt : t ∉ ancestors G B) (na : t ∉ ancestors G A) (tb : t ∉ B)
    (u : Uniform G A B t) (M : Net G m) (x : Vec n m) :
    cross A B t M M x = marg M.joint (insert t A) x := by
  have h := u (L := M) (M := blank t M x) (N := M) (blankTwin t M x) (fun _ _ => rfl) x
  rw [crossBlank hg ab nt tb, blankMass hg na, div_left_inj₀
    (mul_ne_zero (massPos M _ _) (massPos _ _ _))] at h
  exact h

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem generalMass (hg : Acyclic G) (ab : Disjoint A B)
    (nt : t ∉ ancestors G B) (na : t ∉ ancestors G A) (tb : t ∉ B)
    (u : Uniform G A B t) (M : LawOn G V) (x : Fin n → V) :
    (∑ z ∈ off B x, cond M.joint A B z * marg M.joint (insert t B) z) =
    marg M.joint (insert t A) x := by
  let e := fun _ : Fin n => Fintype.equivFin V
  let N := Relay.convertModel M e
  let E := Relay.changeSpace e
  have eq (z w : Fin n → V) (i) : E z i = E w i ↔ z i = w i := (e i).injective.eq_iff
  have ct (z : Fin n → V) (i) : N.cpt i (E z) (E z i) = M.cpt i z (z i) := by
    change M.cpt i (E.symm (E z)) ((e i).symm (e i (z i))) = _
    simp
  have hm (S : Finset (Fin n)) (w) : marg M.joint S w = marg N.joint S (E w) := by
    have h (z) : N.joint (E z) = M.joint z := prod_congr rfl fun i _ => ct z i
    rw [marg,marg,sum_filter,sum_filter,← E.sum_comp]
    exact sum_congr rfl fun z _ => by simp only [eq,h]; split_ifs <;> rfl
  rw [hm,← factorMass hg ab nt na tb u,cross,off,off,sum_filter,sum_filter,← E.sum_comp]
  exact sum_congr rfl fun z _ => by simp only [eq,cond,hm]

private theorem agreeOff {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {z w : ι → V}
    (h : w ∈ off S z) : ∀ i ∉ S, w i = z i := (mem_filter.mp h).2

private theorem weigh {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} (M : LawOn G V) (f : (ι → V) → ℝ) (S : Finset ι)
    (hf : ∀ w z, (∀ i ∈ S, w i = z i) → f w = f z) (x) :
    marg (fun w => M.joint w * f w) S x = marg M.joint S x * f x := by
  rw [marg,marg,sum_mul]
  exact sum_congr rfl fun w hw => by rw [hf w x (mem_filter.mp hw).2]

private theorem allMass (P : (Fin n → V) → ℝ) (S : Finset (Fin n)) (x) :
    ∑ z ∈ off S x, marg P S z = marg P ∅ x := by
  simpa only [union_empty] using sumMargSet P (A := ∅) (B := S) (by simp) x

private theorem screen (hg : Acyclic G) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (nt : t ∉ ancestors G B) (na : t ∉ ancestors G A)
    (u : Uniform G A B t) : DSep G A {t} B := by
  by_contra hn
  obtain ⟨i,hi,j,hj,link⟩ := uniformWitness hg hn
  obtain rfl := mem_singleton.mp hj
  obtain ⟨V,F,E,W,D,f,g,_,_,good⟩ := link
  let M := D.law
  let x : Fin n → V := fun _ => Classical.choice W
  let R (w : Fin n → V) := M.joint w * (f (w i) * g (w j))
  let P (w : Fin n → V) := M.joint w * f (w i)
  let Q (w : Fin n → V) := M.joint w * g (w j)
  let J (w : Fin n → V) := marg P (A ∪ B) w / marg M.joint B w * marg Q (insert j B) w
  have b1 : Disjoint {j} B := disjoint_singleton_left.mpr tb
  have b2 : Disjoint (insert j A) B := disjoint_insert_left.mpr ⟨tb,ab⟩
  have a1 : Disjoint A {j} := disjoint_singleton_right.mpr ta
  have q : marg R ∅ x = ∑ w ∈ off ((insert j A) ∪ B) x, J w := by
    rw [← allMass R (insert j A) x,splitSum b2]
    refine sum_congr rfl fun z _ => ?_
    have r : marg R (insert j A) z = marg M.joint (insert j A) z * (f (z i) * g (z j)) :=
      weigh M (fun w => f (w i) * g (w j)) _ (by
        intro w v e; rw [e i (mem_insert_of_mem hi),e j (mem_insert_self _ _)]) z
    rw [r,← generalMass hg ab nt na tb u,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    have pf : marg P (A ∪ B) w = marg M.joint (A ∪ B) w * f (w i) :=
      weigh M (fun v => f (v i)) _ (by intro v d e; rw [e i (mem_union_left _ hi)]) w
    have qg : marg Q (insert j B) w = marg M.joint (insert j B) w * g (w j) :=
      weigh M (fun v => g (v j)) _ (by intro v d e; rw [e j (mem_insert_self _ _)]) w
    unfold J
    rw [pf,qg,agreeOff hw i (disjoint_left.mp ab hi),agreeOff hw j tb,cond]
    ring
  have te : insert j A ∪ B = B ∪ (A ∪ {j}) := by rw [union_comm A, singleton_union, union_comm B]
  rw [te,splitSum (show Disjoint B (A ∪ {j}) from disjoint_union_right.mpr ⟨ab.symm,b1.symm⟩),
    ← allMass R B x] at q
  apply (ne_of_gt _ q)
  apply sum_lt_sum_of_nonempty ⟨x,by simp [off]⟩
  intro z _
  rw [splitSum a1]
  have inner (w) : (∑ v ∈ off {j} w, J v) =
      marg P (A ∪ B) w / marg M.joint B w * marg Q B w := by
    rw [← sumMargSet Q b1 w, mul_sum,singleton_union]
    refine sum_congr rfl fun v hv => ?_
    have e := agreeOff hv
    unfold J
    rw [marg_congr P _ (z := v) (z' := w) (fun k hk => e k
      (disjoint_left.mp (disjoint_union_left.mpr ⟨a1,b1.symm⟩) hk)),
      marg_congr M.joint B (z := v) (z' := w) (fun k hk => e k (disjoint_left.mp b1.symm hk))]
  have outer : (∑ w ∈ off A z, ∑ v ∈ off {j} w, J v) =
      marg P B z / marg M.joint B z * marg Q B z := by
    rw [← sumMargSet P ab z,sum_div,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    have e : ∀ k ∈ B, w k = z k := fun k hk => agreeOff hw k (disjoint_left.mp ab.symm hk)
    rw [inner,marg_congr M.joint B e,marg_congr Q B e]
  rw [outer,div_mul_eq_mul_div,div_lt_iff₀ (Adjustment.Signed.pos M _ _)]
  have d := good z
  rw [delta,oneMoment,sub_pos] at d
  exact d

end Dual

namespace Compare
open Bridge Pole Dual
variable {n m : ℕ} {G : Graph (Fin n)} {t y a d : Fin n} {A B H X Z : Finset (Fin n)}
private def Same (G : Graph (Fin n)) (y : Fin n) (A B : Finset (Fin n)) :=
  ∀ m (M : Model G (fun _ => Fin m)) (U : Net G m), Twin y M.cpt U.cpt → ∀ (x : Vec n m) (g : Fin m → ℝ),
    (∑ z ∈ off A x, cond M.joint A B z *
      (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)) =
    ∑ z ∈ off A x, cond U.joint A B z *
      (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)

private theorem transfer (hv : Same G y A B)
    (M : Model G (fun _ => Fin m)) (U : Net G m) (tw : Twin y M.cpt U.cpt) (g : Fin m → ℝ)
    (x : ∀ i, Fin m) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) A z = 0) :
    (∑ z ∈ off A x, cond M.joint A B z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) A z /
        marg M.joint A z)) =
    ∑ z ∈ off A x, cond U.joint A B z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) A z /
        marg M.joint A z) := by
  classical
  let f (w : ∀ i, Fin m) (i : Fin n) := L i w (w i)
  let K (s : ℝ) (w : ∀ i, Fin m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin m) := M.joint w * ∏ i, K s w i
  let Q (s : ℝ) (w : Vec n m) := U.joint w * ∏ i ∈ univ.erase y, K s w i
  let q (z : ∀ i, Fin m) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) A z
  have expn (s : ℝ) (w : ∀ i, Fin m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin m) :
      marg (fun w => g (w y) * P s w) A z = (1-s)^H.card * q z := by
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
      ∃ N : Model G (fun _ => Fin m), N.joint = P s ∧
          ∃ V : Net G m, V.joint = Q s ∧ Twin y N.cpt V.cpt := by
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

    let V : Net G m := {
      cpt i := if i = y then U.cpt i else N.cpt i
      local_ := by intro i w w' h; split; exact U.local_ i w w' h; exact N.local_ i w w' h
      pos := by intro i w v; split; exact U.pos _ _ _; exact N.pos _ _ _
      norm := by intro i w; split; exact U.norm _ _; exact N.norm _ _ }
    refine ⟨N,?_,V,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    · funext w
      unfold Q Model.joint
      rw [← mul_prod_erase _ _ (mem_univ y),← mul_prod_erase _ (fun i => U.cpt i w (w i)) (mem_univ y),
        mul_assoc,← prod_mul_distrib]
      congr 1
      · simp [V]
      exact prod_congr rfl fun i hi => by
        have ne := (mem_erase.mp hi).1
        simp [V,ne,N,tw i ne,K,f]
    intro i hi
    simp [V,hi]
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin m) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  have polQ (S : Finset (Fin n)) (z : ∀ i, Fin m) :
      Pol (fun s => marg (Q s) S z) := by
    apply pol_sum _ (fun w s => Q s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  let num (z : Vec n m) (s : ℝ) := (marg (P s) (A ∪ B) z * marg (Q s) B z -
    marg (Q s) (A ∪ B) z * marg (P s) B z) * q z
  let den (z : Vec n m) (s : ℝ) := (marg (P s) B z * marg (Q s) B z) * marg (P s) A z
  have frac (z s) (hs : 0 < s) (he : s ≤ 1) : num z s / den z s =
      cond (P s) A B z * (q z / marg (P s) A z) -
      cond (Q s) A B z * (q z / marg (P s) A z) := by
    obtain ⟨W,e,V,eq,_⟩ := ex s hs he
    unfold num den cond
    rw [← e,← eq,← div_mul_div_comm,← sub_mul,div_sub_div _ _ (massPos W _ _) (massPos V _ _),mul_comm (marg V.joint (A ∪ B) z)]
  have pn (z) : Pol (num z) := by
    have p := pol_mul (pol _ z) (polQ _ z) (f := fun s => marg (P s) (A ∪ B) z)
      (g := fun s => marg (Q s) B z)
    have p' := pol_mul (polQ _ z) (pol _ z) (f := fun s => marg (Q s) (A ∪ B) z)
      (g := fun s => marg (P s) B z)
    have neg := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) p'
    apply pol_mul _ (show Pol (fun _ => q z) from ⟨0,deg_const 0 _⟩)
    simpa only [sub_eq_add_neg,neg_one_mul] using pol_add p neg
  have h : ∑ z ∈ off A x, num z 1 / den z 1 = 0 := by
    apply interpolate_sum _ num den (fun _ => 0) pn
      (fun z => pol_mul (pol_mul (pol _ _) (polQ _ _)) (pol _ _))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs he
      obtain ⟨N,e,V,ev,tv⟩ := ex s hs he.le
      have eq := hv m N V tv x g
      rw [e,ev] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr he) H.card).ne'
      rw [mul_zero,← sub_eq_zero.mpr eq,← sum_sub_distrib,mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [frac z s hs he.le,signed]
      ring
    intro z s hs he
    obtain ⟨N,e,V,ev,tv⟩ := ex s hs he
    unfold den
    rw [← e,← ev]
    exact mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  have eu : Q 1 = U.joint := by funext w; simp [Q,K]
  simp only [fun z => frac z 1 zero_lt_one le_rfl,ep,eu,sum_sub_distrib,sub_eq_zero] at h
  exact h


private noncomputable def other (H A B : Finset (Fin n)) (P : Test G) (U : Net G P.k) :=
  ∑ z ∈ off A P.x, cond U.joint A B z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) A z / marg P.M.joint A z)

private theorem identity (hG : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B)
    (hv : Same G y A B) (N : Group3 G A t y) (P : Test G) (U : Net G P.k) (tw : Twin y P.M.cpt U.cpt)
    (norm : ∀ a ∈ N.H ∩ A, Center P a) : left N.H A B P = other N.H A B P U := by
  classical
  let M := P.M
  let x := P.x
  let K := P.K
  have loc := P.loc
  have bound := P.bd
  let z : Scene n P.k := fun i => paint n P.k (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n P.k) (v : Colors n P.k) := flag3 N K i (Function.update w i v)
  let g (v : Colors n P.k) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply flag3_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n P.k) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n P.k) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) A v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply flag3_zero hG hy N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  have twin : Twin y (wide M).cpt (wide U).cpt := by
    intro i hi
    funext w v
    simp [wide,M,tw i hi]
  have e := transfer hv (wide M) (wide U) twin g z N.H L ll (flag3_norm hG N M K
    (fun i hi ia => norm i (mem_inter.mpr ⟨hi,ia⟩)))
    (fun i w v => flag3_bound N bound i _) zero
  let k (w : Fin n → Fin P.k) := ∏ i ∈ N.H, K i w
  have e' (W : Scene n P.k → ℝ) (w : Scene n P.k) :
      g (w y) * W w * ∏ i ∈ N.H, L i w (w i) = W w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,flag3_all]
  have ratio (u : Scene n P.k) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) A u / marg (wide M).joint A u =
        marg (fun w => M.joint w * k w) A (core ∘ u) / marg M.joint A (core ∘ u) := by
    have h := wide_marg M A u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected M z ab (fun v => marg (fun w => M.joint w * k w) A v / marg M.joint A v),
    projected U z ab (fun v => marg (fun w => M.joint w * k w) A v / marg M.joint A v),zx] at e
  exact e

private theorem otherPair (P Q : Test G) (U : Net G P.k) (H : Finset (Fin n)) :
    other H A B (pairTest P Q) (Dual.pair U Q.M) = other H A B P U * left H A B Q := by
  let f (T : Test G) (R : Net G T.k) (z : Vec n T.k) :=
    cond R.joint A B z *
      (marg (fun w => T.M.joint w * ∏ i ∈ H, T.K i w) A z / marg T.M.joint A z)
  have e (T : Test G) (R : Net G T.k) : other H A B T R = marg (f T R) Aᶜ T.x := by
    unfold other marg off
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
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) A w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) A (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) A (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g A w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring

  have eq : f (pairTest P Q) (Dual.pair U Q.M) = fun z => f P U (fstV z) * f Q Q.M (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,Dual.margPair,← div_mul_div_comm]
    ring
  change _ = _ * other H A B Q Q.M
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private theorem tensor (hg : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B)
    (hv : Same G y A B) (N : Group3 G A t y)
    (cov : ∀ a ∈ A, ∃ c ∈ N.H, a ∈ insert c (G c))
    (red : ∀ a ∈ A, ¬ DSep G B {a} (A \ {a})) (P : Test G) (U : Net G P.k) (tw : Twin y P.M.cpt U.cpt) :
    left N.H A B P = other N.H A B P U := by
  have hn : ∀ a ∈ N.H ∩ A, ¬ Muted G N.H A B a := by
    intro a ha mu
    obtain ⟨ah,ha⟩ := mem_inter.mp ha
    exact red a ha (unmutes hg ab cov ah ha mu)
  let L := left (G := G) N.H A B
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ A) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint A x / marg P.M.joint A x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,left,prod_const_one,mul_one,h]
        exact weights_one P.M ab P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [Bridge.pair3]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_center
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)
  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl

  have tt : Twin y (pairTest P Q).M.cpt (Dual.pair U Q.M).cpt :=
    Dual.pairTwin (M := P.M) (U := U) (N := Q.M) (V := Q.M) tw (fun _ _ => rfl)
  have e := identity hg hy ab hv N (pairTest P Q) (Dual.pair U Q.M) tt
    fun a ha => pair_center P Q a (Or.inr (cq a ha))
  rw [Bridge.pair3,otherPair] at e
  exact mul_right_cancel₀ nq e

private noncomputable def mixedAvg (M : Model G (fun _ => Fin m)) (U : Net G m) (y : Fin n)
    (A B : Finset (Fin n)) (x : Vec n m) :=
  ∑ z ∈ off A x, cond U.joint A B z * cond M.joint {y} A z

private theorem equal_of (ya : y ∉ A) (yb : y ∉ B)
    (hv : ∀ m (M : Model G (fun _ => Fin m)) (U : Net G m), Twin y M.cpt U.cpt → ∀ (x : Vec n m),
      mixedAvg M M y A B x = mixedAvg M U y A B x) : Same G y A B := by
  intro m M U tw x g
  have aux (V : Net G m) :
      (∑ z ∈ off A x, cond V.joint A B z *
        (marg (fun w => g (w y) * M.joint w) A z / marg M.joint A z)) =
      ∑ v, g v * mixedAvg M V y A B (Function.update x y v) := by
    simp only [mixedAvg,Adjustment.Signed.offUpdate ya,mul_sum]
    rw [sum_comm (s := univ) (t := off _ _)]
    apply sum_congr rfl
    intro z _
    rw [← test_marginal M.joint y g ya z,sum_div,mul_sum]
    apply sum_congr rfl
    intro v _
    rw [cond_congr V.joint A B (z := Function.update z y v) (z' := z)
      (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi (by simp [ya,yb])) _ _),
      cond,cond,singleton_union,marg_congr M.joint A (z := Function.update z y v) (z' := z)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ya) _ _)]
    ring
  rw [aux M,aux U]
  exact sum_congr rfl fun _ _ => by rw [hv m M U tw]

private theorem detect (hg : Acyclic G) (hy : y ∉ A) (ab : Disjoint A B)
    (hv : Same G y A B)
    (rd : ∀ a ∈ A, ¬ DSep G {y} {a} (A \ {a}))
    (red : ∀ a ∈ A, ¬ DSep G B {a} (A \ {a})) (M : Model G (fun _ => Fin m)) (U : Net G m) (tw : Twin y M.cpt U.cpt) (x : Vec n m) :
    cond M.joint A B x = cond U.joint A B x := by
  obtain ⟨N,cov⟩ := group hy rd
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ A, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : (∀ j ∈ A, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ A, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun h j hj ji => (he j ji).symm.trans (h j hj ji),
        fun h j hj ji => (he j ji).trans (h j hj ji)⟩
    simp only [K,e]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split_ifs <;> simp⟩
  have ex (V : Net G m) : other N.H A B P V = cond V.joint A B x := by
    let f (w : Vec n m) := M.joint w * ∏ i ∈ N.H, K i w
    unfold other
    dsimp only [P]
    rw [sum_eq_single_of_mem x (by simp [off])]
    · have e : marg f A x = marg M.joint A x := by
        rw [marg_eq_agree,marg_eq_agree]
        refine sum_congr rfl fun w hw => ?_
        have h : ∏ i ∈ N.H, K i w = 1 :=
          prod_eq_one fun i _ => ite_eq_left fun j hj _ => mem_agree.mp hw j hj
        simp only [f,h,mul_one]
      rw [e,div_self (massPos _ _ _),mul_one]
    intro z hz ne
    have e : marg f A z = 0 := by
      rw [marg_eq_agree]
      refine sum_eq_zero fun w hw => ?_
      have g : ∏ i ∈ N.H, K i w = 0 := by
        obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
        have ja : j ∈ A := by_contra fun h => hj (memOff3 hz _ h)
        obtain ⟨c,hc,jc⟩ := cov _ ja
        exact prod_eq_zero hc (ite_eq_right fun h =>
          hj ((mem_agree.mp hw _ ja).symm.trans (h _ ja jc)))
      simp only [f,g,mul_zero]
    rw [e,zero_div,mul_zero]
  exact (ex M).symm.trans ((tensor hg hy ab hv N cov red P U tw).trans (ex U))

private theorem completeSafe (xz : Disjoint X Z)
    (h : ∀ M N : Model G (fun _ => Fin 4), Twin d M.cpt N.cpt →
      ∀ w : Vec n 4, cond M.joint X Z w = cond N.joint X Z w) : Safe G d X Z := by
  by_contra no
  let x : Vec n 4 := fun _ => 0
  let u : Vec n 4 := fun i => if i ∈ Z then 0 else 1
  obtain ⟨P,Q,np,nq,pq,px,pu,_,zero⟩ := pairedSupport no x u (fun _ => 3)
    (by intro i; simp [x,u]; split <;> decide)
    (by intro i ni; simp only [x,u,ite_eq_right ni]; decide)
  have eq := duoForce (G := G) (d := d) (by decide : 0 < 4) (∅ : Finset ℕ)
    (fun _ U _ => marg (law U) Z x) (fun _ => duoLeft _ _) (by simp)
    (fun U V => marg (law U) (X ∪ Z) x * marg (law V) Z x -
       marg (law V) (X ∪ Z) x * marg (law U) Z x)
    (duoSub (duoMul (duoLeft _ _) (duoRight _ _)) (duoMul (duoRight _ _) (duoLeft _ _)))
    (fun M N e _ => sub_eq_zero.mpr ((div_eq_div_iff (positive_margin M _ _).ne'
      (positive_margin N _ _).ne').mp (h M N e x))) P Q np nq pq
  rw [zero x (fun _ _ => rfl) (fun _ _ => .inl rfl),zero_mul,sub_zero,
    marg_congr (law Q) Z (z := x) (z' := u) (by intro i hi; exact (ite_eq_left hi).symm)] at eq
  exact (mul_pos (normal_law np px _) (normal_law nq pu _)).ne' eq


theorem sepSub {H : Graph (Fin n)} (hs : H.Sub G) {X Y Z : Finset (Fin n)}
    (h : DSep G X Y Z) : DSep H X Y Z := by
  have ha (W) : ancestors H W ⊆ ancestors G W := by
    intro i hi
    obtain ⟨j,hj,e⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨j,hj,reaches_sub hs e⟩
  apply transferSep h
  rintro i j _ _ ⟨u,v,w⟩
  refine ⟨ha _ u,ha _ v,?_⟩
  rcases w with w|w|⟨k,hk,hi,hj⟩
  · exact .inl (hs _ w)
  · exact .inr (.inl (hs _ w))
  · exact .inr (.inr ⟨k,ha _ hk,hs _ hi,hs _ hj⟩)

private theorem average (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (nt : t ∉ ancestors G B)
    (u : Uniform G A B t) : Same G t B A := by
  apply equal_of tb ta
  intro m M N tw x
  let W := blank t M x
  have always (V : Net G m) (tv : Twin t M.cpt V.cpt) :
      mixedAvg M V t B A x / marg W.joint {t} x =
      marg M.joint (insert t A) x / marg W.joint (insert t A) x := by
    have bw : Twin t V.cpt W.cpt :=
      fun i h => (tv i h).symm.trans (blankTwin t M x i h)
    have hi := u (L := V) (M := W) (N := M) bw (reverseTw tv) x
    have den : Dual.cross A B t V W x = marg V.joint A x * marg W.joint {t} x := by
      rw [Dual.cross,← sumMargSet _ ab.symm x,sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [blankMass hg nt M x,sameB hg nt tv,cond,← mul_assoc,
        div_mul_cancel₀ _ (massPos V _ _),union_comm,
        marg_congr W.joint {t} (z := z) (z' := x) (by simpa using memOff3 hz t tb)]
    have num : Dual.cross A B t V M x = mixedAvg M V t B A x * marg V.joint A x := by
      rw [Dual.cross,mixedAvg,sum_mul]
      refine sum_congr rfl fun z hz => ?_
      rw [← marg_congr V.joint A (z := z) (z' := x) (fixed_off ab.symm hz)]
      simp only [cond,singleton_union]
      rw [union_comm B A,← sameB hg nt tv,mul_right_comm _ _ (marg V.joint A z),
        div_mul_cancel₀ _ (massPos V _ _)]
      ring
    rw [num,den,mul_comm (marg V.joint A x),mul_div_mul_right _ _ (massPos _ _ _)] at hi
    exact hi
  exact (div_left_inj₀ (massPos W _ _)).mp ((always M (fun _ _ => rfl)).trans (always N tw).symm)

private theorem impossible (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ne : B.Nonempty) (nt : t ∉ ancestors G B)
    (rd : ∀ v ∈ B, ¬ DSep G {t} {v} (B \ {v}))
    (red : ∀ v ∈ B, ¬ DSep G A {v} (B \ {v}))
    (sc : ¬ DSep G A {t} B) : ¬ Uniform G A B t := by
  intro u
  by_cases dt : t ∈ ancestors G A
  case neg => exact sc (Dual.screen hg ab ta tb nt dt u)
  have e : DSep G B {t} A := by
    by_contra h
    apply forbidSafe h dt ta
    apply completeSafe ab.symm
    exact fun M N tw => detect hg tb ab.symm (average hg ta tb ab nt u) rd red M N tw
  let K := under G {t}
  have sub : K.Sub G := sub_under G _
  have ac := acyclic_subgraph hg sub
  have down (S : Finset (Fin n)) (ts : t ∉ S) : t ∉ ancestors K S := by
    intro h
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp h
    have q := reach_from_sink (G := K) (fun j => by simp [K,under]) p
    exact ts (q.symm ▸ hv)
  have uk : Uniform K A B t := by
    intro m L M N tw tv
    exact u (L := L.lift sub) (M := M.lift sub) (N := N.lift sub) tw tv
  have da := Dual.screen ac ab ta tb (down B tb) (down A ta) uk
  have db := sepSub sub e
  obtain ⟨v,hv⟩ := ne
  apply rd v hv
  apply uncutTreatment hg (Serial.upMono nt (union_subset (singleton_subset_iff.mpr hv) sdiff_subset))
  rw [← erase_eq]
  let z := Function.update (Binary.nil (Fin n)) v 1
  apply Binary.distinguish ac tb hv (z := z) (by simp [z])
  intro M
  have eq (w) : cond M.joint {t} B w = cond M.joint {t} A w := by
    rw [← markov ac M da.symm w,union_comm,markov ac M db.symm]
  rw [eq,eq]
  exact cond_congr _ _ _ fun i hi => (Function.update_of_ne
    (ne_of_mem_of_not_mem hi (show v ∉ {t} ∪ A by
      simp [ne_of_mem_of_not_mem hv tb,disjoint_left.mp ab.symm hv])) _ _).symm

end Compare

theorem necessary : Formula.SetNecessary F H := by
  apply necessary_of_upstream
  intro n G t a A B hg ht tb ab ha ne nt rd red sc st
  exact Dual.reduce hg ht tb nt ab ha st (Compare.impossible hg ht tb ab ne nt rd red sc) rd red

end IdTheory.Discovered.Shape03

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape03.F IdTheory.Discovered.Shape03.H :=
  IdTheory.Discovered.Shape03.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape03.F IdTheory.Discovered.Shape03.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape03.necessary

#print axioms IdTheory.Discovered.Shape03.necessary
