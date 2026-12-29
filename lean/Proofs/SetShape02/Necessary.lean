import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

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
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open IdTheory.SetTools

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A B z * (cond P B {t} z * cond P {y} (insert t (A ∪ B)) z)

theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score, ← insert_eq]
  unfold off
  apply sum_congr _ (fun _ _ => rfl)
  ext
  simp only [mem_filter]

theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

theorem chain (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    (v : Fin n) (x : ∀ i, Fin (card i)) :
    cond M.joint (insert v S) H x =
      cond M.joint {v} (S ∪ H) x * cond M.joint S H x := by
  simp only [cond, ← insert_eq, insert_union]
  rw [div_mul_div_cancel₀ (positive_margin M _ x).ne']

theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

def dropB (G : Graph (Fin n)) (t y v : Fin n) (A B : Finset (Fin n)) :=
  (DSep G A {v} B ∧ DSep G A {v} (insert t B)) ∨
  (DSep G A {v} B ∧ DSep G {y} {v} (insert t (A ∪ B))) ∨
  (DSep G {t} {v} (A ∪ B) ∧ DSep G {t} {v} B) ∨
  (DSep G {t} {v} B ∧ DSep G {y} {v} (insert t (A ∪ B)))

theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {t} {v} (A ∪ B) ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  unfold score
  rw [insert_union, insert_comm t v, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have h := eliminatePair M (A := A) (D := B) (Y := {y}) (E := insert t (A ∪ B))
    (c := v) (by simp [ha,hb,ht]) (by simp [ha,hb,ht,hy])
  have e (a b : ℝ) : a * (cond M.joint B {t} z * b) = cond M.joint B {t} z * (a * b) :=
    mul_left_comm _ _ _
  simp only [const_cond M.joint hb (by simp [ht] : v ∉ ({t} : Finset _)),e,← mul_sum]
  refine congrArg (cond M.joint B {t} z * ·) (h ?_ z)
  rcases hd with hd|hd
  · right; intro w; exact (markov hG M hd.symm w).symm
  · left; intro w; exact markov hG M hd w

theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : dropB G t y v A B)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  have htB : v ∉ insert t B := by simp [ht,hb]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  have hS : v ∉ A ∪ B := by simp [ha,hb]
  unfold score
  rw [union_insert, sum_off_insert hS]
  refine sum_congr rfl fun z _ => ?_
  simp only [insert_comm t v]
  by_cases e : DSep G {y} {v} (insert t (A ∪ B))
  · have d : DSep G {t} {v} B ∨ DSep G A {v} B := by
      rcases hd with d|d|d|d
      · exact Or.inr d.1
      · exact Or.inr d.1
      · exact Or.inl d.2
      · exact Or.inl d.1
    have gy (w) : cond M.joint {y} (insert v (insert t (A ∪ B))) w = cond M.joint {y} (insert t (A ∪ B)) w :=
      markov hG M e w
    simp only [gy,const_cond M.joint hyv (show v ∉ insert t (A ∪ B) by simp [ht,ha,hb]),← mul_assoc,← sum_mul]
    have hh := eliminatePair M (A := B) (D := {t}) (Y := A) (E := B)
      (c := v) (by simp [hb,ht]) (by simp [ha,ht,hb])
    have sw (s u : Finset (Fin n)) (w) :
        cond M.joint A u w * cond M.joint s {t} w = cond M.joint s {t} w * cond M.joint A u w :=
      mul_comm _ _
    simp only [sw]
    refine congrArg (· * cond M.joint {y} (insert t (A ∪ B)) z) (hh ?_ z)
    rcases d with d|d
    · right; intro w; rw [union_comm]; exact markov hG M d.symm w
    · left; intro w; simpa only [singleton_union] using markov hG M d w
  have aux (w) : cond M.joint A (insert v B) w * cond M.joint {v} (insert t B) w =
      cond M.joint A B w * cond M.joint {v} (insert t (A ∪ B)) w := by
    rcases hd with ⟨h,k⟩|⟨_,k⟩|⟨h,k⟩|⟨_,k⟩
    · rw [← singleton_union v B,markov hG M h w,show insert t (A ∪ B) = A ∪ insert t B from (union_insert _ _ _).symm,markov hG M k.symm w]
    · exact (e k).elim
    · have eq := condChain M {v} A B w
      rw [union_comm A {v},singleton_union,singleton_union,chain M A] at eq
      rw [
        show cond M.joint {v} (insert t B) w = _ from markov hG M k.symm w,
        show cond M.joint {v} (insert t (A ∪ B)) w = _ from markov hG M h.symm w]
      rw [mul_comm, eq.symm, mul_comm]
    · exact (e k).elim
  rw [← tot M {y} (insert t (A ∪ B)) hyv (show v ∉ insert t (A ∪ B) by simp [ht,ha,hb]) z, mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [chain M B, union_comm B {t}, singleton_union, const_cond _ hb (by simp [ht] : v ∉ ({t} : Finset _))]
  have he := aux (Function.update z v u)
  rw [const_cond _ ha hb] at he
  rw [← mul_assoc _ _ (cond M.joint {y} _ _), ← mul_assoc, he]
  ring

variable {R : Fin 4 → Finset (Fin n)}

theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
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

theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G {t} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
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

theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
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
  simp [D,dropB,h1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

-- Every alternative for either role gives equality for every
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
  (∀ v ∈ A, ¬ DSep G {t} {v} ((A \ {v}) ∪ B) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ dropB G t y v A (B \ {v}))

theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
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

theorem reduce_necessary (hG : Acyclic G)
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
    · skip
      refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩

end Sets
def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

theorem agree_anti {n : ℕ} {card : Fin n → ℕ}
    {S D : Finset (Fin n)} (h : S ⊆ D) (z : ∀ i, Fin (card i)) :
    agree D z ⊆ agree S z :=
  fun _ hw => mem_agree.mpr (fun i hi => mem_agree.mp hw i (h hi))

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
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
def Degree : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ a, ∃ g, Degree k g ∧ ∀ x, f x - f a = (x-a)*g x

theorem deg_const (k : ℕ) (c : ℝ) : Degree k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact fun _ => ⟨_,ih 0,fun _ => by ring⟩

theorem deg_succ {k : ℕ} {f : ℝ → ℝ} (h : Degree k f) : Degree (k+1) f := by
  induction k generalizing f with
  | zero =>
    exact fun a => ⟨_,deg_const 0 0,fun x => by rw [h x a]; ring⟩
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := h a
    exact ⟨g,ih hg,e⟩

theorem deg_mono {k l : ℕ} {f : ℝ → ℝ} (h : Degree k f) (e : k ≤ l) :
    Degree l f := by
  induction e with
  | refl => exact h
  | step _ ih => exact deg_succ ih

theorem deg_add {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g) :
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

theorem deg_scale {k : ℕ} {f : ℝ → ℝ} (hf : Degree k f) (c : ℝ) :
    Degree k (fun x => c * f x) := by
  induction k generalizing f with
  | zero => exact fun x y => congrArg (c * ·) (hf x y)
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := hf a
    refine ⟨_,ih hg,fun x => ?_⟩
    rw [← mul_sub, e]
    ring

theorem deg_mul {k l : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree l g) :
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

theorem deg_eq {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g)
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

def Pol (f : ℝ → ℝ) := ∃ k, Degree k f

theorem pol_add {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z + g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,deg_add (deg_mono hk (by omega)) (deg_mono hl (by omega))⟩

theorem pol_mul {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z * g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨_,deg_mul hk hl⟩

theorem pol_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 0) from ⟨0,deg_const 0 0⟩)
  | insert i S hi ih => simp only [sum_insert hi]; exact pol_add (h i) ih

theorem pol_prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 1) from ⟨0,deg_const 0 1⟩)
  | insert i S hi ih => simp only [prod_insert hi]; exact pol_mul (h i) ih

theorem interpolate_sum {ι : Type} (S : Finset ι)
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


section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- A set of marked tables, connected by arrows whose tails are outside
-- the conditioning set A. Each of these arrows will get an independent sign.
structure Network (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

noncomputable def signs (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2 then bit e.1 e.2 else (1 : ℝ)))

theorem signs_prod (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

theorem sign_cut {E : Finset (Fin n × Fin n)}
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

abbrev Shade (n : ℕ) := Fin n → Bool
abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

variable {m : ℕ}
noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
noncomputable def tint (v : Colors n m) (j : Fin n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
noncomputable def toggle (v : Colors n m) (j : Fin n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
theorem toggled (v : Colors n m) (j : Fin n) :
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

abbrev Scene (n m : ℕ) := Fin n → Colors n m

noncomputable def reverseBit (w : Scene n m) (i j : Fin n) : Scene n m :=
  Function.update w i (toggle (w i) j)

theorem reverse_prop (w : Scene n m) (i j : Fin n) :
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

theorem vanish {ι : Type} (s : Finset ι) (f : ι → ℝ)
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

noncomputable def marked (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

theorem marked_prod (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold marked
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

theorem marked_all (N : Network G A t y)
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

theorem not_loop (hG : Acyclic G) (N : Network G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

theorem marked_zero (hG : Acyclic G) (hy : y ∉ A)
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

theorem marked_local (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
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

theorem marked_bound (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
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

noncomputable def wide (M : Model G (fun _ => Fin m)) :
    Model G (fun _ => Colors n m) where
  cpt i w v := M.cpt i (core ∘ w) (core v) / Fintype.card (Shade n)
  local_ i w w' h := by rw [M.local_ _ (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  pos i w v := div_pos (M.pos _ _ _) (Nat.cast_pos.mpr Fintype.card_pos)
  norm i w := by
    rw [← (paint n m).sum_comp, Fintype.sum_prod_type]
    have h : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,M.norm]

theorem core_update (w : Scene n m) (i : Fin n) (v : Colors n m) :
    core ∘ Function.update w i v = Function.update (core ∘ w) i (core v) := by
  funext j
  by_cases e : j = i <;> simp [e]

theorem marked_norm (hG : Acyclic G) (N : Network G A t y)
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

noncomputable def tagSet (S : Finset (Fin n)) : Finset (Fin n → Shade n) :=
  univ.filter fun b => ∀ i ∈ S, b i = fun _ => false

theorem expand_sum (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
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

theorem wide_marg (M : Model G (fun _ => Fin m)) (S : Finset (Fin n))
    (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    marg (fun z => (wide M).joint z * f (core ∘ z)) S x =
      ((tagSet S).card / (Fintype.card (Shade n) : ℝ)^n) *
      marg (fun z => M.joint z * f z) S (core ∘ x) := by
  rw [marg_eq_agree,div_mul_eq_mul_div,← expand_sum, sum_div]
  apply sum_congr rfl
  intro w _
  simp only [wide,Model.joint,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div]
  rfl

theorem expand_off (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off S x, f (core ∘ z)) =
      ((tagSet Sᶜ).card : ℝ) * ∑ z ∈ off S (core ∘ x), f z := by
  have h := expand_sum Sᶜ x f
  simpa [agree,off,marg] using h

-- Products of tests permit a different coordinate to center each marked row.
abbrev Vec (n m : ℕ) := Fin n → Fin m

structure Test (G : Graph (Fin n)) where
  k : ℕ
  M : Model G (fun _ => Fin k)
  x : Vec n k
  K : Fin n → Vec n k → ℝ
  loc : ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w
  bd : ∀ i z, |K i z| ≤ 1

def Center (P : Test G) (a : Fin n) :=
  ∀ z, ∑ v, P.M.cpt a z v * P.K a (Function.update z a v) = 0

noncomputable def zipVal (m k : ℕ) := Fintype.equivFin (Fin m × Fin k)
abbrev Zip (m k : ℕ) := Fin (Fintype.card (Fin m × Fin k))
variable {k : ℕ}

noncomputable def fstV (w : Fin n → Zip m k) : Vec n m :=
  fun i => ((zipVal m k).symm (w i)).1
noncomputable def sndV (w : Fin n → Zip m k) : Vec n k :=
  fun i => ((zipVal m k).symm (w i)).2
noncomputable def zipV (u : Vec n m) (v : Vec n k) : Fin n → Zip m k :=
  fun i => zipVal m k (u i,v i)

theorem fz (u : Vec n m) (v : Vec n k) : fstV (zipV u v) = u := by
  funext i; simp [fstV,zipV]
theorem sz (u : Vec n m) (v : Vec n k) : sndV (zipV u v) = v := by
  funext i; simp [sndV,zipV]

theorem zipSum (x : Fin n → Zip m k) (S : Finset (Fin n))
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

theorem zipOne (f : Fin m → ℝ) (g : Fin k → ℝ) :
    (∑ v : Zip m k, f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2) =
    (∑ v, f v) * ∑ v, g v := by
  rw [← Equiv.sum_comp (zipVal m k)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,← mul_sum,← sum_mul]

noncomputable abbrev pairTest (P Q : Test G) : Test G where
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

theorem pair_center (P Q : Test G) (a) (h : Center P a ∨ Center Q a) :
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

abbrev State (n : ℕ) := Fin n → Fin 4
theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (anc_iff_reaches).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

abbrev Tables (n m : ℕ) := Fin n → (Fin n → Fin m) → Fin m → ℝ

def LocalTables (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  ∀ i w w', (∀ j ∈ G i, w j = w' j) → P i w = P i w'

noncomputable def law (P : Tables n m) (w : Fin n → Fin m) : ℝ := ∏ i, P i w (w i)

def Normal (G : Graph (Fin n)) (P : Tables n m) : Prop :=
  LocalTables G P ∧ (∀ i z v, 0 ≤ P i z v) ∧ ∀ i z, ∑ v, P i z v = 1

noncomputable def segment (P Q : Tables n m) (s : ℝ) : Tables n m :=
  fun i z v => (1-s) * P i z v + s * Q i z v

def Algebraic (f : Tables n m → ℝ) :=
  ∀ P Q, Pol (fun s => f (segment P Q s))

theorem alg_margin (S : Finset (Fin n)) (x : Vec n m) :
    Algebraic (fun P => marg (law P) S x) := by
  intro P Q
  apply pol_sum _ (fun w s => law (segment P Q s) w)
  intro w
  apply pol_prod _ (fun i s => segment P Q s i w (w i))
  intro i
  refine ⟨1,fun _ => ⟨_,deg_const 0 (Q i w (w i) - P i w (w i)),?_⟩⟩
  intro s; unfold segment; ring

theorem alg_mul {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P * g P) :=
  fun _ _ => pol_mul (hf _ _) (hg _ _)

theorem alg_sub {f g : Tables n m → ℝ} (hf : Algebraic f) (hg : Algebraic g) :
    Algebraic (fun P => f P - g P) := by
  intro P Q
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add (hf P Q) (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (hg P Q))

theorem pol_zero {f : ℝ → ℝ} (h : Pol f)
    (zero : ∀ x, 0 < x → x < 1 → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨k,h⟩ := h
  exact fun x => congrFun (deg_eq h (deg_const k 0) zero_lt_one zero) x

theorem pol_cancel {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g)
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

theorem colored_support {X Y Z : Finset (Fin n)} (yz : Disjoint Y Z) (h : ¬ DSep G X Y Z)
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

theorem normal_law {P : Tables n m} (hn : Normal G P)
    {x : Vec n m} (hx : 0 < law P x) (S : Finset (Fin n)) :
    0 < marg (law P) S x :=
  marg_pos (fun w => prod_nonneg fun i _ => hn.2.1 i w _) S hx


end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
abbrev NetM (G : Graph (Fin n)) (m : ℕ) := Model G (fun _ => Fin m)
def Same (t : Fin n) (x : Vec n m) (P Q : Tables n m) :=
  (∀ i, i ≠ t → P i = Q i) ∧ ∀ z, P t z (x t) = Q t z (x t)

def Twin (G : Graph (Fin n)) (t : Fin n) (x : Vec n m) (P Q : Tables n m) :=
  Normal G P ∧ Normal G Q ∧ Same t x P Q

theorem segModel (M : NetM G m) {P : Tables n m} (p : Normal G P) (s : ℝ) (hs : 0 < s) (he : s < 1) :
    ∃ N : NetM G m, N.cpt = segment M.cpt P s := by
  refine ⟨⟨_,?_,?_,?_⟩,rfl⟩
  · intro i w z e; funext v; simp only [segment,M.local_ i w z e,p.1 i w z e]
  · exact fun j w v => add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr he) (M.pos _ _ _)) (mul_nonneg hs.le (p.2.1 _ _ _))
  · intro j w; simp only [segment,sum_add_distrib,← mul_sum,M.norm,p.2.2]; ring

theorem segSame {x : Vec n m} {P Q L R : Tables n m}
    (p : Same t x P Q) (q : Same t x L R) (s : ℝ) :
    Same t x (segment P L s) (segment Q R s) := by
  constructor
  · intro i h; funext w v; simp only [segment,p.1 i h,q.1 i h]
  · intro w; simp only [segment,p.2,q.2]

def BiPol (f : Tables n m → Tables n m → ℝ) :=
  ∀ P Q R S, Pol (fun s => f (segment P Q s) (segment R S s))

theorem forcePair {ι : Type} (hm : 0 < m) (x : Vec n m) (I : Finset ι)
    (f : ι → Tables n m → Tables n m → ℝ) (hf : ∀ i, BiPol (f i))
    (w : ∀ i ∈ I, ∃ P Q, Twin G t x P Q ∧ f i P Q ≠ 0) :
    ∃ M N : NetM G m, Same t x M.cpt N.cpt ∧ ∀ i ∈ I, f i M.cpt N.cpt ≠ 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    have hp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
    let M : NetM G m := ⟨fun _ _ _ => 1/m,by intros; rfl,by intros; exact one_div_pos.mpr hp,
      by intros; simp [hp.ne']⟩
    exact ⟨M,M,⟨fun _ _ => rfl,fun _ => rfl⟩,by simp⟩
  | @insert i I h ih =>
    obtain ⟨M,N,mn,ok⟩ := ih (fun j hj => w _ (mem_insert_of_mem hj))
    obtain ⟨P,Q,⟨p,q,pq⟩,nz⟩ := w i (mem_insert_self _ _)
    let F (j : ι) (s : ℝ) := f j (segment M.cpt P s) (segment N.cpt Q s)
    have pf : ∀ j, Pol (F j) := fun j => hf j _ _ _ _
    by_contra bad
    have z : (∏ j ∈ I, F j 0) ≠ 0 := by
      simp only [F,show ∀ (M P : Tables n m), segment M P 0 = M from
        fun M P => by funext i w v; simp [segment]]
      exact prod_ne_zero_iff.mpr ok
    have l := pol_cancel (pol_prod I F pf) (pf i) (pol_zero (pol_mul (pol_prod I F pf) (pf i)) (by
      intro s hs he
      obtain ⟨U,u⟩ := segModel M p s hs he
      obtain ⟨V,v⟩ := segModel N q s hs he
      by_contra hn
      apply bad
      refine ⟨U,V,by rw [u,v]; exact segSame mn pq s,?_⟩
      rw [u,v]
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact right_ne_zero_of_mul hn
      exact prod_ne_zero_iff.mp (show (∏ j ∈ I, F j s) ≠ 0 from left_ne_zero_of_mul hn) j hj)) z 1
    simp only [F,show ∀ (M P : Tables n m), segment M P 1 = P from
      fun M P => by funext i w v; simp [segment]] at l
    exact nz l

theorem otherVal (hm : 3 ≤ m) (a b : Fin m) : ∃ c, c ≠ a ∧ c ≠ b := by
  by_contra! h
  have s : (univ : Finset (Fin m)) ⊆ {a,b} := by
    intro i _
    by_cases e : i = a
    · simp [e]
    simp [h i e]
  have k := (card_le_card s).trans (card_insert_le _ _)
  rw [card_univ,Fintype.card_fin,card_singleton] at k
  omega

noncomputable def delta (B : Finset (Fin n)) (x z : Vec n m) (P Q : Tables n m) :=
  marg (law P) B x * marg (law Q) B z - marg (law Q) B x * marg (law P) B z

theorem deltaPol (B : Finset (Fin n)) (x z : Vec n m) : BiPol (delta B x z) := by
  intro P Q R S
  unfold delta
  have a := pol_mul (alg_margin B x P Q) (alg_margin B z R S)
  have b := pol_mul (alg_margin B x R S) (alg_margin B z P Q)
  simpa only [neg_one_mul,sub_eq_add_neg] using
    pol_add a (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) b)

-- Disable one treatment value by sending its mass to a default value.
-- The default cannot reach the specified observations on B.
theorem distinguishPair (hm : 3 ≤ m) (ht : t ∉ B) (anc : t ∈ ancestors G B)
    (x z : Vec n m) {v : Fin n} (hv : v ∈ B) (diff : x v ≠ z v)
    (dep : ¬ DSep G {t} {v} (B.erase v)) :
    ∃ P Q, Twin G t x P Q ∧ delta B x z P Q ≠ 0 ∧
        marg (law P) B x ≠ marg (law Q) B x := by
  classical
  choose f nf nf' using otherVal hm
  let r : Vec n m := fun i => if i ∈ B then x i else f (x i) (x i)
  let u : Vec n m := fun i => if i ∈ B then z i else x i
  let d : Vec n m := fun i => f (r i) (u i)
  have rt : r t ≠ x t := by simp [r,ht,nf]
  have ut : u t = x t := by simp [u,ht]
  have dv (i) : d i ≠ r i ∧ d i ≠ u i := ⟨nf _ _,nf' _ _⟩
  have dif (i) (ni : i ∉ B.erase v) : r i ≠ u i := by
    by_cases h : i ∈ B
    · have e : i = v := by_contra fun ne => ni (mem_erase.mpr ⟨ne,h⟩)
      simp [r,u,h,e,hv,diff]
    simp [r,u,h,nf]
  let ok (i : Fin n) (w : Vec n m) (v : Fin m) :=
    v = d i ∨ (v = r i ∧ ∀ j ∈ G i, w j = r j) ∨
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
  let Q : Tables n m := fun i w a =>
    if i = t then (if a = r t then 0 else P i w a) + (if a = d t then P i w (r t) else 0)
    else P i w a
  have nq : Normal G Q := by
    refine ⟨?_,?_,?_⟩
    · intro i w w' e; funext a; simp only [Q,norm.1 i w w' e]
    · intro i w a; unfold Q; split_ifs <;> (try simp only [add_zero,zero_add]) <;>
        first | exact norm.2.1 _ _ _ | exact le_rfl | exact add_nonneg (norm.2.1 _ _ _) (norm.2.1 _ _ _)
    intro i w
    by_cases e : i = t
    · simp only [Q,e,ite_true,sum_add_distrib,sum_ite_eq',mem_univ]
      have aux (a : Fin m) : (if a = r t then 0 else P t w a) =
          P t w a - (if a = r t then P t w (r t) else 0) := by
        by_cases h : a = r t <;> simp [h]
      simp only [aux,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,norm.2.2,sub_add_cancel]
    simp [Q,e,norm.2.2]
  have sm : Same t x P Q := by
    refine ⟨fun i h => by funext a b; simp [Q,h],fun w => ?_⟩
    simp [Q,rt.symm,show x t ≠ d t by rw [← ut]; exact (dv t).2.symm]
  have pr := normal_law norm (pos r (fun i => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩))) B
  rw [marg_congr (law P) B (z := r) (z' := x) (fun i hi => ite_eq_left hi)] at pr
  have qu : 0 < law Q u := by
    have eq : law Q u = law P u := by
      apply prod_congr rfl; intro i _
      by_cases h : i = t
      · subst i; rw [ut,← sm.2]
      simp [Q,h]
    rw [eq]
    exact pos u (fun _ => Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩))
  have qz := normal_law nq qu B
  rw [marg_congr (law Q) B (z := u) (z' := z) (fun i hi => ite_eq_left hi)] at qz
  suffices qx : marg (law Q) B x = 0 by
    refine ⟨P,Q,⟨norm,nq,sm⟩,?_,?_⟩
    · rw [delta,qx,zero_mul,sub_zero]; exact (mul_pos pr qz).ne'
    rw [qx]; exact pr.ne'
  rw [marg_eq_agree]
  refine sum_eq_zero fun w hw => ?_
  have wx (i) (hi : i ∈ B) : w i = r i := (mem_agree.mp hw i hi).trans (ite_eq_left hi).symm
  by_contra hn
  have non (i) : Q i w (w i) ≠ 0 := fun e => hn (prod_eq_zero (mem_univ i) e)
  have nr : w t ≠ r t := by
    intro e; have z := non t; simp [Q,e,(dv t).1.symm] at z
  have fits (i) : ok i w (w i) := by
    by_contra bad
    apply non i
    have nd : w i ≠ d i := fun e => bad (Or.inl e)
    by_cases e : i = t
    · subst i; simp [Q,nd,nr,P,f,bad]
    simp [Q,e,P,f,bad]
  have nd : ∀ i ∈ ancestors G B, w i ≠ d i := by
    apply back_prop
    · intro i hi; rw [wx i hi]; exact (dv i).1.symm
    intro i hi j hj
    rcases (fits i).resolve_left hi with h|h
    · rw [h.2 _ hj]; exact (dv j).1.symm
    rw [h.2 _ hj]; exact (dv j).2.symm
  apply dep
  apply sep_coloring (fun i => w i ≠ r i)
  · simpa using nr
  · simpa using wx _ hv
  rw [union_assoc,singleton_union v,insert_erase hv]
  intro c hc i hi ni j hj nj
  have cb : c ∈ ancestors G B := by
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp hc
    rcases mem_union.mp hk with h|h
    · obtain rfl := mem_singleton.mp h
      obtain ⟨l,hl,q⟩ := anc_iff_reaches.mp anc
      exact anc_iff_reaches.mpr ⟨l,hl,p.trans q⟩
    exact anc_iff_reaches.mpr ⟨k,h,p⟩
  have all (s : Vec n m) (h : w c = s c ∧ ∀ j ∈ G c, w j = s j) :
      ∀ k ∈ insert c (G c), w k = s k := by
    intro k hk
    rcases mem_insert.mp hk with rfl|e
    · exact h.1
    exact h.2 k e
  rcases (fits c).resolve_left (nd _ cb) with h|h
  · simp [all _ h i hi,all _ h j hj]
  rw [all _ h i hi,all _ h j hj]
  exact iff_of_true (dif i ni).symm (dif j nj).symm
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
def ValidS (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ m (M : NetM G m) x, score M.joint t y A B x = M.effect t y x

noncomputable def numer (A B : Finset (Fin n)) (t y : Fin n)
    (M N : NetM G m) (x : Vec n m) :=
  ∑ z ∈ off A x, marg N.joint (A ∪ B) z * cond M.joint {y} (insert t (A ∪ B)) z

theorem sameMargin {x : Vec n m} {M N : NetM G m} (sm : Same t x M.cpt N.cpt)
    (ht : t ∈ A) {w : Vec n m} (e : w t = x t) :
    marg M.joint A w = marg N.joint A w := by
  apply sum_congr rfl
  intro z hz
  simp only [marg,mem_filter] at hz
  apply prod_congr rfl
  intro i _
  by_cases h : i = t
  · subst i; rw [(hz.2 _ ht).trans e,sm.2]
  rw [sm.1 i h]

theorem sumSplit (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (hv : ValidS G t y A B) (M N : NetM G m) (x : Vec n m)
    (sm : Same t x M.cpt N.cpt) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) :
    ∑ z ∈ off B x, (cond M.joint B {t} z *
      blend s (numer A B t y M M z) (numer A B t y M N z)) /
      blend s (marg M.joint B z) (marg N.joint B z) = M.effect t y x := by
  let L := mixedTable M N t s hs he
  have sl : Same t x M.cpt L.cpt := by
    refine ⟨fun i h => by funext w v; simp [L,mixedTable,h],fun w => ?_⟩
    simp [L,mixedTable,blend,sm.2]; ring
  have ml (D) (z : Vec n m) : marg L.joint D z = blend s (marg M.joint D z) (marg N.joint D z) := by
    rw [show L.joint = _ from mixedLaw M N t s hs he sm.1,margBlend]
  have eq := hv m L x
  rw [score,show A ∪ B = B ∪ A from union_comm _ _,splitSum ab.symm,union_comm B A,
      Model.effect,show L.doJoint {t} x = _ from mixedDo M N t s hs he x] at eq
  refine Eq.trans ?_ eq
  refine sum_congr rfl fun z hz => ?_
  simp only [off,mem_filter] at hz
  have e : z t = x t := hz.2 t tb
  rw [numer,numer,blend,mul_sum,mul_sum,← sum_add_distrib,mul_sum,sum_div]
  apply sum_congr rfl
  intro w hw
  simp only [off,mem_filter] at hw
  have f (i) (hi : i ∉ A) : w i = z i := hw.2 i hi
  have b : marg L.joint B w = marg L.joint B z :=
    marg_congr _ _ fun i hi => f i (disjoint_right.mp ab hi)
  have c : cond L.joint B {t} w = cond M.joint B {t} z := by
    rw [cond_congr L.joint _ _ (z := w) (z' := z) (fun i hi => f _ (disjoint_right.mp
      (show Disjoint A (B ∪ {t}) by simp [ab,ta]) hi)),cond,cond,
      sameMargin sl (by simp : t ∈ B ∪ ({t} : Finset _)) e,sameMargin sl (mem_singleton_self _) e]
  have d : cond L.joint {y} (insert t (A ∪ B)) w = cond M.joint {y} (insert t (A ∪ B)) w := by
    have g := (f t ta).trans e
    rw [cond,cond,sameMargin sl (by simp : t ∈ {y} ∪ insert t (A ∪ B)) g,
      sameMargin sl (mem_insert_self t (A ∪ B)) g]
  rw [c,d]; unfold cond; rw [b,ml,ml]
  unfold blend; ring

theorem poleSelect (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (hv : ValidS G t y A B) (M N : NetM G m) (x : Vec n m)
    (sm : Same t x M.cpt N.cpt)
    (ne : marg M.joint B x ≠ marg N.joint B x)
    (other : ∀ z ∈ (off B x).erase x, delta B x z M.cpt N.cpt ≠ 0) :
    numer A B t y M M x * marg N.joint B x = numer A B t y M N x * marg M.joint B x := by
  let p := marg M.joint B x
  let q := marg N.joint B x
  let r := p / (p-q)
  have h : r * (p-q) = p := div_mul_cancel₀ _ (sub_ne_zero.mpr ne)
  have e (a b : ℝ) : blend r a b * (p-q) = p*b - q*a := by
    unfold blend
    linarith only [congrArg (fun z => (b-a)*z) h]
  have ex := Lines.isolateRatio (S := off B x) (a := x) (by simp [off])
    (fun z s => blend s (marg M.joint B z) (marg N.joint B z))
    (fun z s => cond M.joint B {t} z * blend s (numer A B t y M M z) (numer A B t y M N z))
    (fun _ => M.effect t y x) r (Lines.const _) (fun _ => Lines.linear _ _)
    (fun _ => (Lines.const _).mul (Lines.linear _ _)) (sumSplit ab ta tb hv M N x sm)
    (by
      intro s hs he i _
      have a := massPos (mixedTable M N t s hs he) B i
      rwa [mixedLaw M N t s hs he sm.1,margBlend] at a)
    (by change blend r p q = 0; unfold blend; linarith only [h])
    (by
      intro z hz l
      apply other z hz
      change p * marg N.joint B z - q * marg M.joint B z = 0
      rw [← e,l,zero_mul])
  have a := (mul_eq_zero.mp ex).resolve_left
    (div_ne_zero (massPos M (B ∪ {t}) x) (massPos M {t} x))
  have u := e (numer A B t y M M x) (numer A B t y M N x)
  rw [a,zero_mul] at u
  rw [mul_comm, mul_comm (numer A B t y M N x)]
  exact (sub_eq_zero.mp u.symm).symm

def Active (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :=
  t ∈ ancestors G B ∧ ∀ v ∈ B, ¬ DSep G {t} {v} (B.erase v)
theorem selectAll (hm : 3 ≤ m) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (act : Active G t B) (hv : ValidS G t y A B) (M N : NetM G m) (x : Vec n m)
    (sm : Same t x M.cpt N.cpt) :
    numer A B t y M M x * marg N.joint B x = numer A B t y M N x * marg M.joint B x := by
  classical
  let I := off B x
  let f (i : Vec n m) (P Q : Tables n m) := if i = x then marg (law P) B x - marg (law Q) B x
    else delta B x i P Q
  have pf (i) : BiPol (f i) := by
    by_cases h : i = x
    · simp only [f,h,ite_true]
      intro P Q U V
      simpa only [neg_one_mul,sub_eq_add_neg] using pol_add (alg_margin B x P Q)
        (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) (alg_margin B x U V))
    simp only [f,h,ite_false]; exact deltaPol _ _ _
  have w (i) (hi : i ∈ I) : ∃ P Q, Twin G t x P Q ∧ f i P Q ≠ 0 := by
    by_cases h : i = x
    · obtain ⟨v,hv',_⟩ := anc_iff_reaches.mp act.1
      obtain ⟨P,Q,s,_,d⟩ := distinguishPair hm tb act.1 x (fun j => (Classical.choose (otherVal hm (x j) (x j)))) hv'
        (Classical.choose_spec (otherVal hm (x v) (x v))).1.symm (act.2 _ hv')
      exact ⟨P,Q,s,by simp [f,h,sub_ne_zero.mpr d]⟩
    obtain ⟨v,hv',d⟩ : ∃ v ∈ B, x v ≠ i v := by
      by_contra! hn; apply h; funext v
      by_cases b : v ∈ B
      · exact (hn v b).symm
      simp only [I,off,mem_filter] at hi; exact hi.2 _ b
    obtain ⟨P,Q,s,d,_⟩ := distinguishPair hm tb act.1 x i hv' d (act.2 _ hv')
    exact ⟨P,Q,s,by simpa [f,h] using d⟩
  obtain ⟨U,V,uv,ok⟩ := forcePair (by omega : 0 < m) x I f pf w
  let P := segment U.cpt M.cpt
  let Q := segment V.cpt N.cpt
  let F (s : ℝ) := ∏ i ∈ I, f i (P s) (Q s)
  have fp : Pol F := pol_prod _ _ (fun i => pf i _ _ _ _)
  have f0 : F 0 ≠ 0 := by
    have e (R S : Tables n m) : segment R S 0 = R := by funext i z v; simp [segment]
    simp only [F,P,Q,e]; exact prod_ne_zero_iff.mpr ok
  let D := insert t (A ∪ B)
  let l (z : Vec n m) (s : ℝ) := (marg (law (P s)) (A ∪ B) z * marg (law (Q s)) B x -
        marg (law (Q s)) (A ∪ B) z * marg (law (P s)) B x) * marg (law (P s)) ({y} ∪ D) z
  let d (z : Vec n m) (s : ℝ) := marg (law (P s)) D z
  have norm (L : NetM G m) : Normal G L.cpt := ⟨L.local_,fun _ _ _ => (L.pos _ _ _).le,L.norm⟩
  have ex (s : ℝ) (hs : 0 < s) (he : s ≤ 1) :
      ∃ L R : NetM G m, L.cpt = P s ∧ R.cpt = Q s := by
    rcases he.eq_or_lt with rfl|he
    · exact ⟨M,N,by funext i z v; simp [P,segment],by funext i z v; simp [Q,segment]⟩
    obtain ⟨L,l⟩ := segModel U (norm M) s hs he
    obtain ⟨R,r⟩ := segModel V (norm N) s hs he
    exact ⟨L,R,l,r⟩
  have eq (s : ℝ) (L R : NetM G m) (el : L.cpt = P s) (er : R.cpt = Q s) :
      (∑ z ∈ off A x, l z s / d z s) =
      numer A B t y L L x * marg R.joint B x - numer A B t y L R x * marg L.joint B x := by
    simp only [l,d,← el,← er,numer,cond,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl; intro z _
    unfold D law Model.joint; ring
  let g (s : ℝ) := ∑ z ∈ off A x, l z s * ∏ j ∈ (off A x).erase z, d j s
  have gp : Pol g := pol_sum _ _ fun z => pol_mul
    (show Pol (l z) from by
      unfold l
      apply pol_mul _ (alg_margin _ _ _ _)
      have h₁ := pol_mul (alg_margin (A ∪ B) z U.cpt M.cpt) (alg_margin B x V.cpt N.cpt)
      have h₂ := pol_mul (alg_margin (A ∪ B) z V.cpt N.cpt) (alg_margin B x U.cpt M.cpt)
      simpa only [neg_one_mul,sub_eq_add_neg] using
        pol_add h₁ (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) h₂))
    (pol_prod _ _ fun j => alg_margin _ _ _ _)
  have mprod (s : ℝ) (hs : 0 < s) (he : s ≤ 1) :
      g s = (∑ z ∈ off A x, l z s / d z s) * ∏ i ∈ off A x, d i s := by
    obtain ⟨L,_,el,_⟩ := ex s hs he
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    have ni : d i s ≠ 0 := by unfold d; rw [← el]; exact massPos L D i
    rw [← mul_prod_erase _ (fun j => d j s) hi, ← mul_assoc,div_mul_cancel₀ _ ni]
  have zero : g 1 = 0 := by
    refine pol_cancel fp gp (pol_zero (pol_mul fp gp) ?_) f0 1
    intro s hs he
    by_cases h : F s = 0
    · rw [h,zero_mul]
    obtain ⟨L,R,el,er⟩ := ex s hs he.le
    have nn (i) (hi : i ∈ I) : f i L.cpt R.cpt ≠ 0 := by
      rw [el,er]; exact prod_ne_zero_iff.mp h _ hi
    have e := poleSelect ab ta tb hv L R x (by rw [el,er]; exact segSame uv sm s)
      (by
        have h := nn x (by simp [I,off])
        simp only [f,ite_true] at h; exact sub_ne_zero.mp h)
      (fun z hz => by simpa only [f,ite_eq_right (ne_of_mem_erase hz)] using nn z (mem_of_mem_erase hz))
    rw [mprod s hs he.le,eq s L R el er,e,sub_self,zero_mul,mul_zero]
  have ep : M.cpt = P 1 := by funext i w v; simp [P,segment]
  have eq' : N.cpt = Q 1 := by funext i w v; simp [Q,segment]
  rw [mprod 1 zero_lt_one le_rfl,eq 1 M N ep eq'] at zero
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp zero).resolve_right (prod_ne_zero_iff.mpr fun i _ => by
    unfold d; rw [← ep]; exact massPos M D i)
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
theorem test_marginal {card : Fin n → ℕ} (P : (∀ i, Fin (card i)) → ℝ)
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


theorem weightedPair (hm : 3 ≤ m) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (act : Active G t B) (hv : ValidS G t y A B) (M N : NetM G m) (x : Vec n m)
    (sm : Same t x M.cpt N.cpt) (ny : y ∉ insert t (A ∪ B)) (g : Fin m → ℝ) :
    ∑ z ∈ off A x, (cond M.joint A B z - cond N.joint A B z) *
        (marg (fun w => g (w y) * M.joint w) (insert t (A ∪ B)) z /
          marg M.joint (insert t (A ∪ B)) z) = 0 := by
  have ya : y ∉ A := fun e => ny (mem_insert_of_mem (mem_union_left _ e))
  have yb : y ∉ B := fun e => ny (mem_insert_of_mem (mem_union_right _ e))
  have ty : t ≠ y := fun e => ny (e ▸ mem_insert_self _ _)
  let D := insert t (A ∪ B)
  have eq (v : Fin m) :
      ∑ z ∈ off A x, (cond M.joint A B z - cond N.joint A B z) *
        (marg M.joint (insert y D) (Function.update z y v) / marg M.joint D z) = 0 := by
    let u := Function.update x y v
    have su : Same t u M.cpt N.cpt := ⟨sm.1,fun w => by unfold u; rw [Function.update_of_ne ty]; exact sm.2 w⟩
    have e := selectAll hm ab ta tb act hv M N u su
    have h (L : NetM G m) :
        ∑ z ∈ off A x, cond L.joint A B z *
          (marg M.joint (insert y D) (Function.update z y v) / marg M.joint D z) =
          numer A B t y M L u / marg L.joint B u := by
      rw [numer,sum_div]
      apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
      · intro z hz; simp only [off,mem_filter,mem_univ,true_and] at *
        intro i hi; by_cases h : i = y <;> simp [u,h,Function.update_of_ne,hz i hi]
      · intro z hz; simp only [off,mem_filter,mem_univ,true_and] at *
        intro i hi; by_cases h : i = y
        · simp [h]
        rw [Function.update_of_ne h,hz i hi]; exact Function.update_of_ne h _ _
      · intro z hz; simp only [off,mem_filter] at hz
        rw [Function.update_idem,← hz.2 _ ya,Function.update_eq_self]
      · intro z hz; simp only [off,mem_filter] at hz
        have p := hz.2 _ ya; simp [u] at p
        rw [Function.update_idem,← p,Function.update_eq_self]
      intro z hz
      simp only [off,mem_filter] at hz
      have fix (P : Vec n m → ℝ) (S) (h : y ∉ S) :
          marg P S (Function.update z y v) = marg P S z :=
        marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      have bz : marg L.joint B z = marg L.joint B u := marg_congr _ _ fun i hi =>
        (hz.2 _ (disjoint_right.mp ab hi)).trans (Function.update_of_ne (ne_of_mem_of_not_mem hi yb) _ _).symm
      simp only [cond,singleton_union,fix L.joint (A ∪ B) (by simp [ya,yb]),fix M.joint D ny,bz,D]
      ring
    simp only [sub_mul,sum_sub_distrib,h,sub_eq_zero]
    exact (div_eq_div_iff (massPos M B u) (massPos N B u)).mpr e
  simp only [← test_marginal M.joint y g ny,sum_div,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun v _ => ?_
  rw [← mul_zero (g v),← eq v,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem pairTransfer (hm : 3 ≤ m) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (act : Active G t B) (hv : ValidS G t y A B) (M N : NetM G m) (x : Vec n m)
    (sm : Same t x M.cpt N.cpt) (ny : y ∉ insert t (A ∪ B)) (g : Fin m → ℝ)
    (H : Finset (Fin n)) (L : Fin n → Vec n m → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (norm' : ∀ i w, ∑ v, N.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (A ∪ B)) z = 0) :
    ∑ z ∈ off A x, (cond M.joint A B z - cond N.joint A B z) *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (A ∪ B)) z /
        marg M.joint (insert t (A ∪ B)) z) = 0 := by
  classical
  let f (w : Fin n → Fin m) (i : Fin n) := L i w (w i)
  let K (s : ℝ) (w : Fin n → Fin m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : Fin n → Fin m) := M.joint w * ∏ i, K s w i
  let q (z : Fin n → Fin m) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (A ∪ B)) z
  have expn (s : ℝ) (w : Fin n → Fin m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : Fin n → Fin m) :
      marg (fun w => g (w y) * P s w) (insert t (A ∪ B)) z = (1-s)^H.card * q z := by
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

  let Q (s : ℝ) (w : Vec n m) := N.joint w * ∏ i, K s w i
  have ex (s : ℝ) (hs : 0 < s) (he : s ≤ 1) :
      ∃ U V : NetM G m, U.joint = P s ∧ V.joint = Q s ∧ Same t x U.cpt V.cpt := by
    let make (M : NetM G m) (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0) : NetM G m := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr he)]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }

    refine ⟨make M norm,make N norm',?_,?_,?_,?_⟩
    · funext w; simp only [make,P,Model.joint,prod_mul_distrib]; rfl
    · funext w; simp only [make,Q,Model.joint,prod_mul_distrib]; rfl
    · intro i h; funext w v; simp only [make,sm.1 i h]
    · intro w; simp only [make,sm.2]
  let D := insert t (A ∪ B)
  let num (z : Vec n m) (s : ℝ) := (marg (P s) (A ∪ B) z * marg (Q s) B z -
    marg (Q s) (A ∪ B) z * marg (P s) B z) * q z
  let den (z : Vec n m) (s : ℝ) := marg (P s) B z * marg (Q s) B z * marg (P s) D z
  have pol (J : Vec n m → ℝ) (S : Finset (Fin n)) (z : Vec n m) :
      Pol (fun s => marg (fun w => J w * ∏ i, K s w i) S z) := by
    apply pol_sum _ (fun w s => J w * ∏ i, K s w i)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s; unfold K; ring
  have pn (z) : Pol (num z) := by
    refine pol_mul ?_ ⟨0,deg_const 0 _⟩
    have a := pol_mul (pol M.joint (A ∪ B) z) (pol N.joint B z)
    have b := pol_mul (pol N.joint (A ∪ B) z) (pol M.joint B z)
    simpa only [neg_one_mul,sub_eq_add_neg] using
      pol_add a (pol_mul (show Pol (fun _ => -1) from ⟨0,deg_const 0 _⟩) b)
  have frac (z s) (p : marg (P s) B z ≠ 0) (q' : marg (Q s) B z ≠ 0) :
      num z s / den z s = (cond (P s) A B z - cond (Q s) A B z) * (q z / marg (P s) D z) := by
    rw [cond,cond,div_sub_div _ _ p q',div_mul_div_comm,mul_comm (marg (P s) B z) (marg (Q s) (A ∪ B) z)]
  have pd (z s) (hs : 0 < s) (he : s ≤ 1) : 0 < den z s := by
    obtain ⟨U,V,u,v,_⟩ := ex s hs he
    unfold den; rw [← u,← v]; exact mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _)
  have l : ∑ z ∈ off A x, num z 1 / den z 1 = 0 := by
    apply interpolate_sum _ num den (fun _ => 0) pn (fun z => pol_mul (pol_mul
      (pol M.joint _ _) (pol N.joint _ _)) (pol M.joint _ _)) ⟨0,deg_const 0 _⟩ pd zero_lt_one le_rfl
    intro s hs he
    obtain ⟨U,V,u,v,su⟩ := ex s hs he.le
    have e := weightedPair hm ab ta tb act hv U V x su ny g
    rw [u,v] at e
    apply mul_left_cancel₀ (pow_pos (sub_pos.mpr he) H.card).ne'
    rw [mul_zero,← e,mul_sum]
    apply sum_congr rfl
    intro z _
    rw [frac _ _ (by rw [← u]; exact massPos _ _ _) (by rw [← v]; exact massPos _ _ _),signed]
    unfold D; ring
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  have eq : Q 1 = N.joint := by funext w; simp [Q,K]
  rw [← l]
  refine sum_congr rfl fun z _ => ?_
  rw [frac _ _ (by rw [ep]; exact massPos _ _ _) (by rw [eq]; exact massPos _ _ _),ep,eq]
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y : Fin n} {A B : Finset (Fin n)}
noncomputable def lhsV (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off A P.x, cond P.M.joint A B z * (
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t (A ∪ B)) z / marg P.M.joint (insert t (A ∪ B)) z))

theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B t (pairTest P Q) = lhsV H A B t P * lhsV H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A B z * (
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t (A ∪ B)) z / marg U.M.joint (insert t (A ∪ B)) z))
  have e (U : Test G) : lhsV H A B t U = marg (f U) Aᶜ U.x := by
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


theorem normCond (M : NetM G m) (ab : Disjoint A B) (x : Vec n m) :
    ∑ z ∈ off A x, cond M.joint A B z = 1 := by
  have eq (z) (hz : z ∈ off A x) : marg M.joint B z = marg M.joint B x := by
    simp only [off,mem_filter] at hz
    exact marg_congr _ _ fun i hi => hz.2 _ (disjoint_right.mp ab hi)
  simp only [cond]
  rw [sum_congr rfl (fun z hz => congrArg (marg M.joint (A ∪ B) z / ·) (eq z hz)),
    ← sum_div,sumMargSet M.joint ab,div_self (massPos M B x)]

theorem adjWide (M : NetM G m) (x : Scene n m) (ab : Disjoint A B) (f : Vec n m → ℝ) :
    (∑ z ∈ off A x, cond (wide M).joint A B z * f (core ∘ z)) =
    ∑ z ∈ off A (core ∘ x), cond M.joint A B z * f z := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ B) / r B) * (tagSet Aᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : Vec n m → ℝ) :
      (∑ z ∈ off A x, cond (wide M).joint A B z * g (core ∘ z)) =
      c * ∑ z ∈ off A (core ∘ x), cond M.joint A B z * g z := by
    unfold c
    rw [mul_assoc,← expand_off,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [wc,mul_assoc]
  have one := expand (fun _ => 1)
  simp only [mul_one,normCond _ ab] at one
  rw [expand,← one,one_mul]

theorem networkPair (hg : Acyclic G) (hm : 3 ≤ m) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (act : Active G t B) (hv : ValidS G t y A B)
    (ny : y ∉ insert t (A ∪ B)) (N : Network G (insert t (A ∪ B)) t y)
    (M J : NetM G m) (x : Vec n m) (sm : Same t x M.cpt J.cpt)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t (A ∪ B)) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (norm' : ∀ i ∈ N.H, i ∈ insert t (A ∪ B) → ∀ z,
      ∑ v, J.cpt i z v * K i (Function.update z i v) = 0) :
    lhsV N.H A B t (⟨m,M,x,K,loc,bound⟩ : Test G) =
    lhsV N.H A B t (⟨m,J,x,K,loc,bound⟩ : Test G) := by
  classical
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (A ∪ B)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hg ny N K S ne
    · intro i hi _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  have sw : Same t z (wide M).cpt (wide J).cpt := by
    refine ⟨fun i hi => ?_, fun w => ?_⟩
    · funext w v; simp [wide,sm.1 i hi]
    · simp [wide,core,z,sm.2]
  have mc : 3 ≤ Fintype.card (Fin m × Shade n) := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact hm.trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  have e := pairTransfer mc ab ta tb act hv (wide M) (wide J) z sw ny g N.H L ll
    (marked_norm hg N M K norm) (marked_norm hg N J K norm')
    (fun i w v => marked_bound N bound i _) zero
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (A ∪ B)) u / marg (wide M).joint (insert t (A ∪ B)) u =
        marg (fun w => M.joint w * k w) (insert t (A ∪ B)) (core ∘ u) / marg M.joint (insert t (A ∪ B)) (core ∘ u) := by
    have h := wide_marg M (insert t (A ∪ B)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h

  simp only [e',ratio,sub_mul,sum_sub_distrib,sub_eq_zero] at e
  let f := fun v => marg (fun w => M.joint w * k w) (insert t (A ∪ B)) v / marg M.joint (insert t (A ∪ B)) v
  rw [adjWide M z ab f,adjWide J z ab f,zx] at e
  refine e.trans (sum_congr rfl fun w hw => ?_)
  simp only [off,mem_filter] at hw
  let D := insert t (A ∪ B)
  have ew := hw.2 _ ta
  have q : marg (fun u => M.joint u * k u) D w = marg (fun u => J.joint u * k u) D w := by
    rw [marg_eq_agree,marg_eq_agree]
    refine sum_congr rfl fun a ha => ?_
    congr 1
    apply prod_congr rfl
    intro i _
    by_cases h : i = t
    · subst i; rw [(mem_agree.mp ha t (mem_insert_self _ _)).trans ew,sm.2]
    rw [sm.1 i h]
  unfold f
  rw [q,sameMargin sm (mem_insert_self t (A ∪ B)) ew]


theorem coverGroup (ny : y ∉ A)
    (bad : ∀ a ∈ B, a ∈ A ∧ ¬ DSep G {y} {a} (A \ {a})) (t : Fin n) :
    ∃ N : Network G A t y, ∀ a ∈ B, ∃ c ∈ N.H, a ∈ insert c (G c) := by
  classical
  let U := ancestors G (insert y A)
  let L (v : Fin n) := ∀ P : Fin n → Prop, P y →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ A → (P j ↔ P c)) → P v
  let H := univ.filter L
  have mem (v) : v ∈ H ↔ L v := by simp [H]
  have ym : y ∈ H := (mem _).mpr fun _ h _ => h
  have sub : H ⊆ U := by
    intro i hi
    refine (mem _).mp hi (fun i => i ∈ U) (ancSelf _ _ (mem_insert_self _ _)) ?_
    exact fun _ hc _ e _ => iff_of_true (paClosed _ _ hc e) hc
  have edge {c j} (hu : c ∈ U) (e : j ∈ G c) (nj : j ∉ A) : j ∈ H ↔ c ∈ H := by
    rw [mem,mem]
    exact ⟨fun l P hy h => (h c hu j e nj).mp (l P hy h),
      fun l P hy h => (h c hu j e nj).mpr (l P hy h)⟩
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  have em (i j) : (i,j) ∈ E ↔ j ∈ H ∧ i ∉ A ∧ i ∈ G j := by simp [E]


  have yA := ny
  have out (i) (hi : i ∈ H) (ni : i ∉ A) (ny : i ≠ y) : ∃ j, (i,j) ∈ E := by
    obtain ⟨d,hd,q⟩ := (anc_iff_reaches).mp (sub hi)
    rcases q.cases_head with rfl | ⟨j,e,r⟩
    · exact ((mem_insert.mp hd).elim ny ni).elim
    have uj := (anc_iff_reaches).mpr ⟨d,hd,r⟩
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
  let N : Network G A t y := {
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

  exact ⟨N,fun a ha => cover _ (bad _ ha).1 (bad _ ha).2⟩
end
section
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B H : Finset (Fin n)}

noncomputable def evalK (H A B : Finset (Fin n)) (t : Fin n)
    (M L : NetM G m) (x : Vec n m) (k : Vec n m → ℝ) :=
  ∑ z ∈ off A x, cond L.joint A B z *
    (marg (fun w => M.joint w * k w) (insert t (A ∪ B)) z / marg M.joint (insert t (A ∪ B)) z)

noncomputable def pin (A : Finset (Fin n)) (u : Vec n m) (k : Vec n m → ℝ) (w : Vec n m) :=
  if ∀ i ∈ A, w i = u i then k w else 0

theorem evalPin (M L : NetM G m) (x u : Vec n m) (k : Vec n m → ℝ)
    (eq : ∀ i ∉ A, u i = x i) :
    evalK H A B t M L x (pin A u k) = cond L.joint A B u *
      (marg (fun w => M.joint w * k w) (insert t (A ∪ B)) u /
        marg M.joint (insert t (A ∪ B)) u) := by
  have hu : u ∈ off A x := by simpa [off] using eq
  rw [evalK,sum_eq_single_of_mem u hu]
  · apply congrArg (cond L.joint A B u * ·); apply congrArg (· / marg M.joint (insert t (A ∪ B)) u)
    apply sum_congr rfl
    intro w hw
    simp only [mem_filter] at hw
    change M.joint w * pin A u k w = M.joint w * k w
    rw [pin,ite_eq_left (fun i hi => hw.2 _ (mem_insert_of_mem (mem_union_left _ hi)))]
  intro z hz ne
  have h : marg (fun w => M.joint w * pin A u k w) (insert t (A ∪ B)) z = 0 := by
    apply sum_eq_zero
    intro w hw
    simp only [off,mem_filter] at hw hz
    rw [pin,ite_eq_right,mul_zero]
    intro e
    apply ne; funext i
    by_cases hi : i ∈ A
    · exact (hw.2 _ (mem_insert_of_mem (mem_union_left _ hi))).symm.trans (e _ hi)
    exact (hz.2 i hi).trans (eq _ hi).symm
  rw [h,zero_div,mul_zero]

theorem separateTest (hm : 3 ≤ m) (ac : Acyclic G) (ta : t ∉ A)
    (ab : Disjoint A B) (ha : a ∈ H) (av : a ∈ insert t (A ∪ B))
    (cov : ∀ i ∈ A, ∃ j ∈ H, i ∈ insert j (G j))
    (M N : NetM G m) (x u : Vec n m) (sm : Same t x M.cpt N.cpt)
    (dif : u a ≠ x a) (eu : ∀ i, i ≠ a → u i = x i)
    (change : a ∈ A → delta (A ∪ B) x u M.cpt N.cpt ≠ 0) :
    ∃ P : Test G, Center P a ∧ lhsV H A B t P ≠ 0 := by
  classical
  let f (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ insert i (G i), j ∈ A → j ≠ a → w j = x j then 1 else 0
  let D (w : Vec n m) := (if w a = x a then M.cpt a w (u a) else 0) -
      (if w a = u a then M.cpt a w (x a) else 0)
  let K (i : Fin n) (w : Vec n m) := f i w * (if i = a then D w else 1)
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    have eq : f i w = f i z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => by rw [h _ hj])
    by_cases hi : i = a
    · subst i
      simp only [K,eq,D,h _ (mem_insert_self _ _),M.local_ a w z (fun j hj => h j (mem_insert_of_mem hj))]
    simp [K,hi,eq]
  have bd (i w) : |K i w| ≤ 1 := by
    have le (v) : M.cpt a w v ≤ 1 :=
      (single_le_sum (s := univ) (f := M.cpt a w) (fun _ _ => (M.pos _ _ _).le) (mem_univ v)).trans_eq (M.norm _ _)
    have b : |D w| ≤ 1 := by
      rw [abs_le]; unfold D
      split_ifs <;> constructor <;> linarith [M.pos a w (x a),M.pos a w (u a),le (x a),le (u a)]
    unfold K f; split_ifs <;> simp [b]
  let T (L : NetM G m) : Test G := ⟨m,L,x,K,loc,bd⟩
  have ce (L : NetM G m) (el : L.cpt a = M.cpt a) : Center (T L) a := by
    intro z
    change (∑ v, L.cpt a z v * K a (Function.update z a v)) = 0
    have fe (v : Fin m) : f a (Function.update z a v) = f a z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun _ => forall_congr' fun h => by rw [Function.update_of_ne h])
    have pe (v : Fin m) : M.cpt a (Function.update z a v) = M.cpt a z := by
      obtain ⟨r,d⟩ := ac
      exact M.local_ _ _ _ (fun j hj => Function.update_of_ne (ne_of_apply_ne r (d a j hj).ne) _ _)
    simp only [K,fe,ite_true,D,pe,Function.update_self,el,mul_sub,mul_ite,mul_zero,sum_sub_distrib,
      sum_ite_eq',mem_univ]
    ring
  let g (z : Vec n m) (w : Vec n m) := M.cpt a w (z a)
  have prodK (w) : ∏ i ∈ H, K i w =
      pin A x (g u) w - (if a ∈ A then pin A u (g x) w else
        if w a = u a then pin A x (g x) w else 0) +
        (if a ∉ A ∧ w a ≠ x a then -pin A x (g u) w else 0) := by
    rw [show (∏ i ∈ H, K i w) = (∏ i ∈ H, f i w) * D w by simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ha]]
    by_cases e : ∀ i ∈ A, i ≠ a → w i = x i
    · rw [prod_eq_one (fun i _ => show f i w = 1 from ite_eq_left fun j _ hj => e j hj),one_mul]
      by_cases aa : a ∈ A
      · have xx : (∀ i ∈ A, w i = x i) ↔ w a = x a := ⟨fun p => p a aa,fun p i hi =>
          if h : i = a then h.symm ▸ p else e i hi h⟩
        have uu : (∀ i ∈ A, w i = u i) ↔ w a = u a := ⟨fun p => p a aa,fun p i hi =>
          if h : i = a then h.symm ▸ p else (e i hi h).trans (eu i h).symm⟩
        simp [pin,aa,xx,uu,D,g]
      have all (i) (hi : i ∈ A) := e i hi (ne_of_mem_of_not_mem hi aa)
      simp [pin,all,aa,D,g]
      split_ifs <;> ring
    push Not at e
    obtain ⟨i,hi,ne,h⟩ := e
    obtain ⟨j,hj,ij⟩ := cov i hi
    rw [prod_eq_zero hj (show f j w = 0 from ite_eq_right fun p => h (p i ij hi ne))]
    have hx : ¬∀ k ∈ A, w k = x k := fun p => h (p i hi)
    have hu : ¬∀ k ∈ A, w k = u k := fun p => h ((p i hi).trans (eu i ne))
    simp [pin,hx,hu]
  let V := insert t (A ∪ B)
  have pos (v z : Vec n m) : 0 < marg (fun w => M.joint w * g v w) V z / marg M.joint V z :=
    div_pos (marg_pos (fun w => (mul_pos (joint_pos M w) (M.pos _ _ _)).le) _
      (mul_pos (joint_pos M z) (M.pos _ _ _))) (positive_margin _ _ _)
  by_cases aa : a ∈ A
  · have en : N.cpt a = M.cpt a := (sm.1 _ (ne_of_mem_of_not_mem aa ta)).symm
    by_contra hn
    let r (v z : Vec n m) := marg (fun w => M.joint w * g v w) V z / marg M.joint V z
    have zero (L : NetM G m) (el : L.cpt a = M.cpt a) (s : Same t x M.cpt L.cpt) :
        marg L.joint (A ∪ B) x * r u x = marg L.joint (A ∪ B) u * r x u := by
      have l : lhsV H A B t (T L) = 0 := by_contra fun e => hn ⟨_,ce L el,e⟩
      have eq : lhsV H A B t (T L) =
          evalK H A B t M L x (pin A x (g u)) - evalK H A B t M L x (pin A u (g x)) := by
        rw [lhsV,evalK,evalK,← sum_sub_distrib]
        refine sum_congr rfl fun z hz => ?_
        simp only [off,mem_filter] at hz
        dsimp only [T]
        have h (w : Vec n m) (hw : ∀ i ∈ V, w i = z i) : L.joint w = M.joint w := by
          apply prod_congr rfl; intro i _
          by_cases hi : i = t
          · subst i; rw [(hw t (mem_insert_self _ _)).trans (hz.2 t ta),s.2]
          rw [s.1 _ hi]
        have ap : marg (fun w => L.joint w * ∏ i ∈ H, K i w) V z =
            marg (fun w => M.joint w * pin A x (g u) w) V z - marg (fun w => M.joint w * pin A u (g x) w) V z := by
          simp only [marg_eq_agree,← sum_sub_distrib]
          refine sum_congr rfl fun w hw => ?_
          rw [h _ (mem_agree.mp hw),prodK]
          simp [aa,mul_sub]
        rw [ap,← sameMargin s (mem_insert_self t (A ∪ B)) (hz.2 t ta)]
        -- The sum weights use L in both terms.
        ring
      rw [eq,evalPin M L x x _ (fun _ _ => rfl),evalPin M L x u _ (fun i hi => eu i (ne_of_mem_of_not_mem aa hi).symm),
        sub_eq_zero] at l
      unfold cond at l
      have eb : marg L.joint B u = marg L.joint B x :=
        marg_congr _ _ (fun i hi => eu i (ne_of_mem_of_not_mem hi (disjoint_left.mp ab aa)))
      rw [eb,div_mul_eq_mul_div,div_mul_eq_mul_div,div_left_inj' (massPos L B x)] at l
      exact l
    have p := zero M rfl ⟨fun _ _ => rfl,fun _ => rfl⟩
    have q := zero N en sm
    apply change aa
    rw [delta,sub_eq_zero]
    apply mul_right_cancel₀ (pos u x).ne'
    change marg M.joint _ _ * marg N.joint _ _ * r u x = marg N.joint _ _ * marg M.joint _ _ * r u x
    rw [mul_right_comm, p,mul_right_comm (marg N.joint _ x),q]; ring
  refine ⟨T M,ce M rfl,?_⟩
  have e : lhsV H A B t (T M) = evalK H A B t M M x (pin A x (g u)) := by
    rw [lhsV,evalK]
    refine sum_congr rfl fun z hz => ?_
    simp only [off,mem_filter] at hz
    dsimp only [T]
    congr 2
    rw [marg_eq_agree,marg_eq_agree]
    apply sum_congr rfl
    intro w hw
    have wa := (mem_agree.mp hw a av).trans (hz.2 a aa)
    rw [prodK]; simp [aa,wa,dif.symm]
  rw [e,evalPin M M x x _ (fun _ _ => rfl)]
  exact (mul_pos (div_pos (positive_margin M _ x) (positive_margin M B x)) (pos u x)).ne'
end
section
variable {n : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B : Finset (Fin n)}
def Live (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ i ∈ A, ¬ DSep G {t} {i} ((A ∪ B).erase i) ∧
    ¬ DSep G {y} {i} ((insert t (A ∪ B)) \ {i})

theorem activeImpossible (hg : Acyclic G) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (ny : y ∉ insert t (A ∪ B)) (act : Active G t B) (hv : ValidS G t y A B)
    (live : Live G t y A B) (ne : A.Nonempty) : False := by
  classical
  obtain ⟨N,cov⟩ := coverGroup (B := A) ny (fun a ha => ⟨by simp [ha],(live _ ha).2⟩) t
  let x : State n := fun _ => 0
  let u (i) : State n := Function.update x i 1
  have dif (i) : u i i ≠ x i := by simp [u,x]
  have eu (i j) (e : j ≠ i) : u i j = x j := Function.update_of_ne e _ _
  have ex (i) (hi : i ∈ A) :
      ∃ M J : NetM G 4, Same t x M.cpt J.cpt ∧ delta (A ∪ B) x (u i) M.cpt J.cpt ≠ 0 := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp act.1
    have w := distinguishPair (by decide : 3 ≤ 4) (by simp [ta,tb] : t ∉ A ∪ B)
      (anc_iff_reaches.mpr ⟨v,mem_union_right _ hv,p⟩) x (u i) (mem_union_left _ hi) (dif i).symm (live i hi).1
    obtain ⟨M,J,e,f⟩ := forcePair (by decide : 0 < 4) x ({0} : Finset ℕ)
      (fun _ => delta (A ∪ B) x (u i)) (fun _ => deltaPol _ _ _) (G := G) (t := t)
      (by obtain ⟨P,Q,s,h,_⟩ := w; exact fun _ _ => ⟨P,Q,s,h⟩)
    exact ⟨M,J,e,f _ (mem_singleton_self _)⟩
  obtain ⟨a,aa⟩ := ne
  obtain ⟨M,J,mj,d⟩ := ex a aa
  let V := insert t (A ∪ B)
  have work (S : Finset (Fin n)) (sub : S ⊆ N.H ∩ V) :
      ∃ Q : Test G, 0 < Q.k ∧ lhsV N.H A B t Q ≠ 0 ∧ ∀ i ∈ S, Center Q i := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨4,M,x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,by change 0 < 4; decide,?_,by simp⟩
      have h (x) : marg M.joint V x / marg M.joint V x = 1 := div_self (massPos M _ _)
      simp only [Q,lhsV,prod_const_one,mul_one]
      simp only [show ∀ z, marg M.joint (insert t (A ∪ B)) z / marg M.joint (insert t (A ∪ B)) z = 1 from h,
        mul_one,normCond M ab,one_ne_zero,ne_eq,not_false_eq_true]
    | @insert i S _ ih =>
      obtain ⟨hi,hs⟩ := insert_subset_iff.mp sub
      obtain ⟨Q,q,nq,cq⟩ := ih hs
      obtain ⟨ih,iv⟩ := mem_inter.mp hi
      have e : ∃ P : Test G, Center P i ∧ lhsV N.H A B t P ≠ 0 := by
        by_cases ia : i ∈ A
        · obtain ⟨U,W,s,h⟩ := ex i ia
          exact separateTest (by decide) hg ta ab ih iv cov U W x (u i) s (dif i) (eu i) (fun _ => h)
        exact separateTest (by decide) hg ta ab ih iv cov M J x (u i) mj (dif i) (eu i) (fun h => (ia h).elim)
      obtain ⟨P,cp,np⟩ := e
      have p : 0 < P.k := Nat.zero_lt_of_lt (P.x t).isLt
      refine ⟨pairTest P Q,?_,?_,?_⟩
      · simp only [pairTest,Fintype.card_prod,Fintype.card_fin]; exact Nat.mul_pos p q
      · rw [pair_lhs]; exact mul_ne_zero np nq
      intro k hk
      apply pair_center
      rcases mem_insert.mp hk with rfl|hk
      · exact .inl cp
      exact .inr (cq _ hk)
  obtain ⟨Q,qp,nq,cq⟩ := work _ Subset.rfl
  let L (v : State n) (i : Fin n) (w : State n) : ℝ :=
    if ∀ j ∈ A, j ∈ insert i (G i) → w j = v j then 1 else 0
  let P (U : NetM G 4) (v : State n) : Test G :=
    ⟨4,U,x,L v,by
      intro i z w h; unfold L; congr 1
      exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h j e]),
      by intro i w; unfold L; split <;> simp⟩
  have cell (U : NetM G 4) (v : State n) (ev : ∀ i ∉ A, v i = x i) :
      lhsV N.H A B t (P U v) = cond U.joint A B v := by
    have p (w) : ∏ i ∈ N.H, L v i w = pin A v (fun _ => 1) w := by
      unfold pin; split
      next e => exact prod_eq_one (fun i _ => ite_eq_left fun j hj _ => e _ hj)
      next e =>
        obtain ⟨i,hi,ne⟩ := not_forall₂.mp e
        obtain ⟨j,hj,ij⟩ := cov _ hi
        exact prod_eq_zero hj (ite_eq_right fun f => ne (f i hi ij))
    simp only [lhsV,P,p]
    change evalK N.H A B t U U x _ = _
    rw [evalPin U U x v _ ev]
    simp only [mul_one,div_self (massPos U _ _)]
  have eq (v : State n) (ev : ∀ i ∉ A, v i = x i) :
      cond M.joint A B v = cond J.joint A B v := by
    let U := pairTest (P M v) Q
    let W := pairTest (P J v) Q
    have same : Same t U.x U.M.cpt W.M.cpt := by
      constructor
      · intro i hi; funext w b; simp only [U,W,pairTest,P,mj.1 _ hi]
      intro w; simp only [U,W,pairTest,P,zipV,Equiv.symm_apply_apply,mj.2]
    have hc (T : NetM G 4) (i) (h : i ∈ N.H) (iv : i ∈ V) :
        Center (pairTest (P T v) Q) i :=
      pair_center _ _ _ (.inr (cq _ (mem_inter.mpr ⟨h,iv⟩)))
    have big : 3 ≤ U.k := by
      simp only [U,pairTest,P,Fintype.card_prod,Fintype.card_fin]; omega
    have k : lhsV N.H A B t U = lhsV N.H A B t W :=
      networkPair hg big ab ta tb act hv ny N U.M W.M U.x same U.K U.loc U.bd (hc M) (hc J)
    unfold U W at k
    rw [pair_lhs,pair_lhs,cell M v ev,cell J v ev] at k
    exact mul_right_cancel₀ nq k
  have e := eq x (fun _ _ => rfl)
  have f := eq (u a) (fun i hi => eu a i (ne_of_mem_of_not_mem aa hi).symm)
  have b (U : NetM G 4) : marg U.joint B (u a) = marg U.joint B x :=
    marg_congr _ _ fun i hi => eu a i (ne_of_mem_of_not_mem hi (disjoint_left.mp ab aa))
  rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos J _ _)] at e
  rw [cond,cond,b,b,div_eq_div_iff (massPos M _ _) (massPos J _ _)] at f
  apply d
  rw [delta,sub_eq_zero]
  change marg M.joint _ _ * marg J.joint _ _ = marg J.joint _ _ * marg M.joint _ _
  apply mul_right_cancel₀ (massPos J B x)
  rw [mul_right_comm,e,mul_assoc,mul_comm (marg M.joint B x),← f]
  ring
end
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
abbrev X (n : ℕ) := Fin n → Fin 2

theorem total (hg : Acyclic G) (M : Net G) (x : X n) : marg M.joint ∅ x = 1 := by
  rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hg]

theorem margT (hg : Acyclic G) (M : Net G) (i : Fin n) (x : X n) :
    cond M.joint {i} ∅ x = marg M.joint {i} x := by
  rw [cond, union_empty, total hg, div_one]

def oneAt (t : Fin n) (x : X n) := Function.update x t 1

theorem pos (M : Net G) (S : Finset (Fin n)) (z : X n) : 0 < marg M.joint S z :=
  marg_pos (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) S (prod_pos (fun i _ => M.pos i z _))

theorem memOff {z w : X n} : z ∈ off Z w ↔ ∀ i ∉ Z, z i = w i := by simp [off]

theorem margFix (M : Net G) (hk : k ∉ B) (z : X n) (u : Fin 2) :
    marg M.joint (insert k B) (Function.update z k u) =
    ∑ a ∈ univ.filter (fun a : X n => ∀ i ∈ insert k B, a i = z i),
      M.joint (Function.update a k u) := by
  unfold marg
  simp only [sum_filter,mem_insert,forall_eq_or_imp,Function.update_self]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun a => Function.update a k (z k)) (fun a => Function.update a k u)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]

-- At a sink a constant shift in its table shifts each conditional
-- probability of zero by exactly the same amount.
theorem shift (M : Net G) (ho : ∀ i, k ∉ G i) (r : ℝ) :
    ∃ (N : Net G) (u : ℝ),
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z) ∧
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) S z = marg M.joint S z) := by
  obtain ⟨a,_,ha⟩ := univ.exists_min_image (fun z => M.cpt k z 0) ⟨nil _,mem_univ _⟩
  let d := M.cpt k a 0 / 2
  have hd : 0 < d := half_pos (M.pos k a 0)
  have h (z) : 0 < M.cpt k z 0 - d ∧ M.cpt k z 0 - d < 1 := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    unfold d
    constructor <;> linarith only [M.pos k a 0,ha z (mem_univ _),M.pos k z 1,e]
  let N := toss M k (fun z => M.cpt k z 0 - d)
    (fun z w e => by rw [M.local_ _ _ _ e]) h
  let u := r / d
  have en (z : X n) : blend u (M.cpt k z (z k)) (N.cpt k z (z k)) =
      M.cpt k z (z k) - (if z k = 0 then r else -r) := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    have ud : u * d = r := div_mul_cancel₀ _ hd.ne'
    simp only [N,toss,ite_true,blend]
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (z k) with h'|h'
    · rw [h',ite_eq_left rfl, ite_eq_left rfl]; linarith
    · rw [h',ite_eq_right (by decide),ite_eq_right (by decide)]
      linarith only [ud,congrArg (fun s => u*s) e]
  have ep (z : X n) : line M N u z = M.joint z -
      (if z k = 0 then r else -r) *
        (M.joint (Function.update z k 0) + M.joint (Function.update z k 1)) := by
    let q := ∏ i ∈ univ.erase k, M.cpt i z (z i)
    have f (b : Fin 2) : M.joint (Function.update z k b) = M.cpt k z b * q := by
      have e (i) : M.cpt i (Function.update z k b) = M.cpt i z :=
        M.local_ _ _ _ fun j hj => Function.update_of_ne
          (show j ≠ k by rintro rfl; exact ho _ hj) _ _
      rw [decomp M k,e,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
    have eq : (∏ i ∈ univ.erase k, blend u (M.cpt i z (z i)) (N.cpt i z (z i))) = q := by
      apply prod_congr rfl
      intro i hi
      simp [N,toss,ne_of_mem_erase hi,blend]
      ring
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    rw [line,← mul_prod_erase _ _ (mem_univ k),eq,en,f,f,← add_mul,e,one_mul,
      decomp M k,sub_mul]
  have main (S : Finset (Fin n)) (hs : k ∉ S) (z : X n) :
      marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z := by
    rw [← sum_marg_insert M.joint hs z,Fin.sum_univ_two,margFix M hs,margFix M hs]
    unfold marg
    simp only [sum_filter,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ i ∈ insert k S, w i = z i
    · simp only [ite_eq_left hw,ep,hw k (mem_insert_self _ _)]
    · simp only [ite_eq_right hw,add_zero,mul_zero,sub_zero]
  refine ⟨N,u,main,?_⟩
  intro S hs z
  rw [← sum_marg_insert (line M N u) hs,Fin.sum_univ_two,main _ hs,main _ hs]
  have e := sum_marg_insert M.joint hs z
  rw [Fin.sum_univ_two] at e
  simp only [Function.update_self,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,
    show ∀ b : Fin 2, marg M.joint S (Function.update z k b) = marg M.joint S z from
      fun b => marg_congr _ _ fun i hi => Function.update_of_ne
        (show i ≠ k by rintro rfl; contradiction) _ _]
  linarith only [e]

-- One isolated zero contradicts the off-diagonal equation whenever
-- the outcome still depends on the selected sink.
-- Composition and contraction for singleton endpoints.
theorem unite {a b c : Fin n}
    (hg : Acyclic G) (h : DSep G {a} {b} Z) (e : DSep G {a} {c} Z) :
    DSep G {a} {b,c} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  have d : DSep G {i} {j} Z := by
    rcases mem_insert.mp hj with rfl|p
    · exact h
    · rwa [mem_singleton.mp p]
  have q := markov hg M d (nil (Fin n))
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem byCond {a b : Fin n} (hg : Acyclic G)
    (h : ∀ M : Net G, cond M.joint {a} (insert b Z) (nil _) =
        cond M.joint {a} Z (nil _)) : DSep G {a} {b} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  have q := h M
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem addCond {a b c : Fin n} (hg : Acyclic G)
    (h : DSep G {a} {b} Z)
    (e : DSep G {a} {c} Z ∨ DSep G {a} {c} (insert b Z)) :
    DSep G {a} {b} (insert c Z) := by
  rcases e with e|e
  · have s := unite hg h e
    apply byCond hg
    intro M
    have p := markov hg M s (nil _)
    have q := markov hg M e (nil _)
    simp only [insert_union,singleton_union] at p q
    exact p.trans q.symm
  · have d : DSep G {a} {c} Z := by
      apply byCond hg
      intro M
      have eq (x : X n) : cond M.joint {a} (insert b (insert c Z)) x =
          cond M.joint {a} Z x := by
        rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
      by_cases hb : b ∈ insert c Z
      · simpa only [insert_eq_of_mem hb] using eq (nil _)
      by_cases ba : b = a
      · subst b
        by_cases ha : a ∈ Z
        · simp [cond,ha,massPos M,div_self]
        exact (noSelf ha M (by
          have hh := markov hg M h (nil _)
          simp only [cond,singleton_union] at hh
          exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp hh))).elim
      have u := cond_total M.joint (v := a) hb (Ne.symm ba) (nil _) (fun _ => pos M _ _)
      have hb' := (not_or.mp (mt mem_insert.mpr hb)).2
      simp only [eq,condEq M.joint (show b ∉ ({a} : Finset _) ∪ Z by simp [ba,hb']),
        ← sum_mul,sum_cond_one M.joint hb _ (pos M _ _),one_mul] at u
      exact u
    apply byCond hg
    intro M
    rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
    exact (by simpa only [singleton_union] using (markov hg M d (nil _)).symm)

theorem barSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

theorem underSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem rootEffect (hg : Acyclic G) (h : G t = ∅) (M : Net G) (x : X n) :
    M.effect t y x = cond M.joint {y} {t} x := by
  have eq (S : Finset (Fin n)) : marg M.joint (insert t S) x =
      M.cpt t x (x t) * marg (M.doJoint {t} x) S x := by
    unfold marg
    rw [mul_sum]
    simp only [sum_filter, mem_insert, forall_eq_or_imp]
    refine sum_congr rfl fun w _ => ?_
    by_cases hs : ∀ i ∈ S, w i = x i
    · by_cases ht : w t = x t
      · have e := M.local_ t w x (by simp [h])
        simp only [ht,true_and,ite_true,Model.doJoint,mem_singleton,forall_eq,
          ← erase_eq,decomp M t w,e]
      · simp [ht,Model.doJoint]
    · simp [hs]
  have e := eq ∅
  rw [insert_empty_eq,marg_empty,M.sum_doJoint hg,mul_one] at e
  rw [cond,union_comm,singleton_union,eq,e,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  rfl

-- Other sink variables can be ignored in tests by making them independent.
theorem restore (S : Finset (Fin n)) (hs : S ⊆ Z)
    (h : DSep (under G S) {t} {y} Z) : DSep G {t} {y} Z := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert k S hk ih =>
    have eq : under G (insert k S) = under (under G S) {k} := by
      funext i
      ext j
      simp [under]
      tauto
    rw [eq] at h
    exact ih (fun i hi => hs (mem_insert_of_mem hi)) (uncutCond (hs (mem_insert_self _ _)) h)

-- Hold every use of the treatment fixed at its observed value.
def freeze (M : Net G) (t : Fin n) (x : X n) : Net (under G {t}) where
  cpt i z := M.cpt i (Function.update z t (x t))
  local_ i z w e := M.local_ _ _ _ fun j hj => by
    by_cases h : j = t
    · simp [h]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
      exact e j (mem_sdiff.mpr ⟨hj,by simp [h]⟩)
  pos := fun _ _ _ => M.pos _ _ _
  norm := fun _ _ => M.norm _ _

theorem frozen (hg : Acyclic G) (h : DSep (under G {t}) {t} {y} Z)
    (M : Net G) (x : X n) :
    cond M.joint {y} (insert t Z) x = cond (freeze M t x).joint {y} Z x := by
  have e (S : Finset (Fin n)) (ht : t ∈ S) :
      marg M.joint S x = marg (freeze M t x).joint S x := by
    unfold marg
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    · next p =>
      have eq : Function.update z t (x t) = z := by rw [← p t ht,Function.update_eq_self]
      simp only [Model.joint,freeze,eq]
    · rfl
  have d := markov (acyclic_subgraph hg (underSub _ _)) (freeze M t x) h.symm x
  rw [singleton_union] at d
  rw [← d,cond,cond,e _ (by simp),e _ (by simp)]

theorem combine (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z)
    (h : DSep (under G {t}) {t} {y} Z) (p : DSep (bar G {t}) {t} {y} Z) :
    DSep G {t} {y} Z := by
  apply DSep.symm
  apply byCond hg
  intro M
  let N : Net (bar G {t}) := {
    cpt := (reset M t).cpt
    pos := (reset M t).pos
    norm := (reset M t).norm
    local_ := by
      intro i z w e
      by_cases k : i = t
      · simp [reset,toss,k]
      · exact (reset M t).local_ _ _ _ (by simpa [bar,k] using e) }
  have a := acyclic_subgraph hg (underSub G {t})
  have s (x : X n) : cond M.joint {y} (insert t Z) x = cond N.joint {y} Z x := by
    have q := markov (acyclic_subgraph hg (barSub _ _)) N p.symm x
    rw [singleton_union] at q
    rw [← q]
    change _ = cond (reset M t).joint {y} (insert t Z) x
    rw [frozen hg h,frozen hg h]
    have same := sameMarginSink a (t := t) (by simp [under]) (freeze (reset M t) t x)
      (freeze M t x) (fun i hi => by simp [freeze,reset,toss,hi])
    rw [cond,cond,same _ (by simp [ty,ht]),same _ ht]
  rw [s,cond_total M.joint ht ty.symm _ (fun _ => pos M _ _)]
  simp only [s,condEq N.joint (show t ∉ ({y} : Finset _) ∪ Z by simp [ht,ty]),← sum_mul,
    sum_cond_one M.joint ht _ (pos M _ _),one_mul]

theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := by
    simpa only [Fintype.card_fin] using iterate_finset_fixed L (fun _ => subset_union_left) (X \ Z)
  have hx : X \ Z ⊆ R := subset_iterate_finset L (fun _ => subset_union_left) _ _
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  refine ⟨fun i => i ∈ R,fun i h hz => hx (mem_sdiff.mpr ⟨h,hz⟩),
    fun i hi hz hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi,hz⟩),?_⟩
  intro c hc i hi _ j hj jz hir
  by_cases he : i = j
  · exact he ▸ hir
  rw [← hr]
  simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
  have hu : insert c (G c) ⊆ S :=
    insert_subset hc (fun _ e => paClosed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)


end
end Aux
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

def Good (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ M : Net G, ∀ x, score M.joint t y A B x = M.effect t y x

theorem subGood {H : Graph (Fin n)} (hs : H.Sub G) (hv : Good G t y A B) :
    Good H t y A B := fun M x => hv (M.lift hs) x

theorem pole (ht : t ∉ A ∪ B) (hv : Good G t y A B)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t (A ∪ B)) = 0)
    (hb : ∀ z, marg (line M N u) B z ≠ 0)
    (hn : ∀ z ∈ (off (A ∪ B) (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t (A ∪ B)) z ≠ 0) :
    mass (line M N u) (A ∪ B) * mass (line M N u) (insert t B) *
      mass (line M N u) (insert y (insert t (A ∪ B))) = 0 := by
  let Z := A ∪ B
  let D := insert t Z
  let w := nil (Fin n)
  let E (s : ℝ) := marg (fun a : X n =>
    if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0) {y} w
  have ep : Poly E := by
    unfold E marg
    apply sumP _ (fun a s => if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0)
    intro a _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i a (a i)) (N.cpt i a (a i))) (fun _ _ => linear _ _)
    · exact const _

  let c (s : ℝ) := marg (line M N s) {t} w * E s
  have cp : Poly c := (margPoly M N {t} w).mul ep
  have he (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : E s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]

  refine isolateRatio (show w ∈ off Z w by simp [off])
    (fun z s => marg (line M N s) B z * marg (line M N s) D z)
    (fun z s => marg (line M N s) Z z * marg (line M N s) (insert t B) z *
      marg (line M N s) (insert y D) z)
    c u cp (fun _ => (margPoly M N _ _).mul (margPoly M N _ _))
    (fun _ => ((margPoly M N _ _).mul (margPoly M N _ _)).mul (margPoly M N _ _))
    ?_ (fun s hs he' i _ => mul_ne_zero (massPos (along M N s hs he') _ i)
      (massPos (along M N s hs he') _ i)) (mul_eq_zero_of_right _ hu)
    (fun z hz => mul_ne_zero (hb z) (hn z hz))
  intro s hs he'
  let P := along M N s hs he'
  unfold c
  rw [he s hs he',← hv,score,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e : marg P.joint {t} z = marg P.joint {t} w :=
    marg_congr _ _ (by simpa using memOff.mp hz t ht)
  change marg P.joint Z z * marg P.joint (insert t B) z * marg P.joint (insert y D) z /
      (marg P.joint B z * marg P.joint D z) = marg P.joint {t} w * _
  rw [cond,cond,cond,union_comm B {t},singleton_union,singleton_union,e]
  unfold D Z
  have := massPos P {t} w
  have := massPos P B z
  have := massPos P (insert t (A ∪ B)) z
  rw [mul_left_comm (marg P.joint {t} w),← mul_assoc (marg P.joint {t} w),mul_div_cancel₀ _ (massPos P _ _)]
  unfold P
  ring

def swapAt (t : Fin n) (z : X n) : X n := fun i => if i = t then flipBit (z i) else z i
theorem sw2 (t : Fin n) : Function.Involutive (swapAt t) := by
  intro z; funext i; by_cases h : i = t <;> simp [swapAt,h,flipBit_flipBit]
def swapEquiv (t : Fin n) := (sw2 t).toPerm
theorem flipLaw (M : Net G) (t : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (swapAt t (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (swapAt t z) (if i = t then flipBit u else u)
    local_ := by
      intro i z w e
      have h : M.cpt i (swapAt t z) = M.cpt i (swapAt t w) :=
        M.local_ _ _ _ fun j hj => by simp [swapAt,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (swapAt t z)
      by_cases e : i = t
      · subst i; rw [Fin.sum_univ_two] at h ⊢; simpa [flipBit,add_comm] using h
      simpa [e] using h }
  refine ⟨N,fun S => ?_⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (swapEquiv t)
  intro z
  have eq : swapEquiv t z = swapAt t z := rfl
  rw [eq]
  have same (i) : swapAt t z i = swapAt t (nil _) i ↔ z i = 0 := by
    by_cases e : i = t
    · subst i; simp only [swapAt,ite_true,nil]; exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
    simp [swapAt,e,nil]
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl


theorem differs (hg : Acyclic G) (hk : k ∉ U) (ha : a ∈ U) (al : a ∉ L)
    (h : ¬ DSep G {k} {a} (U.erase a)) :
    ∃ M : Net G, cond M.joint {k} U (nil _) ≠ cond M.joint {k} L (nil _) := by
  by_contra! he
  have ak : a ≠ k := ne_of_mem_of_not_mem ha hk
  apply h
  apply distinguish hg hk ha (z := swapAt a (nil _)) (by simp [swapAt,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := flipLaw M a
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ / mass N.joint _ at e
  rw [hn,hn,hn,hn] at e
  rw [he M,cond,cond,e]
  exact cond_congr M.joint _ _ (fun i hi => by
    have ne : i ≠ a := ne_of_mem_of_not_mem hi (by simp [ak,al])
    simp [swapAt,ne])

theorem exclude (ht : t ∉ A ∪ B) (hv : Good G t y A B)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y) (kb : k ∉ B)
    (hb : k ∉ U) (he : insert t (A ∪ B) = insert k U)
    (choice : (k = t ∧ L = B) ∨ (k ≠ t ∧ A ∪ B = insert k L ∧ k ∉ L))
    (M : Net G) (hc : cross M.joint U k y ≠ 0)
    (hd : ∀ z ∈ (off U (nil (Fin n))).erase (nil _), Different U k z M)
    (hm : cond M.joint {k} U (nil _) ≠ cond M.joint {k} L (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {k} U x
  have er : r = marg M.joint (insert k U) x / marg M.joint U x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x k = 0 := rfl
  have h₀ : mass (line M N u) (insert t (A ∪ B)) = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t (A ∪ B)) x) (hn : z ≠ x) :
      marg (line M N u) (insert t (A ∪ B)) z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z k = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off U x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = k
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'

  have neq (kl : k ∉ L) : mass (line M N u) (insert k L) ≠ 0 := by
    change marg _ _ x ≠ _
    rw [hs _ kl,ite_eq_left zx,ne_eq,sub_eq_zero]
    intro eq
    apply hm
    change r = _
    rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
    exact eq.symm
  have good : mass (line M N u) (A ∪ B) * mass (line M N u) (insert t B) ≠ 0 := by
    rcases choice with ⟨rfl,rfl⟩|⟨kt,e,kl⟩
    · refine mul_ne_zero ?_ (neq kb)
      change marg _ _ x ≠ _
      rw [hu _ ht]; exact massPos _ _ _
    · rw [e]
      refine mul_ne_zero (neq kl) ?_
      change marg _ _ x ≠ _
      rw [hu _ (by simp [kt,kb])]; exact massPos _ _ _
  have hz := pole ht hv M N u h₀ (fun z => by rw [hu _ kb]; exact massPos _ _ _) (by
    intro z hz
    exact h₁ z (memOff.mpr fun i hi =>
      memOff.mp (mem_of_mem_erase hz) i (fun h => hi (mem_insert_of_mem h))) (ne_of_mem_erase hz))
  have hy := (mul_eq_zero.mp hz).resolve_left good
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y k,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

theorem obstruct (hg : Acyclic G) (ht : t ∉ A ∪ B) (hv : Good G t y A B)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y) (kb : k ∉ B)
    (hb : k ∉ U) (he : insert t (A ∪ B) = insert k U)
    (choice : (k = t ∧ L = B) ∨ (k ≠ t ∧ A ∪ B = insert k L ∧ k ∉ L))
    (full : ∀ v ∈ U, ¬ DSep G {k} {v} (U.erase v))
    (ha : a ∈ U) (al : a ∉ L) (bad : ¬ DSep G {k} {y} U) : False := by
  let S := (off U (nil (Fin n))).erase (nil _)
  obtain ⟨M,hc,hd⟩ := separate hg hb full bad
  have g : Generic G (fun M => cross M.joint U k y ≠ 0) :=
    genLaw _ (fun P => cross P U k y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany S (Different (G := G) U k) (fun _ _ => genDiff _ _ _ _)
    (fun i hi => ⟨M,hd i hi⟩)
  have f : Generic G (fun M => cond M.joint {k} U (nil _) ≠ cond M.joint {k} L (nil _)) := by
    apply genLaw _ (fun p => mass p ({k} ∪ U) * mass p L - mass p ({k} ∪ L) * mass p U)
    · intro R
      rw [cond, cond, ne_eq,div_eq_div_iff (massPos R _ _) (massPos R _ _),ne_eq,sub_eq_zero]
      rfl
    · exact fun P Q => ((massPoly P Q _).mul (massPoly P Q _)).sub
        ((massPoly P Q _).mul (massPoly P Q _))
  obtain ⟨N,⟨c,d⟩,p⟩ := meet (genAnd g e.1) f ⟨M,hc,hd⟩ (differs hg hb ha al (full a ha))
  exact exclude ht hv ho ky kb hb he choice N c d p

end
end Aux
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

def clearAt (M : Net G) (k : Fin n) : Net (bar G {k}) where
  cpt := (reset M k).cpt
  norm := (reset M k).norm
  pos := (reset M k).pos
  local_ := by
    intro i z w h
    by_cases e : i = k
    · simp [reset,toss,e]
    · exact (reset M k).local_ _ _ _ (by simpa [bar,e] using h)

theorem rootReset (hg : Acyclic G) (M : Net G) (x : X n) :
    M.effect t y x = cond (clearAt M t).joint {y} {t} x := by
  rw [← rootEffect (acyclic_subgraph hg (barSub G {t})) (by simp [bar])]
  unfold Model.effect
  congr 1
  funext w
  unfold Model.doJoint
  split
  · apply prod_congr rfl
    intro i hi
    have i' : i ≠ t := by simpa using hi
    simp [clearAt,reset,toss,i']
  rfl

theorem smaller (hg : Acyclic G) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (ab : Disjoint A B) (hk : k ∈ A ∪ B) (ho : ∀ i, k ∉ G i)
    (hv : Good G t y A B) : Good G t y (A.erase k) (B.erase k) := by
  intro M x
  let J := bar G {k}
  have hs : J.Sub G := barSub _ _
  have ha := acyclic_subgraph hg hs
  have hd : Detached J k :=
    ⟨by simp [J,bar],fun j h => ho j (hs _ h)⟩
  let N := clearAt M k
  have kt := ne_of_mem_of_not_mem hk ht
  have ky := ne_of_mem_of_not_mem hk hy
  have eq : score N.joint t y (A.erase k) (B.erase k) x = N.effect t y x := by
    have v := subGood hs hv N x
    have st : t ∉ A.erase k ∪ B.erase k := fun h => ht (by grind)
    have d := sepDetached hd kt.symm st (by simp)
    rw [← v]
    rcases mem_union.mp hk with h|h
    · have p := delA ha N (notMem_erase _ _) (notMem_erase _ _) kt ky (.inl d) x
      rw [insert_erase h] at p
      rw [erase_eq_of_notMem (disjoint_left.mp ab h)] at p ⊢
      exact p.symm
    · have p := delB ha N (notMem_erase _ _) (notMem_erase _ _) kt ky
        (.inr (.inr (.inl ⟨d,sepDetached hd kt.symm
          (fun q => ht (mem_union_right _ (mem_of_mem_erase q))) (notMem_erase _ _)⟩))) x
      rw [insert_erase h,erase_eq_of_notMem (disjoint_right.mp ab h)] at p
      rw [erase_eq_of_notMem (disjoint_right.mp ab h)]
      exact p.symm
  have e (S : Finset (Fin n)) (hk : k ∉ S) (z : X n) :
      marg M.joint S z = marg N.joint S z :=
    (sameMarginSink hg ho M (reset M k) (fun i hi => by simp [reset,toss,hi]) S hk z).symm
  have c (U W : Finset (Fin n)) (hu : k ∉ U) (hw : k ∉ W) (z : X n) :
      cond M.joint U W z = cond N.joint U W z := by
    rw [cond,cond,e W hw,e _ (by simp [hu,hw])]
  have eff : M.effect t y x = N.effect t y x := by
    rw [rootReset hg,rootReset ha]
    have h := sameMarginSink (acyclic_subgraph hg (barSub G {t}))
      (t := k) (fun i h => ho _ (barSub G {t} i h)) (clearAt M t)
      (clearAt (N.lift hs) t) (by
        intro i hi; funext z u
        by_cases it : i = t
        · simp [clearAt,reset,toss,it]
        simp [clearAt,reset,toss,it,N,Model.lift,hi])
    change _ = cond (clearAt (N.lift hs) t).joint {y} {t} x
    rw [cond,cond,h _ (by simp [kt,ky]),h _ (by simp [kt])]
  rw [eff,← eq]
  simp only [score,c (A.erase k) (B.erase k) (by simp) (by simp),
    c (B.erase k) {t} (by simp) (by simp [kt]),c {y} (insert t (A.erase k ∪ B.erase k))
      (by simp [ky]) (by simp [kt])]

theorem sinkMain (hg : Acyclic G) (ht : t ∉ A ∪ B) (hy : y ∉ insert t (A ∪ B))
    (ab : Disjoint A B) (hv : Good G t y A B)
    (ho : ∀ i, k ∉ G i) (kb : k ∉ B) (ba : a ∉ B)
    (hs : ∀ v ∈ Z, ∀ i, v ∉ G i)
    (ka : k ≠ a) (kz : k ∉ Z) (az : a ∉ Z)
    (ch : k = t ∨ a = t)
    (he : insert t (A ∪ B) = insert k (insert a Z))
    (bad : ¬ DSep G {k} {a} Z) (no : ¬ DSep G {k} {y} (insert a Z)) : False := by
  induction Z using Finset.strongInduction generalizing A B with
  | H Z ih =>
    have ky : k ≠ y := by intro e; apply hy; rw [he,← e]; simp
    by_cases h : ∃ v ∈ Z, DSep G {k} {v} (insert a (Z.erase v))
    · obtain ⟨v,hvZ,hd⟩ := h
      have vt : v ≠ t := by grind
      have vs : v ∈ A ∪ B := (mem_insert.mp (show v ∈ insert t (A ∪ B) by rw [he]; simp [hvZ])).resolve_left vt
      refine ih _ (erase_ssubset hvZ) (A := A.erase v) (B := B.erase v) (by grind)
        (by grind) (Disjoint.mono (erase_subset _ _) (erase_subset _ _) ab)
        (smaller hg ht (by grind) ab vs (hs _ hvZ) hv)
        (by grind) (by grind) (fun i hi => hs _ (mem_of_mem_erase hi)) (by grind) (by grind)
        (by ext i; have w := Finset.ext_iff.mp he i; simp only [mem_erase,mem_insert,mem_union] at w ⊢; grind) ?_ ?_
      · intro d; apply bad
        simpa only [insert_erase hvZ] using addCond hg d (.inr hd)
      · intro d; apply no
        simpa only [insert_comm v a,insert_erase hvZ] using addCond hg d (.inl hd)
    have full : ∀ v ∈ insert a Z, ¬ DSep G {k} {v} ((insert a Z).erase v) := by
      intro v hv'
      rcases mem_insert.mp hv' with rfl|hv'
      · rwa [erase_insert az]
      rw [erase_insert_of_ne (ne_of_mem_of_not_mem hv' az).symm]
      exact fun p => h ⟨_,hv',p⟩
    have f (L : Finset (Fin n)) := obstruct (L := L) hg ht hv ho ky kb (by simp [ka,kz] : k ∉ insert a Z)
      he (a := a)
    rcases ch with rfl|rfl
    · exact f (L := B) (.inl ⟨rfl,rfl⟩) full (mem_insert_self _ _) ba no
    exact f (L := Z) (.inr ⟨ka,by ext i; have w := Finset.ext_iff.mp he i; grind,kz⟩) full (mem_insert_self _ _) az no

end
end Aux
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reaches G s v) :
    Reaches (under G S) s v ∨ ∃ u ∈ S, Reaches G s u ∧ Reaches G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reaches G s v)
    (hS : ∀ u ∈ S, ¬ (Reaches G s u ∧ Reaches G u v)) :
    Reaches (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

theorem narrow (no : t ∉ ancestors G B) (h : A ⊆ B) : t ∉ ancestors G A := by
  intro e
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp e
  exact no (anc_iff_reaches.mpr ⟨v,h hv,p⟩)

theorem preAdd (no : t ∉ ancestors G B) (h : DSep G {t} {k} B) (hk : k ∉ B) :
    t ∉ ancestors G (insert k B) := by
  intro he
  obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp he
  rcases mem_insert.mp hv with rfl|hv
  · have u := reach_under_of_no_through B p (fun i hi e => no (anc_iff_reaches.mpr ⟨i,hi,e.1⟩))
    exact not_sep_of_common_source G _ (underSub G B) _ _ _
      (fun b => no (ancSelf _ _ b)) hk (fun _ _ he => (mem_sdiff.mp he).2) t .refl u h
  exact no (anc_iff_reaches.mpr ⟨v,hv,p⟩)

theorem weight (M : NetM G m) (t : Fin n) (A B : Finset (Fin n)) (z : Vec n m) :
    cond M.joint A B z * cond M.joint B {t} z =
    marg M.joint (A ∪ B) z * cond M.joint {t} B z / marg M.joint {t} z := by
  rw [cond,cond,cond,union_comm B {t}]
  ring

theorem move (hg : Acyclic G) (hv : ValidS G t y A B) (hk : k ∈ B)
    (hd : DSep G {t} {k} (B.erase k)) : ValidS G t y (insert k A) (B.erase k) := by
  intro m M x
  rw [← hv,score,score,show insert k A ∪ B.erase k = A ∪ B by ext; grind]
  apply sum_congr rfl
  intro z hz
  rw [← mul_assoc,← mul_assoc,weight,weight,show insert k A ∪ B.erase k = A ∪ B by ext; grind]
  have e := markov hg M hd z
  rw [singleton_union,insert_erase hk] at e
  rw [e]

def Flex (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ i ∈ B, DSep G {t} {i} (B.erase i) →
    ¬ DSep G {t} {i} ((A ∪ B).erase i) ∧ ¬ DSep G {y} {i} ((insert t (A ∪ B)) \ {i})

theorem initial (ab : Disjoint A B) (tb : t ∉ B) (ta : t ∉ A) (red : Reduced G t y A B) :
    Live G t y A B ∧ Flex G t y A B := by
  constructor
  · intro i hi
    have ib := disjoint_left.mp ab hi
    have it := ne_of_mem_of_not_mem hi ta
    rw [show (insert t (A ∪ B)) \ {i} = insert t ((A \ {i}) ∪ B) by ext; grind,
      show (A ∪ B).erase i = (A \ {i}) ∪ B by ext; grind]
    exact red.1 i hi
  intro i hi d
  have ia := disjoint_right.mp ab hi
  have it := ne_of_mem_of_not_mem hi tb
  rw [show (insert t (A ∪ B)) \ {i} = insert t (A ∪ (B \ {i})) by ext; grind,
      show (A ∪ B).erase i = A ∪ (B \ {i}) by ext; grind]
  rw [erase_eq] at d
  exact ⟨fun e => red.2 i hi (.inr (.inr (.inl ⟨e,d⟩))),
    fun e => red.2 i hi (.inr (.inr (.inr ⟨d,e⟩)))⟩

theorem noB (hg : Acyclic G) (ab : Disjoint A B) (ta : t ∉ A) (tb : t ∉ B)
    (ny : y ∉ insert t (A ∪ B)) (hv : ValidS G t y A B)
    (live : Live G t y A B) (ne : A.Nonempty) (flex : Flex G t y A B) :
    t ∉ ancestors G B := by
  induction B using Finset.strongInduction generalizing A with
  | H B ih =>
    by_cases h : ∃ k ∈ B, DSep G {t} {k} (B.erase k)
    · obtain ⟨k,hk,hd⟩ := h
      have e : insert k A ∪ B.erase k = A ∪ B := by ext; grind
      suffices t ∉ ancestors G (B.erase k) by
        simpa only [insert_erase hk] using preAdd this hd (notMem_erase _ _)
      refine ih _ (erase_ssubset hk) (A := insert k A)
        (by rw [disjoint_insert_left]; exact ⟨notMem_erase _ _,ab.mono_right (erase_subset _ _)⟩)
        (by grind) (by grind) (by rwa [e]) (move hg hv hk hd) ?_ (insert_nonempty _ _) ?_
      · intro i hi; rw [e]
        rcases mem_insert.mp hi with rfl|hi
        · exact flex i hk hd
        exact live i hi
      intro i hi d
      rw [e]
      apply flex i (mem_of_mem_erase hi)
      have u : insert i ((B.erase k).erase i) = B.erase k := insert_erase hi
      have f := addCond hg d (.inr (show DSep G {t} {k} (insert i ((B.erase k).erase i)) by rwa [u]))
      rwa [show insert k ((B.erase k).erase i) = B.erase i by ext; grind] at f
    intro h'
    exact activeImpossible hg ab ta tb ny ⟨h',fun i hi d => h ⟨i,hi,d⟩⟩ hv live ne

end
end Aux
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

theorem blocked (hg : Acyclic G) (hv : Good G t y A B) (rt : G t = ∅)
    (nb : t ∉ ancestors G B) (hy : y ∉ A ∪ B)
    (h : DSep G {t} {y} (A ∪ B)) : DSep G {t} {y} ∅ := by
  have tb : DSep G {t} B ∅ := by
    apply uncutTreatment hg (by simpa using nb)
    exact (sepIsolated (by simp [under]) (by simp [under,rt])
      (fun b => nb (ancSelf _ _ b))).symm
  apply DSep.symm
  apply byCond hg
  intro M
  let x := nil (Fin n)
  have e := hv M x
  rw [rootEffect hg rt] at e
  rw [insert_empty_eq,← e,margT hg,score]
  have p (z : X n) : cond M.joint B {t} z = marg M.joint B z := by
    have q := markov hg M tb.symm z
    rw [union_empty] at q
    rw [q,cond,union_empty,total hg,div_one]
  have q (z : X n) : cond M.joint {y} (insert t (A ∪ B)) z = cond M.joint {y} (A ∪ B) z := by
    rw [← singleton_union,markov hg M h.symm]
  rw [← sumMargSet M.joint (show Disjoint (A ∪ B) {y} by simpa using hy) x]
  apply sum_congr rfl
  intro z _
  rw [p,q,← mul_assoc,cond,div_mul_cancel₀ _ (massPos M _ _),cond,
    mul_div_cancel₀ _ (massPos M _ _),union_comm]

theorem noThrough (hg : Acyclic G) (hv : Good G t y A B) (nb : t ∉ ancestors G B)
    (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B) (ha : a ∈ A ∪ B)
    (p : Reaches G t a) (q : Reaches G a y) : False := by
  classical
  let P (i) := Reaches G a i
  let J : Graph (Fin n) := fun j =>
    if j = a then G j else (G j).filter (fun i => P i ↔ P j)
  have sub : J.Sub G := by
    intro i; unfold J; split
    · exact Subset.rfl
    exact filter_subset _ _
  have ja := acyclic_subgraph hg sub
  have u {v} (hv : Reaches G t v) (va : Reaches G v a) : Reaches J t v := by
    induction hv with
    | refl => exact .refl
    | @tail i j r e ih =>
      have ia : Reaches G i a := va.head e
      refine (ih ia).tail ?_
      by_cases h : j = a
      · simpa [J,h] using e
      have ni : ¬ P i := fun s => mem_parent_no_reverse hg e (va.trans s)
      have nj : ¬ P j := reaches_asymm_of_ne hg va (Ne.symm h)
      simpa [J,h,ni,nj] using e
  have v : Reaches J a y := by
    clear hv hy
    induction q with
    | refl => exact .refl
    | @tail i j r e ih =>
      have pi : P i := r
      have pj : P j := r.tail e
      apply ih.tail
      by_cases h : j = a
      · simpa [J,h] using e
      simpa [J,h,pi,pj] using e
  let K := bar J {t}
  have ks : K.Sub G := fun i _ h => sub _ (barSub J {t} i h)
  have ty : Reaches K t y := bar_reaches_from ja ((u p .refl).trans v)
  have d : DSep K {t} {y} (A ∪ B) := by
    apply DSep.symm
    refine sep_coloring P (by simpa [P] using q) (by
      simpa [P] using reaches_asymm_of_ne hg p (ne_of_mem_of_not_mem ha ht)) ?_
    intro c _ i hi iz j hj jz
    by_cases ca : c = a
    · subst c
      have f (w) (hw : w ∈ insert a (K a)) (wz : w ∉ A ∪ B) : ¬ P w :=
        mem_parent_no_reverse hg (ks _ ((mem_insert.mp hw).resolve_left
          (ne_of_mem_of_not_mem ha wz).symm))
      exact iff_of_false (f i hi iz) (f j hj jz)
    have f (w) (hw : w ∈ insert c (K c)) (wz : w ∉ A ∪ B) : P w ↔ P c := by
      rcases mem_insert.mp hw with rfl|hw
      · rfl
      have e : w ∈ J c := barSub J {t} c hw
      simp only [J,ca,ite_false,mem_filter] at e
      exact e.2
    exact (f i hi iz).trans (f j hj jz).symm
  have no : t ∉ ancestors K B := by
    intro he
    obtain ⟨b,hb,r⟩ := anc_iff_reaches.mp he
    exact nb (anc_iff_reaches.mpr ⟨b,hb,reaches_sub ks r⟩)
  exact not_sep_of_common_source K K (fun _ => Subset.rfl) _ _ ∅ (notMem_empty _)
    (notMem_empty _) (fun _ _ _ => notMem_empty _) t .refl ty
    (blocked (acyclic_subgraph hg ks) (subGood ks hv) (by simp [K,bar]) no hy d)

theorem uncutTip {X Y Z : Finset (Fin n)} (hk : k ∈ X ∪ Y ∪ Z)
    (tip : ∀ c ∈ ancestors G (X ∪ Y ∪ Z), k ∉ G c)
    (h : DSep (under G {k}) X Y Z) : DSep G X Y Z := by
  have sub := ancCut (G := G) (.inl hk)
  apply transferSep h
  intro i j _ _ e
  have f (c) (hc : c ∈ ancestors G (X ∪ Y ∪ Z)) : G c ⊆ under G {k} c :=
    fun _ p => mem_sdiff.mpr ⟨p,by simpa using ne_of_mem_of_not_mem p (tip c hc)⟩
  refine ⟨sub e.1,sub e.2.1,?_⟩
  rcases e.2.2 with p|p|⟨c,hc,p,q⟩
  · exact .inl (f _ e.1 p)
  · exact .inr (.inl (f _ e.2.1 p))
  exact .inr (.inr ⟨c,sub hc,f _ hc p,f _ hc q⟩)

theorem noS (hg : Acyclic G) (hv : Good G t y A B) (nb : t ∉ ancestors G B)
    (ab : Disjoint A B) (ht : t ∉ A ∪ B) (hy : y ∉ insert t (A ∪ B))
    (live : Live G t y A B) : t ∉ ancestors G (A ∪ B) := by
  classical
  intro hn
  obtain ⟨r,hr⟩ := hg
  have ac : Acyclic G := ⟨r,hr⟩
  let S := A ∪ B
  let Q := S.filter (Reaches G t)
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hn
  obtain ⟨i,hi,maxi⟩ := Q.exists_max_image r ⟨w,mem_filter.mpr ⟨hw,p⟩⟩
  obtain ⟨is',ti⟩ := mem_filter.mp hi
  have ib : i ∉ B := fun b => nb (anc_iff_reaches.mpr ⟨i,b,ti⟩)
  have ia := (mem_union.mp is').resolve_right ib
  have it := ne_of_mem_of_not_mem is' ht
  have iy := noThrough ac hv nb ht (by grind) is' ti
  have tip (U : Finset (Fin n)) (su : U ⊆ insert y (insert t S))
      (c) (hc : c ∈ ancestors G U) (e : i ∈ G c) : False := by
    obtain ⟨v,hv',cv⟩ := anc_iff_reaches.mp hc
    have iv : Reaches G i v := cv.head e
    rcases mem_insert.mp (su hv') with rfl|h
    · exact iy iv
    have lt := lt_of_lt_of_le (hr c i e) (rank_le_reaches hr cv)
    rcases mem_insert.mp h with rfl|h
    · exact (Nat.not_lt_of_ge (rank_le_reaches hr ti)) lt
    exact (Nat.not_lt_of_ge (maxi v (mem_filter.mpr ⟨h,ti.trans iv⟩))) lt
  let Z := S.erase i
  let J := under G {i}
  have iz : i ∉ Z := notMem_erase _ _
  have tz : t ∉ Z := fun h => ht (mem_of_mem_erase h)
  have eq : insert i Z = S := insert_erase is'
  have d : ¬ DSep J {i} {t} Z := by
    intro h
    apply (live i ia).1
    exact (uncutTip (by simp) (tip _ (by rw [← eq]; grind)) h).symm
  have l : ¬ DSep J {i} {y} (insert t Z) := by
    intro h
    apply (live i ia).2
    rw [show (insert t (A ∪ B)) \ {i} = insert t Z by unfold Z S; ext; grind]
    exact (uncutTip (by simp) (tip _ (by rw [← eq]; grind)) h).symm
  have s : (under J Z).Sub G := fun j _ h => underSub G {i} j (underSub J Z j h)
  exact sinkMain (acyclic_subgraph ac s) ht hy ab (subGood s hv)
    (k := i) (a := t) (Z := Z) (by simp [J,under]) ib (by grind)
    (fun v vz => by simp [under,vz]) it iz tz (.inr rfl)
    (by rw [insert_comm,eq])
    (fun p => d (restore Z Subset.rfl p))
    (fun p => l (restore Z (subset_insert _ _) p))

theorem W (hg : Acyclic G) (hv : Good G t y A B) (ns : t ∉ ancestors G (A ∪ B))
    (ab : Disjoint A B) (ht : t ∉ A ∪ B) (hy : y ∉ insert t (A ∪ B))
    (live : Live G t y A B) (ne : A.Nonempty) :
    DSep (under G {t}) {t} {y} (A ∪ B) := by
  obtain ⟨i,hi⟩ := ne
  let S := A ∪ B
  let Z := S.erase i
  have hs : i ∈ S := mem_union_left _ hi
  have eq : insert i Z = S := insert_erase hs
  let J := under G {t}
  have s : (under J Z).Sub G := fun j _ h => underSub G {t} j (underSub J Z j h)
  by_contra no
  refine sinkMain (acyclic_subgraph hg s) ht hy ab (subGood s hv)
    (k := t) (a := i) (Z := Z) (by simp [J,under]) (by grind) (disjoint_left.mp ab hi)
    (fun v vz => by simp [under,vz]) (ne_of_mem_of_not_mem hs ht).symm
    (fun h => ht (mem_of_mem_erase h)) (notMem_erase _ _) (.inl rfl)
    (by rw [eq]) ?_ ?_
  · intro p
    exact (live i hi).1 (uncutTreatment hg (by rw [singleton_union,eq]; exact ns)
      (restore Z Subset.rfl p))
  intro p
  have e := restore Z (subset_insert i Z) p
  rw [eq] at e
  exact no e

end
end Aux
namespace Small
open IdTheory Finset

/-- The shape: (sum_{a} P(a | t) P(y | a)). -/
def F : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) (.prob 1 {2})))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- When a variable `B` may be removed, from A: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]
-- The reachability, Markov and witness arguments below are adapted from
-- SetShape06. Here every sum and removal acts on a single set A.
set_option maxHeartbeats 1600000
def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

theorem inflate_iterate_fixed {n : ℕ}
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

theorem seed_mem_ancestors {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) : S ⊆ ancestors G S := by
  have h (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  simpa [ancestors] using h n

theorem ancestors_parent_closed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using
      inflate_iterate_fixed (addParents G) (fun _ => Finset.subset_union_left) S
  rw [← hf]
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨i, hi, hj⟩

theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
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

theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reach G i j := by
  rw [mem_ancestors_iff_reaches]
  simp

theorem reach_rank {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) : rank s ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hRank _ _ he).le

theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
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

theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

theorem sum_drop_nonancestors {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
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
    {t y : Fin n} {A : Finset (Fin n)}

theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

theorem ancestral (hG : Acyclic G)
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

theorem off_sub {S Z : Finset (Fin n)} {x z : ∀ j, Fin (card j)} :
    z ∈ off (S \ Z) x ↔ (∀ i ∉ S, z i = x i) ∧ (∀ i ∈ Z, z i = x i) := by
  simp only [off, mem_filter, mem_univ, true_and, mem_sdiff, not_and_or, not_not,
    or_imp, forall_and]

-- Sum away all factors outside the ancestral set. To cross-multiply the
-- conditional probabilities, interchange the X component between two
-- assignments that agree on Z. Each family of parents together with its
-- child is a clique, so the product of their two factors is preserved.
theorem globalMarkov (hG : Acyclic G)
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

noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off A x, cond P A {t} z * cond P {y} A z

theorem eval_score {R : Fin 3 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, singleton_biUnion,
    hr.treatment, hr.outcome, score]
  rfl

theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

theorem chain (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    (v : Fin n) (x : ∀ i, Fin (card i)) :
    cond M.joint (insert v S) H x =
      cond M.joint {v} (S ∪ H) x * cond M.joint S H x := by
  simp only [cond, ← insert_eq, insert_union]
  rw [div_mul_div_cancel₀ (positive_margin M _ x).ne']

theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

-- Sum out v either by dropping it from the conditioning of Y or
-- by factoring out its conditional given the rest of A.
theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {t} {v} A ∨ DSep G {y} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) x = score M.joint t y A x := by
  have hvt : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  unfold score
  rw [sum_off_insert ha]
  refine sum_congr rfl fun z _ => ?_
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) w = cond M.joint {v} A w := by
      rw [union_comm]
      exact globalMarkov hG M hd.symm w
    simp only [chain M A {t} v, he, const_cond M.joint ha hvt]
    rw [← tot M {y} A hyv ha z, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v A) w = cond M.joint {y} A w :=
      globalMarkov hG M hd w
    simp only [he, const_cond M.joint hyv ha, ← sum_mul]
    rw [sum_cond_added _ _ _ ha hvt]

variable {R : Fin 3 → Finset (Fin n)}

theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ y ∉ R 2 := by
  have hh (i j : Fin 3) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)

theorem removed (hr : Binding R t y) (i : Fin 1) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 3) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G {t} {v} (R 2 \ {v}) ∨ DSep G {y} {v} (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3]

theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (v : Fin n) (hv : v ∈ R 2) (hd : (D 0).HoldsSets G (isolateRole R 0 v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R 0 v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr 0 v)]
  obtain ⟨_,hta,hya⟩ := apart hr
  change score _ _ _ _ _ = score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) _
  rw [Function.update_self]
  have hh := delA hG M (by simp : v ∉ R 2 \ {v})
    (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) ((dropA_iff G hr v).mp hd) x
  rwa [← erase_eq, insert_erase hv, erase_eq] at hh

def Reduced (G : Graph (Fin n)) (t y : Fin n) (A : Finset (Fin n)) : Prop :=
  ∀ v ∈ A, ¬ DSep G {t} {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (A \ {v})

end Sets

-- Noisy binary copying in a subgraph, with one-point spaces on U.
theorem enough_mass (n : ℕ) :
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

structure CopyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n) (U : Finset (Fin n)) where
  card : Fin n → ℕ
  model : Model G (fun i => Fin (card i))
  x : Fin 2 → ∀ i, Fin (card i)
  oneCard : ∀ i ∈ U, card i = 1
  different : ∀ i ∉ U, Reach G s i → x 0 i ≠ x 1 i
  rootMass : ∀ b, (15 / 16 : ℝ) < model.doJoint {s} (x b) (x b)
  obsMass : ∀ b, (15 / 32 : ℝ) < model.joint (x b)

theorem copyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n)
    (U : Finset (Fin n)) (hs : s ∉ U) (hU : ∀ i j, i ∈ U → i ∉ G j) :
    Nonempty (CopyWitness G s U) := by
  classical
  let R (i : Fin n) : Prop := i ∉ U ∧ Reach G s i
  have hsR : R s := ⟨hs, .refl⟩
  have step (i : Fin n) (hi : R i) (his : i ≠ s) :
      ∃ p, R p ∧ p ∈ G i := by
    rcases hi.2.cases_tail with h | ⟨p, hp, he⟩
    · exact (his h).elim
    · exact ⟨p, ⟨fun hpU => hU p i hpU he, hp⟩, he⟩
  let card (i : Fin n) := if R i then 2 else 1
  have hc (i : Fin n) : 0 < card i := by
    dsimp [card]
    split_ifs <;> decide
  let x (b : Fin 2) (i : Fin n) : Fin (card i) :=
    if h : R i then ⟨b.val, by rw [show card i = 2 by simp [card, h]]; exact b.isLt⟩ else ⟨0, hc i⟩
  let prediction (i : Fin n) (z : ∀ j, Fin (card j)) : Fin (card i) :=
    if hi : R i ∧ i ≠ s then
      ⟨(z (step i hi.1 hi.2).choose).val, by
        have hp := (step i hi.1 hi.2).choose_spec.1
        simpa [card, hp, hi.1] using (z (step i hi.1 hi.2).choose).isLt⟩
    else ⟨0, hc i⟩
  obtain ⟨q, hq, hq1, hlarge⟩ := enough_mass n
  let f (i : Fin n) (z : ∀ j, Fin (card j)) (v : Fin (card i)) : ℝ :=
    if i = s then 1 / (card i : ℝ)
    else (if v = prediction i z then q else 0) + (1 - q) / (card i : ℝ)
  let M : Model G (fun i => Fin (card i)) := {
    cpt := f
    local_ := by
      intro i z w e
      have hpred : prediction i z = prediction i w := by
        by_cases hi : R i ∧ i ≠ s
        · simp only [prediction, dite_eq_left hi, Fin.mk.injEq]
          exact congrArg Fin.val (e _ (step i hi.1 hi.2).choose_spec.2)
        · simp only [prediction, dite_eq_right hi]
      funext v
      simp [f, hpred]
    pos := by
      intro i z v
      have hp : 0 < (1 - q) / (card i : ℝ) :=
        div_pos (sub_pos.mpr hq1) (Nat.cast_pos.mpr (hc i))
      dsimp [f]
      split_ifs <;> try linarith
      exact one_div_pos.mpr (Nat.cast_pos.mpr (hc i))
    norm := by
      intro i z
      have hc' : (card i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hc i).ne'
      by_cases hi : i = s
      · subst i
        simp [f, hc']
      · simp [f, hi, Finset.sum_add_distrib]
        rw [mul_comm (card i : ℝ), div_mul_cancel₀ _ hc']
        ring
  }
  have hpred (b : Fin 2) (i : Fin n) (his : i ≠ s) : prediction i (x b) = x b i := by
    by_cases hi : R i
    · have hp := (step i hi his).choose_spec.1
      apply Fin.ext
      simp [prediction, x, hi, his, hp]
    · apply Fin.ext
      simp [prediction, x, hi]
  have hroot (b : Fin 2) : (15 / 16 : ℝ) < M.doJoint {s} (x b) (x b) := by
    have hl : q ^ (univ \ {s} : Finset (Fin n)).card ≤
        M.doJoint {s} (x b) (x b) := by
      unfold Model.doJoint
      rw [ite_eq_left (fun _ _ => rfl), ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => hq.le) (fun i hi => ?_)
      have his : i ≠ s := by simpa using hi
      change q ≤ f i (x b) (x b i)
      rw [show f i (x b) (x b i) = q + (1 - q) / (card i : ℝ) by simp [f, his, hpred b i his]]
      exact le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr hq1.le) (Nat.cast_nonneg _))
    exact (hlarge _ (by simpa using Finset.card_le_univ (univ \ {s} : Finset (Fin n)))).trans_le hl
  have hobs (b : Fin 2) : (15 / 32 : ℝ) < M.joint (x b) := by
    have hcard : card s = 2 := ite_eq_left hsR
    have hcpt : M.cpt s (x b) (x b s) ≥ 1 / 2 := by
      change (1 / 2 : ℝ) ≤ f s (x b) (x b s)
      norm_num [f, hcard]
    have hprod : M.joint (x b) = M.cpt s (x b) (x b s) * M.doJoint {s} (x b) (x b) := by
      unfold Model.joint Model.doJoint
      rw [ite_eq_left (fun _ _ => rfl), ← Finset.erase_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ s)).symm
    rw [hprod]
    calc (15 / 32 : ℝ) < (1 / 2) * M.doJoint {s} (x b) (x b) := by linarith [hroot b]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcpt (M.doJoint_nonneg _ _ _)
  refine ⟨⟨card, M, x, ?_, ?_, hroot, hobs⟩⟩
  · intro i hi
    exact ite_eq_right (fun h : R i => h.1 hi)
  · intro i hi hp e
    have he := congrArg Fin.val e
    simp [x, show R i from ⟨hi, hp⟩] at he

theorem marginal_lt_of_outside {n : ℕ} {card : Fin n → ℕ}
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

theorem cond_large_of_two_points {n : ℕ} {card : Fin n → ℕ}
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

def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A : Finset (Fin n)} {R : Fin 3 → Finset (Fin n)}

theorem score_trivial_A (hG : Acyclic G) (hr : Binding R t y)
    (hA : ∀ i ∈ R 2, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = marg M.joint {y} x := by
  have same (i : Fin n) (hi : i ∈ R 2) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have he (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ R 2) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, or_imp, forall_and]
    exact and_iff_left fun i hi => same i hi _ _
  have hz (w : ∀ i, Fin (card i)) : marg M.joint (R 2) w = 1 := by
    simpa [marg_empty, ← M.doJoint_empty w, M.sum_doJoint hG] using he ∅ w
  have off_eq : off (R 2) x = {x} := by
    ext z
    simp only [off,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ R 2
      · exact same i hi _ _
      exact h i hi
    · rintro rfl i _
      rfl
  rw [eval_score hr, score, off_eq, sum_singleton, cond, union_comm, he,
    div_self (positive_margin M _ _).ne', one_mul, cond, he, hz, div_one]

theorem no_directed_path_avoiding_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  obtain ⟨hty,hta,hya⟩ := apart hr
  let A := R 2
  let H := under G A
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, h⟩ := hG
    exact ⟨rank, fun i j hj => h i j (hsub i hj)⟩
  obtain ⟨W⟩ := copyWitness H t A hta
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let card := W.card
  let M := W.model
  let x := W.x
  have hm (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  let z := Function.update (x 0) y (x 1 y)
  have hzy : z y = x 1 y := Function.update_self y (x 1 y) (x 0)
  have hzt : z t = x 0 t := Function.update_of_ne hty (x 1 y) (x 0)
  have hdiff : x 0 y ≠ x 1 y :=
    W.different y hya ((mem_ancestors_singleton_iff _ _ _).mp hpath)
  have hleft : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (hm 1).trans_le
    exact Finset.single_le_sum (f := M.doJoint {t} (x 1))
      (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have hright : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using hzt)]
    convert marginal_lt_of_outside (M.doJoint {t} (x 0)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} z (x 0) (by simpa [hzy] using hdiff) (hm 0) using 1
    norm_num
  have hvalid0 := ((hv card).anti hsub) M z
  have hvalid1 := ((hv card).anti hsub) M (x 1)
  rw [score_trivial_A hH hr W.oneCard] at hvalid0 hvalid1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1

  linarith

-- After cutting the arrows out of t, no single source may feed all
-- three of t, y and a member of A.
theorem no_common_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (s : Fin n) :
    let H := under G {t}
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (R 2) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  obtain ⟨hty,_,_⟩ := apart hr
  let A := R 2
  let H := under G {t}
  obtain ⟨a, haA, hpa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ha
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have htH (j : Fin n) : t ∉ H j := fun h => (mem_sdiff.mp h).2 (by simp)
  obtain ⟨W⟩ := copyWitness H s ∅ (notMem_empty _) (by simp)
  let card := W.card
  let M := W.model
  let x := W.x
  have hdt : x 0 t ≠ x 1 t :=
    W.different t (notMem_empty _) ((mem_ancestors_singleton_iff _ _ _).mp ht)
  have hda : x 0 a ≠ x 1 a :=
    W.different a (notMem_empty _) hpa
  have hdy : x 0 y ≠ x 1 y :=
    W.different y (notMem_empty _) ((mem_ancestors_singleton_iff _ _ _).mp hy)
  have hf (w : ∀ i, Fin (card i)) : 0 ≤ M.joint w :=
    Finset.prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0), M.sum_doJoint hH]
  have hA : (3 / 4 : ℝ) < cond M.joint A {t} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have hY : (3 / 4 : ℝ) < cond M.joint {y} A (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a haA))
  have hformula : (9 / 16 : ℝ) < (F.bindSets R).eval M.joint (x 1) := by
    rw [eval_score hr, score]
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
    apply (W.obsMass 0).trans_le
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
  have hvalid := ((hv card).anti hsub) M (x 1)
  change _ = M.effect t y (x 1) at hvalid
  linarith

-- High-weight entries have weight 1 and other entries have weight e.
-- The two assignments give at least eL mass to (A,t) and (A,y).
-- Every assignment contributing to either denominator or to the
-- interventional outcome needs a low-weight entry. Thus validity
-- would imply (eL)^2 ≤ (Ne)^3.
abbrev State (n : ℕ) := Fin n → Fin 3

theorem rare_obstruction (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 3 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₁ w₂ : State n)
    (hA : ∀ i ∈ R 2, w₂ i = w₁ i)
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ R 2, x i = w₁ i) → (∀ i, good i x (x i)) → False)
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
  obtain ⟨hty,_,hya⟩ := apart hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ R 2) := hz i (ne_of_mem_of_not_mem h hya)
  have zT (i) (h : i ∈ ({t} : Finset (Fin n))) : z i = w₁ i := by
    obtain rfl := mem_singleton.mp h
    exact ht
  have u₁ : marg M.joint {t} z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (fun i hi => (hw i hi).trans (zT _ hi)) (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (R 2) z ≤ N * e :=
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
  have l₁ : e * L ≤ marg M.joint (R 2 ∪ {t}) z := by
    apply (lower w₁ p h₁).trans
    apply lm
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (fun h => (zT i h).symm)
  have l₂ : e * L ≤ marg M.joint ({y} ∪ R 2) z := by
    apply (lower w₂ q h₂).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain rfl := mem_singleton.mp h
      exact hy.symm
    · exact (hA i h).trans (zA i h).symm
  have hval := hv (fun _ => 3) M z
  rw [eval_score hr,score] at hval
  have one : cond M.joint (R 2) {t} z * cond M.joint {y} (R 2) z ≤ N * e := by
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

theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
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

theorem reach_cut_last {Z : Finset (Fin n)} {u v : Fin n}
    (p : Reach G u v) : Reach (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,hui⟩)

def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

theorem out_bridge (hr : Binding R t y) (ht : t ∈ ancestors G (R 2))
    (hf : ¬ DSep G {y} {t} (R 2)) :
    ∃ u, u ∉ R 2 ∧ Reach (under G (R 2)) u y ∧
      ∀ P, P t → ClosedOn G (R 2) P → P u := by
  classical
  let A := R 2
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
    exact hy _ (apart hr).2.2 .refl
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

theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- Conditioning on A forces a choice of 2 versus a different value to
-- agree across each ancestral family outside A. ClosedOn records this
-- propagation, including propagation between parents of a collider in A.
theorem no_color_bridge (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p u : Fin n} (hp : p ∈ ancestors (under G (R 2)) {t})
    (hs : p ∈ ancestors G (R 2))
    (huy : Reach (under G (R 2)) u y)
    (hu : ∀ P, P p → ClosedOn G (R 2) P → P u) : False := by
  classical
  obtain ⟨_,htA,hyA⟩ := apart hr
  let A := R 2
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
theorem sink_contact {a v : Fin n} (ha : a ∈ A) (hv : v ∉ A)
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

-- If a remaining variable is not an ancestor of either endpoint,
-- a maximal such variable is a sink in both relevant ancestral graphs.
-- Its contacts with t and y then give a forbidden moral connection.
theorem reduced_ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2)) :
    ∀ i ∈ R 2, Reach G i t ∨ Reach G i y := by
  classical
  obtain ⟨r,le⟩ := hG
  obtain ⟨_,hta,hya⟩ := apart hr
  let K := (R 2).filter fun i => ¬ (Reach G i t ∨ Reach G i y)
  intro i hi
  by_contra hn
  obtain ⟨a,hk,hm⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp hk
  have sink (v) (he : v = t ∨ v = y) : ∀ c ∈ ancestors G (insert v (R 2)), a ∉ G c := by
    intro c hc e
    obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have q : Reach G a z := p.head e
    rcases mem_insert.mp hz with rfl|hz
    · apply ha'
      rcases he with rfl|rfl
      · exact Or.inl q
      · exact Or.inr q
    apply (not_lt_of_ge (hm z _)) ((le c a e).trans_le (reach_rank le p))
    exact mem_filter.mpr ⟨hz, fun h => ha' (h.imp (fun g => q.trans g) (fun g => q.trans g))⟩
  obtain ⟨ht,hy⟩ := red _ ha
  obtain ⟨p,_,ph,pt,pc⟩ := sink_contact ha hta (sink t (Or.inl rfl)) ht
  obtain ⟨u,_,_,uy,uc⟩ := sink_contact ha hya (sink y (Or.inr rfl)) hy
  apply no_color_bridge hr hv ((mem_ancestors_singleton_iff _ _ _).mpr pt) ph uy
  intro P hp hc
  apply uc P hc
  intro k hk ka
  by_contra hn
  apply pc (fun j => ¬ P j) (fun c h i hi ni j hj nj => not_congr (hc c h i hi ni j hj nj)) _ hp
  exact fun j hj ja hh => hn ((hc a (seed_mem_ancestors _ _ ha) j
    (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)

end Obstacles

section GraphConclusion

variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 3 → Finset (Fin n)} {A Z : Finset (Fin n)}

-- Color the ancestors of t. For separation it suffices that each
-- remaining ancestral family has only uncolored parents.
theorem sep_by_ancestors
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
theorem marginal_sep (h : ∀ i, Reach G i t → i ∉ ancestors G A) :
    DSep G {t} A ∅ := by
  apply sep_by_ancestors
  · exact fun i hi p => h i p (seed_mem_ancestors _ _ hi)
  rw [union_empty]
  exact fun c hc _ i hi p => h i p (ancestors_parent_closed _ _ hc hi)

theorem no_directed_bar_sep (h : ¬ Reach G t y) :
    DSep (bar G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i hit hiy
  have eq : i = t := by
    rcases hit.cases_tail with he | ⟨j,_,e⟩
    · exact he.symm
    · simp [bar] at e
  subst i
  have sub : (bar G {t}).Sub G := by
    intro u v hv
    by_cases e : u = t
    · simp [bar,e] at hv
    · simpa [bar,e] using hv
  exact h (reach_mono sub ((mem_ancestors_singleton_iff _ _ _).mp hiy))

theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

-- When t reaches A, any common source of t and y in G[under t]
-- either also reaches A there, or reaches both endpoints avoiding A.
-- In the latter case the source itself joins the two paths inside An(A).
theorem under_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G (R 2)) : DSep (under G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i it' iy
  have no : i ∉ ancestors (under G {t}) (R 2) :=
    fun ia => no_common_source hG hr hv i
      ⟨(mem_ancestors_singleton_iff _ _ _).mpr it',ia,iy⟩
  have ia : i ∈ ancestors G (R 2) := by
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
    exact (mem_ancestors_iff_reaches _ _ _).mpr
      ⟨a,ha,(reach_mono (sub_under _ _) it').trans p⟩
  have avoid {v : Fin n} (p : Reach (under G {t}) i v) :
      Reach (under G (R 2)) i v := by
    have path := (reach_cut_last (Z := R 2) p).resolve_right no
    refine reach_mono ?_ path
    intro c j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).1,(mem_sdiff.mp hj).2⟩
  exact no_color_bridge hr hv ((mem_ancestors_singleton_iff _ _ _).mpr (avoid it')) ia
    (avoid ((mem_ancestors_singleton_iff _ _ _).mp iy)) (fun _ h _ => h)

theorem reach_under_of_rank {n : ℕ} {G : Graph (Fin n)}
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

-- If t reaches no member of A, it cannot reach y either. In this
-- case the common-source obstruction applies in the original graph.
theorem upstream_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2))
    (ht : t ∉ ancestors G (R 2)) :
    DSep (bar G {t}) {t} {y} ∅ ∧ DSep G {t} (R 2) ∅ := by
  have ty : ¬ Reach G t y := by
    intro p
    exact no_directed_path_avoiding_A hG hr hv
      ((mem_ancestors_singleton_iff _ _ _).mpr ((reach_cut_last p).resolve_right ht))
  have no (i) (it' : Reach G i t) (ia : i ∈ ancestors G (R 2)) (iy : Reach G i y) :
      False := by
    obtain ⟨rank,le⟩ := hG
    apply no_common_source ⟨rank,le⟩ hr hv i
    refine ⟨(mem_ancestors_singleton_iff _ _ _).mpr ?_,?_,
      (mem_ancestors_singleton_iff _ _ _).mpr ?_⟩
    · exact reach_under_of_rank le _ it' (fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
    · obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
      refine (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,reach_under_of_no_through _ p ?_⟩
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,q⟩)
    · apply reach_under_of_no_through _ iy
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ty q
  -- Every ancestor of A that cannot reach y must reach t. None of
  -- its parents can reach y, so a member of A outside An(y) could
  -- have been removed by the outcome clause of D.
  have ancestry := reduced_ancestry hG hr hv red
  have toY (a) (ha : a ∈ R 2) : Reach G a y := by
    by_contra hn
    apply (red a ha).2
    apply sep_by_ancestors
    · simpa using hn
    rw [← insert_eq, ← erase_eq, insert_erase ha]
    intro c hc cy i hi iy
    obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases ancestry b hb with q|q
    · exact no i ((p.trans q).head hi) (ancestors_parent_closed G _ hc hi) iy
    · exact cy (p.trans q)
  refine ⟨no_directed_bar_sep ty, marginal_sep ?_⟩
  intro i it' ia
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
  exact no i it' ia (p.trans (toY a ha))

end GraphConclusion
end Small
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

theorem respTransfer (hg : Acyclic G) (ty : t ≠ y) (tk : t ≠ k)
    (hk : k ∉ B) (nb : t ∉ ancestors G (insert k B))
    (d : DSep (under G {t}) {y} {k} B) : DSep (bar G {t}) {k} {y} B := by
  let J := bar G {t}
  have sub : J.Sub G := barSub _ _
  have ac := acyclic_subgraph hg sub
  have tb : t ∉ B := fun h => nb (ancSelf _ _ (mem_insert_of_mem h))
  have no : t ∉ ancestors J ({k} ∪ B) := by
    intro e
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp e
    rw [singleton_union] at hv
    exact nb (anc_iff_reaches.mpr ⟨v,hv,reaches_sub sub p⟩)
  have det : Detached (under J {t}) t :=
    ⟨by simp [J,under,bar],by simp [under]⟩
  have sep : DSep J {k} {t} B :=
    (uncutTreatment ac no (sepDetached det tk.symm hk tb).symm).symm
  have sub' : (under J {t}).Sub (under G {t}) :=
    fun i _ h => mem_sdiff.mpr ⟨sub i (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have bb : DSep (under J {t}) {k} {y} B := by
    apply byCond (acyclic_subgraph ac (underSub _ _))
    intro M
    exact markov (acyclic_subgraph hg (underSub _ _)) (M.lift sub') d.symm _
  have e : DSep J {k} {y} (insert t B) :=
    uncutCond (mem_insert_self _ _) (addCond (acyclic_subgraph ac (underSub _ _))
      bb (.inl (sepDetached det tk.symm hk tb)))
  apply byCond ac
  intro M
  have q (z : X n) : cond M.joint {k} (insert t (insert y B)) z = cond M.joint {k} B z := by
    rw [insert_comm,← singleton_union,markov ac M e,← singleton_union,markov ac M sep]
  have ne : t ∉ insert y B := by simp [ty,tb]
  rw [cond_total M.joint ne tk.symm _ (fun _ => pos M _ _)]
  simp only [q,condEq M.joint (show t ∉ ({k} : Finset _) ∪ B by simp [tk,tb]),← sum_mul,
    sum_cond_one M.joint ne _ (pos M _ _),one_mul]

def Short (G : Graph (Fin n)) (t y : Fin n) (B : Finset (Fin n)) :=
  ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) x,
    Small.score M.joint t y B x = M.effect t y x

theorem shortDrop (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ B) (hy : y ∉ B)
    (hv : Short G t y B) (ns : t ∉ ancestors G B) (ne : B.Nonempty) :
    ∃ v ∈ B, DSep G {t} {v} (B \ {v}) ∨ DSep G {y} {v} (B \ {v}) := by
  by_contra h
  let Q : Fin 3 → Finset (Fin n) := ![{t},{y},B]
  have hr : Binding Q t y := by
    refine ⟨rfl,rfl,?_⟩
    intro i j hij
    have a : i = 0 ∨ i = 1 ∨ i = 2 := (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) _
    have b : j = 0 ∨ j = 1 ∨ j = 2 := (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) _
    rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;>
      simp [Q,ht,hy,ty,Ne.symm ty] at *
  have ok : SetFormula.ValidAll G (Small.F.bindSets Q) t y := by
    intro card M x
    rw [Small.eval_score hr]
    exact hv card M x
  have red : Small.Reduced G t y (Q 2) :=
    fun i hi => not_or.mp (fun d => h ⟨i,hi,d⟩)
  have ds : DSep G {t} B ∅ := (Small.upstream_sep hg hr ok red ns).2
  obtain ⟨v,hv⟩ := ne
  exact h ⟨v,hv,.inl (by simpa only [union_empty,erase_eq] using sepMove ds hv)⟩

theorem collapse (hg : Acyclic G) {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i)))
    (hy : y ∉ A) (ta : t ∉ A) (ab : Disjoint A B)
    (h : DSep G {t} {y} (A ∪ B)) (x : ∀ i, Fin (card i)) :
    score M.joint t y A B x = Small.score M.joint t y B x := by
  rw [score,union_comm A B,splitSum ab.symm,union_comm B A,Small.score]
  refine sum_congr rfl fun z _ => ?_
  have p (w) (hw : w ∈ off A z) : cond M.joint B {t} w = cond M.joint B {t} z := by
    apply cond_congr
    intro i hi
    simp only [off,mem_filter] at hw
    exact hw.2 i (disjoint_right.mp (show Disjoint A (B ∪ {t}) by simp [ab,ta]) hi)
  have e : ∑ w ∈ off A z, cond M.joint (A ∪ {y}) B w = cond M.joint {y} B z := by
    have q (w) (hw : w ∈ off A z) : cond M.joint (A ∪ {y}) B w =
        marg M.joint (A ∪ ({y} ∪ B)) w / marg M.joint B z := by
      have b : marg M.joint B w = marg M.joint B z :=
        by simp only [off,mem_filter] at hw; exact marg_congr _ _ fun i hi => hw.2 _ (disjoint_right.mp ab hi)
      rw [cond,union_assoc,b]
    rw [sum_congr rfl q,← sum_div,sumMargSet _ (show Disjoint A ({y} ∪ B) by simp [hy,ab]),cond]
  rw [← e,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [p _ hw,← singleton_union,markov hg M h.symm,mul_left_comm,
    union_comm A {y},condChain]

theorem emptyScore (M : Net G) (ht : t ∉ B) (hy : y ∉ B) (x : X n) :
    score M.joint t y ∅ B x = cond M.joint {y} {t} x := by
  simp only [score,empty_union,show ∀ z, cond M.joint ∅ B z = 1 from
    fun z => by rw [cond,empty_union,div_self (massPos M _ _)],one_mul]
  have e (z) (hz : z ∈ off B x) : cond M.joint B {t} z * cond M.joint {y} (insert t B) z =
      marg M.joint (B ∪ ({y} ∪ {t})) z / marg M.joint {t} x := by
    have q : marg M.joint {t} z = marg M.joint {t} x := marg_congr _ _ (by simpa using memOff.mp hz t ht)
    rw [← singleton_union,union_comm {t} B,← condChain M,cond,q]
    rw [union_comm {y} B,union_assoc]
  rw [sum_congr rfl e,← sum_div,sumMargSet _ (by simp [ht,hy]),cond]

end
end Aux
namespace Aux
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {A U V L : Finset (Fin n)} {a : Fin n}

theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have hs : ∀ i : Fin 4, (![[0], [1], [2], [3]] : Fin 4 → List (Fin 4)) i = [i] :=
    by decide
  funext i
  simp only [regroup, hs, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty]


theorem dropB1 (hg : Acyclic G) (hr : Binding R t y) (ea : R 2 = ∅)
    (nb : t ∉ ancestors G (R 3)) (v : Fin n) (hv : v ∈ R 3)
    (d : DSep (under G {t}) {t} {v} (R 3 \ {v}) ∨ DSep (under G {t}) {y} {v} (R 3 \ {v})) :
    (D_1 1).HoldsSets G (isolateRole R 1 v) := by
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
  simp [D_1,h1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4,ea]
  rcases d with d|d
  · exact .inl ⟨(sepEmpty _ _ _).symm,(sepEmpty _ _ _).symm,d.symm⟩
  obtain ⟨ty,_,tb,_⟩ := apart hr
  exact .inr ⟨respTransfer hg ty (ne_of_mem_of_not_mem hv tb).symm (by simp)
    (by rw [← erase_eq,insert_erase hv]; exact nb) d,.inl (sepEmpty _ _ _).symm⟩

theorem dropA1 (hr : Binding R t y) (ns : t ∉ ancestors G (R 2 ∪ R 3))
    (v : Fin n) (hv : v ∈ R 2) : (D_1 0).HoldsSets G (isolateRole R 0 v) := by
  have h0 : isolateRole R 0 v 0 = {t} := (removed hr 0 v).treatment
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
  simp [D_1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]
  exact .inl ⟨narrow ns (Subset.trans sdiff_subset subset_union_left),
    narrow ns subset_union_right,narrow ns (singleton_subset_iff.mpr (mem_union_left _ hv))⟩

theorem finishStep (hg : Acyclic G) (hr : Binding R t y) (ns : t ∉ ancestors G (R 2 ∪ R 3))
    (sh : Short (under G {t}) t y (R 3)) : Crit.Pruned C_1 D_1 G R := by
  have ac := acyclic_subgraph hg (underSub G {t})
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases ne : (R 2).Nonempty
    · obtain ⟨v,hv⟩ := ne
      apply Crit.Pruned.step R 0 v hv (dropA1 hr ns v hv)
      refine ih _ ((size_remove 0 v hv).trans_eq hm) (removed hr 0 v) ?_ ?_ rfl
      · apply narrow ns
        change Function.update R 2 (R 2 \ {v}) 2 ∪ Function.update R 2 (R 2 \ {v}) 3 ⊆ _
        rw [Function.update_self,Function.update_of_ne (by decide)]
        exact union_subset_union sdiff_subset Subset.rfl
      change Short _ _ _ (Function.update R 2 (R 2 \ {v}) 3)
      rwa [Function.update_of_ne (by decide)]
    have ea := not_nonempty_iff_eq_empty.mp ne
    by_cases e : (R 3).Nonempty
    · obtain ⟨ty,_,tb,_,yb,_⟩ := apart hr
      have nb := narrow ns (show R 3 ⊆ R 2 ∪ R 3 from subset_union_right)
      have nu : t ∉ ancestors (under G {t}) (R 3) := by
        intro h
        obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp h
        exact nb (anc_iff_reaches.mpr ⟨w,hw,reaches_sub (underSub _ _) p⟩)
      obtain ⟨v,hv,d⟩ := shortDrop ac ty tb yb sh nu e
      apply Crit.Pruned.step R 1 v hv (dropB1 hg hr ea nb v hv d)
      refine ih _ ((size_remove 1 v hv).trans_eq hm) (removed hr 1 v) ?_ ?_ rfl
      · apply narrow ns
        change Function.update R 3 (R 3 \ {v}) 2 ∪ Function.update R 3 (R 3 \ {v}) 3 ⊆ _
        rw [Function.update_self,Function.update_of_ne (by decide)]
        exact union_subset_union Subset.rfl sdiff_subset
      change Short _ _ _ (Function.update R 3 (R 3 \ {v}) 3)
      rw [Function.update_self]
      intro card M x
      have p := Small.delA ac M (by simp : v ∉ R 3 \ {v})
        (ne_of_mem_of_not_mem hv tb) (ne_of_mem_of_not_mem hv yb) d x
      rw [← erase_eq,insert_erase hv,erase_eq] at p
      exact p.symm.trans (sh card M x)
    apply Crit.Pruned.base
    simp [C_1,Crit.HoldsSets,ea,not_nonempty_iff_eq_empty.mp e]

end
end Aux

open Aux in
theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  refine reduce_necessary hg ?_ hr hv
  intro Q hq vq red
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hq
  have valid : ValidS G t y (Q 2) (Q 3) := by
    intro m M x
    rw [← eval_score hq]
    exact vq _ M x
  unfold H
  apply GraphCond.Pruned.base
  by_cases ne : (Q 2).Nonempty
  · right
    have ht : t ∉ Q 2 ∪ Q 3 := by simp [ta,tb]
    have hy : y ∉ insert t (Q 2 ∪ Q 3) := by simp [Ne.symm ty,ya,yb]
    obtain ⟨live,flex⟩ := initial ab tb ta red
    have nb := noB hg ab ta tb hy valid live ne flex
    have ns := noS hg (valid 2) nb ab ht hy live
    have ws := W hg (valid 2) ns ab ht hy live ne
    unfold GraphCond.viaWhole
    refine ⟨by simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hq.treatment,hq.outcome] using ws,?_⟩
    rw [regroup_id]
    apply finishStep hg hq ns
    intro card M x
    rw [← collapse (acyclic_subgraph hg (underSub _ _)) M ya ta ab ws,← eval_score hq]
    exact vq _ (M.lift (underSub G {t})) x
  left
  have ea := not_nonempty_iff_eq_empty.mp ne
  rw [ea] at valid
  have no := noObsBias hg ty.symm (fun M x => (emptyScore M tb yb x).symm.trans (valid 2 M x))
  change C.HoldsSets G Q
  simp only [C,Crit.HoldsSets]
  left
  simpa [Mut.graphSets,roleUnion,hq.treatment,hq.outcome,ea] using
    And.intro no.symm (sepEmpty G {t} (Q 3)).symm

end IdTheory.Discovered.Shape02

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape02.F IdTheory.Discovered.Shape02.H :=
  IdTheory.Discovered.Shape02.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape02.F IdTheory.Discovered.Shape02.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape02.necessary

#print axioms IdTheory.Discovered.Shape02.necessary
