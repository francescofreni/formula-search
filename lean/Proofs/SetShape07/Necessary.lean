import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape07

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) P(y | a, b)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.prob 1 {2, 3}))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]
/-!
## Necessity for Shape 07

Write S for A ∪ B. We use the removal induction and four-state
witnesses of SetShape06, and the sink argument of SetShape14.

* Removing a variable allowed by D preserves the sum. It suffices to
  prove C when no variable can be removed.
* A single summand bounds the effect from below. The witnesses use
  three assignments to keep that summand large while making every
  assignment contributing to the effect unlikely.
* In a reduced binding, these tests force S into the ancestors of
  t, y and B. They also exclude connections from the treatment
  component to A. When t causes y, conditioning on S separates them,
  and a last descendant of t in B would be removable.

This yields the first or the third alternative of C after pruning.
-/

set_option maxHeartbeats 500000
open SetTools

private theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reaches G i j := by
  rw [anc_iff_reaches]
  simp

private theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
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
    cond P A (insert t B) z * (cond P B ∅ z * cond P {y} (A ∪ B) z)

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

private def dropB (G : Graph (Fin n)) (t y v : Fin n) (A B : Finset (Fin n)) :=
  (DSep G A {v} B ∧ DSep G A {v} (insert t B)) ∨
  (DSep G A {v} (insert t B) ∧ DSep G {y} {v} (A ∪ B)) ∨
  (DSep G {t} {v} (A ∪ B) ∧ DSep G {t} {v} B) ∨
  (DSep G {t} {v} B ∧ DSep G {y} {v} (A ∪ B))

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {t} {v} (A ∪ B) ∨ DSep G {y} {v} (A ∪ B))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  have h := eliminatePair M (A := A) (D := insert t B) (Y := {y}) (E := A ∪ B)
    (c := v) (by simp [ha,hb,ht]) (by simp [ha,hb,hy])
  have e (a b : ℝ) : a * (cond M.joint B ∅ z * b) = cond M.joint B ∅ z * (a * b) :=
    mul_left_comm _ _ _
  simp only [const_cond M.joint hb (notMem_empty v),e,← mul_sum]
  refine congrArg (cond M.joint B ∅ z * ·) (h ?_ z)
  rcases hd with hd|hd
  · right; intro w; rw [union_insert]; exact markov hG M hd.symm w
  · left; intro w; exact markov hG M hd w

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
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
  by_cases e : DSep G {y} {v} (A ∪ B)
  · have d : DSep G {t} {v} B ∨ DSep G A {v} (insert t B) := by
      rcases hd with d|d|d|d
      · exact Or.inr d.2
      · exact Or.inr d.1
      · exact Or.inl d.2
      · exact Or.inl d.1
    have gy (w) : cond M.joint {y} (insert v (A ∪ B)) w = cond M.joint {y} (A ∪ B) w :=
      markov hG M e w
    simp only [gy,const_cond M.joint hyv hS,← mul_assoc,← sum_mul]
    have hh := eliminatePair M (A := B) (D := ∅) (Y := A) (E := insert t B)
      (c := v) (by simp [hb]) (by simp [ha,ht,hb])
    have sw (s u : Finset (Fin n)) (w) :
        cond M.joint A u w * cond M.joint s ∅ w = cond M.joint s ∅ w * cond M.joint A u w :=
      mul_comm _ _
    simp only [sw]
    refine congrArg (· * cond M.joint {y} (A ∪ B) z) (hh ?_ z)
    rcases d with d|d
    · right; intro w; rw [union_empty]; exact (markov hG M d.symm w).symm
    · left; intro w; simpa only [singleton_union] using markov hG M d w
  have aux (w) : cond M.joint A (insert v (insert t B)) w * cond M.joint {v} B w =
      cond M.joint A (insert t B) w * cond M.joint {v} (A ∪ B) w := by
    rcases hd with ⟨h,k⟩|⟨_,k⟩|⟨h,k⟩|⟨_,k⟩
    · rw [markov hG M h.symm w]; rw [← singleton_union v (insert t B),markov hG M k w]
    · exact (e k).elim
    · have eq := condChain M {v} A (insert t B) w
      rw [union_comm A {v},singleton_union,singleton_union,chain M A,union_insert,
        show cond M.joint {v} (insert t B) w = _ from markov hG M k.symm w,
        show cond M.joint {v} (insert t (A ∪ B)) w = _ from markov hG M h.symm w] at eq
      rw [mul_comm, eq.symm, mul_comm]
    · exact (e k).elim
  rw [← tot M {y} (A ∪ B) hyv hS z, mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [chain M B, union_empty, const_cond _ hb (notMem_empty v)]
  have he := aux (Function.update z v u)
  rw [const_cond _ ha htB] at he
  rw [← mul_assoc _ _ (cond M.joint {y} _ _), ← mul_assoc, he]
  ring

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
    DSep G {t} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G {y} {v} ((R 2 \ {v}) ∪ R 3) := by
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
  simp [D,dropB,h1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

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
  (∀ v ∈ A, ¬ DSep G {t} {v} ((A \ {v}) ∪ B) ∧ ¬ DSep G {y} {v} ((A \ {v}) ∪ B)) ∧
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
      Reduced G t y (R 2) (R 3) → C.HoldsSets G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Crit.Pruned C D G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply Crit.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · apply Crit.Pruned.base
      refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩

private theorem criterion_iff (G : Graph (Fin n)) (hr : Binding R t y) :
    C.HoldsSets G R ↔
    (t ∉ ancestors G {y} ∧ DSep G {t} (R 2) (R 3)) ∨
    (t ∉ ancestors G {y} ∧ DSep G {y} (R 2) (R 3)) ∨
    (t ∈ ancestors G {y} ∧ t ∉ ancestors G (R 3) ∧
      DSep (under G {t}) {t} (R 2) (R 3) ∧ DSep G {t} {y} (R 2 ∪ R 3)) ∨
    (t ∈ ancestors G {y} ∧ t ∈ ancestors G (R 3) ∧ DSep (under G {t}) {t} (R 2) ∅ ∧
      DSep G {t} {y} (R 2) ∧ DSep G (R 3) (R 2 ∪ {y}) {t}) := by
  simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome]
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

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private abbrev State (n : ℕ) := Fin n → Fin 4

-- Use three assignments, one for each numerator. If a numerator
-- requires one unlikely table entry, so must its denominator.
private theorem rare_obstruction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₀ w₁ w₂ : State n)
    (hB : ∀ i ∈ R 3, w₀ i = w₁ i)
    (hA : ∀ i ∈ R 2 ∪ R 3, w₂ i = w₁ i)
    (h₀ : ∀ i, good i w₀ (w₀ i))
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : good p w₁ (w₁ p) ∨ ∀ x, (∀ i ∈ insert t (R 3), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : good q w₂ (w₂ q) ∨ ∀ x, (∀ i ∈ R 2 ∪ R 3, x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos hl hl) hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos hl hl) hl) (mul_pos (mul_pos hn hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 4) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 3)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 4 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 4) := {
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
  have low (i x) (h : good i x (x i)) : 1 / 4 ≤ M.cpt i x (x i) := by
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
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have lo₀ : L ≤ M.joint w₀ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₀ (h₀ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨hty,_,_,hya,hyb,_⟩ := apart hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ R 2) := hz i (ne_of_mem_of_not_mem h hya)
  have zB (i) (h : i ∈ R 3) := hz i (ne_of_mem_of_not_mem h hyb)
  have zT (i) (h : i ∈ insert t (R 3)) : z i = w₁ i := by
    rcases mem_insert.mp h with rfl | h
    · exact ht
    · exact zB _ h

  have zS (i) (h : i ∈ R 2 ∪ R 3) : z i = w₁ i :=
    (mem_union.mp h).elim (zA i) (zB i)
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

  have bound (U W : Finset (Fin n)) (w : State n) (k : Fin n)
      (hw : ∀ i ∈ U ∪ W, w i = z i) (hk : ∀ i, i ≠ k → good i w (w i))
      (hc : good k w (w k) ∨ ∀ x, (∀ i ∈ W, x i = z i) → (∀ i, good i x (x i)) → False) :
      L / N ≤ cond M.joint U W z := by
    rw [cond,div_le_div_iff₀ hn (positive_margin M _ _)]
    rcases hc with h|h
    · have low' : L ≤ M.joint w := by
        rw [show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
        refine prod_le_prod₀ (by intros; norm_num) fun i _ => low i w ?_
        by_cases e : i = k
        · exact e.symm ▸ h
        exact hk i e
      have hu : marg M.joint W z ≤ N := by
        rw [marg_eq_agree]
        calc
          _ ≤ ∑ _w ∈ agree W z, (1:ℝ) := sum_le_sum fun x _ =>
            prod_le_one₀ (fun i _ => (M.pos _ _ _).le) (fun i _ => hi i x)
          _ ≤ ∑ _w : State n, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; norm_num)
          _ = _ := by simp [N]
      exact mul_le_mul (low'.trans (lm _ _ hw)) hu (positive_margin _ _ _).le (positive_margin _ _ _).le
    have hu := up M.joint W z fun x hx => upper x univ fun g => h x hx (fun i => g i (mem_univ _))
    calc
      _ ≤ L * (N * e) := mul_le_mul_of_nonneg_left hu hl.le
      _ = (e * L) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lower w k hk).trans (lm _ _ hw)) hn.le
  have l₁ : L / N ≤ cond M.joint (R 2) (insert t (R 3)) z := by
    refine bound _ _ w₁ p ?_ h₁ (c₁.imp_right ?_)
    · intro i hi
      exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (fun h => (zT i h).symm)
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (zT _ hi)
  have l₂ : L / N ≤ cond M.joint {y} (R 2 ∪ R 3) z := by
    refine bound _ _ w₂ q ?_ h₂ (c₂.imp_right ?_)
    · intro i hi
      rcases mem_union.mp hi with h|h
      · obtain rfl := mem_singleton.mp h
        exact hy.symm
      exact (hA i h).trans (zS i h).symm
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (zS _ hi)
  have l₀ : L ≤ marg M.joint (R 3) z :=
    lo₀.trans (lm _ _ fun i hi => (hB i hi).trans (zB i hi).symm)
  have hval := hv (fun _ => 4) M z
  rw [eval_score hr,score] at hval
  have one : cond M.joint (R 2) (insert t (R 3)) z *
      (cond M.joint (R 3) ∅ z * cond M.joint {y} (R 2 ∪ R 3) z) ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
    exact single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (mul_nonneg (nn _ _ w) (nn _ _ w))) (by simp [off])
  have nm : marg M.joint ∅ z = 1 := by rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG]

  have normB : cond M.joint (R 3) ∅ z = marg M.joint (R 3) z := by rw [cond,union_empty,nm,div_one]
  rw [normB] at one
  have lower' := mul_le_mul l₁ (mul_le_mul l₀ l₂ (div_pos hl hn).le (positive_margin _ _ _).le)
    (mul_pos hl (div_pos hl hn)).le ((div_pos hl hn).le.trans l₁)
  have bad := lower'.trans one
  rw [← mul_div_assoc,div_mul_div_comm,div_le_iff₀ (mul_pos hn hn)] at bad
  linarith only [small,bad]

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

private theorem reach_cut_last {Z : Finset (Fin n)} {u v : Fin n}
    (p : Reaches G u v) : Reaches (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr (anc_iff_reaches.mpr ⟨i,hi,hui⟩)

private def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := anc_iff_reaches.mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- The treatment component in the ancestors of t and B, avoiding B.
private def Linked (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, P t → (∀ c ∈ ancestors G (insert t B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

private theorem link_step {c i j : Fin n} (hc : c ∈ ancestors G (insert t B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Linked G t B i) : Linked G t B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

private theorem link_self (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :
    Linked G t B t := fun _ ht _ => ht

-- Components of the moral graph on the ancestors of A and B, avoiding B.
-- We mark the components meeting A.
private def Active (G : Graph (Fin n)) (A B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, (∀ a ∈ A, P a) → (∀ c ∈ ancestors G (A ∪ B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

private theorem active_step {c i j : Fin n} (hc : c ∈ ancestors G (A ∪ B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Active G A B i) : Active G A B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

private theorem active_of_mem {i : Fin n} (hi : i ∈ A) : Active G A B i :=
  fun _ h _ => h _ hi

private theorem active_ancestor {i : Fin n} (hi : i ∈ ancestors (under G B) A)
    (ab : Disjoint A B) : Active G A B i := by
  have go : ∀ k ∈ ancestors (under G B) A,
      k ∈ ancestors G (A ∪ B) ∧ k ∉ B ∧ Active G A B k := by
    apply back_prop
    · exact fun _ h => ⟨ancSelf _ _ (mem_union_left _ h),
        disjoint_left.mp ab h,active_of_mem h⟩
    intro k hk j hj
    obtain ⟨e,nj⟩ := mem_sdiff.mp hj
    exact ⟨paClosed _ _ hk.1 e,nj,
      active_step hk.1 (mem_insert_self _ _) hk.2.1 (mem_insert_of_mem e) nj hk.2.2⟩
  exact (go _ hi).2.2

-- A two-assignment test. Matching the treatment and B forces the
-- second assignment throughout the treatment component. Matching A
-- and B forces it throughout every marked component.
private theorem no_linked_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (hl : Linked G t (R 3) u)
    (ha : Active G (R 2) (R 3) u) (hu : u ∉ R 3)
    (hy : u ∈ ancestors (under G (insert t (R 3))) {y}) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let B := R 3
  let w₀ : State n := fun i => if i ∈ B then 1 else 0
  let w₁ : State n := fun _ => 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = w₀ i ∧ ∀ j ∈ G i, x j = w₀ j) ∨
      (i ≠ u ∧ v = 1 ∧ ∀ j ∈ G i, x j = 1)
  have is1 (x : State n) (i : Fin n) (hi : i ∉ B) (he : x i = 1)
      (hg : good i x (x i)) : i ≠ u ∧ ∀ j ∈ G i, x j = 1 := by
    simpa [good,w₀,hi,he] using hg
  apply rare_obstruction hG hr hv good _ (fun _ _ => Or.inl rfl) w₀ w₁ w₁
    (fun _ h => ite_eq_left h) (fun _ _ => rfl)
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) u u
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · right; intro x h hx
    have nd : ∀ i ∈ ancestors G (insert t B), x i ≠ 3 := by
      apply back_prop
      · intro i hi
        rw [h i hi]
        exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hx i with hd|h0|h1
      · exact (hi hd).elim
      · rw [h0.2 j hj]; unfold w₀; split <;> decide
      · rw [h1.2.2 j hj]; decide
    refine (is1 x u hu (hl (fun i => x i = 1) (h _ (mem_insert_self _ _)) ?_) (hx u)).1 rfl
    intro c hc i hi ib j hj jb
    rcases hx c with hd|h0|h1
    · exact (nd c hc hd).elim
    · have all (k) (hk : k ∈ insert c (G c)) : x k = w₀ k := by
        rcases mem_insert.mp hk with rfl | hk
        · exact h0.1
        · exact h0.2 k hk
      rw [all i hi,all j hj]
      simp [w₀,B,ib,jb]
    · have all (k) (hk : k ∈ insert c (G c)) : x k = 1 := by
        rcases mem_insert.mp hk with rfl | hk
        · exact h1.2.1
        · exact h1.2.2 k hk
      exact iff_of_true (all _ hi) (all _ hj)
  · right; intro x h hx
    have nd : ∀ i ∈ ancestors G (R 2 ∪ R 3), x i ≠ 3 := by
      apply back_prop
      · intro i hi
        rw [h i hi]
        exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hx i with hd|h0|h1
      · exact (hi hd).elim
      · rw [h0.2 j hj]; unfold w₀; split <;> decide
      · rw [h1.2.2 j hj]; decide
    refine (is1 x u hu (ha (fun i => x i = 1) (fun _ he => h _ (mem_union_left _ he)) ?_) (hx u)).1 rfl
    intro c hc i hi ib j hj jb
    rcases hx c with hd|h0|h1
    · exact (nd c hc hd).elim
    · have all (k) (hk : k ∈ insert c (G c)) : x k = w₀ k := by
        rcases mem_insert.mp hk with rfl | hk
        · exact h0.1
        · exact h0.2 k hk
      rw [all i hi,all j hj]
      simp [w₀,B,ib,jb]
    · have all (k) (hk : k ∈ insert c (G c)) : x k = 1 := by
        rcases mem_insert.mp hk with rfl | hk
        · exact h1.2.1
        · exact h1.2.2 k hk
      exact iff_of_true (all _ hi) (all _ hj)
  · intro x _ hxy hx
    have hs : ∀ i ∈ ancestors (under G (insert t B)) {y}, i ≠ t ∧ i ∉ B ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨hty.symm,hyB,hxy⟩
      intro i hi j hj
      obtain ⟨hj,hjb⟩ := mem_sdiff.mp hj
      simp only [mem_insert,not_or] at hjb
      exact ⟨hjb.1,hjb.2,(is1 x i hi.2.1 hi.2.2 (hx i hi.1)).2 _ hj⟩
    exact (is1 x u hu (hs _ hy).2.2 (hx u (hs _ hy).1)).1 rfl
  · intro i x x' h
    funext v
    have e (w : State n) : (∀ j ∈ G i, x j = w j) = (∀ j ∈ G i, x' j = w j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e, show (∀ j ∈ G i, x j = 1) = (∀ j ∈ G i, x' j = 1) from e w₁]

-- For a connection given A and B, the third assignment agrees on
-- both sets. Its value 2 propagates between all unconditioned members
-- of an ancestral family.
private theorem no_color_bridge (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p u : Fin n} (hp : p ∈ ancestors (under G (R 2 ∪ R 3)) {t})
    (hs : Active G (R 2) (R 3) p)
    (huy : Reaches (under G (R 2 ∪ R 3)) u y)
    (hu : ∀ P, P p → ClosedOn G (R 2 ∪ R 3) P → P u) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let A := R 2
  let B := R 3
  let w₀ : State n := fun i => if i ∈ B then 1 else 0
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ A ∪ B then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 4) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ fits i x w₀ v ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₀ (i) : w₀ i = (if i ∈ B then 1 else 0) := rfl
  have h₂ (i) : w₂ i = (if i ∈ A ∪ B then 1 else 2) := rfl
  have aux : ∀ i ∈ ancestors (under G (A ∪ B)) {t}, i ∉ A ∧ i ∉ B := by
    apply back_prop
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨htA,htB⟩
    intro i _ j hj
    exact not_or.mp (fun h => (mem_sdiff.mp hj).2 (mem_union.mpr h))
  have hpab := aux p hp
  have noT (x : State n) (h : good p x (x p)) : x p ≠ 1 := by
    simp [good, fits, w₀,w₂, show p ∉ B from hpab.2, show p ∉ A from hpab.1] at h
    rcases h with h | ⟨h,_⟩ | ⟨_,h,_⟩ <;> rw [h] <;> decide
  have noU (x : State n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ u ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h | h
    · exact (by rw [hh] at h; contradiction)
    · have e := hh.symm.trans h.1
      rw [h₀] at e
      split at e <;> contradiction
    · have e : (2 : Fin 4) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hG hr hv good _ (fun _ _ => Or.inl rfl) w₀ w₁ w₂
    (fun _ h => ite_eq_left h) (fun _ h => ite_eq_left h)
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) p u
    (fun _ h => Or.inr (Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩)))
    (fun _ h => Or.inr (Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩)))
  · right; intro x h hx
    apply noT x (hx p)
    have hs' : ∀ i ∈ ancestors (under G (A ∪ B)) {t}, i ∉ A ∧ i ∉ B ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨htA,htB,h _ (mem_insert_self _ _)⟩
      intro i hi j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      obtain ⟨na,nb⟩ := not_or.mp (fun h => hn (mem_union.mpr h))
      refine ⟨na,nb,?_⟩
      rcases hx i with hd | h0 | h1 | h2
      · exact (by rw [hi.2.2] at hd; contradiction)
      · have e := hi.2.2.symm.trans h0.1
        simp [w₀,hi.2.1] at e
      · exact h1.2.2 _ hj
      · have e := hi.2.2.symm.trans h2.2.1
        simp [w₂,hi.1,hi.2.1] at e
    exact (hs' p hp).2.2
  · right; intro x h hx
    have nd : ∀ i ∈ ancestors G (A ∪ B), x i ≠ 3 := by
      apply back_prop G (A ∪ B)
      · intro i hi
        rw [h i hi]
        exact (by decide : (1 : Fin 4) ≠ 3)
      intro i hi j hj
      rcases hx i with hd|h0|h1|h2
      · exact (hi hd).elim
      · rw [h0.2 j hj,h₀]; split <;> decide
      · rw [h1.2.2 j hj]; exact (by decide : (1 : Fin 4) ≠ 3)
      · rw [h2.2.2 j hj,h₂]; split <;> decide
    have val : x p = 1 ∨ x p = 2 := by
      refine hs (fun i => x i = 1 ∨ x i = 2) (fun i hi => Or.inl (h i (mem_union_left _ hi))) ?_
      intro c hc i hi ib j hj jb
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h0|h1|h2
      · exact (nd c hc hd).elim
      · rw [all _ h0 _ hi, all _ h0 _ hj,h₀,h₀]
        rw [ite_eq_right ib,ite_eq_right jb]
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂]
        split_ifs <;> decide
    have xt : x p = 2 := val.resolve_left (noT _ (hx p))
    have xp : ClosedOn G (A ∪ B) (fun i => x i = 2) := by
      intro c hc i hi ia j hj ja
      change x i = 2 ↔ x j = 2
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h0|h1|h2
      · exact (nd c hc hd).elim
      · rw [all _ h0 _ hi, all _ h0 _ hj,h₀,h₀]
        split_ifs <;> decide
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂,ite_eq_right ia,ite_eq_right ja]
    exact (noU x u (hx u) (hu _ xt xp)).1 rfl
  · intro x hxt hxy hx
    have hyS : y ∉ A ∪ B := by simp [A,B,hyA,hyB]
    have ht' : x t = 1 := hxt
    have step : ∀ i ∈ ancestors (under G (A ∪ B)) {y}, i ∉ A ∪ B ∧ x i = 2 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨hyS,hxy.trans (ite_eq_right hyS)⟩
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

-- A directed path from t through B to y would make the same
-- exceptional edge necessary for the treatment evidence and for y
-- under intervention. The observational outcome can still use w₀.
private theorem no_B_path (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {b : Fin n}
    (hb' : b ∈ R 3) (pt : Reaches G t b) (pa : Reaches G b y) : False := by
  classical
  rcases pt.cases_head with rfl|⟨s,ts,sb⟩
  · exact (apart hr).2.2.1 hb'
  let w₀ : State n := fun i => if i = t then 0 else 1
  let w₁ : State n := fun _ => 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = w₀ i ∧ ∀ j ∈ G i, x j = w₀ j) ∨
      (i ≠ s ∧ v = 1 ∧ ∀ j ∈ G i, x j = 1)
  obtain ⟨r,h⟩ := hG
  have block (x : State n) (xt : x t = 1) (hg : ∀ i, i ≠ t → good i x (x i))
      {u} (p : Reaches G s u) (xu : x u = 1) : False := by
    induction p with
    | refl =>
      have ne : s ≠ t := fun e => lt_irrefl _ (e ▸ h s t ts : r t < r t)
      rcases hg s ne with hd|hd|hd
      · rw [xu] at hd; contradiction
      · have e := hd.2 _ ts; simp [xt,w₀] at e
      · exact hd.1 rfl
    | @tail i j p e ih =>
      have hi : r t < r i := (h s t ts).trans_le (rank_le_reaches h p)
      have hj := hi.trans (h j i e)
      apply ih
      rcases hg j (ne_of_apply_ne r (ne_of_gt hj)) with hd|hd|hd
      · rw [xu] at hd; contradiction
      · exact (hd.2 i e).trans (ite_eq_right (ne_of_apply_ne r (ne_of_gt hi)))
      · exact hd.2.2 _ e

  obtain ⟨ty,ta,tb,_⟩ := apart hr
  have ts' : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have ok (i) : good i w₀ (w₀ i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  refine rare_obstruction ⟨r,h⟩ hr hv good ?_ (fun _ _ => Or.inl rfl) w₀ w₁ w₀
    (fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi tb))
    (fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi ts')) ok s t
    (fun i hi => Or.inr (Or.inr ⟨hi,rfl,fun _ _ => rfl⟩)) (fun i _ => ok i)
    (Or.inr ?_) (Or.inl (ok t)) ?_
  · intro i x x' h
    funext v
    have e (w : State n) : (∀ j ∈ G i, x j = w j) = (∀ j ∈ G i, x' j = w j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e, show (∀ j ∈ G i, x j = 1) = (∀ j ∈ G i, x' j = 1) from e w₁]
  · intro x hx hg
    exact block x (hx _ (mem_insert_self _ _)) (fun i _ => hg i) sb (hx _ (mem_insert_of_mem hb'))

  intro x hx hY hg
  exact block x hx hg (sb.trans pa) (hY.trans (ite_eq_right ty.symm))

-- A path avoiding S transmits different values in two assignments
-- that agree everywhere on S.
private theorem no_free_path (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (path : Reaches (under G (R 2 ∪ R 3)) t y) : False := by
  classical
  let S := R 2 ∪ R 3
  obtain ⟨ty,ta,tb,ya,yb,_⟩ := apart hr
  have ys : y ∉ S := by simp [S,ya,yb]
  let w₀ : State n := fun _ => 0
  let w₁ : State n := fun i => if i ∈ S then 0 else 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = 0 ∧ ∀ j ∈ G i, x j = 0) ∨
      (v = w₁ i ∧ ∀ j ∈ G i, x j = w₁ j)
  have ok (i) : good i w₀ (w₀ i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  have ok' (i) : good i w₁ (w₁ i) := Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) w₀ w₁ w₀
    (fun i hi => (ite_eq_left (mem_union_right _ hi)).symm)
    (fun i hi => (ite_eq_left hi).symm) ok t t
    (fun i _ => ok' i) (fun i _ => ok i) (Or.inl (ok' t)) (Or.inl (ok t)) ?_
  · intro i x x' h
    funext v
    have e (w : State n) : (∀ j ∈ G i, x j = w j) = (∀ j ∈ G i, x' j = w j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e w₀,e w₁]
  intro x hx hY hg
  have xt : x t = 1 := hx.trans (ite_eq_right (by simp [S,ta,tb]))
  have go : ∀ i ∈ ancestors (under G S) {y}, i ∉ S ∧ x i = 0 := by
    apply back_prop
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ys,hY⟩
    intro i hi j hj
    have it : i ≠ t := fun e => by have h := hi.2; rw [e,xt] at h; contradiction
    refine ⟨(mem_sdiff.mp hj).2,?_⟩
    rcases hg i it with h|h|h
    · rw [hi.2] at h; contradiction
    · exact h.2 _ (mem_sdiff.mp hj).1
    · have e := h.1; rw [hi.2,show w₁ i = 1 from ite_eq_right hi.1] at e; contradiction
  have e := (go t ((mem_ancestors_singleton_iff _ _ _).mpr path)).2
  rw [xt] at e
  contradiction

private theorem causal_start (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ht : t ∈ ancestors G {y}) :
    t ∈ ancestors (under G (R 3)) (R 2) := by
  rw [mem_ancestors_singleton_iff] at ht
  rcases reach_under_or_through (R 2 ∪ R 3) ht with h|⟨i,hi,ti,iy⟩
  · exact (no_free_path hG hr hv h).elim
  rcases mem_union.mp hi with hi|hi
  · rcases reach_under_or_through (R 3) ti with p|⟨b,hb,tb,bi⟩
    · exact anc_iff_reaches.mpr ⟨i,hi,p⟩
    exact (no_B_path hG hr hv hb tb (bi.trans iy)).elim
  exact (no_B_path hG hr hv hi ti iy).elim

private theorem out_bridge (hr : Binding R t y) (ht : t ∈ ancestors G (R 2 ∪ R 3))
    (hf : ¬ DSep G {y} {t} (R 2 ∪ R 3)) :
    ∃ u, u ∉ R 2 ∪ R 3 ∧ Reaches (under G (R 2 ∪ R 3)) u y ∧
      ∀ P, P t → ClosedOn G (R 2 ∪ R 3) P → P u := by
  classical
  let A := R 2 ∪ R 3
  let L := ancestors G A
  let W (i : Fin n) := ∀ P, P t → ClosedOn G A P → P i
  let H (i : Fin n) := i ∈ L ∧ W i
  by_contra hn
  have hy : ∀ i, i ∉ A → Reaches (under G A) i y → ¬ H i :=
    fun i h p hi => hn ⟨i,h,p,hi.2⟩
  have hj (c : Fin n) (hc : c ∈ ancestors G ({t} ∪ {y} ∪ A)) :
      c ∈ L ∨ Reaches (under G A) c y := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    simp only [mem_union, mem_singleton] at hv
    rcases hv with (rfl|rfl)|hv
    · left
      obtain ⟨a,ha,pa⟩ := anc_iff_reaches.mp ht
      exact anc_iff_reaches.mpr ⟨a,ha,p.trans pa⟩
    · exact (reach_cut_last p).symm
    · exact Or.inl (anc_iff_reaches.mpr ⟨v,hv,p⟩)
  apply hf
  apply DSep.symm
  refine sep_coloring H ?_ ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht, fun _ h _ => h⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact hy _ (by simp [A,(apart hr).2.2.2.1,(apart hr).2.2.2.2.1]) .refl
  · intro c hc i hi ia j hji ja
    rcases hj c hc with h | h
    · have hs : insert c (G c) ⊆ L :=
        insert_subset h (fun _ he => paClosed G _ h he)
      exact ⟨fun h' => ⟨hs hji, fun P hP hh => (hh c h i hi ia j hji ja).mp (h'.2 P hP hh)⟩,
        fun h' => ⟨hs hi, fun P hP hh => (hh c h i hi ia j hji ja).mpr (h'.2 P hP hh)⟩⟩
    · have neg (i) (hi : i ∈ insert c (G c)) (ha : i ∉ A) : ¬ H i := by
        apply hy i ha
        rcases mem_insert.mp hi with rfl | hi
        · exact h
        · exact h.head (mem_sdiff.mpr ⟨hi,ha⟩)
      exact iff_of_false (neg _ hi ia) (neg _ hji ja)

private theorem causal_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (ht : t ∈ ancestors G {y}) :
    DSep G {t} {y} (R 2 ∪ R 3) := by
  have hs := causal_start hG hr hv ht
  have hta : t ∈ ancestors G (R 2 ∪ R 3) := by
    obtain ⟨i,hi,h⟩ := anc_iff_reaches.mp hs
    exact anc_iff_reaches.mpr ⟨i,mem_union_left _ hi,
      reaches_sub (fun _ _ h => (mem_sdiff.mp h).1) h⟩
  apply DSep.symm
  by_contra hf
  obtain ⟨u,_,huy,hu⟩ := out_bridge hr hta hf
  exact no_color_bridge hG hr hv (ancSelf _ _ (mem_singleton_self t))
    (active_ancestor hs (apart hr).2.2.2.2.2) huy hu

private theorem sink_contact {a v : Fin n} (ha : a ∈ A) (hv : v ∉ A)
    (sink : ∀ c ∈ ancestors G (insert v A), a ∉ G c)
    (h : ¬ DSep G {v} {a} (A \ {a})) :
    ∃ u, u ∉ A ∧ u ∈ ancestors G A ∧ Reaches (under G A) u v ∧
      ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P u := by
  classical
  let W (i : Fin n) := ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P i
  let P (i : Fin n) := i = a ∨ (i ∈ ancestors G A ∧ W i)
  by_contra hn
  have neg (i) (ia : i ∉ A) (p : Reaches (under G A) i v) : ¬ P i := by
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
      exact Or.inr ⟨paClosed G _ (ancSelf _ _ ha) he,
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
      insert_subset hl (fun _ he => paClosed G _ hl he)
    simp only [P,ei,ej,hs hi,hs hj,true_and,false_or]
    exact ⟨fun ii Q hq q => (hq c hl i hi ni j hj nj).mp (ii Q hq q),
      fun jj Q hq q => (hq c hl i hi ni j hj nj).mpr (jj Q hq q)⟩
  · have hp : Reaches (under G A) c v := by
      obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp hc
      rcases mem_insert.mp hz with rfl | hz
      · exact (reach_cut_last p).resolve_right hl
      · exact (hl (anc_iff_reaches.mpr ⟨z,hz,p⟩)).elim
    have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ¬ P k := by
      apply neg k nk
      rcases mem_insert.mp hk with rfl | hk
      · exact hp
      · exact hp.head (mem_sdiff.mpr ⟨hk,nk⟩)
    exact iff_of_false (no _ hi ni) (no _ hj nj)

private theorem eraseA {a : Fin n} (ab : Disjoint A B) (ha : a ∈ A) :
    (A \ {a}) ∪ B = (A ∪ B) \ {a} := by
  have h := disjoint_left.mp ab ha
  ext i
  by_cases e : i = a <;> simp [e,h]

private theorem eraseB {b : Fin n} (ab : Disjoint A B) (hb : b ∈ B) :
    A ∪ (B \ {b}) = (A ∪ B) \ {b} := by
  rw [union_comm, eraseA ab.symm hb, union_comm B A]

private theorem anc_trans {i j : Fin n} (p : Reaches G i j) (h : j ∈ ancestors G A) :
    i ∈ ancestors G A := by
  obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨k,hk,p.trans q⟩

private theorem anc_sub {i : Fin n} (h : i ∈ ancestors G A) (ab : A ⊆ B) :
    i ∈ ancestors G B := by
  obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨j,ab hj,q⟩

-- Any maximal element of the summed sets outside the ancestors of
-- t, y, and B belongs to A. Its contacts on the two sides would
-- meet in its own family, giving a forbidden connection.
private theorem reduced_ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3)) :
    ∀ i ∈ R 2 ∪ R 3, i ∈ ancestors G (insert t (insert y (R 3))) := by
  classical
  obtain ⟨r,le⟩ := hG
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := apart hr
  let S := R 2 ∪ R 3
  let E := insert t (insert y (R 3))
  let K := S.filter fun i => i ∉ ancestors G E
  intro i hi
  by_contra hn
  obtain ⟨a,hk,hm⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp hk
  have nb : a ∉ R 3 := fun h => ha' (ancSelf _ _
    (mem_insert_of_mem (mem_insert_of_mem h)))
  have haA := (mem_union.mp ha).resolve_right nb
  have sink (v) (he : v ∈ E) : ∀ c ∈ ancestors G (insert v S), a ∉ G c := by
    intro c hc e
    obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp hc
    have q : Reaches G a z := p.head e
    rcases mem_insert.mp hz with rfl|hz
    · exact ha' (anc_trans q (ancSelf _ _ he))
    exact (not_lt_of_ge (hm z (mem_filter.mpr ⟨hz, fun h => ha' (anc_trans q h)⟩)))
      ((le c a e).trans_le (rank_le_reaches le p))
  obtain ⟨ht,hy⟩ := red.1 _ haA
  rw [eraseA ab haA] at ht hy
  obtain ⟨p,_,_,pt,pc⟩ := sink_contact ha (by simp [S,ta,tb]) (sink t (by simp [E])) ht
  obtain ⟨u,_,_,uy,uc⟩ := sink_contact ha (by simp [S,ya,yb]) (sink y (by simp [E])) hy
  have ap : Active G (R 2) (R 3) p := by
    intro P hP cl
    have away (j) (hj : j ∉ S) : j ∉ R 3 := fun h => hj (mem_union_right _ h)
    apply pc P (fun c hc i hi ni j hj nj => cl c hc i hi (away i ni) j hj (away j nj))
    intro j hj nj
    exact (cl a (ancSelf _ _ ha) a (mem_insert_self _ _) nb j
      (mem_insert_of_mem hj) (away j nj)).mp (hP _ haA)
  apply no_color_bridge ⟨r,le⟩ hr hv ((mem_ancestors_singleton_iff _ _ _).mpr pt) ap uy
  intro P hp hc
  apply uc P hc
  intro k hk ka
  by_contra hn
  apply pc (fun j => ¬ P j) (fun c h i hi ni j hj nj => not_congr (hc c h i hi ni j hj nj)) _ hp
  exact fun j hj ja hh => hn ((hc a (ancSelf _ _ ha) j
    (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)

private theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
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

private theorem linked_separation {H : Graph (Fin n)} (sub : H.Sub G)
    (_htB : t ∉ B) (_htA : t ∉ A) (_hab : Disjoint A B)
    (hn : ∀ i, Linked G t B i → i ∉ ancestors (under H B) A) :
    DSep H A {t} B := by
  classical
  let L := ancestors G (insert t B)
  have hA (i) (hi : i ∈ A) : ¬ Linked G t B i :=
    fun h => hn i h (ancSelf _ _ hi)
  apply DSep.symm
  apply sep_coloring (Linked G t B) _ hA
  · intro c hc i hi ib j hj jb
    by_cases h : c ∈ L
    · have hs : insert c (H c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
      exact ⟨link_step h (hs hi) ib (hs hj) jb,link_step h (hs hj) jb (hs hi) ib⟩
    have hc' : c ∈ ancestors (under H B) A := by
      obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
      have neg (hv : v ∈ insert t B) : False :=
        h (anc_iff_reaches.mpr ⟨v,hv,reaches_sub sub p⟩)
      simp only [mem_union,mem_singleton] at hv
      rcases hv with (rfl|hv)|hv
      · exact (neg (mem_insert_self _ _)).elim
      · rcases reach_cut_last (Z := B) p with q | q
        · exact anc_iff_reaches.mpr ⟨v,hv,q⟩
        obtain ⟨b,hb,hcb⟩ := anc_iff_reaches.mp q
        exact (h (anc_iff_reaches.mpr
          ⟨b,mem_insert_of_mem hb,reaches_sub sub hcb⟩)).elim
      · exact (neg (mem_insert_of_mem hv)).elim
    have neg (k) (hk : k ∈ insert c (H c)) (kb : k ∉ B) : ¬ Linked G t B k := by
      intro hl
      apply hn k hl
      rcases mem_insert.mp hk with rfl | hk
      · exact hc'
      exact paClosed _ _ hc' (mem_sdiff.mpr ⟨hk,kb⟩)
    exact iff_of_false (neg _ hi ib) (neg _ hj jb)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact link_self _ _ _

private theorem desc_sink (hG : Acyclic G) (htB : t ∉ B) (h : t ∈ ancestors G B) :
    ∃ b ∈ B, Reaches G t b ∧ ∀ c ∈ ancestors G (insert t B), b ∉ G c := by
  classical
  obtain ⟨r,hr⟩ := hG
  let K := B.filter (Reaches G t)
  obtain ⟨b,hb,hmax⟩ := K.exists_max_image r (by
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp h
    exact ⟨b,mem_filter.mpr ⟨hb,p⟩⟩)
  obtain ⟨hb,p⟩ := mem_filter.mp hb
  refine ⟨b,hb,p,?_⟩
  intro c hc he
  obtain ⟨d,hd,q⟩ := anc_iff_reaches.mp hc
  have hlt := (hr c b he).trans_le (rank_le_reaches hr q)
  rcases mem_insert.mp hd with rfl | hd
  · exact (not_lt_of_ge (rank_le_reaches hr p)) hlt
  · exact (not_lt_of_ge (hmax d (mem_filter.mpr ⟨hd,(p.tail he).trans q⟩))) hlt

private theorem sink_parent {b : Fin n} (hb : b ∈ B) (ht : t ∉ B)
    (hs : ∀ c ∈ ancestors G (insert t B), b ∉ G c)
    (h : ¬ DSep G {t} {b} (B \ {b})) :
    ∃ p ∈ G b, p ∉ B ∧ Linked G t B p := by
  classical
  have hu : {t} ∪ {b} ∪ (B \ {b}) = insert t B := by
    rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase hb]
  by_contra hn
  apply h
  apply sep_coloring (fun i => i ∉ B ∧ Linked G t B i)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht,link_self _ _ _⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun hi => hi.1 hb
  · rw [hu]
    intro c hc i hi ib j hj jb
    have step (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
        (jb : j ∉ B \ {b}) (ip : i ∉ B ∧ Linked G t B i) : j ∉ B ∧ Linked G t B j := by
      by_cases he : j = b
      · subst j
        rcases mem_insert.mp hj with rfl | hj
        · rcases mem_insert.mp hi with rfl | hi
          · exact (ip.1 hb).elim
          exact (hn ⟨_,hi,ip⟩).elim
        exact (hs _ hc hj).elim
      · have nb : j ∉ B := fun h => jb (mem_sdiff.mpr ⟨h,by simp [he]⟩)
        exact ⟨nb,link_step hc hi ip.1 hj nb ip.2⟩
    exact ⟨step i j hi hj jb,step j i hj hi ib⟩

private theorem sink_separation {b : Fin n} (hb : b ∈ B) (ht : t ∉ B)
    (hs : ∀ c ∈ ancestors G (insert t B), b ∉ G c)
    (hp : ∃ p ∈ G b, p ∉ B ∧ Linked G t B p)
    (hba : b ∉ ancestors G A)
    (hn : ∀ i, Linked G t B i → i ∉ ancestors (under G (insert t B)) A) :
    DSep G A {b} (insert t (B \ {b})) := by
  classical
  let L := ancestors G (insert t B)
  let Z := insert t (B \ {b})
  let P (i : Fin n) := i = b ∨ (i ∉ B ∧ Linked G t B i)
  have hbt : b ≠ t := ne_of_mem_of_not_mem hb ht
  have hu : {b} ∪ A ∪ Z = insert t B ∪ A := by
    ext i
    simp only [Z,mem_union,mem_insert,mem_sdiff,mem_singleton]
    have hh : i = b → i ∈ B := fun e => e ▸ hb
    tauto
  have hA (i) (hi : i ∈ A) : ¬ P i := by
    rintro (rfl | ⟨_,h⟩)
    · exact hba (ancSelf _ _ hi)
    exact hn _ h (ancSelf _ _ hi)
  apply DSep.symm
  refine sep_coloring P (fun i hi => Or.inl (mem_singleton.mp hi)) hA ?_
  rw [hu]
  intro c hc i hi ib j hj jb
  by_cases hl : c ∈ L
  · by_cases hcb : c = b
    · subst c
      obtain ⟨p,hp,nb,lo⟩ := hp
      have all (i) (hi : i ∈ insert b (G b)) (hz : i ∉ Z) : P i := by
        by_cases e : i = b
        · exact Or.inl e
        have ni : i ∉ B := fun h => hz (mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simp [e]⟩))
        exact Or.inr ⟨ni,link_step hl (mem_insert_of_mem hp) nb hi ni lo⟩
      exact iff_of_true (all _ hi ib) (all _ hj jb)
    · have ne (i) (hi : i ∈ insert c (G c)) (hz : i ∉ Z) : i ≠ b ∧ i ∉ B := by
        have e : i ≠ b := by
          rintro rfl
          exact (mem_insert.mp hi).elim (Ne.symm hcb) (hs c hl)
        exact ⟨e,fun h => hz (mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simp [e]⟩))⟩
      obtain ⟨ei,ni⟩ := ne _ hi ib
      obtain ⟨ej,nj⟩ := ne _ hj jb
      simp only [P,ei,ej,ni,nj,not_false_eq_true,true_and,false_or]
      exact ⟨link_step hl hi ni hj nj,link_step hl hj nj hi ni⟩
  · obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    have ha := (mem_union.mp hv).resolve_left (fun h =>
      hl (anc_iff_reaches.mpr ⟨v,h,p⟩))
    have pc := (reach_cut_last (Z := insert t B) p).resolve_right hl
    have neg (i) (hi : i ∈ insert c (G c)) (hz : i ∉ Z) : ¬ P i := by
      rintro (rfl | ⟨nb,h⟩)
      · apply hba
        apply anc_iff_reaches.mpr
        refine ⟨v,ha,?_⟩
        rcases mem_insert.mp hi with rfl|he
        · exact p
        · exact p.head he
      · apply hn _ h
        apply anc_iff_reaches.mpr
        refine ⟨v,ha,?_⟩
        rcases mem_insert.mp hi with rfl | hi
        · exact pc
        · exact pc.head (mem_sdiff.mpr ⟨hi,fun h => (mem_insert.mp h).elim
            (fun e => hz (mem_insert.mpr (Or.inl e))) nb⟩)
    exact iff_of_false (neg _ hi ib) (neg _ hj jb)

-- Every relevant family either belongs to both ancestral graphs,
-- or has a path to the outcome avoiding the treatment and B.
private theorem family_cases (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    {c : Fin n} (hc : c ∈ ancestors G (insert y (R 2 ∪ R 3))) :
    (c ∈ ancestors G (R 2 ∪ R 3) ∧ c ∈ ancestors G (insert t (R 3))) ∨
    Reaches (under G (insert t (R 3))) c y := by
  let S := R 2 ∪ R 3
  let X := insert t (R 3)
  have aux (p : Reaches G c y) :
      (c ∈ ancestors G S ∧ c ∈ ancestors G X) ∨ Reaches (under G X) c y := by
    rcases reach_under_or_through X p with h|⟨v,hv',cv,vy⟩
    · exact Or.inr h
    refine Or.inl ⟨anc_trans cv ?_,anc_trans cv (ancSelf _ _ hv')⟩
    rcases mem_insert.mp hv' with rfl|hb
    · have hs := causal_start hG hr hv ((mem_ancestors_singleton_iff _ _ _).mpr vy)
      obtain ⟨a,ha,pa⟩ := anc_iff_reaches.mp hs
      exact anc_iff_reaches.mpr ⟨a,mem_union_left _ ha,
        reaches_sub (fun _ _ h => (mem_sdiff.mp h).1) pa⟩
    exact ancSelf _ _ (mem_union_right _ hb)
  obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp hc
  rcases mem_insert.mp hv' with rfl|h
  · exact aux p
  have hS : c ∈ ancestors G S := anc_trans p (ancSelf _ _ h)
  obtain ⟨u,hu,q⟩ := anc_iff_reaches.mp
    (anc_trans p (reduced_ancestry hG hr hv red v h))
  by_cases e : u = y
  · subst u; exact aux q
  have hx : u ∈ X := by simpa [X,e] using hu
  exact Or.inl ⟨hS,anc_trans q (ancSelf _ _ hx)⟩

-- A marked vertex in the treatment component cannot belong to a
-- family of the second kind except at the causal treatment itself.
private theorem family_restrict (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    {c i : Fin n} (hc : c ∈ ancestors G (insert y (R 2 ∪ R 3)))
    (hi : i ∈ insert c (G c)) (ib : i ∉ R 3)
    (hl : Linked G t (R 3) i) (ha : Active G (R 2) (R 3) i) :
    (c ∈ ancestors G (R 2 ∪ R 3) ∧ c ∈ ancestors G (insert t (R 3))) ∨
    (i = t ∧ t ∈ ancestors G {y}) := by
  rcases family_cases hG hr hv red hc with h|p
  · exact Or.inl h
  by_cases e : i = t
  · subst i
    have q : Reaches G c y := reaches_sub (fun _ _ h => (mem_sdiff.mp h).1) p
    refine Or.inr ⟨rfl,(mem_ancestors_singleton_iff _ _ _).mpr ?_⟩
    rcases mem_insert.mp hi with rfl|h
    · exact q
    exact q.head h
  exfalso
  apply no_linked_source hG hr hv hl ha ib
  rw [mem_ancestors_singleton_iff]
  rcases mem_insert.mp hi with rfl|h
  · exact p
  exact p.head (mem_sdiff.mpr ⟨h,by simp [e,ib]⟩)

-- The outcome side of the moral graph of the combined conditioning set
-- excludes the treatment when there is a causal path.
private theorem treatment_side (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    ∃ Q : Fin n → Prop, (t ∈ ancestors G {y} → Q t) ∧ ¬ Q y ∧
    (∀ c ∈ ancestors G (insert y (R 2 ∪ R 3)),
      ∀ i ∈ insert c (G c), i ∉ R 2 ∪ R 3 →
      ∀ j ∈ insert c (G c), j ∉ R 2 ∪ R 3 → Q i → Q j) := by
  obtain ⟨_,ta,tb,ya,yb,_⟩ := apart hr
  by_cases h : t ∈ ancestors G {y}
  · obtain ⟨Q,qt,qy,cl⟩ := moral_region G (causal_sep hG hr hv h)
    refine ⟨Q, fun _ => qt t (by simp) (by simp [ta,tb]), qy y (by simp) (by simp [ya,yb]),?_⟩
    exact fun c hc => cl c (anc_sub hc (by
      intro i hi
      rcases mem_insert.mp hi with rfl|h
      · exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
      exact mem_union_right _ h))
  exact ⟨fun _ => False, fun ht => h ht, id,fun _ _ _ _ _ _ _ _ => id⟩

-- A member of A in this component would be separated from y given
-- the rest of S. Add the marked part of the component to the treatment
-- side Q and use family_restrict to check that this side stays closed.
private theorem no_linked_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    {a : Fin n} (ha : a ∈ R 2) (hl : Linked G t (R 3) a) : False := by
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := apart hr
  obtain ⟨Q,qt,qy,cl⟩ := treatment_side hG hr hv
  let A := R 2
  let B := R 3
  let S := A ∪ B
  let P (i : Fin n) := (Linked G t B i ∧ Active G A B i) ∨ (i ∉ S ∧ Q i)
  have pa : P a := Or.inl ⟨hl,active_of_mem ha⟩
  have py : ¬ P y := by
    rintro (⟨l,h⟩|⟨_,h⟩)
    · exact no_linked_source hG hr hv l h yb (ancSelf _ _ (mem_singleton_self _))
    exact qy h
  apply (red.1 a ha).2
  rw [eraseA ab ha]
  apply DSep.symm
  refine sep_coloring P (fun i h => (mem_singleton.mp h).symm ▸ pa)
    (fun i h => (mem_singleton.mp h).symm ▸ py) ?_
  have haS := mem_union_left (R 3) ha
  rw [union_comm {a},union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase haS,erase_eq]
  intro c hc i hi ni j hj nj
  have step (i j : Fin n) (hi : i ∈ insert c (G c)) (ni : i ∉ S \ {a})
      (hj : j ∈ insert c (G c)) (nj : j ∉ S \ {a}) (pi : P i) : P j := by
    have nb (k) (nk : k ∉ S \ {a}) : k ∉ B := fun h =>
      nk (mem_sdiff.mpr ⟨mem_union_right _ h,by simp [ne_of_mem_of_not_mem h (disjoint_left.mp ab ha)]⟩)
    by_cases ja : j = a
    · exact ja.symm ▸ pa
    have js : j ∉ S := fun h => nj (mem_sdiff.mpr ⟨h,by simp [ja]⟩)
    rcases pi with ⟨l,h⟩|⟨ns,q⟩
    · rcases family_restrict hG hr hv red hc hi (nb i ni) l h with ⟨cs,ct⟩|⟨rfl,ty⟩
      · exact Or.inl ⟨link_step ct hi (nb _ ni) hj (nb _ nj) l,
          active_step cs hi (nb _ ni) hj (nb _ nj) h⟩
      exact Or.inr ⟨js,cl c hc _ hi (by simp [ta,tb]) _ hj js (qt ty)⟩
    exact Or.inr ⟨js,cl c hc _ hi ns _ hj js q⟩
  exact ⟨step i j hi ni hj nj,step j i hj nj hi ni⟩

-- Propagate the exclusion of the treatment component backwards
-- from A. Outgoing treatment edges matter only in the causal case.
private theorem no_inputs (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    {H : Graph (Fin n)} (sub : H.Sub G)
    (cut : t ∈ ancestors G {y} → ∀ i, t ∉ H i) :
    ∀ i, Linked G t (R 3) i → i ∉ ancestors (under H (R 3)) (R 2) := by
  obtain ⟨_,_,_,_,_,ab⟩ := apart hr
  have go : ∀ k ∈ ancestors (under H (R 3)) (R 2),
      k ∈ ancestors G (R 2 ∪ R 3) ∧ k ∉ R 3 ∧ Active G (R 2) (R 3) k ∧ ¬ Linked G t (R 3) k := by
    apply back_prop
    · exact fun _ h => ⟨ancSelf _ _ (mem_union_left _ h),
        disjoint_left.mp ab h,active_of_mem h,no_linked_A hG hr hv red h⟩
    intro k hk j hj
    obtain ⟨e,nj⟩ := mem_sdiff.mp hj
    have ej := sub k e
    have act := active_step hk.1 (mem_insert_self _ _) hk.2.1 (mem_insert_of_mem ej) nj hk.2.2.1
    refine ⟨paClosed _ _ hk.1 ej,nj,act,?_⟩
    intro l
    rcases family_restrict hG hr hv red (anc_sub hk.1 (subset_insert y _))
      (mem_insert_of_mem ej) nj l act with ⟨_,kt⟩|⟨rfl,ty⟩
    · exact hk.2.2.2 (link_step kt (mem_insert_of_mem ej) nj (mem_insert_self _ _) hk.2.1 l)
    exact cut ty _ e
  exact fun i l h => (go i h).2.2.2 l

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

private theorem cut_none (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3)) :
    ∀ i, Linked G t (R 3) i → i ∉ ancestors (under G (insert t (R 3))) (R 2) := by
  have e : under G (insert t (R 3)) = under (under G {t}) (R 3) := by
    funext i; ext j; simp [under]; tauto
  rw [e]
  exact no_inputs hG hr hv red (sub_under _ _) (fun _ i => by simp [under])

-- A color closed in a larger ancestral graph passes through a
-- component if the extra conditioning variables miss that component.
private theorem linked_color {U X : Finset (Fin n)} {Q : Fin n → Prop}
    (sub : ancestors G (insert t B) ⊆ U)
    (cl : ∀ c ∈ U, ∀ i ∈ insert c (G c), i ∉ X →
      ∀ j ∈ insert c (G c), j ∉ X → Q i → Q j)
    (free : ∀ i, i ∉ B → Linked G t B i → i ∉ X)
    (qt : Q t) {p : Fin n} (hl : Linked G t B p) : Q p := by
  refine hl (fun i => Linked G t B i → Q i) (fun _ => qt) ?_ hl
  intro c hc i hi ni j hj nj
  constructor
  · intro h lj
    have li := link_step hc hj nj hi ni lj
    exact cl _ (sub hc) _ hi (free _ ni li) _ hj (free _ nj lj) (h li)
  · intro h li
    have lj := link_step hc hi ni hj nj li
    exact cl _ (sub hc) _ hj (free _ nj lj) _ hi (free _ ni li) (h lj)

-- With a causal path present, a last treatment descendant in B
-- cannot have any children in the full relevant ancestral graph.
private theorem sink_full (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    {b : Fin n} (hb : b ∈ R 3) (p : Reaches G t b)
    (hs : ∀ c ∈ ancestors G (insert t (R 3)), b ∉ G c) :
    ∀ c ∈ ancestors G ({t} ∪ {y} ∪ (R 2 ∪ R 3)), b ∉ G c := by
  intro c hc e
  obtain ⟨i,hi,ci⟩ := anc_iff_reaches.mp hc
  have ca : c ∈ ancestors G (insert t (insert y (R 3))) := by
    apply anc_trans ci
    rcases mem_union.mp hi with hi|hi
    · apply ancSelf
      simp only [mem_union,mem_singleton] at hi
      exact mem_insert.mpr (hi.imp_right fun h => mem_insert.mpr (Or.inl h))
    exact reduced_ancestry hG hr hv red _ hi
  obtain ⟨v,hv',q⟩ := anc_iff_reaches.mp ca
  by_cases eq : v = y
  · subst v
    exact no_B_path hG hr hv hb p (q.head e)
  exact hs _ (anc_iff_reaches.mpr ⟨v,by simpa [eq] using hv',q⟩) e

-- If a sink in B has a parent on the outcome side, its other
-- unconditioned parents are on that same side. Both treatment
-- separations in the third removal rule then hold.
private theorem sink_drop (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3))
    (ht : t ∈ ancestors G {y}) {b : Fin n} (hb : b ∈ R 3) (p : Reaches G t b)
    (hs : ∀ c ∈ ancestors G (insert t (R 3)), b ∉ G c) :
    dropB G t y b (R 2) (R 3 \ {b}) := by
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let S := A ∪ B
  let U := {t} ∪ {y} ∪ S
  have hbs : b ∈ S := mem_union_right _ hb
  have ns := sink_full hG hr hv red hb p hs
  have ba : b ∉ ancestors G A := by
    intro h
    obtain ⟨a,ha,q⟩ := anc_iff_reaches.mp h
    rcases q.cases_head with rfl|⟨c,e,ca⟩
    · exact disjoint_left.mp ab ha hb
    exact ns c (anc_iff_reaches.mpr
      ⟨a,mem_union_right _ (mem_union_left _ ha),ca⟩) e
  unfold dropB
  rw [eraseB ab hb]
  by_cases hy : DSep G {y} {b} (S \ {b})
  · by_cases h : DSep G {t} {b} (B \ {b})
    · exact Or.inr (Or.inr (Or.inr ⟨h,hy⟩))
    exact Or.inr (Or.inl ⟨sink_separation hb tb hs (sink_parent hb tb hs h) ba
      (cut_none hG hr hv red),hy⟩)
  have tS : t ∉ S := by simp [S,A,B,ta,tb]
  have yS : y ∉ S := by simp [S,A,B,ya,yb]
  have tsub : ancestors G (insert t S) ⊆ ancestors G U := by
    intro i hi
    exact anc_sub hi (insert_subset (by simp [U]) subset_union_right)
  have ysub : ancestors G (insert y S) ⊆ ancestors G U := by
    intro i hi
    exact anc_sub hi (insert_subset (by simp [U]) subset_union_right)
  have bsub : ancestors G (insert t B) ⊆ ancestors G U := by
    intro i hi
    exact tsub (anc_sub hi (insert_subset_insert _ subset_union_right))
  have free (i) (ni : i ∉ B) (hl : Linked G t B i) : i ∉ S := by
    intro h
    exact no_linked_A hG hr hv red ((mem_union.mp h).resolve_right ni) hl
  obtain ⟨Q,qt,qy,cl⟩ := moral_region G (causal_sep hG hr hv ht)
  have T := qt t (mem_singleton_self _) tS
  have Y := qy y (mem_singleton_self _) yS
  obtain ⟨q,qb,nq,lq⟩ := sink_parent hbs yS (fun c hc => ns c (ysub hc)) hy
  have neg : ¬ Q q := linked_color (Q := fun i => ¬ Q i) ysub
    (fun c hc i hi ni j hj nj n qj => n (cl c hc j hj nj i hi ni qj))
    (fun _ h _ => h) Y lq
  have away (i) (hi : i ∈ G b) (ni : i ∉ S) (qi : Q i) : False :=
    neg (cl b (ancSelf _ _ (mem_union_right _ hbs))
      i (mem_insert_of_mem hi) ni q (mem_insert_of_mem qb) nq qi)
  refine Or.inr (Or.inr (Or.inl ⟨?_,?_⟩))
  · by_contra h
    obtain ⟨i,hi,ni,li⟩ := sink_parent hbs tS (fun c hc => ns c (tsub hc)) h
    exact away i hi ni (linked_color tsub cl (fun _ e _ => e) T li)
  · by_contra h
    obtain ⟨i,hi,ni,li⟩ := sink_parent hb tb hs h
    exact away i hi (free _ ni li) (linked_color bsub cl free T li)

private theorem reduced_criterion (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2) (R 3)) :
    C.HoldsSets G R := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  apply (criterion_iff G hr).mpr
  by_cases ht : t ∈ ancestors G {y}
  · have hn : t ∉ ancestors G (R 3) := by
      intro h
      obtain ⟨b,hb,p,hs⟩ := desc_sink hG tb h
      exact red.2 b hb (sink_drop hG hr hv red ht hb p hs)
    have hcut := sub_under G {t}
    exact Or.inr (Or.inr (Or.inl ⟨ht,hn,
      (linked_separation hcut tb ta ab
        (no_inputs hG hr hv red hcut (fun _ i => by simp [under]))).symm,
      causal_sep hG hr hv ht⟩))
  have sub : G.Sub G := fun _ => Subset.rfl
  exact Or.inl ⟨ht,(linked_separation sub tb ta ab
    (no_inputs hG hr hv red sub (fun h => (ht h).elim))).symm⟩

end Obstacles

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  exact reduce_necessary hG (fun _ hs val red => reduced_criterion hG hs val red) hr hv

end IdTheory.Discovered.Shape07

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape07.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape07.C IdTheory.Discovered.Shape07.D) :=
  IdTheory.Discovered.Shape07.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape07.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape07.C IdTheory.Discovered.Shape07.D) :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape07.necessary

#print axioms IdTheory.Discovered.Shape07.necessary
