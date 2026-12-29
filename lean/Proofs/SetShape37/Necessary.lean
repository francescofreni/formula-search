import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape37

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G) ∨ ({T} ⊥ {B} | {A} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [3] [1] [0])) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [3] [2]))))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); from B: (({Y} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])))]
open SetTools
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

/- Write W(B) for the law obtained by independently drawing A and T
from their marginals and then drawing B conditional on A and T. The
formula averages P(Y | T,B) against W(B). The treatment inside W is
summed out, which permits the two sums in the removal arguments to be
reordered. In particular the value of W does not read the external T.

The induction in reduce_necessary leaves a binding satisfying Reduced.
The final case split is whether T is an ancestor of A. The lemmas preCase
and postImpossible handle these cases respectively. -/
section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)


private noncomputable def inner (P : (∀ i, Fin (card i)) → ℝ) (t : Fin n)
    (A B : Finset (Fin n)) (z : ∀ i, Fin (card i)) :=
  ∑ w ∈ off {t} z, cond P B (insert t A) w * cond P {t} ∅ w

private theorem inner_sum (P : (∀ i, Fin (card i)) → ℝ) (t : Fin n)
    (A B : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    inner P t A B z = ∑ v, cond P B (insert t A) (Function.update z t v) *
      cond P {t} ∅ (Function.update z t v) := by
  unfold inner
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _),off_empty,sum_singleton]

private theorem innerEq (P : (∀ i, Fin (card i)) → ℝ) {v : Fin n}
    (h : v ∉ A ∪ B) (ht : v ≠ t) (z : ∀ i, Fin (card i)) (u : Fin (card v)) :
    inner P t A B (Function.update z v u) = inner P t A B z := by
  simp only [inner_sum]
  apply sum_congr rfl; intro w _
  rw [Function.update_comm ht,condEq P (by simp_all : v ∉ B ∪ insert t A),
    condEq P (by simp [ht] : v ∉ {t} ∪ (∅ : Finset _))]

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    cond P A ∅ z * (inner P t A B z * cond P {y} (insert t B) z)

private theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, score,inner, biUnion_empty, ← insert_eq]
  unfold off
  exact sum_congr rfl fun z _ => by rw [mul_comm (cond P {y} _ _)]

private def dropB (G : Graph (Fin n)) (t y v : Fin n) (A B : Finset (Fin n)) :=
  DSep G {y} {v} (insert t B) ∨ DSep G {t} {v} B ∧ DSep G (insert t A) {v} B

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y) (ta : t ∉ A) (_tb : t ∉ B)
    (hd : DSep G B {v} (insert t A) ∨ DSep G {t} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [inner_sum,condEq M.joint (show v ∉ {y} ∪ insert t B by simp [ht,hy,hb]) z,
    ← mul_assoc,← sum_mul]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have e := eliminatePair M (A := A) (D := ∅) (Y := B) (E := insert t A)
    (c := v) (by simp [ha]) (by simp [hb,ht,ha])
    (hd.imp (fun h x => by rw [← singleton_union,markov hG M h])
      (fun h x => by rw [union_empty,← singleton_union,markov hG M h.symm])) (Function.update z t w)
  simp only [Function.update_comm ht, insert_comm t v, condEq M.joint
    (show v ∉ {t} ∪ (∅ : Finset _) by simp [ht]),← mul_assoc,← sum_mul]
  simp only [condEq M.joint (show t ∉ A ∪ (∅ : Finset _) by simp [ta])] at e
  have l (d : Fin (card v)) : cond M.joint (insert v A) ∅ (Function.update (Function.update z t w) v d) = cond M.joint (insert v A) ∅ (Function.update z v d) := by
    rw [Function.update_comm ht.symm,condEq M.joint (show t ∉ insert v A ∪ (∅ : Finset _) by simp [ta,ht.symm])]
  simp only [l] at e
  rw [e]

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y) (_ta : t ∉ A) (tb : t ∉ B)
    (hd : dropB G t y v A B) (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  unfold score
  rw [union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  simp only [inner_sum,condEq M.joint (show v ∉ A ∪ (∅ : Finset _) by simp [ha]) z,
    ← mul_sum]
  congr 1
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  let u := Function.update z t w
  simp only [Function.update_comm ht,insert_comm t v,
    condEq M.joint (show v ∉ {t} ∪ (∅ : Finset _) by simp [ht]),
    mul_right_comm _ (cond M.joint {t} ∅ _),← sum_mul]
  congr 1
  rcases hd with h|⟨h,k⟩
  · simp only [← singleton_union v,markov hG M h,condEq M.joint (show v ∉ {y} ∪ insert t B by simp [ht,hb,hy])]
    rw [← sum_mul]
    congr 1
    simpa only [singleton_union] using sumCond M (A := B) (D := insert t A) (c := v)
      (by simp [ht,hb,ha]) u
  have e (d : Fin (card v)) :
      cond M.joint (insert v B) (insert t A) (Function.update u v d) =
      cond M.joint B (insert t A) u * cond M.joint {v} (insert t B) (Function.update z v d) := by
    rw [← singleton_union v,condChain,union_comm B,markov hG M k.symm,← singleton_union t B,
      markov hG M h.symm,condEq M.joint (show v ∉ B ∪ insert t A by simp [ht,hb,ha])]
    unfold u
    rw [Function.update_comm ht.symm,condEq M.joint (show t ∉ {v} ∪ B by simp [ht.symm,tb])]
  simp only [show Function.update z t w = u from rfl,e,mul_assoc,← mul_sum]
  have ee := eliminatePair M (A := ∅) (D := insert t B) (Y := {y}) (E := insert t B)
    (c := v) (by simp [ht,hb]) (by simp [hy,ht,hb]) (.inr (by simp)) z
  have one : cond M.joint ∅ (insert t B) z = 1 := by simp [cond,div_self (massPos M _ _)]
  rw [one,one_mul,insert_empty] at ee
  rw [ee]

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
    DSep G (R 3) {v} (insert t (R 2 \ {v})) ∨ DSep G {t} {v} (R 2 \ {v}) := by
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
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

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
  simp [D,dropB, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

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
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) (fun h => hta (mem_sdiff.mp h).1) htb ((dropA_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delB hG M (disjoint_left.mp hab.symm hv) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) hta (fun h => htb (mem_sdiff.mp h).1) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

private def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G B {v} (insert t (A \ {v})) ∧ ¬ DSep G {t} {v} (A \ {v})) ∧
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
      Reduced G t y (R 2) (R 3) → Crit.Pruned C D G R)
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

/- Probability identities and outcome tests. Several lemmas here and in
Adjustment adapt the set arguments of Shape03. In adjusted M B A t the
first set parameter is the set whose law W is evaluated, and the second
is the set summed out. Local names in the test lemmas follow that order. -/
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
    ∑ w ∈ off (A ∪ B) z, cond P A ∅ w * inner P t A B w = 1 := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) (Z) : cond P ∅ Z w = 1 := by
      simp only [cond, empty_union]
      exact div_self (marg_pos (fun v => (hp v).le) _ (hp w)).ne'
    simp only [inner_sum, he, one_mul, union_empty,
      sum_cond_one P (notMem_empty t) _ (marg_pos (fun v => (hp v).le) _ (hp _)),mul_one]
    clear hab
    induction A using Finset.induction_on with
    | empty => simp [off_empty,he]
    | @insert v A hv ih =>
      rw [sum_off_insert hv]
      simp only [sum_cond_added P A ∅ hv (notMem_empty v)]
      exact ih (fun h => ha (mem_insert_of_mem h))
  | @insert v B hv ih =>
    rw [disjoint_insert_right] at hab
    have hvt : v ≠ t := by rintro rfl; exact tb (mem_insert_self _ _)
    rw [union_insert, sum_off_insert (by simp [hv,hab.1])]
    refine Eq.trans ?_ (ih (fun h => tb (mem_insert_of_mem h)) hab.2)
    apply sum_congr rfl; intro w _
    simp only [const_cond P hab.1 (notMem_empty v), ← mul_sum,inner_sum]
    congr 1
    rw [sum_comm]
    simp only [Function.update_comm hvt, const_cond P (show v ∉ ({t} : Finset _) by simp [hvt]) (notMem_empty v),
      ← sum_mul,sum_cond_added P B (insert t A) hv (by simp [hvt,hab.1])]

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
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
      (inner (wide M).joint t A B z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
      (inner M.joint t A B z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let h := (r (B ∪ insert t A) / r (insert t A)) * (r {t} / r ∅) * (tagSet ({t} : Finset _)ᶜ).card
  let c := (r A / r ∅) * h * (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]

  have wi (z : Scene n m) : inner (wide M).joint t A B z = h * inner M.joint t A B (core ∘ z) := by
    unfold inner h
    rw [mul_assoc _ ((tagSet ({t} : Finset _)ᶜ).card : ℝ),← expand_off,mul_sum]
    apply sum_congr rfl
    intro w _
    rw [wc,wc,union_empty]; ring
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
        (inner (wide M).joint t A B z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
        (inner M.joint t A B z * g z) := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [wc,wi,union_empty]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,weight_sum _ (joint_pos _) ha tb hab] at one
  rw [expand,← one,one_mul]

private theorem wvalid (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (inner M.joint t (R 2) (R 3) z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 3)) z / marg M.joint (insert t (R 3)) z))) =
      ∑ w, g (w y) * M.doJoint {t} x w := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
        (inner M.joint t (R 2) (R 3) z *
          (marg M.joint (insert y (insert t (R 3))) (Function.update z y v) /
            marg M.joint (insert t (R 3)) z))) =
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
      rw [cm (R 2) _ (by simp [ya]),innerEq _ (by simp [ya,yb]) ty.symm]
      simp only [cond]
      rw [← insert_eq, marg_congr M.joint (insert t (R 3)) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi (by simp [yb,Ne.symm ty])) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g (by simp [yb,Ne.symm ty]) z, sum_div, mul_sum, mul_sum]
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
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (inner M.joint t (R 2) (R 3) z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 3)) z /
        marg M.joint (insert t (R 3)) z))) =
      0 := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 3)) z
  let goal := (0:ℝ)
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 3)) z = (1-s)^H.card * q z := by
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
  let Z := (∀ i, Fin (card i)) × Fin (card t)
  let u (z : Z) := Function.update z.1 t z.2
  let numer (z : Z) (s : ℝ) :=
    marg (P s) (a ∪ ∅) z.1 * ((marg (P s) (b ∪ insert t a) (u z) * marg (P s) ({t} ∪ ∅) (u z)) * q z.1)
  let denom (z : Z) (s : ℝ) :=
    marg (P s) ∅ z.1 * ((marg (P s) (insert t a) (u z) * marg (P s) ∅ (u z)) * marg (P s) (insert t b) z.1)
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
      numer z s / denom z s = cond (P s) a ∅ z.1 *
        ((cond (P s) b (insert t a) (u z) * cond (P s) {t} ∅ (u z)) * (q z.1 / marg (P s) (insert t b) z.1)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ (off (a ∪ b) x ×ˢ univ), numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol_mul (pol _ _) (pol _ _)) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv N g x
      subst D; rw [he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum,sum_product]
      apply sum_congr rfl
      intro z _
      rw [inner_sum,sum_mul,mul_sum]
      apply sum_congr rfl
      intro j _
      rw [frac,signed]
      dsimp only [a,b,u]
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  rw [sum_product] at h
  simp only [frac,ep,u] at h
  simp only [inner_sum,sum_mul,mul_sum]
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
    (N : Group3 G (insert t (R 3)) t y) (ht : t ∈ N.H)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ insert t (R 3) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (inner M.joint t (R 2) (R 3) z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 3)) z /
        marg M.joint (insert t (R 3)) z))) =
      0 := by
  classical
  obtain ⟨_,ta,_,_,ya,ab⟩ := apart hr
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 3)) v = 0 := by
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
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 3)) u / marg (wide M).joint (insert t (R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 3)) (core ∘ u) / marg M.joint (insert t (R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 3)) v /
    marg M.joint (insert t (R 3)) v),zx] at e
  exact e

private noncomputable def adjusted (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t : Fin n) (x : Vec n m) :=
  ∑ z ∈ off B x, cond M.joint B ∅ z * inner M.joint t B A z

private noncomputable def left3 (H A B : Finset (Fin n)) (t : Fin n) (P : Test G) :=
  ∑ z ∈ off (B ∪ A) P.x, cond P.M.joint B ∅ z * (inner P.M.joint t B A z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (insert t A) z / marg P.M.joint (insert t A) z))

private theorem pair3 (P Q : Test G) (H : Finset (Fin n)) :
    left3 H A B t (pairTest P Q) = left3 H A B t P * left3 H A B t Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint B ∅ z * (inner U.M.joint t B A z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (insert t A) z / marg U.M.joint (insert t A) z))
  have e (U : Test G) : left3 H A B t U = marg (f U) (B ∪ A)ᶜ U.x := by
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

  have inn (w : Fin n → Zip P.k Q.k) :
      inner (pairTest P Q).M.joint t B A w =
      inner P.M.joint t B A (fstV w) * inner Q.M.joint t B A (sndV w) := by
    have e (U : Test G) (v) : inner U.M.joint t B A v =
        marg (fun z => cond U.M.joint A (insert t B) z * cond U.M.joint {t} ∅ z)
          ({t} : Finset _)ᶜ v := by simp [inner,marg,off]
    rw [e,e,e,← zipSum]
    refine congrArg (fun f => marg f _ w) (funext fun z => ?_)
    simp only [cond,mv,← div_mul_div_comm]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,inn,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

private def Silent (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Center P a → left3 H A B t P = 0


theorem hasSilent (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 3)) t y) (ht : t ∈ N.H) :
    ∃ a ∈ N.H ∩ R 3, Silent G N.H (R 3) (R 2) t a := by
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
  let L := left3 (G := G) N.H (R 3) (R 2) t
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 3) :
      ∃ Q : Test G, L Q ≠ 0 ∧ (∀ a ∈ S, Center Q a) ∧ Center Q t := by
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨P,?_,by simp,pc⟩
      have eq : L P = 1 := by
        have h (z : Fin n → Fin 2) (hz : z ∈ off (R 2 ∪ R 3) P.x) :
            marg (fun w => P.M.joint w * ∏ i ∈ N.H, P.K i w) (insert t (R 3)) z =
              marg P.M.joint (insert t (R 3)) z := by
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
  simp only [left3,P,val,mul_one,div,weight_sum _ (joint_pos M) tb ht hab.symm] at h0
  exact one_ne_zero h0

private noncomputable def ratio3 (M : Model G (fun _ => Fin m))
    (A B : Finset (Fin n)) (t a : Fin n) (x : Vec n m) :=
  adjusted M A B t x * (marg (M.doJoint {a} x) (insert t A) x / marg M.joint (insert t A) x)

private theorem evalRatio3 (ha : a ∈ A) (ab : Disjoint A B) (_at : t ∉ A) (tb : t ∉ B)
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (hu : ∀ i ∉ A, u i = x i) :
    (∑ z ∈ off (B ∪ A) x, cond M.joint B ∅ z * (inner M.joint t B A z *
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
  have sub : off B u ⊆ off (B ∪ A) x := by
    rw [union_comm]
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
    rw [union_comm B A] at hz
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
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (inner M.joint t (R 2) (R 3) z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 3)) z /
        marg M.joint (insert t (R 3)) z))) =
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 3)) z
  let goal := ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 3)) z = (1-s)^H.card * q z := by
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
  let Z := (∀ i, Fin (card i)) × Fin (card t)
  let u (z : Z) := Function.update z.1 t z.2
  let numer (z : Z) (s : ℝ) :=
    marg (P s) (a ∪ ∅) z.1 * ((marg (P s) (b ∪ insert t a) (u z) * marg (P s) ({t} ∪ ∅) (u z)) * q z.1)
  let denom (z : Z) (s : ℝ) :=
    marg (P s) ∅ z.1 * ((marg (P s) (insert t a) (u z) * marg (P s) ∅ (u z)) * marg (P s) (insert t b) z.1)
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
      numer z s / denom z s = cond (P s) a ∅ z.1 *
        ((cond (P s) b (insert t a) (u z) * cond (P s) {t} ∅ (u z)) * (q z.1 / marg (P s) (insert t b) z.1)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ (off (a ∪ b) x ×ˢ univ), numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol_mul (pol _ _) (pol _ _)) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol_mul (pol _ _) (pol _ _)) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le
      have eq := wvalid hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [← eq,mul_sum,sum_product]
      apply sum_congr rfl
      intro z _
      rw [inner_sum,sum_mul,mul_sum]
      apply sum_congr rfl
      intro j _
      rw [frac,signed]
      dsimp only [a,b,u]
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  rw [sum_product] at h
  simp only [frac,ep,u] at h
  simp only [inner_sum,sum_mul,mul_sum]
  exact h

theorem fullIdentity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 3)) t y) (ht : t ∉ N.H)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ insert t (R 3) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (inner M.joint t (R 2) (R 3) z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 3)) z /
        marg M.joint (insert t (R 3)) z))) =
      ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w := by
  classical
  obtain ⟨_,ta,_,_,ya,ab⟩ := apart hr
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
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 3)) v = 0 := by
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
      marg (fun w => (wide M).joint w * k (core ∘ w)) (insert t (R 3)) u / marg (wide M).joint (insert t (R 3)) u =
        marg (fun w => M.joint w * k w) (insert t (R 3)) (core ∘ u) / marg M.joint (insert t (R 3)) (core ∘ u) := by
    have h := wide_marg M (insert t (R 3)) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio,projected_do hG] at e
  rw [projected_adjust M z ta (apart hr).2.2.1 ab (fun v => marg (fun w => M.joint w * k w) (insert t (R 3)) v /
    marg M.joint (insert t (R 3)) v),zx] at e
  exact e

private theorem fullTensor (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 3)) t y) (ht : t ∉ N.H)
    (hn : ∀ a ∈ N.H ∩ R 3, ¬ Silent G N.H (R 3) (R 2) t a)
    (P : Test G) :
    left3 N.H (R 3) (R 2) t P =
      rhsV N.H {t} P := by
  let L := left3 (G := G) N.H (R 3) (R 2) t
  let J := rhsV (G := G) N.H {t}
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ R 3) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Center Q a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (insert t (R 3)) x / marg P.M.joint (insert t (R 3)) x = 1 :=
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
  have ok (U : Test G) (c : ∀ a ∈ N.H ∩ R 3, Center U a) : L U = J U :=
    fullIdentity hG hr hv N ht U.M U.x U.K U.loc U.bd
      (fun i hi ha => c i (mem_inter.mpr ⟨hi,(mem_insert.mp ha).resolve_left (fun h => ht (h ▸ hi))⟩))
  have e := ok (pairTest P Q) fun a ha => pair_center P Q a (Or.inr (cq a ha))
  have eq := ok Q cq
  unfold L J at e eq
  rw [pair3,pair_rhs,← eq] at e
  exact mul_right_cancel₀ nq e


end Obstacles
section Alternatives
variable {n m : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y a : Fin n} {A B H : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

private theorem sepOne (hg : Acyclic G) {X Y Z : Finset (Fin n)}
    (h : ∀ i ∈ X, ∀ j ∈ Y, DSep G {i} {j} Z) : DSep G X Y Z := by
  apply Binary.complete hg
  intro i hi j hj M
  have e := markov hg M (h _ hi _ hj) (Binary.nil _)
  rw [cond,cond,div_eq_div_iff (massPos M _ _) (massPos M _ _),singleton_union,singleton_union,
    singleton_union] at e
  exact sub_eq_zero.mpr e

theorem anyGroup    (hr : Binding R t y) (red : Reduced G t y (R 2) (R 3)) :
    ∃ N : Group3 G (insert t (R 3)) t y,
      (∀ a ∈ R 3, ∃ c ∈ N.H, a ∈ insert c (G c)) ∧
      (∀ c ∈ N.H, ∀ i ∈ G c, i ∉ insert t (R 3) → i ∈ N.H) ∧
      (t ∉ N.H → DSep (under G {t}) {y} {t} (R 3)) := by
  classical
  let A := insert t (R 3)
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

  obtain ⟨ty,_,ta,_,ya,_⟩ := apart hr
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

    rw [show A \ {a} = insert t (R 3 \ {a}) by ext; simp [A]; grind]
    exact fun h => red.2 _ ha (.inl h)
  intro nt
  apply sep_coloring (fun i => i ∈ H) (by simpa using ym) (by simpa using nt)
  rw [union_assoc, singleton_union, singleton_union]
  intro c hc i hi ni j hj nj
  have cu : c ∈ U := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨v,hv,reaches_sub (sub_under _ _) p⟩
  have step (k) (hk : k ∈ insert c (under G {t} c)) (nk : k ∉ R 3) : k ∈ H ↔ c ∈ H := by
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact edge cu (mem_sdiff.mp e).1 (by simp [A,nk,show k ≠ t by simpa using (mem_sdiff.mp e).2])
  exact (step _ hi ni).trans (step _ hj nj).symm

end Alternatives
section Finale
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B J : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}
variable {card : Fin n → ℕ}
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

private theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim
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


end Finale
private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)


/- Vary one conditional probability table along a line. After multiplying
out the denominators the model identities hold as polynomial identities.
The determinant tests below distinguish the denominator for one assignment
from those for other assignments. All sampling arguments use positive
models. Normal tables with zeros enter only through polynomial identities. -/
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


private noncomputable def det (B : Finset (Fin n)) (x : Vec n m) (P Q : Tables n m)
    (f : Tables n m → ℝ) :=
  f P * marg (law Q) B x - f Q * marg (law P) B x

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

end Pole
namespace Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t y a d : Fin n} {A B J X Z V S U : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}


/- The comparison in Balance changes a single coordinate of B. S and U
allow both the marginal identity for W and the identity obtained by
omitting the local factor of that coordinate from the joint law. -/
private def Balance (G : Graph (Fin n)) (A B S U : Finset (Fin n)) (t a : Fin n) :=
  ∀ (m : ℕ) (M : Model G (fun _ => Fin m)) (x u : Vec n m),
    (∀ i, i ≠ a → u i = x i) →
    adjusted M B A t x * marg (skipLaw a M.cpt) U x * marg M.joint S u =
    adjusted M B A t u * marg (skipLaw a M.cpt) U u * marg M.joint S x

private theorem offUpdate {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] {B : Finset ι} {y : ι}
    (hy : y ∉ B) (x : ∀ i, W i) (u : W y) (k : (∀ i, W i) → ℝ) :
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

private theorem flat (hg : Acyclic G) (ht : t ∉ A) (M : Model G (fun _ => Fin m))
    (B : Finset (Fin n)) (x : Vec n m) :
    adjusted M B A t x =
    ∑ z ∈ off (insert t A) x, marg M.joint A z * marg M.joint {t} z *
      marg M.joint (B ∪ insert t A) z / marg M.joint (insert t A) z := by
  rw [adjusted,sum_off_insert ht]
  refine sum_congr rfl fun z _ => ?_
  rw [inner_sum,mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have h (w) : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hg]
  rw [marg_congr M.joint A (z := Function.update z t v) (z' := z)
    (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _)]
  simp only [cond,h,union_empty,div_one]
  ring

private noncomputable def residue (A B S U : Finset (Fin n)) (t a : Fin n) (j : Fin m)
    (x u : Vec n m) (P Q : Tables n m) :=
  let V := insert t A
  let D := det V x P Q
  D (fun R => marg (law R) A x) * D (fun R => marg (law R) {t} x) *
    D (fun R => marg (law R) (B ∪ V) x) * D (fun R => marg (skipLaw a R) U (Function.update x t j)) *
    D (fun R => marg (law R) S (Function.update u t j))

private theorem resAlg (A B S U : Finset (Fin n)) (t a : Fin n) (j : Fin m) (x u : Vec n m) :
    DuoAlg (residue A B S U t a j x u) := by
  have h (f : Tables n m → ℝ) (hf : Algebraic f) : DuoAlg (fun P Q => det (insert t A) x P Q f) :=
    duoSub (duoMul (show DuoAlg (fun P _ => f P) from fun _ _ _ _ => hf _ _) (duoRight _ _))
      (duoMul (show DuoAlg (fun _ Q => f Q) from fun _ _ _ _ => hf _ _) (duoLeft _ _))
  exact duoMul (duoMul (duoMul (duoMul (h _ (alg_margin _ _)) (h _ (alg_margin _ _)))
    (h _ (alg_margin _ _))) (h _ (skip_alg _ _ _))) (h _ (alg_margin _ _))

private theorem isolate (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (st : Balance G A B S U t a) (M N : Model G (fun _ => Fin m)) (tw : Twin t M.cpt N.cpt)
    (j : Fin m) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (neq : marg M.joint (insert t A) x ≠ marg N.joint (insert t A) x)
    (dist : ∀ z ∈ (off (insert t A) x).erase x,
      marg M.joint (insert t A) x * marg N.joint (insert t A) z -
      marg M.joint (insert t A) z * marg N.joint (insert t A) x ≠ 0) :
    residue A B S U t a j x u M.cpt N.cpt = residue A B S U t a j u x M.cpt N.cpt := by
  classical
  let V := insert t A
  let p := marg M.joint
  let l := marg N.joint
  let v (z : Vec n m) := Function.update z a (u a)
  let r (S z s) := blend s (p S z) (l S z)
  let k (z : Vec n m) (s : ℝ) := blend s (marg (skipLaw a M.cpt) U z)
    (marg (skipLaw a N.cpt) U z)
  let d (z : Vec n m) := r V z
  let f (z w i : Vec n m) (s : ℝ) :=
    r A z s * r {t} z s * r (B ∪ V) z s * k (Function.update w t j) s * r S (Function.update i t j) s
  let g (z : Vec n m) (s : ℝ) := f z x u s - f (v z) u x s
  have av : a ∉ V := by simp [V,at',na]
  have vx : v x = u := by
    funext i
    by_cases h : i = a
    · simp [v,h]
    exact (Function.update_of_ne h _ _).trans (e i h).symm
  have step (s) (ps : 0 < s) (ls : s < 1) :
      (∑ z ∈ off V x, g z s / d z s) = 0 := by
    let W := mixedTable M N t s ps.le ls.le
    have eq (S z) : marg W.joint S z = r S z s := by rw [mixedLaw M N t _ _ _ tw,margBlend]
    have ks (z) : marg (skipLaw a W.cpt) U z = k z s := by
      rw [mixedSkip M N tw at'.symm,margBlend]
    have q := st m W (Function.update x t j) (Function.update u t j) (by
      intro i hi; by_cases it : i = t
      · simp [it]
      simp [Function.update_of_ne it,e i hi])
    rw [flat hg ht,flat hg ht] at q
    have offe (z : Vec n m) : off V (Function.update z t j) = off V z := by
      ext w; simp only [off,mem_filter]; refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne (show i ≠ t by rintro rfl; exact hi (mem_insert_self _ _))]
    simp only [← show V = insert t A from rfl,offe,← vx] at q
    unfold v at q
    rw [offUpdate av] at q
    simp only [sum_mul,eq,ks] at q
    simp only [show Function.update x a (u a) = u from vx] at q
    rw [← sub_eq_zero,← sum_sub_distrib] at q
    refine Eq.trans ?_ q
    apply sum_congr rfl
    intro z hz
    have dv : r V (Function.update z a (u a)) s = d z s := by
      rw [← eq,marg_congr W.joint V (z' := z) (fun i hi => Function.update_of_ne
        (ne_of_mem_of_not_mem hi av) _ _),eq]
    dsimp only [g,f,v]
    change _ = _ - _ / r V (Function.update z a (u a)) s * _ * _
    rw [dv]
    unfold d V
    ring
  have lin (r w : ℝ) : Pol (fun z => blend z r w) := by
    refine ⟨1,fun _ => ⟨_,deg_const 0 (w-r),?_⟩⟩
    intro z; unfold blend; ring
  have df (z w j) : Pol (f z w j) :=
    pol_mul (pol_mul (pol_mul (pol_mul (lin _ _) (lin _ _)) (lin _ _)) (lin _ _)) (lin _ _)
  have gp (z) : Pol (g z) := by
    have neg := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) (df (v z) u x)
    simpa only [g,sub_eq_add_neg,neg_one_mul] using pol_add (df z x u) neg
  let c := l V x - p V x
  have cn : c ≠ 0 := sub_ne_zero.mpr neq.symm
  let b := -p V x / c
  have scale (i j : ℝ) : blend b i j * c = i * l V x - j * p V x := by
    rw [blend,add_mul,mul_right_comm (1-_) i,mul_right_comm b j,sub_mul,
      one_mul,show b*c = -p V x from div_mul_cancel₀ _ cn]
    unfold c; ring
  have db : d x b = 0 := by
    apply mul_right_cancel₀ cn
    unfold d r; rw [zero_mul,scale,mul_comm (l V x),sub_self]
  have ne (z) (hz : z ∈ (off V x).erase x) : d z b ≠ 0 := by
    intro zero
    apply dist z hz
    change p V x * l V z - p V z * l V x = 0
    have eq := scale (p V z) (l V z)
    rw [show blend b (p V z) (l V z) = 0 from zero,zero_mul] at eq
    linarith
  have zero := single_pole _ g d gp (fun _ => lin _ _)
    (fun z _ s ps ls => (add_pos (mul_pos (sub_pos.mpr ls) (positive_margin M _ _))
      (mul_pos ps (positive_margin N _ _))).ne') step x (by simp [off]) b db ne
  unfold g at zero
  rw [vx,sub_eq_zero] at zero
  have de (w : Vec n m) (he : ∀ i ∈ V, w i = x i) (F : Tables n m → ℝ) :
      det V w M.cpt N.cpt F = blend b (F M.cpt) (F N.cpt) * c := by
    rw [scale]
    unfold det
    rw [marg_congr _ _ he,marg_congr (law M.cpt) _ he]
    rfl
  have ue : ∀ i ∈ V, u i = x i := fun i hi => e _ (ne_of_mem_of_not_mem hi av)
  unfold residue
  simp only [show insert t A = V from rfl,de x (fun _ _ => rfl),de u ue]
  change r A x b * c * (r {t} x b * c) * (r (B ∪ V) x b * c) * (k (Function.update x t j) b * c) * (r S (Function.update u t j) b * c) =
    r A u b * c * (r {t} u b * c) * (r (B ∪ V) u b * c) * (k (Function.update u t j) b * c) * (r S (Function.update x t j) b * c)
  unfold f at zero
  linarith only [congrArg (· * c^5) zero]

private theorem unsafeWitness (h : ¬ Safe G t X Z) (hm : 3 ≤ m) (x : Vec n m) :
    ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin t P Q ∧
      marg (law P) (X ∪ Z) x * marg (law Q) Z x -
      marg (law Q) (X ∪ Z) x * marg (law P) Z x ≠ 0 := by
  let u : Vec n m := fun i => if i ∈ Z then x i else (distinct_color hm (x i) (x i)).choose
  let v : Vec n m := fun i => (distinct_color hm (x i) (u i)).choose
  obtain ⟨P,Q,np,nq,tw,px,qu,_,q⟩ := pairedSupport h x u v
    (fun i => (distinct_color hm _ _).choose_spec)
    (fun i hi => by unfold u; rw [ite_eq_right hi]; exact (distinct_color hm _ _).choose_spec.1.symm)
  refine ⟨P,Q,np,nq,tw,?_⟩
  rw [q x (fun _ _ => rfl) (fun _ _ => Or.inl rfl),zero_mul,sub_zero,
    marg_congr (law Q) Z (z := x) (z' := u) (fun i hi => (ite_eq_left hi).symm)]
  exact (mul_pos (normal_law np px _) (normal_law nq qu _)).ne'

private theorem force_res (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (st : Balance G A B S U t a)
    (rd : ∀ i ∈ insert t A, ¬ Safe G t {i} (insert t A \ {i}))
    (hm : 3 ≤ m) (j : Fin m) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (P Q : Tables n m) (np : Normal G P) (nq : Normal G Q) (tw : Twin t P Q) :
    residue A B S U t a j x u P Q = residue A B S U t a j u x P Q := by
  let V := insert t A
  let f (z : Vec n m) (P Q : Tables n m) :=
    if z = x then marg (law P) V x - marg (law Q) V x
    else marg (law P) V x * marg (law Q) V z - marg (law P) V z * marg (law Q) V x
  apply sub_eq_zero.mp
  apply duoForce (G := G) (d := t) (by omega : 0 < m) (off V x) f _ _
    (fun P Q => residue A B S U t a j x u P Q - residue A B S U t a j u x P Q)
    (duoSub (resAlg A B S U t a j x u) (resAlg A B S U t a j u x)) _ P Q np nq tw
  · intro z
    unfold f
    by_cases hz : z = x
    · simp only [ite_eq_left hz]
      exact duoSub (duoLeft _ _) (duoRight _ _)
    simp only [ite_eq_right hz]
    exact duoSub (duoMul (duoLeft _ _) (duoRight _ _)) (duoMul (duoLeft _ _) (duoRight _ _))
  · intro z hz
    by_cases ne : z = x
    · subst z
      let u : Vec n m := fun i => (distinct_color hm (x i) (x i)).choose
      let v : Vec n m := fun i => (distinct_color hm (x i) (u i)).choose
      obtain ⟨L,N,nl,nn,ln,px,_,zero,_⟩ := pairedSupport (rd t (mem_insert_self _ _)) x u v
        (fun i => (distinct_color hm _ _).choose_spec) (fun i _ => (distinct_color hm _ _).choose_spec.1.symm)
      refine ⟨L,N,nl,nn,ln,?_⟩
      have zn : marg (law N) V x = 0 := by
        rw [marg_eq_agree]
        exact sum_eq_zero fun w hw => prod_eq_zero (mem_univ t)
          ((congrArg (N t w) (mem_agree.mp hw _ (mem_insert_self _ _))).trans (zero (by simp) w))
      simp only [f,ite_true,zn,sub_zero]
      exact (normal_law nl px V).ne'
    simp only [f,ite_eq_right ne]
    exact distinguishD hm rd x z (mem_erase.mpr ⟨ne,hz⟩)
  intro M N mn h
  refine sub_eq_zero.mpr (isolate hg ht at' na st M N mn j x u e ?_ ?_)
  · have g := h x (by simp [off])
    simp only [f,ite_true,ne_eq,sub_eq_zero] at g
    exact g
  intro z hz
  have g := h z (mem_of_mem_erase hz)
  simp only [f,ite_eq_right (ne_of_mem_erase hz)] at g
  exact g

private theorem detAlg (V : Finset (Fin n)) (x : Vec n m)
    (f : Tables n m → ℝ) (hf : Algebraic f) : DuoAlg (fun P Q => det V x P Q f) :=
    duoSub (duoMul (show DuoAlg (fun P _ => f P) from fun _ _ _ _ => hf _ _) (duoRight _ _))
      (duoMul (show DuoAlg (fun _ Q => f Q) from fun _ _ _ _ => hf _ _) (duoLeft _ _))

private theorem nonzero (ht : t ∉ A) (_at' : a ≠ t)
    (ha : ¬ Safe G t A {t}) (hb : ¬ Safe G t B (insert t A))
    (S U : Finset (Fin n)) :
    ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin t P Q ∧
      residue A B S U t a (1 : Fin 4) (fun _ => 0) (fun _ => 0) P Q ≠ 0 := by
  let x : Vec n 4 := fun _ => 0
  let u := Function.update x t (1 : Fin 4)
  let V := insert t A
  let F (i : Fin 5) (P : Tables n 4) := match i with
    | 0 => marg (law P) A x
    | 1 => marg (law P) {t} x
    | 2 => marg (law P) (B ∪ V) x
    | 3 => marg (skipLaw a P) U u
    | 4 => marg (law P) S u
  have alg (i) : Algebraic (F i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact alg_margin _ _
    · exact alg_margin _ _
    · exact alg_margin _ _
    · exact skip_alg _ _ _
    · exact alg_margin _ _
  let f (i : Fin 5) (P Q : Tables n 4) := det V x P Q (F i)
  have wit (i) : ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin t P Q ∧ f i P Q ≠ 0 := by
    let L (w : Vec n 4) : Tables n 4 := fun i _ j => if j = w i then 1 else 0
    have norm (w) : Normal G (L w) := by
      refine ⟨fun _ _ _ _ => rfl,?_,?_⟩
      · intros; unfold L; split <;> norm_num
      · intros; simp [L]
    let P := L x
    let Q := L u
    have np := norm x
    have nq := norm u
    have pq : Twin t P Q := by intro i hi; funext w j; simp [P,Q,L,u,Function.update_of_ne hi]
    have px : 0 < law P x := by simp [law,P,L]
    have qz : 0 < law Q u := by simp [law,Q,L]
    have qt (w) : Q t w (x t) = 0 := by simp [Q,L,x,u]
    have q0 : marg (law Q) V x = 0 := by
      rw [marg_eq_agree]
      exact sum_eq_zero fun w hw => prod_eq_zero (mem_univ t)
        ((congrArg (Q t w) (mem_agree.mp hw _ (mem_insert_self _ _))).trans (qt w))
    have easy (i) (e : 0 < F i Q) : ∃ L N, Normal G L ∧ Normal G N ∧ Twin t L N ∧ f i L N ≠ 0 := by
      refine ⟨P,Q,np,nq,pq,?_⟩
      simp only [f,det,q0,mul_zero,zero_sub,neg_ne_zero]
      exact (mul_pos e (normal_law np px V)).ne'
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · refine easy 0 ?_
      change 0 < marg (law Q) A x
      rw [marg_congr (law Q) A (z' := u) (fun i hi => (Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _).symm)]
      exact normal_law nq qz _
    · obtain ⟨L,N,nl,nn,tw,e⟩ := unsafeWitness ha (by decide) x
      rw [union_comm,singleton_union] at e
      refine ⟨L,N,nl,nn,tw,?_⟩
      change marg (law L) {t} x * marg (law N) V x - marg (law N) {t} x * marg (law L) V x ≠ 0
      unfold V; exact fun r => e (by linarith)
    · exact unsafeWitness hb (by decide) x
    · refine easy 3 ?_
      change 0 < marg (skipLaw a Q) U u
      apply marg_pos (fun w => prod_nonneg fun i _ => nq.2.1 i w _)
      apply prod_pos
      intro i hi
      -- use full support at the other treatment value
      simp [L]
    · refine easy 4 ?_
      change 0 < marg (law Q) S u
      exact normal_law nq qz _
  obtain ⟨M,N,tw,e⟩ := duoExists (G := G) (d := t) (by decide : 0 < 4) univ f
    (fun i => detAlg V x _ (alg i)) (fun i _ => wit i)
  exact ⟨M.cpt,N.cpt,⟨M.local_,fun _ _ _ => (M.pos _ _ _).le,M.norm⟩,
    ⟨N.local_,fun _ _ _ => (N.pos _ _ _).le,N.norm⟩,tw,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (e 0 (mem_univ _)) (e 1 (mem_univ _)))
      (e 2 (mem_univ _))) (e 3 (mem_univ _))) (e 4 (mem_univ _))⟩

private theorem pointwise (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (st : Balance G A B S U t a)
    (rd : ∀ i ∈ insert t A, ¬ Safe G t {i} (insert t A \ {i}))
    (ha : ¬ Safe G t A {t}) (hb : ¬ Safe G t B (insert t A))
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (j : Fin m) :
    marg M.joint (B ∪ insert t A) x * marg (skipLaw a M.cpt) U (Function.update x t j) *
      marg M.joint S (Function.update u t j) =
    marg M.joint (B ∪ insert t A) u * marg (skipLaw a M.cpt) U (Function.update u t j) *
      marg M.joint S (Function.update x t j) := by
  obtain ⟨P,Q,np,nq,tw,nz⟩ := nonzero ht at' ha hb S U
  have nm : Normal G M.cpt := ⟨M.local_,fun _ _ _ => (M.pos _ _ _).le,M.norm⟩
  obtain ⟨L,N,nl,nn,ln,lp,ls,ns,nq'⟩ := double_table np nm nq nm a tw (fun _ _ => rfl)
  let z : Vec n 4 := fun _ => 0
  let V := insert t A
  let b := zipVal 4 m (1,j)
  have size : 3 ≤ Fintype.card (Fin 4 × Fin m) := by have := j.isLt; simp; omega
  have q := force_res hg ht at' na st rd size b (zipV z x) (zipV z u)
    (fun i hi => by simp [zipV,e i hi]) L N nl nn ln
  let C := residue A B S U t a 1 z z P Q *
    (marg M.joint A x * marg M.joint {t} x * (marg M.joint V x)^5)
  have cp : C ≠ 0 := mul_ne_zero nz
    (mul_ne_zero (mul_ne_zero (massPos M _ _) (massPos M _ _)) (pow_ne_zero _ (massPos M _ _)))
  have up (w : Vec n m) : Function.update (zipV z w) t b =
      zipV (Function.update z t 1) (Function.update w t j) := by
    funext i
    by_cases it : i = t <;> simp [it,zipV,b]
  have fac (p q k d l h : ℝ) : p*k*(q*h)-d*k*(l*h) = (p*q-d*l)*(k*h) := by ring
  have expand (w w' : Vec n m) (hw : ∀ i, i ≠ a → w i = x i) :
      residue A B S U t a b (zipV z w) (zipV z w') L N =
      marg M.joint (B ∪ V) w * marg (skipLaw a M.cpt) U (Function.update w t j) *
        marg M.joint S (Function.update w' t j) * C := by
    have same (X : Finset (Fin n)) (h : a ∉ X) :
        marg (law M.cpt) X w = marg M.joint X x :=
      marg_congr _ _ fun i hi => hw i (ne_of_mem_of_not_mem hi h)
    unfold C
    simp only [residue,det,up,lp,ls,ns,nq',fac,same A na,same {t} (by simp [at']),
      same (insert t A) (by simp [na,at'])]
    change _ = marg (law M.cpt) (B ∪ insert t A) w * _ *
      marg (law M.cpt) S (Function.update w' t j) * _
    unfold V
    simp only [pow_succ,pow_zero]; ac_rfl
  rw [expand _ _ (fun _ _ => rfl),expand _ _ e] at q
  exact mul_right_cancel₀ cp q

private theorem conclude (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (ab : Disjoint A B) (tb : t ∉ B) (ba : a ∈ B) (ss : S ⊆ insert t B) (us : U ⊆ insert t B)
    (st : Balance G A B S U t a)
    (rd : ∀ i ∈ insert t A, ¬ Safe G t {i} (insert t A \ {i}))
    (ha : ¬ Safe G t A {t}) (hb : ¬ Safe G t B (insert t A)) :
    DSep G (insert t A) {a} (B \ {a}) := by
  apply sepOne hg
  intro i hi l hl
  have := mem_singleton.mp hl; subst l
  rw [← erase_eq]
  have dis := disjoint_insert_left.mpr ⟨tb,ab⟩
  let x := Binary.nil (Fin n)
  let u := Function.update x a 1
  refine Binary.distinguish hg (disjoint_left.mp dis hi) ba (z := u) (by simp [u]) ?_
  intro M
  let L (z w : Vec n 2) := marg (skipLaw a M.cpt) U (Function.update z t 0) *
      marg M.joint S (Function.update w t 0)
  have pos (z w) : 0 < L z w :=
    mul_pos (marg_pos (fun _ => prod_nonneg fun _ _ => (M.pos _ _ _).le) _
      (prod_pos fun _ _ => M.pos _ _ _)) (positive_margin M _ _)
  have reduce (D E : Finset (Fin n)) (dv : D ⊆ insert t A) (de : Disjoint D E)
      (eq : D ∪ E = B ∪ insert t A) :
      marg M.joint E x * L x u = marg M.joint E u * L u x := by
    have ad : a ∉ D := fun h => disjoint_left.mp dis (dv h) ba
    rw [← sumMargSet _ de,← sumMargSet M.joint de u,eq,show u = Function.update x a 1 from rfl,
      offUpdate ad,sum_mul,sum_mul]
    refine sum_congr rfl fun z hz => ?_
    let w := Function.update z a 1
    have e (b) (h : b ∈ insert t B) : Function.update z t 0 b = Function.update x t 0 b ∧
        Function.update w t 0 b = Function.update u t 0 b := by
      rcases mem_insert.mp h with rfl|h
      · simp
      have be := memOff3 hz b (fun hb => disjoint_left.mp dis (dv hb) h)
      constructor
      · simp [be,ne_of_mem_of_not_mem h tb]
      by_cases aa : b = a <;> simp [w,u,aa,be,ne_of_mem_of_not_mem h tb,at']
    have k := pointwise hg ht at' na st rd ha hb M z w (fun _ h => Function.update_of_ne h _ _) 0
    rw [marg_congr _ U (z := Function.update z t 0) (fun _ h => (e _ (us h)).1),
      marg_congr _ U (z := Function.update w t 0) (fun _ h => (e _ (us h)).2),
      marg_congr _ S (z := Function.update w t 0) (fun _ h => (e _ (ss h)).2),
      marg_congr _ S (z := Function.update z t 0) (fun _ h => (e _ (ss h)).1),
      mul_assoc,mul_assoc (marg _ _ w)] at k
    exact k
  have p := reduce (insert t A) B Subset.rfl dis (union_comm _ _)
  have q := reduce ((insert t A).erase i) (insert i B) (erase_subset _ _)
    (disjoint_insert_right.mpr ⟨notMem_erase _ _,dis.mono_left (erase_subset _ _)⟩)
    (by rw [union_insert,← insert_union,insert_erase hi,union_comm])
  rw [cond,cond,singleton_union,div_eq_div_iff (massPos _ _ _) (massPos _ _ _)]
  apply mul_right_cancel₀ (pos x u).ne'
  rw [mul_right_comm,q,mul_assoc _ (marg _ B x),p]
  ring

end Pole

/- Adjustment facts for arbitrary finite sets. The two consequences used
below are the separation forced by adjustment at a sink and the alternative
separations forced at a terminal member of the adjustment set. -/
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

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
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
  split_ifs <;> simp only [Model.joint,tensor,prod_mul_distrib,mul_zero,zero_mul] <;> first | tauto | ring

end Signed

namespace Signed
open Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable {L Z X Y : Finset ι} {m i j p q : ι}

def Reads (L : Finset ι) (f : (ι → V) → ℝ) := ∀ w z, (∀ i ∈ L, w i = z i) → f w = f z

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem Reads.mono {f : (ι → V) → ℝ} (h : Reads L f) (hs : L ⊆ X) :
    Reads X f := fun w z e => h w z fun _ hi => e _ (hs hi)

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

def modify (D : Device G L V) (_hm : m ∉ L) (hp : G m ⊆ L)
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

omit [DecidableEq V] in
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

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem readLocal (hi : i ∈ L) (a : V → ℝ) : Reads L (fun w => a (w i)) :=
  fun _ _ e => congrArg a (e _ hi)

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem readsMul {a b : (ι → V) → ℝ} (ha : Reads L a) (hb : Reads L b) :
    Reads L (fun w => a w * b w) := fun z w e => congrArg₂ (· * ·) (ha z w e) (hb z w e)

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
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

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
theorem oppLocal (f : V → ℝ) (g : W → ℝ) (hp : p ∈ G m) (hq : q ∈ G m) :
    Reads (G m) (opp f g p q) := fun z w e => by simp [opp,e _ hp,e _ hq]

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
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
  fun _ hi _ hj u => h _ hj _ hi (reverse u)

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

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
theorem scaleBound {f : (ι → V) → ℝ} (hf : ∀ w, |f w| ≤ 2) (s : ℝ)
    (hs : 0 ≤ s) (he : s ≤ 2) (w : ι → V) : |scaling s * f w| < 1 := by
  rw [abs_mul,abs_of_nonneg (show 0 ≤ scaling s by unfold scaling; linarith)]
  unfold scaling
  nlinarith [hf w,abs_nonneg (f w)]

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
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
theorem splitScalar (m p r a b c d s : ℝ) (hs : r*r = 1) (_hp : p ≠ 0)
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
    (f g : (ι → V) → ℝ) (_x : ι → V) (z : ι → V) (u : V) (s : ℝ) :=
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
    (hb : ∀ w, |f w| ≤ 2) (g : V → ℝ) (_hg : Good g) (x : ι → V) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 2),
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
  · simp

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
    (hp : G m ⊆ L) (_hn : m ∉ B) (_ht : m ≠ t) (hy : y ∈ L)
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

section Strong
open Pole Adjustment
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B H : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}
private theorem intoOff {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {x z : ∀ i, V i} {S : Finset ι} (h : ∀ i ∉ S, z i = x i) : z ∈ off S x := mem_filter.mpr ⟨mem_univ _,h⟩


private theorem readB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Group3 G (insert t (R 3)) t y) (ht : t ∉ N.H)
    (cov : ∀ a ∈ R 3, ∃ c ∈ N.H, a ∈ insert c (G c))
    (hn : ∀ a ∈ N.H ∩ R 3, ¬ Silent G N.H (R 3) (R 2) t a)
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M (R 3) (R 2) t x = marg (M.doJoint {t} x) (R 3) x := by
  classical
  obtain ⟨_,ta,_,_,_,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let K (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ B, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i z w) (he : ∀ j ∈ insert i (G i), z j = w j) : K i z = K i w := by
    have e : (∀ j ∈ B, j ∈ insert i (G i) → z j = x j) ↔
        (∀ j ∈ B, j ∈ insert i (G i) → w j = x j) :=
      ⟨fun h j hj ji => (he j ji).symm.trans (h j hj ji),
        fun h j hj ji => (he j ji).trans (h j hj ji)⟩
    simp only [K,e]
  let P : Test G := ⟨m,M,x,K,loc,by intros; unfold K; split_ifs <;> simp⟩
  have val (w) : ∏ i ∈ N.H, K i w = if ∀ i ∈ B, w i = x i then 1 else 0 := by
    split
    · next h => exact prod_eq_one fun i _ => ite_eq_left fun j hj _ => h j hj
    next h =>
      push Not at h
      obtain ⟨i,hi,e⟩ := h
      obtain ⟨c,hc,ic⟩ := cov i hi
      exact prod_eq_zero hc (ite_eq_right fun h => e (h i hi ic))
  have rhs : rhsV N.H {t} P = marg (M.doJoint {t} x) B x := by
    simp only [rhsV,P,val,marg,sum_filter,mul_ite,mul_one,mul_zero]
  rw [← rhs,← fullTensor hg hr hv N ht hn]
  unfold left3 adjusted
  dsimp only [P]
  refine sum_subset (show off A x ⊆ off (A ∪ B) x from fun z hz =>
    intoOff fun i hi => memOff3 hz i (fun h => hi (mem_union_left _ h))) ?_ |>.symm.trans ?_ |>.symm
  · intro z hz nz
    have e : marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t B) z = 0 := by
      rw [marg_eq_agree]
      refine sum_eq_zero fun w hw => ?_
      rw [val,ite_eq_right,mul_zero]
      intro h
      apply nz
      refine intoOff fun i hi => ?_
      by_cases ib : i ∈ B
      · exact (mem_agree.mp hw i (mem_insert_of_mem ib)).symm.trans (h _ ib)
      exact memOff3 hz _ (by simp [hi,ib])
    rw [e,zero_div,mul_zero,mul_zero]
  · apply sum_congr rfl
    intro z hz
    have e : marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t B) z = marg M.joint (insert t B) z := by
      rw [marg_eq_agree,marg_eq_agree]
      refine sum_congr rfl fun w hw => ?_
      rw [val,ite_eq_left,mul_one]
      exact fun i hi => (mem_agree.mp hw _ (mem_insert_of_mem hi)).trans (memOff3 hz _ (disjoint_right.mp ab hi))
    rw [e,div_self (massPos _ _ _),mul_one]

private theorem noForward (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (h : ∀ (M : Model G (fun _ => Fin 2)) (x : Vec n 2),
      adjusted M B A t x = marg (M.doJoint {t} x) B x) :
    t ∉ ancestors G B := by
  intro r
  obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp r
  obtain ⟨M,x,d,w⟩ := binary_copy G t
  let u := Function.update (x 0) t (x 1 t)
  have same : adjusted M B A t u = adjusted M B A t (x 0) := by
    rw [adjusted,adjusted,offUpdate ta]
    simp only [inner_sum,Function.update_idem,const_cond M.joint ta (notMem_empty t)]
  rw [h,h,M.doJoint_congr {t} (x0 := u) (x0' := x 1) (by simp [u])] at same
  have low : (15/16 : ℝ) < marg (M.doJoint {t} (x 0)) B (x 0) := by
    refine (w 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun _ _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {t} (x 1)) (M.sum_doJoint hg _ _)
    B u (x 1) (fun g => d i p ((g _ hi).trans (Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _)).symm) (w 1)
  linarith

private theorem balanced (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (ne : (R 3).Nonempty) :
    ∃ a ∈ R 3, ∃ S U, S ⊆ insert t (R 3) ∧ U ⊆ insert t (R 3) ∧
      Balance G (R 2) (R 3) S U t a := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨N,cov,_,_⟩ := anyGroup hr red
  by_cases mu : ∃ a ∈ N.H ∩ R 3, Silent G N.H (R 3) (R 2) t a
  · obtain ⟨a,ha,h⟩ := mu
    obtain ⟨ah,ha⟩ := mem_inter.mp ha
    have st := silent_stable hg tb ta ab.symm cov ah ha h
    refine ⟨a,ha,_,_,Subset.rfl,Subset.rfl,?_⟩
    intro m M x u e
    have q := st m M x u e
    rw [ratio3,ratio3,← mul_div_assoc,← mul_div_assoc,div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
    rw [skip_eq M (mem_insert_of_mem ha),skip_eq M (mem_insert_of_mem ha)]
    exact q
  have nt : t ∉ N.H := fun h => mu (hasSilent hg hr hv N h)
  push Not at mu
  have w (k : ℕ) (M : Model G (fun _ => Fin k)) := readB hg hr hv N nt cov mu M
  have pre := noForward hg ta tb (w 2)
  obtain ⟨a,ha⟩ := ne
  refine ⟨a,ha,R 3,∅,subset_insert _ _,empty_subset _,?_⟩
  intro m M x u _
  rw [w,w,marg_no_source hg M pre,marg_no_source hg M pre,marg_empty,marg_empty]
  ring

private theorem fromSafe (ht : t ∉ A) (tb : t ∉ B)
    (h : Safe G t B (insert t A)) : DSep (under G {t}) {t} B A := by
  obtain ⟨P,pb,cl,nt⟩ := h
  have al : t ∈ ancestors G (B ∪ insert t A) := ancSelf _ _ (by simp)
  let Q (i) := i = t ∨ ¬ P i
  refine sep_coloring Q (fun i hi => Or.inl (mem_singleton.mp hi)) ?_ ?_
  · intro i hi f
    exact f.elim (ne_of_mem_of_not_mem hi tb) (fun e => e (pb i hi))
  intro c hc i hi ni j hj nj
  have cu : c ∈ ancestors G (B ∪ insert t A) := by
    rw [union_comm {t} B,union_assoc,singleton_union] at hc
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨v,hv,reaches_sub (sub_under _ _) p⟩
  by_cases ct : c = t
  · subst c
    have g (i) (hi : i ∈ insert t (under G {t} t)) (ni : i ∉ A) : Q i := by
      rcases mem_insert.mp hi with rfl|e
      · exact Or.inl rfl
      exact Or.inr (nt al i (mem_insert_of_mem (mem_sdiff.mp e).1)
        (by simp [ni,show i ≠ t by simpa using (mem_sdiff.mp e).2]))
    exact iff_of_true (g _ hi ni) (g _ hj nj)
  have aux (i) (h : i ∈ insert c (under G {t} c)) :
      i ∈ insert c (G c) ∧ i ≠ t := by
    rcases mem_insert.mp h with rfl|h
    · exact ⟨mem_insert_self _ _,ct⟩
    exact ⟨mem_insert_of_mem (mem_sdiff.mp h).1,by simpa using (mem_sdiff.mp h).2⟩
  obtain ⟨ic,it⟩ := aux _ hi
  obtain ⟨jc,jt⟩ := aux _ hj
  simpa [Q,it,jt] using not_congr (cl c cu i ic (by simp [it,ni]) j jc (by simp [jt,nj]))

private theorem incoming (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (pre : t ∉ ancestors G (R 2)) (emp : R 2 ≠ ∅) :
    DSep (under G {t}) {t} (R 3) (R 2) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  by_cases nb : (R 3).Nonempty
  case neg => rw [not_nonempty_iff_eq_empty.mp nb]; exact sepEmpty _ _ _
  have rd (i) (hi : i ∈ R 2) : ¬ Safe G t {i} (insert t (R 2) \ {i}) := by
    rintro ⟨P,pi,cl,no⟩
    have nt := ne_of_mem_of_not_mem hi ta
    have eq : insert t (R 2) \ {i} = insert t (R 2 \ {i}) := by ext; simp; grind
    rw [eq] at cl no
    have e : {i} ∪ insert t (R 2 \ {i}) = insert t (R 2) := by
      rw [union_insert,singleton_union,← erase_eq,insert_erase hi]
    rw [e] at cl no
    apply (red.1 _ hi).2
    apply uncutTreatment hg (fun h => pre (by simpa [singleton_union,← erase_eq,insert_erase hi] using h))
    apply fromSafe (by simp [ta]) (by simp [nt.symm])
    refine ⟨P,pi,?_,?_⟩ <;> rw [e] <;> assumption
  have aa : ¬ Safe G t (R 2) {t} := by
    rintro ⟨P,pa,cl,no⟩
    obtain ⟨i,hi⟩ := ne_empty_iff_nonempty.mp emp
    apply rd i hi
    have sub : {t} ⊆ insert t (R 2) \ {i} := by simp [(ne_of_mem_of_not_mem hi ta).symm]
    have eq : {i} ∪ (insert t (R 2) \ {i}) = insert t (R 2) := by
      rw [singleton_union,← erase_eq,insert_erase (mem_insert_of_mem hi)]
    rw [union_comm,singleton_union] at cl no
    refine ⟨P,by simpa using pa _ hi,?_,?_⟩
    · rw [eq]
      exact fun c hc j hj nj k hk nk => cl c hc j hj (fun e => nj (sub e)) k hk (fun e => nk (sub e))
    rw [eq]
    exact fun h j hj nj => no h j hj (fun e => nj (sub e))
  apply fromSafe ta tb
  by_contra bad
  obtain ⟨a,ha,S,U,ss,us,st⟩ := balanced hg hr hv red nb
  have sep := conclude hg ta (ne_of_mem_of_not_mem ha tb) (disjoint_right.mp ab ha) ab tb ha ss us st
    (fun i hi => by
      rcases mem_insert.mp hi with rfl|hi
      · rintro ⟨P,pi,_,no⟩
        exact no (ancSelf _ _ (by simp)) _ (mem_insert_self _ _) (by simp) (pi _ (mem_singleton_self _))
      exact rd _ hi) aa bad
  apply red.2 _ ha
  exact Or.inr ⟨(sepPart sep.symm (by simp : {t} ⊆ insert t (R 2))).symm,sep⟩

end Strong
section Ad
open Adjustment Adjustment.Signed
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B H : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem sepAdjusted (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (e : DSep G {t} A ∅ ∨ DSep G {t} B A)
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M B A t x = cond M.joint B ∅ x := by
  unfold adjusted
  rcases e with e|e
  · have w := total M (disjoint_singleton_left.mpr tb) (disjoint_empty_right _) x
    rw [← insert_empty_eq,sum_off_insert (notMem_empty _),off_empty,sum_singleton,insert_empty_eq] at w
    rw [← w]
    simp only [inner_sum,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    have h := total M ab (disjoint_singleton_right.mpr ta) (Function.update x t u)
    rw [Pole.offUpdate ta] at h
    rw [union_empty,← h,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have f := markov hg M e.symm (Function.update z t u)
    rw [union_empty,const_cond _ ta (notMem_empty _)] at f
    rw [f,union_comm A {t},singleton_union,cond_congr _ {t} ∅
      (z := Function.update z t u) (z' := Function.update x t u) (by
        intro i hi; simp at hi; simp [hi])]
    ring
  · have h := total M ab (disjoint_empty_right _) x
    rw [← h]
    refine sum_congr rfl fun z hz => ?_
    rw [union_empty]
    congr 1
    have one := weights_one M (disjoint_empty_right ({t} : Finset _)) z
    rw [← insert_empty_eq,sum_off_insert (notMem_empty _),off_empty,sum_singleton,insert_empty_eq] at one
    rw [inner_sum,← mul_one (cond M.joint B A z),← one,mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← singleton_union,markov hg M e.symm,const_cond _ tb ta]

private theorem toAdjust (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (e : DSep G {t} (R 2) ∅ ∨ DSep G {t} (R 3) (R 2)) : Adjust G (R 3) t y := by
  obtain ⟨_,ta,tb,ya,_,ab⟩ := apart hr
  intro V inst dec M x
  let L : SetFormula (Fin n) := .sum (R 3) (.mul (.prob (R 3) ∅) (.prob {y} (R 3 ∪ {t})))
  have h : SetFormula.Valid G (fun _ => Fin (Fintype.card V)) L t y := by
    intro N w
    rw [← hv _ N w,eval_score hr,score,union_comm,splitSum ab.symm]
    simp only [L,SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob]
    refine sum_congr rfl fun z _ => ?_
    rw [union_comm (R 3) {t},singleton_union,← sepAdjusted hg ta tb ab e N z,adjusted,sum_mul]
    refine sum_congr rfl fun v hv => ?_
    rw [cond_congr N.joint {y} (insert t (R 3)) (fixed_off
      (disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr ya,disjoint_insert_right.mpr ⟨ta,ab⟩⟩) hv),
      mul_assoc]
  have q := Relay.changeValid (fun _ => Fintype.equivFin V) h M x
  simp only [SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob] at q
  refine Eq.trans ?_ q
  refine sum_congr rfl fun z _ => ?_
  have k : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint hg]
  simp only [cond,union_empty,k,div_one]

private theorem sinkMarg {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    {G : Graph ι} {t y : ι} (M : Model G (fun _ => V)) (ht : ∀ i, t ∉ G i)
    (ty : t ≠ y) (x : ι → V) : M.effect t y x = marg M.joint {y} x := by
  have eq (P : (ι → V) → ℝ) : marg P {y} x =
      ∑ w ∈ off (({y} : Finset ι)ᶜ.erase t) x, ∑ u, P (Function.update w t u) := by
    rw [← sum_off_insert (notMem_erase _ _),insert_erase (by simp [ty])]
    simp [marg,off]
  rw [Model.effect,eq,eq M.joint]
  refine sum_congr rfl fun w _ => ?_
  have c (i) (u : V) : M.cpt i (Function.update w t u) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (ht i)) _ _
  have p (u : V) : ∏ i ∈ univ.erase t, M.cpt i (Function.update w t u) (Function.update w t u i) =
      ∏ i ∈ univ.erase t, M.cpt i w (w i) :=
    prod_congr rfl fun i hi => by rw [c,Function.update_of_ne (ne_of_mem_erase hi)]
  simp only [Model.doJoint,Model.joint,mem_singleton,forall_eq,Function.update_self,← erase_eq,
    ← mul_prod_erase _ _ (mem_univ t),p]
  simp only [c,← sum_mul,M.norm,one_mul,sum_ite_eq',mem_univ,ite_true]

private theorem adjustSink (hg : Acyclic G) (ht : ∀ i, t ∉ G i) (ty : t ≠ y)
    (tb : t ∉ B) (yb : y ∉ B) (h : Adjust G B t y) : DSep G {t} {y} B := by
  refine nullSep hg (L := univ) (fun _ _ => subset_univ _) (mem_univ _) (mem_univ _)
    (subset_univ _) tb ?_
  intro V _ _ D f hf x
  simp only [gap,mul_sub,sum_sub_distrib,sub_eq_zero]
  rw [adjScore h yb ty.symm]
  simp only [sinkMarg D.law ht ty]
  have q := sumScore D.law.joint ∅ (notMem_empty y) f x
  rw [insert_empty_eq] at q
  rw [q,← sumMargSet _ (disjoint_empty_right B),union_empty]
  exact sum_congr rfl fun z _ => mul_div_cancel₀ _ (massPos D.law B z)

end Ad
section Combine
open Adjustment Adjustment.Signed SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B H X Y Z W : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem barSub (G : Graph (Fin n)) (t : Fin n) : (bar G {t}).Sub G := by
  intro i
  unfold bar; split
  · exact empty_subset _
  · exact Subset.rfl

private theorem preBar (hg : Acyclic G) (ta : t ∉ A) (pre : t ∉ ancestors G A) :
    DSep (bar G {t}) {t} A ∅ := by
  apply uncutTreatment (acyclic_subgraph hg (barSub _ _))
  · rw [union_empty]
    intro p
    obtain ⟨v,hv,r⟩ := anc_iff_reaches.mp p
    exact pre (anc_iff_reaches.mpr ⟨v,hv,reaches_sub (barSub _ _) r⟩)
  exact (sepIsolated (fun i => by simp [under]) (by simp [under,bar]) ta).symm

private theorem combineSep (ht : t ∉ W) (dx : Disjoint X W) (xt : t ∉ X)
    (eq : Y ∪ Z = insert t W)
    (hu : DSep (under G {t}) X {t} W) (hb : DSep (bar G {t}) X Y Z) : DSep G X Y Z := by
  obtain ⟨P,px,pt,pl⟩ := ofSep hu
  obtain ⟨Q,qx,qy,ql⟩ := ofSep hb
  have neg := pt t (mem_singleton_self _) ht
  let L := X ∪ Y ∪ Z
  have tl : t ∈ L := by simp [L,union_assoc,eq]
  have wl : W ⊆ L := by unfold L; rw [union_assoc,eq]; exact (subset_insert _ _).trans subset_union_right
  have anc : ancestors G L ⊆ ancestors (under G {t}) (X ∪ {t} ∪ W) := by
    rw [union_assoc,singleton_union,← eq,← union_assoc]
    exact ancCut (Or.inl tl)
  have lift (c) (hc : c ∈ ancestors G L) :
      c ∈ ancestors (bar G {t}) L ∨ (c ∉ W ∧ ¬ P c) := by
    obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp hc
    clear hc
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl (ancSelf _ _ hj)
    | @head i k e r ih =>
      by_cases iw : i ∈ W
      · exact .inl (ancSelf _ _ (wl iw))
      by_cases it : i = t
      · subst i; exact .inl (ancSelf _ _ tl)
      have f (kn : k ∉ W) (np : ¬ P k) : ¬ P i := fun pi =>
        np ((pl k (anc (anc_iff_reaches.mpr ⟨_,hj,r⟩)) i
          (mem_insert_of_mem (mem_sdiff.mpr ⟨e,by simpa using it⟩))
          k (mem_insert_self _ _) iw kn).mp pi)
      by_cases kt : k = t
      · subst k; exact .inr ⟨iw,f ht neg⟩
      rcases ih with h|⟨kn,np⟩
      · exact .inl (paClosed _ _ h (by simpa [bar,kt] using e))
      exact .inr ⟨iw,f kn np⟩
  let F' (i) := i ∉ W ∧ P i ∧ Q i
  have pos (i) (hi : i ∈ X) : F' i := by
    have nw := disjoint_left.mp dx hi
    refine ⟨nw,px _ hi nw,qx _ hi ?_⟩
    intro iz
    have u := mem_union_right Y iz
    rw [eq] at u
    exact (mem_insert.mp u).elim (ne_of_mem_of_not_mem hi xt) nw
  have step (c) (hc : c ∈ ancestors G L) (i) (hi : i ∈ insert c (G c)) (fi : F' i)
      (ni : i ∉ Z) (j) (hj : j ∈ insert c (G c)) (nj : j ∉ Z) : F' j := by
    have iu : i ∈ insert c (under G {t} c) := by
      rcases mem_insert.mp hi with rfl|h
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨h,fun e => neg ((mem_singleton.mp e) ▸ fi.2.1)⟩)
    have p (v) (hv : v ∈ insert c (under G {t} c)) (nv : v ∉ W) : P v :=
      (pl c (anc hc) i iu v hv fi.1 nv).mp fi.2.1
    have ct : c ≠ t := by rintro rfl; exact neg (p _ (mem_insert_self _ _) ht)
    have cb := (lift c hc).resolve_right (fun f => f.2 (p _ (mem_insert_self _ _) f.1))
    have b : bar G {t} c = G c := by simp [bar,ct]
    have q := ql c cb
    rw [b] at q
    have qj := (q i hi j hj ni nj).mp fi.2.2
    have jk : j ∉ insert t W := by
      rw [← eq]
      exact fun h => qy _ ((mem_union.mp h).resolve_right nj) nj qj
    have jt : j ≠ t := fun e => jk (mem_insert.mpr (.inl e))
    have jw : j ∉ W := fun h => jk (mem_insert_of_mem h)
    refine ⟨jw,p _ ?_ jw,qj⟩
    rcases mem_insert.mp hj with rfl|h
    · exact mem_insert_self _ _
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simpa using jt⟩)
  refine sep_coloring F' pos ?_ (fun c hc i hi ni j hj nj =>
    ⟨fun f => step _ hc _ hi f ni _ hj nj,fun f => step _ hc _ hj f nj _ hi ni⟩)
  intro i hi f
  have e := mem_union_left Z hi
  rw [eq] at e
  exact (mem_insert.mp e).elim (fun e => neg (e ▸ f.2.1)) f.1

private theorem bar_after (hg : Acyclic G) (w : Reaches G t a)
    (q : Reaches G a y) : Reaches (bar G {t}) a y := by
  obtain ⟨rk,hr⟩ := hg
  induction q with
  | refl => exact .refl
  | @tail j i p e ih =>
    have it : i ≠ t := fun h => by
      subst i
      exact (hr _ _ e).not_ge (rank_le_reaches hr (w.trans p))
    exact ih.tail (by simpa [bar,it] using e)

private theorem descend (hg : Acyclic G) (ty : t ≠ y) (tb : t ∉ B) (yb : y ∉ B)
    (red : Reduced G t y A B) (au : Adjust (under G {t}) B t y) (ar : Adjust (bar G {t}) B t y)
    (back : DSep (under G {t}) {t} {y} B)
    (p : t ∈ ancestors G B) : ∃ b ∈ B, DSep G {t} {b} (B \ {b}) := by
  classical
  obtain ⟨b,hb,w⟩ := anc_iff_reaches.mp p
  let U := B.filter (Reaches G t)
  obtain ⟨r,hr⟩ := hg
  have hg : Acyclic G := ⟨r,hr⟩
  obtain ⟨d,hd,mx⟩ := U.exists_max_image r ⟨b,mem_filter.mpr ⟨hb,w⟩⟩
  obtain ⟨db,td⟩ := mem_filter.mp hd
  have dt : d ≠ t := ne_of_mem_of_not_mem db tb
  have no : ¬ DSep G {y} {d} (B.erase d ∪ {t}) := by
    rw [union_comm,singleton_union,erase_eq]
    exact fun h => red.2 d db (.inl h)
  have alt {K : Graph (Fin n)} (s : K.Sub G) (h : Adjust K B t y) :
      DSep K {t} {d} (B.erase d) ∨ DSep K {d} {y} (B.erase d ∪ {t}) := by
    refine adjustLeaf (acyclic_subgraph hg s) (by rwa [insert_erase db]) (by rwa [insert_erase db])
      ty.symm (notMem_erase _ _) dt (fun e => tb (mem_of_mem_erase e)) ?_
    intro i hi he
    obtain ⟨j,hj,v⟩ := anc_iff_reaches.mp hi
    have u := reaches_sub s v
    have z : r d < r j := (hr _ _ (s _ he)).trans_le (rank_le_reaches hr u)
    rcases mem_union.mp hj with e|e
    · rcases mem_union.mp e with e|e
      · obtain rfl := mem_singleton.mp e
        exact (lt_irrefl _ z)
      · obtain rfl := mem_singleton.mp e
        exact noThrough (acyclic_subgraph hg (barSub _ _)) ar tb ty.symm yb db
          (bar_reaches_from hg td) (bar_after hg td (u.head (s _ he)))
    · rcases mem_union.mp e with e|e
      · exact z.not_ge (mx _ (mem_filter.mpr ⟨mem_of_mem_erase e,td.trans (u.head (s _ he))⟩))
      · obtain rfl := mem_singleton.mp e
        exact z.not_ge (rank_le_reaches hr td)
  refine ⟨d,db,?_⟩
  rw [← erase_eq]
  have eu := (alt (sub_under _ _) au).resolve_right fun e =>
    no (uncutCond (by simp) e.symm)
  have er := (alt (barSub _ _) ar).resolve_right fun e =>
    no (combineSep tb (disjoint_singleton_left.mpr yb) (by simp [ty])
      (by rw [← union_assoc,singleton_union,insert_erase db,union_comm,singleton_union])
      back.symm e.symm)
  exact (combineSep (fun h => tb (mem_of_mem_erase h))
    (disjoint_singleton_left.mpr (notMem_erase _ _)) (by simp [dt.symm])
    (singleton_union _ _) eu.symm er.symm).symm

end Combine
section Colors
open Adjustment SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {t y a b : Fin n} {A B H X Y Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem noTip (ha : a ∈ A) (ta : t ∉ A) (ab : Disjoint A B)
    (h : DSep G {t} B A)
    (rd : ¬ DSep G B {a} (insert t (A \ {a})) ∧ ¬ DSep G {t} {a} (A \ {a}))
    (sink : ∀ c ∈ ancestors G ({t} ∪ B ∪ A), a ∉ G c) : False := by
  obtain ⟨P,pt,pb,cl⟩ := ofSep h
  have at' := ne_of_mem_of_not_mem ha ta
  have q (c) (hc : c ∈ ancestors G ({t} ∪ B ∪ A)) (i) (hi : i ∈ insert c (G c))
      (ni : i ∉ A \ {a}) : (i = a ∧ c = a) ∨ i ∉ A := by
    by_cases ia : i = a
    · subst i
      exact .inl ⟨rfl,((mem_insert.mp hi).resolve_right (sink _ hc)).symm⟩
    exact .inr (fun m => ni (mem_sdiff.mpr ⟨m,by simpa using ia⟩))
  by_cases ok : ∀ i ∈ G a, i ∉ A → P i
  · apply rd.1
    apply DSep.symm
    refine sep_coloring (fun i => i = a ∨ P i) (fun i hi => .inl (mem_singleton.mp hi))
      (fun i hi e => e.elim (fun f => disjoint_left.mp ab ha (f ▸ hi))
        (pb _ hi (disjoint_right.mp ab hi))) ?_
    intro c hc i hi ni j hj nj
    have e : {a} ∪ B ∪ insert t (A \ {a}) = {t} ∪ B ∪ A := by
      rw [← erase_eq]; ext; simp; grind
    rw [e] at hc
    have step (i) (hi : i ∈ insert c (G c)) (ni : i ∉ insert t (A \ {a}))
        (j) (hj : j ∈ insert c (G c)) (nj : j ∉ insert t (A \ {a})) (w : i = a ∨ P i) :
        j = a ∨ P j := by
      rcases q c hc j hj (fun e => nj (mem_insert_of_mem e)) with ⟨e,_⟩|ja
      · exact .inl e
      right
      rcases q c hc i hi (fun e => ni (mem_insert_of_mem e)) with ⟨_,e⟩|ia
      · subst c
        exact ok j ((mem_insert.mp hj).resolve_left (ne_of_mem_of_not_mem ha ja).symm) ja
      exact (cl c hc i hi j hj ia ja).mp (w.resolve_left (ne_of_mem_of_not_mem ha ia).symm)
    exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩
  push Not at ok
  obtain ⟨k,hk,nk,fk⟩ := ok
  apply rd.2
  refine sep_coloring (fun i => i ≠ a ∧ P i)
    (by simpa using And.intro at'.symm (pt _ (mem_singleton_self _) ta))
    (by simp) ?_
  intro c hc i hi ni j hj nj
  have hs : c ∈ ancestors G ({t} ∪ B ∪ A) := by
    apply ancMon _ hc
    refine Subset.trans ?_ (ancSelf _ _)
    intro v hv
    simp at hv ⊢; grind
  have step (i) (hi : i ∈ insert c (G c)) (ni : i ∉ A \ {a})
      (j) (hj : j ∈ insert c (G c)) (nj : j ∉ A \ {a}) (w : i ≠ a ∧ P i) : j ≠ a ∧ P j := by
    have ia := (q _ hs _ hi ni).resolve_left (fun f => w.1 f.1)
    rcases q _ hs _ hj nj with ⟨_,e⟩|ja
    · subst c
      exact (fk ((cl _ hs i hi k (mem_insert_of_mem hk) ia nk).mp w.2)).elim
    exact ⟨(ne_of_mem_of_not_mem ha ja).symm,(cl _ hs _ hi _ hj ia ja).mp w.2⟩
  exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩

private theorem middleAnc (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (h : DSep G {t} B A)
    (rd : ∀ a ∈ A, ¬ DSep G B {a} (insert t (A \ {a})) ∧ ¬ DSep G {t} {a} (A \ {a})) :
    A ⊆ ancestors G ({t} ∪ B) := by
  classical
  let L := ancestors G ({t} ∪ B)
  intro i hi
  by_contra bad
  obtain ⟨rk,le⟩ := hg
  obtain ⟨a,ha,mx⟩ := (A \ L).exists_max_image rk ⟨i,mem_sdiff.mpr ⟨hi,bad⟩⟩
  obtain ⟨aa,an⟩ := mem_sdiff.mp ha
  apply noTip aa ta ab h (rd _ aa)
  intro c hc e
  obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp hc
  have nj : j ∉ L := fun u => an (ancMon (singleton_subset_iff.mpr u)
    (anc_iff_reaches.mpr ⟨j,mem_singleton_self _,r.head e⟩))
  have ja := (mem_union.mp hj).resolve_left (fun u => nj (ancSelf _ _ u))
  exact ((le c a e).trans_le (rank_le_reaches le r)).not_ge (mx j (mem_sdiff.mpr ⟨ja,nj⟩))

private theorem widen (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (pre : t ∉ ancestors G A) (h : DSep (under G {t}) {t} B A)
    (red : Reduced G t y A B)
    (hb : b ∈ B) (e : DSep G {t} {b} (B \ {b})) :
    DSep G (insert t A) {b} (B \ {b}) := by
  have rd (i) (hi : i ∈ A) : ¬ DSep (under G {t}) B {i} (insert t (A \ {i})) ∧
      ¬ DSep (under G {t}) {t} {i} (A \ {i}) :=
    ⟨fun z => (red.1 _ hi).1 (uncutCond (mem_insert_self _ _) z),
      fun z => (red.1 _ hi).2 (uncutTreatment hg (by rwa [singleton_union,← erase_eq,insert_erase hi]) z)⟩
  have inc := middleAnc (acyclic_subgraph hg (sub_under _ _)) ta ab h rd
  have ig : A ⊆ ancestors G ({t} ∪ B) := by
    intro i hi
    obtain ⟨v,hv,r⟩ := anc_iff_reaches.mp (inc hi)
    exact anc_iff_reaches.mpr ⟨v,hv,reaches_sub (sub_under _ _) r⟩
  obtain ⟨P,pt,pb,cl⟩ := ofSep h
  obtain ⟨Q,qt,qb,cq⟩ := ofSep e
  rw [union_assoc,singleton_union b,← erase_eq,insert_erase hb,erase_eq] at cq
  have tQ := qt _ (mem_singleton_self _) (fun f => tb (mem_sdiff.mp f).1)
  have big : ancestors (under G {t}) ({t} ∪ B ∪ A) ⊆ ancestors G ({t} ∪ B) := by
    intro i hi
    obtain ⟨v,hv,r⟩ := anc_iff_reaches.mp hi
    exact ancMon (union_subset (ancSelf _ _) ig)
      (anc_iff_reaches.mpr ⟨v,hv,reaches_sub (sub_under _ _) r⟩)
  have allQ (a) (ha : a ∈ A) : Q a := by
    by_contra no
    apply (rd _ ha).2
    refine sep_coloring (fun i => i ≠ a ∧ P i ∧ Q i)
      (by simpa using And.intro (ne_of_mem_of_not_mem ha ta).symm (And.intro (pt _ (mem_singleton_self _) ta) tQ)) (by simp) ?_
    intro c hc i hi ni j hj nj
    have hs : c ∈ ancestors (under G {t}) ({t} ∪ B ∪ A) := by
      apply ancMon _ hc
      refine Subset.trans ?_ (ancSelf _ _)
      intro v hv
      simp at hv ⊢; grind
    have cg : insert c (under G {t} c) ⊆ insert c (G c) := insert_subset_insert c (sub_under _ _ c)
    have step (i) (hi : i ∈ insert c (under G {t} c)) (ni : i ∉ A \ {a})
        (j) (hj : j ∈ insert c (under G {t} c)) (nj : j ∉ A \ {a}) (w : i ≠ a ∧ P i ∧ Q i) :
        j ≠ a ∧ P j ∧ Q j := by
      have ia : i ∉ A := fun f => ni (mem_sdiff.mpr ⟨f,by simpa using w.1⟩)
      have ib : i ∉ B := fun f => pb _ f ia w.2.1
      have jb : j ∉ B := by
        intro f
        have ja := disjoint_right.mp ab f
        exact pb _ f ja ((cl _ hs _ hi _ hj ia ja).mp w.2.1)
      have q := (cq _ (big hs) _ (cg hi) _ (cg hj) (fun z => ib (mem_sdiff.mp z).1)
        (fun z => jb (mem_sdiff.mp z).1)).mp w.2.2
      have ne : j ≠ a := fun e => no (e ▸ q)
      exact ⟨ne,(cl _ hs _ hi _ hj ia (fun f => nj (mem_sdiff.mpr ⟨f,by simpa using ne⟩))).mp w.2.1,q⟩
    exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩
  refine sep_coloring Q ?_ (fun i hi => qb _ hi (by simp [mem_singleton.mp hi])) ?_
  · intro i hi
    exact (mem_insert.mp hi).elim (fun f => f.symm ▸ tQ) (allQ i)
  rw [union_assoc,singleton_union b,← erase_eq,insert_erase hb,erase_eq]
  intro c hc i hi ni j hj nj
  apply cq c _ i hi j hj ni nj
  apply ancMon _ hc
  rw [insert_union]
  exact insert_subset (ancSelf _ _ (by simp)) (union_subset ig (fun _ u => ancSelf _ _ (mem_union_right _ u)))

end Colors

/- If T has no descendant in A, the denominator argument applies at T.
Adjustment in the two graphs obtained by deleting edges at T then
excludes descendants of T in B, so the separation lifts to the full DAG. -/
section Pre
open Adjustment.Signed
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

private theorem preCase (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (pre : t ∉ ancestors G (R 2)) :
    Crit.Pruned C D G R := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have h := acyclic_subgraph hg (sub_under G {t})
  have inc := incoming hg hr hv red pre
  have u : Adjust (under G {t}) (R 3) t y := by
    refine toAdjust h hr (fun k => SetFormula.Valid.anti (sub_under _ _) (hv k)) ?_
    by_cases e : R 2 = ∅
    · left; rw [e]; exact sepEmpty _ _ _
    exact .inr (inc e)
  have v := toAdjust (acyclic_subgraph hg (barSub G t)) hr
    (fun k => SetFormula.Valid.anti (barSub G t) (hv k)) (.inl (preBar hg ta pre))
  have back := adjustSink h (fun _ => by simp [under]) ty tb yb u
  have up : t ∉ ancestors G (R 3) := by
    intro p
    obtain ⟨b,hb,e⟩ := descend hg ty tb yb red u v back p
    apply red.2 _ hb
    refine .inr ⟨e,?_⟩
    by_cases z : R 2 = ∅
    · simpa [z] using e
    exact widen hg ta tb ab pre (inc z) red hb e
  apply Crit.Pruned.base
  simp [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
  refine .inr ⟨up,back,?_⟩
  by_cases z : R 2 = ∅
  · left; rw [z]; exact (sepEmpty _ _ _).symm
  refine .inr (.inr (uncutTreatment hg ?_ (inc z)))
  intro f
  obtain ⟨w,hw,r⟩ := anc_iff_reaches.mp f
  exact (mem_union.mp hw).elim (fun e => up (anc_iff_reaches.mpr ⟨w,e,r⟩))
    (fun e => pre (anc_iff_reaches.mpr ⟨w,e,r⟩))

end Pre
section Global
open Adjustment.Signed
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem adjAdd (hg : Acyclic G) (at' : a ≠ t) (ay : a ≠ y) (an : a ∉ B)
    (h : dropB G t y a A B) (ad : Adjust G B t y) : Adjust G (insert a B) t y := by
  intro V _ _ M x
  rw [← ad _ M x,sum_off_insert an,insert_union]
  refine sum_congr rfl fun z _ => ?_
  have o (w) : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hg]
  have e := eliminatePair M (A := B) (D := ∅) (Y := {y}) (E := B ∪ {t}) (c := a)
    (by simp [an]) (by simp [at',an,ay])
    (h.imp (fun h w => by rw [union_comm B,singleton_union,← singleton_union,markov hg M h])
      (fun h w => by rw [union_empty,union_comm B,markov hg M h.1.symm])) z
  simpa only [cond,union_empty,o,div_one] using e

private theorem sinkAdjust (hg : Acyclic G) (ht : ∀ i, t ∉ G i) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) : Adjust G (R 3) t y := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ, (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      have e := ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) (by
        intro card M x; rw [← removal_preserves hg hr i v hin hd,hv card M x]) rfl
      rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · change Adjust G (Function.update R 2 (R 2 \ {v}) 3) t y at e
        rwa [Function.update_of_ne (by decide)] at e
      change v ∈ R 3 at hin
      change Adjust G (Function.update R 3 (R 3 \ {v}) 3) t y at e
      rw [Function.update_self] at e
      obtain ⟨_,_,tb,_,yb,_⟩ := apart hr
      have f := adjAdd hg (ne_of_mem_of_not_mem hin tb) (ne_of_mem_of_not_mem hin yb)
        (by simp : v ∉ R 3 \ {v}) ((dropB_iff G hr v).mp hd) e
      rwa [← erase_eq,insert_erase hin] at f
    have rd : Reduced G t y (R 2) (R 3) :=
      ⟨fun v h => not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩),
       fun v h hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩⟩
    have no (A : Finset (Fin n)) (ta : t ∉ A) : t ∉ ancestors G A := by
      intro h
      obtain ⟨i,hi,p⟩ := anc_iff_reaches.mp h
      exact ta ((reach_from_sink ht p).symm ▸ hi)
    obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
    apply toAdjust hg hr hv
    by_cases a : R 2 = ∅
    · left; rw [a]; exact sepEmpty _ _ _
    exact .inr (uncutTreatment hg (no _ (by simp [ta,tb])) (incoming hg hr hv rd (no _ ta) a))

private theorem backdoor (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) : DSep (under G {t}) {t} {y} (R 3) := by
  obtain ⟨ty,_,tb,_,yb,_⟩ := apart hr
  have ac := acyclic_subgraph hg (sub_under G {t})
  exact adjustSink ac (by simp [under]) ty tb yb
    (sinkAdjust ac (by simp [under]) hr (fun k => SetFormula.Valid.anti (sub_under _ _) (hv k)))

end Global

/- At a root, tilt the treatment distribution halfway toward a point mass.
Averaging over the selected point gives three copies of the original
score and one copy of ordinary adjustment, all divided by four. -/
section Root
open Adjustment.Signed
variable {n m : ℕ} {G : Graph (Fin n)} {t y a : Fin n} {A B : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private noncomputable def tilted (M : Model G (fun _ => Fin m)) (t : Fin n) (u : Fin m) :
    Model G (fun _ => Fin m) where
  cpt i z v := if i = t then (M.cpt i z v + if v = u then 1 else 0) / 2 else M.cpt i z v
  local_ i z w eq := by rw [M.local_ i z w eq]
  pos i z v := by
    split
    · exact div_pos (add_pos_of_pos_of_nonneg (M.pos _ _ _) (by split <;> norm_num)) (by norm_num)
    exact M.pos _ _ _
  norm i z := by
    by_cases h : i = t
    · simp [h,← sum_div,sum_add_distrib,M.norm]
    simp [h,M.norm]

private theorem rootMass (hg : Acyclic G) (ht : G t = ∅) (M : Model G (fun _ => Fin m))
    (z : Vec n m) : marg M.joint {t} z = M.cpt t z (z t) := by
  have e := M.sum_doJoint hg {t} z
  rw [← mul_one (M.cpt _ _ _),← e,mul_sum,marg,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  unfold Model.doJoint
  split
  · next h =>
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ t),← erase_eq,M.local_ t w z (by simp [ht]),
      h _ (mem_singleton_self _)]
  simp

private theorem tiltJoint (M : Model G (fun _ => Fin m)) (u : Fin m) (z : Vec n m) :
    (tilted M t u).joint z = ((M.cpt t z (z t) + if z t = u then 1 else 0) / 2) *
      ∏ i ∈ univ.erase t, M.cpt i z (z i) := by
  rw [Model.joint,← mul_prod_erase _ _ (mem_univ t)]
  simp only [tilted,ite_true]
  exact congrArg _ (prod_congr rfl fun i hi => ite_eq_right (ne_of_mem_erase hi))

private theorem tiltKeep (ht : G t = ∅) (M : Model G (fun _ => Fin m)) (u : Fin m)
    (ta : t ∈ A) (B : Finset (Fin n)) (z : Vec n m) :
    cond (tilted M t u).joint B A z = cond M.joint B A z := by
  let f := M.cpt t z (z t)
  let g := (f + if z t = u then 1 else 0) / 2
  have s (S : Finset (Fin n)) (h : t ∈ S) :
      marg (tilted M t u).joint S z * f = marg M.joint S z * g := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul,sum_mul]
    refine sum_congr rfl fun w hw => ?_
    rw [tiltJoint,Model.joint,← mul_prod_erase _ _ (mem_univ t),M.local_ t w z (by simp [ht]),
      mem_agree.mp hw _ h]
    unfold g f; ring
  rw [cond,cond,div_eq_div_iff (massPos _ _ _) (massPos _ _ _)]
  apply mul_right_cancel₀ (show f ≠ 0 from (M.pos _ _ _).ne')
  rw [mul_right_comm,s _ (mem_union_right _ ta),mul_assoc (marg M.joint _ _) (marg (tilted M t u).joint _ _),s _ ta]; ring

private theorem tiltMean (hg : Acyclic G) (ht : G t = ∅) (M : Model G (fun _ => Fin m))
    (u : Fin m) (A : Finset (Fin n)) (ta : t ∉ A) (z : Vec n m) :
    cond (tilted M t u).joint A ∅ z =
    (cond M.joint A ∅ z + cond M.joint A {t} (Function.update z t u)) / 2 := by
  have one (L : Model G (fun _ => Fin m)) : marg L.joint ∅ z = 1 := by
    rw [marg_empty,← L.doJoint_empty z,L.sum_doJoint hg]
  rw [cond,cond,cond,one,one,union_empty,div_one,div_one,rootMass hg ht,union_comm A,
    singleton_union,marg,marg,marg,sum_filter,sum_filter,sum_filter,sum_div,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun w _ => ?_
  have e : (∀ i ∈ insert t A, w i = Function.update z t u i) ↔ w t = u ∧ ∀ i ∈ A, w i = z i := by
    simp only [mem_insert,forall_eq_or_imp,Function.update_self]
    exact and_congr_right fun _ => forall₂_congr fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ta)]
  simp only [e]
  rw [M.local_ t (Function.update z t u) w (by simp [ht]),Function.update_self]
  by_cases a : ∀ i ∈ A, w i = z i
  · rw [ite_eq_left a,ite_eq_left a,tiltJoint,Model.joint,← mul_prod_erase _ _ (mem_univ t)]
    by_cases k : w t = u
    · rw [ite_eq_left k,ite_eq_left (And.intro k a),k,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']; ring
    simp [k]; ring
  simp [a]

private theorem tiltInner (hg : Acyclic G) (ht : G t = ∅) (M : Model G (fun _ => Fin m))
    (u : Fin m) (tA B : Finset (Fin n)) (z : Vec n m) :
    inner (tilted M t u).joint t tA B z =
      (inner M.joint t tA B z + cond M.joint B (insert t tA) (Function.update z t u)) / 2 := by
  have e (L : Model G (fun _ => Fin m)) (w : Vec n m) :
      cond L.joint {t} ∅ w = L.cpt t w (w t) := by
    rw [cond,union_empty,marg_empty,← L.doJoint_empty w,L.sum_doJoint hg,div_one,L.doJoint_empty,rootMass hg ht]
  simp only [inner_sum,tiltKeep ht M u (mem_insert_self t tA),e,Function.update_self]
  simp only [tilted,ite_true,mul_div_assoc',mul_add,mul_ite,mul_one,mul_zero,← sum_div,sum_add_distrib,
    sum_ite_eq',mem_univ,ite_true]

private theorem avgIdentity {ι : Type} [Fintype ι] (p f g : ι → ℝ) (a b c : ℝ)
    (e : ∑ i, p i = 1) (u : ∑ i, f i * p i = a) (v : ∑ i, g i * p i = b)
    (k : ∑ i, f i * g i * p i = c) (r : ℝ) :
    ∑ i, p i * ((a + f i) / 2 * ((b + g i) / 2 * r)) =
      (3 * (a * (b * r)) + c * r) / 4 := by
  have q (i) : p i * ((a + f i) / 2 * ((b + g i) / 2 * r)) =
      (p i * (a*b) + f i * p i * b + g i * p i * a + f i * g i * p i) * (r/4) := by ring
  simp only [q,← sum_mul,sum_add_distrib,e,u,v,k]
  ring

private theorem rootEquation (hg : Acyclic G) (ht : G t = ∅) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    ∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2 ∪ R 3) ∅ z *
      cond M.joint {y} (insert t (R 3)) z = M.effect t y x := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  let p := M.cpt t x
  let E := M.effect t y x
  have eq (u : Fin m) : score (tilted M t u).joint t y (R 2) (R 3) x = E := by
    rw [← eval_score hr,hv (fun _ => m)]
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint]
    split
    · exact prod_congr rfl fun i hi => ite_eq_right (by simpa using (mem_sdiff.mp hi).2)
    rfl
  have one : ∑ u, p u = 1 := M.norm _ _
  have mass (z : Vec n m) (u : Fin m) : cond M.joint {t} ∅ (Function.update z t u) = p u := by
    rw [cond,union_empty,marg_empty,← M.doJoint_empty z,M.sum_doJoint hg,div_one,M.doJoint_empty,
      rootMass hg ht,Function.update_self,M.local_ t _ x (by simp [ht])]
  have ev : ∑ u, p u * score (tilted M t u).joint t y (R 2) (R 3) x = E := by
    simp only [eq,← sum_mul,one,one_mul]
  have avg (z : Vec n m) :
      ∑ u, p u * (cond (tilted M t u).joint (R 2) ∅ z *
        (inner (tilted M t u).joint t (R 2) (R 3) z *
          cond (tilted M t u).joint {y} (insert t (R 3)) z)) =
      (3 * (cond M.joint (R 2) ∅ z * (inner M.joint t (R 2) (R 3) z *
        cond M.joint {y} (insert t (R 3)) z)) +
        cond M.joint (R 2 ∪ R 3) ∅ z * cond M.joint {y} (insert t (R 3)) z) / 4 := by
    simp only [tiltMean hg ht M _ _ ta,tiltInner hg ht,tiltKeep ht M _ (mem_insert_self _ _)]
    apply avgIdentity p _ _ _ _ _ one
    · simpa only [insert_empty_eq,mass] using tot M (R 2) ∅ ta (notMem_empty t) z
    · rw [inner_sum]; simp only [mass]
    · have l := tot M (R 2 ∪ R 3) ∅ (by simp [ta,tb]) (notMem_empty t) z
      simp only [insert_empty_eq,mass] at l
      rw [← l]
      refine sum_congr rfl fun u _ => ?_
      rw [← jointChain M (R 2) (R 3) {t},union_comm (R 2) {t},singleton_union]
  unfold score at ev
  simp only [mul_sum] at ev
  rw [sum_comm] at ev
  simp only [avg,← sum_div,sum_add_distrib,← mul_sum] at ev
  have q := hv (fun _ => m) M x
  rw [eval_score hr,score] at q
  unfold E at ev
  linarith only [ev,q]

private theorem rootAdjust (hg : Acyclic G) (ht : G t = ∅) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) : Adjust G (R 3) t y := by
  obtain ⟨_,ta,tb,ya,_,ab⟩ := apart hr
  intro V inst dec M x
  let L : SetFormula (Fin n) := .sum (R 3) (.mul (.prob (R 3) ∅) (.prob {y} (R 3 ∪ {t})))
  have h : SetFormula.Valid G (fun _ => Fin (Fintype.card V)) L t y := by
    intro N w
    rw [← rootEquation hg ht hr hv N w,union_comm (R 2),splitSum ab.symm]
    simp only [L,SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob]
    refine sum_congr rfl fun z _ => ?_
    rw [union_comm (R 3) {t},singleton_union,← sum_cond_set N ab (disjoint_empty_right _) z,sum_mul]
    refine sum_congr rfl fun v h => ?_
    rw [cond_congr N.joint {y} (insert t (R 3)) (fixed_off
      (disjoint_union_right.mpr ⟨disjoint_singleton_right.mpr ya,disjoint_insert_right.mpr ⟨ta,ab⟩⟩) h),
      union_comm (R 2) (R 3)]
  have q := Relay.changeValid (fun _ => Fintype.equivFin V) h M x
  simp only [SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob] at q
  refine Eq.trans ?_ q
  refine sum_congr rfl fun z _ => ?_
  have k : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint hg]
  simp only [cond,union_empty,k,div_one]

end Root

/- Sees records when changing the table at d can distinguish values of
a single coordinate of V while the other coordinates are held fixed.
The graph arguments use colorings of the ancestral moral graph. In the
case T is an ancestor of A, postRow locates a family that reaches T,
a member of A and the conditional law of B in this sense. -/
section Contact
open Pole Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y a b d i : Fin n} {A B V : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private def Sees (G : Graph (Fin n)) (V : Finset (Fin n)) (d i : Fin n) :=
  ¬ Safe G d {i} (V \ {i})

private theorem familySees (hd : d ∈ ancestors G V) (hi : i ∈ V) (e : i ∈ insert d (G d)) :
    Sees G V d i := by
  rintro ⟨P,pi,_,neg⟩
  rw [singleton_union,← erase_eq,insert_erase hi] at neg
  exact neg hd _ e (by simp) (pi _ (mem_singleton_self _))

private theorem shareSees {c k : Fin n} (hi : i ∈ V)
    (dc : d ∈ ancestors G V) (cc : c ∈ ancestors G V)
    (kd : k ∈ insert d (G d)) (kc : k ∈ insert c (G c)) (kv : k ∉ V)
    (h : Sees G V d i) : Sees G V c i := by
  rintro ⟨P,pi,cl,neg⟩
  apply h
  refine ⟨P,pi,cl,?_⟩
  rw [singleton_union,← erase_eq,insert_erase hi] at neg cl ⊢
  intro _ j hj nj p
  have nk : k ∉ V.erase i := fun e => kv (mem_of_mem_erase e)
  exact neg cc _ kc nk ((cl d dc _ kd nk _ hj nj).mpr p)

private theorem meetRow (hi : i ∈ V) (ht : t ∈ V) (it : i ≠ t)
    (h : ¬ DSep G {t} {i} (V \ {i,t})) :
    ∃ d ∈ ancestors G V, Sees G V d t ∧ Sees G V d i := by
  classical
  by_contra bad
  have no (c) (hc : c ∈ ancestors G V) (e : Sees G V c t) : ¬ Sees G V c i :=
    fun f => bad ⟨_,hc,e,f⟩
  apply h
  let Q (j) := j = t ∨ (j ∉ V ∧ ∃ c ∈ ancestors G V, Sees G V c t ∧ j ∈ insert c (G c))
  refine sep_coloring Q (fun _ h => .inl (mem_singleton.mp h)) ?_ ?_
  · intro j hj
    obtain rfl := mem_singleton.mp hj
    exact fun h => h.elim it fun g => g.1 hi
  intro c hc
  have e : {t} ∪ {i} ∪ (V \ {i,t}) = V := by ext; simp; grind
  rw [e] at hc
  have lift (j) (hj : j ∈ insert c (G c)) (nj : j ∉ V \ {i,t}) : Q j ↔ Sees G V c t := by
    constructor
    · rintro (rfl|⟨nv,d,hd,st,jd⟩)
      · exact familySees hc ht hj
      exact shareSees ht hd hc jd hj nv st
    intro st
    by_cases jt : j = t
    · exact .inl jt
    have ji : j ≠ i := by rintro rfl; exact no _ hc st (familySees hc hi hj)
    exact .inr ⟨fun f => nj (mem_sdiff.mpr ⟨f,by simp [jt,ji]⟩),c,hc,st,hj⟩
  exact fun j hj nj k hk nk => (lift j hj nj).trans (lift k hk nk).symm

private theorem safeTip (hg : Acyclic G) (va : a ∈ V)
    (tip : ∀ c ∈ ancestors G ({a} ∪ B ∪ (V \ {a})), a ∉ G c)
    (h : Safe G a B V) (ab : a ∉ B) : DSep G {a} B (V \ {a}) := by
  apply uncutTreatment hg _ (fromSafe (by simp) ab (by rwa [← erase_eq,insert_erase va]))
  intro f
  obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp f
  rcases r.cases_head with e|⟨k,hk,r⟩
  · subst i; simp [ab] at hi
  exact tip k (anc_iff_reaches.mpr ⟨i,by simp at hi ⊢; tauto,r⟩) hk

private def SplitRow (G : Graph (Fin n)) (A B : Finset (Fin n)) (t : Fin n) : Prop :=
  ∃ a ∈ A, ∃ d ∈ ancestors G (insert t A),
    Sees G (insert t A) d t ∧ Sees G (insert t A) d a ∧ ¬ Safe G d B (insert t A)

private theorem tipRow (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (red : Reduced G t y A B) (no : ¬ SplitRow G A B t) :
    A ⊆ ancestors G ({t} ∪ B) := by
  classical
  let L := ancestors G ({t} ∪ B)
  intro i hi
  by_contra bad
  obtain ⟨rk,le⟩ := hg
  have hg : Acyclic G := ⟨rk,le⟩
  obtain ⟨a,ha,mx⟩ := (A \ L).exists_max_image rk ⟨i,mem_sdiff.mpr ⟨hi,bad⟩⟩
  obtain ⟨aa,an⟩ := mem_sdiff.mp ha
  have tip (c) (hc : c ∈ ancestors G ({t} ∪ B ∪ A)) (e : a ∈ G c) : False := by
    obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp hc
    have nj : j ∉ L := fun u => an (ancMon (singleton_subset_iff.mpr u)
      (anc_iff_reaches.mpr ⟨j,mem_singleton_self _,r.head e⟩))
    have ja := (mem_union.mp hj).resolve_left (fun u => nj (ancSelf _ _ u))
    exact ((le c a e).trans_le (rank_le_reaches le r)).not_ge (mx j (mem_sdiff.mpr ⟨ja,nj⟩))
  have av : a ∈ insert t A := mem_insert_of_mem aa
  have sa := ancSelf G _ av
  have at' := ne_of_mem_of_not_mem aa ta
  apply no
  refine ⟨a,aa,a,sa,?_,familySees sa av (mem_insert_self _ _),?_⟩
  · intro h
    unfold Safe at h
    rw [show insert t A \ {t} = A by ext; simp; grind] at h
    apply (red.1 a aa).2
    apply DSep.symm
    refine safeTip hg aa (fun c hc => tip c (ancMon ?_ hc)) h (by simp [at'])
    refine Subset.trans ?_ (ancSelf _ _)
    intro i hi; simp at hi ⊢; grind
  intro h
  apply (red.1 a aa).1
  apply DSep.symm
  rw [show insert t (A \ {a}) = insert t A \ {a} by ext; simp; grind]
  refine safeTip hg av (fun c hc => tip c (ancMon ?_ hc)) h (disjoint_left.mp ab aa)
  refine Subset.trans ?_ (ancSelf _ _)
  intro i hi; simp at hi ⊢; grind


private theorem seesColor {Q : Fin n → Prop}
    (_dv : d ∈ ancestors G V) (iv : i ∈ V) (see : Sees G V d i)
    (cl : ∀ c ∈ ancestors G V, ∀ j ∈ insert c (G c), ∀ k ∈ insert c (G c),
      j ∉ B → k ∉ B → (Q j ↔ Q k))
    (ib : i ∉ B)
    {P : Fin n → Prop} (pb : ∀ j ∈ B, P j)
    (cp : ∀ c ∈ ancestors G (B ∪ V), ∀ j ∈ insert c (G c), j ∉ V →
      ∀ k ∈ insert c (G c), k ∉ V → (P j ↔ P k))
    (nd : ∀ j ∈ insert d (G d), j ∉ V → ¬ P j)
    (hi : Q i) : ∃ j ∈ insert d (G d), j ∉ B ∧ Q j := by
  by_contra no
  apply see
  let F' (j) := j = i ∨ (j ∉ V ∧ (P j ∨ Q j))
  refine ⟨F',fun j hj => .inl (mem_singleton.mp hj),?_,?_⟩
  · rw [singleton_union,← erase_eq,insert_erase iv]
    intro c hc j hj nj k hk nk
    have eq (s) (hs : s ∈ insert c (G c)) (ns : s ∉ V.erase i) (r) (hr : r ∈ insert c (G c))
        (nr : r ∉ V.erase i) (f : F' s) : F' r := by
      by_cases ri : r = i
      · exact .inl ri
      have rv : r ∉ V := fun h => nr (mem_erase.mpr ⟨ri,h⟩)
      refine .inr ⟨rv,?_⟩
      by_cases pr : P r
      · exact .inl pr
      have rb : r ∉ B := fun h => pr (pb _ h)
      right
      rcases f with rfl|⟨sv,ps⟩
      · exact (cl _ hc _ hs _ hr ib rb).mp hi
      have np : ¬ P s := fun e =>
        pr ((cp _ (ancMon (fun _ h => ancSelf _ _ (mem_union_right _ h)) hc) _ hs sv _ hr rv).mp e)
      exact (cl _ hc _ hs _ hr (fun h => np (pb _ h)) rb).mp (ps.resolve_left np)
    exact ⟨eq _ hj nj _ hk nk,eq _ hk nk _ hj nj⟩
  intro _ j hj nj f
  rcases f with rfl|⟨v,p⟩
  · exact no ⟨_,hj,ib,hi⟩
  have np := nd _ hj v
  exact no ⟨_,hj,fun h => np (pb _ h),p.resolve_left np⟩

private theorem rowWiden (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (red : Reduced G t y A B) (no : ¬ SplitRow G A B t)
    (inc : A ⊆ ancestors G ({t} ∪ B))
    (hb : b ∈ B) (e : DSep G {t} {b} (B \ {b})) :
    DSep G (insert t A) {b} (B \ {b}) := by
  obtain ⟨Q,qt,qb,cq⟩ := ofSep e
  rw [union_assoc,singleton_union b,← erase_eq,insert_erase hb,erase_eq] at cq
  have tQ := qt _ (mem_singleton_self _) (fun f => tb (mem_sdiff.mp f).1)
  have big : ancestors G (insert t A) ⊆ ancestors G ({t} ∪ B) :=
    ancMon (insert_subset (ancSelf _ _ (by simp)) inc)
  have allQ (a) (ha : a ∈ A) : Q a := by
    by_contra nq
    have at' := ne_of_mem_of_not_mem ha ta
    have av : a ∈ insert t A := mem_insert_of_mem ha
    obtain ⟨d,hd,dt,da⟩ := meetRow av (mem_insert_self t A) at' (G := G)
      (by rw [show insert t A \ {a,t} = A \ {a} by ext; simp; grind]; exact (red.1 a ha).2)
    have sf : Safe G d B (insert t A) := by
      by_contra g; exact no ⟨a,ha,d,hd,dt,da,g⟩
    obtain ⟨P,pb,cp,np⟩ := sf
    have nd := np (ancMon (fun _ h => ancSelf _ _ (mem_union_right _ h)) hd)
    have cl (c) (hc : c ∈ ancestors G (insert t A)) (j) (hj : j ∈ insert c (G c))
        (k) (hk : k ∈ insert c (G c)) (nj : j ∉ B) (nk : k ∉ B) : Q j ↔ Q k :=
      cq _ (big hc) _ hj _ hk (fun e => nj (mem_sdiff.mp e).1) (fun e => nk (mem_sdiff.mp e).1)
    obtain ⟨j,hj,nj,qj⟩ := seesColor hd (mem_insert_self _ _) dt cl tb pb cp nd tQ
    obtain ⟨k,hk,nk,qk⟩ := seesColor (Q := fun i => ¬ Q i) hd av da
      (fun c hc j hj k hk nj nk => not_congr (cl c hc j hj k hk nj nk)) (disjoint_left.mp ab ha) pb cp nd nq
    exact qk ((cl d hd _ hj _ hk nj nk).mp qj)
  refine sep_coloring Q ?_ (fun i hi => qb _ hi (by simp [mem_singleton.mp hi])) ?_
  · intro i hi
    exact (mem_insert.mp hi).elim (fun f => f.symm ▸ tQ) (allQ i)
  rw [union_assoc,singleton_union b,← erase_eq,insert_erase hb,erase_eq]
  intro c hc i hi ni j hj nj
  apply cq c _ i hi j hj ni nj
  apply ancMon _ hc
  rw [insert_union]
  exact insert_subset (ancSelf _ _ (by simp)) (union_subset inc (fun _ u => ancSelf _ _ (mem_union_right _ u)))

private theorem postRow (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (post : t ∈ ancestors G (R 2)) :
    SplitRow G (R 2) (R 3) t := by
  obtain ⟨ty,ta,tb,_,yb,ab⟩ := apart hr
  by_contra no
  have sg := tipRow hg ta ab red no
  have p : t ∈ ancestors G (R 3) := by
    obtain ⟨a,ha,u⟩ := anc_iff_reaches.mp post
    obtain ⟨b,hb,v⟩ := anc_iff_reaches.mp (sg ha)
    rcases mem_union.mp hb with e|e
    · obtain rfl := mem_singleton.mp e
      exact (reaches_asymm_of_ne hg u (ne_of_mem_of_not_mem ha ta) v).elim
    exact anc_iff_reaches.mpr ⟨_,e,u.trans v⟩
  have u := sinkAdjust (acyclic_subgraph hg (sub_under G {t})) (by simp [under]) hr
    (fun k => SetFormula.Valid.anti (sub_under _ _) (hv k))
  have v := rootAdjust (acyclic_subgraph hg (barSub G t)) (by simp [bar]) hr
    (fun k => SetFormula.Valid.anti (barSub G t) (hv k))
  obtain ⟨b,hb,e⟩ := descend hg ty tb yb red u v (backdoor hg hr hv) p
  exact red.2 b hb (.inr ⟨e,rowWiden ta tb ab red no sg hb e⟩)

end Contact
namespace Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t y a d : Fin n} {A B J X Z V S U : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem adjPos (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n)) (t : Fin n) (x : Vec n m) :
    0 < adjusted M B A t x := by
  have p (X Y) (w : Vec n m) : 0 < cond M.joint X Y w :=
    div_pos (positive_margin M _ _) (positive_margin M _ _)
  exact sum_pos (fun z _ => mul_pos (p _ _ _) (sum_pos (fun _ _ => mul_pos (p _ _ _) (p _ _ _))
    ⟨z,by simp [off]⟩)) ⟨x,by simp [off]⟩

private theorem rowIso (da : d ≠ a) (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (st : Balance G A B S U t a) (M N : Model G (fun _ => Fin m)) (tw : Twin d M.cpt N.cpt)
    (j : Fin m) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (neq : marg M.joint (insert t A) x ≠ marg N.joint (insert t A) x)
    (dist : ∀ z ∈ (off (insert t A) x).erase x,
      marg M.joint (insert t A) x * marg N.joint (insert t A) z -
      marg M.joint (insert t A) z * marg N.joint (insert t A) x ≠ 0) :
    residue A B S U t a j x u M.cpt N.cpt = residue A B S U t a j u x M.cpt N.cpt := by
  classical
  let V := insert t A
  let p := marg M.joint
  let l := marg N.joint
  let v (z : Vec n m) := Function.update z a (u a)
  let r (S z s) := blend s (p S z) (l S z)
  let k (z : Vec n m) (s : ℝ) := blend s (marg (skipLaw a M.cpt) U z)
    (marg (skipLaw a N.cpt) U z)
  let den (z : Vec n m) := r V z
  let f (z w i : Vec n m) (s : ℝ) :=
    r A z s * r {t} z s * r (B ∪ V) z s * k (Function.update w t j) s * r S (Function.update i t j) s
  let g (z : Vec n m) (s : ℝ) := f z x u s - f (v z) u x s
  have av : a ∉ V := by simp [V,at',na]
  have vx : v x = u := by
    funext i
    by_cases h : i = a
    · simp [v,h]
    exact (Function.update_of_ne h _ _).trans (e i h).symm
  have step (s) (ps : 0 < s) (ls : s < 1) :
      (∑ z ∈ off V x, g z s / den z s) = 0 := by
    let W := mixedTable M N d s ps.le ls.le
    have eq (S z) : marg W.joint S z = r S z s := by rw [mixedLaw M N d _ _ _ tw,margBlend]
    have ks (z) : marg (skipLaw a W.cpt) U z = k z s := by
      rw [mixedSkip M N tw da,margBlend]
    have q := st m W (Function.update x t j) (Function.update u t j) (by
      intro i hi; by_cases it : i = t
      · simp [it]
      simp [Function.update_of_ne it,e i hi])
    rw [flat hg ht,flat hg ht] at q
    have offe (z : Vec n m) : off V (Function.update z t j) = off V z := by
      ext w; simp only [off,mem_filter]; refine and_congr_right fun _ => forall₂_congr fun i hi => ?_
      rw [Function.update_of_ne (show i ≠ t by rintro rfl; exact hi (mem_insert_self _ _))]
    simp only [← show V = insert t A from rfl,offe,← vx] at q
    unfold v at q
    rw [offUpdate av] at q
    simp only [sum_mul,eq,ks] at q
    simp only [show Function.update x a (u a) = u from vx] at q
    rw [← sub_eq_zero,← sum_sub_distrib] at q
    refine Eq.trans ?_ q
    apply sum_congr rfl
    intro z hz
    have dv : r V (Function.update z a (u a)) s = den z s := by
      rw [← eq,marg_congr W.joint V (z' := z) (fun i hi => Function.update_of_ne
        (ne_of_mem_of_not_mem hi av) _ _),eq]
    dsimp only [g,f,v]
    change _ = _ - _ / r V (Function.update z a (u a)) s * _ * _
    rw [dv]
    unfold den V
    ring
  have lin (r w : ℝ) : Pol (fun z => blend z r w) := by
    refine ⟨1,fun _ => ⟨_,deg_const 0 (w-r),?_⟩⟩
    intro z; unfold blend; ring
  have df (z w j) : Pol (f z w j) :=
    pol_mul (pol_mul (pol_mul (pol_mul (lin _ _) (lin _ _)) (lin _ _)) (lin _ _)) (lin _ _)
  have gp (z) : Pol (g z) := by
    have neg := pol_mul (show Pol (fun _ => (-1:ℝ)) from ⟨0,deg_const 0 _⟩) (df (v z) u x)
    simpa only [g,sub_eq_add_neg,neg_one_mul] using pol_add (df z x u) neg
  let c := l V x - p V x
  have cn : c ≠ 0 := sub_ne_zero.mpr neq.symm
  let b := -p V x / c
  have scale (i j : ℝ) : blend b i j * c = i * l V x - j * p V x := by
    rw [blend,add_mul,mul_right_comm (1-_) i,mul_right_comm b j,sub_mul,
      one_mul,show b*c = -p V x from div_mul_cancel₀ _ cn]
    unfold c; ring
  have db : den x b = 0 := by
    apply mul_right_cancel₀ cn
    unfold den r; rw [zero_mul,scale,mul_comm (l V x),sub_self]
  have ne (z) (hz : z ∈ (off V x).erase x) : den z b ≠ 0 := by
    intro zero
    apply dist z hz
    change p V x * l V z - p V z * l V x = 0
    have eq := scale (p V z) (l V z)
    rw [show blend b (p V z) (l V z) = 0 from zero,zero_mul] at eq
    linarith
  have zero := single_pole _ g den gp (fun _ => lin _ _)
    (fun z _ s ps ls => (add_pos (mul_pos (sub_pos.mpr ls) (positive_margin M _ _))
      (mul_pos ps (positive_margin N _ _))).ne') step x (by simp [off]) b db ne
  unfold g at zero
  rw [vx,sub_eq_zero] at zero
  have de (w : Vec n m) (he : ∀ i ∈ V, w i = x i) (F : Tables n m → ℝ) :
      det V w M.cpt N.cpt F = blend b (F M.cpt) (F N.cpt) * c := by
    rw [scale]
    unfold det
    rw [marg_congr _ _ he,marg_congr (law M.cpt) _ he]
    rfl
  have ue : ∀ i ∈ V, u i = x i := fun i hi => e _ (ne_of_mem_of_not_mem hi av)
  unfold residue
  simp only [show insert t A = V from rfl,de x (fun _ _ => rfl),de u ue]
  change r A x b * c * (r {t} x b * c) * (r (B ∪ V) x b * c) * (k (Function.update x t j) b * c) * (r S (Function.update u t j) b * c) =
    r A u b * c * (r {t} u b * c) * (r (B ∪ V) u b * c) * (k (Function.update u t j) b * c) * (r S (Function.update x t j) b * c)
  unfold f at zero
  linarith only [congrArg (· * c^5) zero]

private theorem rowForce (da : d ≠ a) (dt : d ∈ insert t A) (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (st : Balance G A B S U t a)
    (rd : ∀ i ∈ insert t A, ¬ Safe G d {i} (insert t A \ {i}))
    (hm : 3 ≤ m) (j : Fin m) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (P Q : Tables n m) (np : Normal G P) (nq : Normal G Q) (tw : Twin d P Q) :
    residue A B S U t a j x u P Q = residue A B S U t a j u x P Q := by
  let V := insert t A
  let f (z : Vec n m) (P Q : Tables n m) :=
    if z = x then marg (law P) V x - marg (law Q) V x
    else marg (law P) V x * marg (law Q) V z - marg (law P) V z * marg (law Q) V x
  apply sub_eq_zero.mp
  apply duoForce (G := G) (d := d) (by omega : 0 < m) (off V x) f _ _
    (fun P Q => residue A B S U t a j x u P Q - residue A B S U t a j u x P Q)
    (duoSub (resAlg A B S U t a j x u) (resAlg A B S U t a j u x)) _ P Q np nq tw
  · intro z
    unfold f
    by_cases hz : z = x
    · simp only [ite_eq_left hz]
      exact duoSub (duoLeft _ _) (duoRight _ _)
    simp only [ite_eq_right hz]
    exact duoSub (duoMul (duoLeft _ _) (duoRight _ _)) (duoMul (duoLeft _ _) (duoRight _ _))
  · intro z hz
    by_cases ne : z = x
    · subst z
      let u : Vec n m := fun i => (distinct_color hm (x i) (x i)).choose
      let v : Vec n m := fun i => (distinct_color hm (x i) (u i)).choose
      obtain ⟨L,N,nl,nn,ln,px,_,zero,_⟩ := pairedSupport (rd d dt) x u v
        (fun i => (distinct_color hm _ _).choose_spec) (fun i _ => (distinct_color hm _ _).choose_spec.1.symm)
      refine ⟨L,N,nl,nn,ln,?_⟩
      have zn : marg (law N) V x = 0 := by
        rw [marg_eq_agree]
        exact sum_eq_zero fun w hw => prod_eq_zero (mem_univ d)
          ((congrArg (N d w) (mem_agree.mp hw _ dt)).trans (zero (by simp) w))
      simp only [f,ite_true,zn,sub_zero]
      exact (normal_law nl px V).ne'
    simp only [f,ite_eq_right ne]
    exact distinguishD hm rd x z (mem_erase.mpr ⟨ne,hz⟩)
  intro M N mn h
  refine sub_eq_zero.mpr (rowIso da hg ht at' na st M N mn j x u e ?_ ?_)
  · have g := h x (by simp [off])
    simp only [f,ite_true,ne_eq,sub_eq_zero] at g
    exact g
  intro z hz
  have g := h z (mem_of_mem_erase hz)
  simp only [f,ite_eq_right (ne_of_mem_erase hz)] at g
  exact g

private theorem rowWitness (ht : t ∉ A) (dt : d ∈ A) (ds : d ∉ S) (du : d ∉ U)
    (ha : ¬ Safe G d {t} A) (hb : ¬ Safe G d B (insert t A))
    :
    ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧
      residue A B S U t a (0 : Fin 4) (fun _ => 0) (fun _ => 0) P Q ≠ 0 := by
  let x : Vec n 4 := fun _ => 0
  let u := Function.update x d (1 : Fin 4)
  let V := insert t A
  let F (i : Fin 5) (P : Tables n 4) := match i with
    | 0 => marg (law P) A x
    | 1 => marg (law P) {t} x
    | 2 => marg (law P) (B ∪ V) x
    | 3 => marg (skipLaw a P) U x
    | 4 => marg (law P) S x
  have alg (i) : Algebraic (F i) := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact alg_margin _ _
    · exact alg_margin _ _
    · exact alg_margin _ _
    · exact skip_alg _ _ _
    · exact alg_margin _ _
  let f (i : Fin 5) (P Q : Tables n 4) := det V x P Q (F i)
  have wit (i) : ∃ P Q, Normal G P ∧ Normal G Q ∧ Twin d P Q ∧ f i P Q ≠ 0 := by
    let L (w : Vec n 4) : Tables n 4 := fun i _ j => if j = w i then 1 else 0
    have norm (w) : Normal G (L w) := by
      refine ⟨fun _ _ _ _ => rfl,?_,?_⟩
      · intros; unfold L; split <;> norm_num
      · intros; simp [L]
    let P := L x
    let Q := L u
    have np := norm x
    have nq := norm u
    have pq : Twin d P Q := by intro i hi; funext w j; simp [P,Q,L,u,Function.update_of_ne hi]
    have px : 0 < law P x := by simp [law,P,L]
    have qz : 0 < law Q u := by simp [law,Q,L]
    have qt (w) : Q d w (x d) = 0 := by simp [Q,L,x,u]
    have q0 : marg (law Q) V x = 0 := by
      rw [marg_eq_agree]
      exact sum_eq_zero fun w hw => prod_eq_zero (mem_univ d)
        ((congrArg (Q d w) (mem_agree.mp hw _ (mem_insert_of_mem dt))).trans (qt w))
    have easy (i) (e : 0 < F i Q) : ∃ L N, Normal G L ∧ Normal G N ∧ Twin d L N ∧ f i L N ≠ 0 := by
      refine ⟨P,Q,np,nq,pq,?_⟩
      simp only [f,det,q0,mul_zero,zero_sub,neg_ne_zero]
      exact (mul_pos e (normal_law np px V)).ne'
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl|rfl|rfl|rfl|rfl
    · obtain ⟨L,N,nl,nn,tw,e⟩ := unsafeWitness ha (by decide) x
      rw [singleton_union] at e
      refine ⟨L,N,nl,nn,tw,?_⟩
      change marg (law L) A x * marg (law N) V x - marg (law N) A x * marg (law L) V x ≠ 0
      unfold V; exact fun r => e (by linarith)
    · refine easy 1 ?_
      change 0 < marg (law Q) {t} x
      have eq : t ≠ d := (ne_of_mem_of_not_mem dt ht).symm
      rw [marg_congr (law Q) {t} (z' := u) (by simp [u,eq])]
      exact normal_law nq qz _
    · exact unsafeWitness hb (by decide) x
    · refine easy 3 ?_
      change 0 < marg (skipLaw a Q) U x
      rw [marg_congr (skipLaw a Q) U (z' := u) (fun i hi => (Function.update_of_ne (ne_of_mem_of_not_mem hi du) _ _).symm)]
      apply marg_pos (fun w => prod_nonneg fun i _ => nq.2.1 i w _)
      apply prod_pos
      intro i hi
      simp [L]
    · refine easy 4 ?_
      change 0 < marg (law Q) S x
      rw [marg_congr (law Q) S (z' := u) (fun i hi => (Function.update_of_ne (ne_of_mem_of_not_mem hi ds) _ _).symm)]
      exact normal_law nq qz _
  obtain ⟨M,N,tw,e⟩ := duoExists (G := G) (d := d) (by decide : 0 < 4) univ f
    (fun i => detAlg V x _ (alg i)) (fun i _ => wit i)
  have zz : Function.update x t 0 = x := Function.update_eq_self _ _
  change ∃ P Q, _ ∧ _ ∧ _ ∧ residue A B S U t a 0 x x P Q ≠ 0
  unfold residue
  rw [zz]
  exact ⟨M.cpt,N.cpt,⟨M.local_,fun _ _ _ => (M.pos _ _ _).le,M.norm⟩,
    ⟨N.local_,fun _ _ _ => (N.pos _ _ _).le,N.norm⟩,tw,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (e 0 (mem_univ _)) (e 1 (mem_univ _)))
      (e 2 (mem_univ _))) (e 3 (mem_univ _))) (e 4 (mem_univ _))⟩

private theorem rowPoint (dt : d ∈ A) (ds : d ∉ S) (du : d ∉ U) (da : d ≠ a) (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (st : Balance G A B S U t a)
    (rd : ∀ i ∈ insert t A, ¬ Safe G d {i} (insert t A \ {i}))
    (ha : ¬ Safe G d {t} A) (hb : ¬ Safe G d B (insert t A))
    (M : Model G (fun _ => Fin m)) (x u : Vec n m) (e : ∀ i, i ≠ a → u i = x i)
    (j : Fin m) :
    marg M.joint (B ∪ insert t A) x * marg (skipLaw a M.cpt) U (Function.update x t j) *
      marg M.joint S (Function.update u t j) =
    marg M.joint (B ∪ insert t A) u * marg (skipLaw a M.cpt) U (Function.update u t j) *
      marg M.joint S (Function.update x t j) := by
  obtain ⟨P,Q,np,nq,tw,nz⟩ := rowWitness (a := a) ht dt ds du ha hb
  have nm : Normal G M.cpt := ⟨M.local_,fun _ _ _ => (M.pos _ _ _).le,M.norm⟩
  obtain ⟨L,N,nl,nn,ln,lp,ls,ns,nq'⟩ := double_table np nm nq nm a tw (fun _ _ => rfl)
  let z : Vec n 4 := fun _ => 0
  let V := insert t A
  let b := zipVal 4 m (0,j)
  have size : 3 ≤ Fintype.card (Fin 4 × Fin m) := by have := j.isLt; simp; omega
  have q := rowForce da (mem_insert_of_mem dt) hg ht at' na st rd size b (zipV z x) (zipV z u)
    (fun i hi => by simp [zipV,e i hi]) L N nl nn ln
  let C := residue A B S U t a 0 z z P Q *
    (marg M.joint A x * marg M.joint {t} x * (marg M.joint V x)^5)
  have cp : C ≠ 0 := mul_ne_zero nz
    (mul_ne_zero (mul_ne_zero (massPos M _ _) (massPos M _ _)) (pow_ne_zero _ (massPos M _ _)))
  have up (w : Vec n m) : Function.update (zipV z w) t b =
      zipV (Function.update z t 0) (Function.update w t j) := by
    funext i
    by_cases it : i = t <;> simp [it,zipV,b]
  have fac (p q k d l h : ℝ) : p*k*(q*h)-d*k*(l*h) = (p*q-d*l)*(k*h) := by ring
  have expand (w w' : Vec n m) (hw : ∀ i, i ≠ a → w i = x i) :
      residue A B S U t a b (zipV z w) (zipV z w') L N =
      marg M.joint (B ∪ V) w * marg (skipLaw a M.cpt) U (Function.update w t j) *
        marg M.joint S (Function.update w' t j) * C := by
    have same (X : Finset (Fin n)) (h : a ∉ X) :
        marg (law M.cpt) X w = marg M.joint X x :=
      marg_congr _ _ fun i hi => hw i (ne_of_mem_of_not_mem hi h)
    unfold C
    simp only [residue,det,up,lp,ls,ns,nq',fac,same A na,same {t} (by simp [at']),
      same (insert t A) (by simp [na,at'])]
    change _ = marg (law M.cpt) (B ∪ insert t A) w * _ *
      marg (law M.cpt) S (Function.update w' t j) * _
    unfold V
    simp only [pow_succ,pow_zero]; ac_rfl
  rw [expand _ _ (fun _ _ => rfl),expand _ _ e] at q
  exact mul_right_cancel₀ cp q

private theorem rowStrong (dt : d ∈ A) (ds : d ∉ S) (du : d ∉ U) (da : d ≠ a) (hg : Acyclic G) (ht : t ∉ A) (at' : a ≠ t) (na : a ∉ A)
    (ab : Disjoint A B) (tb : t ∉ B) (ba : a ∈ B)
    (st : Balance G A B S U t a)
    (rd : ∀ i ∈ insert t A, ¬ Safe G d {i} (insert t A \ {i}))
    (ha : ¬ Safe G d {t} A) (hb : ¬ Safe G d B (insert t A)) :
    DSep G (insert t A) {a} (B \ {a}) := by
  apply sepOne hg
  intro i hi l hl
  have := mem_singleton.mp hl; subst l
  rw [← erase_eq]
  have dis := disjoint_insert_left.mpr ⟨tb,ab⟩
  let x := Binary.nil (Fin n)
  let u := Function.update x a 1
  refine Binary.distinguish hg (disjoint_left.mp dis hi) ba (z := u) (by simp [u]) ?_
  intro M
  let W := adjusted M B A t
  let L (_ w : Vec n 2) := W w
  have pos (z w) : 0 < L z w := adjPos _ _ _ _ _
  have fixed (v r : Vec n 2) (h : ∀ i ∉ insert t A, v i = r i) : W v = W r := by
    have q : off (insert t A) v = off (insert t A) r := by
      ext z
      simp only [off,mem_filter]
      exact and_congr_right fun _ => forall₂_congr fun i hi => by rw [h i hi]
    unfold W
    rw [flat hg ht,flat hg ht,q]
  have reduce (D E : Finset (Fin n)) (dv : D ⊆ insert t A) (de : Disjoint D E)
      (eq : D ∪ E = B ∪ insert t A) :
      marg M.joint E x * L x u = marg M.joint E u * L u x := by
    have ad : a ∉ D := fun h => disjoint_left.mp dis (dv h) ba
    rw [← sumMargSet _ de,← sumMargSet M.joint de u,eq,show u = Function.update x a 1 from rfl,
      offUpdate ad,sum_mul,sum_mul]
    refine sum_congr rfl fun z hz => ?_
    let w := Function.update z a 1
    have zv (i) (hi : i ∉ insert t A) := memOff3 hz i (fun h => hi (dv h))
    have wu (i) (hi : i ∉ insert t A) : w i = u i := by
      by_cases e : i = a <;> simp [e,w,u,zv i hi]
    change _ * W u = _ * W x
    rw [← fixed _ _ wu,← fixed _ _ zv]
    have e (i) (h : i ≠ a) : w i = z i := Function.update_of_ne h _ _
    have k := rowPoint dt ds du da hg ht at' na st rd ha hb M z w e (z t)
    rw [Function.update_eq_self,← e t at'.symm,Function.update_eq_self,
      mul_assoc,mul_assoc (marg _ _ w)] at k
    have r := st 2 M z w e
    rw [mul_assoc,mul_assoc (adjusted _ _ _ _ w)] at r
    have nn : marg (skipLaw a M.cpt) U z * marg M.joint S w ≠ 0 :=
      (mul_pos (marg_pos (fun _ => prod_nonneg fun _ _ => (M.pos _ _ _).le) _
        (prod_pos fun _ _ => M.pos _ _ _)) (positive_margin M _ _)).ne'
    apply mul_right_cancel₀ nn
    unfold W
    rw [mul_right_comm,k,mul_assoc (marg _ _ w),mul_comm _ (adjusted M B A t w),← r]
    ring
  have p := reduce (insert t A) B Subset.rfl dis (union_comm _ _)
  have q := reduce ((insert t A).erase i) (insert i B) (erase_subset _ _)
    (disjoint_insert_right.mpr ⟨notMem_erase _ _,dis.mono_left (erase_subset _ _)⟩)
    (by rw [union_insert,← insert_union,insert_erase hi,union_comm])
  rw [cond,cond,singleton_union,div_eq_div_iff (massPos _ _ _) (massPos _ _ _)]
  apply mul_right_cancel₀ (pos x u).ne'
  rw [mul_right_comm,q,mul_assoc _ (marg _ B x),p]
  ring

end Pole
section Remnant
open Pole Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y a b d : Fin n} {A B V : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem upRow (av : a ∈ V) (tv : t ∈ V) (hd : d ∈ ancestors G V)
    (dt : Sees G V d t) (da : Sees G V d a) (db : ¬ Safe G d B V) :
    ∃ i ∈ V, Sees G V i t ∧ Sees G V i a ∧ ¬ Safe G i B V := by
  obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp hd
  induction r using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_,hj,dt,da,db⟩
  | @head k c e r ih =>
    by_cases kv : k ∈ V
    · exact ⟨_,kv,dt,da,db⟩
    have hc := anc_iff_reaches.mpr ⟨j,hj,r⟩
    refine ih hc (shareSees tv hd hc (mem_insert_self _ _) (mem_insert_of_mem e) kv dt)
      (shareSees av hd hc (mem_insert_self _ _) (mem_insert_of_mem e) kv da) ?_
    rintro ⟨P,pb,cl,nc⟩
    have sub : ancestors G V ⊆ ancestors G (B ∪ V) :=
      ancMon (fun _ h => ancSelf _ _ (mem_union_right _ h))
    apply db
    exact ⟨P,pb,cl,fun h i hi ni p => nc (sub hc) _ (mem_insert_of_mem e) kv
      ((cl _ h _ hi ni _ (mem_insert_self _ _) kv).mp p)⟩

end Remnant

/- First isolate coordinates invisible from a given family. This preserves
the contacts used in the polynomial argument and permits induction over A.
The resulting rowJoint rules out having a balance identity at every
coordinate of B. -/
section Restrict
open Pole Adjustment
variable {n m : ℕ} {G : Graph (Fin n)} {t y a b d i : Fin n} {A B V S U X Z : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem retain (iv : i ∈ V) (iz : i ∈ Z) (_ix : i ∉ X)
    (dv : d ∈ V) (di : d ≠ i) (sz : Z ⊆ V) (vs : V ⊆ X ∪ Z)
    (safe : Safe G d {i} (V \ {i})) (un : ¬ Safe G d X Z) :
    ¬ Safe (SetTools.isolate G i) d X (Z \ {i}) := by
  obtain ⟨P,pi,cp,np⟩ := safe
  rw [singleton_union,← erase_eq,insert_erase iv,erase_eq] at cp np
  rintro ⟨Q,qx,cq,nq⟩
  let K := SetTools.isolate G i
  let L := ancestors K (X ∪ (Z \ {i}))
  let H := ancestors G V
  have kd (c) (ci : c ≠ i) (j) (hj : j ∈ insert c (G c)) (nj : j ∉ Z) :
      j ∈ insert c (K c) := by
    have ji := ne_of_mem_of_not_mem iz nj
    simpa [K,SetTools.isolate,ci,ji.symm] using hj
  have inc : ∀ c ∈ ancestors G (X ∪ Z), c ∈ L ∨ (c ∈ H ∧ P c ∧ c ∉ V \ {i}) := by
    apply back_prop
    · intro c hc
      by_cases e : c = i
      · subst c; exact .inr ⟨ancSelf _ _ iv,pi _ (mem_singleton_self _),by simp⟩
      left; apply ancSelf
      simp at hc ⊢; tauto
    intro c hc j hj
    by_cases e : j ∈ V
    · by_cases eq : j = i
      · subst j; exact .inr ⟨ancSelf _ _ iv,pi _ (mem_singleton_self _),by simp⟩
      have h := vs e
      left; apply ancSelf; simp at h ⊢; tauto
    have nj : j ∉ V \ {i} := fun h => e (mem_sdiff.mp h).1
    by_cases ci : c = i
    · subst c
      have h := ancSelf G V iv
      exact .inr ⟨paClosed _ _ h hj,(cp _ h _ (mem_insert_self _ _) (by simp)
        _ (mem_insert_of_mem hj) nj).mp (pi _ (mem_singleton_self _)),nj⟩
    rcases hc with l|⟨h,p,nc⟩
    · exact .inl (paClosed K _ l (by simpa [K,SetTools.isolate,ci,(ne_of_mem_of_not_mem iv e).symm] using hj))
    exact .inr ⟨paClosed _ _ h hj,(cp _ h _ (mem_insert_self _ _) nc _ (mem_insert_of_mem hj) nj).mp p,nj⟩
  have extra : ∀ c ∈ ancestors G (X ∪ Z), c ∉ H → c ∈ L ∧ Q c := by
    apply back_prop
    · intro c hc nc
      have f := (mem_union.mp hc).resolve_right fun hz => nc (ancSelf _ _ (sz hz))
      exact ⟨ancSelf _ _ (mem_union_left _ f),qx _ f⟩
    intro c hc j hj jh
    by_cases ch : c ∈ H
    · exact (jh (paClosed _ _ ch hj)).elim
    have ci : c ≠ i := (ne_of_mem_of_not_mem (ancSelf _ _ iv) ch).symm
    have jz : j ∉ Z := fun e => jh (ancSelf _ _ (sz e))
    have cz : c ∉ Z := fun e => ch (ancSelf _ _ (sz e))
    obtain ⟨l,q⟩ := hc ch
    have je : j ∈ K c := by simpa [K,SetTools.isolate,ci,(ne_of_mem_of_not_mem iz jz).symm] using hj
    exact ⟨paClosed K _ l je,(cq c l _ (mem_insert_self _ _) (fun e => cz (mem_sdiff.mp e).1)
        _ (mem_insert_of_mem je) (fun e => jz (mem_sdiff.mp e).1)).mp q⟩
  apply un
  refine ⟨fun j => Q j ∨ (j ∉ V ∧ P j),fun j h => .inl (qx _ h),?_,?_⟩
  · intro c hc j hj nj k hk nk
    have step (j) (hj : j ∈ insert c (G c)) (nj : j ∉ Z) (k) (hk : k ∈ insert c (G c))
        (nk : k ∉ Z) (w : Q j ∨ (j ∉ V ∧ P j)) : Q k ∨ (k ∉ V ∧ P k) := by
      by_cases kv : k ∈ V
      · exact .inl (qx _ ((mem_union.mp (vs kv)).resolve_right nk))
      have nkv : k ∉ V \ {i} := fun f => kv (mem_sdiff.mp f).1
      rcases inc _ hc with l|⟨ch,p,h⟩
      · by_cases ci : c = i
        · subst c
          exact .inr ⟨kv,(cp _ (ancSelf _ _ iv) _ (mem_insert_self _ _) (by simp)
            _ hk nkv).mp (pi _ (mem_singleton_self _))⟩
        by_cases ch : c ∈ H
        · rcases w with w|⟨v,p⟩
          · exact .inl ((cq _ l _ (kd c ci _ hj nj) (fun e => nj (mem_sdiff.mp e).1)
              _ (kd c ci _ hk nk) (fun e => nk (mem_sdiff.mp e).1)).mp w)
          exact .inr ⟨kv,(cp _ ch _ hj (fun f => v (mem_sdiff.mp f).1) _ hk nkv).mp p⟩
        exact .inl ((cq _ l _ (mem_insert_self _ _) (fun e => ch (ancSelf _ _ (sz (mem_sdiff.mp e).1)))
          _ (kd c ci _ hk nk) (fun e => nk (mem_sdiff.mp e).1)).mp (extra c hc ch).2)
      exact .inr ⟨kv,(cp _ ch _ (mem_insert_self _ _) h _ hk nkv).mp p⟩
    exact ⟨step j hj nj k hk nk,step k hk nk j hj nj⟩
  intro _ j hj nj e
  have l : d ∈ L := by
    apply ancSelf
    have g := vs dv
    simp at g ⊢; tauto
  rcases e with q|⟨v,p⟩
  · exact nq l _ (kd _ di _ hj nj) (fun e => nj (mem_sdiff.mp e).1) q
  exact np (ancSelf _ _ dv) j hj (fun f => v (mem_sdiff.mp f).1) p

private theorem reduceBal (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ia : i ∈ A)
    (h : Balance G A B S U t b) : Balance (SetTools.isolate G i) (A \ {i}) B S U t b := by
  let K := SetTools.isolate G i
  have sub := isolate_sub G i
  have ac := acyclic_subgraph hg sub
  have det : Detached K i := by
    constructor
    · simp [K,SetTools.isolate]
    intro j; by_cases e : j = i <;> simp [K,SetTools.isolate,e]
  have it := ne_of_mem_of_not_mem ia ta
  let A' := A \ {i}
  have ia' : i ∉ A' := by simp [A']
  have ib := disjoint_left.mp ab ia
  have sep : DSep K B {i} (insert t A') := by
    apply sepOne ac
    intro j hj k hk
    obtain rfl := mem_singleton.mp hk
    exact sepDetached det (ne_of_mem_of_not_mem hj ib)
      (by simp [ne_of_mem_of_not_mem hj tb,A',disjoint_right.mp ab hj]) (by simp [it,ia'])
  intro m M x u e
  have eq (z : Vec n m) : adjusted (M.lift sub) B A t z = adjusted M B A' t z := by
    change adjusted M B A t z = _
    unfold adjusted
    have ev : insert i A' = A := by unfold A'; rw [← erase_eq,insert_erase ia]
    rw [← ev,sum_off_insert ia']
    refine sum_congr rfl fun w _ => ?_
    have s (j : Fin m) : inner M.joint t (insert i A') B (Function.update w i j) =
        inner M.joint t A' B w := by
      simp only [inner_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Function.update_comm it,insert_comm t i,← singleton_union i,markov ac M sep,
        const_cond _ ib (by simp [it,ia']),const_cond _ (by simp [it]) (notMem_empty i)]
    simp only [s,← sum_mul,sum_cond_added M.joint A' ∅ ia' (notMem_empty i)]
  have q := h _ (M.lift sub) x u e
  rw [eq,eq] at q
  exact q

private theorem allHit (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B) (ss : S ⊆ insert t B) (us : U ⊆ insert t B)
    (st : Balance G A B S U t b) (hd : d ∈ insert t A) (aa : a ∈ A)
    (dt : Sees G (insert t A) d t) (da : Sees G (insert t A) d a)
    (db : ¬ Safe G d B (insert t A))
    (all : ∀ i ∈ insert t A, Sees G (insert t A) d i) :
    DSep G (insert t A) {b} (B \ {b}) := by
  have bt := ne_of_mem_of_not_mem hb tb
  have ba := disjoint_right.mp ab hb
  rcases mem_insert.mp hd with rfl|hd
  · refine conclude hg ta bt ba ab tb hb ss us st all ?_ db
    rintro ⟨P,pa,cl,neg⟩
    apply da
    have sub : {d} ⊆ insert d A \ {a} := by simp [(ne_of_mem_of_not_mem aa ta).symm]
    have eq : {a} ∪ (insert d A \ {a}) = insert d A := by
      rw [singleton_union,← erase_eq,insert_erase (mem_insert_of_mem aa)]
    rw [union_comm,singleton_union] at cl neg
    refine ⟨P,by simpa using pa _ aa,?_,?_⟩
    · rw [eq]
      exact fun c hc j hj nj k hk nk => cl c hc j hj (fun e => nj (sub e)) k hk (fun e => nk (sub e))
    rw [eq]
    exact fun h j hj nj => neg h j hj (fun e => nj (sub e))
  have dn : d ∉ insert t B := by simp [ne_of_mem_of_not_mem hd ta,disjoint_left.mp ab hd]
  refine rowStrong hd (fun e => dn (ss e)) (fun e => dn (us e)) (ne_of_mem_of_not_mem hd ba)
    hg ta bt ba ab tb hb st all ?_ db
  unfold Sees at dt
  rwa [show insert t A \ {t} = A by ext; simp; grind] at dt

private theorem rowJoint (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hd : d ∈ insert t A) (aa : a ∈ A)
    (dt : Sees G (insert t A) d t) (da : Sees G (insert t A) d a)
    (db : ¬ Safe G d B (insert t A)) :
    ∃ b ∈ B, ¬ ∃ S U, S ⊆ insert t B ∧ U ⊆ insert t B ∧ Balance G A B S U t b := by
  classical
  induction hm : A.card using Nat.strong_induction_on generalizing A G with
  | ind m ih =>
    by_cases sub : ∃ i ∈ A, ¬ Sees G (insert t A) d i
    · obtain ⟨i,hi,no⟩ := sub
      have ai : a ≠ i := fun e => no (e ▸ da)
      have it := ne_of_mem_of_not_mem hi ta
      have di : d ≠ i := by
        rintro rfl
        exact no (familySees (ancSelf _ _ hd) hd (mem_insert_self _ _))
      have iv : i ∈ insert t A := mem_insert_of_mem hi
      have eq : insert t (A \ {i}) = insert t A \ {i} := by ext; simp; grind
      have sf := Classical.byContradiction (show ¬ Safe G d {i} (insert t A \ {i}) → False from no)
      have keep (j) (jv : j ∈ insert t A) (ji : j ≠ i) (h : Sees G (insert t A) d j) :
          Sees (SetTools.isolate G i) (insert t (A \ {i})) d j := by
        unfold Sees
        rw [eq,show (insert t A \ {i}) \ {j} = (insert t A \ {j}) \ {i} by ext; simp; tauto]
        apply retain iv (by simp [hi,ji.symm]) (by simp [ji.symm]) hd di sdiff_subset _ sf h
        rw [singleton_union,← erase_eq,insert_erase jv]
      have stay : ¬ Safe (SetTools.isolate G i) d B (insert t (A \ {i})) := by
        rw [eq]
        exact retain iv iv (disjoint_left.mp ab hi) hd di Subset.rfl subset_union_right sf db
      obtain ⟨b,hb,bad⟩ := ih _ (show (A \ {i}).card < m by
        rw [← hm,← erase_eq]; exact card_erase_lt_of_mem hi)
        (acyclic_subgraph hg (isolate_sub _ i)) (fun e => ta (mem_sdiff.mp e).1) (ab.mono_left sdiff_subset)
        (by rw [eq]; exact mem_sdiff.mpr ⟨hd,by simpa using di⟩)
        (mem_sdiff.mpr ⟨aa,by simpa using ai⟩)
        (keep t (mem_insert_self _ _) it.symm dt) (keep a (mem_insert_of_mem aa) ai da) stay rfl
      refine ⟨b,hb,?_⟩
      rintro ⟨S,U,ss,us,h⟩
      exact bad ⟨S,U,ss,us,reduceBal hg ta tb ab hi h⟩
    by_contra no
    push Not at no
    have all (j) (hj : j ∈ insert t A) : Sees G (insert t A) d j := by
      rcases mem_insert.mp hj with rfl|hj
      · exact dt
      exact Classical.byContradiction fun h => sub ⟨j,hj,h⟩
    let V := insert t A
    have paint (b) (hb : b ∈ B) : Binary.Painting G (ancestors G (B ∪ V)) {b} V (B \ {b}) := by
      obtain ⟨S,U,ss,us,st⟩ := no b hb
      have p := ofSep (allHit hg ta tb ab hb ss us st hd aa dt da db all).symm
      rw [union_right_comm,singleton_union,← erase_eq,insert_erase hb,erase_eq] at p
      exact p
    choose P pos neg cl using paint
    let F' (j) := j ∈ B ∨ ∃ b, ∃ hb : b ∈ B, P b hb j
    have vo : Disjoint V B := disjoint_insert_left.mpr ⟨tb,ab⟩
    have step (c) (hc : c ∈ ancestors G (B ∪ V)) (j) (hj : j ∈ insert c (G c))
        (k) (hk : k ∈ insert c (G c)) (p : F' j) : F' k := by
      by_cases kb : k ∈ B
      · exact .inl kb
      right
      by_cases jb : j ∈ B
      · exact ⟨j,jb,(cl j jb c hc _ hj _ hk (by simp) (by simp [kb])).mp
          (pos j jb _ (mem_singleton_self _) (by simp))⟩
      obtain ⟨b,hb,v⟩ := p.resolve_left jb
      exact ⟨b,hb,(cl b hb c hc _ hj _ hk (by simp [jb]) (by simp [kb])).mp v⟩
    apply db
    refine ⟨F',fun j hj => .inl hj,fun c hc j hj _ k hk _ =>
      ⟨step c hc j hj k hk,step c hc k hk j hj⟩,?_⟩
    intro hc j hj _ fj
    have nd := disjoint_left.mp vo hd
    obtain ⟨b,hb,p⟩ := (step d hc _ hj _ (mem_insert_self _ _) fj).resolve_left nd
    exact neg b hb d hd (by simp [nd]) p

private theorem twoB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (post : t ∈ ancestors G (R 2)) :
    ∃ b ∈ R 3, (¬ ∃ S U, S ⊆ insert t (R 3) ∧ U ⊆ insert t (R 3) ∧
        Balance G (R 2) (R 3) S U t b) ∧
      ∃ c ∈ R 3, c ≠ b ∧ ∃ S U, S ⊆ insert t (R 3) ∧ U ⊆ insert t (R 3) ∧
        Balance G (R 2) (R 3) S U t c := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨a,ha,d,hd,dt,da,db⟩ := postRow hg hr hv red post
  obtain ⟨k,hk,kt,ka,kb⟩ := upRow (mem_insert_of_mem ha) (mem_insert_self _ _) hd dt da db
  obtain ⟨b,hb,bl⟩ := rowJoint hg ta tb ab hk ha kt ka kb
  obtain ⟨c,hc,g⟩ := balanced hg hr hv red ⟨b,hb⟩
  exact ⟨b,hb,bl,c,hc,fun e => bl (e ▸ g),g⟩

end Restrict
section SilentCase
open Pole
variable {n : ℕ} {G : Graph (Fin n)} {t y a b : Fin n} {A B J : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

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
    rw [ratio3,sepAdjusted ac tb ht ab.symm (.inl (sepIsolated jt (by simp [J,bar]) tb).symm) M w,show cond M.joint A ∅ w = marg M.joint A w by rw [cond,union_empty,marg_empty,← M.doJoint_empty w,M.sum_doJoint ac,div_one,M.doJoint_empty],d,e,mul_div_mul_right _ _ (M.pos _ _ _).ne',mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  rw [rep,rep,M.doJoint_congr {a} (x0 := u) (x0' := x 1) (by simp [u])] at eq
  have low : (15/16 : ℝ) < marg (M.doJoint {a} (x 0)) A (x 0) := by
    refine (h 0).trans_le ?_
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (mem_agree.mpr fun _ _ => rfl)
  have high := marginal_lt_of_outside _ (M.doJoint_nonneg {a} (x 1)) (M.sum_doJoint ac _ _)
    A u (x 1) (fun g => d j path ((g _ hj).trans (Function.update_of_ne (Ne.symm ne) _ _)).symm) (h 1)
  linarith

private theorem existsSilent (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (post : t ∈ ancestors G (R 2))
    (N : Group3 G (insert t (R 3)) t y)
    (cov : ∀ a ∈ R 3, ∃ c ∈ N.H, a ∈ insert c (G c)) :
    ∃ a ∈ N.H ∩ R 3, Silent G N.H (R 3) (R 2) t a := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  by_contra no
  have nt : t ∉ N.H := fun h => no (hasSilent hg hr hv N h)
  push Not at no
  have w (k : ℕ) (M : Model G (fun _ => Fin k)) := readB hg hr hv N nt cov no M
  have pre := noForward hg ta tb (w 2)
  obtain ⟨b,hb,bl,_⟩ := twoB hg hr hv red post
  apply bl
  refine ⟨R 3,∅,subset_insert _ _,empty_subset _,?_⟩
  intro m M x u _
  rw [w,w,marg_no_source hg M pre,marg_no_source hg M pre,marg_empty,marg_empty]
  ring

private theorem away (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (post : t ∈ ancestors G (R 2)) :
    ∃ b ∈ R 3, Stable3 G (R 3) (R 2) t b ∧
      b ∉ ancestors (under G {t}) (insert y (R 3 \ {b})) := by
  obtain ⟨_,ta,tb,_,yb,ab⟩ := apart hr
  obtain ⟨N,cov,cl,_⟩ := anyGroup hr red
  obtain ⟨a,ha0,mu⟩ := existsSilent hg hr hv red post N cov
  obtain ⟨ah,ha⟩ := mem_inter.mp ha0
  have st := silent_stable hg tb ta ab.symm cov ah ha mu
  refine ⟨a,ha,st,?_⟩
  intro r
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp r
  have kill : ∀ v, Reach (under G {t}) a v → v ∈ N.H → a ≠ v → False := by
    intro v f
    induction f with
    | refl => exact fun _ h => h rfl
    | @tail w v f e ih =>
      intro h _
      obtain ⟨e,nt⟩ := mem_sdiff.mp e
      have ne : a ≠ w := by rintro rfl; exact silent_leaf hg tb ta ab.symm ah mu v h e
      refine ih (cl v h w e ?_) ne
      intro hw
      rcases mem_insert.mp hw with hw|hw
      · exact nt (mem_singleton.mpr hw)
      exact ne (sink3 hg tb ab.symm ha ta st hw f)
  rcases mem_insert.mp hj with rfl|hj
  · exact kill _ p N.start (ne_of_mem_of_not_mem ha yb)
  exact (mem_sdiff.mp hj).2 (mem_singleton.mpr (sink3 hg tb ab.symm ha ta st (mem_sdiff.mp hj).1 p).symm)

end SilentCase


/- To keep a particular balance identity, delete only selected edges
incident to T. The invisible coordinates can then be summed out by
conditional independence. The two conclusions of cutBoth distinguish
whether the incoming edges of T are retained. -/
section Cut
open Pole Adjustment SetTools.Binary
variable {n m : ℕ} {G K : Graph (Fin n)} {d t a b j i : Fin n}
    {I V X Z A B U S : Finset (Fin n)}

private theorem blind (h : I ⊆ V) (no : ∀ j ∈ I, ¬ Sees G V d j) :
    Safe G d I (V \ I) := by
  classical
  have p (j) (hj : j ∈ I) : Safe G d {j} (V \ {j}) := Classical.byContradiction (no j hj)
  unfold Safe at p
  choose P pos cl nd using p
  let Q (k) := k ∈ I ∨ (k ∉ V ∧ ∃ j, ∃ hj : j ∈ I, P j hj k)
  have eq : I ∪ (V \ I) = V := union_sdiff_of_subset h
  refine ⟨Q,fun j hj => .inl hj,?_,?_⟩ <;> rw [eq]
  · intro c hc j hj nj k hk nk
    have step (j) (hj : j ∈ insert c (G c)) (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ I)
        (w : Q j) : Q k := by
      by_cases ki : k ∈ I
      · exact .inl ki
      have kv : k ∉ V := fun e => nk (mem_sdiff.mpr ⟨e,ki⟩)
      refine .inr ⟨kv,?_⟩
      rcases w with ji|⟨jv,u,hu,r⟩
      · have f := cl j ji
        rw [singleton_union,← erase_eq,insert_erase (h ji)] at f
        exact ⟨_,ji,(f _ hc _ hj (by simp) _ hk (by simp [kv])).mp (pos _ ji _ (mem_singleton_self _))⟩
      have f := cl u hu
      rw [singleton_union,← erase_eq,insert_erase (h hu)] at f
      exact ⟨_,hu,(f _ hc _ hj (by simp [jv]) _ hk (by simp [kv])).mp r⟩
    exact ⟨step j hj k hk nk,step k hk j hj nj⟩
  intro hd j hj _ q
  rcases q with ji|⟨jv,u,hu,r⟩
  · exact no j ji (familySees hd (h ji) hj)
  have f := nd u hu
  rw [singleton_union,← erase_eq,insert_erase (h hu)] at f
  exact f hd _ hj (by simp [jv]) r

private def Clean (G : Graph (Fin n)) (D : Finset (Fin n)) (P : Fin n → Prop) (c : Fin n) :=
  ∀ j ∈ insert c (G c), j ∉ D → ¬ P j

private theorem preserve (_iv : I ⊆ V) (_iz : I ⊆ Z) (dv : d ∈ V \ I)
    (sz : Z ⊆ V) (vs : V ⊆ X ∪ Z) {P : Fin n → Prop} (pi : ∀ j ∈ I, P j)
    (cl : ∀ c ∈ ancestors G V, ∀ j ∈ insert c (G c), j ∉ V \ I →
      ∀ k ∈ insert c (G c), k ∉ V \ I → (P j ↔ P k))
    (nd : Clean G (V \ I) P d)
    (keep : ∀ c, Clean G (V \ I) P c → K c = G c)
    (outside : ∀ c, c ∉ ancestors G V → ∀ j ∈ G c, j ∉ V → j ∈ K c)
    (bad : ¬ Safe G d X Z) : ¬ Safe K d X (Z \ I) := by
  rintro ⟨Q,qx,cq,nq⟩
  let L := ancestors K (X ∪ (Z \ I))
  let H := ancestors G V
  have clean (c) (hc : c ∈ H) (n : c ∉ V \ I) (np : ¬ P c) : Clean G (V \ I) P c :=
    fun j hj nj p => np ((cl _ hc _ hj nj _ (mem_insert_self _ _) n).mp p)
  have seed (c) (h : c ∈ V \ I) : c ∈ L :=
    ancSelf _ _ ((mem_union.mp (vs (mem_sdiff.mp h).1)).elim (fun e => mem_union_left _ e)
      (fun e => mem_union_right _ (mem_sdiff.mpr ⟨e,(mem_sdiff.mp h).2⟩)))
  have inc : ∀ c ∈ H, c ∈ L ∨ (c ∉ V \ I ∧ P c) := by
    intro c hc
    obtain ⟨i,hi,r⟩ := anc_iff_reaches.mp hc
    clear hc
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl =>
      by_cases e : i ∈ I
      · exact .inr ⟨by simp [e],pi _ e⟩
      exact .inl (seed _ (mem_sdiff.mpr ⟨hi,e⟩))
    | @head j c e r ih =>
      by_cases jv : j ∈ V \ I
      · exact .inl (seed _ jv)
      by_cases pj : P j
      · exact .inr ⟨jv,pj⟩
      have ch : c ∈ H := anc_iff_reaches.mpr ⟨i,hi,r⟩
      have ok : Clean G (V \ I) P c :=
        fun k hk nk p => pj ((cl c ch _ hk nk _ (mem_insert_of_mem e) jv).mp p)
      exact .inl (paClosed K _ (ih.resolve_right (fun w => ok _ (mem_insert_self _ _) w.1 w.2))
        (by rwa [keep _ ok]))
  have extra : ∀ c ∈ ancestors G (X ∪ Z), c ∉ H → c ∈ L ∧ Q c := by
    apply back_prop
    · intro c hc nc
      have f := (mem_union.mp hc).resolve_right fun hz => nc (ancSelf _ _ (sz hz))
      exact ⟨ancSelf _ _ (mem_union_left _ f),qx _ f⟩
    intro c hc j hj jh
    have ch : c ∉ H := fun e => jh (paClosed _ _ e hj)
    obtain ⟨l,q⟩ := hc ch
    have jv : j ∉ V := fun e => jh (ancSelf _ _ e)
    have je := outside c ch _ hj jv
    exact ⟨paClosed K _ l je,(cq c l _ (mem_insert_self _ _) (fun e => ch (ancSelf _ _ (sz (mem_sdiff.mp e).1)))
        _ (mem_insert_of_mem je) (fun e => jv (sz (mem_sdiff.mp e).1))).mp q⟩
  apply bad
  refine ⟨fun j => Q j ∨ (j ∉ V ∧ P j),fun j h => .inl (qx _ h),?_,?_⟩
  · intro c hc j hj nj k hk nk
    have step (j) (hj : j ∈ insert c (G c)) (nj : j ∉ Z) (k) (hk : k ∈ insert c (G c))
        (nk : k ∉ Z) (w : Q j ∨ (j ∉ V ∧ P j)) : Q k ∨ (k ∉ V ∧ P k) := by
      by_cases kv : k ∈ V
      · exact .inl (qx _ ((mem_union.mp (vs kv)).resolve_right nk))
      have nkv : k ∉ V \ I := fun f => kv (mem_sdiff.mp f).1
      by_cases ch : c ∈ H
      · by_cases pk : P k
        · exact .inr ⟨kv,pk⟩
        have ok : Clean G (V \ I) P c :=
          fun i hi ni p => pk ((cl _ ch _ hi ni _ hk nkv).mp p)
        have l := (inc c ch).resolve_right (fun f => ok c (mem_insert_self _ _) f.1 f.2)
        have eq := keep c ok
        have q := w.resolve_right (fun f => ok _ hj (by simp [f.1]) f.2)
        rw [← eq] at hj hk
        exact .inl ((cq _ l _ hj (fun e => nj (mem_sdiff.mp e).1)
            _ hk (fun e => nk (mem_sdiff.mp e).1)).mp q)
      obtain ⟨l,q⟩ := extra _ hc ch
      have kc : k ∈ insert c (K c) := by
        rw [mem_insert] at hk ⊢; exact hk.imp_right (fun e => outside _ ch _ e kv)
      exact .inl ((cq _ l _ (mem_insert_self _ _) (fun e => ch (ancSelf _ _ (sz (mem_sdiff.mp e).1)))
        _ kc (fun e => nk (mem_sdiff.mp e).1)).mp q)
    exact ⟨step j hj nj k hk nk,step k hk nk j hj nj⟩
  intro _ j hj nj e
  rcases e with q|⟨v,p⟩
  · exact nq (seed _ dv) _ (by rwa [keep _ nd]) (fun e => nj (mem_sdiff.mp e).1) q
  exact nd j hj (fun f => v (mem_sdiff.mp f).1) p

private theorem collapse (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (ia : I ⊆ A) (e : DSep G I {t} (A \ I))
    (M : Model G (fun _ => Fin m)) (x : Vec n m) :
    adjusted M B A t x = adjusted M B (A \ I) t x := by
  let H := A \ I
  have he : H ∪ I = A := by rw [union_comm]; exact union_sdiff_of_subset ia
  have ti : t ∉ I := fun h => ta (ia h)
  have dis : Disjoint (insert t H) I := disjoint_insert_left.mpr ⟨ti,sdiff_disjoint⟩
  have eq : insert t H ∪ I = insert t A := by rw [insert_union,he]
  rw [flat hg ta,flat hg (fun h => ta (mem_sdiff.mp h).1),← eq,splitSum dis]
  refine sum_congr rfl fun z _ => ?_
  rw [eq]
  have di := disjoint_union_right.mpr ⟨ab.mono_left ia,dis.symm⟩
  have q := sumMargSet M.joint di z
  rw [union_left_comm,union_comm I (insert t H),eq] at q
  rw [← q,mul_sum,sum_div]
  refine sum_congr rfl fun w hw => ?_
  have f := markov hg M e w
  rw [cond,cond,singleton_union,union_comm I,eq,union_comm I,he,
    marg_congr _ (insert t H) (fixed_off dis.symm hw),
    marg_congr _ H (fixed_off (show Disjoint I H from sdiff_disjoint.symm) hw)] at f
  rw [marg_congr _ {t} (fixed_off (disjoint_singleton_right.mpr ti) hw)]
  have p := (div_eq_div_iff (massPos _ _ _) (massPos _ _ _)).mp f
  rw [div_eq_div_iff (massPos _ _ _) (massPos _ _ _)]
  change _ = marg M.joint H _ * _ * _ * _
  linarith only [congrArg (· * (marg M.joint {t} z * marg M.joint (B ∪ insert t A) w)) p]

private theorem cutBoth (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B) (ss : S ⊆ insert t B) (us : U ⊆ insert t B)
    (st : Balance G A B S U t b) (hd : d ∈ insert t A) (aa : a ∈ A)
    (dt : Sees G (insert t A) d t) (da : Sees G (insert t A) d a)
    (db : ¬ Safe G d B (insert t A)) :
    DSep (bar G {t}) {a} {b} (insert t (B \ {b})) ∧
      ((∀ m (M : Model (bar G {t}) (fun _ => Fin m)) (x : Vec n m),
        adjusted M B A t x = marg M.joint B x) → DSep (under G {t}) {t} {b} (B \ {b})) := by
  classical
  let V := insert t A
  let I := A.filter fun i => ¬ Sees G V d i
  let H := A \ I
  have ia : I ⊆ A := filter_subset _ _
  have ti : t ∉ I := fun h => ta (ia h)
  have ai : a ∉ I := fun h => (mem_filter.mp h).2 da
  have di : d ∉ I := fun h => (mem_filter.mp h).2 (familySees (ancSelf _ _ hd) hd (mem_insert_self _ _))
  have iv : I ⊆ V := ia.trans (subset_insert _ _)
  have dv : d ∈ V \ I := mem_sdiff.mpr ⟨hd,di⟩
  have eq : V \ I = insert t H := by ext; simp [V,H]; grind
  obtain ⟨P,pi,cl,nd⟩ := blind iv (d := d) (fun i hi => (mem_filter.mp hi).2)
  rw [union_sdiff_of_subset iv] at cl nd
  let C := Clean G (V \ I) P
  have dc : C d := nd (ancSelf G V hd)
  let K : Graph (Fin n) := fun c => if C c then G c else if c = t then ∅ else G c \ {t}
  have kp (c) (hc : C c) : K c = G c := ite_eq_left hc
  have sub : K.Sub G := by
    intro c; unfold K; split
    · exact Subset.rfl
    split
    · exact empty_subset _
    exact sdiff_subset
  have sub' : (under (bar G {t}) {t}).Sub K := by
    intro c
    by_cases ct : c = t
    · simp [under,bar,ct]
    simp only [under,bar,mem_singleton,ite_eq_right ct,K]
    split
    · exact sdiff_subset
    exact Subset.rfl
  have outside (c) (nc : c ∉ ancestors G V) (j) (hj : j ∈ G c) (nj : j ∉ V) : j ∈ K c := by
    have ct : c ≠ t := (ne_of_mem_of_not_mem (ancSelf _ V (mem_insert_self _ _)) nc).symm
    have jt : j ≠ t := (ne_of_mem_of_not_mem (mem_insert_self t A) nj).symm
    simp only [K,ite_eq_right ct]; split <;> simp [hj,jt]
  have sep : DSep K I {t} H := by
    refine sep_coloring (fun i => i ≠ t ∧ P i)
      (fun i hi => ⟨ne_of_mem_of_not_mem hi ti,pi _ hi⟩) (by simp) ?_
    intro c hc i hi ni j hj nj
    have ch : c ∈ ancestors G V := by
      obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
      exact anc_iff_reaches.mpr ⟨v,by simp at hv; simp [V]; grind,reaches_sub sub p⟩
    have cg : insert c (K c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
    have step (i) (hi : i ∈ insert c (K c)) (ni : i ∉ H) (j) (hj : j ∈ insert c (K c))
        (nj : j ∉ H) (w : i ≠ t ∧ P i) : j ≠ t ∧ P j := by
      have vi : i ∉ V \ I := by rw [eq]; simp [ni,w.1]
      have bad : ¬ C c := fun e => e i (cg hi) vi w.2
      have jt : j ≠ t := by
        rintro rfl
        by_cases cj : c = j
        · subst c; simp [K,bad,w.1] at hi
        simp [K,bad,cj,Ne.symm cj] at hj
      exact ⟨jt,(cl _ ch _ (cg hi) vi _ (cg hj) (by rw [eq]; simp [nj,jt])).mp w.2⟩
    exact ⟨step _ hi ni _ hj nj,step _ hj nj _ hi ni⟩
  have ac := acyclic_subgraph hg sub
  have m : Balance K H B S U t b := by
    intro k M x u e
    have q := st k (M.lift sub) x u e
    change adjusted M B A t x * _ * _ = adjusted M B A t u * _ * _ at q
    rw [collapse ac ta ab ia sep,collapse ac ta ab ia sep] at q
    exact q
  have all (i) (hi : i ∈ insert t H) : Sees K (insert t H) d i := by
    rw [← eq] at hi ⊢
    obtain ⟨v,f⟩ := mem_sdiff.mp hi
    have s : Sees G V d i := by
      rcases mem_insert.mp v with rfl|v
      · exact dt
      exact Classical.byContradiction fun e => f (mem_filter.mpr ⟨v,e⟩)
    have q := preserve iv (show I ⊆ V \ {i} from fun _ h =>
      mem_sdiff.mpr ⟨iv h,by simpa using ne_of_mem_of_not_mem h f⟩) dv sdiff_subset
      (by rw [singleton_union,← erase_eq,insert_erase v]) pi cl dc kp outside s
    unfold Sees
    rwa [show (V \ I) \ {i} = (V \ {i}) \ I by ext; simp; tauto]
  have stay : ¬ Safe K d B (insert t H) := by
    rw [← eq]
    exact preserve iv iv dv Subset.rfl subset_union_right pi cl dc kp outside db
  have ah : a ∈ H := mem_sdiff.mpr ⟨aa,ai⟩
  have g := allHit ac (fun h => ta (mem_sdiff.mp h).1) tb (ab.mono_left sdiff_subset) hb ss us m
    (eq ▸ dv) ah (all _ (mem_insert_self _ _)) (all _ (mem_insert_of_mem ah)) stay all
  constructor
  ·
    have atn := ne_of_mem_of_not_mem aa ta
    have f := (sepMove (sepPart g.symm (insert_subset (mem_insert_of_mem ah) (by simp) : insert a {t} ⊆ insert t H)) (mem_insert_self _ _)).symm
    rw [erase_insert (by simp [atn]),singleton_union] at f
    apply uncutCond (mem_insert_self _ _)
    apply transferSep f
    have l (W) : ancestors (under (bar G {t}) {t}) W ⊆ ancestors K W := by
      intro i hi
      obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp hi
      exact anc_iff_reaches.mpr ⟨_,hj,reaches_sub sub' r⟩
    rintro i j _ _ ⟨u,v,w⟩
    refine ⟨l _ u,l _ v,?_⟩
    rcases w with w|w|⟨k,hk,hi,hj⟩
    · exact .inl (sub' _ w)
    · exact .inr (.inl (sub' _ w))
    · exact .inr (.inr ⟨k,l _ hk,sub' _ hi,sub' _ hj⟩)
  intro law
  by_cases ct : C t
  · have sb : (under G {t}).Sub K := by
      intro c
      by_cases e : c = t
      · subst c; rw [kp _ ct]; exact sdiff_subset
      simp only [K,ite_eq_right e,under]
      split
      · exact sdiff_subset
      exact Subset.rfl
    have e := (sepPart g.symm (by simp : {t} ⊆ insert t H)).symm
    apply transferSep e
    have l (W) : ancestors (under G {t}) W ⊆ ancestors K W := by
      intro i hi
      obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp hi
      exact anc_iff_reaches.mpr ⟨_,hj,reaches_sub sb r⟩
    rintro i j _ _ ⟨u,v,w⟩
    refine ⟨l _ u,l _ v,?_⟩
    rcases w with w|w|⟨k,hk,hi,hj⟩
    · exact .inl (sb _ w)
    · exact .inr (.inl (sb _ w))
    · exact .inr (.inr ⟨k,l _ hk,sb _ hi,sb _ hj⟩)
  have sb : K.Sub (bar G {t}) := by
    intro c
    by_cases e : c = t
    · subst c; simp [K,ct,bar]
    simpa [bar,e] using sub c
  obtain ⟨i,hi,fail⟩ := rowJoint ac (fun h => ta (mem_sdiff.mp h).1) tb
    (ab.mono_left sdiff_subset) (eq ▸ dv) ah (all _ (mem_insert_self _ _))
    (all _ (mem_insert_of_mem ah)) stay
  exfalso
  apply fail
  refine ⟨B,∅,subset_insert _ _,empty_subset _,?_⟩
  intro k M x u _
  have w (z : Vec n k) : adjusted M B H t z = marg M.joint B z := by
    rw [← collapse ac ta ab ia sep]
    exact law k (M.lift sb) z
  rw [w,w,marg_empty,marg_empty]; ring

private theorem cutSeparation (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B) (ss : S ⊆ insert t B) (us : U ⊆ insert t B)
    (st : Balance G A B S U t b) (hd : d ∈ insert t A) (aa : a ∈ A)
    (dt : Sees G (insert t A) d t) (da : Sees G (insert t A) d a)
    (db : ¬ Safe G d B (insert t A)) :
    DSep (bar G {t}) {a} {b} (insert t (B \ {b})) := by
  exact (cutBoth hg ta tb ab hb ss us st hd aa dt da db).1

end Cut
section Lift
open Pole Adjustment SetTools.Binary
variable {n : ℕ} {G : Graph (Fin n)} {t y a b d : Fin n} {A B V X W : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem undoBar (bt : b ≠ t) (tw : t ∉ W) (bw : b ∉ W) (tx : t ∉ X)
    (dx : Disjoint X W)
    (p : DSep G {b} {t} W) (s : DSep (bar G {t}) {b} X (insert t W)) :
    DSep G {b} (insert t X) W := by
  obtain ⟨P,pb,pt,pl⟩ := ofSep p
  obtain ⟨Q,qb,qx,ql⟩ := ofSep s
  let L := ancestors G ({b} ∪ {t} ∪ W)
  let S := {b} ∪ insert t X ∪ W
  let M := ancestors (bar G {t}) S
  have eq : {b} ∪ X ∪ insert t W = S := by unfold S; ext; simp
  rw [eq] at ql
  have neg := pt _ (mem_singleton_self _) tw
  have sl : {b} ∪ {t} ∪ W ⊆ S := by intro j hj; simp [S] at hj ⊢; tauto
  have toM : ∀ j ∈ L, j ∉ W → P j → j ∈ M := by
    intro j hj
    obtain ⟨v,hv,r⟩ := anc_iff_reaches.mp hj
    clear hj
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun _ _ => ancSelf _ _ (sl hv)
    | @head j c hj r hc =>
      intro nw pj
      by_cases jw : c ∈ W
      · have cm := ancSelf (bar G {t}) S (sl (mem_union_right _ jw))
        have ct := ne_of_mem_of_not_mem jw tw
        exact paClosed _ _ cm (by simpa [bar,ct] using hj)
      have cl : c ∈ L := by
        exact anc_iff_reaches.mpr ⟨_,hv,r⟩
      have pc := (pl _ cl j (mem_insert_of_mem hj) c (mem_insert_self _ _) nw jw).mp pj
      have ct : c ≠ t := fun e => neg (e ▸ pc)
      exact paClosed _ _ (hc jw pc) (by simpa [bar,ct] using hj)
  have extra : ∀ c ∈ ancestors G S, c ∉ L → c ∈ M ∧ ¬ Q c := by
    apply back_prop
    · intro c hc nc
      have x : c ∈ X := by
        by_contra h
        apply nc; apply ancSelf; simp [S] at hc ⊢; tauto
      exact ⟨ancSelf _ _ hc,qx c x (by simp [ne_of_mem_of_not_mem x tx,disjoint_left.mp dx x])⟩
    intro c hc j hj jl
    have nc : c ∉ L := fun e => jl (paClosed _ _ e hj)
    obtain ⟨mc,qc⟩ := hc nc
    have miss (i) (ni : i ∉ L) : i ∉ insert t W := by
      intro e; apply ni; apply ancSelf; simp at e ⊢; tauto
    have ct : c ≠ t := fun e => miss _ nc (by simp [e])
    have e : j ∈ bar G {t} c := by simpa [bar,ct] using hj
    exact ⟨paClosed _ _ mc e,fun h => qc ((ql c mc j (mem_insert_of_mem e) c
      (mem_insert_self _ _) (miss _ jl) (miss _ nc)).mp h)⟩
  let F' (i) := i ∈ L ∧ P i ∧ Q i
  have step (c) (hc : c ∈ ancestors G S) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ W)
      (j) (hj : j ∈ insert c (G c)) (nj : j ∉ W) (h : F' i) : F' j := by
    have it : i ≠ t := fun e => neg (e ▸ h.2.1)
    have cl : c ∈ L := by
      by_contra n
      obtain ⟨mc,qc⟩ := extra _ hc n
      have cn : c ∉ insert t W := fun e => n (ancSelf _ _ (by simp at e ⊢; tauto))
      have ct : c ≠ t := fun e => cn (by simp [e])
      exact qc ((ql c mc i (by simpa [bar,ct] using hi) _ (mem_insert_self _ _)
        (by simp [it,ni]) cn).mp h.2.2)
    have pc (k) (hk : k ∈ insert c (G c)) (nk : k ∉ W) := (pl _ cl _ hi _ hk ni nk).mp h.2.1
    have ct : c ≠ t := by rintro rfl; exact neg (pc _ (mem_insert_self _ _) tw)
    have mc : c ∈ M := by
      by_cases cw : c ∈ W
      · exact ancSelf _ _ (sl (mem_union_right _ cw))
      exact toM c cl cw (pc _ (mem_insert_self _ _) cw)
    have jt : j ≠ t := fun e => neg (e ▸ pc _ hj nj)
    have csub : insert c (G c) ⊆ L := insert_subset cl (paClosed _ _ cl)
    exact ⟨csub hj,pc _ hj nj,(ql _ mc _ (by simpa [bar,ct] using hi) _
      (by simpa [bar,ct] using hj) (by simp [it,ni]) (by simp [jt,nj])).mp h.2.2⟩
  refine sep_coloring F' ?_ ?_ (fun c hc i hi ni j hj nj =>
    ⟨step _ hc _ hi ni _ hj nj,step _ hc _ hj nj _ hi ni⟩)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ancSelf _ _ (by simp),pb _ (by simp) bw,qb _ (by simp) (by simp [bt,bw])⟩
  intro i hi f
  rcases mem_insert.mp hi with rfl|hi
  · exact neg f.2.1
  exact qx i hi (by simp [ne_of_mem_of_not_mem hi tx,disjoint_left.mp dx hi]) f.2.2

private def Touch (G : Graph (Fin n)) (A B : Finset (Fin n)) (t a : Fin n) :=
  ∃ d ∈ ancestors G (insert t A),
    Sees G (insert t A) d t ∧ Sees G (insert t A) d a ∧ ¬ Safe G d B (insert t A)

variable {L : Finset (Fin n)}
private theorem tipGeneral (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (red : Reduced G t y A B) (cover : ∀ a ∈ A, Touch G A B t a → a ∈ L) :
    A ⊆ ancestors G (insert t L ∪ B) := by
  classical
  let H := ancestors G (insert t L ∪ B)
  intro i hi
  by_contra bad
  obtain ⟨rk,le⟩ := hg
  have hg : Acyclic G := ⟨rk,le⟩
  obtain ⟨a,ha,mx⟩ := (A \ H).exists_max_image rk ⟨i,mem_sdiff.mpr ⟨hi,bad⟩⟩
  obtain ⟨aa,an⟩ := mem_sdiff.mp ha
  have tip (c) (hc : c ∈ ancestors G ({t} ∪ B ∪ A)) (e : a ∈ G c) : False := by
    obtain ⟨j,hj,r⟩ := anc_iff_reaches.mp hc
    have nj : j ∉ H := fun u => an (ancMon (singleton_subset_iff.mpr u)
      (anc_iff_reaches.mpr ⟨j,mem_singleton_self _,r.head e⟩))
    have ja := (mem_union.mp hj).resolve_left (fun u => nj (ancSelf _ _ (by simp at u ⊢; tauto)))
    exact ((le c a e).trans_le (rank_le_reaches le r)).not_ge (mx j (mem_sdiff.mpr ⟨ja,nj⟩))
  have av : a ∈ insert t A := mem_insert_of_mem aa
  have sa := ancSelf G _ av
  have at' := ne_of_mem_of_not_mem aa ta
  apply an
  apply ancSelf
  apply mem_union_left
  apply mem_insert_of_mem
  apply cover a aa
  refine ⟨a,sa,?_,familySees sa av (mem_insert_self _ _),?_⟩
  · intro h
    unfold Safe at h
    rw [show insert t A \ {t} = A by ext; simp; grind] at h
    apply (red.1 a aa).2
    apply DSep.symm
    refine safeTip hg aa (fun c hc => tip c (ancMon ?_ hc)) h (by simp [at'])
    refine Subset.trans ?_ (ancSelf _ _)
    intro i hi; simp at hi ⊢; grind
  intro h
  apply (red.1 a aa).1
  apply DSep.symm
  rw [show insert t (A \ {a}) = insert t A \ {a} by ext; simp; grind]
  refine safeTip hg av (fun c hc => tip c (ancMon ?_ hc)) h (disjoint_left.mp ab aa)
  refine Subset.trans ?_ (ancSelf _ _)
  intro i hi; simp at hi ⊢; grind


private theorem generalWiden (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (red : Reduced G t y A B) (cover : ∀ a ∈ A, Touch G A B t a → a ∈ L)
    (inc : A ⊆ ancestors G (insert t L ∪ B))
    (hb : b ∈ B) (e : DSep G (insert t L) {b} (B \ {b})) :
    DSep G (insert t A) {b} (B \ {b}) := by
  obtain ⟨Q,qt,qb,cq⟩ := ofSep e
  rw [union_assoc,singleton_union b,← erase_eq,insert_erase hb,erase_eq] at cq
  have tQ := qt _ (mem_insert_self _ _) (fun f => tb (mem_sdiff.mp f).1)
  have big : ancestors G (insert t A) ⊆ ancestors G (insert t L ∪ B) :=
    ancMon (insert_subset (ancSelf _ _ (by simp)) inc)
  have allQ (a) (ha : a ∈ A) : Q a := by
    by_contra nq
    have at' := ne_of_mem_of_not_mem ha ta
    have av : a ∈ insert t A := mem_insert_of_mem ha
    obtain ⟨d,hd,dt,da⟩ := meetRow av (mem_insert_self t A) at' (G := G)
      (by rw [show insert t A \ {a,t} = A \ {a} by ext; simp; grind]; exact (red.1 a ha).2)
    have sf : Safe G d B (insert t A) := by
      by_contra g
      exact nq (qt _ (mem_insert_of_mem (cover _ ha ⟨d,hd,dt,da,g⟩)) (fun u =>
        disjoint_left.mp ab ha (mem_sdiff.mp u).1))
    obtain ⟨P,pb,cp,np⟩ := sf
    have nd := np (ancMon (fun _ h => ancSelf _ _ (mem_union_right _ h)) hd)
    have cl (c) (hc : c ∈ ancestors G (insert t A)) (j) (hj : j ∈ insert c (G c))
        (k) (hk : k ∈ insert c (G c)) (nj : j ∉ B) (nk : k ∉ B) : Q j ↔ Q k :=
      cq _ (big hc) _ hj _ hk (fun e => nj (mem_sdiff.mp e).1) (fun e => nk (mem_sdiff.mp e).1)
    obtain ⟨j,hj,nj,qj⟩ := seesColor hd (mem_insert_self _ _) dt cl tb pb cp nd tQ
    obtain ⟨k,hk,nk,qk⟩ := seesColor (Q := fun i => ¬ Q i) hd av da
      (fun c hc j hj k hk nj nk => not_congr (cl c hc j hj k hk nj nk)) (disjoint_left.mp ab ha) pb cp nd nq
    exact qk ((cl d hd _ hj _ hk nj nk).mp qj)
  refine sep_coloring Q ?_ (fun i hi => qb _ hi (by simp [mem_singleton.mp hi])) ?_
  · intro i hi
    exact (mem_insert.mp hi).elim (fun f => f.symm ▸ tQ) (allQ i)
  rw [union_assoc,singleton_union b,← erase_eq,insert_erase hb,erase_eq]
  intro c hc i hi ni j hj nj
  apply cq c _ i hi j hj ni nj
  apply ancMon _ hc
  rw [insert_union]
  exact insert_subset (ancSelf _ _ (by simp)) (union_subset inc (fun _ u => ancSelf _ _ (mem_union_right _ u)))


private theorem wideCut (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (red : Reduced G t y A B) (hb : b ∈ B)
    (st : Stable3 G B A t b) (e : DSep G {t} {b} (B \ {b})) : False := by
  classical
  let X := A.filter (Touch G A B t)
  have ax : X ⊆ A := filter_subset _ _
  have cover (a) (ha : a ∈ A) (h : Touch G A B t a) : a ∈ X := mem_filter.mpr ⟨ha,h⟩
  have bal : Balance G A B (insert t B) (insert t B) t b := by
    intro m M x u g
    have q := st m M x u g
    rw [ratio3,ratio3,← mul_div_assoc,← mul_div_assoc,div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
    rw [skip_eq M (mem_insert_of_mem hb),skip_eq M (mem_insert_of_mem hb)]
    exact q
  have un : DSep (bar G {t}) {b} X (insert t (B \ {b})) := by
    apply sepOne (acyclic_subgraph hg (barSub _ _))
    intro i hi a ha
    obtain rfl := mem_singleton.mp hi
    obtain ⟨aa,d,hd,dt,da,db⟩ := mem_filter.mp ha
    obtain ⟨k,hk,kt,ka,kb⟩ := upRow (mem_insert_of_mem aa) (mem_insert_self _ _) hd dt da db
    exact (cutSeparation hg ta tb ab hb Subset.rfl Subset.rfl bal hk aa kt ka kb).symm
  have sep := undoBar (ne_of_mem_of_not_mem hb tb) (fun h => tb (mem_sdiff.mp h).1) (by simp)
    (fun h => ta (ax h)) (ab.mono ax sdiff_subset) e.symm un
  exact red.2 _ hb (.inr ⟨e,generalWiden ta tb ab red cover (tipGeneral hg ta ab red cover) hb sep.symm⟩)

end Lift
section Upstream
open Pole Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y a b : Fin n} {A B : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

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

private theorem stableIndep (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (hb : b ∈ B) (st : Stable3 G B A t b)
    (nt : ¬ Reach G b t) : DSep G {t} {b} (B \ {b}) := by
  have no := noSourceStable hg tb ta ab.symm hb st nt
  have bt := ne_of_mem_of_not_mem hb tb
  let D := (insert t B).erase b
  have bd : b ∉ D := notMem_erase _ _
  have td : t ∈ D := mem_erase.mpr ⟨bt.symm,mem_insert_self _ _⟩
  have eq : B \ {b} = D.erase t := by unfold D; ext; simp; grind
  rw [eq]
  apply DSep.symm
  let z := Binary.nil (Fin n)
  let u := Function.update z t 1
  refine Binary.distinguish hg bd td (z := u) (by simp [u]) ?_
  intro M
  let W := adjusted M B A t
  let C := cond M.joint {b} D
  let F' := ratio3 M B A t b
  have ident (x : Vec n 2) : F' x * C x = W x := by
    unfold F' C W
    rw [ratio3,do_sink hg M no,cond,singleton_union,
      show insert b D = insert t B by unfold D; rw [insert_erase (mem_insert_of_mem hb)]]
    rw [mul_assoc,div_mul_div_cancel₀ (massPos M _ _),div_self (massPos M _ _),mul_one]
  have fix (w : Vec n 2) (v : Fin 2) : W (Function.update w t v) = W w := by
    unfold W
    rw [adjusted,adjusted,offUpdate ta]
    simp only [inner_sum,Function.update_idem,const_cond M.joint ta (notMem_empty t)]
  have totalW (w : Vec n 2) : ∑ v, W (Function.update w b v) = F' w := by
    have s : ∑ v, C (Function.update w b v) = 1 :=
      sum_cond_one M.joint bd w (positive_margin M _ _)
    rw [← mul_one (F' w),← s,mul_sum]
    refine sum_congr rfl fun v _ => ?_
    rw [← ident,show F' (Function.update w b v) = F' w from
      (st 2 M w _ (fun _ h => Function.update_of_ne h _ _)).symm]
  have eu : F' u = F' z := by
    rw [← totalW,← totalW]
    exact sum_congr rfl fun v _ => by rw [show u = Function.update z t 1 from rfl,Function.update_comm bt.symm,fix]
  have nn : F' z ≠ 0 := left_ne_zero_of_mul ((ident z).symm ▸ (adjPos M A B t z).ne' :
    F' z * C z ≠ 0)
  change C z = C u
  apply mul_left_cancel₀ nn
  rw [ident,← eu,ident,show u = Function.update z t 1 from rfl,fix]

private theorem upstream (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (post : t ∈ ancestors G (R 2)) :
    ∃ b ∈ R 3, Stable3 G (R 3) (R 2) t b ∧ Reaches G b t ∧
      b ∉ ancestors (under G {t}) (insert y (R 3 \ {b})) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨b,hb,s,n⟩ := away hg hr hv red post
  refine ⟨b,hb,s,?_,n⟩
  by_contra nt
  exact wideCut hg ta tb ab red hb s (stableIndep hg ta tb ab hb s nt)

end Upstream

/- Suppose a stable coordinate b of B reaches T. Pair the given model
with a binary model carrying a signal from b to T. At T the signal
chooses between two treatment distributions. The paired comparison
changes only the signal coordinate of b, so the factors belonging to
the original value of b cancel. -/
namespace Signal
open Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t b : Fin n} {A B V S : Finset (Fin n)}
abbrev Law (G : Graph (Fin n)) (t : Fin n) (m : ℕ) := Model (bar G {t}) (fun _ => Fin m)

private noncomputable def pair (P : Fin 2 → Law G t m) (L : Law G b 2) :
    Model G (fun _ => Zip m 2) where
  cpt i z v :=
    let p := (zipVal m 2).symm v
    (P (if i = t then p.2 else 0)).cpt i (fstV z) p.1 * L.cpt i (sndV z) p.2
  local_ i z w h := by
    funext v
    dsimp only
    rw [Model.local_ _ i (fstV z) (fstV w) (by
        intro j hj; simp [fstV,h j (barSub _ _ _ hj)]),
      L.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j (barSub _ _ _ hj)])]
  pos _ _ _ := mul_pos (Model.pos _ _ _ _) (L.pos _ _ _)
  norm i z := by
    rw [← Equiv.sum_comp (zipVal m 2)]
    simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type]
    rw [sum_comm]
    simp only [← sum_mul]
    refine (sum_congr rfl ?_).trans (L.norm i (sndV z))
    intro j _
    rw [(P _).norm,one_mul]

private theorem pairJoint (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (w : Fin n → Zip m 2) :
    (pair P L).joint w = (P (sndV w t)).joint (fstV w) * L.joint (sndV w) := by
  rw [Model.joint,Model.joint,Model.joint,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases e : i = t
  · subst i; simp [pair,fstV,sndV]
  simp only [pair,ite_eq_right e,tw (sndV w t) i e]
  rfl

private theorem pairSkip (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (w : Fin n → Zip m 2) :
    skipLaw b (pair P L).cpt w = skipLaw b (P (sndV w t)).cpt (fstV w) * skipLaw b L.cpt (sndV w) := by
  rw [skipLaw,skipLaw,skipLaw,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases e : i = t
  · subst i; simp [pair,fstV,sndV]
  simp only [pair,ite_eq_right e,tw (sndV w t) i e]
  rfl

private theorem zipMark (Q : (Fin n → Zip m 2) → ℝ) (R : Fin 2 → Vec n m → ℝ)
    (L : Vec n 2 → ℝ) (e : ∀ w, Q w = R (sndV w t) (fstV w) * L (sndV w))
    (ts : t ∈ S) (x : Vec n m) (z : Vec n 2) :
    marg Q S (zipV x z) = marg (R (z t)) S x * marg L S z := by
  have q := zipSum (zipV x z) S (R (z t)) L
  rw [fz,sz] at q
  rw [← q,marg_eq_agree,marg_eq_agree]
  refine sum_congr rfl fun w hw => ?_
  have k : sndV w t = z t := by simp [sndV,mem_agree.mp hw _ ts,zipV]
  rw [e,k]

private theorem marked (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (ts : t ∈ S) (x : Vec n m) (z : Vec n 2) :
    marg (pair P L).joint S (zipV x z) =
      marg (P (z t)).joint S x * marg L.joint S z :=
  zipMark _ (fun r => (P r).joint) _ (pairJoint P L tw) ts x z

private theorem markA (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (ta : t ∉ A) (x : Vec n m) (z : Vec n 2) :
    marg (pair P L).joint A (zipV x z) =
      ∑ i, marg (P i).joint A x * marg L.joint (insert t A) (Function.update z t i) := by
  rw [← sum_marg_insert _ ta,← Equiv.sum_comp (zipVal m 2)]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_marg_insert (P i).joint ta,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [show Function.update (zipV x z) t (zipVal m 2 (j,i)) =
      zipV (Function.update x t j) (Function.update z t i) by
        funext u; by_cases ut : u = t <;> simp [zipV,ut],
      marked P L tw (mem_insert_self _ _),Function.update_self]

private noncomputable def input (L : Law G b 2) (z : Vec n 2) :=
  L.cpt b z (z b)

private theorem rootSkip (L : Law G b 2) (bs : b ∈ S) (z : Vec n 2) :
    marg L.joint S z = input L z * marg (skipLaw b L.cpt) S z := by
  rw [marg_eq_agree,marg_eq_agree,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [Model.joint,← mul_prod_erase _ _ (mem_univ b),mem_agree.mp hw _ bs,
    L.local_ b w z (by simp [bar])]
  rfl

private theorem markRatio (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (st : Stable3 G B A t b) (hb : b ∈ B) (bt : b ≠ t)
    (x : Vec n m) (z u : Vec n 2) (e : ∀ i, i ≠ b → u i = z i) :
    adjusted (pair P L) B A t (zipV x z) * input L u =
      adjusted (pair P L) B A t (zipV x u) * input L z := by
  let M := pair P L
  let V := insert t B
  have bv : b ∈ V := mem_insert_of_mem hb
  have tv : t ∈ V := mem_insert_self _ _
  have q := st _ M (zipV x z) (zipV x u) (fun i h => by simp [zipV,e _ h])
  have fac (w : Vec n 2) (ew : w t = z t) :
      ratio3 M B A t b (zipV x w) =
        adjusted M B A t (zipV x w) / input L w *
        (marg (skipLaw b (P (z t)).cpt) V x / marg (P (z t)).joint V x) := by
    have p : 0 < marg (skipLaw b L.cpt) V w :=
      marg_pos (fun _ => prod_nonneg fun _ _ => (L.pos _ _ _).le) _ (prod_pos fun _ _ => L.pos _ _ _)
    have f := zipMark _ (fun r => skipLaw b (P r).cpt) _ (pairSkip P L tw) tv x w
    rw [ratio3,← skip_eq M bv,f,marked P L tw tv,ew,rootSkip L bv w,
      ← mul_assoc (marg (P _).joint _ _),mul_div_mul_right _ _ p.ne']
    rw [div_mul_div_comm, mul_comm (input L w),← mul_div_assoc]
  rw [fac z rfl,fac u (e _ bt.symm)] at q
  have p : 0 < marg (skipLaw b (P (z t)).cpt) V x :=
    marg_pos (fun _ => prod_nonneg fun _ _ => ((P _).pos _ _ _).le) _ (prod_pos fun _ _ => (P _).pos _ _ _)
  exact (div_eq_div_iff (L.pos _ _ _).ne' (L.pos _ _ _).ne').mp
    (mul_right_cancel₀ (div_pos p (positive_margin _ _ _)).ne' q)

private theorem splitZip (V : Finset (Fin n)) (x : Vec n m) (z : Vec n 2)
    (f : (Fin n → Zip m 2) → ℝ) :
    ∑ w ∈ off V (zipV x z), f w =
      ∑ q ∈ off V z, ∑ p ∈ off V x, f (zipV p q) := by
  rw [sum_comm,← sum_product']
  symm
  apply sum_nbij' (fun z => zipV z.1 z.2) (fun w => (fstV w,sndV w))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h; dsimp only at hu hv
    exact intoOff fun i hi => by simp only [zipV,memOff3 hu i hi,memOff3 hv i hi]
  · intro w h
    refine mem_product.mpr ⟨intoOff ?_,intoOff ?_⟩ <;>
      intro i hi <;> simp [fstV,sndV,memOff3 h i hi,zipV]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]
  · intro w _
    funext i; simp [zipV,fstV,sndV]
  · rintro ⟨u,v⟩ _
    rfl

private noncomputable def crossW (A B : Finset (Fin n)) (M N : Law G t m) (x : Vec n m) :=
  ∑ z ∈ off (insert t A) x, marg M.joint A z * marg N.joint {t} z * cond N.joint B (insert t A) z

private theorem selfW (hg : Acyclic G) (ta : t ∉ A)
    (M : Model G (fun _ => Fin m)) (B : Finset (Fin n)) (x : Vec n m) :
    adjusted M B A t x = ∑ z ∈ off (insert t A) x,
      marg M.joint A z * marg M.joint {t} z * cond M.joint B (insert t A) z := by
  rw [flat hg ta]; simp only [cond,mul_div_assoc']

private noncomputable def coeff (L : Law G b 2) (A B : Finset (Fin n)) (t : Fin n)
    (w : Vec n 2) (i : Fin 2) : ℝ :=
  marg L.joint (insert t A) (Function.update w t i) *
    marg L.joint {t} w * cond L.joint B (insert t A) w

private theorem pairW (hg : Acyclic G) (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (ta : t ∉ A) (B : Finset (Fin n)) (x : Vec n m) (z : Vec n 2) :
    adjusted (pair P L) B A t (zipV x z) =
      ∑ w ∈ off (insert t A) z, ∑ i, coeff L A B t w i * crossW A B (P i) (P (w t)) x := by
  rw [selfW hg ta,splitZip]
  refine sum_congr rfl fun w hw => ?_
  simp only [crossW,mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin 2)))]
  refine sum_congr rfl fun p _ => ?_
  simp only [cond,markA P L tw ta,marked P L tw (mem_singleton_self t),
    marked P L tw (mem_union_right B (mem_insert_self t A)),marked P L tw (mem_insert_self t A),
    coeff,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_div_mul_comm]
  ring

private noncomputable def diag (L : Law G b 2) (B : Finset (Fin n)) (t : Fin n) (z : Vec n 2) :=
  ∑ i, marg L.joint (insert t B) (Function.update z t i) *
    marg L.joint {t} (Function.update z t i)

private theorem coeffSum (hg : Acyclic G) (L : Law G b 2) (ta : t ∉ A)
    (B : Finset (Fin n)) (z : Vec n 2) :
    ∑ w ∈ off (insert t A) z, ∑ i, coeff L A B t w i = adjusted L B A t z := by
  rw [selfW (acyclic_subgraph hg (barSub _ _)) ta]
  simp only [coeff,← sum_mul,sum_marg_insert L.joint ta]

private theorem diagSum (L : Law G b 2) (ta : t ∉ A)
    (ab : Disjoint A B) (z : Vec n 2) :
    ∑ w ∈ off (insert t A) z, coeff L A B t w (w t) = diag L B t z := by
  rw [sum_off_insert ta,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h := sumMargSet L.joint (disjoint_insert_right.mpr ⟨ta,ab⟩) (Function.update z t i)
  rw [offUpdate ta,union_insert,union_comm A B,← union_insert] at h
  rw [← h,sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have e : marg L.joint {t} (Function.update z t i) = marg L.joint {t} (Function.update w t i) :=
    marg_congr _ _ (by simp)
  rw [e,coeff,Function.update_eq_self,cond,mul_comm _ (marg _ {t} _),mul_assoc,
    mul_div_cancel₀ _ (massPos _ _ _),mul_comm]

private def flip (P : Fin 2 → Law G t m) (r : Fin 2) := P (1-r)


/- Add the two assignments of the treatment distributions to the signal
values. The two diagonal terms have a common coefficient. Its difference
between signal values is detected by the binary copy construction. -/
private theorem bothW (hg : Acyclic G) (P : Fin 2 → Law G t m) (L : Law G b 2)
    (tw : ∀ r, Twin t (P 0).cpt (P r).cpt)
    (tw' : ∀ r, Twin t (flip P 0).cpt (flip P r).cpt)
    (ta : t ∉ A) (ab : Disjoint A B) (x : Vec n m) (z : Vec n 2) :
    let f (i j) := crossW A B (P i) (P j) x
    adjusted (pair P L) B A t (zipV x z) + adjusted (pair (flip P) L) B A t (zipV x z) =
      adjusted L B A t z * (f 0 1 + f 1 0) +
      diag L B t z * (f 0 0 + f 1 1 - (f 0 1 + f 1 0)) := by
  dsimp only
  rw [pairW hg P L tw ta,pairW hg (flip P) L tw' ta,← coeffSum hg L ta,← diagSum L ta ab,
    sum_mul,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rcases (show w t = 0 ∨ w t = 1 by omega) with e|e <;>
    simp only [Fin.sum_univ_two,flip,e,show (1 : Fin 2) - 0 = 1 by decide,show (1 : Fin 2) - 1 = 0 by decide] <;> ring

private theorem strongCopy (G : Graph (Fin n)) (a : Fin n) :
    ∃ (M : Model G (fun _ => Fin 2)) (x : Fin 2 → Vec n 2),
      (∀ i, Reach G a i → ∀ j, x j i = j) ∧ (15/16 : ℝ) < M.joint (x 0) ∧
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
  refine ⟨M,x,fun i hi => by simp [x,show U i from hi],?_,?_⟩
  · apply (hlarge (univ : Finset (Fin n)).card (by simp)).trans_le
    unfold Model.joint
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ => hq.le) fun i hi => ?_
    have e : prediction i (x 0) = x 0 i := by simp [prediction,x]
    simp only [M,e,ite_true]
    linarith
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


private theorem ub (f : Vec n 2 → ℝ) (nn : ∀ w, 0 ≤ f w) (norm : ∑ w, f w = 1)
    (S : Finset (Fin n)) (z : Vec n 2) : marg f S z ≤ 1 := by
  rw [← norm,marg]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun w _ _ => nn w)

private theorem detector (hg : Acyclic G) (p : Reaches G b t) (bt : b ≠ t)
    (hb : b ∈ B) :
    ∃ (L : Law G b 2) (z u : Vec n 2), (∀ i, i ≠ b → u i = z i) ∧
      diag L B t z * input L u ≠ diag L B t u * input L z := by
  let K := bar G {b}
  have ac := acyclic_subgraph hg (barSub G b)
  obtain ⟨L,x,h,high,doH⟩ := strongCopy K b
  have xt := h _ (bar_reaches_from hg p)
  have xb := h b .refl
  let z := x 0
  let u := Function.update z b 1
  refine ⟨L,z,u,fun _ e => Function.update_of_ne e _ _,?_⟩
  have nn (w) : 0 ≤ L.joint w := (joint_pos L w).le
  have sn : ∑ w, L.joint w = 1 := by rw [← L.doJoint_empty z,L.sum_doJoint ac]
  have ho (S : Finset (Fin n)) : (15/16 : ℝ) < marg L.joint S z := by
    apply high.trans_le
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => nn w) (mem_agree.mpr fun _ _ => rfl)
  have dz : (1/2:ℝ) < diag (G := G) L B t z := by
    unfold diag
    apply lt_of_lt_of_le _ (single_le_sum (f := fun i =>
      marg L.joint (insert t B) (Function.update z t i) *
      marg L.joint {t} (Function.update z t i))
      (fun _ _ => mul_nonneg (positive_margin _ _ _).le (positive_margin _ _ _).le)
      (mem_univ 0))
    rw [show Function.update z t 0 = z by exact (xt 0) ▸ Function.update_eq_self t z]
    exact lt_trans (by norm_num : (1/2:ℝ) < 15/16 * (15/16))
      (mul_lt_mul (ho _) (ho _).le (by norm_num) (positive_margin _ _ _).le)
  have iz : input (G := G) L z ≤ 1 := by
    unfold input
    exact (single_le_sum (fun v _ => (L.pos b z v).le) (mem_univ (z b))).trans_eq (L.norm b z)
  have iu : 0 < input (G := G) L u := L.pos _ _ _
  let D := L.doJoint {b} (x 1)
  have norm : ∑ w, D w = 1 := L.sum_doJoint ac _ _
  have nd (w) : 0 ≤ D w := L.doJoint_nonneg _ _ _
  have h0 : marg D (insert t B) (Function.update u t 0) < 1 - 15/16 := by
    apply marginal_lt_of_outside D nd norm _ _ (x 1) _ (doH 1)
    intro e
    have r := e _ (mem_insert_self _ _)
    rw [xt,Function.update_self] at r
    contradiction
  have h1 : marg L.joint {t} (Function.update u t 1) < 1 - 15/16 := by
    apply marginal_lt_of_outside L.joint nn sn _ _ (x 0) _ high
    intro e
    have r := e _ (mem_singleton_self _)
    rw [xt,Function.update_self] at r
    contradiction
  have r (i : Fin 2) :
      marg L.joint (insert t B) (Function.update u t i) =
        input (G := G) L u * marg D (insert t B) (Function.update u t i) := by
    let v := Function.update u t i
    have k : v b = 1 := by simp [v,u,bt]
    rw [rootSkip (G := G) L (mem_insert_of_mem hb),skip_eq _ (mem_insert_of_mem hb),
      L.doJoint_congr {b} (x0 := v) (x0' := x 1) (by simp [xb,k])]
    unfold input
    rw [L.local_ b v u (by simp [K,bar]),Function.update_of_ne bt]
  have du : diag (G := G) L B t u < input L u * (1/2) := by
    rw [diag,Fin.sum_univ_two,r,r,mul_assoc,mul_assoc,← mul_add]
    apply mul_lt_mul_of_pos_left _ iu
    have p0 := mul_le_of_le_one_right (show 0 ≤ marg D (insert t B) (Function.update u t 0) from sum_nonneg fun _ _ => nd _)
      (ub L.joint nn sn {t} (Function.update u t 0))
    have p1 := mul_le_of_le_one_left (positive_margin L {t} (Function.update u t 1)).le
      (ub D nd norm (insert t B) (Function.update u t 1))
    linarith
  have hu : 0 ≤ diag (G := G) L B t u :=
    sum_nonneg fun _ _ => mul_nonneg (positive_margin _ _ _).le (positive_margin _ _ _).le
  exact ne_of_gt ((mul_le_of_le_one_right hu iz).trans_lt (du.trans (by
    rw [mul_comm]; exact mul_lt_mul_of_pos_right dz iu)))

end Signal
namespace Signal
open Pole
variable {n m : ℕ} {G : Graph (Fin n)} {t b : Fin n} {A B V S : Finset (Fin n)}

private theorem quadratic (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (hb : b ∈ B) (bt : b ≠ t) (p : Reaches G b t) (st : Stable3 G B A t b)
    (M N : Law G t m) (mn : Twin t M.cpt N.cpt) (x : Vec n m) :
    crossW A B M M x + crossW A B N N x = crossW A B M N x + crossW A B N M x := by
  obtain ⟨L,z,u,e,nz⟩ := detector hg p bt hb
  let P : Fin 2 → Law G t m := fun i => if i = 0 then M else N
  have tw (r) : Twin t (P 0).cpt (P r).cpt := by
    intro i hi
    by_cases a : r = 0 <;> simp [P,a,mn _ hi]
  have tw' (r) : Twin t (flip P 0).cpt (flip P r).cpt :=
    fun i hi => (tw _ _ hi).symm.trans (tw _ _ hi)
  have q := markRatio P L tw st hb bt x z u e
  have r := markRatio (flip P) L tw' st hb bt x z u e
  have q' := congrArg₂ (· + ·) q r
  rw [← add_mul,← add_mul,bothW hg P L tw tw' ta ab,bothW hg P L tw tw' ta ab] at q'
  have v := markRatio (fun _ => M) L (fun _ _ _ => rfl) st hb bt x z u e
  have val (w) : adjusted (pair (fun _ => M) L) B A t (zipV x w) =
      adjusted L B A t w * crossW A B M M x := by
    rw [pairW hg _ _ (fun _ _ _ => rfl) ta,← coeffSum hg L ta]
    simp only [sum_mul]
  rw [val,val] at v
  have nzM : crossW A B M M x ≠ 0 := by
    change (∑ z ∈ off (insert t A) x, marg M.joint A z * marg M.joint {t} z *
      cond M.joint B (insert t A) z) ≠ 0
    rw [← selfW (acyclic_subgraph hg (barSub _ _)) ta]
    exact (adjPos M A B t x).ne'
  rw [mul_right_comm,mul_right_comm (adjusted _ _ _ _ u)] at v
  have vl := mul_right_cancel₀ nzM v
  simp only [P,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false] at q'
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ (sub_ne_zero.mpr nz)
  rw [mul_zero]
  linarith only [q',congrArg (· * (crossW A B M N x + crossW A B N M x)) vl]

private theorem avgDiff {k : ℕ} (p f : Fin k → ℝ) (v : Fin k) (a r : ℝ)
    (one : ∑ u, p u = 1) (tot : ∑ u, p u * f u = a) :
    ∑ u, p u * ((a - (a + f u)/2) * (p v - (p v + if v = u then 1 else 0)/2) * r) =
      (p v * f v * r - a * p v * r)/4 := by
  have e (u) : p u * ((a - (a + f u)/2) * (p v - (p v + if v = u then 1 else 0)/2) * r) =
      (p u * (a * p v) - p u * f u * p v + if v = u then p u * f u - p u * a else 0) * (r/4) := by
    split <;> ring
  simp only [e,← sum_mul,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,one,tot]
  ring


/- The quadratic identity makes the average product of the two changes
in marginal weights zero. Using the half-point-mass tilts, this product
averages to one quarter of the discrepancy between the true law of B
and W(B). Hence the two laws coincide in every model with T a root. -/
private theorem signalW (hg : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (ab : Disjoint A B)
    (hb : b ∈ B) (reach : Reaches G b t) (st : Stable3 G B A t b)
    (M : Law G t m) (x : Vec n m) :
    adjusted M B A t x = marg M.joint B x := by
  let V := insert t A
  let N := tilted M t
  let p := M.cpt t x
  let f (z : Vec n m) (u : Fin m) := cond M.joint A {t} (Function.update z t u)
  let g (z : Vec n m) := cond M.joint B V z
  let a (z : Vec n m) := marg M.joint A z
  let w (z : Vec n m) := a z * p (z t) * g z
  let dif (u : Fin m) (z : Vec n m) :=
    (a z - (a z + f z u)/2) * (p (z t) - (p (z t) + if z t = u then 1 else 0)/2) * g z
  have ac := acyclic_subgraph hg (barSub G t)
  have root : bar G {t} t = ∅ := by simp [bar]
  have pt (z) : marg M.joint {t} z = p (z t) := by
    rw [rootMass ac root,M.local_ t z x (by simp [root])]
  have pt' (u z) : marg (N u).joint {t} z = (p (z t) + if z t = u then 1 else 0)/2 := by
    rw [rootMass ac root,(N u).local_ t z x (by simp [root])]
    simp [N,p,tilted]
  have am (u z) : marg (N u).joint A z = (a z + f z u)/2 := by
    have e := tiltMean ac root M u A ta z
    have k (W : Law G t m) : cond W.joint A ∅ z = marg W.joint A z := by
      rw [cond,union_empty,marg_empty,← W.doJoint_empty z,W.sum_doJoint ac,div_one,W.doJoint_empty]
    rw [k,k] at e
    exact e
  have zero (u) : ∑ z ∈ off V x, dif u z = 0 := by
    have tw : Twin t M.cpt (N u).cpt := by
      intro i hi; funext w v; simp [N,tilted,hi]
    have q := quadratic hg ta ab hb (ne_of_mem_of_not_mem hb tb) reach st M (N u) tw x
    simp only [crossW,← sum_add_distrib] at q
    apply Eq.trans _ (sub_eq_zero.mpr q)
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    have kn : cond (N u).joint B V z = g z :=
      tiltKeep root M u (mem_insert_self _ _) B _
    rw [pt,pt',am,kn]
    unfold dif a g V; ring
  have mass (z : Vec n m) : ∑ u, p u * f z u = a z := by
    have k := tot M A ∅ ta (notMem_empty t) z
    have c (w) : cond M.joint {t} ∅ w = p (w t) := by
      rw [cond,union_empty,marg_empty,← M.doJoint_empty w,M.sum_doJoint ac,div_one,M.doJoint_empty,pt]
    rw [show cond M.joint A ∅ z = a z by
      rw [cond,union_empty,marg_empty,← M.doJoint_empty z,M.sum_doJoint ac,div_one,M.doJoint_empty]] at k
    simpa only [f,insert_empty_eq,c,Function.update_self,mul_comm] using k
  have localSum (z : Vec n m) : ∑ u, p u * dif u z =
      (marg M.joint (V ∪ B) z - w z) / 4 := by
    unfold dif
    rw [avgDiff p (f z) _ _ _ (M.norm _ _) (mass z)]
    have e : p (z t) * f z (z t) = marg M.joint V z := by
      unfold f V
      rw [Function.update_eq_self,cond,union_comm,singleton_union,pt,
        mul_div_cancel₀ _ (M.pos _ _ _).ne']
    rw [e,union_comm V B,show marg M.joint V z * g z = marg M.joint (B ∪ V) z by
      unfold g; rw [cond,mul_div_cancel₀ _ (massPos _ _ _)]]
  have q : ∑ u, p u * (∑ z ∈ off V x, dif u z) = 0 := by simp [zero]
  simp only [mul_sum] at q
  rw [sum_comm] at q
  simp only [localSum,← sum_div,sum_sub_distrib] at q
  rw [sumMargSet M.joint (disjoint_insert_left.mpr ⟨tb,ab⟩)] at q
  rw [selfW ac ta]
  simp only [pt]
  change ∑ z ∈ off V x, w z = _
  linarith only [q]

end Signal

section FinalProof
open Pole Adjustment
variable {n : ℕ} {G : Graph (Fin n)} {t y a b : Fin n} {A B : Finset (Fin n)}
    {R : Fin 4 → Finset (Fin n)}

private theorem upstreamPath (_hg : Acyclic G) (tb : t ∉ B) (_hb : b ∈ B)
    (r : Reaches G b t) (out : b ∉ ancestors (under G {t}) (insert y (B \ {b}))) :
    ¬ DSep (under G {t}) {t} {b} (B \ {b}) := by
  intro s
  obtain ⟨P,pt,pb,cl⟩ := ofSep s
  let K := under G {t}
  have p : Reaches K b t := by
    suffices ∀ u, Reaches G u t → Reaches K u t from this b r
    intro u ru
    induction ru using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head i j e _ ih =>
      by_cases it : i = t
      · subst i; exact .refl
      exact ih.head (mem_sdiff.mpr ⟨e,by simp [it]⟩)
  have pos : ∀ j, Reaches K b j → Reaches K j t → ¬ P j := by
    intro j h
    induction h with
    | refl => exact fun _ => pb _ (mem_singleton_self _) (by simp)
    | @tail i j h e ih =>
      intro jt pj
      have safe (i) (r : Reaches K b i) : i ∉ B \ {b} := fun q =>
        out (anc_iff_reaches.mpr ⟨_,mem_insert_of_mem q,r⟩)
      have hc : j ∈ ancestors K ({t} ∪ {b} ∪ (B \ {b})) := anc_iff_reaches.mpr ⟨t,by simp,jt⟩
      exact ih (jt.head e)
        ((cl j hc i (mem_insert_of_mem e) j (mem_insert_self _ _) (safe _ h) (safe _ (h.tail e))).mpr pj)
  exact pos t p .refl (pt _ (mem_singleton_self _) (fun h => tb (mem_sdiff.mp h).1))

private theorem postImpossible (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (post : t ∈ ancestors G (R 2)) : False := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨b,hb,st,r,out⟩ := upstream hg hr hv red post
  obtain ⟨a,ha,d,hd,dt,da,db⟩ := postRow hg hr hv red post
  obtain ⟨k,hk,kt,ka,kb⟩ := upRow (mem_insert_of_mem ha) (mem_insert_self _ _) hd dt da db
  have bal : Balance G (R 2) (R 3) (insert t (R 3)) (insert t (R 3)) t b := by
    intro m M x u g
    have q := st m M x u g
    rw [ratio3,ratio3,← mul_div_assoc,← mul_div_assoc,div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
    rw [skip_eq M (mem_insert_of_mem hb),skip_eq M (mem_insert_of_mem hb)]
    exact q
  apply upstreamPath hg tb hb r out
  exact (cutBoth hg ta tb ab hb Subset.rfl Subset.rfl bal hk ha kt ka kb).2
    (fun _ M x => Signal.signalW hg ta tb ab hb r st M x)

end FinalProof

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hg R t y hr hv
  refine reduce_necessary hg ?_ hr hv
  intro R hr hv red
  by_cases pre : t ∈ ancestors G (R 2)
  · exact (postImpossible hg hr hv red pre).elim
  exact preCase hg hr hv red pre

end IdTheory.Discovered.Shape37

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape37.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape37.C IdTheory.Discovered.Shape37.D) :=
  IdTheory.Discovered.Shape37.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape37.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape37.C IdTheory.Discovered.Shape37.D) :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape37.necessary

#print axioms IdTheory.Discovered.Shape37.necessary
