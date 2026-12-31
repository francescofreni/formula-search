import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula

namespace IdTheory.Discovered.Shape36

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | a, b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[bar T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar T])) ∨ (({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {A, B} | {} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2]) (.dsep ⟨[0], []⟩ [0] [2] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[0], []⟩ [0] [3] []))) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.dsep ⟨[0], []⟩ [0] [2, 3] []))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G)) ∨ (({T, B} ⊥ {C} | {A} in G) ∧ ({T, Y, B} ⊥ {C} | {A} in G))); from B: (({Y} ⊥ {C} | {T, A, B} in G) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2])) (.and (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [0, 1, 3] [4] [2])))), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])))]
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

open Function (update)

private theorem sum_single_off (t : ι) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {t} x, f z = ∑ u : V t, f (update x t u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty t) x f

private theorem sum_marg_off (f : (∀ i, V i) → ℝ) {S D : Finset ι}
    (hd : Disjoint D S) (x : ∀ i, V i) :
    ∑ z ∈ off D x, marg f (S ∪ D) z = marg f S x := by
  induction D using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert a D ha ih =>
    obtain ⟨haS, hD⟩ := disjoint_insert_left.mp hd
    have ha' : a ∉ S ∪ D := by simp [haS, ha]
    rw [sum_off_insert ha, union_insert]
    simp only [sum_marg_insert f ha']
    exact ih hD

private theorem joint_pos (M : Model G V) (D : Finset ι) (z : ∀ i, V i) :
    0 < marg M.joint D z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos ∅ D z

private theorem joint_sum (hG : Acyclic G) (M : Model G V) (z : ∀ i, V i) :
    ∑ w, M.joint w = 1 := by
  rw [← M.doJoint_empty z]
  exact M.sum_doJoint hG ∅ z

private theorem drop_obs (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {U E S : Finset ι} (hUE : Disjoint U E) (hUS : Disjoint U S) (hES : Disjoint E S)
    (hs : DSep G U E S) (z : ∀ i, V i) :
    cond M.joint U (E ∪ S) z = cond M.joint U S z := by
  simpa only [M.doJoint_empty] using
    dc.rule1 G hG M ∅ U E S z z (fun _ _ => rfl) (by simp) (by simp) (by simp)
      hUE hUS hES (by simpa using hs)

/-- Adjust for a set D whose distribution is unchanged by the intervention.
For the empty set normalization supplies that equality directly. -/
private theorem adjust (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y : ι} {D : Finset ι} (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D)
    (h2 : DSep (under G {t}) {t} {y} D)
    (h3 : D = ∅ ∨ DSep (bar G {t}) {t} D ∅) (x : ∀ i, V i) :
    ∑ z ∈ off D x, marg M.joint D z * cond M.joint {y} (insert t D) z =
      M.effect t y x := by
  refine Eq.trans ?_ (sum_marg_off (M.doJoint {t} x)
    (D := D) (S := {y}) (disjoint_singleton_right.mpr hy) x)
  refine sum_congr rfl fun z hz => ?_
  have he : M.doJoint {t} z = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact (mem_filter.mp hz).2 _ ht
  have hc : cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
    simpa only [M.doJoint_empty, empty_union, singleton_union] using
      dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl) (by simp) (by simp) (by simp)
        (disjoint_singleton.mpr hty.symm) (disjoint_singleton_left.mpr hy)
        (disjoint_singleton_left.mpr ht) (by simpa using h2.symm)
  have hm : marg (M.doJoint {t} z) D z = marg M.joint D z := by
    rcases h3 with rfl | hs
    · rw [marg_empty, marg_empty, M.sum_doJoint hG, joint_sum hG M z]
    · simpa only [empty_union, M.doJoint_empty, cond, union_empty, marg_empty,
        M.sum_doJoint hG, joint_sum hG M z, div_one] using
        dc.rule3 G hG M ∅ D {t} ∅ z z (fun _ _ => rfl) (by simp) (by simp) (by simp)
          (disjoint_singleton_right.mpr ht) (by simp) (by simp) (by simpa using hs.symm)
  rw [hc, ← hm, ← he, cond, mul_div_cancel₀ _ (M.marg_doJoint_pos {t} D z).ne']

/-- After absorbing the marginal of A into the inner sum, the weight
is a mixture over the treatment of products of conditional laws. -/
private noncomputable def weight (M : Model G V) (t : ι) (A B : Finset ι)
    (z : ∀ i, V i) : ℝ :=
  ∑ u : V t, marg M.joint (insert t A) (update z t u) *
    cond M.joint B {t} (update z t u)

private theorem weight_eq (hG : Acyclic G) (M : Model G V) {t : ι}
    {A : Finset ι} (B : Finset ι) (hta : t ∉ A) (z : ∀ i, V i) :
    cond M.joint A ∅ z *
      (∑ w ∈ off {t} z, cond M.joint B {t} w * cond M.joint {t} A w) =
      weight M t A B z := by
  have ha : cond M.joint A ∅ z = marg M.joint A z := by
    rw [cond, union_empty, marg_empty, joint_sum hG M z, div_one]
  rw [ha, sum_single_off, mul_sum, weight]
  refine sum_congr rfl fun u _ => ?_
  have e : marg M.joint A (update z t u) = marg M.joint A z :=
    marg_congr _ _ fun _ hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hta) _ _
  rw [← e, mul_comm (cond M.joint B {t} _), ← mul_assoc,
    cond, singleton_union, mul_div_cancel₀ _ (joint_pos M _ _).ne']

private theorem weight_swap (M : Model G V) (t : ι) (A B : Finset ι) (z : ∀ i, V i) :
    weight M t A B z = weight M t B A z := by
  unfold weight
  refine sum_congr rfl fun u _ => ?_
  simp only [cond, union_singleton, ← mul_div_assoc]
  rw [mul_comm]

private theorem weight_empty (M : Model G V) {t : ι} {B : Finset ι}
    (htb : t ∉ B) (z : ∀ i, V i) :
    weight M t ∅ B z = marg M.joint B z := by
  rw [weight_swap, weight]
  simp only [cond, empty_union, div_self (joint_pos M _ _).ne', mul_one]
  exact sum_marg_insert M.joint htb z

private theorem weight_joint (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t : ι} {A B : Finset ι} (hta : t ∉ A) (htb : t ∉ B) (hab : Disjoint A B)
    (hs : DSep G A B {t}) (z : ∀ i, V i) :
    weight M t A B z = marg M.joint (A ∪ B) z := by
  rw [weight, ← sum_marg_insert M.joint (w := t) (S := A ∪ B) (by simp [hta, htb]) z]
  refine sum_congr rfl fun u _ => ?_
  have hc := drop_obs dc hG M hab.symm (disjoint_singleton_right.mpr htb)
    (disjoint_singleton_right.mpr hta) hs.symm (update z t u)
  rw [union_singleton] at hc
  rw [← hc, cond, mul_div_cancel₀ _ (joint_pos M _ _).ne', union_insert, union_comm B A]

private theorem cond_update (M : Model G V) {c : ι} {U S : Finset ι}
    (hc : c ∉ U ∪ S) (z : ∀ i, V i) (u : V c) :
    cond M.joint U S (update z c u) = cond M.joint U S z :=
  cond_congr _ _ _ fun _ hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hc) _ _

/-- Marginalizing a coordinate of a role commutes with taking the mixture. -/
private theorem weight_sum_insert (M : Model G V) {t c : ι} {A B : Finset ι}
    (hc : c ≠ t) (ha : c ∉ A) (hb : c ∉ B) (z : ∀ i, V i) :
    ∑ v : V c, weight M t (insert c A) B (update z c v) = weight M t A B z := by
  unfold weight
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have h := cond_update M (show c ∉ B ∪ {t} by simp [hb,hc]) (update z t u)
  simp only [Function.update_comm hc, h, ← sum_mul, insert_comm t c,
    sum_marg_insert M.joint (show c ∉ insert t A by simp [hc,ha])]

private noncomputable def average (M : Model G V) (t y : ι) (A B S : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, weight M t A B z * cond M.joint {y} S z

private noncomputable def score (M : Model G V) (t y : ι) (A B : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  average M t y A B (insert t (A ∪ B)) x

private theorem average_swap (M : Model G V) (t y : ι) (A B S : Finset ι)
    (x : ∀ i, V i) :
    average M t y A B S x = average M t y B A S x := by
  unfold average
  rw [union_comm A B]
  exact sum_congr rfl fun z _ => congrArg (· * _) (weight_swap M t A B z)

private theorem score_swap (M : Model G V) (t y : ι) (A B : Finset ι) (x : ∀ i, V i) :
    score M t y A B x = score M t y B A x := by
  unfold score
  rw [average_swap, union_comm A B]

private theorem average_ignore (M : Model G V) {t y : ι} {A B S : Finset ι}
    (hta : t ∉ A) (hya : y ∉ A) (hab : Disjoint A B) (has : Disjoint A S)
    (x : ∀ i, V i) :
    average M t y A B S x = average M t y ∅ B S x := by
  induction A using Finset.induction_on with
  | empty => rfl
  | @insert c A hc ih =>
    obtain ⟨hcb, hab⟩ := disjoint_insert_left.mp hab
    obtain ⟨hcs, has⟩ := disjoint_insert_left.mp has
    simp only [mem_insert, not_or] at hta hya
    rw [← ih hta.2 hya.2 hab has]
    unfold average
    rw [insert_union, sum_off_insert (by simp [hc, hcb])]
    refine sum_congr rfl fun z _ => ?_
    have he := cond_update M (show c ∉ ({y} : Finset ι) ∪ S by simp [Ne.symm hya.1,hcs]) z
    simp only [he, ← sum_mul, weight_sum_insert M (Ne.symm hta.1) hc hcb]

private theorem average_adjust (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y : ι} {B : Finset ι} (hty : t ≠ y) (ht : t ∉ B) (hy : y ∉ B)
    (h2 : DSep (under G {t}) {t} {y} B)
    (h3 : B = ∅ ∨ DSep (bar G {t}) {t} B ∅) (x : ∀ i, V i) :
    average M t y ∅ B (insert t B) x = M.effect t y x := by
  simp only [average, empty_union, weight_empty M ht]
  exact adjust dc hG M hty ht hy h2 h3 x

private theorem no_covariates (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y : ι} {A B : Finset ι} (hty : t ≠ y) (hta : t ∉ A) (htb : t ∉ B)
    (hya : y ∉ A) (hyb : y ∉ B) (hab : Disjoint A B)
    (h1 : DSep G {y} (A ∪ B) {t}) (h2 : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ i, V i) :
    score M t y A B x = M.effect t y x := by
  have he := drop_obs dc hG M (by simp [hya,hyb]) (by simp [hty.symm])
    (by simp [hta,htb]) h1
  rw [union_singleton] at he
  have e : score M t y A B x = average M t y A B {t} x := by
    simp only [score, average, he]
  rw [e, average_ignore M hta hya hab (by simp [hta]), average_swap,
    average_ignore M htb hyb (by simp) (by simp [htb])]
  exact average_adjust dc hG M hty (notMem_empty t) (notMem_empty y) h2 (.inl rfl) x

private theorem one_covariate (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y : ι} {A B : Finset ι} (hty : t ≠ y) (hta : t ∉ A) (htb : t ∉ B)
    (hya : y ∉ A) (hyb : y ∉ B) (hab : Disjoint A B)
    (h1 : DSep G {y} A (insert t B)) (h2 : DSep (under G {t}) {t} {y} B)
    (h3 : DSep (bar G {t}) {t} B ∅) (x : ∀ i, V i) :
    score M t y A B x = M.effect t y x := by
  have hd : Disjoint A (insert t B) := disjoint_insert_right.mpr ⟨hta,hab⟩
  have he := drop_obs dc hG M (by simp [hya]) (by simp [hty.symm,hyb]) hd h1
  rw [union_insert] at he
  have e : score M t y A B x = average M t y A B (insert t B) x := by
    simp only [score, average, he]
  rw [e, average_ignore M hta hya hab hd]
  exact average_adjust dc hG M hty htb hyb h2 (.inr h3) x

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
variable {R : Fin 4 → Finset (Fin n)}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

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

private theorem eval_score (hG : Acyclic G) (hr : Binding R t y)
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = score M t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, singleton_union, score, average]
  refine sum_congr rfl fun z _ => ?_
  rw [← weight_eq hG M (R 3) (apart hr).2.1 z, mul_assoc, mul_comm (cond M.joint {y} _ _)]
  rfl

private theorem base_case (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (hc : C.HoldsSets G R)
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = M.effect t y x := by
  rw [eval_score hG hr]
  obtain ⟨hty,hta,htb,hya,hyb,hab⟩ := apart hr
  simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome] at hc
  rcases hc with ⟨h1,h2⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · exact no_covariates dc hG M hty hta htb hya hyb hab h1 h2 x
  · rw [score_swap]
    exact one_covariate dc hG M hty htb hta hyb hya hab.symm h1 h2 h3 x
  · exact one_covariate dc hG M hty hta htb hya hyb hab h1 h2 h3 x
  · simp only [score, average, weight_joint dc hG M hta htb hab h1]
    exact adjust dc hG M hty (by simp [hta,htb]) (by simp [hya,hyb]) h2 (.inr h3) x

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

open Function (update)

/-- If the conditional of c given S and B depends only on A inside S,
summing out B leaves the same factor for c. -/
private theorem split_marg (M : Model G V) {c : ι} {S A B : Finset ι}
    (hb : Disjoint B S) (hc : c ∉ B) (ha : A ⊆ S)
    (he : ∀ w, cond M.joint {c} (S ∪ B) w = cond M.joint {c} A w)
    (z : ∀ i, V i) :
    marg M.joint (insert c S) z = marg M.joint S z * cond M.joint {c} A z := by
  have hd := disjoint_insert_right.mpr ⟨hc,hb⟩
  rw [← sum_marg_off M.joint hd z, ← sum_marg_off M.joint hb z, sum_mul, insert_union]
  refine sum_congr rfl fun w hw => ?_
  have eq : cond M.joint {c} A w = cond M.joint {c} A z := by
    apply cond_congr
    intro i hi
    apply (mem_filter.mp hw).2
    rcases mem_union.mp hi with hi|hi
    · rwa [mem_singleton.mp hi]
    · exact disjoint_left.mp hb.symm (ha hi)
  rw [← eq, ← he, cond, singleton_union, mul_div_cancel₀ _ (joint_pos M _ _).ne']

/-- The variable c has the same conditional distribution in the weight
and in the observed law given the remaining roles and the treatment. -/
private theorem weight_insert (M : Model G V) {t c : ι} {A B : Finset ι}
    (hta : t ∉ A) (htb : t ∉ B) (hab : Disjoint A B)
    (hc : c ≠ t) (hb : c ∉ B)
    (he : ∀ w, cond M.joint {c} (insert t (A ∪ B)) w = cond M.joint {c} A w)
    (z : ∀ i, V i) :
    weight M t (insert c A) B z =
      weight M t A B z * cond M.joint {c} (insert t (A ∪ B)) z := by
  have hs := split_marg M (disjoint_insert_right.mpr ⟨htb,hab.symm⟩) hb
    (subset_insert t A) (by simpa only [insert_union] using he)
  rw [he, weight, weight, sum_mul]
  refine sum_congr rfl fun u _ => ?_
  have ht := cond_update M (show t ∉ ({c} : Finset ι) ∪ A by simp [hc.symm,hta]) z u
  rw [insert_comm t c, hs, ht, mul_right_comm]

private theorem weight_update (M : Model G V) {t c : ι} {A B : Finset ι}
    (hc : c ≠ t) (ha : c ∉ A) (hb : c ∉ B) (z : ∀ i, V i) (v : V c) :
    weight M t A B (update z c v) = weight M t A B z := by
  unfold weight
  refine sum_congr rfl fun u _ => ?_
  rw [Function.update_comm hc,
    cond_update M (show c ∉ B ∪ {t} by simp [hc,hb])]
  congr 1
  exact marg_congr _ _ fun _ hi => Function.update_of_ne
    (ne_of_mem_of_not_mem hi (show c ∉ insert t A by simp [hc,ha])) _ _

/-- Remove c from the first role. Either the outcome ignores c, or
the law of total probability integrates it against its conditional law. -/
private theorem erase_first (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y c : ι} {A B : Finset ι}
    (hty : t ≠ y) (hta : t ∉ A) (htb : t ∉ B) (hya : y ∉ A) (hyb : y ∉ B)
    (hab : Disjoint A B) (ha : c ∉ A) (hb : c ∉ B) (ht : c ≠ t) (hy : c ≠ y)
    (hd : DSep G {y} {c} (insert t (A ∪ B)) ∨ DSep G (insert t B) {c} A)
    (x : ∀ i, V i) :
    score M t y (insert c A) B x = score M t y A B x := by
  have hcs : c ∉ insert t (A ∪ B) := by simp [ha,hb,ht]
  unfold score average
  rw [insert_union, sum_off_insert (by simp [ha,hb]), insert_comm t c]
  refine sum_congr rfl fun z _ => ?_
  rcases hd with hd | hd
  · have he := drop_obs dc hG M (by simp [hy.symm]) (by simp [hty.symm,hya,hyb])
      (disjoint_singleton_left.mpr hcs) hd
    rw [singleton_union] at he
    have he' := cond_update M
      (show c ∉ ({y} : Finset ι) ∪ insert t (A ∪ B) by simp [hy,ht,ha,hb]) z
    simp only [he, he', ← sum_mul, weight_sum_insert M ht ha hb]
  · have he := drop_obs dc hG M (by simp [ht,hb]) (by simp [ha])
      (disjoint_insert_left.mpr ⟨hta,hab.symm⟩) hd.symm
    rw [insert_union, union_comm B A] at he
    have htot := cond_total M.joint hcs hy.symm z (fun _ => joint_pos M _ _)
    rw [htot, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [weight_insert M hta htb hab ht hb he, weight_update M ht ha hb, mul_assoc]

end

section
variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
variable {R : Fin 4 → Finset (Fin n)}
variable {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem removal_preserves (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
    (hr : Binding R t y) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  have hr' := removed hr i v
  rw [eval_score hG hr, eval_score hG hr']
  obtain ⟨hty,hta,htb,hya,hyb,hab⟩ := apart hr'
  obtain ⟨_,hta₀,htb₀,hya₀,hyb₀,hab₀⟩ := apart hr
  have h0 : isolateRole R i v 0 = {t} := hr'.treatment
  have h1 : isolateRole R i v 1 = {y} := hr'.outcome
  have h2 : isolateRole R i v 2 = remove R i v 2 := rfl
  have h3 : isolateRole R i v 3 = remove R i v 3 := rfl
  have h4 : isolateRole R i v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  have hins : insert v (remove R i v i.succ.succ) = R i.succ.succ := by
    rw [remove, Function.update_self, ← erase_eq, insert_erase hv]
  have hnot : v ∉ remove R i v i.succ.succ := by simp [remove]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change insert v (remove R 0 v 2) = R 2 at hins
    have e : remove R 0 v 3 = R 3 := by
      change Function.update R 2 (R 2 \ {v}) 3 = _
      rw [Function.update_of_ne (by decide)]
    rw [← hins, ← e]
    refine erase_first dc hG M hty hta htb hya hyb hab hnot
      (by rw [e]; exact disjoint_left.mp hab₀ hv)
      (ne_of_mem_of_not_mem hv hta₀) (ne_of_mem_of_not_mem hv hya₀) ?_ x
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4] at hd
    rcases hd with h|⟨_,h⟩|⟨h,_⟩
    · exact .inl h
    · exact .inr h
    · exact .inr h
  · change v ∈ R 3 at hv
    change insert v (remove R 1 v 3) = R 3 at hins
    have e : remove R 1 v 2 = R 2 := by
      change Function.update R 3 (R 3 \ {v}) 2 = _
      rw [Function.update_of_ne (by decide)]
    rw [← hins, ← e, score_swap, score_swap M t y (remove R 1 v 2) (remove R 1 v 3)]
    refine erase_first dc hG M hty htb hta hyb hya hab.symm hnot
      (by rw [e]; exact disjoint_left.mp hab₀.symm hv)
      (ne_of_mem_of_not_mem hv htb₀) (ne_of_mem_of_not_mem hv hyb₀) ?_ x
    simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4] at hd
    rw [union_comm]
    exact hd.imp_right And.right

end

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hr hp card M x
  change Crit.Pruned C D G R at hp
  induction hp with
  | base R hc => exact base_case (dc n card) hG hr hc M x
  | step R i v hv hd _ ih =>
    exact (removal_preserves (dc n card) hG hr i v hv hd M x).trans (ih (removed hr i v))

end IdTheory.Discovered.Shape36

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape36.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape36.C IdTheory.Discovered.Shape36.D) :=
  IdTheory.Discovered.Shape36.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape36.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape36.C IdTheory.Discovered.Shape36.D) :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape36.sufficient

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape36.F IdTheory.Discovered.Shape36.C.sets :=
  IdTheory.Formula.SetSufficient.of_pruned IdTheory.Discovered.Shape36.sufficient

#print axioms IdTheory.Discovered.Shape36.sufficient
