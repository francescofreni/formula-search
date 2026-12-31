import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape27

open IdTheory Finset

/-- The shape: ((sum_{a, b} P(a) P(b) P(t | a, b) P(y | a, t))) / ((sum_{a, b, y} P(a) P(b) P(t | a, b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.div (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))) (.sum {1, 2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({A} ⊥ {Y} | {T} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G))) ∨ (({T} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [2] [1] [0]) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2])))) (.and (.dsep ⟨[], []⟩ [0] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))))
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

omit [Fintype ι] [DecidableEq ι] in
private lemma iter_preserves {f : Finset ι → Finset ι} {S : Finset ι}
    (P : Finset ι → Prop) (init : P S) (step : ∀ R, P R → P (f R)) (k : ℕ) :
    P (f^[k] S) := by
  induction k with
  | zero => exact init
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

-- Parent closure has stabilized after as many iterations as there are vertices.
private lemma parents_closed (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have grow : ∀ R, R ⊆ f R := fun _ => subset_union_left
  have aux (k : ℕ) : f (f^[k] S) = f^[k] S ∨ k ≤ (f^[k] S).card := by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases e : f (f^[k] S) = f^[k] S
      · exact Or.inl (congrArg f e)
      · have h : f^[k] S ⊂ f (f^[k] S) :=
          ⟨grow _, fun h => e (Subset.antisymm h (grow _))⟩
        exact Or.inr (Nat.lt_of_le_of_lt (ih.resolve_left e) (card_lt_card h))
  rcases aux (Fintype.card ι) with e | h
  · exact e
  · exact (eq_of_subset_of_card_le (grow _) ((card_le_univ _).trans h)).symm

private lemma sep_bar_of_not_ancestor {t a : ι} (hna : t ∉ ancestors G {a}) :
    DSep (bar G {t}) {t} {a} ∅ := by
  let H := bar G {t}
  let S := ancestors G {a}
  let U := ancestors H ({t} ∪ {a} ∪ ∅)
  have ha : a ∈ S := by
    apply iter_preserves (fun R => a ∈ R)
    · simp
    · exact fun R h => mem_union_left _ h
  have hta : t ≠ a := fun e => hna (e.symm ▸ ha)
  have hH (i j : ι) (hj : j ∈ H i) : i ≠ t ∧ j ∈ G i := by
    by_cases e : i = t
    · simp [H, bar, e] at hj
    · exact ⟨e, by simpa [H, bar, e] using hj⟩
  have parent (i j : ι) (hi : i ∈ insert t S) (hj : j ∈ H i) : j ∈ S := by
    obtain ⟨hne, he⟩ := hH i j hj
    have hi' := (mem_insert.mp hi).resolve_left hne
    have hm : j ∈ addParents G S :=
      mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi', he⟩)
    rwa [show addParents G S = S from parents_closed G {a}] at hm
  have hU : U ⊆ insert t S := by
    apply iter_preserves (fun R => R ⊆ insert t S)
    · simp [ha]
    · intro R hR j hj
      rcases mem_union.mp hj with h | h
      · exact hR h
      obtain ⟨_, i, hi, he⟩ := mem_filter.mp h
      exact mem_insert_of_mem (parent i j (hR hi) he)
  have noChild (c : ι) (hc : c ∈ U) (he : t ∈ H c) : False :=
    hna (parent c t (hU hc) he)
  have isolated (i j : ι) (e : moralAdj H U i j) : i ≠ t ∧ j ≠ t := by
    obtain ⟨hi, hj, e⟩ := e
    rcases e with e | e | ⟨c, hc, ei, ej⟩
    · exact ⟨(hH i j e).1, fun h => noChild i hi (h ▸ e)⟩
    · exact ⟨fun h => noChild j hj (h ▸ e), (hH j i e).1⟩
    · exact ⟨fun h => noChild c hc (h ▸ ei), fun h => noChild c hc (h ▸ ej)⟩
  constructor
  · unfold DSepDir
    simp only [sdiff_empty]
    have fix : addNeighbours H U ∅ {t} = {t} := by
      apply Subset.antisymm _ subset_union_left
      intro j hj
      rcases mem_union.mp hj with h | h
      · exact h
      obtain ⟨_, _, i, hi, he⟩ := mem_filter.mp h
      exact ((isolated i j he).1 (mem_singleton.mp hi)).elim
    rw [Function.iterate_fixed fix]
    exact disjoint_singleton.mpr hta
  · unfold DSepDir
    rw [union_comm ({a} : Finset ι) {t}]
    simp only [sdiff_empty, disjoint_singleton_right]
    apply iter_preserves (fun R => t ∉ R)
    · simpa using hta
    · intro R hR ht
      obtain ⟨_, _, i, _, he⟩ := mem_filter.mp ((mem_union.mp ht).resolve_left hR)
      exact (isolated i t he).2 rfl

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

open Function (update)

private lemma cond_update (P : (∀ j, V j) → ℝ) {v : ι} {D : Finset ι}
    {w : ι} (hw : w ∉ insert v D) (z : ∀ j, V j) (u : V w) :
    cond P {v} D (update z w u) = cond P {v} D z := by
  rw [insert_eq] at hw
  exact cond_congr P _ _ fun i hi =>
    Function.update_of_ne (by rintro rfl; exact hw hi) _ _

private lemma joint_pos (M : Model G V) (D : Finset ι) (z : ∀ j, V j) :
    0 < marg M.joint D z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos _ _ _

private lemma cp_pos (M : Model G V) (v : ι) (D : Finset ι) (z : ∀ j, V j) :
    0 < cond M.joint {v} D z := div_pos (joint_pos M _ z) (joint_pos M _ z)

private noncomputable def mass (P : (∀ j, V j) → ℝ) (t a b : ι) (z : ∀ j, V j) :=
  cond P {a} ∅ z * (cond P {b} ∅ z * cond P {t} {a,b} z)

private noncomputable def weight (P : (∀ j, V j) → ℝ) (t a b : ι) (z : ∀ j, V j) :=
  ∑ u : V b, mass P t a b (update z b u)

private noncomputable def average (P : (∀ j, V j) → ℝ) (t y a b : ι) (x : ∀ j, V j) :=
  (∑ u : V a, weight P t a b (update x a u) * cond P {y} {t,a} (update x a u)) /
    (∑ u : V a, weight P t a b (update x a u))

private lemma sum_pair {a b : ι} (hab : a ≠ b) (x : ∀ j, V j)
    (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {a,b} x, f z = ∑ u : V a, ∑ v : V b, f (update (update x a u) b v) := by
  rw [pair_comm a b, sum_off_insert (by simp [hab.symm]),
    ← LawfulSingleton.insert_empty_eq a, sum_off_insert (S := ∅) (notMem_empty a), off_empty, sum_singleton]

-- Sum out Y in the denominator, then B in both sums.
private lemma reduce_ratio (M : Model G V) {t y a b : ι}
    (hyt : y ≠ t) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) (htb : t ≠ b)
    (x : ∀ j, V j) :
    (∑ z ∈ off {a,b} x, mass M.joint t a b z * cond M.joint {y} {t,a} z) /
    (∑ z ∈ off {y,a,b} x, mass M.joint t a b z * cond M.joint {y} {t,a} z) =
      average M.joint t y a b x := by
  have my (z : ∀ j, V j) (u : V y) :
      mass M.joint t a b (update z y u) = mass M.joint t a b z := by
    unfold mass
    rw [cond_update _ (by simp [hya]), cond_update _ (by simp [hyb]),
      cond_update _ (by simp [hyt, hya, hyb])]
  have ysum (z : ∀ j, V j) :
      (∑ u : V y, cond M.joint {y} {t,a} (update z y u)) = 1 :=
    sum_cond_one _ (by simp [hyt, hya]) z (joint_pos M _ z)
  have byfree (z : ∀ j, V j) (u : V b) :
      cond M.joint {y} {t,a} (update z b u) = cond M.joint {y} {t,a} z :=
    cond_update _ (by simp [hyb.symm, htb.symm, hab.symm]) z u
  rw [sum_off_insert (show y ∉ ({a,b} : Finset ι) by simp [hya, hyb])]
  simp only [my, ← Finset.mul_sum, ysum, mul_one]
  rw [sum_pair hab, sum_pair hab]
  simp only [byfree, ← Finset.sum_mul]
  rfl

private lemma weight_eq (P : (∀ j, V j) → ℝ) {t a b : ι}
    (hab : a ≠ b) (z : ∀ j, V j) :
    weight P t a b z = cond P {a} ∅ z *
      ∑ v : V b, cond P {b} ∅ (update z b v) * cond P {t} {a,b} (update z b v) := by
  unfold weight mass
  rw [Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [cond_update _ (by simp [hab.symm])]

private lemma denom_pos (M : Model G V) (t a b : ι) (x : ∀ j, V j) :
    0 < ∑ u : V a, weight M.joint t a b (update x a u) := by
  refine sum_pos (fun u _ => ?_) ⟨x a, mem_univ _⟩
  unfold weight
  refine sum_pos (fun v _ => ?_) ⟨x b, mem_univ _⟩
  exact mul_pos (cp_pos M _ _ _) (mul_pos (cp_pos M _ _ _) (cp_pos M _ _ _))

private lemma total (M : Model G V) {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hw : w ∉ D) (z : ∀ j, V j) :
    (∑ u : V w, cond M.joint {w} D (update z w u) *
      cond M.joint {v} (insert w D) (update z w u)) = cond M.joint {v} D z :=
  (cond_total M.joint hw hvw z (fun _ => joint_pos M _ _)).symm

section
variable (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
include dc hG

private lemma drop_obs {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hv : v ∉ D)
    (hw : w ∉ D) (hs : DSep G {v} {w} D) (z : ∀ j, V j) :
    cond M.joint {v} (insert w D) z = cond M.joint {v} D z := by
  have e := dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hvw)
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw) (by simpa using hs)
  simpa only [M.doJoint_empty, ← insert_eq] using e

private lemma exchange {t y : ι} {D : Finset ι} (hty : t ≠ y) (ht : t ∉ D)
    (hy : y ∉ D) (hs : DSep (under G {t}) {t} {y} D) (z : ∀ j, V j) :
    cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
  have e := dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hty.symm)
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, empty_union, ← insert_eq] using e

private lemma drop_do {t a : ι} (hta : t ≠ a) (hna : t ∉ ancestors G {a})
    (z : ∀ j, V j) :
    cond (M.doJoint {t} z) {a} ∅ z = cond M.joint {a} ∅ z := by
  have e := dc.rule3 G hG M ∅ {a} {t} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hta.symm) (by simp) (by simp)
    (by simpa using (sep_bar_of_not_ancestor hna).symm)
  simpa only [M.doJoint_empty, empty_union] using e

-- In either of these two cases, summing B gives P(t | a).
private lemma weight_obs {t a b : ι} (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hs : DSep G {a} {b} ∅ ∨ DSep G {t} {b} {a}) (z : ∀ j, V j) :
    weight M.joint t a b z =
      cond M.joint {t} ∅ z * cond M.joint {a} {t} z := by
  have h : (∑ v : V b, cond M.joint {b} ∅ (update z b v) *
      cond M.joint {t} {a,b} (update z b v)) = cond M.joint {t} {a} z := by
    rcases hs with hs | hs
    · have drop (w : ∀ j, V j) : cond M.joint {b} {a} w = cond M.joint {b} ∅ w := by
        simpa only [LawfulSingleton.insert_empty_eq] using
          drop_obs dc hG M hab.symm (notMem_empty _) (notMem_empty _) hs.symm w
      have tot := total M htb (show b ∉ ({a} : Finset ι) by simp [hab.symm]) z
      simpa only [drop, pair_comm b a] using tot
    · have drop := drop_obs dc hG M htb (by simp [hta]) (by simp [hab.symm]) hs
      have free (v : V b) :
          cond M.joint {t} {a} (update z b v) = cond M.joint {t} {a} z :=
        cond_update _ (by simp [htb.symm, hab.symm]) z v
      simp only [pair_comm a b, drop, free, ← Finset.sum_mul,
        sum_cond_one M.joint (notMem_empty b) z (joint_pos M _ _), one_mul]
  rw [weight_eq _ hab, h]
  have swap := cond_mul_cond M.joint a t ∅ z (joint_pos M _ _).ne'
  have swap' := cond_mul_cond M.joint t a ∅ z (joint_pos M _ _).ne'
  rw [insert_comm t a] at swap
  simpa only [LawfulSingleton.insert_empty_eq] using swap.trans swap'.symm

-- In the adjustment case the sum over B is independent of A.
private lemma weight_adj {t a b : ι} (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {a} {b}) (z : ∀ j, V j) :
    weight M.joint t a b z =
      cond M.joint {t} ∅ z * cond M.joint {a} ∅ z := by
  have drop := drop_obs dc hG M hta (by simp [htb]) (by simp [hab]) hs
  have tot := total M htb (notMem_empty b) z
  simp only [LawfulSingleton.insert_empty_eq] at tot
  rw [weight_eq _ hab]
  simp only [drop, tot, mul_comm (cond M.joint {a} ∅ z)]
end

-- The common factor P(t) cancels because the remaining weights sum to one.
private lemma average_scaled (M : Model G V) {t a b : ι} (y : ι) {D : Finset ι}
    (hta : t ≠ a) (ha : a ∉ D)
    (hw : ∀ z, weight M.joint t a b z =
      cond M.joint {t} ∅ z * cond M.joint {a} D z)
    (x : ∀ j, V j) :
    average M.joint t y a b x =
      ∑ u : V a, cond M.joint {a} D (update x a u) *
        cond M.joint {y} {t,a} (update x a u) := by
  have ht (u : V a) : cond M.joint {t} ∅ (update x a u) = cond M.joint {t} ∅ x :=
    cond_update _ (by simp [hta.symm]) x u
  simp only [average, hw, ht, mul_assoc, ← Finset.mul_sum,
    sum_cond_one _ ha x (joint_pos M _ _), mul_one]
  exact mul_div_cancel_left₀ _ (cp_pos M t ∅ x).ne'

private lemma average_const (M : Model G V) {t y a b : ι} (x : ∀ j, V j)
    (c : ℝ) (hc : ∀ u : V a, cond M.joint {y} {t,a} (update x a u) = c) :
    average M.joint t y a b x = c := by
  simp only [average, hc, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ (denom_pos M t a b x).ne'

private lemma adjustment (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y a : ι} (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hna : t ∉ ancestors G {a}) (hs : DSep (under G {t}) {t} {y} {a})
    (x : ∀ j, V j) :
    (∑ u : V a, cond M.joint {a} ∅ (update x a u) *
      cond M.joint {y} {t,a} (update x a u)) = M.effect t y x := by
  have move (u : V a) : M.doJoint {t} (update x a u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact Function.update_of_ne hta _ _
  have ht := cond_total (M.doJoint {t} x) (notMem_empty a) hya x fun u => by
    rw [← move u]
    exact M.marg_doJoint_pos _ _ _
  simp only [LawfulSingleton.insert_empty_eq] at ht
  rw [M.effect_eq_cond hG, ht]
  refine sum_congr rfl fun u _ => ?_
  rw [← move u, drop_do dc hG M hta hna,
    exchange dc hG M hty (by simp [hta]) (by simp [hya]) hs]

private lemma average_obs (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hab : a ≠ b)
    (hs : DSep G {a} {y} {t} ∨ DSep G {a} {b} ∅ ∨ DSep G {t} {b} {a})
    (x : ∀ j, V j) :
    average M.joint t y a b x = cond M.joint {y} {t} x := by
  rcases hs with hs | hs
  · apply average_const
    intro u
    rw [pair_comm t a, drop_obs dc hG M hya (by simp [hty.symm]) (by simp [hta.symm])
      hs.symm]
    exact cond_update _ (by simp [hya.symm, hta.symm]) x u
  · rw [average_scaled M y hta (by simp [hta.symm]) (weight_obs dc hG M hta htb hab hs)]
    simpa only [pair_comm a t] using
      total M hya (show a ∉ ({t} : Finset ι) by simp [hta.symm]) x

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have red := reduce_ratio M hty.symm hya hyb hab htb x
  simp only [mass, ← mul_assoc] at red
  simp only [F, Formula.map, image_empty, image_insert, image_singleton, Formula.eval_div,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, ← mul_assoc]
  refine red.trans ?_
  rcases hc with ⟨hs, hobs⟩ | ⟨hs, hna, hadj⟩
  · rw [average_obs (dc n card) hG M hty hta htb hya hab hobs, M.effect_eq_cond hG]
    simpa only [LawfulSingleton.insert_empty_eq] using
      exchange (dc n card) hG M hty (notMem_empty _) (notMem_empty _) hs x
  · rw [average_scaled M (r 1) hta (notMem_empty _)
      (weight_adj (dc n card) hG M hta htb hab hs)]
    exact adjustment (dc n card) hG M hty hta hya hna hadj x

end IdTheory.Discovered.Shape27

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape27.F IdTheory.Discovered.Shape27.C :=
  IdTheory.Discovered.Shape27.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape27.F IdTheory.Discovered.Shape27.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape27.sufficient

#print axioms IdTheory.Discovered.Shape27.sufficient
