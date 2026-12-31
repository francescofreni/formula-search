import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape58

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | a) P(t | a, b, y) P(y | a))) / ((sum_{b, y} P(b | a) P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))) (.sum {1, 3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0])))))
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

/-- An extensive operation on finite sets stabilizes within the size of the type. -/
private theorem stable (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s) (s : Finset ι) :
    f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s := by
  have step (k : ℕ) : f (f^[k] s) = f^[k] s ∨ k ≤ (f^[k] s).card := by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases he : f (f^[k] s) = f^[k] s
      · exact Or.inl (congrArg f he)
      · have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm he⟩)
        exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left he) hlt))
  rcases step (Fintype.card ι) with h | h
  · exact h
  · exact (eq_of_subset_of_card_le (hf _) ((card_le_univ _).trans h)).symm

/-- A nonancestor becomes isolated in the ancestral moral graph after intervention. -/
private theorem sep_nonanc {t y : ι} (hne : t ≠ y) (h : t ∉ ancestors G {y}) :
    DSep (bar G {t}) {t} {y} ∅ := by
  let H := bar G {t}
  let A := ancestors H ({t} ∪ {y} ∪ ∅)
  have hy : y ∈ ancestors G {y} := by
    suffices ∀ k : ℕ, y ∈ (addParents G)^[k] {y} from this _
    intro k
    induction k with
    | zero => exact mem_singleton_self _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have closed : addParents G (ancestors G {y}) = ancestors G {y} :=
    stable _ (fun _ _ hi => mem_union_left _ hi) _
  have parent {i j : ι} (hi : i ∈ ancestors G {y}) (hj : j ∈ H i) :
      j ∈ ancestors G {y} := by
    have hj' : j ∈ G i := by
      simp only [H, bar] at hj
      split at hj
      · exact False.elim (notMem_empty _ hj)
      · exact hj
    rw [← closed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj'⟩)
  have root : H t = ∅ := by simp [H, bar]
  -- Except for t, every vertex retained for moralization is an ancestor of y.
  have sub : A ⊆ insert t (ancestors G {y}) := by
    suffices ∀ k : ℕ, (addParents H)^[k] ({t} ∪ {y} ∪ ∅) ⊆
        insert t (ancestors G {y}) from this _
    intro k
    induction k with
    | zero => simp [hy]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
      rcases mem_insert.mp (ih hi) with rfl | hi'
      · simp [root] at hji
      · exact mem_insert_of_mem (parent hi' hji)
  have noChild {i : ι} (hi : i ∈ A) : t ∉ H i := by
    rcases mem_insert.mp (sub hi) with rfl | hi'
    · simp [root]
    · exact fun e => h (parent hi' e)
  have isolated {i j : ι} (e : moralAdj H A i j) : i ≠ t ∧ j ≠ t := by
    obtain ⟨hi, hj, e⟩ := e
    constructor
    · rintro rfl
      rcases e with e | e | ⟨c, hc, e, _⟩
      · simp [root] at e
      · exact noChild hj e
      · exact noChild hc e
    · rintro rfl
      rcases e with e | e | ⟨c, hc, _, e⟩
      · exact noChild hi e
      · simp [root] at e
      · exact noChild hc e
  have fixed : addNeighbours H A ∅ {t} = {t} := by
    apply Finset.Subset.antisymm _ (fun _ hi => mem_union_left _ hi)
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hj
    obtain ⟨_, i, hi, e⟩ := (mem_filter.mp hj).2
    exact False.elim ((isolated e).1 (mem_singleton.mp hi))
  have avoid (k : ℕ) : t ∉ (addNeighbours H A ∅)^[k] {y} := by
    induction k with
    | zero => exact fun ht => hne (mem_singleton.mp ht)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro ht
      rcases mem_union.mp ht with ht | ht
      · exact ih ht
      obtain ⟨_, i, _, e⟩ := (mem_filter.mp ht).2
      exact (isolated e).2 rfl
  constructor
  · unfold DSepDir
    simp only [sdiff_empty]
    rw [Function.iterate_fixed fixed]
    simp [hne]
  · unfold DSepDir
    simp only [sdiff_empty, union_comm ({y} : Finset ι) {t}]
    exact disjoint_singleton_right.mpr (avoid _)

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)

private theorem obs_pos (D : Finset ι) (z : ∀ j, V j) : 0 < marg M.joint D z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos _ _ _

private theorem unchanged {v w : ι} {D : Finset ι} (hw : w ∉ insert v D)
    (z : ∀ j, V j) (u : V w) :
    cond M.joint {v} D (Function.update z w u) = cond M.joint {v} D z := by
  apply cond_congr
  rw [singleton_union]
  intro i hi
  exact Function.update_of_ne (by rintro rfl; exact hw hi) _ _

include dc hG in
private theorem drop_obs {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D) (hs : DSep G {v} {w} D)
    (z : ∀ j, V j) :
    cond M.joint {v} (insert w D) z = cond M.joint {v} D z := by
  have e := dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw])
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw)
    (by simpa using hs)
  simpa only [M.doJoint_empty, singleton_union] using e

include dc hG in
private theorem exchange {t y : ι} {D : Finset ι}
    (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D) (hs : DSep (under G {t}) {t} {y} D)
    (z : ∀ j, V j) :
    cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
  have e := dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm])
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using e

include dc hG in
private theorem drop_do {t v : ι} (htv : t ≠ v) (hn : t ∉ ancestors G {v})
    (z : ∀ j, V j) :
    cond (M.doJoint {t} z) {v} ∅ z = cond M.joint {v} ∅ z := by
  have e := dc.rule3 G hG M ∅ {v} {t} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [htv.symm]) (by simp) (by simp)
    (by simpa using (sep_nonanc htv hn).symm)
  simpa only [M.doJoint_empty, empty_union] using e

private theorem sum_single (w : ι) (z : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ x ∈ off {w} z, f x = ∑ u : V w, f (Function.update z w u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty w) z f

private noncomputable def weight (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  cond M.joint {b} {a} z * (cond M.joint {t} {y, a, b} z * cond M.joint {y} {a} z)

private noncomputable def score (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  ∑ u : V b, weight M t y a b (Function.update z b u)

/-- Both independence assumptions give the same factor P(t | a), which
cancels after summing the score over y. -/
private theorem normalize_score {t y a b : ι} {D : Finset ι}
    (hty : t ≠ y) (hya : y ≠ a) (hyb : y ≠ b) (hyD : y ∉ D)
    (hs : ∀ z, score M t y a b z =
      cond M.joint {t} {a} z * cond M.joint {y} D z) (z : ∀ j, V j) :
    (∑ x ∈ off {b} z, weight M t y a b x) /
      (∑ x ∈ off {y, b} z, weight M t y a b x) = cond M.joint {y} D z := by
  have den : (∑ x ∈ off {y, b} z, weight M t y a b x) = cond M.joint {t} {a} z := by
    have swap : ({y, b} : Finset ι) = insert b {y} := by
      simpa only [LawfulSingleton.insert_empty_eq] using insert_comm y b (∅ : Finset ι)
    rw [swap, sum_off_insert (by simp [hyb.symm] : b ∉ ({y} : Finset ι)), sum_single]
    change (∑ u : V y, score M t y a b (Function.update z y u)) = _
    have he : y ∉ insert t ({a} : Finset ι) := by simp [hty.symm, hya]
    simp only [hs, unchanged M he, ← Finset.mul_sum,
      sum_cond_one M.joint hyD z (obs_pos M _ _), mul_one]
  rw [den, sum_single]
  change score M t y a b z / _ = _
  have hp : 0 < cond M.joint {t} {a} z := div_pos (obs_pos M _ z) (obs_pos M _ z)
  rw [hs, mul_div_cancel_left₀ _ hp.ne']

include dc hG in
/-- Dropping y from the treatment conditional lets us marginalize over b. -/
private theorem score_indep_y {t y a b : ι}
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) (hab : a ≠ b) (hs : DSep G {t} {y} {a, b}) (z : ∀ j, V j) :
    score M t y a b z = cond M.joint {t} {a} z * cond M.joint {y} {a} z := by
  have red := drop_obs dc hG M hty (by simp [hta, htb]) (by simp [hya, hyb]) hs
  have hab' : ({a, b} : Finset ι) = insert b {a} := by
    ext i
    simp [or_comm]
  have hfix : b ∉ insert y ({a} : Finset ι) := by simp [hyb.symm, hab.symm]
  have total := cond_total M.joint (D := {a}) (by simp [hab.symm]) htb z
    (fun _ => obs_pos M _ _)
  unfold score weight
  simp only [red]
  simp only [hab', unchanged M hfix, ← mul_assoc, ← Finset.sum_mul, ← total]

include dc hG in
/-- Dropping b leaves a product that can be reordered by the chain rule. -/
private theorem score_indep_b {t y a b : ι}
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b) (hyb : y ≠ b)
    (hab : a ≠ b) (hs : DSep G {t} {b} {a, y}) (z : ∀ j, V j) :
    score M t y a b z = cond M.joint {t} {a} z * cond M.joint {y} {t, a} z := by
  have red (x : ∀ j, V j) : cond M.joint {t} {y, a, b} x = cond M.joint {t} {y, a} x := by
    have e := drop_obs dc hG M htb (by simp [hta, hty]) (by simp [hab.symm, hyb.symm]) hs x
    have e₁ : ({y, a, b} : Finset ι) = insert b {a, y} := by
      ext i
      simp [or_comm, or_left_comm]
    have e₂ : ({y, a} : Finset ι) = {a, y} := by
      ext i
      simp [or_comm]
    rw [e₁, e, e₂]
  have hb₁ : b ∉ insert t ({y, a} : Finset ι) := by simp [htb.symm, hyb.symm, hab.symm]
  have hb₂ : b ∉ insert y ({a} : Finset ι) := by simp [hyb.symm, hab.symm]
  have hone := sum_cond_one M.joint (by simp [hab.symm] : b ∉ ({a} : Finset ι)) z
    (obs_pos M _ _)
  unfold score weight
  simp only [red, unchanged M hb₁, unchanged M hb₂, ← Finset.sum_mul, hone, one_mul]
  rw [mul_comm, cond_mul_cond M.joint y t {a} z (obs_pos M _ _).ne',
    cond_mul_cond M.joint t y {a} z (obs_pos M _ _).ne', insert_comm t y]

include dc hG in
/-- The two alternatives for adjustment by a. -/
private theorem adjust {t y a : ι}
    (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hc : (t ∉ ancestors G {a} ∧ DSep (under G {t}) {t} {y} {a}) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {a} {y} {t})) (x : ∀ j, V j) :
    (∑ u : V a, cond M.joint {a} ∅ (Function.update x a u) *
      cond M.joint {y} {t, a} (Function.update x a u)) = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  rcases hc with ⟨hn, hs⟩ | ⟨hs, hi⟩
  · have fixDo (u : V a) : M.doJoint {t} (Function.update x a u) = M.doJoint {t} x := by
      apply M.doJoint_congr
      intro i hi
      rw [mem_singleton.mp hi, Function.update_of_ne hta]
    have ht := cond_total (M.doJoint {t} x) (notMem_empty a) hya x (fun u => by
      rw [← fixDo u]
      exact M.marg_doJoint_pos _ _ _)
    rw [ht]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← fixDo u, drop_do dc hG M hta hn, exchange dc hG M hty
      (by simp [hta]) (by simp [hya]) hs]
    rfl
  · have red (z : ∀ j, V j) : cond M.joint {y} {t, a} z = cond M.joint {y} {t} z := by
      have swap : ({t, a} : Finset ι) = insert a {t} := by
        ext i
        simp [or_comm]
      rw [swap]
      exact drop_obs dc hG M hya (by simp [hty.symm]) (by simp [hta.symm]) hi.symm z
    have ha : a ∉ insert y ({t} : Finset ι) := by simp [hya.symm, hta.symm]
    have hone := sum_cond_one M.joint (notMem_empty a) x (obs_pos M _ _)
    simp only [red, unchanged M ha, ← Finset.sum_mul, hone, one_mul]
    simpa only [LawfulSingleton.insert_empty_eq] using
      exchange dc hG M hty (notMem_empty _) (notMem_empty _) hs x

private theorem eval_reduced (r : Fin 4 → ι) (x : ∀ j, V j) {D : Finset ι}
    (hty : r 0 ≠ r 1) (hya : r 1 ≠ r 2) (hyb : r 1 ≠ r 3) (hyD : r 1 ∉ D)
    (hs : ∀ z, score M (r 0) (r 1) (r 2) (r 3) z =
      cond M.joint {r 0} {r 2} z * cond M.joint {r 1} D z) :
    (F.map r).eval M.joint x =
      ∑ u : V (r 2), cond M.joint {r 2} ∅ (Function.update x (r 2) u) *
        cond M.joint {r 1} D (Function.update x (r 2) u) := by
  have eval_sum_off (S : Finset ι) (f : Formula ι) (z : ∀ j, V j) :
      (Formula.sum S f).eval M.joint z = ∑ w ∈ off S z, f.eval M.joint w := rfl
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    eval_sum_off, Formula.eval_mul, Formula.eval_div, Formula.eval_prob]
  rw [sum_single]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact congrArg (fun q => cond M.joint {r 2} ∅ (Function.update x (r 2) u) * q)
    (normalize_score M hty hya hyb hyD hs (Function.update x (r 2) u))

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
  have d := dc n card
  rcases hc with ⟨hn, hs⟩ | ⟨hs, hadj⟩
  · have sc := score_indep_y d hG M hty hta htb hya hyb hab hs
    rw [eval_reduced M r x hty hya hyb (by simp [hya]) sc,
      M.effect_eq_cond hG, drop_do d hG M hty hn]
    simpa only [LawfulSingleton.insert_empty_eq] using
      (cond_total M.joint (notMem_empty (r 2)) hya x (fun _ => obs_pos M _ _)).symm
  · have sc := score_indep_b d hG M hty hta htb hyb hab hs
    rw [eval_reduced M r x hty hya hyb (by simp [hty.symm, hya]) sc]
    exact adjust d hG M hty hta hya hadj x


end IdTheory.Discovered.Shape58

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape58.F IdTheory.Discovered.Shape58.C :=
  IdTheory.Discovered.Shape58.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape58.F IdTheory.Discovered.Shape58.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape58.sufficient

#print axioms IdTheory.Discovered.Shape58.sufficient
