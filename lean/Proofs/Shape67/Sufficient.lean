import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape67

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (P(t | a, y) P(y | a, b)) / ((sum_{y} P(t | a, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))))))

/-- The criterion: (((({T} ⊥ {B} | {A, Y} in G) ∨ (({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))) ∧ ((({T} ⊥ {Y} | {B} in G[under T]) ∧ ¬(T ∈ An(B) in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B} in G)))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.not (.anc ⟨[], []⟩ 0 3))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3])))))
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

/-- The finite iteration defining the ancestors has reached a fixed point. -/
private theorem parents_closed (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  have grows (U : Finset ι) : U ⊆ addParents G U := subset_union_left
  have bound (k : ℕ) :
      addParents G ((addParents G)^[k] S) = (addParents G)^[k] S ∨
      k ≤ ((addParents G)^[k] S).card := by
    induction k with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : addParents G ((addParents G)^[k] S) = (addParents G)^[k] S
      · rw [h]
        exact Or.inl h
      · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left h)
          (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grows _, Ne.symm h⟩))))
  by_contra h
  have hcard : Fintype.card ι ≤ (ancestors G S).card :=
    (bound _).resolve_left h
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨grows _, Ne.symm h⟩)
  exact (not_lt_of_ge (card_le_univ _)) (lt_of_le_of_lt hcard hlt)

/-- In the ancestral moral graph after cutting the arrows into t, t is
isolated if it is not an ancestor of v. -/
private theorem sep_of_nonanc {t v : ι} (htv : t ≠ v)
    (h : t ∉ ancestors G {v}) : DSep (bar G {t}) {v} {t} ∅ := by
  let H := bar G {t}
  let A := ancestors H ({t} ∪ {v})
  have hv : v ∈ ancestors G {v} := by
    unfold ancestors
    generalize Fintype.card ι = n
    induction n with
    | zero => exact mem_singleton_self _
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have hpa (i : ι) (hi : i ∈ ancestors G {v}) (j : ι) (hj : j ∈ G i) :
      j ∈ ancestors G {v} := by
    rw [← parents_closed G {v}]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  have sub : A ⊆ insert t (ancestors G {v}) := by
    unfold A ancestors
    change (addParents H)^[Fintype.card ι] ({t} ∪ {v}) ⊆ insert t (ancestors G {v})
    generalize Fintype.card ι = n
    induction n with
    | zero => simp [hv]
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
      by_cases hit : i = t
      · simp [H, bar, hit] at hji
      simp [H, bar, hit] at hji
      exact mem_insert_of_mem (hpa i ((mem_insert.mp (ih hi)).resolve_left hit) j hji)
  have noChild (i : ι) (hi : i ∈ A) : t ∉ H i := by
    by_cases hit : i = t
    · simp [H, bar, hit]
    simp only [H, bar, mem_singleton, hit, ↓reduceIte]
    exact fun hti => h (hpa i ((mem_insert.mp (sub hi)).resolve_left hit) t hti)
  have noParent (i : ι) : i ∉ H t := by simp [H, bar]
  have left (i : ι) (hi : moralAdj H A t i) : False := by
    rcases hi with ⟨_, hi, hi' | hi' | ⟨c, hc, htc, _⟩⟩
    · exact noParent _ hi'
    · exact noChild _ hi hi'
    · exact noChild _ hc htc
  have right (i : ι) (hi : moralAdj H A i t) : False := by
    rcases hi with ⟨hi, _, hi' | hi' | ⟨c, hc, _, htc⟩⟩
    · exact noChild _ hi hi'
    · exact noParent _ hi'
    · exact noChild _ hc htc
  constructor
  · unfold DSepDir
    simp only [union_empty, sdiff_empty, disjoint_singleton_right]
    rw [union_comm ({v} : Finset ι) {t}]
    change t ∉ (addNeighbours H A ∅)^[Fintype.card ι] {v}
    generalize Fintype.card ι = n
    induction n with
    | zero => simpa using htv
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro ht
      obtain ⟨i, _, hi⟩ := (mem_filter.mp ((mem_union.mp ht).resolve_left ih)).2.2
      exact right i hi
  · unfold DSepDir
    simp only [union_empty, sdiff_empty]
    have fixed : addNeighbours H A ∅ {t} = {t} := by
      apply Subset.antisymm _ subset_union_left
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact hi
      obtain ⟨j, hj, hji⟩ := (mem_filter.mp hi).2.2
      rw [mem_singleton.mp hj] at hji
      exact (left i hji).elim
    change Disjoint ((addNeighbours H A ∅)^[Fintype.card ι] {t}) {v}
    rw [Function.iterate_fixed fixed]
    simp [htv]

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem obs_pos (M : Model G V) (D : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint D x := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ D x

private theorem cond_update (M : Model G V) {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hw : w ∉ D) (x : ∀ i, V i) (u : V w) :
    cond M.joint {v} D (Function.update x w u) = cond M.joint {v} D x := by
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by
    rintro rfl
    simp [hw, hvw.symm] at hi) _ _

private theorem obs_ci (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (hs : DSep G {v} {w} D) :
    cond M.joint {v} (insert w D) = cond M.joint {v} D := by
  funext x
  have e := dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw])
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw) (by simpa using hs)
  simpa only [M.doJoint_empty, singleton_union] using e

private theorem exchange (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y : ι} {D : Finset ι} (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D)
    (hs : DSep (under G {t}) {t} {y} D) (x : ∀ i, V i) :
    cond M.joint {y} (insert t D) x = cond (M.doJoint {t} x) {y} D x := by
  have e := dc.rule2 G hG M ∅ {y} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm])
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, empty_union, singleton_union] using e

private theorem drop_do (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t v : ι} (htv : t ≠ v) (h : t ∉ ancestors G {v}) (x : ∀ i, V i) :
    cond (M.doJoint {t} x) {v} ∅ x = cond M.joint {v} ∅ x := by
  have e := dc.rule3 G hG M ∅ {v} {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [htv.symm])
    (by simp) (by simp) (by simpa using sep_of_nonanc htv h)
  simpa only [M.doJoint_empty, empty_union] using e

private theorem off_single (v : ι) (x : ∀ i, V i) (q : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {v} x, q z = ∑ u : V v, q (Function.update x v u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty v) x q

/-- Average a function over the conditional distribution of w given D. -/
private def avg (M : Model G V) (w : ι) (D : Finset ι) (q : (∀ i, V i) → ℝ)
    (x : ∀ i, V i) : ℝ :=
  ∑ u : V w, cond M.joint {w} D (Function.update x w u) * q (Function.update x w u)

private theorem avg_total (M : Model G V) {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hw : w ∉ D) :
    avg M w D (cond M.joint {v} (insert w D)) = cond M.joint {v} D := by
  funext x
  exact (cond_total M.joint hw hvw x fun _ => obs_pos M _ _).symm

private theorem avg_const (M : Model G V) {v w : ι} {D E : Finset ι}
    (hw : w ∉ D) (hvw : v ≠ w) (hw' : w ∉ E) :
    avg M w D (cond M.joint {v} E) = cond M.joint {v} E := by
  funext x
  unfold avg
  simp only [cond_update M hvw hw', ← Finset.sum_mul,
    sum_cond_one M.joint hw x (obs_pos M D x), one_mul]

/-- The numerator of the ratio in F, before normalizing over y. -/
private def score (M : Model G V) (t y a b : ι) (x : ∀ i, V i) : ℝ :=
  cond M.joint {t} {y,a} x * cond M.joint {y} {a,b} x

private def kernel (M : Model G V) (t y a b : ι) (x : ∀ i, V i) : ℝ :=
  score M t y a b x / ∑ z ∈ off {y} x, score M t y a b z

/-- Once the score factors into a positive term independent of y and a
conditional law for y, the latter is the normalized kernel. -/
private theorem normalize_score (M : Model G V) {t y a b : ι} {D E : Finset ι}
    (hty : t ≠ y) (hD : y ∉ D) (hE : y ∉ E)
    (hf : ∀ x, score M t y a b x = cond M.joint {t} D x * cond M.joint {y} E x) :
    kernel M t y a b = cond M.joint {y} E := by
  funext x
  unfold kernel
  rw [off_single]
  simp only [hf, cond_update M hty hD, ← Finset.mul_sum,
    sum_cond_one M.joint hE x (obs_pos M E x), mul_one]
  have hp : 0 < cond M.joint {t} D x :=
    div_pos (obs_pos M _ _) (obs_pos M _ _)
  exact mul_div_cancel_left₀ _ hp.ne'

private theorem kernel_indep (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a) (hyb : y ≠ b)
    (hs : DSep G {t} {y} {a}) :
    kernel M t y a b = cond M.joint {y} {a,b} := by
  have h := obs_ci dc hG M hty (by simp [hta]) (by simp [hya]) hs
  apply normalize_score M (D := {a}) hty (by simp [hya]) (by simp [hya, hyb])
  intro x
  unfold score
  rw [h]

private theorem kernel_bayes (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {b} {a,y}) :
    kernel M t y a b = cond M.joint {y} (insert t {a,b}) := by
  have h := obs_ci dc hG M htb (by simp [hta, hty]) (by simp [hab.symm, hyb.symm]) hs
  have he : cond M.joint {t} (insert y {a,b}) = cond M.joint {t} {y,a} := by
    rw [Finset.insert_comm y a, Finset.pair_comm y b, Finset.insert_comm a b,
      h, Finset.pair_comm a y]
  apply normalize_score M (D := {a,b}) hty (by simp [hya, hyb])
    (by simp [hty.symm, hya, hyb])
  intro x
  unfold score
  rw [← he, mul_comm, cond_mul_cond _ _ _ _ _ (obs_pos M _ _).ne',
    cond_mul_cond _ _ _ _ _ (obs_pos M _ _).ne', Finset.insert_comm t y]

/-- Split the assignment sum in F into a marginal average over b and
a conditional average over a. -/
private theorem eval_averages (M : Model G V) (r : Fin 4 → ι)
    (hab : r 2 ≠ r 3) (x : ∀ i, V i) :
    (F.map r).eval M.joint x =
      avg M (r 3) ∅ (avg M (r 2) {r 0,r 3} (kernel M (r 0) (r 1) (r 2) (r 3))) x := by
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_div, Formula.eval_prob]
  change (∑ z ∈ off {r 2,r 3} x, cond M.joint {r 2} {r 0,r 3} z *
      (cond M.joint {r 3} ∅ z * kernel M (r 0) (r 1) (r 2) (r 3) z)) = _
  rw [sum_off_insert (show r 2 ∉ ({r 3} : Finset ι) by simp [hab]), off_single]
  unfold avg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [cond_update M hab.symm (notMem_empty _), mul_left_comm]

/-- Back-door adjustment when t is not an ancestor of b. -/
private theorem adjust (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y b : ι} (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hs : DSep (under G {t}) {t} {y} {b}) (hn : t ∉ ancestors G {b})
    (x : ∀ i, V i) :
    avg M b ∅ (cond M.joint {y} {t,b}) x = M.effect t y x := by
  have fixT (u : V b) : M.doJoint {t} (Function.update x b u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi]
    exact Function.update_of_ne htb _ _
  rw [M.effect_eq_cond hG, cond_total _ (notMem_empty b) hyb x (fun u => by
    rw [← fixT u]
    exact M.marg_doJoint_pos _ _ _)]
  unfold avg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← fixT u, drop_do dc hG M htb hn,
    exchange dc hG M hty (by simp [htb]) (by simp [hyb]) hs, LawfulSingleton.insert_empty_eq]

/-- The two graphical alternatives for the b average give the same effect. -/
private theorem effect_avg (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y b : ι} (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hs : (DSep (under G {t}) {t} {y} {b} ∧ t ∉ ancestors G {b}) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {b} {y} {t})) (x : ∀ i, V i) :
    avg M b ∅ (cond M.joint {y} {t,b}) x = M.effect t y x := by
  rcases hs with ⟨h, hn⟩ | ⟨h, hi⟩
  · exact adjust dc hG M hty htb hyb h hn x
  · have e := obs_ci dc hG M hyb (by simp [hty.symm]) (by simp [htb.symm]) hi.symm
    rw [Finset.pair_comm t b, e, avg_const M (notMem_empty _) hyb (by simp [htb.symm]),
      M.effect_eq_cond hG]
    simpa only [LawfulSingleton.insert_empty_eq] using
      exchange dc hG M hty (notMem_empty _) (notMem_empty _) h x

private theorem avg_treated (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {b} {a,y} ∨ (DSep G {t} {y} {a} ∧ DSep G {t} {y} {a,b})) :
    avg M a {t,b} (kernel M t y a b) = cond M.joint {y} {t,b} := by
  have hk : kernel M t y a b = cond M.joint {y} (insert t {a,b}) := by
    rcases hs with h | ⟨h, hi⟩
    · exact kernel_bayes dc hG M hty hta htb hya hyb hab h
    · rw [kernel_indep dc hG M hty hta hya hyb h,
        obs_ci dc hG M hty.symm (by simp [hya, hyb]) (by simp [hta, htb]) hi.symm]
  rw [hk, Finset.insert_comm t a]
  exact avg_total M hya (by simp [hta.symm, hab])

private theorem avg_untreated (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hi : DSep G {t} {y} {a}) (hs : DSep G {t} {a} {b} ∨ DSep G {y} {a} {b}) :
    avg M a {t,b} (kernel M t y a b) = cond M.joint {y} {b} := by
  rw [kernel_indep dc hG M hty hta hya hyb hi]
  rcases hs with h | h
  · have e := obs_ci dc hG M hta.symm (by simp [hab]) (by simp [htb]) h.symm
    have ea : avg M a {t,b} = avg M a {b} := by
      unfold avg
      rw [e]
    rw [ea]
    exact avg_total M hya (by simp [hab])
  · rw [obs_ci dc hG M hya (by simp [hyb]) (by simp [hab]) h]
    exact avg_const M (by simp [hta.symm, hab]) hya (by simp [hab])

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
  specialize dc n card
  rw [eval_averages M r hab x]
  rcases hc with ⟨hk, hb⟩ | ⟨hn, hi, ha⟩
  · rw [avg_treated dc hG M hty hta htb hya hyb hab hk]
    exact effect_avg dc hG M hty htb hyb hb x
  · rw [avg_untreated dc hG M hty hta htb hya hyb hab hi ha,
      M.effect_eq_cond hG, drop_do dc hG M hty hn]
    simpa only [LawfulSingleton.insert_empty_eq] using
      congrFun (avg_total M hyb (notMem_empty _)) x

end IdTheory.Discovered.Shape67

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape67.F IdTheory.Discovered.Shape67.C :=
  IdTheory.Discovered.Shape67.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape67.F IdTheory.Discovered.Shape67.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape67.sufficient

#print axioms IdTheory.Discovered.Shape67.sufficient
