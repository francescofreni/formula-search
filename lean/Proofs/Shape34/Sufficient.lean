import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape34

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, y) P(y | a, b))) / ((sum_{b, y} P(b) P(t | a, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2}) (.prob 1 {2, 3})))))))

/-- The criterion: (((({A} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {A} in G)) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (({A} ⊥ {Y} | {B} in G) ∧ ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ (({A} ⊥ {T} | {Y} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [3] [1] [2])) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [2] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [2] [0] [1]) (.dsep ⟨[], [0]⟩ [0] [1] [])))))

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

-- After as many iterations as vertices, the set is closed under parents.
private theorem parents_closed (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) ⊆ ancestors G S := by
  have growth (k : ℕ) :
      ¬ addParents G ((addParents G)^[k] S) ⊆ (addParents G)^[k] S →
        k < (addParents G ((addParents G)^[k] S)).card := by
    induction k with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _)
        (card_lt_card ⟨subset_union_left, h⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have hprev : ¬ addParents G ((addParents G)^[k] S) ⊆ (addParents G)^[k] S := by
        intro hs
        have e : addParents G ((addParents G)^[k] S) = (addParents G)^[k] S :=
          Subset.antisymm hs subset_union_left
        rw [e] at h
        exact h hs
      exact lt_of_le_of_lt (ih hprev) (card_lt_card ⟨subset_union_left, h⟩)
  by_contra h
  exact (not_lt_of_ge (card_le_univ _)) (growth (Fintype.card ι) h)

-- Cutting incoming edges isolates t in the ancestral moral graph of {t,a}.
private theorem separated_of_nonancestor {t a : ι} (hta : t ≠ a)
    (h : t ∉ ancestors G {a}) : DSep (bar G {t}) {a} {t} ∅ := by
  let H := bar G {t}
  let A := ancestors H ({t} ∪ {a})
  have ha : a ∈ ancestors G {a} := by
    unfold ancestors
    generalize Fintype.card ι = k
    induction k with
    | zero => exact mem_singleton_self _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have parent (i j : ι) (hi : i ∈ insert t (ancestors G {a})) (hj : j ∈ H i) :
      j ∈ ancestors G {a} := by
    rcases mem_insert.mp hi with rfl | hi
    · simp [H, bar] at hj
    have hij : j ∈ G i := by
      unfold H bar at hj
      split at hj
      · simp at hj
      · exact hj
    exact parents_closed G {a} (mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, i, hi, hij⟩))
  have bound : A ⊆ insert t (ancestors G {a}) := by
    suffices aux : ∀ k : ℕ, (addParents H)^[k] ({t} ∪ {a}) ⊆ insert t (ancestors G {a}) from
      aux (Fintype.card ι)
    intro k
    induction k with
    | zero =>
      simp only [Function.iterate_zero_apply, singleton_union]
      exact insert_subset_insert t (singleton_subset_iff.mpr ha)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      obtain ⟨i, hi, hij⟩ := (mem_filter.mp hj).2
      exact mem_insert_of_mem (parent i j (ih hi) hij)
  have noChild (i : ι) (hi : i ∈ A) : t ∉ H i := fun he => h (parent i t (bound hi) he)
  have noParent (i : ι) : i ∉ H t := by simp [H, bar]
  have isolated (i j : ι) (hadj : moralAdj H A i j) : i = t ↔ j = t := by
    obtain ⟨hi, hj, hij⟩ := hadj
    constructor
    · rintro rfl
      rcases hij with e | e | ⟨c, hc, e, _⟩
      · exact (noParent j e).elim
      · exact (noChild j hj e).elim
      · exact (noChild c hc e).elim
    · rintro rfl
      rcases hij with e | e | ⟨c, hc, _, e⟩
      · exact (noChild i hi e).elim
      · exact (noParent i e).elim
      · exact (noChild c hc e).elim
  have reach (s : ι) (k : ℕ) : ∀ j ∈ (addNeighbours H A ∅)^[k] {s}, j = t ↔ s = t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih j hj
      obtain ⟨i, hi, he⟩ := (mem_filter.mp hj).2.2
      exact (isolated i j he).symm.trans (ih i hi)
  unfold DSep DSepDir
  simp only [union_empty, sdiff_empty, Finset.union_comm ({a} : Finset ι) {t},
    disjoint_singleton_right]
  exact ⟨fun ht => hta.symm ((reach a _ t ht).mp rfl),
         fun ha' => hta.symm ((reach t _ a ha').mpr rfl)⟩

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem obs_pos (M : Model G V) (D : Finset ι) (x : ∀ i, V i) :
    0 < marg M.joint D x := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ D x

private theorem cond_update (M : Model G V) {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hw : w ∉ D) (x : ∀ i, V i) (u : V w) :
    cond M.joint {v} D (Function.update x w u) = cond M.joint {v} D x := by
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by rintro rfl; simp [hvw.symm, hw] at hi) _ _

-- The three rules, specialized to single vertices and no prior intervention.
private theorem drop_obs (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {w v : ι} {D : Finset ι} (hwv : w ≠ v) (hw : w ∉ D) (hv : v ∉ D)
    (h : DSep G {w} {v} D) :
    cond M.joint {v} (insert w D) = cond M.joint {v} D := by
  funext x
  simpa only [M.doJoint_empty, singleton_union] using
    dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hwv.symm)
      (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw)
      (by simpa only [bar_empty, empty_union] using h.symm)

private theorem exchange (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y : ι} {D : Finset ι} (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D)
    (h : DSep (under G {t}) {t} {y} D) (x : ∀ i, V i) :
    cond M.joint {y} (insert t D) x = cond (M.doJoint {t} x) {y} D x := by
  simpa only [M.doJoint_empty, singleton_union, empty_union] using
    dc.rule2 G hG M ∅ {y} {t} D x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hty.symm)
      (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
      (by simpa only [bar_empty, empty_union] using h.symm)

private theorem drop_do (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t a : ι} (hta : t ≠ a) (h : t ∉ ancestors G {a}) (x : ∀ i, V i) :
    cond (M.doJoint {t} x) {a} ∅ x = cond M.joint {a} ∅ x := by
  simpa only [M.doJoint_empty, empty_union] using
    dc.rule3 G hG M ∅ {a} {t} ∅ x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hta.symm)
      (by simp) (by simp) (by simpa using separated_of_nonancestor hta h)

-- Average a function after rebinding w, with its observational marginal as weight.
private noncomputable def average (M : Model G V) (w : ι)
    (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ u : V w, cond M.joint {w} ∅ (Function.update x w u) * f (Function.update x w u)

private theorem average_const (M : Model G V) {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hw : w ∉ D) :
    average M w (cond M.joint {v} D) = cond M.joint {v} D := by
  funext x
  unfold average
  simp only [cond_update M hvw hw, ← Finset.sum_mul]
  rw [sum_cond_one M.joint (notMem_empty w) x (obs_pos M _ _), one_mul]

private theorem average_total (M : Model G V) {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hw : w ∉ D) (he : cond M.joint {w} D = cond M.joint {w} ∅) :
    average M w (cond M.joint {v} (insert w D)) = cond M.joint {v} D := by
  funext x
  have e := cond_total M.joint hw hvw x (fun _ => obs_pos M _ _)
  rw [he] at e
  exact e.symm

-- If the first factor is independent of the rebound value of y, it cancels.
private noncomputable def normalizeY (y : ι) (f : (∀ i, V i) → ℝ)
    (x : ∀ i, V i) : ℝ :=
  f x / ∑ u : V y, f (Function.update x y u)

private theorem normalize_product (M : Model G V) {t y : ι} {D E : Finset ι}
    (hty : t ≠ y) (hD : y ∉ D) (hE : y ∉ E) :
    normalizeY y (fun z => cond M.joint {t} D z * cond M.joint {y} E z) =
      cond M.joint {y} E := by
  funext x
  unfold normalizeY
  simp only [cond_update M hty hD, ← Finset.mul_sum]
  rw [sum_cond_one M.joint hE x (obs_pos M _ _), mul_one]
  exact mul_div_cancel_left₀ _ (div_pos (obs_pos M _ _) (obs_pos M _ _)).ne'

-- Swap the two factors of the chain rule before normalizing.
private theorem normalize_bayes (M : Model G V) {t y : ι} {D : Finset ι}
    (hty : t ≠ y) (hy : y ∉ D) :
    normalizeY y (fun z =>
      cond M.joint {t} (insert y D) z * cond M.joint {y} D z) =
        cond M.joint {y} (insert t D) := by
  have swap (z : ∀ i, V i) :
      cond M.joint {t} (insert y D) z * cond M.joint {y} D z =
      cond M.joint {t} D z * cond M.joint {y} (insert t D) z := by
    rw [mul_comm, cond_mul_cond _ y t D z (obs_pos M _ _).ne',
      cond_mul_cond _ t y D z (obs_pos M _ _).ne', Finset.insert_comm]
  simp only [swap]
  exact normalize_product M hty hy (by simp [hty.symm, hy])

-- Factor the two-variable sum into an outer sum over y and an inner sum over b.
private theorem eval_one (P : (∀ i, V i) → ℝ) (v : ι) (f : Formula ι)
    (x : ∀ i, V i) :
    (Formula.sum {v} f).eval P x = ∑ u : V v, f.eval P (Function.update x v u) := by
  change (∑ z ∈ off {v} x, f.eval P z) = _
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty v) x (f.eval P)

private theorem eval_pair (P : (∀ i, V i) → ℝ) {y b : ι} (hyb : y ≠ b)
    (f : Formula ι) (x : ∀ i, V i) :
    (Formula.sum {y, b} f).eval P x =
      ∑ u : V y, (Formula.sum {b} f).eval P (Function.update x y u) := by
  change (∑ z ∈ off {y, b} x, f.eval P z) = _
  have hb : b ∉ ({y} : Finset ι) := by simp [hyb.symm]
  rw [Finset.pair_comm y b, sum_off_insert hb]
  simp only [eval_one]
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty y) x (fun z => ∑ v : V b, f.eval P (Function.update z b v))

private theorem factor_b (M : Model G V) {t y a b : ι}
    (htb : t ≠ b) (hyb : y ≠ b) (hab : a ≠ b) (x : ∀ i, V i) :
    (∑ u : V b, cond M.joint {b} ∅ (Function.update x b u) *
      (cond M.joint {t} {y, a} (Function.update x b u) *
        cond M.joint {y} {a, b} (Function.update x b u))) =
      cond M.joint {t} {y, a} x * average M b (cond M.joint {y} {a, b}) x := by
  unfold average
  rw [Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [cond_update M htb (by simp [hyb.symm, hab.symm]), mul_left_comm]

private theorem eval_shape (M : Model G V) (r : Fin 4 → ι) (hr : Function.Injective r)
    (x : ∀ i, V i) :
    (F.map r).eval M.joint x =
      average M (r 2) (normalizeY (r 1) (fun z =>
        cond M.joint {r 0} {r 1, r 2} z *
          average M (r 3) (cond M.joint {r 1} {r 2, r 3}) z)) x := by
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  simp only [F, Formula.map, image_empty, image_insert, image_singleton,
    eval_pair _ hyb, eval_one, Formula.eval_mul,
    Formula.eval_div, Formula.eval_prob, factor_b M htb hyb hab]
  rfl

-- The first pair of alternatives gives K_a(y) = P(y | a).
private theorem inner_given (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {a b y : ι} (hab : a ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (h : DSep G {a} {b} ∅ ∨ DSep G {b} {y} {a}) :
    average M b (cond M.joint {y} {a, b}) = cond M.joint {y} {a} := by
  rw [Finset.pair_comm a b]
  rcases h with h | h
  · apply average_total M hyb (by simp [hab.symm])
    simpa only [LawfulSingleton.insert_empty_eq] using
      drop_obs dc hG M hab (notMem_empty _) (notMem_empty _) h
  · rw [drop_obs dc hG M hyb.symm (by simp [hab.symm]) (by simp [hya]) h]
    exact average_const M hyb (by simp [hab.symm])

-- In the other branch, dropping a and summing over b gives K_a(y) = P(y).
private theorem inner_unconditional (dc : DoCalculus ι V) (hG : Acyclic G)
    (M : Model G V) {a b y : ι} (hab : a ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (h : DSep G {a} {y} {b}) :
    average M b (cond M.joint {y} {a, b}) = cond M.joint {y} ∅ := by
  rw [drop_obs dc hG M hya.symm (by simp [hab]) (by simp [hyb]) h]
  simpa only [LawfulSingleton.insert_empty_eq] using
    average_total M hyb (notMem_empty _) rfl

private theorem unadjusted (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y : ι} (hty : t ≠ y) (h : DSep (under G {t}) {t} {y} ∅) (x : ∀ i, V i) :
    cond M.joint {y} {t} x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  simpa only [LawfulSingleton.insert_empty_eq] using
    exchange dc hG M hty (notMem_empty _) (notMem_empty _) h x

-- Expand the interventional law over a, keeping the value of t fixed.
private theorem adjusted (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {t y a : ι} (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hn : t ∉ ancestors G {a}) (hs : DSep (under G {t}) {t} {y} {a}) (x : ∀ i, V i) :
    average M a (cond M.joint {y} {t, a}) x = M.effect t y x := by
  have fixed (u : V a) : M.doJoint {t} (Function.update x a u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact Function.update_of_ne hta _ _
  have total := cond_total (M.doJoint {t} x) (notMem_empty a) hya x fun u => by
    rw [← fixed u]
    exact M.marg_doJoint_pos _ _ _
  rw [M.effect_eq_cond hG, total]
  unfold average
  refine sum_congr rfl fun u _ => ?_
  rw [← fixed u, drop_do dc hG M hta hn, LawfulSingleton.insert_empty_eq,
    exchange dc hG M hty (by simp [hta]) (by simp [hya]) hs]

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have rules := dc n card
  rw [eval_shape M r hr]
  rcases hc with ⟨hk, he⟩ | ⟨hk, he⟩
  · rw [inner_given rules hG M hab hya hyb hk,
      normalize_bayes M hty (by simp [hya])]
    rcases he with ⟨hn, hs⟩ | ⟨hi, hs⟩
    · exact adjusted rules hG M hty hta hya hn hs x
    · rw [Finset.pair_comm (r 0) (r 2),
        drop_obs rules hG M hya.symm (by simp [hta.symm]) (by simp [hty.symm]) hi,
        average_const M hya (by simp [hta.symm])]
      exact unadjusted rules hG M hty hs x
  · rw [inner_unconditional rules hG M hab hya hyb hk]
    rcases he with ⟨hn, hi⟩ | ⟨hi, hs⟩
    · rw [drop_obs rules hG M hty.symm (by simp [hya]) (by simp [hta]) hi.symm,
        normalize_product M hty (by simp [hya]) (notMem_empty _),
        average_const M hya (notMem_empty _), M.effect_eq_cond hG,
        drop_do rules hG M hty hn]
    · have bayes := normalize_bayes M hty (notMem_empty _)
      simp only [LawfulSingleton.insert_empty_eq] at bayes
      rw [Finset.pair_comm (r 1) (r 2),
        drop_obs rules hG M hta.symm (by simp [hya.symm]) (by simp [hty]) hi,
        bayes, average_const M hya (by simp [hta.symm])]
      exact unadjusted rules hG M hty hs x

end IdTheory.Discovered.Shape34

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape34.F IdTheory.Discovered.Shape34.C :=
  IdTheory.Discovered.Shape34.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape34.F IdTheory.Discovered.Shape34.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape34.sufficient

#print axioms IdTheory.Discovered.Shape34.sufficient
