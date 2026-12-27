import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape50

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({Y} ⊥ {B} | {A, T} in G) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ (({Y} ⊥ {B} | {A, T} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ ((({Y} ⊥ {T} | {A, B} in G) ∨ ({T} ⊥ {B} | {A} in G)) ∧ ¬(T ∈ An(Y) in G) ∧ (({Y} ⊥ {A} | {B} in G) ∨ (({A} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {} in G)))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [0] [3] [2])) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [2] []))))) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3])))))))
section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- After at most |ι| steps the ancestor set is closed under parents.
private theorem parents_closed (G : Graph ι) (y : ι) :
    addParents G (ancestors G {y}) = ancestors G {y} := by
  let S := fun k : ℕ => (addParents G)^[k] {y}
  have step : ∀ k, S (k+1) = addParents G (S k) :=
    fun k => Function.iterate_succ_apply' _ _ _
  have growth : ∀ k, addParents G (S k) = S k ∨ k < (S k).card := by
    intro k
    induction k with
    | zero => right; simp [S]
    | succ k ih =>
      rw [step]
      by_cases h : addParents G (S k) = S k
      · left; rw [h]; exact h
      · right
        have sub : S k ⊆ addParents G (S k) := subset_union_left
        have lt := card_lt_card (show S k ⊂ addParents G (S k) from
          ⟨sub, fun rev => h (Subset.antisymm rev sub)⟩)
        exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih.resolve_left h)) lt
  exact (growth (Fintype.card ι)).resolve_right (not_lt.mpr (card_le_univ _))

private theorem sep_by_cut {G : Graph ι} {x y : ι} (p : ι → Prop)
    (hx : p x) (hy : ¬p y)
    (h : ∀ i j, moralAdj G (ancestors G {x,y}) i j → p i → p j) :
    DSepDir G {x} {y} ∅ := by
  have reach : ∀ k : ℕ, ∀ i ∈ (addNeighbours G (ancestors G {x,y}) ∅)^[k] {x}, p i := by
    intro k
    induction k with
    | zero => simpa using hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih _ hj
      · obtain ⟨_, _, i, hi, hij⟩ := mem_filter.mp hj
        exact h _ _ hij (ih _ hi)
  simp only [DSepDir, union_empty, sdiff_empty, singleton_union, disjoint_singleton_right]
  exact fun e => hy (reach _ _ e)

-- In the ancestral graph after cutting incoming edges at t, the only
-- possible extra vertex beyond the ancestors of y is t itself. It has
-- no children there, so moralization leaves it isolated.
private theorem sep_bar_of_nonanc {G : Graph ι} {t y : ι} (hty : t ≠ y)
    (hn : t ∉ ancestors G {y}) : DSep (bar G {t}) {y} {t} ∅ := by
  let H := bar G {t}
  have empty : H t = ∅ := by simp [H, bar]
  have bound : ∀ k : ℕ, ∀ i ∈ (addParents H)^[k] {y,t},
      i = t ∨ i ∈ (addParents G)^[k] {y} := by
    intro k
    induction k with
    | zero => simp [or_comm]
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact (ih _ hi).imp_right (fun e => mem_union_left _ e)
      · obtain ⟨_, c, hc, e⟩ := mem_filter.mp hi
        have ne : c ≠ t := by rintro rfl; simp [H, bar] at e
        right
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c,
          (ih c hc).resolve_left ne, by simpa [H, bar, ne] using e⟩)
  have out : ∀ c ∈ ancestors H {y,t}, t ∉ H c := by
    intro c hc e
    by_cases ne : c = t
    · rw [ne, empty] at e; exact notMem_empty _ e
    apply hn
    rw [← parents_closed G y]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c,
      (bound _ c hc).resolve_left ne, by simpa [H, bar, ne] using e⟩)
  have forward : ∀ i j, moralAdj H (ancestors H {y,t}) i j → i ≠ t → j ≠ t := by
    rintro i j ⟨hi, _, e⟩ _ rfl
    rcases e with e | e | ⟨c, hc, _, e⟩
    · exact out _ hi e
    · simp [H, bar] at e
    · exact out _ hc e
  constructor
  · exact sep_by_cut (fun i => i ≠ t) hty.symm (fun h => h rfl) forward
  · apply sep_by_cut (fun i => i = t) rfl hty.symm
    rw [Finset.pair_comm t y]
    rintro i j ⟨hi, hj, e⟩ rfl
    rcases e with e | e | ⟨c, hc, e, _⟩
    · simp [bar] at e
    · exact (out _ hj e).elim
    · exact (out _ hc e).elim

end GraphFacts

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {v y t a b : ι} {D E : Finset ι}

-- Average a function over one coordinate, with weights P(v | D).
private noncomputable def avg (v : ι) (D : Finset ι)
    (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ u : V v, cond M.joint {v} D (Function.update x v u) * f (Function.update x v u)

private theorem obs_pos (D : Finset ι) (x : ∀ i, V i) : 0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private theorem avg_weights (e : cond M.joint {v} D = cond M.joint {v} E) :
    avg M v D = avg M v E := by
  funext f x
  simp only [avg, e]

private theorem avg_total (hv : v ∉ D) (hy : y ≠ v) :
    avg M v D (cond M.joint {y} (insert v D)) = cond M.joint {y} D := by
  funext x
  exact (cond_total M.joint hv hy x (fun _ => obs_pos M _ _)).symm

private theorem cond_update (hy : y ≠ v) (he : v ∉ E) (x : ∀ i, V i) (u : V v) :
    cond M.joint {y} E (Function.update x v u) = cond M.joint {y} E x := by
  apply cond_congr
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  simp [Ne.symm hy, he] at hi

private theorem avg_ignore (hv : v ∉ D) (hy : y ≠ v) (he : v ∉ E) :
    avg M v D (cond M.joint {y} E) = cond M.joint {y} E := by
  funext x
  simp only [avg, cond_update M hy he, ← Finset.sum_mul,
    sum_cond_one M.joint hv x (obs_pos M D x), one_mul]

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
private theorem drop_obs (hy : y ≠ v) (hyD : y ∉ D) (hvD : v ∉ D)
    (h : DSep G {y} {v} D) :
    cond M.joint {y} (insert v D) = cond M.joint {y} D := by
  funext x
  have e := dc.rule1 G hG M ∅ {y} {v} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hy])
    (disjoint_singleton_left.mpr hyD) (disjoint_singleton_left.mpr hvD)
    (by simpa using h)
  simpa only [M.doJoint_empty, singleton_union] using e

include dc hG in
private theorem exchange (hy : y ≠ t) (hyD : y ∉ D) (htD : t ∉ D)
    (h : DSep (under G {t}) {y} {t} D) (x : ∀ i, V i) :
    cond (M.doJoint {t} x) {y} D x = cond M.joint {y} (insert t D) x := by
  have e := dc.rule2 G hG M ∅ {y} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hy])
    (disjoint_singleton_left.mpr hyD) (disjoint_singleton_left.mpr htD)
    (by simpa using h)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using e.symm

include dc hG in
private theorem no_effect (hty : t ≠ y) (hn : t ∉ ancestors G {y}) (x : ∀ i, V i) :
    cond (M.doJoint {t} x) {y} ∅ x = cond M.joint {y} ∅ x := by
  have e := dc.rule3 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
    (by simpa using sep_bar_of_nonanc hty hn)
  simpa only [M.doJoint_empty, empty_union] using e

include dc hG in
private theorem adjust_b (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hn : t ∉ ancestors G {b}) (hs : DSep (under G {t}) {y} {t} {b})
    (x : ∀ i, V i) :
    avg M b ∅ (cond M.joint {y} {t,b}) x = cond (M.doJoint {t} x) {y} ∅ x := by
  have fixed (u : V b) : M.doJoint {t} x = M.doJoint {t} (Function.update x b u) := by
    apply M.doJoint_congr
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact (Function.update_of_ne htb _ _).symm
  rw [cond_total (M.doJoint {t} x) (notMem_empty b) hyb x (fun u => by
    rw [fixed u]
    exact M.marg_doJoint_pos _ _ _)]
  unfold avg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LawfulSingleton.insert_empty_eq, fixed u, no_effect M dc hG htb hn,
    exchange M dc hG hty.symm (by simp [hyb]) (by simp [htb]) hs]

private theorem off_one (v : ι) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {v} x, f z = ∑ u : V v, f (Function.update x v u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty v) x f

-- Split the two simultaneous bindings in the order B, A, leaving the
-- treatment update local to the innermost product.
private theorem eval_shape (r : Fin 4 → ι) (hr : Function.Injective r) (x : ∀ i, V i) :
    (F.map r).eval M.joint x =
    avg M (r 3) ∅ (avg M (r 2) {r 0}
      (avg M (r 0) {r 2} (cond M.joint {r 1} {r 0, r 2, r 3}))) x := by
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
  change (∑ z ∈ off {r 2, r 3} x, cond M.joint {r 2} {r 0} z *
    (cond M.joint {r 3} ∅ z *
      ∑ w ∈ off {r 0} z, cond M.joint {r 0} {r 2} w *
        cond M.joint {r 1} {r 0, r 2, r 3} w)) = _
  rw [sum_off_insert (show r 2 ∉ ({r 3} : Finset ι) by simp [hab]), off_one]
  unfold avg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [off_one, cond_update M hab.symm (notMem_empty _), mul_left_comm]

-- The average is the conditional on D if the outcome ignores v,
-- or if the weights agree with P(v | D).
include dc hG in
private theorem avg_reduce (hy : y ≠ v) (hyD : y ∉ D) (hvD : v ∉ D)
    (hvE : v ∉ E)
    (h : DSep G {y} {v} D ∨ cond M.joint {v} E = cond M.joint {v} D) :
    avg M v E (cond M.joint {y} (insert v D)) = cond M.joint {y} D := by
  rcases h with h | h
  · rw [drop_obs M dc hG hy hyD hvD h, avg_ignore M hvE hy hvD]
  · rw [avg_weights M h, avg_total M hvD hy]

-- If T can be dropped given A,D, we can instead insert it and
-- marginalize A with the weights P(a | t,D).
include dc hG in
private theorem avg_mediated (hy : y ≠ t) (hya : y ≠ a) (hta : t ≠ a)
    (hyD : y ∉ D) (haD : a ∉ D) (htD : t ∉ D)
    (h : DSep G {y} {t} (insert a D))
    (hw : cond M.joint {a} E = cond M.joint {a} (insert t D)) :
    avg M a E (cond M.joint {y} (insert a D)) = cond M.joint {y} (insert t D) := by
  rw [avg_weights M hw, ← drop_obs M dc hG hy (by simp [hya, hyD])
    (by simp [hta, htD]) h, Finset.insert_comm t a, avg_total M (by simp [hta.symm, haD]) hya]

end Probability

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  specialize dc n card
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  rw [eval_shape M r hr, M.effect_eq_cond hG]
  set t := r 0
  set y := r 1
  set a := r 2
  set b := r 3
  have hat : a ∉ ({t} : Finset (Fin n)) := by simp [hta.symm]
  have hta' : t ∉ ({a} : Finset (Fin n)) := by simp [hta]
  have hab' : a ∉ ({b} : Finset (Fin n)) := by simp [hab]
  have hyb' : y ∉ ({b} : Finset (Fin n)) := by simp [hyb]
  have htb' : t ∉ ({b} : Finset (Fin n)) := by simp [htb]
  have weightA (h : DSep G {t} {a} ∅) :
      cond M.joint {a} {t} = cond M.joint {a} ∅ := by
    simpa only [LawfulSingleton.insert_empty_eq] using
      drop_obs M dc hG hta.symm (notMem_empty _) (notMem_empty _) h.symm
  have innerA (h : DSep G {y} {b} {a,t}) :
      avg M t {a} (cond M.joint {y} {t,a,b}) = cond M.joint {y} {a} := by
    have e := drop_obs M dc hG hyb (by simp [hya, hty.symm]) (by simp [hab.symm, htb.symm]) h
    rw [Finset.pair_comm a t, Finset.insert_comm b t, Finset.pair_comm b a] at e
    rw [e, avg_total M hta' hty.symm]
  have innerAB (h : DSep G {y} {t} {a,b} ∨ DSep G {t} {b} {a}) :
      avg M t {a} (cond M.joint {y} {t,a,b}) = cond M.joint {y} {a,b} := by
    refine avg_reduce M dc hG hty.symm (by simp [hya, hyb]) (by simp [hta, htb]) hta' ?_
    apply h.imp_right
    intro hs
    rw [Finset.pair_comm a b]
    exact (drop_obs M dc hG htb hta' (by simp [hab.symm]) hs).symm
  rcases hc with ⟨hb, hn, ha⟩ | ⟨hb, ht, hu⟩ | ⟨hi, hn, ha⟩ | ⟨ht, ha, hn, hu⟩
  -- Case 1. The inner sum gives P(y | a), then averaging over A gives P(y).
  · have e := avg_reduce M dc hG hya (notMem_empty y) (notMem_empty a) hat
      (ha.symm.imp_right weightA)
    rw [LawfulSingleton.insert_empty_eq] at e
    rw [innerA hb, e, avg_ignore M (notMem_empty b) hyb (notMem_empty b),
      no_effect M dc hG hty hn]
  -- Case 2. Averaging P(y | a) gives P(y | t), so apply Rule 2.
  · have e := avg_mediated M dc hG hty.symm hya hta (notMem_empty y)
      (notMem_empty a) (notMem_empty t) ht (E := {t}) (by simp)
    simp only [LawfulSingleton.insert_empty_eq] at e
    rw [innerA hb, e, avg_ignore M (notMem_empty b) hyb (by simp [htb.symm]),
      exchange M dc hG hty.symm (notMem_empty y) (notMem_empty t) hu,
      LawfulSingleton.insert_empty_eq]
  -- Case 3. Average P(y | a,b) to obtain P(y | b), then P(y).
  · have e : avg M a {t} (cond M.joint {y} {a,b}) = cond M.joint {y} {b} := by
      refine avg_reduce M dc hG hya hyb' hab' hat (ha.imp_right ?_)
      rintro ⟨hs, h⟩
      have w := drop_obs M dc hG hab (notMem_empty a) (notMem_empty b) hs
      rw [LawfulSingleton.insert_empty_eq] at w
      exact (weightA h).trans w.symm
    have tot := avg_total M (notMem_empty b) hyb
    rw [LawfulSingleton.insert_empty_eq] at tot
    rw [innerAB hi, e, tot, no_effect M dc hG hty hn]
  -- Case 4. The A average gives P(y | t,b), leaving adjustment over B.
  · have w := drop_obs M dc hG hab hat (by simp [htb.symm]) ha
    rw [Finset.pair_comm b t] at w
    rw [innerAB (.inl ht), avg_mediated M dc hG hty.symm hya hta hyb' hab' htb' ht w.symm]
    exact adjust_b M dc hG hty htb hyb hn hu x

end IdTheory.Discovered.Shape50

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape50.F IdTheory.Discovered.Shape50.C :=
  IdTheory.Discovered.Shape50.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape50.F IdTheory.Discovered.Shape50.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape50.sufficient

#print axioms IdTheory.Discovered.Shape50.sufficient
