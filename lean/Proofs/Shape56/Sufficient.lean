import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape56

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b) (P(t | a, b, y) P(y | b)) / ((sum_{y} P(t | a, b, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))))))

/-- The criterion: ((({T} ⊥ {A} | {B, Y} in G) ∧ ((¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))
section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Unless the iteration has stabilized, each step adds at least one vertex.
private theorem ancestors_closed (G : Graph ι) (v : ι) :
    addParents G (ancestors G {v}) = ancestors G {v} := by
  have grow (k : ℕ) :
      addParents G ((addParents G)^[k] {v}) ≠ (addParents G)^[k] {v} →
      k < ((addParents G)^[k] {v}).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have hn : addParents G ((addParents G)^[k] {v}) ≠ (addParents G)^[k] {v} :=
        fun e => h (congrArg (addParents G) e)
      have hl := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨subset_union_left, Ne.symm hn⟩)
      exact lt_of_le_of_lt (ih hn) hl
  exact by_contradiction fun h => (card_le_univ _).not_gt (grow (Fintype.card ι) h)

-- After cutting incoming edges at t, the only possible additional ancestor
-- of the pair is t itself.
private theorem bar_ancestors (G : Graph ι) (t v : ι) :
    ancestors (bar G {t}) ({t} ∪ {v}) ⊆ insert t (ancestors G {v}) := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact insert_subset_insert t subset_union_left (ih hj)
    obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
    rcases mem_insert.mp (ih hi) with rfl | hi'
    · simp [bar] at hji
    · apply mem_insert_of_mem
      apply mem_union_right
      refine mem_filter.mpr ⟨mem_univ _, i, hi', ?_⟩
      unfold bar at hji
      split at hji
      · exact False.elim (notMem_empty _ hji)
      · exact hji

-- A moral path cannot cross from an isolated vertex to another vertex.
private theorem isolated_path (H : Graph ι) (A : Finset ι) (t x y : ι)
    (iso : ∀ i j, moralAdj H A i j → (i = t ↔ j = t))
    (hxy : ¬ (x = t ↔ y = t)) (k : ℕ) :
    Disjoint ((addNeighbours H A ∅)^[k] {x}) {y} := by
  have inv (m : ℕ) : ∀ j ∈ (addNeighbours H A ∅)^[m] {x}, (x = t ↔ j = t) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih j hj
      obtain ⟨i, hi, hij⟩ := (mem_filter.mp hj).2.2
      exact (ih i hi).trans (iso i j hij)
  exact disjoint_singleton_right.mpr fun hy => hxy (inv k y hy)

private theorem sep_bar_of_nonanc {G : Graph ι} {t v : ι}
    (htv : t ≠ v) (hna : t ∉ ancestors G {v}) :
    DSep (bar G {t}) {v} {t} ∅ := by
  let A := ancestors (bar G {t}) ({t} ∪ {v})
  have hp (c : ι) (hc : c ∈ A) : t ∉ bar G {t} c := by
    rcases mem_insert.mp (bar_ancestors G t v hc) with rfl | hc'
    · simp [bar]
    · intro he
      have hct : c ≠ t := by rintro rfl; exact hna hc'
      have he' : t ∈ G c := by simpa [bar, hct] using he
      apply hna
      rw [← ancestors_closed G v]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c, hc', he'⟩)
  have iso : ∀ i j, moralAdj (bar G {t}) A i j → (i = t ↔ j = t) := by
    rintro i j ⟨hi, hj, e⟩
    constructor
    · rintro rfl
      rcases e with e | e | ⟨c, hc, e, _⟩
      · simp [bar] at e
      · exact (hp j hj e).elim
      · exact (hp c hc e).elim
    · rintro rfl
      rcases e with e | e | ⟨c, hc, _, e⟩
      · exact (hp i hi e).elim
      · simp [bar] at e
      · exact (hp c hc e).elim
  constructor
  · simp only [DSepDir, union_empty, sdiff_empty, union_comm ({v} : Finset ι) {t}]
    exact isolated_path _ A t v t iso (fun h => htv (h.mpr rfl).symm) _
  · simp only [DSepDir, union_empty, sdiff_empty]
    exact isolated_path _ A t t v iso (fun h => htv (h.mp rfl).symm) _

end GraphFacts

section Probabilities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) {t y a b : ι}

private theorem obs_pos (S : Finset ι) (z : ∀ j, V j) :
    0 < marg M.joint S z := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ S z

private theorem sum_one_role (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = ∑ u : V i, f (Function.update x i u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty i) x f

private theorem cond_update (P : (∀ j, V j) → ℝ) {i v : ι} {D : Finset ι}
    (hiv : i ≠ v) (hiD : i ∉ D) (z : ∀ j, V j) (u : V i) :
    cond P {v} D (Function.update z i u) = cond P {v} D z := by
  apply cond_congr
  intro j hj
  apply Function.update_of_ne
  rintro rfl
  simp [hiv, hiD] at hj

-- Write the unnormalized weight as a factor independent of y times a
-- conditional law of y. Positivity permits cancellation of the factor.
private theorem normalize_weight (q : (∀ j, V j) → ℝ) {U D : Finset ι}
    (hyt : y ≠ t) (hyU : y ∉ U) (hyD : y ∉ D)
    (hq : ∀ z, q z = cond M.joint {t} U z * cond M.joint {y} D z)
    (z : ∀ j, V j) :
    q z / (∑ w ∈ off {y} z, q w) = cond M.joint {y} D z := by
  have hp : 0 < cond M.joint {t} U z :=
    div_pos (obs_pos M _ _) (obs_pos M _ _)
  rw [sum_one_role]
  simp only [hq, cond_update M.joint hyt hyU]
  rw [← Finset.mul_sum, sum_cond_one M.joint hyD z (obs_pos M _ _), mul_one,
    mul_div_cancel_left₀ _ hp.ne']

-- After normalization the remaining conditional does not read a, so
-- summing out a leaves just the marginal weight of b.
private theorem sum_out_a {D : Finset ι} (hab : a ≠ b) (hay : a ≠ y)
    (haD : a ∉ D) (x : ∀ j, V j) :
    ∑ z ∈ off {a,b} x, cond M.joint {a} {b} z *
        (cond M.joint {b} ∅ z * cond M.joint {y} D z) =
      ∑ u : V b, cond M.joint {b} ∅ (Function.update x b u) *
        cond M.joint {y} D (Function.update x b u) := by
  have ha : a ∉ ({b} : Finset ι) := by simp [hab]
  rw [sum_off_insert ha, sum_one_role]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [cond_update M.joint hab (notMem_empty a), cond_update M.joint hay haD]
  rw [← Finset.sum_mul, sum_cond_one M.joint ha _ (obs_pos M _ _), one_mul]

private theorem reduce_formula (r : Fin 4 → ι) (hr : Function.Injective r)
    (U D : Finset ι) (hyU : r 1 ∉ U) (hyD : r 1 ∉ D) (haD : r 2 ∉ D)
    (hq : ∀ z, cond M.joint {r 0} {r 1, r 2, r 3} z * cond M.joint {r 1} {r 3} z =
      cond M.joint {r 0} U z * cond M.joint {r 1} D z)
    (x : ∀ j, V j) :
    (F.map r).eval M.joint x =
      ∑ u : V (r 3), cond M.joint {r 3} ∅ (Function.update x (r 3) u) *
        cond M.joint {r 1} D (Function.update x (r 3) u) := by
  simp only [F, Formula.map, image_insert, image_singleton, image_empty, Formula.eval_sum,
    Formula.eval_div, Formula.eval_mul, Formula.eval_prob]
  refine Eq.trans ?_ (sum_out_a M (a := r 2) (b := r 3) (y := r 1)
    (hr.ne (by decide)) (hr.ne (by decide)) haD x)
  refine Finset.sum_congr rfl fun z _ => ?_
  apply congrArg (cond M.joint {r 2} {r 3} z * ·)
  apply congrArg (cond M.joint {r 3} ∅ z * ·)
  exact normalize_weight M
    (fun w => cond M.joint {r 0} {r 1, r 2, r 3} w * cond M.joint {r 1} {r 3} w)
    (t := r 0) (hr.ne (by decide)) hyU hyD hq z

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem drop_observation {v w : ι} {D : Finset ι} (hvw : v ≠ w)
    (hv : v ∉ D) (hw : w ∉ D) (hs : DSep G {v} {w} D) (z : ∀ i, V i) :
    cond M.joint {v} (insert w D) z = cond M.joint {v} D z := by
  simpa only [M.doJoint_empty, singleton_union] using
    dc.rule1 G hG M ∅ {v} {w} D z z (by simp) (by simp) (by simp) (by simp)
      (by simp [hvw]) (by simp [hv]) (by simp [hw]) (by simpa using hs)

private theorem exchange {D : Finset ι} (hty : t ≠ y)
    (ht : t ∉ D) (hy : y ∉ D) (hs : DSep (under G {t}) {t} {y} D)
    (z : ∀ i, V i) :
    cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
  simpa only [M.doJoint_empty, singleton_union, empty_union] using
    dc.rule2 G hG M ∅ {y} {t} D z z (by simp) (by simp) (by simp) (by simp)
      (by simp [hty.symm]) (by simp [hy]) (by simp [ht]) (by simpa using hs.symm)

private theorem no_effect {v : ι} (htv : t ≠ v) (hna : t ∉ ancestors G {v})
    (z : ∀ i, V i) :
    cond (M.doJoint {t} z) {v} ∅ z = cond M.joint {v} ∅ z := by
  simpa only [M.doJoint_empty, empty_union] using
    dc.rule3 G hG M ∅ {v} {t} ∅ z z (by simp) (by simp) (by simp) (by simp)
      (by simp [htv.symm]) (by simp) (by simp)
      (by simpa using sep_bar_of_nonanc htv hna)

-- When a can be dropped, change the order of the two conditional factors
-- by applying the chain rule in each order.
private theorem factor_bayes (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hay : a ≠ y) (hab : a ≠ b) (hs : DSep G {t} {a} {b,y}) (z : ∀ j, V j) :
    cond M.joint {t} {y,a,b} z * cond M.joint {y} {b} z =
      cond M.joint {t} {b} z * cond M.joint {y} {t,b} z := by
  rw [pair_comm b y] at hs
  have h := drop_observation M dc hG hta (by simp [hty, htb]) (by simp [hay, hab]) hs z
  rw [insert_comm y a, h, mul_comm, cond_mul_cond M.joint y t {b} z (obs_pos M _ _).ne',
    cond_mul_cond M.joint t y {b} z (obs_pos M _ _).ne', insert_comm t y]

private theorem adjust_backdoor (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hna : t ∉ ancestors G {b}) (hs : DSep (under G {t}) {t} {y} {b})
    (x : ∀ j, V j) :
    (∑ u : V b, cond M.joint {b} ∅ (Function.update x b u) *
      cond M.joint {y} {t,b} (Function.update x b u)) = M.effect t y x := by
  have same (u : V b) : M.doJoint {t} (Function.update x b u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    simp [Function.update_of_ne htb]
  have pos (u : V b) :
      0 < marg (M.doJoint {t} x) (insert b ∅) (Function.update x b u) := by
    rw [← same u]
    exact M.marg_doJoint_pos _ _ _
  rw [M.effect_eq_cond hG, cond_total _ (notMem_empty b) hyb x pos]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← no_effect M dc hG htb hna, exchange M dc hG hty (by simp [htb])
    (by simp [hyb]) hs, same u, LawfulSingleton.insert_empty_eq]

private theorem adjust_constant (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hs : DSep G {y} {b} {t}) (hu : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ j, V j) :
    (∑ u : V b, cond M.joint {b} ∅ (Function.update x b u) *
      cond M.joint {y} {t,b} (Function.update x b u)) = M.effect t y x := by
  have h (u : V b) :
      cond M.joint {y} {t,b} (Function.update x b u) = cond M.joint {y} {t} x := by
    rw [pair_comm t b, drop_observation M dc hG hyb (by simp [hty.symm])
      (by simp [htb.symm]) hs, cond_update M.joint hyb.symm (by simp [htb.symm])]
  simp only [h]
  rw [← Finset.sum_mul, sum_cond_one M.joint (notMem_empty b) x (obs_pos M _ _),
    one_mul, M.effect_eq_cond hG]
  simpa only [LawfulSingleton.insert_empty_eq] using
    exchange M dc hG hty (notMem_empty _) (notMem_empty _) hu x

private theorem adjust_marginal (hty : t ≠ y) (hyb : y ≠ b)
    (hna : t ∉ ancestors G {y}) (x : ∀ j, V j) :
    (∑ u : V b, cond M.joint {b} ∅ (Function.update x b u) *
      cond M.joint {y} {b} (Function.update x b u)) = M.effect t y x := by
  rw [M.effect_eq_cond hG, no_effect M dc hG hty hna]
  simpa only [LawfulSingleton.insert_empty_eq] using
    (cond_total M.joint (notMem_empty b) hyb x (fun _ => obs_pos M _ _)).symm

end Probabilities

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hay : r 2 ≠ r 1 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have rules := dc n card
  rcases hc with ⟨hdrop, hcases⟩ | ⟨hna, hdrop⟩
  · refine (reduce_formula M r hr {r 3} {r 0, r 3} (by simp [hyb])
      (by simp [hty.symm, hyb]) (by simp [hta.symm, hab])
      (factor_bayes M rules hG hty hta htb hay hab hdrop) x).trans ?_
    rcases hcases with ⟨hna, hs⟩ | ⟨hs, hu⟩
    · exact adjust_backdoor M rules hG hty htb hyb hna hs x
    · exact adjust_constant M rules hG hty htb hyb hs hu x
  · refine (reduce_formula M r hr {r 2, r 3} {r 3} (by simp [hay.symm, hyb])
      (by simp [hyb]) (by simp [hab]) ?_ x).trans
        (adjust_marginal M rules hG hty hyb hna x)
    intro z
    rw [drop_observation M rules hG hty (by simp [hta, htb])
      (by simp [hay.symm, hyb]) hdrop z]

end IdTheory.Discovered.Shape56

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape56.F IdTheory.Discovered.Shape56.C :=
  IdTheory.Discovered.Shape56.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape56.F IdTheory.Discovered.Shape56.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape56.sufficient

#print axioms IdTheory.Discovered.Shape56.sufficient
