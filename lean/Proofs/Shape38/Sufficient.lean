import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape38

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({B} ⊥ {T} | {} in G))) ∨ (({A} ⊥ {T} | {} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], []⟩ [3] [0] []))) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))))
section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

/-- If a step still adds a node, every preceding step added a node too. -/
private theorem parents_closed (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) ⊆ ancestors G S := by
  let U := fun k : ℕ => (addParents G)^[k] S
  have step (k : ℕ) : U (k+1) = addParents G (U k) :=
    Function.iterate_succ_apply' _ _ _
  have inc (k : ℕ) : U k ⊆ U (k+1) := by
    rw [step]
    exact subset_union_left
  have size (k : ℕ) (h : ¬ U (k+1) ⊆ U k) : k+1 ≤ (U (k+1)).card := by
    have grow : (U k).card < (U (k+1)).card := card_lt_card ⟨inc k, h⟩
    induction k with
    | zero => exact Nat.zero_lt_of_lt grow
    | succ k ih =>
      have prev : ¬ U (k+1) ⊆ U k := by
        intro hs
        have eq : U (k+1) = U k := Subset.antisymm hs (inc k)
        apply h
        rw [step (k+1), eq, ← step k]
        exact hs
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih prev (card_lt_card ⟨inc k, prev⟩)) grow)
  change addParents G (U (Fintype.card ι)) ⊆ U (Fintype.card ι)
  rw [← step]
  by_contra h
  exact (Nat.not_succ_le_self _) (le_trans (size _ h) (card_le_univ _))

/-- A node with no incident moral edges cannot reach another node,
and it cannot be reached from another node. -/
private theorem isolated_sep {t b : ι} (htb : t ≠ b)
    (h : ∀ i j, moralAdj G (ancestors G {t, b}) i j → i ≠ t ∧ j ≠ t) :
    DSep G {b} {t} ∅ := by
  let N := addNeighbours G (ancestors G {t, b}) ∅
  have keep (a : ι) (k : ℕ) : ∀ j ∈ N^[k] {a}, j = t ↔ a = t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with old | new
      · exact ih j old
      obtain ⟨_, _, i, hi, e⟩ := mem_filter.mp new
      exact (iff_of_false (h i j e).2 (fun ha => (h i j e).1 ((ih i hi).mpr ha)))
  unfold DSep DSepDir
  rw [union_comm ({b} : Finset ι) {t}]
  simp only [union_empty, sdiff_empty, singleton_union, disjoint_singleton_right]
  exact ⟨fun ht => htb ((keep b _ t ht).mp rfl).symm,
         fun hb => htb ((keep t _ b hb).mpr rfl).symm⟩

/-- Cutting the incoming arrows at T isolates T in the relevant
ancestral moral graph whenever T is not an ancestor of B. -/
private theorem sep_of_nonanc {t b : ι} (htb : t ≠ b) (hna : t ∉ ancestors G {b}) :
    DSep (bar G {t}) {b} {t} ∅ := by
  let H := bar G {t}
  let A := ancestors G {b}
  have base (k : ℕ) : b ∈ (addParents G)^[k] {b} := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have par {i j : ι} (hi : i ∈ A) (hj : j ∈ G i) : j ∈ A :=
    parents_closed G {b} (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩))
  have edge {i j : ι} (e : j ∈ H i) : i ≠ t ∧ j ∈ G i := by
    by_cases eq : i = t
    · simp [H, bar, eq] at e
    · exact ⟨eq, by simpa [H, bar, eq] using e⟩
  have sub (k : ℕ) : (addParents H)^[k] {t, b} ⊆ insert t A := by
    induction k with
    | zero => exact insert_subset_insert t (singleton_subset_iff.mpr (base (Fintype.card ι)))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with old | new
      · exact ih old
      obtain ⟨_, i, hi, e⟩ := mem_filter.mp new
      exact mem_insert_of_mem (par ((mem_insert.mp (ih hi)).resolve_left (edge e).1) (edge e).2)
  have avoid {i j : ι} (hi : i ∈ ancestors H {t, b}) (e : j ∈ H i) :
      i ≠ t ∧ j ≠ t := by
    have hm := par ((mem_insert.mp (sub _ hi)).resolve_left (edge e).1) (edge e).2
    exact ⟨(edge e).1, by rintro rfl; exact hna hm⟩
  apply isolated_sep htb
  rintro i j ⟨hi, hj, e | e | ⟨c, hc, ei, ej⟩⟩
  · exact avoid hi e
  · exact (avoid hj e).symm
  · exact ⟨(avoid hc ei).2, (avoid hc ej).2⟩

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V)

open Function (update)

private theorem obs_pos (D : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private theorem obs_norm {v : ι} {D : Finset ι} (hv : v ∉ D) (x : ∀ j, V j) :
    (∑ u : V v, cond M.joint {v} D (update x v u)) = 1 :=
  sum_cond_one _ hv x (obs_pos M D x)

private theorem obs_total {v w : ι} {D : Finset ι} (hw : w ∉ D) (hvw : v ≠ w)
    (x : ∀ j, V j) :
    cond M.joint {v} D x =
      ∑ u : V w, cond M.joint {w} D (update x w u) *
        cond M.joint {v} (insert w D) (update x w u) :=
  cond_total _ hw hvw x (fun _ => obs_pos M _ _)

private theorem ignore_update (P : (∀ j, V j) → ℝ) {v w : ι} {D : Finset ι}
    (hwv : w ≠ v) (hw : w ∉ D) (x : ∀ j, V j) (u : V w) :
    cond P {v} D (update x w u) = cond P {v} D x := by
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by rintro rfl; simp [hwv, hw] at hi) _ _

/-- The distribution on B obtained by drawing a fresh treatment given A. -/
private noncomputable def weight (t a b : ι) (x : ∀ j, V j) : ℝ :=
  ∑ u : V t, cond M.joint {b} {t} (update x t u) *
    cond M.joint {t} {a} (update x t u)

private theorem weight_norm {t a b : ι} (hbt : b ≠ t) (hba : b ≠ a) (hta : t ≠ a)
    (x : ∀ j, V j) :
    (∑ v : V b, weight M t a b (update x b v)) = 1 := by
  unfold weight
  rw [Finset.sum_comm]
  have hb : b ∉ ({t} : Finset ι) := by simp [hbt]
  have ha : b ∉ ({a} : Finset ι) := by simp [hba]
  simp only [Function.update_comm hbt, ignore_update M.joint hbt ha, ← Finset.sum_mul,
    obs_norm M hb, one_mul]
  exact obs_norm M (by simp [hta]) x

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem drop_obs {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hv : v ∉ D)
    (hw : w ∉ D) (hs : DSep G {v} {w} D) (x : ∀ j, V j) :
    cond M.joint {v} (insert w D) x = cond M.joint {v} D x := by
  have h := dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (disjoint_singleton_left.mpr hv)
    (disjoint_singleton_left.mpr hw) (by simpa using hs)
  simpa only [Model.doJoint_empty, singleton_union] using h

private theorem exchange {y t : ι} {D : Finset ι} (hyt : y ≠ t) (hy : y ∉ D)
    (ht : t ∉ D) (hs : DSep (under G {t}) {t} {y} D) (x : ∀ j, V j) :
    cond M.joint {y} (insert t D) x = cond (M.doJoint {t} x) {y} D x := by
  have h := dc.rule2 G hG M ∅ {y} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hyt]) (disjoint_singleton_left.mpr hy)
    (disjoint_singleton_left.mpr ht) (by simpa using hs.symm)
  simpa only [Model.doJoint_empty, empty_union, singleton_union] using h

private theorem remove_do {t b : ι} (htb : t ≠ b) (hna : t ∉ ancestors G {b})
    (x : ∀ j, V j) :
    cond (M.doJoint {t} x) {b} ∅ x = cond M.joint {b} ∅ x := by
  have h := dc.rule3 G hG M ∅ {b} {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [htb.symm]) (by simp) (by simp)
    (by simpa using sep_of_nonanc htb hna)
  simpa only [Model.doJoint_empty, empty_union] using h

/-- Either independence makes the inner weight equal to the marginal of B. -/
private theorem weight_marginal {t a b : ι} (hbt : b ≠ t) (hta : t ≠ a)
    (hs : DSep G {b} {t} ∅ ∨ DSep G {a} {t} ∅) (x : ∀ j, V j) :
    weight M t a b x = cond M.joint {b} ∅ x := by
  unfold weight
  rcases hs with h | h
  · have e := drop_obs M dc hG hbt (notMem_empty _) (notMem_empty _) h
    simp only [LawfulSingleton.insert_empty_eq] at e
    simp only [e, ignore_update M.joint hbt.symm (notMem_empty _), ← Finset.mul_sum]
    rw [obs_norm M (by simp [hta]), mul_one]
  · have e := drop_obs M dc hG hta (notMem_empty _) (notMem_empty _) h.symm
    simp only [LawfulSingleton.insert_empty_eq] at e
    rw [obs_total M (notMem_empty _) hbt x]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [e, mul_comm]
    rfl

/-- For each fixed A, averaging the outcome over B with the inner
weights already gives the effect. -/
private theorem weighted_effect {t y a b : ι}
    (hyt : y ≠ t) (hyb : y ≠ b) (hta : t ≠ a) (hbt : b ≠ t) (hba : b ≠ a)
    (hc : (DSep (under G {t}) {t} {y} ∅ ∧
             (DSep G {y} {b} {t} ∨ DSep G {b} {t} ∅)) ∨
          (DSep G {a} {t} ∅ ∧ t ∉ ancestors G {b} ∧ DSep (under G {t}) {t} {y} {b}))
    (x : ∀ j, V j) :
    (∑ v : V b, cond M.joint {y} {t, b} (update x b v) *
      weight M t a b (update x b v)) = M.effect t y x := by
  have sw : ({t, b} : Finset ι) = {b, t} := pair_comm _ _
  have hbt' : b ∉ ({t} : Finset ι) := by simp [hbt]
  rw [M.effect_eq_cond hG]
  rcases hc with ⟨back, sep⟩ | ⟨hat, hna, back⟩
  · have e := exchange M dc hG hyt (notMem_empty _) (notMem_empty _) back x
    rw [← e, LawfulSingleton.insert_empty_eq, sw]
    rcases sep with hy | hb
    · have drop := drop_obs M dc hG hyb (by simp [hyt]) hbt' hy
      simp only [drop, ignore_update M.joint hyb.symm hbt', ← Finset.mul_sum,
        weight_norm M hbt hba hta, mul_one]
    · have drop := drop_obs M dc hG hbt (notMem_empty _) (notMem_empty _) hb
      simp only [LawfulSingleton.insert_empty_eq] at drop
      rw [obs_total M hbt' hyb x]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [weight_marginal M dc hG hbt hta (.inl hb), drop, mul_comm]
  · have fixed (v : V b) : M.doJoint {t} (update x b v) = M.doJoint {t} x := by
      apply M.doJoint_congr
      intro i hi
      rw [mem_singleton.mp hi]
      exact Function.update_of_ne hbt.symm _ _
    have pos (v : V b) :
        0 < marg (M.doJoint {t} x) (insert b ∅) (update x b v) := by
      rw [← fixed v]
      exact M.marg_doJoint_pos _ _ _
    rw [cond_total _ (notMem_empty _) hyb x pos]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [LawfulSingleton.insert_empty_eq, ← fixed v,
      remove_do M dc hG hbt.symm hna, weight_marginal M dc hG hbt hta (.inr hat),
      exchange M dc hG hyt (by simp [hyb]) (by simp [hbt.symm]) back, mul_comm]

omit dc hG in
private theorem sum_one_var (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    (∑ z ∈ off {i} x, f z) = ∑ v : V i, f (update x i v) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, Finset.sum_singleton] using
    (sum_off_insert (notMem_empty i) x f)

omit dc hG in
private theorem effect_update {t y a : ι} (hta : t ≠ a) (hya : y ≠ a)
    (x : ∀ j, V j) (u : V a) : M.effect t y (update x a u) = M.effect t y x := by
  have fixed : M.doJoint {t} (update x a u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi]
    exact Function.update_of_ne hta _ _
  unfold Model.effect
  rw [fixed]
  apply marg_congr
  intro i hi
  rw [mem_singleton.mp hi]
  exact Function.update_of_ne hya _ _

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have h10 : r 1 ≠ r 0 := hr.ne (by decide)
  have h12 : r 1 ≠ r 2 := hr.ne (by decide)
  have h13 : r 1 ≠ r 3 := hr.ne (by decide)
  have h02 : r 0 ≠ r 2 := hr.ne (by decide)
  have h30 : r 3 ≠ r 0 := hr.ne (by decide)
  have h32 : r 3 ≠ r 2 := hr.ne (by decide)
  have h3 : r 3 ∉ ({r 0} : Finset (Fin n)) := by simp [h30]
  have h2 : r 2 ∉ ({r 0} : Finset (Fin n)) := by simp [h02.symm]
  have avg := weighted_effect M (dc n card) hG h10 h13 h02 h30 h32 hc
  simp only [F, Formula.map, image_insert, image_singleton, Formula.eval_sum,
    Formula.eval_mul, Formula.eval_prob]
  change (∑ z ∈ off {r 2, r 3} x, cond M.joint {r 2} {r 0} z *
    (cond M.joint {r 1} {r 0, r 3} z *
      ∑ w ∈ off {r 0} z, cond M.joint {r 3} {r 0} w * cond M.joint {r 0} {r 2} w)) =
    M.effect (r 0) (r 1) x
  unfold weight at avg
  simp only [sum_one_var]
  rw [pair_comm (r 2) (r 3), sum_off_insert (by simp [h32]), sum_one_var]
  simp only [ignore_update M.joint h32 h3, ← Finset.mul_sum, avg,
    effect_update M h02 h12, ← Finset.sum_mul, obs_norm M h2, one_mul]

end IdTheory.Discovered.Shape38

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape38.F IdTheory.Discovered.Shape38.C :=
  IdTheory.Discovered.Shape38.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape38.F IdTheory.Discovered.Shape38.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape38.sufficient

#print axioms IdTheory.Discovered.Shape38.sufficient
