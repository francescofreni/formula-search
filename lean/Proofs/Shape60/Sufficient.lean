import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape60

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, b, y) P(y | a))) / ((sum_{b, y} P(b) P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [2] [0])))))
section Graph

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- An increasing sequence of parent sets starting at a singleton stabilizes
-- within the number of vertices.
private theorem ancestor_closure (G : Graph ι) (v : ι) :
    v ∈ ancestors G {v} ∧ ∀ i ∈ ancestors G {v}, G i ⊆ ancestors G {v} := by
  let S := fun k : ℕ => (addParents G)^[k] {v}
  have step (k : ℕ) : S (k+1) = addParents G (S k) :=
    Function.iterate_succ_apply' _ _ _
  have inc (k : ℕ) : S k ⊆ S (k+1) := by
    rw [step]
    exact subset_union_left
  have bound (k : ℕ) : S (k+1) = S k ∨ k < (S k).card := by
    induction k with
    | zero => right; simp [S]
    | succ k ih =>
      by_cases e : S (k+1) = S k
      · left
        exact (step (k+1)).trans ((congrArg (addParents G) e).trans (step k).symm)
      · right
        exact (Nat.succ_lt_succ (ih.resolve_left e)).trans_le
          (card_lt_card (ssubset_of_subset_of_ne (inc k) (Ne.symm e)))
  have fix : addParents G (ancestors G {v}) = ancestors G {v} :=
    (step _).symm.trans ((bound (Fintype.card ι)).resolve_right
      (not_lt.mpr (card_le_univ _)))
  constructor
  · have mem (k : ℕ) : v ∈ S k := by
      induction k with
      | zero => exact mem_singleton_self _
      | succ k ih => exact inc k ih
    exact mem _
  · intro i hi j hj
    rw [← fix]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_subset {f : Finset ι → Finset ι} {S A : Finset ι}
    (init : S ⊆ A) (step : ∀ R, R ⊆ A → f R ⊆ A) (n : ℕ) :
    f^[n] S ⊆ A := by
  induction n with
  | zero => exact init
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

-- Cutting incoming arrows isolates t in the relevant ancestral moral graph.
private theorem nonancestor_sep {G : Graph ι} {t v : ι} (hn : t ∉ ancestors G {v}) :
    DSep (bar G {t}) {v} {t} ∅ := by
  let H := bar G {t}
  let A := ancestors G {v}
  let D := ancestors H ({t} ∪ {v})
  obtain ⟨hv, closed⟩ := ancestor_closure G v
  have ht : t ≠ v := by rintro rfl; exact hn hv
  have parents (i : ι) (hi : i ∈ insert t A) : H i ⊆ A := by
    rcases mem_insert.mp hi with rfl | h
    · simp [H, bar]
    · exact (show H i ⊆ G i by simp [H, bar]; split <;> simp).trans (closed i h)
  have sub : D ⊆ insert t A := by
    apply iter_subset
    · simp [A, hv]
    · intro R h i hi
      rcases mem_union.mp hi with hi | hi
      · exact h hi
      · obtain ⟨_, c, hc, hic⟩ := mem_filter.mp hi
        exact mem_insert_of_mem (parents c (h hc) hic)
  have inside (i j : ι) (h : moralAdj H D i j) : i ∈ A ∧ j ∈ A := by
    obtain ⟨hi, hj, he⟩ := h
    have mem (k : ι) (hk : k ∈ D) (p : ι) (hp : p ∈ H k) : k ∈ A := by
      rcases mem_insert.mp (sub hk) with rfl | ha
      · simp [H, bar] at hp
      · exact ha
    rcases he with h | h | ⟨c, hc, h1, h2⟩
    · exact ⟨mem i hi j h, parents i (sub hi) h⟩
    · exact ⟨parents j (sub hj) h, mem j hj i h⟩
    · exact ⟨parents c (sub hc) h1, parents c (sub hc) h2⟩
  change DSep H {v} {t} ∅
  unfold DSep DSepDir
  simp only [union_empty, sdiff_empty, union_comm ({v} : Finset ι) {t}]
  constructor
  · have reach : (addNeighbours H D ∅)^[Fintype.card ι] {v} ⊆ A := by
      apply iter_subset (singleton_subset_iff.mpr hv)
      intro R h j hj
      rcases mem_union.mp hj with hj | hj
      · exact h hj
      · obtain ⟨_, _, i, _, he⟩ := mem_filter.mp hj
        exact (inside i j he).2
    exact disjoint_singleton_right.mpr (fun h => hn (reach h))
  · have reach : (addNeighbours H D ∅)^[Fintype.card ι] {t} ⊆ {t} := by
      apply iter_subset (Subset.refl _)
      intro R h j hj
      rcases mem_union.mp hj with hj | hj
      · exact h hj
      · obtain ⟨_, _, i, hi, he⟩ := mem_filter.mp hj
        exact (hn ((mem_singleton.mp (h hi)) ▸ (inside i j he).1)).elim
    exact disjoint_singleton_right.mpr (fun h => ht (mem_singleton.mp (reach h)).symm)

end Graph

section Probability

open Function (update)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

private theorem joint_marg_pos (S : Finset ι) (z : ∀ j, V j) :
    0 < marg M.joint S z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos _ _ _

private theorem joint_cond_pos (i : ι) (S : Finset ι) (z : ∀ j, V j) :
    0 < cond M.joint {i} S z :=
  div_pos (joint_marg_pos M _ _) (joint_marg_pos M _ _)

private theorem cond_update {i w : ι} {S : Finset ι} (h : w ∉ insert i S)
    (z : ∀ j, V j) (u : V w) :
    cond M.joint {i} S (update z w u) = cond M.joint {i} S z := by
  apply cond_congr
  intro j hj
  rw [singleton_union] at hj
  exact Function.update_of_ne (by rintro rfl; exact h hj) _ _

private theorem obs_drop (dc : DoCalculus ι V) (hG : Acyclic G)
    {i j : ι} {S : Finset ι} (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    (hs : DSep G {i} {j} S) (z : ∀ k, V k) :
    cond M.joint {i} (insert j S) z = cond M.joint {i} S z := by
  have h := dc.rule1 G hG M ∅ {i} {j} S z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hij)
    (disjoint_singleton_left.mpr hi) (disjoint_singleton_left.mpr hj) (by simpa)
  simpa only [M.doJoint_empty, singleton_union] using h

private theorem exchange (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} {S : Finset ι} (hyt : y ≠ t) (hy : y ∉ S) (ht : t ∉ S)
    (hs : DSep (under G {t}) {y} {t} S) (z : ∀ k, V k) :
    cond M.joint {y} (insert t S) z = cond (M.doJoint {t} z) {y} S z := by
  have h := dc.rule2 G hG M ∅ {y} {t} S z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hyt)
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht) (by simpa)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using h

private theorem remove_do (dc : DoCalculus ι V) (hG : Acyclic G)
    {t v : ι} (hvt : v ≠ t) (hn : t ∉ ancestors G {v}) (z : ∀ k, V k) :
    cond (M.doJoint {t} z) {v} ∅ z = cond M.joint {v} ∅ z := by
  have h := dc.rule3 G hG M ∅ {v} {t} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hvt)
    (by simp) (by simp) (by simpa using nonancestor_sep hn)
  simpa only [M.doJoint_empty, empty_union] using h

-- Rewrite the two ways of summing assignments in the ratio as sums over values.
private theorem sum_single (i : ι) (z : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ w ∈ off {i} z, f w = ∑ u : V i, f (update z i u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty i) z f

private theorem sum_pair {y b : ι} (hyb : y ≠ b) (z : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ w ∈ off {y,b} z, f w = ∑ v : V y, ∑ u : V b, f (update (update z y v) b u) := by
  rw [pair_comm, sum_off_insert (show b ∉ ({y} : Finset ι) by simp [hyb.symm]), sum_single]

private noncomputable def weight (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  cond M.joint {b} ∅ z * (cond M.joint {t} {y,a,b} z * cond M.joint {y} {a} z)

private noncomputable def numerator (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  ∑ u : V b, weight M t y a b (update z b u)

private noncomputable def ratio (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  numerator M t y a b z / ∑ v : V y, numerator M t y a b (update z y v)

private theorem shape_eval (r : Fin 4 → ι) (hyb : r 1 ≠ r 3) (x : ∀ j, V j) :
    (F.map r).eval M.joint x =
      ∑ u : V (r 2), cond M.joint {r 2} ∅ (update x (r 2) u) *
        ratio M (r 0) (r 1) (r 2) (r 3) (update x (r 2) u) := by
  simp only [F, Formula.map, image_empty, image_insert, image_singleton,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_div, Formula.eval_prob]
  change (∑ z ∈ off {r 2} x, cond M.joint {r 2} ∅ z *
    ((∑ w ∈ off {r 3} z, weight M (r 0) (r 1) (r 2) (r 3) w) /
     (∑ w ∈ off {r 1, r 3} z, weight M (r 0) (r 1) (r 2) (r 3) w))) = _
  simp only [sum_single, sum_pair hyb, ratio, numerator]

-- The same positive factor for every outcome cancels on normalizing.
private theorem normalize {t y a b : ι} {S : Finset ι} (hy : y ∉ S)
    (z : ∀ j, V j) {c : ℝ} (hc : 0 < c)
    (h : ∀ v : V y, numerator M t y a b (update z y v) =
      c * cond M.joint {y} S (update z y v)) :
    ratio M t y a b z = cond M.joint {y} S z := by
  have hz := h (z y)
  rw [Function.update_eq_self] at hz
  unfold ratio
  simp only [hz, h, ← Finset.mul_sum, sum_cond_one M.joint hy z (joint_marg_pos M S z),
    mul_one, mul_div_cancel_left₀ _ hc.ne']

variable {t y a b : ι}

-- With T independent of Y given A,B the factor is ∑ b, P(b) P(t | a,b).
private theorem ratio_no_y (dc : DoCalculus ι V) (hG : Acyclic G)
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {y} {a,b}) (z : ∀ j, V j) :
    ratio M t y a b z = cond M.joint {y} {a} z := by
  have dropY := obs_drop M dc hG hty (by simp [hta, htb]) (by simp [hya, hyb]) hs
  let k := fun u : V b => cond M.joint {b} ∅ (update z b u) *
    cond M.joint {t} {a,b} (update z b u)
  have pos : 0 < ∑ u, k u :=
    sum_pos (fun u _ => mul_pos (joint_cond_pos M _ _ _) (joint_cond_pos M _ _ _))
      ⟨z b, mem_univ _⟩
  apply normalize M (by simp [hya]) z pos
  intro v
  unfold numerator
  rw [Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  unfold weight k
  rw [dropY, cond_update M (i := y) (S := {a}) (by simp [hyb.symm, hab.symm])
    (update z y v) u, Function.update_comm hyb,
    cond_update M (i := b) (S := ∅) (by simp [hyb]) (update z b u) v,
    cond_update M (i := t) (S := {a,b}) (by simp [hty.symm, hya, hyb]) (update z b u) v,
    mul_assoc]

-- With T independent of B given A,Y the sum over B drops out, and
-- the two chain rule factorizations give the common factor P(t | a).
private theorem ratio_no_b (dc : DoCalculus ι V) (hG : Acyclic G)
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {b} {a,y}) (z : ∀ j, V j) :
    ratio M t y a b z = cond M.joint {y} {t,a} z := by
  rw [pair_comm a y] at hs
  have dropB := obs_drop M dc hG htb (by simp [hty, hta]) (by simp [hyb.symm, hab.symm]) hs
  have reorder : ({y,a,b} : Finset ι) = {b,y,a} := by
    rw [pair_comm a b, insert_comm]
  have factor (w : ∀ j, V j) : numerator M t y a b w =
      cond M.joint {t} {a} w * cond M.joint {y} {t,a} w := by
    have one := sum_cond_one M.joint (notMem_empty b) w (joint_marg_pos M ∅ w)
    have eq (u : V b) : weight M t y a b (update w b u) =
        cond M.joint {b} ∅ (update w b u) *
          (cond M.joint {t} {y,a} w * cond M.joint {y} {a} w) := by
      unfold weight
      rw [reorder, dropB,
        cond_update M (i := t) (S := {y,a}) (by simp [htb.symm, hyb.symm, hab.symm]) w u,
        cond_update M (i := y) (S := {a}) (by simp [hyb.symm, hab.symm]) w u]
    simp only [numerator, eq, ← Finset.sum_mul, one, one_mul]
    rw [mul_comm, cond_mul_cond M.joint y t {a} w (joint_marg_pos M _ _).ne',
      cond_mul_cond M.joint t y {a} w (joint_marg_pos M _ _).ne', insert_comm]
  apply normalize M (by simp [hty.symm, hya]) z (joint_cond_pos M t {a} z)
  intro v
  rw [factor, cond_update M (i := t) (S := {a}) (by simp [hty.symm, hya]) z v]

-- Total probability under the intervention, followed by rules 3 and 2.
private theorem adjustment (dc : DoCalculus ι V) (hG : Acyclic G)
    (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hn : t ∉ ancestors G {a}) (hs : DSep (under G {t}) {t} {y} {a})
    (x : ∀ j, V j) :
    (∑ u : V a, cond M.joint {a} ∅ (update x a u) *
      cond M.joint {y} {t,a} (update x a u)) = cond (M.doJoint {t} x) {y} ∅ x := by
  have fixed (u : V a) : M.doJoint {t} (update x a u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton] at hi
    subst i
    exact Function.update_of_ne hta _ _
  have total := cond_total (M.doJoint {t} x) (notMem_empty a) hya x fun u => by
    rw [← fixed u]
    exact M.marg_doJoint_pos _ _ _
  rw [total]
  simp only [LawfulSingleton.insert_empty_eq]
  refine sum_congr rfl fun u _ => ?_
  rw [← fixed u, remove_do M dc hG hta.symm hn,
    exchange M dc hG hty.symm (by simp [hya]) (by simp [hta]) hs.symm]

-- If A can be dropped given T, averaging over A leaves P(y | t).
private theorem adjustment_constant (dc : DoCalculus ι V) (hG : Acyclic G)
    (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hs : DSep (under G {t}) {t} {y} ∅) (hu : DSep G {y} {a} {t})
    (x : ∀ j, V j) :
    (∑ u : V a, cond M.joint {a} ∅ (update x a u) *
      cond M.joint {y} {t,a} (update x a u)) = cond (M.doJoint {t} x) {y} ∅ x := by
  have same (u : V a) : cond M.joint {y} {t,a} (update x a u) = cond M.joint {y} {t} x := by
    rw [pair_comm, obs_drop M dc hG hya (by simp [hty.symm]) (by simp [hta.symm]) hu,
      cond_update M (by simp [hya.symm, hta.symm])]
  simp only [same, ← Finset.sum_mul,
    sum_cond_one M.joint (notMem_empty a) x (joint_marg_pos M ∅ x), one_mul]
  exact exchange M dc hG hty.symm (notMem_empty _) (notMem_empty _) hs.symm x

end Probability

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  specialize dc n card
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have h01 : r 0 ≠ r 1 := hr.ne (by decide)
  have h02 : r 0 ≠ r 2 := hr.ne (by decide)
  have h03 : r 0 ≠ r 3 := hr.ne (by decide)
  have h12 : r 1 ≠ r 2 := hr.ne (by decide)
  have h13 : r 1 ≠ r 3 := hr.ne (by decide)
  have h23 : r 2 ≠ r 3 := hr.ne (by decide)
  rw [shape_eval M r h13 x, M.effect_eq_cond hG]
  rcases hc with ⟨hn, hs⟩ | ⟨hs, rest⟩
  · simp only [ratio_no_y M dc hG h01 h02 h03 h12 h13 h23 hs,
      remove_do M dc hG h01.symm hn]
    exact (cond_total M.joint (notMem_empty (r 2)) h12 x
      (fun _ => joint_marg_pos M _ _)).symm
  · simp only [ratio_no_b M dc hG h01 h02 h03 h12 h13 h23 hs]
    rcases rest with ⟨hn, he⟩ | ⟨he, hu⟩
    · exact adjustment M dc hG h01 h02 h12 hn he x
    · exact adjustment_constant M dc hG h01 h02 h12 he hu x

end IdTheory.Discovered.Shape60

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape60.F IdTheory.Discovered.Shape60.C :=
  IdTheory.Discovered.Shape60.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape60.F IdTheory.Discovered.Shape60.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape60.sufficient

#print axioms IdTheory.Discovered.Shape60.sufficient
