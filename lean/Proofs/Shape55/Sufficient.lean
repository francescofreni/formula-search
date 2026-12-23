import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape55

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (P(t | a, b, y) P(y | b)) / ((sum_{y} P(t | a, b, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ({B} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.dsep ⟨[], []⟩ [3] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))))
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Until parent closure stabilizes, every iteration adds at least one vertex.
private theorem parent_closed (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have grows (U : Finset ι) (h : f U ≠ U) : U.card < (f U).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun _ hi => mem_union_left _ hi, Ne.symm h⟩)
  have bound (n : ℕ) (h : f (f^[n] S) ≠ f^[n] S) : n < (f (f^[n] S)).card := by
    induction n with
    | zero => exact lt_of_le_of_lt (Nat.zero_le _) (grows _ h)
    | succ n ih =>
      rw [Function.iterate_succ_apply'] at h ⊢
      have prev : f (f^[n] S) ≠ f^[n] S := fun he => h (congrArg f he)
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih prev)) (grows _ h)
  by_contra h
  exact (not_lt_of_ge (card_le_univ _)) (bound (Fintype.card ι) h)

private theorem iterate_preserves {α : Type*} (f : α → α) (P : α → Prop)
    (step : ∀ u, P u → P (f u)) {s : α} (base : P s) (n : ℕ) : P (f^[n] s) := by
  induction n with
  | zero => exact base
  | succ n ih => rw [Function.iterate_succ_apply']; exact step _ ih

-- A predicate preserved along moral edges separates its two truth values.
private theorem sep_dir_of_invariant (H : Graph ι) (u v : ι) (P : ι → Prop)
    (hu : P u) (hv : ¬ P v)
    (hp : ∀ i j, moralAdj H (ancestors H ({u} ∪ {v})) i j → P i → P j) :
    DSepDir H {u} {v} ∅ := by
  simp only [DSepDir, union_empty, sdiff_empty, disjoint_singleton_right]
  let A := ancestors H ({u} ∪ {v})
  have step (R : Finset ι) (hR : ∀ i ∈ R, P i) :
      ∀ j ∈ addNeighbours H A ∅ R, P j := by
    intro j hj
    rcases mem_union.mp hj with hm | hm
    · exact hR j hm
    obtain ⟨i, hi, hij⟩ := (mem_filter.mp hm).2.2
    exact hp i j hij (hR i hi)
  intro h
  exact hv (iterate_preserves (addNeighbours H A ∅) (fun R => ∀ i ∈ R, P i)
    step (s := {u}) (by simpa using hu) (Fintype.card ι) v h)

-- In the ancestral moral graph after cutting incoming edges at t, t is isolated.
private theorem sep_bar {G : Graph ι} {t y : ι} (hty : t ≠ y)
    (hna : t ∉ ancestors G {y}) : DSep (bar G {t}) {t} {y} ∅ := by
  let H := bar G {t}
  let D := ancestors G {y}
  have hy : y ∈ D := by
    exact iterate_preserves (addParents G) (fun S => y ∈ S)
      (fun _ h => mem_union_left _ h) (s := {y}) (mem_singleton_self _) _
  have parent (i j : ι) (hi : i ∈ insert t D) (hji : j ∈ H i) :
      i ≠ t ∧ j ∈ D := by
    have hit : i ≠ t := by
      rintro rfl
      simp [H, bar] at hji
    have hj : j ∈ G i := by simpa [H, bar, hit] using hji
    refine ⟨hit, ?_⟩
    change j ∈ ancestors G {y}
    rw [← parent_closed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
      i, (mem_insert.mp hi).resolve_left hit, hj⟩)
  have sub : ancestors H ({t} ∪ {y}) ⊆ insert t D := by
    apply iterate_preserves (addParents H) (fun S => S ⊆ insert t D)
    · intro S hs j hj
      rcases mem_union.mp hj with hm | hm
      · exact hs hm
      obtain ⟨i, hi, hji⟩ := (mem_filter.mp hm).2
      exact mem_insert_of_mem (parent i j (hs hi) hji).2
    · simp [hy]
  have nt (i : ι) (hi : i ∈ D) : i ≠ t := fun e => hna (e ▸ hi)
  have edge (i j : ι) (h : moralAdj H (ancestors H ({t} ∪ {y})) i j) :
      i ≠ t ∧ j ≠ t := by
    obtain ⟨hi, hj, hji | hij | ⟨c, hc, hic, hjc⟩⟩ := h
    · obtain ⟨h1, h2⟩ := parent i j (sub hi) hji
      exact ⟨h1, nt _ h2⟩
    · obtain ⟨h1, h2⟩ := parent j i (sub hj) hij
      exact ⟨nt _ h2, h1⟩
    · exact ⟨nt _ (parent c i (sub hc) hic).2, nt _ (parent c j (sub hc) hjc).2⟩
  constructor
  · exact sep_dir_of_invariant H t y (· = t) rfl hty.symm
      (fun i j h e => ((edge i j h).1 e).elim)
  · apply sep_dir_of_invariant H y t (· ≠ t) hty.symm (fun h => h rfl)
    intro i j h _
    rw [union_comm] at h
    exact (edge i j h).2

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

private theorem obs_pos (D : Finset ι) (z : ∀ j, V j) : 0 < marg M.joint D z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos _ _ _

private theorem sum_one_role (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = ∑ u : V i, f (Function.update x i u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty i) x f

private theorem cond_unchanged {i v : ι} {D : Finset ι} (hi : i ≠ v) (hd : i ∉ D)
    (x : ∀ j, V j) (u : V i) :
    cond M.joint {v} D (Function.update x i u) = cond M.joint {v} D x := by
  apply cond_congr
  intro j hj
  have hji : j ≠ i := by
    rintro rfl
    simp [hi, hd] at hj
  exact Function.update_of_ne hji _ _

-- Normalize any numerator with a positive factor independent of the rebound y.
private theorem normalize {t y : ι} {K D : Finset ι} (hyt : y ≠ t)
    (hyK : y ∉ K) (hyD : y ∉ D) (q : (∀ j, V j) → ℝ)
    (hq : ∀ z, q z = cond M.joint {t} K z * cond M.joint {y} D z) (x : ∀ j, V j) :
    q x / (∑ z ∈ off {y} x, q z) = cond M.joint {y} D x := by
  have ht : 0 < cond M.joint {t} K x :=
    div_pos (obs_pos M _ _) (obs_pos M _ _)
  rw [sum_one_role]
  simp only [hq, cond_unchanged M hyt hyK, ← Finset.mul_sum,
    sum_cond_one M.joint hyD x (obs_pos M _ _), mul_one]
  exact mul_div_cancel_left₀ _ ht.ne'

private noncomputable def numerator (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  cond M.joint {t} {y, a, b} z * cond M.joint {y} {b} z

private noncomputable def value (t y a b : ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {a, b} x, cond M.joint {a} {t} z *
    (cond M.joint {b} ∅ z * (numerator M t y a b z /
      ∑ w ∈ off {y} z, numerator M t y a b w))

private noncomputable def average (y b : ι) (D : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ u : V b, cond M.joint {b} ∅ (Function.update x b u) *
    cond M.joint {y} D (Function.update x b u)

-- Once the ratio is a conditional that does not read a, sum out P(a | t).
private theorem reduce_value {t y a b : ι} {K D : Finset ι}
    (hyt : y ≠ t) (hat : a ≠ t) (hay : a ≠ y) (hab : a ≠ b)
    (hyK : y ∉ K) (hyD : y ∉ D) (haD : a ∉ D)
    (hq : ∀ z, numerator M t y a b z = cond M.joint {t} K z * cond M.joint {y} D z)
    (x : ∀ j, V j) : value M t y a b x = average M y b D x := by
  unfold value average
  rw [sum_off_insert (show a ∉ ({b} : Finset ι) by simp [hab]), sum_one_role]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hat' : a ∉ ({t} : Finset ι) := by simp [hat]
  simp only [normalize M hyt hyK hyD _ hq,
    cond_unchanged M hab (notMem_empty a), cond_unchanged M hay haD,
    ← Finset.sum_mul, sum_cond_one M.joint hat' _ (obs_pos M _ _), one_mul]

-- The three rules with no prior intervention.
private theorem drop_obs (dc : DoCalculus ι V) (hG : Acyclic G)
    {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (hs : DSep G {v} {w} D) (z : ∀ j, V j) :
    cond M.joint {v} (insert w D) z = cond M.joint {v} D z := by
  simpa only [M.doJoint_empty, singleton_union] using
    dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hvw)
      (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw)
      (by simpa using hs)

private theorem exchange (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} {D : Finset ι} (hty : t ≠ y) (ht : t ∉ D) (hy : y ∉ D)
    (hs : DSep (under G {t}) {t} {y} D) (z : ∀ j, V j) :
    cond (M.doJoint {t} z) {y} D z = cond M.joint {y} (insert t D) z := by
  simpa only [M.doJoint_empty, empty_union, singleton_union] using
    (dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hty.symm)
      (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
      (by simpa using hs.symm)).symm

private theorem drop_do (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} (hty : t ≠ y) (hna : t ∉ ancestors G {y}) (z : ∀ j, V j) :
    cond (M.doJoint {t} z) {y} ∅ z = cond M.joint {y} ∅ z := by
  simpa only [M.doJoint_empty, empty_union] using
    dc.rule3 G hG M ∅ {y} {t} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hty.symm)
      (by simp) (by simp) (by simpa using (sep_bar hty hna).symm)

-- After dropping a from P(t | y,a,b), use the chain rule in both orders.
private theorem bayes_numerator (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hay : a ≠ y) (hab : a ≠ b) (hs : DSep G {t} {a} {b, y}) (z : ∀ j, V j) :
    numerator M t y a b z = cond M.joint {t} {b} z * cond M.joint {y} {t,b} z := by
  rw [Finset.pair_comm b y] at hs
  rw [numerator, Finset.insert_comm y a,
    drop_obs M dc hG hta (by simp [hty, htb]) (by simp [hay, hab]) hs,
    mul_comm, cond_mul_cond M.joint y t {b} z (obs_pos M _ _).ne',
    cond_mul_cond M.joint t y {b} z (obs_pos M _ _).ne', Finset.insert_comm t y]

private theorem backdoor_average (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y b : ι} (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hna : t ∉ ancestors G {b}) (hs : DSep (under G {t}) {t} {y} {b})
    (x : ∀ j, V j) : average M y b {t,b} x = M.effect t y x := by
  have hu (u : V b) : M.doJoint {t} (Function.update x b u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi, Function.update_of_ne htb]
  have pos (u : V b) : 0 < marg (M.doJoint {t} x) (insert b ∅) (Function.update x b u) := by
    rw [← hu u]
    exact M.marg_doJoint_pos _ _ _
  rw [M.effect_eq_cond hG, cond_total _ (notMem_empty b) hyb x pos]
  unfold average
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← hu u, drop_do M dc hG htb hna, LawfulSingleton.insert_empty_eq,
    exchange M dc hG hty (by simp [htb]) (by simp [hyb]) hs]

private theorem unadjusted_average (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y b : ι} (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hi : DSep G {b} {y} {t}) (hs : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ j, V j) : average M y b {t,b} x = M.effect t y x := by
  have drop (z : ∀ j, V j) : cond M.joint {y} {t,b} z = cond M.joint {y} {t} z := by
    rw [Finset.pair_comm t b]
    exact drop_obs M dc hG hyb (by simp [hty.symm]) (by simp [htb.symm]) hi.symm z
  rw [M.effect_eq_cond hG, exchange M dc hG hty (notMem_empty _) (notMem_empty _) hs,
    LawfulSingleton.insert_empty_eq]
  simp only [average, drop, cond_unchanged M hyb.symm (show b ∉ ({t} : Finset ι)
      by simp [htb.symm]), ← Finset.sum_mul, sum_cond_one M.joint (notMem_empty b) x
      (obs_pos M _ _), one_mul]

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
  simp only [F, Formula.map, image_insert, image_singleton, image_empty]
  change value M (r 0) (r 1) (r 2) (r 3) x = M.effect (r 0) (r 1) x
  have shared (hs : DSep G {r 0} {r 2} {r 3, r 1}) :
      value M (r 0) (r 1) (r 2) (r 3) x = average M (r 1) (r 3) {r 0, r 3} x :=
    reduce_value M hty.symm hta.symm hya.symm hab (K := {r 3})
      (by simp [hyb]) (by simp [hty.symm, hyb]) (by simp [hta.symm, hab])
      (bayes_numerator M (dc n card) hG hty hta htb hya.symm hab hs) x
  rcases hc with ⟨hna, hs⟩ | ⟨ha, hna, hs⟩ | ⟨ha, hi, hs⟩
  · -- The normalized ratio is P(y | b) and the effect is P(y).
    rw [M.effect_eq_cond hG, drop_do M (dc n card) hG hty hna]
    trans average M (r 1) (r 3) {r 3} x
    · refine reduce_value M hty.symm hta.symm hya.symm hab (K := {r 2, r 3})
        (by simp [hya, hyb]) (by simp [hyb]) (by simp [hab]) ?_ x
      intro z
      rw [numerator, drop_obs M (dc n card) hG hty (by simp [hta, htb])
        (by simp [hya, hyb]) hs]
    · simpa only [average, LawfulSingleton.insert_empty_eq] using
        (cond_total M.joint (notMem_empty (r 3)) hyb x (fun _ => obs_pos M _ _)).symm
  · -- The normalized ratio is P(y | t,b), with back-door adjustment by b.
    exact (shared ha).trans (backdoor_average M (dc n card) hG hty htb hyb hna hs x)
  · -- Here P(y | t,b) reduces further to P(y | t).
    exact (shared ha).trans (unadjusted_average M (dc n card) hG hty htb hyb hi hs x)

end IdTheory.Discovered.Shape55

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape55.F IdTheory.Discovered.Shape55.C :=
  IdTheory.Discovered.Shape55.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape55.F IdTheory.Discovered.Shape55.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape55.sufficient

#print axioms IdTheory.Discovered.Shape55.sufficient
