import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape33

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, b) P(y | b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {Y} | {T} in G) ∨ ({A} ⊥ {T} | {B} in G))) ∨ (({T} ⊥ {B} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [1] [0]) (.dsep ⟨[], []⟩ [2] [0] [3]))) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))))
section Graph

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Each iteration before stabilization strictly increases the cardinality.
private theorem parents_fixed (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have grows (U : Finset ι) (h : f U ≠ U) : U.card < (f U).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, Ne.symm h⟩)
  have bound (k : ℕ) (h : f (f^[k] S) ≠ f^[k] S) : k < (f (f^[k] S)).card := by
    induction k with
    | zero => exact lt_of_le_of_lt (Nat.zero_le _) (grows _ h)
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at h ⊢
      have hp : f (f^[k] S) ≠ f^[k] S := by
        intro e
        exact h (congrArg f e)
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih hp)) (grows _ h)
  by_contra h
  exact (not_lt_of_ge (card_le_univ _)) (bound (Fintype.card ι) h)

-- In the ancestral moral graph after cutting edges into t, t is isolated.
private theorem sep_bar_of_nonancestor {G : Graph ι} {t b : ι}
    (htb : t ≠ b) (hn : t ∉ ancestors G {b}) :
    DSep (bar G {t}) {t} {b} ∅ := by
  let H := bar G {t}
  let A := ancestors H ({t} ∪ {b})
  have hb : b ∈ ancestors G {b} := by
    unfold ancestors
    generalize Fintype.card ι = k
    induction k with
    | zero => exact mem_singleton_self _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have hpa {i j : ι} (hi : i ∈ ancestors G {b}) (hj : j ∈ G i) :
      j ∈ ancestors G {b} := by
    rw [← parents_fixed G {b}]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  have ht : H t = ∅ := by simp [H, bar]
  have sub : A ⊆ insert t (ancestors G {b}) := by
    unfold A ancestors
    suffices ∀ k : ℕ, (addParents H)^[k] ({t} ∪ {b}) ⊆ insert t (ancestors G {b}) from
      this _
    intro k
    induction k with
    | zero => simp [hb]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h | h
      · exact ih h
      obtain ⟨_, i, hi, hp⟩ := mem_filter.mp h
      by_cases e : i = t
      · simp [e, ht] at hp
      · exact mem_insert_of_mem (hpa ((mem_insert.mp (ih hi)).resolve_left e)
          (by simpa [H, bar, e] using hp))
  have noChild (i : ι) (hi : i ∈ A) : t ∉ H i := by
    by_cases e : i = t
    · simp [e, ht]
    · intro hp
      exact hn (hpa ((mem_insert.mp (sub hi)).resolve_left e)
        (by simpa [H, bar, e] using hp))
  have iso {i j : ι} (adj : moralAdj H A i j) : i = t ↔ j = t := by
    obtain ⟨hi, hj, h | h | ⟨c, hc, hic, hjc⟩⟩ := adj
    · constructor
      · rintro rfl
        simp [ht] at h
      · rintro rfl
        exact (noChild i hi h).elim
    · constructor
      · rintro rfl
        exact (noChild j hj h).elim
      · rintro rfl
        simp [ht] at h
    · constructor
      · rintro rfl
        exact (noChild c hc hic).elim
      · rintro rfl
        exact (noChild c hc hjc).elim
  have reach (u : ι) (k : ℕ) : ∀ j ∈ (addNeighbours H A ∅)^[k] {u},
      j = t ↔ u = t := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h | h
      · exact ih j h
      obtain ⟨_, _, i, hi, adj⟩ := mem_filter.mp h
      exact (iso adj).symm.trans (ih i hi)
  unfold DSep DSepDir
  simp only [union_empty, sdiff_empty, union_comm ({b} : Finset ι) {t},
    disjoint_singleton_right]
  exact ⟨fun h => htb.symm ((reach t _ b h).mpr rfl),
    fun h => htb.symm ((reach b _ t h).mp rfl)⟩

end Graph

section Averages

variable {α : Type*} [Fintype α]

private noncomputable def average (w q : α → ℝ) : ℝ :=
  (∑ u, w u * q u) / ∑ u, w u

private theorem average_const {w q : α → ℝ} {c : ℝ} (u₀ : α)
    (hw : ∀ u, 0 < w u) (hq : ∀ u, q u = c) : average w q = c := by
  have h : 0 < ∑ u, w u := Finset.sum_pos (fun u _ => hw u) ⟨u₀, mem_univ _⟩
  simp only [average, hq, ← Finset.sum_mul, mul_div_cancel_left₀ _ h.ne']

private theorem average_scaled {w q : α → ℝ} (p : α → ℝ) (c : ℝ)
    (hp : ∑ u, p u = 1) (hc : 0 < c) (hw : ∀ u, w u = p u * c) :
    average w q = ∑ u, p u * q u := by
  unfold average
  simp only [hw, ← Finset.sum_mul, hp, one_mul]
  apply (div_eq_iff hc.ne').mpr
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

end Averages

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
open Function (update)

private theorem joint_marg_pos (S : Finset ι) (x : ∀ j, V j) :
    0 < marg M.joint S x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private theorem joint_cond_pos (S D : Finset ι) (x : ∀ j, V j) :
    0 < cond M.joint S D x :=
  div_pos (joint_marg_pos M _ _) (joint_marg_pos M _ _)

private theorem sum_off_one (v : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {v} x, f z = ∑ u : V v, f (update x v u) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty v) x f

private theorem cond_update {v : ι} {S D : Finset ι} (hv : v ∉ S ∪ D)
    (x : ∀ j, V j) (u : V v) :
    cond M.joint S D (update x v u) = cond M.joint S D x :=
  cond_congr _ _ _ fun i hi =>
    Function.update_of_ne (by rintro rfl; exact hv hi) _ _

private noncomputable def weight (t a b : ι) (x : ∀ j, V j) : ℝ :=
  cond M.joint {b} ∅ x * cond M.joint {t} {a, b} x

-- Summing over y removes the outcome conditional from the denominator.
private theorem denominator {t y a b : ι} (hyt : y ≠ t) (hya : y ≠ a) (hyb : y ≠ b)
    (x : ∀ j, V j) :
    (∑ z ∈ off {y, b} x, weight M t a b z * cond M.joint {y} {t, b} z) =
      ∑ z ∈ off {b} x, weight M t a b z := by
  rw [sum_off_insert (show y ∉ ({b} : Finset ι) by simp [hyb])]
  refine sum_congr rfl fun z _ => ?_
  have hw (u : V y) : weight M t a b (update z y u) = weight M t a b z := by
    unfold weight
    rw [cond_update M (S := {b}) (D := ∅) (v := y) (by simp [hyb]),
        cond_update M (S := {t}) (D := {a, b}) (v := y) (by simp [hyt, hya, hyb])]
  simp only [hw, ← Finset.mul_sum]
  rw [sum_cond_one _ (by simp [hyt, hyb]) z (joint_marg_pos M _ _), mul_one]

private theorem bayes (t b : ι) (z : ∀ j, V j) :
    cond M.joint {b} ∅ z * cond M.joint {t} {b} z =
      cond M.joint {b} {t} z * cond M.joint {t} ∅ z := by
  rw [mul_comm (cond M.joint {b} {t} z)]
  have h₁ := cond_mul_cond M.joint b t ∅ z (joint_marg_pos M _ _).ne'
  have h₂ := cond_mul_cond M.joint t b ∅ z (joint_marg_pos M _ _).ne'
  rw [Finset.insert_comm] at h₁
  exact h₁.trans h₂.symm

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem drop_given {v w d : ι} (hvw : v ≠ w) (hvd : v ≠ d) (hwd : w ≠ d)
    (hs : DSep G {v} {w} {d}) (x : ∀ j, V j) :
    cond M.joint {v} {w, d} x = cond M.joint {v} {d} x := by
  have h := dc.rule1 G hG M ∅ {v} {w} {d} x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hvd]) (by simp [hwd])
    (by simpa using hs)
  simpa only [M.doJoint_empty, ← Finset.insert_eq] using h

private theorem observe {t y : ι} {W : Finset ι} (hyt : y ≠ t)
    (hy : y ∉ W) (ht : t ∉ W) (hs : DSep (under G {t}) {t} {y} W)
    (x : ∀ j, V j) :
    cond M.joint {y} (insert t W) x = cond (M.doJoint {t} x) {y} W x := by
  have h := dc.rule2 G hG M ∅ {y} {t} W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hyt]) (by simp [hy]) (by simp [ht])
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, empty_union, ← Finset.insert_eq] using h

private theorem adjusted {t y b : ι} (hyt : y ≠ t) (htb : t ≠ b) (hyb : y ≠ b)
    (hn : t ∉ ancestors G {b}) (hs : DSep (under G {t}) {t} {y} {b})
    (x : ∀ j, V j) :
    (∑ u : V b, cond M.joint {b} ∅ (update x b u) *
        cond M.joint {y} {t, b} (update x b u)) = M.effect t y x := by
  have hb (z : ∀ j, V j) :
      cond (M.doJoint {t} z) {b} ∅ z = cond M.joint {b} ∅ z := by
    have h := dc.rule3 G hG M ∅ {b} {t} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [htb.symm]) (by simp) (by simp)
      (by simpa using (sep_bar_of_nonancestor htb hn).symm)
    simpa only [empty_union, M.doJoint_empty] using h
  have he (u : V b) : M.doJoint {t} x = M.doJoint {t} (update x b u) := by
    apply M.doJoint_congr
    simp [htb]
  rw [M.effect_eq_cond hG, cond_total _ (notMem_empty b) hyb x (fun u => by
    rw [he u]
    exact M.marg_doJoint_pos _ _ _)]
  refine sum_congr rfl fun u _ => ?_
  rw [he u, hb, observe M dc hG hyt (by simp [hyb]) (by simp [htb]) hs,
    LawfulSingleton.insert_empty_eq]

-- For each fixed assignment of a, the inner ratio already gives the effect.
private theorem ratio_effect {t y a b : ι} (hyt : y ≠ t) (hta : t ≠ a)
    (htb : t ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hc : (DSep (under G {t}) {t} {y} ∅ ∧
             (DSep G {b} {y} {t} ∨ DSep G {a} {t} {b})) ∨
          (DSep G {t} {b} {a} ∧ t ∉ ancestors G {b} ∧ DSep (under G {t}) {t} {y} {b}))
    (x : ∀ j, V j) :
    (∑ z ∈ off {b} x, weight M t a b z * cond M.joint {y} {t, b} z) /
    (∑ z ∈ off {y, b} x, weight M t a b z * cond M.joint {y} {t, b} z) =
      M.effect t y x := by
  rw [denominator M hyt hya hyb, sum_off_one, sum_off_one]
  let w := fun u : V b => weight M t a b (update x b u)
  let q := fun u : V b => cond M.joint {y} {t, b} (update x b u)
  change average w q = _
  rcases hc with ⟨hu, hr | hv⟩ | ⟨hw, hn, hj⟩
  · -- Given t, the outcome conditional is constant over b.
    rw [M.effect_eq_cond hG, ← observe M dc hG hyt (notMem_empty _) (notMem_empty _) hu,
      LawfulSingleton.insert_empty_eq]
    apply average_const (x b)
    · exact fun u => mul_pos (joint_cond_pos M _ _ _) (joint_cond_pos M _ _ _)
    intro u
    unfold q
    have h := drop_given M dc hG hyb hyt htb.symm hr.symm (update x b u)
    rw [show ({b, t} : Finset ι) = {t, b} from Finset.insert_comm b t ∅] at h
    exact h.trans (cond_update M (by simp [hyb.symm, htb.symm]) x u)
  · -- Bayes' rule makes the weights proportional to P(b | t).
    let p := fun u : V b => cond M.joint {b} {t} (update x b u)
    have hp : ∑ u, p u = 1 :=
      sum_cond_one _ (by simp [htb.symm]) x (joint_marg_pos M _ _)
    have h (u : V b) : w u = p u * cond M.joint {t} ∅ x := by
      unfold w weight p
      rw [drop_given M dc hG hta htb hab hv.symm, bayes,
        cond_update M (v := b) (S := {t}) (D := ∅) (by simp [htb.symm])]
    rw [average_scaled p _ hp (joint_cond_pos M _ _ _) h, M.effect_eq_cond hG,
      ← observe M dc hG hyt (notMem_empty _) (notMem_empty _) hu, LawfulSingleton.insert_empty_eq,
      cond_total _ (show b ∉ ({t} : Finset ι) by simp [htb.symm]) hyb x
        (fun _ => joint_marg_pos M _ _)]
    simp only [p, q, show ({b, t} : Finset ι) = {t, b} from Finset.insert_comm b t ∅]
  · -- Here the weights are proportional to P(b), giving adjustment by b.
    let p := fun u : V b => cond M.joint {b} ∅ (update x b u)
    have hp : ∑ u, p u = 1 := sum_cond_one _ (notMem_empty b) x (joint_marg_pos M _ _)
    have h (u : V b) : w u = p u * cond M.joint {t} {a} x := by
      unfold w weight p
      have hd := drop_given M dc hG htb hta hab.symm hw (update x b u)
      rw [show ({b, a} : Finset ι) = {a, b} from Finset.insert_comm b a ∅] at hd
      rw [hd, cond_update M (v := b) (S := {t}) (D := {a}) (by simp [htb.symm, hab.symm])]
    rw [average_scaled p _ hp (joint_cond_pos M _ _ _) h]
    exact adjusted M dc hG hyt htb hyb hn hj x

end Probability

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have hratio := ratio_effect M (dc n card) hG hyt hta htb hya hyb hab hc
  simp only [F, Formula.map, image_empty, image_insert, image_singleton,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, Formula.eval_div,
    ← off.eq_def, ← mul_assoc, ← weight.eq_def, hratio]
  rw [sum_off_one]
  have he (u : Fin (card (r 2))) :
      M.effect (r 0) (r 1) (Function.update x (r 2) u) = M.effect (r 0) (r 1) x := by
    unfold Model.effect
    rw [M.doJoint_congr {r 0} (x0 := Function.update x (r 2) u) (x0' := x) (by simp [hta])]
    exact marg_congr _ _ (by simp [hya])
  simp only [he, ← Finset.sum_mul]
  rw [sum_cond_one _ (notMem_empty _) x (joint_marg_pos M _ _), one_mul]

end IdTheory.Discovered.Shape33

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape33.F IdTheory.Discovered.Shape33.C :=
  IdTheory.Discovered.Shape33.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape33.F IdTheory.Discovered.Shape33.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape33.sufficient

#print axioms IdTheory.Discovered.Shape33.sufficient
