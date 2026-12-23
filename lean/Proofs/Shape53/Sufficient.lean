import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape53

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (P(t | a, b, y) P(y | b)) / ((sum_{y} P(t | a, b, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))))))

/-- The criterion: ((({A} ⊥ {T} | {B, Y} in G) ∧ ((({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [2] [0] [3, 1]) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

open Function

private theorem obs_pos (D : Finset ι) (z : ∀ i, V i) :
    0 < marg M.joint D z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos ∅ D z

private theorem fixed_cond {i v : ι} {D : Finset ι} (hi : i ∉ insert v D)
    (z : ∀ j, V j) (u : V i) :
    cond M.joint {v} D (update z i u) = cond M.joint {v} D z := by
  apply cond_congr
  intro j hj
  apply update_of_ne
  rintro rfl
  exact hi (by rwa [← Finset.insert_eq] at hj)

private theorem sum_one_role (v : ι) (z : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ w ∈ off {v} z, f w = ∑ u : V v, f (update z v u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty v) z f

-- A factor independent of the rebound outcome cancels on normalization.
private theorem normalize {t y : ι} {D E : Finset ι} (hyd : y ∉ insert t D)
    (hye : y ∉ E) (q : (∀ i, V i) → ℝ)
    (hq : ∀ z, q z = cond M.joint {t} D z * cond M.joint {y} E z)
    (z : ∀ i, V i) :
    q z / (∑ w ∈ off {y} z, q w) = cond M.joint {y} E z := by
  have ht : 0 < cond M.joint {t} D z :=
    div_pos (obs_pos M _ z) (obs_pos M D z)
  rw [sum_one_role]
  simp only [hq, fixed_cond M hyd, ← Finset.mul_sum,
    sum_cond_one M.joint hye z (obs_pos M E z), mul_one]
  exact mul_div_cancel_left₀ _ ht.ne'

private noncomputable def score (t y a b : ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint {t} {y, a, b} z * cond M.joint {y} {b} z

-- After normalization the outcome conditional no longer reads A.
private theorem reduce_sum {t y a b : ι} {D E : Finset ι}
    (ha : a ∉ ({t, b} : Finset ι)) (hae : a ∉ insert y E)
    (hyd : y ∉ insert t D) (hye : y ∉ E)
    (hq : ∀ z, score M t y a b z = cond M.joint {t} D z * cond M.joint {y} E z)
    (x : ∀ i, V i) :
    (∑ z ∈ off {a, b} x, cond M.joint {a} {t, b} z *
      (cond M.joint {b} ∅ z * (score M t y a b z /
        ∑ w ∈ off {y} z, score M t y a b w))) =
    ∑ u : V b, cond M.joint {b} ∅ (update x b u) *
      cond M.joint {y} E (update x b u) := by
  have hab : a ∉ ({b} : Finset ι) := fun h => ha (mem_insert_of_mem h)
  have hba : a ∉ insert b (∅ : Finset ι) := by simpa using hab
  rw [sum_off_insert hab, sum_one_role]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [normalize M hyd hye _ hq, fixed_cond M hba, fixed_cond M hae,
    ← Finset.sum_mul, sum_cond_one M.joint ha _ (obs_pos M _ _), one_mul]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem drop_obs {u v : ι} {D : Finset ι} (huv : u ≠ v)
    (hu : u ∉ D) (hv : v ∉ D) (hs : DSep G {u} {v} D) (z : ∀ i, V i) :
    cond M.joint {v} (insert u D) z = cond M.joint {v} D z := by
  have h := dc.rule1 G hG M ∅ {v} {u} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [huv.symm]) (by simp [hv])
    (by simp [hu]) (by simpa using hs.symm)
  simpa only [M.doJoint_empty, ← Finset.insert_eq] using h

private theorem exchange_do {t y : ι} {D : Finset ι} (hty : t ≠ y)
    (ht : t ∉ D) (hy : y ∉ D) (hs : DSep (under G {t}) {t} {y} D)
    (z : ∀ i, V i) :
    cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
  have h := dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp [hy])
    (by simp [ht]) (by simpa using hs.symm)
  simpa only [M.doJoint_empty, empty_union, ← Finset.insert_eq] using h

private theorem drop_do {t v : ι} (htv : t ≠ v) (hs : DSep (bar G {t}) {t} {v} ∅)
    (z : ∀ i, V i) :
    cond (M.doJoint {t} z) {v} ∅ z = cond M.joint {v} ∅ z := by
  have h := dc.rule3 G hG M ∅ {v} {t} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [htv.symm]) (by simp)
    (by simp) (by simpa using hs.symm)
  simpa only [M.doJoint_empty, empty_union] using h

-- Either set of adjustment conditions justifies the same sum over B.
private theorem adjust {t y b : ι} (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hc : (DSep (bar G {t}) {t} {b} ∅ ∧ DSep (under G {t}) {t} {y} {b}) ∨
          (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {b} {y} {t}))
    (x : ∀ i, V i) :
    (∑ u : V b, cond M.joint {b} ∅ (update x b u) *
      cond M.joint {y} {t, b} (update x b u)) = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  rcases hc with ⟨hb, hy⟩ | ⟨hy, hby⟩
  · have same : ∀ u : V b, M.doJoint {t} (update x b u) = M.doJoint {t} x := by
      intro u
      apply M.doJoint_congr
      intro i hi
      obtain rfl := mem_singleton.mp hi
      exact update_of_ne htb _ _
    rw [cond_total (M.doJoint {t} x) (notMem_empty b) hyb x (fun u => by
      rw [← same u]
      exact M.marg_doJoint_pos _ _ _)]
    refine sum_congr rfl fun u _ => ?_
    rw [← same u, drop_do M dc hG htb hb, LawfulSingleton.insert_empty_eq,
      exchange_do M dc hG hty (by simp [htb]) (by simp [hyb]) hy]
  · have h : ∀ z, cond M.joint {y} {t, b} z = cond M.joint {y} {t} z := by
      intro z
      rw [Finset.pair_comm t b]
      exact drop_obs M dc hG hyb.symm (by simp [htb.symm]) (by simp [hty.symm]) hby z
    have hb : b ∉ insert y ({t} : Finset ι) := by simp [hyb.symm, htb.symm]
    simp only [h, fixed_cond M hb, ← Finset.sum_mul,
      sum_cond_one M.joint (notMem_empty b) x (obs_pos M ∅ x), one_mul]
    simpa only [LawfulSingleton.insert_empty_eq] using
      exchange_do M dc hG hty (notMem_empty t) (notMem_empty y) hy x

-- Remove A, then use the chain rule in both orders given B.
private theorem score_bayes {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a)
    (htb : t ≠ b) (hya : y ≠ a) (hab : a ≠ b)
    (hs : DSep G {a} {t} {b, y}) (z : ∀ i, V i) :
    score M t y a b z = cond M.joint {t} {b} z * cond M.joint {y} {t, b} z := by
  rw [Finset.pair_comm b y] at hs
  unfold score
  rw [Finset.insert_comm y a,
    drop_obs M dc hG hta.symm (by simp [hya.symm, hab]) (by simp [hty, htb]) hs,
    mul_comm, cond_mul_cond M.joint y t {b} z (obs_pos M _ z).ne',
    cond_mul_cond M.joint t y {b} z (obs_pos M _ z).ne', Finset.insert_comm t y]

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
  have ha : r 2 ∉ ({r 0, r 3} : Finset (Fin n)) := by simp [hta.symm, hab]
  have d := dc n card
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_div, Formula.eval_prob]
  rcases hc with ⟨hs, hadj⟩ | ⟨hno, hs⟩
  · have hq := score_bayes M d hG hty hta htb hya hab hs
    exact (reduce_sum M ha (by simp [hya.symm, hta.symm, hab])
      (by simp [hty.symm, hyb]) (by simp [hty.symm, hyb]) hq x).trans
        (adjust M d hG hty htb hyb hadj x)
  · have hq : ∀ z, score M (r 0) (r 1) (r 2) (r 3) z =
        cond M.joint {r 0} {r 2, r 3} z * cond M.joint {r 1} {r 3} z := by
      intro z
      unfold score
      rw [drop_obs M d hG hty.symm (by simp [hya, hyb]) (by simp [hta, htb]) hs.symm]
    refine (reduce_sum M ha (by simp [hya.symm, hab])
      (by simp [hty.symm, hya, hyb]) (by simp [hyb]) hq x).trans ?_
    rw [M.effect_eq_cond hG, drop_do M d hG hty hno]
    simpa only [LawfulSingleton.insert_empty_eq] using
      (cond_total M.joint (notMem_empty (r 3)) hyb x (fun _ => obs_pos M _ _)).symm

end IdTheory.Discovered.Shape53

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape53.F IdTheory.Discovered.Shape53.C :=
  IdTheory.Discovered.Shape53.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape53.F IdTheory.Discovered.Shape53.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape53.sufficient

#print axioms IdTheory.Discovered.Shape53.sufficient
