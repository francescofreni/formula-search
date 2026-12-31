import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape42

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ((({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ((({T} ⊥ {B} | {A} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B} in G))) ∨ (({Y} ⊥ {B} | {A, T} in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {} in G)))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.dsep ⟨[], [0]⟩ [0] [1] [3])) (.and (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3]))) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] []))))))
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

-- Observational conditionals and averaging over one coordinate.
private def p (v : ι) (D : Finset ι) : (∀ i, V i) → ℝ :=
  cond M.joint {v} D

private def avg (w : ι) (D : Finset ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ u : V w, p M w D (Function.update x w u) * f (Function.update x w u)

private theorem pos (D : Finset ι) (x : ∀ i, V i) : 0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos ∅ D x

private theorem p_update {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hw : w ∉ D)
    (x : ∀ i, V i) (u : V w) : p M v D (Function.update x w u) = p M v D x := by
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by rintro rfl; simp [hvw.symm, hw] at hi) _ _

private theorem avg_total {v w : ι} {D : Finset ι} (hw : w ∉ D) (hvw : v ≠ w) :
    avg M w D (p M v (insert w D)) = p M v D := by
  funext x
  exact (cond_total M.joint hw hvw x (fun _ => pos M _ _)).symm

private theorem avg_fixed {v w : ι} {D E : Finset ι} (hw : w ∉ D)
    (hvw : v ≠ w) (he : w ∉ E) :
    avg M w D (p M v E) = p M v E := by
  funext x
  unfold avg
  simp only [p_update M hvw he, ← Finset.sum_mul]
  rw [show (∑ u : V w, p M w D (Function.update x w u)) = 1 from
    sum_cond_one M.joint hw x (pos M D x), one_mul]

private theorem avg_weight {w : ι} {D E : Finset ι} (h : p M w D = p M w E)
    (f : (∀ i, V i) → ℝ) : avg M w D f = avg M w E f := by
  funext x
  unfold avg
  rw [h]

private theorem sum_single (w : ι) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {w} x, f z = ∑ u : V w, f (Function.update x w u) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty w) x f

-- Separate the outer sum in the order B then A. The weight for B is
-- unchanged when the coordinate A is reassigned.
private theorem split_pair {a b : ι} (hab : a ≠ b) (D : Finset ι)
    (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    (∑ z ∈ off {a,b} x, p M a D z * (p M b ∅ z * f z)) =
      avg M b ∅ (avg M a D f) x := by
  rw [sum_off_insert (show a ∉ ({b} : Finset ι) by simp [hab]), sum_single]
  unfold avg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [p_update M hab.symm (notMem_empty a), mul_left_comm]

private theorem avg_swap {a b : ι} (hab : a ≠ b) (f : (∀ i, V i) → ℝ) :
    avg M b ∅ (avg M a {b} f) = avg M a ∅ (avg M b {a} f) := by
  funext x
  rw [← split_pair M hab, ← split_pair M hab.symm, Finset.pair_comm a b]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h : p M b ∅ z * p M a {b} z = p M a ∅ z * p M b {a} z := by
    unfold p
    have l := cond_mul_cond M.joint b a ∅ z (pos M _ _).ne'
    have r := cond_mul_cond M.joint a b ∅ z (pos M _ _).ne'
    rw [Finset.insert_comm a b] at l
    exact l.trans r.symm
  rw [mul_left_comm, ← mul_assoc, h, mul_assoc, mul_left_comm]

private theorem eval_off (S : Finset ι) (H : Formula ι) (x : ∀ i, V i) :
    (Formula.sum S H).eval M.joint x = ∑ z ∈ off S x, H.eval M.joint z := rfl

private theorem eval_shape (r : Fin 4 → ι) (hab : r 2 ≠ r 3) (x : ∀ i, V i) :
    (F.map r).eval M.joint x =
      avg M (r 3) ∅ (avg M (r 2) {r 0, r 3}
        (avg M (r 0) {r 2} (p M (r 1) {r 0, r 2, r 3}))) x := by
  rw [← split_pair M hab]
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    eval_off, Formula.eval_mul, Formula.eval_prob, sum_single, avg, p]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- The three do-calculus rules with no prior intervention.
private theorem observe {v w : ι} {D : Finset ι}
    (hs : DSep G {v} {w} D) (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D) :
    p M v (insert w D) = p M v D := by
  funext x
  have h := dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (by simpa using hs)
  simpa only [M.doJoint_empty, ← Finset.insert_eq, p] using h

private theorem exchange {t v : ι} {D : Finset ι}
    (hs : DSep (under G {t}) {t} {v} D) (htv : t ≠ v) (hv : v ∉ D) (ht : t ∉ D)
    (x : ∀ i, V i) :
    p M v (insert t D) x = cond (M.doJoint {t} x) {v} D x := by
  have h := dc.rule2 G hG M ∅ {v} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [htv.symm]) (by simp [hv]) (by simp [ht])
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, empty_union, ← Finset.insert_eq, p] using h

private theorem drop_do {t v : ι} (hs : DSep (bar G {t}) {t} {v} ∅)
    (htv : t ≠ v) (x : ∀ i, V i) :
    cond (M.doJoint {t} x) {v} ∅ x = p M v ∅ x := by
  have h := dc.rule3 G hG M ∅ {v} {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [htv.symm]) (by simp) (by simp)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, empty_union, p] using h

private theorem adjust {t y b : ι} (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hb : DSep (bar G {t}) {t} {b} ∅) (hy : DSep (under G {t}) {t} {y} {b}) :
    avg M b ∅ (p M y {t,b}) = M.effect t y := by
  funext x
  have same (u : V b) : M.doJoint {t} (Function.update x b u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    simp [Function.update_of_ne htb]
  have ht := cond_total (M.doJoint {t} x) (notMem_empty b) hyb x (fun u => by
    rw [← same u]
    exact M.marg_doJoint_pos _ _ _)
  rw [M.effect_eq_cond hG, ht]
  unfold avg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← drop_do M dc hG hb htb, exchange M dc hG hy hty (by simp [hyb]) (by simp [htb]),
    same u, LawfulSingleton.insert_empty_eq]

end

theorem sufficient : Formula.Sufficient F C := by
  intro allDC n G hG r hr hc card M x
  have dc := allDC n card
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  rw [eval_shape M r hab]
  generalize r 0 = t, r 1 = y, r 2 = a, r 3 = b at hc hty hta htb hya hyb hab ⊢
  have hatb : a ∉ ({t,b} : Finset (Fin n)) := by simp [hta.symm, hab]
  have htab : t ∉ ({a,b} : Finset (Fin n)) := by simp [hta, htb]
  have hba : b ∉ ({a} : Finset (Fin n)) := by simp [hab.symm]
  have hbt : b ∉ ({t} : Finset (Fin n)) := by simp [htb.symm]
  have hab' : a ∉ ({b} : Finset (Fin n)) := by simp [hab]
  have hta' : t ∉ ({a} : Finset (Fin n)) := by simp [hta]
  have htb' : t ∉ ({b} : Finset (Fin n)) := by simp [htb]
  have marginal (w : Fin n) (hyw : y ≠ w) : avg M w ∅ (p M y {w}) = p M y ∅ := by
    simpa only [LawfulSingleton.insert_empty_eq] using avg_total M (notMem_empty w) hyw
  have changeA (hs : DSep G {t} {a} {b}) :
      p M a {t,b} = p M a {b} :=
    observe M dc hG hs.symm hta.symm hab' htb'
  rcases hc with ⟨htyab, hcases⟩ | ⟨hbar, hcases⟩
  · -- The response conditional is constant in the treatment copy. After
    -- averaging we can reinstate the original treatment and sum over A.
    have hy := observe M dc hG htyab.symm hty.symm (by simp [hya, hyb]) htab
    rw [hy, avg_fixed M hta' hty.symm htab, ← hy, Finset.insert_comm t a,
      avg_total M hatb hya]
    rcases hcases with ⟨hb, hu⟩ | ⟨hb, hu⟩
    · rw [adjust M dc hG hty htb hyb hb hu]
    · have he := observe M dc hG hb hyb (by simp [hty.symm]) hbt
      rw [Finset.pair_comm t b, he, avg_fixed M (notMem_empty b) hyb hbt,
        M.effect_eq_cond hG]
      exact exchange M dc hG hu hty (notMem_empty y) (notMem_empty t) x
  · -- In the remaining cases the effect is the observational marginal.
    rw [M.effect_eq_cond hG, drop_do M dc hG hbar hty]
    rcases hcases with ⟨htba, hcases⟩ | ⟨hybat, hcases⟩
    · -- Correct the inner weight to P(t' | a,b), giving P(y | a,b).
      have ht := observe M dc hG htba htb hta' hba
      rw [Finset.pair_comm b a] at ht
      rw [avg_weight M ht.symm, avg_total M htab hty.symm]
      rcases hcases with ha | ha
      · rw [avg_weight M (changeA ha), avg_total M hab' hya, marginal b hyb]
      · rw [observe M dc hG ha hya (by simp [hyb]) hab',
          avg_fixed M hatb hya hab', marginal b hyb]
    · -- Dropping B from the response conditional gives P(y | a) after
      -- summing over the copy.
      rw [Finset.pair_comm a t] at hybat
      have hy := observe M dc hG hybat hyb (by simp [hty.symm, hya])
        (by simp [htb.symm, hab.symm])
      rw [Finset.insert_comm b t, Finset.pair_comm b a] at hy
      rw [hy, avg_total M hta' hty.symm]
      rcases hcases with ha | ha
      · rw [avg_weight M (changeA ha), avg_swap M hab, avg_fixed M hba hyb hba,
          marginal a hya]
      · have he := observe M dc hG ha hya (notMem_empty y) (notMem_empty a)
        rw [LawfulSingleton.insert_empty_eq] at he
        rw [he, avg_fixed M hatb hya (notMem_empty a),
          avg_fixed M (notMem_empty b) hyb (notMem_empty b)]

end IdTheory.Discovered.Shape42

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape42.F IdTheory.Discovered.Shape42.C :=
  IdTheory.Discovered.Shape42.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape42.F IdTheory.Discovered.Shape42.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape42.sufficient

#print axioms IdTheory.Discovered.Shape42.sufficient
