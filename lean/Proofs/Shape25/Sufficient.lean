import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape25

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {Y} | {T} in G) ∨ ({B} ⊥ {T} | {A} in G))) ∨ (({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G))) ∨ (({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]) ∧ ({B} ⊥ {T} | {} in G[bar T,A]) ∧ ({T} ⊥ {A} | {} in G[bar A]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [1] [0]) (.dsep ⟨[], []⟩ [3] [0] [2]))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [3] [0]) (.and (.dsep ⟨[0, 2], []⟩ [3] [0] []) (.dsep ⟨[2], []⟩ [0] [2] [])))))))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Deleting edges and conditioning on additional roots preserves separation.
-- The roots can enlarge the ancestral set only by themselves.
private theorem sepDir_roots {G H : Graph ι} {X Y Z R : Finset ι}
    (sub : H.Sub G) (roots : ∀ i ∈ R, H i = ∅) (h : DSepDir G X Y Z) :
    DSepDir H X Y (Z ∪ R) := by
  let S := X ∪ Y ∪ Z
  let U := X ∪ Y ∪ (Z ∪ R)
  have anc : ∀ n : ℕ, ∀ i ∈ (addParents H)^[n] U, i ∉ R →
      i ∈ (addParents G)^[n] S := by
    intro n
    induction n with
    | zero =>
      intro i hi hr
      simpa [U, S, hr] using hi
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi hr
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (ih i hi hr)
      obtain ⟨j, hj, hij⟩ := (mem_filter.mp hi).2
      have hjr : j ∉ R := by
        intro hjr
        rw [roots j hjr] at hij
        exact notMem_empty _ hij
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
        j, ih j hj hjr, sub j hij⟩)
  let A := ancestors G S
  let D := ancestors H U
  have adj : ∀ i j, i ∉ R → j ∉ R → moralAdj H D i j → moralAdj G A i j := by
    rintro i j hi hj ⟨hiD, hjD, e⟩
    refine ⟨anc _ i hiD hi, anc _ j hjD hj, ?_⟩
    rcases e with e | e | ⟨c, hc, hic, hjc⟩
    · exact Or.inl (sub i e)
    · exact Or.inr (Or.inl (sub j e))
    · have hcr : c ∉ R := by
        intro hcr
        rw [roots c hcr] at hic
        exact notMem_empty _ hic
      exact Or.inr (Or.inr ⟨c, anc _ c hc hcr, sub c hic, sub c hjc⟩)
  have reach : ∀ n : ℕ, ∀ i ∈ (addNeighbours H D (Z ∪ R))^[n] (X \ (Z ∪ R)),
      i ∉ R ∧ i ∈ (addNeighbours G A Z)^[n] (X \ Z) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain ⟨hx, hz⟩ := mem_sdiff.mp hi
      exact ⟨fun e => hz (mem_union_right _ e),
        mem_sdiff.mpr ⟨hx, fun e => hz (mem_union_left _ e)⟩⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact ⟨(ih i hi).1, mem_union_left _ (ih i hi).2⟩
      obtain ⟨hz, j, hj, e⟩ := (mem_filter.mp hi).2
      have hr : i ∉ R := fun e => hz (mem_union_right _ e)
      exact ⟨hr, mem_union_right _ (mem_filter.mpr ⟨mem_univ _,
        fun e => hz (mem_union_left _ e), j, (ih j hj).2, adj j i (ih j hj).1 hr e⟩)⟩
  apply Finset.disjoint_left.mpr
  intro i hi hy
  obtain ⟨hy, hz⟩ := mem_sdiff.mp hy
  exact Finset.disjoint_left.mp h (reach (Fintype.card ι) i hi).2
    (mem_sdiff.mpr ⟨hy, fun e => hz (mem_union_left _ e)⟩)

private theorem sep_roots {G H : Graph ι} {X Y Z R : Finset ι}
    (sub : H.Sub G) (roots : ∀ i ∈ R, H i = ∅) (h : DSep G X Y Z) :
    DSep H X Y (Z ∪ R) :=
  ⟨sepDir_roots sub roots h.1, sepDir_roots sub roots h.2⟩

private theorem sep_cut {G : Graph ι} {a b t : ι}
    (h : DSep (under G {a}) {a} {b} {t}) :
    DSep (under (bar G {t}) {a}) {b} {a} {t} := by
  have sub : (under (bar G {t}) {a}).Sub (under G {a}) := by
    intro i
    by_cases e : i = t <;> simp [under, bar, e]
  simpa using sep_roots (R := ∅) sub (by simp) h.symm

private theorem sep_condition {G : Graph ι} {a b t : ι}
    (h : DSep (bar G {t, a}) {b} {t} ∅) :
    DSep (bar (bar G {a}) {t}) {b} {t} {a} := by
  have eq : bar (bar G {a}) {t} = bar G {t, a} := by
    funext i
    by_cases e : i = t <;> simp [bar, e]
  rw [eq]
  have sub : (bar G {t, a}).Sub (bar G {t, a}) := fun _ => Subset.rfl
  simpa using sep_roots (R := {a}) sub (by simp [bar]) h

open Function (update)
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

-- Read both the intervention X and the conditional from the current assignment.
private noncomputable def p (M : Model G V) (X : Finset ι) (v : ι)
    (D : Finset ι) (x : ∀ i, V i) : ℝ :=
  cond (M.doJoint X x) {v} D x

section Probability
variable (M : Model G V)

private theorem skip {v w : ι} {D : Finset ι} (hv : w ≠ v) (hD : w ∉ D)
    (x : ∀ i, V i) (u : V w) :
    p M ∅ v D (update x w u) = p M ∅ v D x := by
  simp only [p, M.doJoint_empty]
  apply cond_congr
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  simp [hv, hD] at hi

private theorem total {v w : ι} {X D : Finset ι}
    (hvw : v ≠ w) (hwX : w ∉ X) (hwD : w ∉ D) (x : ∀ i, V i) :
    p M X v D x = ∑ u : V w, p M X w D (update x w u) *
      p M X v (insert w D) (update x w u) := by
  have hu : ∀ u : V w, M.doJoint X (update x w u) = M.doJoint X x := fun u =>
    M.doJoint_congr X fun i hi => Function.update_of_ne (by rintro rfl; exact hwX hi) _ _
  simp only [p, hu]
  apply cond_total _ hwD hvw
  intro u
  rw [← hu u]
  exact M.marg_doJoint_pos _ _ _

private theorem norm {v : ι} {D : Finset ι} (h : v ∉ D) (x : ∀ i, V i) :
    ∑ u : V v, p M ∅ v D (update x v u) = 1 := by
  simp only [p, M.doJoint_empty]
  apply sum_cond_one _ h
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

-- Average a function over a single rebound variable w with law P(w | D).
private noncomputable def avg (w : ι) (D : Finset ι) (f : (∀ i, V i) → ℝ)
    (x : ∀ i, V i) : ℝ :=
  ∑ u : V w, p M ∅ w D (update x w u) * f (update x w u)

private theorem avg_total {v w : ι} {D : Finset ι} (hv : v ≠ w) (hd : w ∉ D)
    (x : ∀ i, V i) :
    avg M w D (p M ∅ v (insert w D)) x = p M ∅ v D x :=
  (total M hv (notMem_empty _) hd x).symm

private theorem avg_fixed {w : ι} {D : Finset ι} {f : (∀ i, V i) → ℝ}
    (hd : w ∉ D) (x : ∀ i, V i) {c : ℝ}
    (h : ∀ u : V w, f (update x w u) = c) : avg M w D f x = c := by
  simp only [avg, h, ← Finset.sum_mul, norm M hd, one_mul]

private theorem avg_norm {w b : ι} {D : Finset ι} {f : (∀ i, V i) → ℝ}
    (hb : b ≠ w) (hD : b ∉ D) (hw : w ∉ D)
    (h : ∀ z, ∑ u : V b, f (update z b u) = 1) (x : ∀ i, V i) :
    ∑ u : V b, avg M w D f (update x b u) = 1 := by
  unfold avg
  rw [Finset.sum_comm]
  simp only [Function.update_comm hb, skip M hb hD, ← Finset.mul_sum, h, mul_one, norm M hw]

private theorem avg_swap {a t : ι} (hat : a ≠ t) (f : (∀ i, V i) → ℝ)
    (x : ∀ i, V i) :
    avg M a ∅ (avg M t ∅ f) x = avg M t ∅ (avg M a ∅ f) x := by
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [Function.update_comm hat, skip M hat (notMem_empty _),
    Function.update_comm hat.symm, skip M hat.symm (notMem_empty _),
    Function.update_comm hat, mul_left_comm]

end Probability

section Rules
variable (dc : DoCalculus ι V) (ac : Acyclic G) (M : Model G V)
include dc ac

private theorem drop_obs {v w : ι} {D : Finset ι} (hv : v ≠ w)
    (hD : v ∉ D) (hw : w ∉ D) (sep : DSep G {v} {w} D) (x : ∀ i, V i) :
    p M ∅ v (insert w D) x = p M ∅ v D x := by
  simpa only [p, singleton_union] using
    dc.rule1 G ac M ∅ {v} {w} D x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hv)
      (disjoint_singleton_left.mpr hD) (disjoint_singleton_left.mpr hw)
      (by simpa using sep)

private theorem exchange {v w : ι} {D : Finset ι} (hv : v ≠ w)
    (hD : v ∉ D) (hw : w ∉ D) (sep : DSep (under G {w}) {v} {w} D)
    (x : ∀ i, V i) :
    p M {w} v D x = p M ∅ v (insert w D) x := by
  symm
  simpa only [p, empty_union, singleton_union] using
    dc.rule2 G ac M ∅ {v} {w} D x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hv)
      (disjoint_singleton_left.mpr hD) (disjoint_singleton_left.mpr hw)
      (by simpa using sep)

private theorem drop_do {v w : ι} (hv : v ≠ w)
    (sep : DSep (bar G {w}) {v} {w} ∅) (x : ∀ i, V i) :
    p M {w} v ∅ x = p M ∅ v ∅ x := by
  simpa only [p, empty_union] using
    dc.rule3 G ac M ∅ {v} {w} ∅ x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hv)
      (by simp) (by simp) (by simpa using sep)

-- Exchange observation of A for intervention and then delete intervention on T.
private theorem through_a {a b t : ι} (hat : a ≠ t) (hbt : b ≠ t) (hba : b ≠ a)
    (hab : DSep (under G {a}) {a} {b} {t})
    (hbt' : DSep (bar G {t, a}) {b} {t} ∅) (x : ∀ i, V i) :
    p M {t} b {a} x = p M {a} b ∅ x := by
  have h₂ := dc.rule2 G ac M {t} {b} {a} ∅ x x (fun _ _ => rfl)
    (disjoint_singleton.mpr hbt.symm) (disjoint_singleton.mpr hat.symm) (by simp)
    (disjoint_singleton.mpr hba) (by simp) (by simp) (by simpa using sep_cut hab)
  have h₃ := dc.rule3 G ac M {a} {b} {t} ∅ x x (fun _ _ => rfl)
    (disjoint_singleton.mpr hba.symm) (disjoint_singleton.mpr hat) (by simp)
    (disjoint_singleton.mpr hbt) (by simp) (by simp) (by simpa using sep_condition hbt')
  rw [union_empty, union_comm] at h₂
  exact h₂.trans h₃

end Rules

-- K averages over the copy of T. W averages K over A given the original T.
private noncomputable def kernel (M : Model G V) (t a b : ι) :=
  avg M t ∅ (p M ∅ b {t, a})

private noncomputable def weight (M : Model G V) (t a b : ι) :=
  avg M a {t} (kernel M t a b)

section Regroup
variable (M : Model G V)

private theorem single_sum (v : ι) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {v} x, f z = ∑ u : V v, f (update x v u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty v) x f

private theorem regroup {t y a b : ι} (hat : a ≠ t) (hay : a ≠ y) (hab : a ≠ b)
    (x : ∀ i, V i) :
    (∑ z ∈ off {a, b} x, p M ∅ a {t} z * (p M ∅ y {t, b} z *
      ∑ q ∈ off {t} z, p M ∅ b {t, a} q * p M ∅ t ∅ q)) =
    ∑ u : V b, weight M t a b (update x b u) * p M ∅ y {t, b} (update x b u) := by
  have hK : ∀ z, (∑ q ∈ off {t} z, p M ∅ b {t, a} q * p M ∅ t ∅ q) =
      kernel M t a b z := by
    intro z
    rw [single_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hy := skip M hay (D := {t, b}) (by simp [hat, hab])
  rw [sum_off_insert (o := a) (S := {b}) (by simp [hab]), single_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold weight avg
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [hK, hy, mul_comm (p M ∅ y _ _), mul_assoc]

private theorem weight_norm {t a b : ι} (hat : a ≠ t) (hbt : b ≠ t) (hba : b ≠ a)
    (x : ∀ i, V i) : ∑ u : V b, weight M t a b (update x b u) = 1 := by
  apply avg_norm M hba (by simp [hbt]) (by simp [hat])
  intro z
  apply avg_norm M hbt (by simp) (by simp)
  exact norm M (by simp [hbt, hba])

end Regroup

section Weights
variable (dc : DoCalculus ι V) (ac : Acyclic G) (M : Model G V)
variable {t a b : ι} (hat : a ≠ t) (hbt : b ≠ t) (hba : b ≠ a)
include dc ac hat hbt hba

-- If B is independent of T given A, the copy of T can be replaced by t.
private theorem weight_cond (sep : DSep G {b} {t} {a}) (x : ∀ i, V i) :
    weight M t a b x = p M ∅ b {t} x := by
  have hd := drop_obs dc ac M hbt (by simp [hba]) (by simp [hat.symm]) sep
  have hk : kernel M t a b = p M ∅ b {a, t} := by
    funext z
    rw [pair_comm a t, hd]
    apply avg_fixed M (notMem_empty _)
    intro u
    rw [hd, skip M hbt.symm (by simp [hat.symm])]
  unfold weight
  rw [hk]
  exact avg_total M hba (by simp [hat]) x

-- Under either independence, averaging yields the marginal law of B.
private theorem weight_marg (sep : DSep G {a} {t} ∅ ∨ DSep G {a} {b} {t})
    (x : ∀ i, V i) : weight M t a b x = p M ∅ b ∅ x := by
  rcases sep with h | h
  · have hd : ∀ z, p M ∅ a {t} z = p M ∅ a ∅ z := by
      simpa only [LawfulSingleton.insert_empty_eq] using
        drop_obs dc ac M hat (by simp) (by simp) h
    have ha : ∀ f, avg M a {t} f = avg M a ∅ f := by
      intro f
      funext z
      simp only [avg, hd]
    have hb : avg M a {t} (p M ∅ b {a, t}) = p M ∅ b {t} :=
      funext (avg_total M hba (by simp [hat]))
    unfold weight kernel
    rw [ha, avg_swap M hat, ← ha, pair_comm t a, hb]
    simpa only [LawfulSingleton.insert_empty_eq] using avg_total M hbt (notMem_empty _) x
  · have hd : p M ∅ b {a, t} = p M ∅ b {t} :=
      funext (drop_obs dc ac M hba (by simp [hbt]) (by simp [hat]) h.symm)
    have hk : kernel M t a b = p M ∅ b ∅ := by
      unfold kernel
      rw [pair_comm t a, hd]
      simpa only [LawfulSingleton.insert_empty_eq] using funext (avg_total M hbt (notMem_empty _))
    unfold weight
    rw [hk]
    apply avg_fixed M (by simp [hat])
    exact skip M hba.symm (notMem_empty _) x

-- K is now the effect of A on B, which gives the desired law under do(t).
private theorem weight_do (hta : DSep (under G {t}) {t} {a} ∅)
    (hab : DSep (under G {a}) {a} {b} {t})
    (hbt' : DSep (bar G {t, a}) {b} {t} ∅)
    (hta' : DSep (bar G {a}) {t} {a} ∅) (x : ∀ i, V i) :
    weight M t a b x = p M {t} b ∅ x := by
  have hk : ∀ z, kernel M t a b z = p M {a} b ∅ z := by
    intro z
    rw [total M hbt (by simp [hat.symm]) (notMem_empty _) z]
    unfold kernel avg
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [LawfulSingleton.insert_empty_eq, drop_do dc ac M hat.symm hta',
      exchange dc ac M hba (by simp [hbt]) (by simp [hat]) hab.symm, pair_comm a t]
  rw [total M hba (by simp [hat]) (notMem_empty _) x]
  unfold weight avg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [exchange dc ac M hat (by simp) (by simp) hta.symm,
    LawfulSingleton.insert_empty_eq, LawfulSingleton.insert_empty_eq,
    through_a dc ac M hat hbt hba hab hbt', hk]

end Weights

section Identification
variable (dc : DoCalculus ι V) (ac : Acyclic G) (M : Model G V)
variable {t y a b : ι}
include dc ac

private theorem unadjusted (hyt : y ≠ t) (hyb : y ≠ b) (hat : a ≠ t)
    (hbt : b ≠ t) (hba : b ≠ a) (h : DSep (under G {t}) {t} {y} ∅)
    (alt : DSep G {b} {y} {t} ∨ DSep G {b} {t} {a}) (x : ∀ i, V i) :
    ∑ u : V b, weight M t a b (update x b u) * p M ∅ y {t, b} (update x b u) =
      p M {t} y ∅ x := by
  rw [exchange dc ac M hyt (by simp) (by simp) h.symm,
    LawfulSingleton.insert_empty_eq, pair_comm t b]
  rcases alt with hby | hbt'
  · have hd := drop_obs dc ac M hyb (by simp [hyt]) (by simp [hbt]) hby.symm
    have hu := skip M hyb.symm (D := {t}) (by simp [hbt])
    simp only [hd, hu, ← Finset.sum_mul, weight_norm M hat hbt hba, one_mul]
  · simp only [weight_cond dc ac M hat hbt hba hbt']
    exact (total M hyb (notMem_empty _) (by simp [hbt]) x).symm

private theorem adjusted (hyt : y ≠ t) (hyb : y ≠ b) (hbt : b ≠ t)
    (h : DSep (under G {t}) {t} {y} {b})
    (hw : ∀ z, weight M t a b z = p M {t} b ∅ z) (x : ∀ i, V i) :
    ∑ u : V b, weight M t a b (update x b u) * p M ∅ y {t, b} (update x b u) =
      p M {t} y ∅ x := by
  rw [total M hyb (by simp [hbt]) (notMem_empty _) x, LawfulSingleton.insert_empty_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [hw, exchange dc ac M hyt (by simp [hyb]) (by simp [hbt.symm]) h.symm]

end Identification

private theorem eval_sum_off (P : (∀ i, V i) → ℝ) (S : Finset ι) (f : Formula ι)
    (x : ∀ i, V i) :
    (Formula.sum S f).eval P x = ∑ z ∈ off S x, f.eval P z := rfl

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G ac r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hat : r 2 ≠ r 0 := hr.ne (by decide)
  have hbt : r 3 ≠ r 0 := hr.ne (by decide)
  have hay : r 2 ≠ r 1 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hba : r 3 ≠ r 2 := hr.ne (by decide)
  have rules := dc n card
  rw [M.effect_eq_cond ac]
  refine Eq.trans ?_ ((regroup M hat hay hba.symm x).trans ?_)
  · simp only [F, Formula.map, image_insert, image_singleton, image_empty,
      eval_sum_off, Formula.eval_mul, Formula.eval_prob, p, M.doJoint_empty]
  · rcases hc with ⟨h, alt⟩ | ⟨h, hsep, alt⟩ | ⟨h, hta, hab, hbt', hta'⟩
    · exact unadjusted rules ac M hyt hyb hat hbt hba h alt x
    · refine adjusted rules ac M hyt hyb hbt h (fun z => ?_) x
      exact (weight_marg rules ac M hat hbt hba alt z).trans
        (drop_do rules ac M hbt hsep.symm z).symm
    · exact adjusted rules ac M hyt hyb hbt h
        (weight_do rules ac M hat hbt hba hta hab hbt' hta') x

end IdTheory.Discovered.Shape25

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape25.F IdTheory.Discovered.Shape25.C :=
  IdTheory.Discovered.Shape25.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape25.F IdTheory.Discovered.Shape25.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape25.sufficient

#print axioms IdTheory.Discovered.Shape25.sufficient
