import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape21

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2}))))))

/-- The criterion: (¬(T ∈ An(Y) in G[bar A]) ∧ (({A} ⊥ {Y} | {T} in G) ∨ (((({T} ⊥ {A} | {B} in G[under T]) ∧ ¬(T ∈ An(B) in G)) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G))) ∧ ((({A} ⊥ {Y} | {T} in G[under A]) ∧ ¬(A ∈ An(T) in G)) ∨ ({T} ⊥ {A} | {} in G) ∨ (¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G)))))). -/
def C : Crit 4 := (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [1] [0]) (.and (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.not (.anc ⟨[], []⟩ 0 3))) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.or (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.not (.anc ⟨[], []⟩ 2 0))) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], []⟩ [0] [1] [2])))))))
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {S X Y Z : Finset ι} {t y a : ι}

-- Both closures in the moralization test use at most one round per vertex.
private theorem stable (f : Finset ι → Finset ι) (inc : ∀ s, s ⊆ f s)
    (s : Finset ι) : f (f^[Fintype.card ι] s) ⊆ f^[Fintype.card ι] s := by
  have grow : ∀ n : ℕ, ¬ f (f^[n] s) ⊆ f^[n] s → n < (f (f^[n] s)).card := by
    intro n
    induction n with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _) (card_lt_card (ssubset_def.mpr ⟨inc _, h⟩))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have prev : ¬ f (f^[n] s) ⊆ f^[n] s := by
        intro h'
        have e := Subset.antisymm h' (inc _)
        apply h
        rw [e, e]
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih prev))
        (card_lt_card (ssubset_def.mpr ⟨inc _, h⟩))
  by_contra h
  exact (not_lt_of_ge (card_le_univ _)) (grow _ h)

omit [Fintype ι] [DecidableEq ι] in
private theorem seed (f : Finset ι → Finset ι) (inc : ∀ s, s ⊆ f s)
    (s : Finset ι) (n : ℕ) : s ⊆ f^[n] s := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (inc _)

private theorem ancBase (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  seed (addParents G) (fun _ => subset_union_left) S _

private theorem ancStep {i j : ι} (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S := by
  apply stable (addParents G) (fun _ => subset_union_left) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem ancInd (P : ι → Prop) (base : ∀ i ∈ S, P i)
    (step : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact ih j hj
    · obtain ⟨_, i, hi, e⟩ := mem_filter.mp hj
      exact step i (ih i hi) j e

private def reach (G : Graph ι) (A Z R : Finset ι) :=
  (addNeighbours G A Z)^[Fintype.card ι] R

private theorem reachBase (G : Graph ι) (A Z R : Finset ι) : R ⊆ reach G A Z R :=
  seed (addNeighbours G A Z) (fun _ => subset_union_left) R _

private theorem reachStep {A R : Finset ι} {i j : ι} (hi : i ∈ reach G A Z R)
    (hj : j ∉ Z) (adj : moralAdj G A i j) : j ∈ reach G A Z R := by
  apply stable (addNeighbours G A Z) (fun _ => subset_union_left) R
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, adj⟩)

private theorem reachInd {A R : Finset ι} (P : ι → Prop) (base : ∀ i ∈ R, P i)
    (step : ∀ i, P i → ∀ j ∉ Z, moralAdj G A i j → P j) :
    ∀ i ∈ reach G A Z R, P i := by
  unfold reach
  generalize Fintype.card ι = n
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact ih j hj
    · obtain ⟨_, hz, i, hi, e⟩ := mem_filter.mp hj
      exact step i (ih i hi) j hz e

private theorem dirSub (sub : H.Sub G) (d : DSepDir G X Y Z) : DSepDir H X Y Z := by
  have anc : ancestors H (X ∪ Y ∪ Z) ⊆ ancestors G (X ∪ Y ∪ Z) := by
    intro i hi
    exact ancInd (G := H) (fun j => j ∈ ancestors G (X ∪ Y ∪ Z))
      (fun _ h => ancBase G _ h) (fun k hk _ e => ancStep hk (sub k e)) i hi
  apply Finset.disjoint_of_subset_left _ d
  intro i hi
  refine reachInd (G := H) (A := ancestors H (X ∪ Y ∪ Z)) (Z := Z) (R := X \ Z)
    (fun j => j ∈ reach G (ancestors G (X ∪ Y ∪ Z)) Z (X \ Z))
    (fun _ h => reachBase _ _ _ _ h) ?_ i hi
  rintro k hk j hj ⟨ha, hb, h⟩
  refine reachStep hk hj ⟨anc ha, anc hb, ?_⟩
  rcases h with e | e | ⟨c, hc, e, f⟩
  · exact Or.inl (sub k e)
  · exact Or.inr (Or.inl (sub j e))
  · exact Or.inr (Or.inr ⟨c, anc hc, sub c e, sub c f⟩)

private theorem sepSub (sub : H.Sub G) (d : DSep G X Y Z) : DSep H X Y Z :=
  ⟨dirSub sub d.1, dirSub sub d.2⟩

omit [Fintype ι] in
private theorem barSub (G : Graph ι) (Z : Finset ι) : (bar G Z).Sub G := by
  intro i
  by_cases h : i ∈ Z <;> simp [bar, h]

-- A directed path to y that survives cutting edges into Z would
-- give a walk from y in the moral graph, avoiding Z.
private theorem sep_nonanc (ht : t ∉ Z) (hy : y ∉ Z) (d : DSep G {t} {y} Z) :
    t ∉ ancestors (bar G Z) {y} := by
  let A := ancestors G ({y} ∪ {t} ∪ Z)
  let R := reach G A Z ({y} \ Z)
  have h : ∀ i ∈ ancestors (bar G Z) {y}, i ∈ A ∧ (i ∉ Z → i ∈ R) := by
    apply ancInd
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ancBase G _ (by simp), fun _ =>
        reachBase G A Z _ (mem_sdiff.mpr ⟨hi, hy⟩)⟩
    · rintro i ⟨hi, hr⟩ j hj
      have hz : i ∉ Z := by
        intro hz
        simp [bar, hz] at hj
      have e := barSub G Z i hj
      have hj' := ancStep hi e
      exact ⟨hj', fun h' => reachStep (hr hz) h' ⟨hi, hj', Or.inl e⟩⟩
  intro hty
  exact disjoint_left.mp d.2 ((h t hty).2 ht) (mem_sdiff.mpr ⟨mem_singleton_self t, ht⟩)

private theorem cut_avoid (sub : H.Sub G) (ha : a ∉ ancestors H {y}) :
    ancestors H {y} ⊆ ancestors (bar G {a}) {y} := by
  suffices h : ∀ i ∈ ancestors H {y},
      i ∈ ancestors H {y} ∧ i ∈ ancestors (bar G {a}) {y} from
    fun _ hi => (h _ hi).2
  apply ancInd
  · exact fun _ hi => ⟨ancBase H _ hi, ancBase _ _ hi⟩
  · rintro i ⟨hi, hi'⟩ j e
    have hia : i ≠ a := fun he => ha (he ▸ hi)
    exact ⟨ancStep hi e, ancStep hi' (by simpa [bar, hia] using sub i e)⟩

private theorem no_path_of_sep (hat : a ≠ t) (hyt : y ≠ t)
    (hm : t ∉ ancestors (bar G {a}) {y}) (d : DSep G {a} {y} {t}) :
    t ∉ ancestors G {y} := by
  have ha := sep_nonanc (by simp [hat]) (by simp [hyt]) d
  have ht : t ∉ ancestors (bar G {t}) {y} :=
    fun ht => hm (cut_avoid (barSub G {t}) ha ht)
  intro h
  apply ht
  exact ancInd (G := G) (S := {y}) (fun i => i ∈ ancestors (bar G {t}) {y})
    (fun _ hi => ancBase _ _ hi) (fun i hi j e => by
      have hit : i ≠ t := fun he => ht (he ▸ hi)
      exact ancStep hi (by simpa [bar, hit] using e)) t h

private theorem no_path_of_nonanc (hm : t ∉ ancestors (bar G {a}) {y})
    (ha : t ∉ ancestors G {a}) : t ∉ ancestors G {y} := by
  have splitPath : ∀ i ∈ ancestors G {y},
      i ∈ ancestors (bar G {a}) {y} ∨ i ∈ ancestors G {a} := by
    apply ancInd
    · exact fun _ hi => Or.inl (ancBase _ _ hi)
    · intro i hi j e
      rcases hi with hi | hi
      · by_cases h : i = a
        · exact Or.inr (ancStep (ancBase G _ (mem_singleton.mpr h)) e)
        · exact Or.inl (ancStep hi (by simpa [bar, h] using e))
      · exact Or.inr (ancStep hi e)
  exact fun h => (splitPath t h).elim hm ha

-- In the ancestral moral graph used by rule 3 the intervened vertex
-- is isolated, even when other roots are conditioned on.
private theorem isolated (ht : t ∉ ancestors G {y})
    (roots : ∀ i ∈ X, G i = ∅)
    {i j : ι} (adj : moralAdj (bar G {t}) (ancestors (bar G {t}) ({y} ∪ {t} ∪ X)) i j) :
    i ≠ t ∧ j ≠ t := by
  let H := bar G {t}
  let A := ancestors H ({y} ∪ {t} ∪ X)
  have rt : H t = ∅ := by simp [H, bar]
  have h : ∀ c ∈ A, c ∈ ancestors G {y} ∨ H c = ∅ := by
    apply ancInd
    · intro c hc
      rcases mem_union.mp hc with hc | hc
      · rcases mem_union.mp hc with hc | hc
        · exact Or.inl (ancBase G _ hc)
        · rw [mem_singleton.mp hc]
          exact Or.inr rt
      · exact Or.inr (by simp [H, bar, roots c hc])
    · intro c hc k e
      rcases hc with hc | hc
      · exact Or.inl (ancStep hc (barSub G {t} c e))
      · rw [hc] at e
        exact (notMem_empty _ e).elim
  have edge : ∀ c ∈ A, ∀ k ∈ H c, c ≠ t ∧ k ≠ t := by
    intro c hc k e
    have hc' : c ∈ ancestors G {y} :=
      (h c hc).resolve_right (fun he => notMem_empty k (he ▸ e))
    exact ⟨fun he => ht (he ▸ hc'), fun he => ht (he ▸ ancStep hc' (barSub G {t} c e))⟩
  obtain ⟨hi, hj, e | e | ⟨c, hc, ei, ej⟩⟩ := adj
  · exact edge i hi j e
  · exact (edge j hj i e).symm
  · exact ⟨(edge c hc i ei).2, (edge c hc j ej).2⟩

private theorem sep_bar (hty : t ≠ y) (ht : t ∉ ancestors G {y})
    (roots : ∀ i ∈ X, G i = ∅) : DSep (bar G {t}) {y} {t} X := by
  constructor
  · apply disjoint_left.mpr
    intro i hi hi'
    have e := mem_singleton.mp (mem_sdiff.mp hi').1
    refine reachInd (G := bar G {t}) (A := ancestors (bar G {t}) ({y} ∪ {t} ∪ X))
      (Z := X) (R := {y} \ X) (fun j => j ≠ t) ?_ ?_ i hi e
    · intro j hj
      rw [mem_singleton.mp (mem_sdiff.mp hj).1]
      exact hty.symm
    · exact fun _ _ _ _ h => (isolated ht roots h).2
  · unfold DSepDir
    rw [union_comm ({t} : Finset ι) {y}]
    apply disjoint_left.mpr
    intro i hi hi'
    have e := mem_singleton.mp (mem_sdiff.mp hi').1
    have he : i = t := by
      refine reachInd (G := bar G {t}) (A := ancestors (bar G {t}) ({y} ∪ {t} ∪ X))
        (Z := X) (R := {t} \ X) (fun j => j = t) ?_ ?_ i hi
      · exact fun _ hj => mem_singleton.mp (mem_sdiff.mp hj).1
      · exact fun _ hj _ _ h => ((isolated ht roots h).1 hj).elim
    exact hty (he.symm.trans e)

end GraphFacts

section Probabilities

open Function (update)

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {t y a b v w : ι} {D : Finset ι}

-- The two weighted sums share a form. The role w is rebound here.
private noncomputable def kernel (v y w : ι) (x : ∀ j, V j) : ℝ :=
  ∑ u : V w, cond M.joint {w} ∅ (update x w u) *
    cond M.joint {y} {v, w} (update x w u)

private noncomputable def combined (t y a b : ι) (x : ∀ j, V j) : ℝ :=
  ∑ u : V a, kernel M t a b (update x a u) * kernel M a y t (update x a u)

private theorem obsPos (D : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos ∅ D x

private theorem obsNorm (hv : v ∉ D) (x : ∀ j, V j) :
    ∑ u : V v, cond M.joint {v} D (update x v u) = 1 :=
  sum_cond_one _ hv x (obsPos M D x)

private theorem obsTotal (hy : y ≠ w) (hw : w ∉ D) (x : ∀ j, V j) :
    cond M.joint {y} D x =
      ∑ u : V w, cond M.joint {w} D (update x w u) *
        cond M.joint {y} (insert w D) (update x w u) :=
  cond_total _ hw hy x (fun _ => obsPos M _ _)

private theorem obsFix (hy : y ≠ w) (hw : w ∉ D) (x : ∀ j, V j) (u : V w) :
    cond M.joint {y} D (update x w u) = cond M.joint {y} D x := by
  apply cond_congr
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  simp [hy.symm, hw] at hi

private theorem kernelFix (hvb : v ≠ b) (hyb : y ≠ b) (hwb : w ≠ b)
    (x : ∀ j, V j) (u : V b) : kernel M v y w (update x b u) = kernel M v y w x := by
  unfold kernel
  refine sum_congr rfl fun k _ => ?_
  rw [Function.update_comm hwb.symm, obsFix M hwb (notMem_empty _) _ _,
    obsFix M hyb (by simp [hvb.symm, hwb.symm]) _ _]

private theorem kernelNorm (hvt : v ≠ t) (hvw : v ≠ w) (x : ∀ j, V j) :
    ∑ u : V v, kernel M t v w (update x v u) = 1 := by
  unfold kernel
  rw [sum_comm, ← obsNorm M (notMem_empty w) x]
  refine sum_congr rfl fun k _ => ?_
  simp only [Function.update_comm hvw, obsFix M hvw.symm (notMem_empty v)]
  rw [← Finset.mul_sum, obsNorm M (show v ∉ ({t, w} : Finset ι) by simp [hvt, hvw]),
    mul_one]

private theorem singleSum (i : ι) (x : ∀ j, V j) (h : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, h z = ∑ u : V i, h (update x i u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty i) x h

private theorem factor_formula (hab : a ≠ b) (hyb : y ≠ b) (htb : t ≠ b)
    (x : ∀ j, V j) :
    (∑ z ∈ off {a, b} x, cond M.joint {a} {t, b} z *
      (cond M.joint {b} ∅ z *
        ∑ z' ∈ off {t} z, cond M.joint {t} ∅ z' * cond M.joint {y} {t, a} z')) =
      combined M t y a b x := by
  have flip : ({a, b} : Finset ι) = {b, a} := insert_comm a b ∅
  have order : ({t, a} : Finset ι) = {a, t} := insert_comm t a ∅
  rw [flip, sum_off_insert (show b ∉ ({a} : Finset ι) by simp [hab.symm]),
    singleSum, order]
  unfold combined
  refine sum_congr rfl fun u _ => ?_
  let z := update x a u
  change (∑ k : V b, cond M.joint {a} {t, b} (update z b k) *
    (cond M.joint {b} ∅ (update z b k) *
      ∑ z' ∈ off {t} (update z b k), cond M.joint {t} ∅ z' * cond M.joint {y} {a,t} z')) =
      kernel M t a b z * kernel M a y t z
  simp only [singleSum]
  change (∑ k : V b, cond M.joint {a} {t, b} (update z b k) *
    (cond M.joint {b} ∅ (update z b k) * kernel M a y t (update z b k))) =
      kernel M t a b z * kernel M a y t z
  simp only [kernelFix M hab hyb htb]
  unfold kernel
  rw [Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, mul_comm (cond M.joint {a} {t,b} _)]

end Probabilities

section Calculus

open Function (update)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
variable {t y a b v w : ι} {D X : Finset ι}

private theorem intTotal (htw : t ≠ w) (hyw : y ≠ w) (x : ∀ j, V j) :
    cond (M.doJoint {t} x) {y} ∅ x =
      ∑ u : V w, cond (M.doJoint {t} (update x w u)) {w} ∅ (update x w u) *
        cond (M.doJoint {t} (update x w u)) {y} {w} (update x w u) := by
  have eq : ∀ u : V w, M.doJoint {t} (update x w u) = M.doJoint {t} x := by
    intro u
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi, Function.update_of_ne htw]
  simp only [eq]
  apply cond_total _ (notMem_empty w) hyw
  intro u
  rw [← eq u]
  exact M.marg_doJoint_pos _ _ _

include dc hG

private theorem observe (hyv : y ≠ v) (hy : y ∉ D) (hv : v ∉ D)
    (d : DSep G {y} {v} D) (x : ∀ j, V j) :
    cond M.joint {y} (insert v D) x = cond M.joint {y} D x := by
  have e := dc.rule1 G hG M ∅ {y} {v} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hyv)
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr hv) (by simpa using d)
  simpa only [M.doJoint_empty, singleton_union] using e

private theorem exchange (hyv : y ≠ v) (hy : y ∉ D) (hv : v ∉ D)
    (d : DSep (under G {v}) {v} {y} D) (x : ∀ j, V j) :
    cond M.joint {y} (insert v D) x = cond (M.doJoint {v} x) {y} D x := by
  have e := dc.rule2 G hG M ∅ {y} {v} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hyv)
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr hv) (by simpa using d.symm)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using e

private theorem dropAction (hty : t ≠ y) (ht : t ∉ X) (hy : y ∉ X)
    (hn : t ∉ ancestors (bar G X) {y}) (x : ∀ j, V j) :
    cond (M.doJoint (X ∪ {t}) x) {y} ∅ x = cond (M.doJoint X x) {y} ∅ x := by
  apply dc.rule3 G hG M X {y} {t} ∅ x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hy) (disjoint_singleton_right.mpr ht)
    (by simp) (disjoint_singleton.mpr hty.symm) (by simp) (by simp)
  rw [ancestors_empty, sdiff_empty, union_empty]
  exact sep_bar hty hn (fun i hi => by simp [bar, hi])

private theorem noEffect (hty : t ≠ y) (hn : t ∉ ancestors G {y}) (x : ∀ j, V j) :
    cond (M.doJoint {t} x) {y} ∅ x = cond M.joint {y} ∅ x := by
  simpa only [empty_union, M.doJoint_empty] using
    dropAction dc hG M hty (notMem_empty _) (notMem_empty _) (by simpa using hn) x

-- The back-door computation is used for both the outer and inner kernels.
private theorem adjust (hty : t ≠ y) (htw : t ≠ w) (hyw : y ≠ w)
    (d : DSep (under G {t}) {t} {y} {w}) (hn : t ∉ ancestors G {w}) (x : ∀ j, V j) :
    kernel M t y w x = cond (M.doJoint {t} x) {y} ∅ x := by
  rw [intTotal M htw hyw]
  unfold kernel
  refine sum_congr rfl fun u _ => ?_
  rw [noEffect dc hG M htw hn,
    exchange dc hG M hty.symm (by simp [hyw]) (by simp [htw]) d]

private theorem ignoreWeight (hty : t ≠ y) (htw : t ≠ w) (hyw : y ≠ w)
    (d : DSep G {y} {w} {t}) (x : ∀ j, V j) :
    kernel M t y w x = cond M.joint {y} {t} x := by
  have h : ∀ u : V w, cond M.joint {y} {t,w} (update x w u) = cond M.joint {y} {t} x := by
    intro u
    rw [show ({t,w} : Finset ι) = {w,t} from insert_comm t w ∅,
      observe dc hG M hyw (by simp [hty.symm]) (by simp [htw.symm]) d,
      obsFix M hyw (by simp [htw.symm])]
  unfold kernel
  simp only [h, ← Finset.sum_mul, obsNorm M (notMem_empty w), one_mul]

private theorem ignoreTreatment (hty : t ≠ y) (htw : t ≠ w) (hyw : y ≠ w)
    (d : DSep G {y} {t} {w}) (x : ∀ j, V j) :
    kernel M t y w x = cond M.joint {y} ∅ x := by
  unfold kernel
  rw [obsTotal M hyw (notMem_empty _)]
  refine sum_congr rfl fun u _ => ?_
  rw [observe dc hG M hty.symm (by simp [hyw]) (by simp [htw]) d]
  rfl

private theorem outerKernel (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hq : (DSep (under G {t}) {t} {a} {b} ∧ t ∉ ancestors G {b}) ∨
      (DSep (under G {t}) {t} {a} ∅ ∧ DSep G {a} {b} {t})) (x : ∀ j, V j) :
    kernel M t a b x = cond (M.doJoint {t} x) {a} ∅ x := by
  rcases hq with ⟨d, hn⟩ | ⟨d, hi⟩
  · exact adjust dc hG M hta htb hab d hn x
  · rw [ignoreWeight dc hG M hta htb hab hi]
    exact exchange dc hG M hta.symm (notMem_empty _) (notMem_empty _) d x

-- When A blocks all directed paths, exchange the observed A for an action
-- and then remove the action on T.
private theorem mediated (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hm : t ∉ ancestors (bar G {a}) {y})
    (d : DSep (under G {a}) {a} {y} {t}) (x : ∀ j, V j) :
    cond (M.doJoint {t} x) {y} {a} x = cond (M.doJoint {a} x) {y} ∅ x := by
  have sub : (under (bar G {t}) {a}).Sub (under G {a}) := by
    intro i j hj
    exact mem_sdiff.mpr ⟨barSub G {t} i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  have e := dc.rule2 G hG M {t} {y} {a} ∅ x x (fun _ _ => rfl)
    (disjoint_singleton.mpr hty) (disjoint_singleton.mpr hta) (by simp)
    (disjoint_singleton.mpr hya) (by simp) (by simp) (by
      rw [union_empty]
      exact sepSub sub d.symm)
  rw [union_empty, union_comm] at e
  exact e.trans (dropAction dc hG M hty (by simp [hta]) (by simp [hya]) hm x)

end Calculus

section Cases

open Function (update)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
variable {t y a b : ι}

include dc hG

-- Either independence makes the inner sum equal to the observational
-- conditional given A. In the first case we use P(t | a) = P(t).
private theorem innerMarginal (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (d : DSep G {t} {a} ∅ ∨ DSep G {t} {y} {a}) (x : ∀ j, V j) :
    kernel M a y t x = cond M.joint {y} {a} x := by
  rcases d with d | d
  · have e := observe dc hG M hta (notMem_empty _) (notMem_empty _) d
    simp only [LawfulSingleton.insert_empty_eq] at e
    have order : ({a,t} : Finset ι) = {t,a} := insert_comm a t ∅
    unfold kernel
    rw [obsTotal M hty.symm (show t ∉ ({a} : Finset ι) by simp [hta])]
    simp only [e, order]
  · exact ignoreWeight dc hG M hya.symm hta.symm hty.symm d.symm x

private theorem identify (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hab : a ≠ b)
    (hm : t ∉ ancestors (bar G {a}) {y})
    (hc : DSep G {a} {y} {t} ∨
      (((DSep (under G {t}) {t} {a} {b} ∧ t ∉ ancestors G {b}) ∨
        (DSep (under G {t}) {t} {a} ∅ ∧ DSep G {a} {b} {t})) ∧
      ((DSep (under G {a}) {a} {y} {t} ∧ a ∉ ancestors G {t}) ∨
        DSep G {t} {a} ∅ ∨ (t ∉ ancestors G {a} ∧ DSep G {t} {y} {a}))))
    (x : ∀ j, V j) : combined M t y a b x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  unfold combined
  rcases hc with hi | ⟨hq, hr⟩
  · have hn := no_path_of_sep hta.symm hty.symm hm hi
    rw [noEffect dc hG M hty hn]
    have e : ∀ u : V a, kernel M a y t (update x a u) = cond M.joint {y} ∅ x := by
      intro u
      rw [ignoreTreatment dc hG M hya.symm hta.symm hty.symm hi.symm,
        obsFix M hya (notMem_empty _)]
    simp only [e, ← Finset.sum_mul, kernelNorm M hta.symm hab, one_mul]
  · have q := outerKernel dc hG M hta htb hab hq
    rcases hr with ⟨d, hn⟩ | hr
    · rw [intTotal M hta hya]
      refine sum_congr rfl fun u _ => ?_
      rw [q, adjust dc hG M hya.symm hta.symm hty.symm d hn,
        mediated dc hG M hty hta hya hm d]
    · have pair : t ∉ ancestors G {a} ∧ (DSep G {t} {a} ∅ ∨ DSep G {t} {y} {a}) := by
        rcases hr with d | ⟨hn, d⟩
        · have h := sep_nonanc (notMem_empty _) (notMem_empty _) d
          rw [bar_empty] at h
          exact ⟨h, Or.inl d⟩
        · exact ⟨hn, Or.inr d⟩
      rw [noEffect dc hG M hty (no_path_of_nonanc hm pair.1),
        obsTotal M hya (notMem_empty _)]
      refine sum_congr rfl fun u _ => ?_
      rw [q, noEffect dc hG M hta pair.1, innerMarginal dc hG M hty hta hya pair.2]
      rfl

end Cases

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
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
  exact (factor_formula M hab hyb htb x).trans
    (identify (dc n card) hG M hty hta htb hya hab hc.1 hc.2 x)

end IdTheory.Discovered.Shape21

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape21.F IdTheory.Discovered.Shape21.C :=
  IdTheory.Discovered.Shape21.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape21.F IdTheory.Discovered.Shape21.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape21.sufficient

#print axioms IdTheory.Discovered.Shape21.sufficient
