import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape15

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ((({T} ⊥ {B} | {A} in G) ∨ ({B} ⊥ {Y} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {} in G)) ∧ ¬(T ∈ An(Y) in G)) ∨ (¬(T ∈ An(A) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {B} | {A} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G[under B]) ∧ ({T} ⊥ {Y} | {A} in G[bar B,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {T} in G[bar T])))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [3] [1] [2, 0])) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.not (.anc ⟨[], []⟩ 0 1)))) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [3] [2]) (.and (.dsep ⟨[], [3]⟩ [3] [1] [2, 0]) (.and (.dsep ⟨[3, 0], []⟩ [0] [1] [2]) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[0], []⟩ [2] [1] [0])))))))))

section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {S W X Y Z : Finset ι} {i j t y : ι}

private lemma anc_seed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  suffices ∀ k : ℕ, S ⊆ (addParents G)^[k] S from this _
  intro k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ h => mem_union_left _ (ih h)

private lemma anc_ind {P : ι → Prop} (s : ∀ i ∈ S, P i)
    (p : ∀ i, P i → ∀ j ∈ G i, P j) (h : i ∈ ancestors G S) : P i := by
  suffices ∀ k : ℕ, ∀ j ∈ (addParents G)^[k] S, P j from this _ _ h
  intro k
  induction k with
  | zero => exact s
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h' | h'
    · exact ih j h'
    obtain ⟨l, hl, hjl⟩ := (mem_filter.mp h').2
    exact p l (ih l hl) j hjl

-- Each iteration before stabilization strictly increases cardinality.
private lemma anc_parent (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S := by
  let f := addParents G
  have step (A : Finset ι) (hne : f A ≠ A) : A.card < (f A).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨fun _ h => mem_union_left _ h, Ne.symm hne⟩)
  have grow (k : ℕ) (hk : f (f^[k] S) ≠ f^[k] S) : k < (f (f^[k] S)).card := by
    induction k with
    | zero => exact lt_of_le_of_lt (Nat.zero_le _) (step _ hk)
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hk ⊢
      have hne : f (f^[k] S) ≠ f^[k] S := fun e => hk (congrArg f e)
      exact lt_of_le_of_lt (ih hne) (step _ hk)
  have fixed : addParents G (ancestors G S) = ancestors G S := by
    by_contra h
    exact (not_lt_of_ge (card_le_univ _)) (grow (Fintype.card ι) h)
  have hm : j ∈ addParents G (ancestors G S) :=
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  rwa [fixed] at hm

private lemma anc_mono (g : G.Sub H) (s : S ⊆ W) : ancestors G S ⊆ ancestors H W :=
  fun _ h => anc_ind (P := fun v => v ∈ ancestors H W)
    (fun _ hv => anc_seed H W (s hv)) (fun _ hv _ he => anc_parent hv (g _ he)) h

private lemma anc_trans (h : i ∈ ancestors G {j}) (e : j ∈ ancestors G S) :
    i ∈ ancestors G S :=
  anc_ind (P := fun v => v ∈ ancestors G S)
    (by simpa using e) (fun _ hv _ he => anc_parent hv he) h

private lemma anc_asymm (hg : Acyclic G) (hne : i ≠ j) (h : i ∈ ancestors G {j}) :
    j ∉ ancestors G {i} := by
  obtain ⟨r, hr⟩ := hg
  have rank {a b : ι} (ha : a ∈ ancestors G {b}) : a = b ∨ r a < r b := by
    refine anc_ind (P := fun v => v = b ∨ r v < r b) (by simp) ?_ ha
    rintro v (rfl | hv) w hw
    · exact Or.inr (hr v w hw)
    · exact Or.inr (lt_trans (hr v w hw) hv)
  intro e
  exact lt_asymm ((rank h).resolve_left hne) ((rank e).resolve_left hne.symm)

omit [Fintype ι] in
private lemma bar_sub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  by_cases hi : i ∈ S <;> simp [bar, hi]

-- D-separation persists when deleting edges and additionally conditioning
-- on nodes that have no parents in the smaller graph.
private lemma dir_restrict (g : G.Sub H) (hZ : Z ⊆ W)
    (root : ∀ v ∈ W, v ∉ Z → G v = ∅) (d : DSepDir H X Y Z) :
    DSepDir G X Y W := by
  let A := ancestors G (X ∪ Y ∪ W)
  let D := ancestors H (X ∪ Y ∪ Z)
  have cover (v : ι) (hv : v ∈ A) : v ∈ D ∨ (v ∈ W ∧ G v = ∅) := by
    refine anc_ind (P := fun u => u ∈ D ∨ (u ∈ W ∧ G u = ∅)) ?_ ?_ hv
    · intro u hu
      rcases mem_union.mp hu with h | h
      · exact Or.inl (anc_seed H _ (mem_union_left _ h))
      by_cases hz : u ∈ Z
      · exact Or.inl (anc_seed H _ (mem_union_right _ hz))
      exact Or.inr ⟨h, root u h hz⟩
    · rintro u (h | ⟨_, h⟩) w hw
      · exact Or.inl (anc_parent h (g _ hw))
      · simp [h] at hw
  have edge {a b : ι} (ha : a ∉ W) (hb : b ∉ W)
      (he : moralAdj G A a b) : moralAdj H D a b := by
    obtain ⟨h1, h2, h3⟩ := he
    refine ⟨(cover a h1).resolve_right (fun h => ha h.1),
      (cover b h2).resolve_right (fun h => hb h.1), ?_⟩
    rcases h3 with h | h | ⟨c, hc, hca, hcb⟩
    · exact Or.inl (g _ h)
    · exact Or.inr (Or.inl (g _ h))
    · rcases cover c hc with e | ⟨_, e⟩
      · exact Or.inr (Or.inr ⟨c, e, g _ hca, g _ hcb⟩)
      · simp [e] at hca
  have reach (k : ℕ) : ∀ v ∈ (addNeighbours G A W)^[k] (X \ W),
      v ∈ (addNeighbours H D Z)^[k] (X \ Z) ∧ v ∉ W := by
    induction k with
    | zero =>
      intro v hv
      obtain ⟨hx, hw⟩ := mem_sdiff.mp hv
      exact ⟨mem_sdiff.mpr ⟨hx, fun hz => hw (hZ hz)⟩, hw⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact ⟨mem_union_left _ (ih v h).1, (ih v h).2⟩
      obtain ⟨hw, u, hu, he⟩ := (mem_filter.mp h).2
      obtain ⟨hu', hwu⟩ := ih u hu
      exact ⟨mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, fun hz => hw (hZ hz), u, hu', edge hwu hw he⟩), hw⟩
  apply disjoint_left.mpr
  intro v hv hy
  obtain ⟨hr, hw⟩ := reach _ v hv
  exact disjoint_left.mp d hr (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, fun hz => hw (hZ hz)⟩)

private lemma sep_restrict (g : G.Sub H) (hZ : Z ⊆ W)
    (root : ∀ v ∈ W, v ∉ Z → G v = ∅) (d : DSep H X Y Z) :
    DSep G X Y W :=
  ⟨dir_restrict g hZ root d.1, dir_restrict g hZ root d.2⟩


private lemma dir_cut (P : ι → Prop) (hx : ∀ v ∈ X, P v) (hy : ∀ v ∈ Y, ¬ P v)
    (he : ∀ u v, moralAdj G (ancestors G (X ∪ Y ∪ W)) u v → P u → P v) :
    DSepDir G X Y W := by
  have reach (k : ℕ) : ∀ v ∈ (addNeighbours G (ancestors G (X ∪ Y ∪ W)) W)^[k]
      (X \ W), P v := by
    induction k with
    | zero => exact fun v hv => hx v (mem_sdiff.mp hv).1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases mem_union.mp hv with h | h
      · exact ih v h
      obtain ⟨_, u, hu, e⟩ := (mem_filter.mp h).2
      exact he u v e (ih u hu)
  exact disjoint_left.mpr fun _ hv hw => hy _ (mem_sdiff.mp hw).1 (reach _ _ hv)

-- In the ancestral moral graph, a barred node that is an ancestor
-- of neither the target nor the conditioning set is isolated.
private lemma sep_nonanc (hne : y ≠ t) (ht : t ∉ ancestors G {y})
    (hw : t ∉ ancestors G W) : DSep (bar G {t}) {y} {t} W := by
  let H := bar G {t}
  let A := ancestors H ({y} ∪ {t} ∪ W)
  have root : H t = ∅ := by simp [H, bar]
  have noChild (v : ι) (hv : v ∈ A) : t ∉ H v := by
    have hv' : v = t ∨ v ∈ ancestors G {y} ∨ v ∈ ancestors G W := by
      refine anc_ind (P := fun u => u = t ∨ u ∈ ancestors G {y} ∨ u ∈ ancestors G W)
        ?_ ?_ hv
      · intro u hu
        rcases mem_union.mp hu with hu | hu
        · rcases mem_union.mp hu with hu | hu
          · exact Or.inr (Or.inl (anc_seed G _ hu))
          · exact Or.inl (mem_singleton.mp hu)
        exact Or.inr (Or.inr (anc_seed G _ hu))
      · rintro u (rfl | h | h) w hw'
        · simp [H, bar] at hw'
        · exact Or.inr (Or.inl (anc_parent h (bar_sub G _ _ hw')))
        · exact Or.inr (Or.inr (anc_parent h (bar_sub G _ _ hw')))
    intro he
    rcases hv' with rfl | h | h
    · simp [H, bar] at he
    · exact ht (anc_parent h (bar_sub G _ _ he))
    · exact hw (anc_parent h (bar_sub G _ _ he))
  have isolated (v : ι) (e : moralAdj H A t v) : False := by
    rcases e with ⟨_, hv, e | e | ⟨c, hc, ec, _⟩⟩
    · simp [root] at e
    · exact noChild v hv e
    · exact noChild c hc ec
  constructor
  · refine dir_cut (fun v => v ≠ t) (by simp [hne]) (by simp) ?_
    rintro u v ⟨hu, hv, e⟩ _ rfl
    apply isolated u
    refine ⟨hv, hu, ?_⟩
    rcases e with h | h | ⟨c, hc, h1, h2⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨c, hc, h2, h1⟩)
  · refine dir_cut (fun v => v = t) (by simp) (by simp [hne]) ?_
    intro u v he hu
    subst u
    rw [Finset.union_comm ({t} : Finset ι) {y}] at he
    exact (isolated v he).elim

end GraphFacts


noncomputable section
open Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {X D U : Finset ι} {v w a b t y : ι}

-- Work with functions of the entire assignment. Rebinding a variable in
-- an average then acts on both the weight and the function being averaged.
private def pr (X : Finset ι) (v : ι) (D : Finset ι) (x : ∀ j, V j) : ℝ :=
  cond (M.doJoint X x) {v} D x

private def avg (w : ι) (weight f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ u : V w, weight (update x w u) * f (update x w u)

private lemma pr_update (h : w ∉ X ∪ insert v D) (x : ∀ j, V j) (u : V w) :
    pr M X v D (update x w u) = pr M X v D x :=
  Factor.sem_congr M ⟨X, v, D⟩ fun i hi =>
    update_of_ne (by rintro rfl; exact h hi) _ _

private lemma avg_total (hwX : w ∉ X) (hwD : w ∉ D) (hvw : v ≠ w) :
    avg w (pr M X w D) (pr M X v (insert w D)) = pr M X v D := by
  funext x
  have hx (u : V w) : M.doJoint X (update x w u) = M.doJoint X x :=
    M.doJoint_congr _ fun i hi => update_of_ne (by rintro rfl; exact hwX hi) _ _
  simp only [avg, pr, hx]
  exact (cond_total _ hwD hvw x fun u => by
    rw [← hx u]
    exact M.marg_doJoint_pos _ _ _).symm

private lemma avg_skip (hw : w ∉ D) (hi : w ∉ X ∪ insert v U) :
    avg w (pr M ∅ w D) (pr M X v U) = pr M X v U := by
  funext x
  have hn : ∑ u : V w, pr M ∅ w D (update x w u) = 1 := by
    simp only [pr, M.doJoint_empty]
    apply sum_cond_one _ hw
    rw [← M.doJoint_empty x]
    exact M.marg_doJoint_pos _ _ _
  simp only [avg, pr_update M hi, ← Finset.sum_mul, hn, one_mul]

private lemma avg_comm (hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ D)
    (f : (∀ j, V j) → ℝ) :
    avg a (pr M ∅ a D) (avg b (pr M ∅ b U) f) =
      avg b (pr M ∅ b U) (avg a (pr M ∅ a D) f) := by
  funext x
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun z _ => ?_
  rw [update_comm hab,
    pr_update M (X := ∅) (w := a) (v := b) (D := U) (by simp [hab, ha]),
    update_comm hab.symm,
    pr_update M (X := ∅) (w := b) (v := a) (D := D) (by simp [hab.symm, hb]),
    mul_left_comm]

-- Apply the chain rule before separating the two outer sums.
private lemma swap_weights (a b t : ι) (x : ∀ j, V j) :
    pr M ∅ a {t, b} x * pr M ∅ b {t} x =
      pr M ∅ a {t} x * pr M ∅ b {t, a} x := by
  unfold pr
  rw [mul_comm, pair_comm t b, pair_comm t a,
    cond_mul_cond _ _ _ _ _ (M.marg_doJoint_pos _ _ _).ne',
    cond_mul_cond _ _ _ _ _ (M.marg_doJoint_pos _ _ _).ne', Finset.insert_comm]

private lemma sum_one_off (w : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {w} x, f z = ∑ u : V w, f (update x w u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty w) x f

private def nested (t y a b : ι) :=
  avg a (pr M ∅ a {t}) (avg b (pr M ∅ b {t, a})
    (avg t (pr M ∅ t {a}) (pr M ∅ y {b, t, a})))

private lemma eval_nested (r : Fin 4 → ι) (hr : Injective r) (x : ∀ j, V j) :
    (F.map r).eval M.joint x = nested M (r 0) (r 1) (r 2) (r 3) x := by
  have hba : r 3 ≠ r 2 := hr.ne (by decide)
  have hbt : r 3 ≠ r 0 := hr.ne (by decide)
  simp only [F, Formula.map, image_insert, image_singleton, Formula.eval_sum,
    Formula.eval_mul, Formula.eval_prob]
  let f := fun z => pr M ∅ (r 2) {r 0, r 3} z * (pr M ∅ (r 3) {r 0} z *
    avg (r 0) (pr M ∅ (r 0) {r 2}) (pr M ∅ (r 1) {r 0, r 2, r 3}) z)
  trans ∑ z ∈ off {r 2, r 3} x, f z
  · unfold f avg pr
    simp only [M.doJoint_empty]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    congr 1
    exact sum_one_off (r 0) z _
  rw [pair_comm (r 2) (r 3), sum_off_insert (by simp [hba]), sum_one_off]
  have e : ({r 0, r 2, r 3} : Finset ι) = {r 3, r 0, r 2} := by
    rw [pair_comm (r 2) (r 3), Finset.insert_comm]
  unfold nested
  simp only [f, avg, Finset.mul_sum, e]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, swap_weights, pr_update M (X := ∅) (v := r 2)
    (w := r 3) (D := {r 0}) (by simp [hba, hbt]), mul_assoc]

-- Single-node forms of the three do-calculus rules.
private def apart (X : Finset ι) (v w : ι) (D : Finset ι) : Prop :=
  v ∉ X ∧ w ∉ X ∧ Disjoint X D ∧ v ≠ w ∧ v ∉ D ∧ w ∉ D

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private lemma omit_obs (h : apart X v w D)
    (d : DSep (bar G X) {w} {v} (X ∪ D)) :
    pr M X v (insert w D) = pr M X v D := by
  obtain ⟨hv, hw, hD, hne, hvD, hwD⟩ := h
  funext x
  exact dc.rule1 G hG M X {v} {w} D x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hv) (disjoint_singleton_right.mpr hw) hD
    (by simp [hne]) (disjoint_singleton_left.mpr hvD) (disjoint_singleton_left.mpr hwD)
    d.symm

private lemma exchange (h : apart X v w D)
    (d : DSep (under (bar G X) {w}) {w} {v} (X ∪ D)) :
    pr M X v (insert w D) = pr M (insert w X) v D := by
  obtain ⟨hv, hw, hD, hne, hvD, hwD⟩ := h
  funext x
  rw [Finset.insert_eq w X, Finset.union_comm {w} X]
  exact dc.rule2 G hG M X {v} {w} D x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hv) (disjoint_singleton_right.mpr hw) hD
    (by simp [hne]) (disjoint_singleton_left.mpr hvD) (disjoint_singleton_left.mpr hwD)
    d.symm

private lemma omit_do (h : apart X v w D) (hwA : w ∉ ancestors G D)
    (d : DSep (bar G (insert w X)) {w} {v} (X ∪ D)) :
    pr M (insert w X) v D = pr M X v D := by
  obtain ⟨hv, hw, hD, hne, hvD, hwD⟩ := h
  have hw' : w ∉ ancestors (bar G X) D :=
    fun hh => hwA (anc_mono (bar_sub G X) Subset.rfl hh)
  have cut : {w} \ ancestors (bar G X) D = {w} :=
    sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr hw')
  have bars : bar (bar G X) {w} = bar G (insert w X) := by
    funext i
    by_cases h1 : i = w <;> simp [bar, h1]
  funext x
  rw [Finset.insert_eq w X, Finset.union_comm {w} X]
  exact dc.rule3 G hG M X {v} {w} D x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hv) (disjoint_singleton_right.mpr hw) hD
    (by simp [hne]) (disjoint_singleton_left.mpr hvD) (disjoint_singleton_left.mpr hwD)
    (by rw [cut, bars]; exact d.symm)

private lemma no_effect (hne : v ≠ w) (hvd : v ∉ D) (hwd : w ∉ D)
    (hv : w ∉ ancestors G {v}) (hd : w ∉ ancestors G D) :
    pr M {w} v D = pr M ∅ v D := by
  apply omit_do M dc hG (X := ∅) (w := w) (by simp [apart, hne, hvd, hwd]) hd
  simpa using (sep_nonanc hne hv hd).symm

variable (hyt : y ≠ t) (hya : y ≠ a) (hyb : y ≠ b)
  (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)

-- Both the no-effect and the front-door cases use the same outer
-- reweighting. Either the weights agree or the regression is constant.
include hya hta in
private lemma outer (hxa : a ∉ X) (hxy : y ∉ X)
    (ha : pr M X a ∅ = pr M ∅ a ∅)
    (d : DSep G {t} {a} ∅ ∨ DSep (bar G X) {a} {y} X) :
    avg a (pr M ∅ a {t}) (pr M X y {a}) = pr M X y ∅ := by
  rcases d with da | dy
  · have e : pr M ∅ a {t} = pr M ∅ a ∅ := by
      simpa only [LawfulSingleton.insert_empty_eq] using
        omit_obs M dc hG (X := ∅) (v := a) (w := t) (D := ∅)
          (by simp [apart, hta.symm]) (by simpa using da)
    rw [e, ← ha]
    simpa only [LawfulSingleton.insert_empty_eq] using avg_total M hxa (notMem_empty a) hya
  · have e : pr M X y {a} = pr M X y ∅ := by
      simpa only [LawfulSingleton.insert_empty_eq] using
        omit_obs M dc hG (X := X) (v := y) (w := a) (D := ∅)
          (by simp [apart, hxa, hxy, hya]) (by simpa using dy)
    rw [e]
    exact avg_skip M (by simp [hta.symm]) (by simp [hxa, hya.symm])

include hyt hya hyb hta htb hab

private lemma first_case (d : DSep G {t} {y} {a, b})
    (du : DSep (under G {t}) {t} {y} ∅) :
    nested M t y a b = pr M {t} y ∅ := by
  have e : pr M ∅ y {b, t, a} = pr M ∅ y {a, b} := by
    rw [Finset.insert_comm b t, pair_comm b a]
    apply omit_obs M dc hG (by simp [apart, hyt, hya, hyb, hta, htb])
    simpa using d
  have inner : avg t (pr M ∅ t {a}) (pr M ∅ y {b, t, a}) =
      pr M ∅ y {b, t, a} := by
    rw [e]
    exact avg_skip M (by simp [hta]) (by simp [hyt.symm, hta, htb])
  unfold nested
  rw [inner, pair_comm t a,
    avg_total M (notMem_empty b) (by simp [hab.symm, htb.symm]) hyb,
    avg_total M (notMem_empty a) (by simp [hta.symm]) hya]
  simpa only [LawfulSingleton.insert_empty_eq] using
    exchange M dc hG (X := ∅) (v := y) (w := t) (D := ∅)
      (by simp [apart, hyt]) (by simpa using du)

private lemma second_case
    (db : DSep G {t} {b} {a} ∨ DSep G {b} {y} {a, t})
    (da : DSep G {t} {a} ∅ ∨ DSep G {a} {y} ∅)
    (hn : t ∉ ancestors G {y}) :
    nested M t y a b = pr M {t} y ∅ := by
  have inner : avg b (pr M ∅ b {t, a})
      (avg t (pr M ∅ t {a}) (pr M ∅ y {b, t, a})) = pr M ∅ y {a} := by
    rcases db with d | d
    · have e : pr M ∅ b {t, a} = pr M ∅ b {a} := by
        apply omit_obs M dc hG (by simp [apart, htb.symm, hab.symm, hta])
        simpa using d
      rw [e, avg_comm M htb.symm (by simp [hab.symm]) (by simp [hta])]
      have eb : pr M ∅ b {a} = pr M ∅ b {t, a} := e.symm
      rw [eb, avg_total M (notMem_empty b) (by simp [hab.symm, htb.symm]) hyb]
      exact avg_total M (notMem_empty t) (by simp [hta]) hyt
    · have e : pr M ∅ y {b, t, a} = pr M ∅ y {t, a} := by
        apply omit_obs M dc hG (by simp [apart, hyb, hyt, hya, htb.symm, hab.symm])
        simpa only [bar_empty, empty_union, pair_comm t a] using d
      rw [e, avg_total M (notMem_empty t) (by simp [hta]) hyt]
      exact avg_skip M (by simp [htb.symm, hab.symm]) (by simp [hyb.symm, hab.symm])
  unfold nested
  rw [inner, no_effect M dc hG hyt (notMem_empty _) (notMem_empty _) hn (by simp)]
  exact outer M dc hG hya hta (notMem_empty _) (notMem_empty _) rfl (by simpa using da)

private lemma third_case (nta : t ∉ ancestors G {a}) (atb : t ∈ ancestors G {b})
    (dtb : DSep (under G {t}) {t} {b} {a})
    (dby : DSep (under G {b}) {b} {y} {a, t})
    (dty : DSep (bar G {b, t}) {t} {y} {a})
    (da : DSep G {t} {a} ∅ ∨ DSep (bar G {t}) {a} {y} {t}) :
    nested M t y a b = pr M {t} y ∅ := by
  -- The inner observational average is P_b(y | a).
  have nbt : b ∉ ancestors G {t} := anc_asymm hG htb atb
  have nba : b ∉ ancestors G {a} := fun h => nta (anc_trans atb h)
  have wt : pr M {b} t {a} = pr M ∅ t {a} :=
    no_effect M dc hG htb (by simp [hta]) (by simp [hab.symm]) nbt nba
  have reg : pr M ∅ y {b, t, a} = pr M {b} y {t, a} := by
    simpa only [LawfulSingleton.insert_empty_eq] using
      exchange M dc hG (X := ∅) (v := y) (w := b) (D := {t, a})
        (by simp [apart, hyb, hyt, hya, htb.symm, hab.symm])
        (by simpa only [bar_empty, empty_union, pair_comm t a] using dby)
  have inner : avg t (pr M ∅ t {a}) (pr M ∅ y {b, t, a}) = pr M {b} y {a} := by
    rw [← wt, reg]
    exact avg_total M (by simp [htb]) (by simp [hta]) hyt
  -- With B barred, conditioning on B preserves the given separation.
  have dty' : DSep (bar G {t, b}) {t} {y} ({b} ∪ {a}) := by
    rw [pair_comm t b]
    refine sep_restrict (fun _ => Subset.rfl) (fun _ h => mem_union_right _ h) ?_ dty
    intro v hv h
    have eq : v = b := mem_singleton.mp ((mem_union.mp hv).resolve_right h)
    simp [bar, eq]
  have drop : pr M {b, t} y {a} = pr M {b} y {a} := by
    rw [pair_comm b t]
    exact omit_do M dc hG (by simp [apart, hyb, htb, hab.symm, hyt, hya, hta]) nta dty'
  -- Exchanging B under the treatment intervention only deletes more edges.
  have dby' : DSep (under (bar G {t}) {b}) {b} {y} ({t} ∪ {a}) := by
    rw [← Finset.insert_eq, pair_comm t a]
    refine sep_restrict ?_ Subset.rfl (fun _ hv h => (h hv).elim) dby
    intro v i hi
    obtain ⟨e, ne⟩ := mem_sdiff.mp hi
    exact mem_sdiff.mpr ⟨bar_sub G _ _ e, ne⟩
  have reg' : pr M {t} y {b, a} = pr M {b, t} y {a} :=
    exchange M dc hG (by simp [apart, hyt, htb.symm, hta, hyb, hya, hab.symm]) dby'
  have wb : pr M ∅ b {t, a} = pr M {t} b {a} := by
    simpa only [LawfulSingleton.insert_empty_eq] using
      exchange M dc hG (X := ∅) (v := b) (w := t) (D := {a})
        (by simp [apart, htb.symm, hab.symm, hta]) (by simpa using dtb)
  have wa : pr M {t} a ∅ = pr M ∅ a ∅ :=
    no_effect M dc hG hta.symm (notMem_empty _) (notMem_empty _) nta (by simp)
  unfold nested
  rw [inner, ← drop, ← reg', wb,
    avg_total M (X := {t}) (D := {a}) (by simp [htb.symm]) (by simp [hab.symm]) hyb]
  exact outer M dc hG hya hta (by simp [hta.symm]) (by simp [hyt]) wa da

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  rw [eval_nested M r hr, M.effect_eq_cond hG]
  suffices nested M (r 0) (r 1) (r 2) (r 3) = pr M {r 0} (r 1) ∅ from congrFun this x
  rcases hc with ⟨d, du⟩ | ⟨db, da, hn⟩ | ⟨nta, atb, dtb, dby, dty, da⟩
  · exact first_case M (dc n card) hG hyt hya hyb hta htb hab d du
  · exact second_case M (dc n card) hG hyt hya hyb hta htb hab db da hn
  · exact third_case M (dc n card) hG hyt hya hyb hta htb hab nta atb dtb dby dty da


end IdTheory.Discovered.Shape15

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape15.F IdTheory.Discovered.Shape15.C :=
  IdTheory.Discovered.Shape15.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape15.F IdTheory.Discovered.Shape15.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape15.sufficient

#print axioms IdTheory.Discovered.Shape15.sufficient
