import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape52

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t | a, b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((({Y} ⊥ {T} | {A} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {Y} | {} in G)) ∧ (({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {A} in G))) ∨ (({T} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [2])))) (.and (.dsep ⟨[], []⟩ [0] [2] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section GraphFacts

-- After at most |ι| steps, an expanding operation on sets has stabilized.
omit [DecidableEq ι] in
private theorem stable (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s) (s : Finset ι) :
    f (f^[Fintype.card ι] s) ⊆ f^[Fintype.card ι] s := by
  have grow : ∀ n : ℕ, f (f^[n] s) ≠ f^[n] s → n < (f (f^[n] s)).card := by
    intro n
    induction n with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _) (card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hf _, Ne.symm h⟩))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have ne : f (f^[n] s) ≠ f^[n] s := fun e => h (congrArg f e)
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih ne))
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
  exact (show f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s from
    by_contra fun h => (card_le_univ _).not_gt (grow _ h)).le

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_base (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s)
    (s : Finset ι) (n : ℕ) : s ⊆ f^[n] s := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

variable {G H : Graph ι} {S X Y Z : Finset ι} {i j t y a : ι}

private theorem anc_base : S ⊆ ancestors G S :=
  iter_base _ (fun _ => subset_union_left) _ _

private theorem anc_parent (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S :=
  stable (addParents G) (fun _ => subset_union_left) S
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩))

private theorem anc_ind (p : ι → Prop) (base : ∀ i ∈ S, p i)
    (step : ∀ i j, p i → j ∈ G i → p j) : ∀ i ∈ ancestors G S, p i := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨_, i, hi, he⟩ := mem_filter.mp h
      exact step i j (ih i hi) he

private def reach (G : Graph ι) (X Y Z : Finset ι) : Finset ι :=
  (addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z)^[Fintype.card ι] (X \ Z)

private theorem reach_base : X \ Z ⊆ reach G X Y Z :=
  iter_base _ (fun _ => subset_union_left) _ _

private theorem reach_step (hi : i ∈ reach G X Y Z) (hj : j ∉ Z)
    (he : moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j) : j ∈ reach G X Y Z :=
  stable (addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z)
    (fun _ => subset_union_left) (X \ Z)
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, he⟩))

private theorem reach_ind (p : ι → Prop) (base : ∀ i ∈ X \ Z, p i)
    (step : ∀ i j, p i → j ∉ Z → moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → p j) :
    ∀ i ∈ reach G X Y Z, p i := by
  unfold reach
  generalize Fintype.card ι = n
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨_, hz, i, hi, he⟩ := mem_filter.mp h
      exact step i j (ih i hi) hz he

private theorem sepDir_sub (sub : H.Sub G) (h : DSepDir G X Y Z) :
    DSepDir H X Y Z := by
  have am : ancestors H (X ∪ Y ∪ Z) ⊆ ancestors G (X ∪ Y ∪ Z) :=
    anc_ind (fun i => i ∈ ancestors G (X ∪ Y ∪ Z)) (fun _ hi => anc_base hi)
      (fun i _ hi he => anc_parent hi (sub i he))
  have rm : reach H X Y Z ⊆ reach G X Y Z := by
    refine reach_ind (fun i => i ∈ reach G X Y Z) (fun _ hi => reach_base hi) ?_
    rintro i j hi hj ⟨ha, hb, hEdge⟩
    refine reach_step hi hj ⟨am ha, am hb, ?_⟩
    rcases hEdge with e | e | ⟨c, hc, e, e'⟩
    · exact .inl (sub i e)
    · exact .inr (.inl (sub j e))
    · exact .inr (.inr ⟨c, am hc, sub c e, sub c e'⟩)
  exact disjoint_of_subset_left rm h

private theorem sep_sub (sub : H.Sub G) (h : DSep G X Y Z) : DSep H X Y Z :=
  ⟨sepDir_sub sub h.1, sepDir_sub sub h.2⟩

-- Cutting the parents of t isolates t in the ancestral moral graph.
private theorem sep_bar (h : t ∉ ancestors G {y}) (roots : ∀ i ∈ X, G i = ∅) :
    DSep (bar G {t}) {t} {y} X := by
  let H := bar G {t}
  let A := ancestors H ({t} ∪ {y} ∪ X)
  have ne : t ≠ y := fun e => h (anc_base (mem_singleton.mpr e))
  have ht : H t = ∅ := by simp [H, bar]
  have sub : H.Sub G := by
    intro i
    unfold H bar
    split <;> simp
  have classify : ∀ i ∈ A, H i = ∅ ∨ i ∈ ancestors G {y} := by
    refine anc_ind (G := H) (S := {t} ∪ {y} ∪ X)
      (fun i => H i = ∅ ∨ i ∈ ancestors G {y}) ?_ ?_
    · intro i hi
      simp only [mem_union, mem_singleton] at hi
      rcases hi with (rfl | rfl) | hi
      · exact .inl ht
      · exact .inr (anc_base (mem_singleton_self _))
      · exact .inl (by simp [H, bar, roots i hi])
    · rintro i j (hi | hi) he
      · simp [hi] at he
      · exact .inr (anc_parent hi (sub i he))
  have noEdge (i : ι) (hi : i ∈ A) : t ∉ H i := by
    intro he
    rcases classify i hi with e | e
    · simp [e] at he
    · exact h (anc_parent e (sub i he))
  have separate (i j : ι) (edge : moralAdj H A i j) : i ≠ t ∧ j ≠ t := by
    obtain ⟨hi, hj, e⟩ := edge
    rcases e with e | e | ⟨c, hc, e, e'⟩
    · exact ⟨by rintro rfl; simp [ht] at e, fun eq => noEdge i hi (eq ▸ e)⟩
    · exact ⟨fun eq => noEdge j hj (eq ▸ e), by rintro rfl; simp [ht] at e⟩
    · exact ⟨fun eq => noEdge c hc (eq ▸ e), fun eq => noEdge c hc (eq ▸ e')⟩
  constructor
  · have onlyT : ∀ i ∈ reach H {t} {y} X, i = t :=
      reach_ind (fun i => i = t) (fun _ hi => mem_singleton.mp (mem_sdiff.mp hi).1) fun i j hi _ he =>
        ((separate i j he).1 hi).elim
    exact disjoint_left.mpr fun i hi hy =>
      ne ((onlyT i hi).symm.trans (mem_singleton.mp (mem_sdiff.mp hy).1))
  · have avoid : ∀ i ∈ reach H {y} {t} X, i ≠ t := by
      refine reach_ind (fun i => i ≠ t) ?_ ?_
      · intro i hi
        exact fun e => ne (e.symm.trans (mem_singleton.mp (mem_sdiff.mp hi).1))
      intro i j _ _ he
      rw [union_comm ({y} : Finset ι) {t}] at he
      exact (separate i j he).2
    exact disjoint_left.mpr fun i hi ht' =>
      avoid i hi (mem_singleton.mp (mem_sdiff.mp ht').1)

-- Starting at t, every ancestor remains reachable after deleting arrows out of t.
private theorem not_anc_of_under (h : DSep (under G {t}) {t} {a} ∅) :
    a ∉ ancestors G {t} := by
  let H := under G {t}
  let S : Finset ι := {t} ∪ {a} ∪ ∅
  have base : t ∈ ancestors H S ∧ t ∈ reach H {t} {a} ∅ :=
    ⟨anc_base (by simp [S]), reach_base (by simp)⟩
  have allAnc : ∀ i ∈ ancestors G {t}, i ∈ ancestors H S ∧ i ∈ reach H {t} {a} ∅ := by
    refine anc_ind (fun i => i ∈ ancestors H S ∧ i ∈ reach H {t} {a} ∅)
      (by simpa using base) ?_
    intro i j hi he
    by_cases e : j = t
    · exact e.symm ▸ base
    have hj : j ∈ H i := mem_sdiff.mpr ⟨he, by simpa using e⟩
    have ha := anc_parent hi.1 hj
    exact ⟨ha, reach_step hi.2 (notMem_empty _) ⟨hi.1, ha, Or.inl hj⟩⟩
  intro ha
  exact disjoint_left.mp h.1 (allAnc a ha).2 (by simp)

end GraphFacts

open Function (update)
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {X D : Finset ι} {v w t y a b : ι}

-- Evaluate the intervention and the observations at the same assignment.
private noncomputable def prob (M : Model G V) (X : Finset ι) (v : ι) (D : Finset ι)
    (z : ∀ i, V i) : ℝ :=
  cond (M.doJoint X z) {v} D z

section Probability
variable (M : Model G V)

private theorem obs (v : ι) (D : Finset ι) (z : ∀ i, V i) :
    prob M ∅ v D z = cond M.joint {v} D z := by
  rw [prob, M.doJoint_empty]

private theorem obs_update (hw : w ≠ v) (hD : w ∉ D) (z : ∀ i, V i) (u : V w) :
    prob M ∅ v D (update z w u) = prob M ∅ v D z := by
  rw [obs, obs]
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by rintro rfl; simp [hw, hD] at hi) _ _

private theorem normalize (hv : v ∉ D) (z : ∀ i, V i) :
    ∑ u : V v, prob M ∅ v D (update z v u) = 1 := by
  simp only [obs]
  apply sum_cond_one _ hv
  simpa only [Model.doJoint_empty] using M.marg_doJoint_pos ∅ D z

private theorem expand_prob (hX : w ∉ X) (hD : w ∉ D) (hne : v ≠ w)
    (z : ∀ i, V i) :
    prob M X v D z =
      ∑ u : V w, prob M X w D (update z w u) *
        prob M X v (insert w D) (update z w u) := by
  have e (u : V w) : M.doJoint X (update z w u) = M.doJoint X z :=
    M.doJoint_congr X fun i hi =>
      Function.update_of_ne (by rintro rfl; exact hX hi) _ _
  simp only [prob, e]
  apply cond_total _ hD hne
  intro u
  rw [← e u]
  exact M.marg_doJoint_pos _ _ _

variable (dc : DoCalculus ι V) (hg : Acyclic G)
include dc hg

private theorem indep (hne : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (hs : DSep G {v} {w} D) (z : ∀ i, V i) :
    prob M ∅ v (insert w D) z = prob M ∅ v D z := by
  rw [Finset.insert_eq]
  exact dc.rule1 G hg M ∅ {v} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hne]) (by simp [hv]) (by simp [hw])
    (by simpa using hs)

private theorem exchange (hne : v ≠ w) (hv : v ∉ X) (hw : w ∉ X)
    (hvD : v ∉ D) (hwD : w ∉ D) (hd : Disjoint X D)
    (hs : DSep (under G {w}) {v} {w} (X ∪ D)) (z : ∀ i, V i) :
    prob M X v (insert w D) z = prob M (X ∪ {w}) v D z := by
  rw [Finset.insert_eq]
  refine dc.rule2 G hg M X {v} {w} D z z (fun _ _ => rfl)
    (by simp [hv]) (by simp [hw]) hd (by simp [hne]) (by simp [hvD])
    (by simp [hwD]) (sep_sub ?_ hs)
  intro i
  unfold under bar
  split <;> simp

private theorem drop_action (hne : v ≠ w) (hv : v ∉ X) (hw : w ∉ X)
    (hn : w ∉ ancestors (bar G X) {v}) (z : ∀ i, V i) :
    prob M (X ∪ {w}) v ∅ z = prob M X v ∅ z := by
  refine dc.rule3 G hg M X {v} {w} ∅ z z (fun _ _ => rfl)
    (by simp [hv]) (by simp [hw]) (by simp) (by simp [hne]) (by simp) (by simp) ?_
  rw [ancestors_empty, sdiff_empty, union_empty]
  exact (sep_bar hn (fun i hi => by simp [bar, hi])).symm

private theorem unconfounded (hne : v ≠ w)
    (hs : DSep (under G {w}) {w} {v} ∅) (z : ∀ i, V i) :
    prob M {w} v ∅ z = prob M ∅ v {w} z := by
  simpa using (exchange M dc hg (X := ∅) (D := ∅) hne (by simp) (by simp)
    (by simp) (by simp) (by simp) (by simpa using hs.symm) z).symm

private theorem no_effect (hne : v ≠ w) (hn : w ∉ ancestors G {v}) (z : ∀ i, V i) :
    prob M {w} v ∅ z = prob M ∅ v ∅ z := by
  simpa using drop_action M dc hg (X := ∅) hne (by simp) (by simp)
    (by simpa using hn) z

end Probability

section Sums
variable (M : Model G V)

private noncomputable def inner (t y a b : ι) (z : ∀ i, V i) : ℝ :=
  ∑ w : V b, prob M ∅ b ∅ (update z b w) *
    ∑ u : V t, prob M ∅ t {a, b} (update (update z b w) t u) *
      prob M ∅ y {t, a} (update (update z b w) t u)

private noncomputable def weight (t a b : ι) (z : ∀ i, V i) : ℝ :=
  ∑ w : V b, prob M ∅ b ∅ (update z b w) * prob M ∅ t {a, b} (update z b w)

private theorem eval_one (Q : Formula ι) (z : ∀ i, V i) :
    (Formula.sum {v} Q).eval M.joint z =
      ∑ u : V v, Q.eval M.joint (update z v u) := by
  change ∑ x ∈ off (insert v ∅) z, Q.eval M.joint x = _
  rw [sum_off_insert (notMem_empty _), off_empty, sum_singleton]

private theorem eval_two (hne : b ≠ a) (Q : Formula ι) (z : ∀ i, V i) :
    (Formula.sum {a, b} Q).eval M.joint z =
      ∑ s : V a, ∑ w : V b, Q.eval M.joint (update (update z a s) b w) := by
  change ∑ x ∈ off (insert a (insert b ∅)) z, Q.eval M.joint x = _
  rw [Finset.insert_comm, sum_off_insert (by simp [hne]), sum_off_insert (notMem_empty _),
    off_empty, sum_singleton]

private theorem eval_shape (r : Fin 4 → ι) (hr : Function.Injective r) (x : ∀ i, V i) :
    (F.map r).eval M.joint x =
      ∑ s : V (r 2), prob M ∅ (r 2) {r 0} (update x (r 2) s) *
        inner M (r 0) (r 1) (r 2) (r 3) (update x (r 2) s) := by
  have hba : r 3 ≠ r 2 := hr.ne (by decide)
  have hbt : r 3 ≠ r 0 := hr.ne (by decide)
  simp only [F, Formula.map, image_insert, image_singleton, image_empty]
  rw [eval_two M hba]
  refine sum_congr rfl fun s _ => ?_
  rw [inner, Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [Formula.eval_mul, eval_one, Formula.eval_prob, ← obs,
    obs_update M hba (show r 3 ∉ ({r 0} : Finset ι) by simp [hbt])]

-- Interchange b and the copy of t, collecting the coefficient of P(y | t',a).
private theorem inner_weight (hbt : b ≠ t) (hba : b ≠ a) (hby : b ≠ y)
    (z : ∀ i, V i) :
    inner M t y a b z =
      ∑ u : V t, weight M t a b (update z t u) * prob M ∅ y {t, a} (update z t u) := by
  unfold inner weight
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun w _ => ?_
  rw [Function.update_comm hbt, obs_update M hby (by simp [hbt, hba] : b ∉ ({t,a} : Finset ι)),
    ← mul_assoc]
  rw [Function.update_comm hbt.symm, obs_update M hbt.symm (notMem_empty _)]

end Sums

section InnerIdentities
variable (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)
include dc hg

-- If y is independent of t given a, both inner distributions just sum to one.
private theorem inner_indep (hyt : y ≠ t) (hya : y ≠ a) (hta : t ≠ a)
    (hbt : b ≠ t) (hba : b ≠ a) (hby : b ≠ y) (hs : DSep G {y} {t} {a})
    (z : ∀ i, V i) :
    inner M t y a b z = prob M ∅ y {a} z := by
  have value (w : V b) (u : V t) :
      prob M ∅ y {t, a} (update (update z b w) t u) = prob M ∅ y {a} z := by
    rw [indep M dc hg hyt (by simp [hya]) (by simp [hta]) hs,
      obs_update M hyt.symm (by simp [hta] : t ∉ ({a} : Finset ι)),
      obs_update M hby (by simp [hba] : b ∉ ({a} : Finset ι))]
  simp only [inner, value, ← Finset.sum_mul,
    normalize M (show t ∉ ({a,b} : Finset ι) by simp [hta, hbt.symm]),
    normalize M (notMem_empty b), one_mul]

-- The two alternatives yield the same conditional treatment weight.
private theorem weight_cond (hta : t ≠ a) (hbt : b ≠ t) (hba : b ≠ a)
    (hs : DSep G {a} {b} ∅ ∨ DSep G {t} {b} {a}) (z : ∀ i, V i) :
    weight M t a b z = prob M ∅ t {a} z := by
  unfold weight
  rcases hs with hs | hs
  · have e (q : ∀ i, V i) : prob M ∅ b ∅ q = prob M ∅ b {a} q :=
      (indep M dc hg hba (notMem_empty _) (notMem_empty _) hs.symm q).symm
    rw [expand_prob M (notMem_empty b) (by simp [hba]) hbt.symm]
    rw [show ({a,b} : Finset ι) = {b,a} from Finset.insert_comm a b ∅]
    simp only [e]
  · have e (q : ∀ i, V i) : prob M ∅ t {a,b} q = prob M ∅ t {a} q := by
      rw [show ({a,b} : Finset ι) = {b,a} from Finset.insert_comm a b ∅]
      exact indep M dc hg hbt.symm (by simp [hta]) (by simp [hba]) hs q
    simp only [e, obs_update M hbt (show b ∉ ({a} : Finset ι) by simp [hba]),
      ← Finset.sum_mul, normalize M (notMem_empty b), one_mul]

private theorem inner_cond (hyt : y ≠ t) (hta : t ≠ a)
    (hbt : b ≠ t) (hba : b ≠ a) (hby : b ≠ y)
    (hs : DSep G {a} {b} ∅ ∨ DSep G {t} {b} {a}) (z : ∀ i, V i) :
    inner M t y a b z = prob M ∅ y {a} z := by
  rw [inner_weight M hbt hba hby, expand_prob M (notMem_empty t) (by simp [hta]) hyt]
  simp only [weight_cond M dc hg hta hbt hba hs]

-- Under t ⟂ a | b the weight instead gives the marginal of t.
private theorem weight_marg (hta : t ≠ a) (hbt : b ≠ t) (hba : b ≠ a)
    (hs : DSep G {t} {a} {b}) (z : ∀ i, V i) :
    weight M t a b z = prob M ∅ t ∅ z := by
  have e (q : ∀ i, V i) : prob M ∅ t {a,b} q = prob M ∅ t {b} q :=
    indep M dc hg hta (by simp [hbt.symm]) (by simp [hba.symm]) hs q
  rw [expand_prob M (notMem_empty b) (notMem_empty b) hbt.symm]
  simp only [weight, e, LawfulSingleton.insert_empty_eq]

private theorem inner_action (hyt : y ≠ t) (hya : y ≠ a) (hta : t ≠ a)
    (hbt : b ≠ t) (hba : b ≠ a) (hby : b ≠ y)
    (hs : DSep G {t} {a} {b}) (ht : DSep (under G {t}) {t} {a} ∅)
    (ha : DSep (under G {a}) {a} {y} {t}) (z : ∀ i, V i) :
    inner M t y a b z = prob M {a} y ∅ z := by
  have e (q : ∀ i, V i) : prob M ∅ y {t,a} q = prob M {a} y {t} q := by
    rw [show ({t,a} : Finset ι) = {a,t} from Finset.insert_comm t a ∅]
    simpa using exchange M dc hg (X := ∅) (D := {t}) hya (by simp) (by simp)
      (by simp [hyt]) (by simp [hta.symm]) (by simp) (by simpa using ha.symm) q
  rw [inner_weight M hbt hba hby,
    expand_prob M (by simp [hta] : t ∉ ({a} : Finset ι)) (notMem_empty t) hyt]
  simp only [weight_marg M dc hg hta hbt hba hs, e,
    no_effect M dc hg hta (not_anc_of_under ht), LawfulSingleton.insert_empty_eq]

end InnerIdentities

section OuterIdentities
variable (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)
include dc hg

private theorem outer_observed (hyt : y ≠ t) (hya : y ≠ a) (hta : t ≠ a)
    (hs : DSep G {y} {t} {a}) (ht : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ i, V i) :
    (∑ s : V a, prob M ∅ a {t} (update x a s) * prob M ∅ y {a} (update x a s)) =
      prob M {t} y ∅ x := by
  rw [unconfounded M dc hg hyt ht,
    expand_prob M (notMem_empty a) (by simp [hta.symm]) hya]
  refine sum_congr rfl fun s _ => ?_
  rw [show ({a,t} : Finset ι) = {t,a} from Finset.insert_comm a t ∅,
    indep M dc hg hyt (by simp [hya]) (by simp [hta]) hs]

private theorem outer_null (hyt : y ≠ t) (hya : y ≠ a) (hta : t ≠ a)
    (hn : t ∉ ancestors G {y}) (hs : DSep G {t} {a} ∅ ∨ DSep G {a} {y} ∅)
    (x : ∀ i, V i) :
    (∑ s : V a, prob M ∅ a {t} (update x a s) * prob M ∅ y {a} (update x a s)) =
      prob M {t} y ∅ x := by
  rw [no_effect M dc hg hyt hn]
  rcases hs with hs | hs
  · have e (z : ∀ i, V i) : prob M ∅ a {t} z = prob M ∅ a ∅ z :=
      indep M dc hg hta.symm (notMem_empty _) (notMem_empty _) hs.symm z
    rw [expand_prob M (notMem_empty a) (notMem_empty a) hya]
    simp only [e, LawfulSingleton.insert_empty_eq]
  · have e (z : ∀ i, V i) : prob M ∅ y {a} z = prob M ∅ y ∅ z :=
      indep M dc hg hya (notMem_empty _) (notMem_empty _) hs.symm z
    simp only [e, obs_update M hya.symm (notMem_empty _), ← Finset.sum_mul,
      normalize M (show a ∉ ({t} : Finset ι) by simp [hta.symm]), one_mul]

private theorem outer_action (hyt : y ≠ t) (hya : y ≠ a) (hta : t ≠ a)
    (hn : t ∉ ancestors (bar G {a}) {y}) (ht : DSep (under G {t}) {t} {a} ∅)
    (ha : DSep (under G {a}) {a} {y} {t}) (x : ∀ i, V i) :
    (∑ s : V a, prob M ∅ a {t} (update x a s) * prob M {a} y ∅ (update x a s)) =
      prob M {t} y ∅ x := by
  have e (z : ∀ i, V i) : prob M {t} y {a} z = prob M {a} y ∅ z := by
    have ex := exchange M dc hg (X := {t}) (D := ∅) hya (by simp [hyt])
      (by simp [hta.symm]) (by simp) (by simp) (by simp) (by simpa using ha.symm) z
    rw [union_comm ({t} : Finset ι) {a}] at ex
    exact ex.trans (drop_action M dc hg hyt (by simp [hya]) (by simp [hta]) hn z)
  rw [expand_prob M (by simp [hta.symm] : a ∉ ({t} : Finset ι)) (notMem_empty a) hya]
  simp only [LawfulSingleton.insert_empty_eq, unconfounded M dc hg hta.symm ht, e]

end OuterIdentities

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hg r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have hbt : r 3 ≠ r 0 := hr.ne (by decide)
  have hba : r 3 ≠ r 2 := hr.ne (by decide)
  have hby : r 3 ≠ r 1 := hr.ne (by decide)
  specialize dc n card
  rw [eval_shape M r hr, M.effect_eq_cond hg]
  change _ = prob M {r 0} (r 1) ∅ x
  rcases hc with ⟨hs, ht⟩ | ⟨hn, hs, hb⟩ | ⟨hs, hn, ht, ha⟩
  · simp only [inner_indep M dc hg hyt hya hta hbt hba hby hs]
    exact outer_observed M dc hg hyt hya hta hs ht x
  · simp only [inner_cond M dc hg hyt hta hbt hba hby hb]
    exact outer_null M dc hg hyt hya hta hn hs x
  · simp only [inner_action M dc hg hyt hya hta hbt hba hby hs ht ha]
    exact outer_action M dc hg hyt hya hta hn ht ha x

end IdTheory.Discovered.Shape52

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape52.F IdTheory.Discovered.Shape52.C :=
  IdTheory.Discovered.Shape52.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape52.F IdTheory.Discovered.Shape52.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape52.sufficient

#print axioms IdTheory.Discovered.Shape52.sufficient
