import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape24

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {T} | {A} in G) ∨ ({B} ⊥ {Y} | {T, A} in G))) ∨ (({T} ⊥ {Y} | {A, B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar A,T]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [0] [2]) (.dsep ⟨[], []⟩ [3] [1] [0, 2]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[2, 0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [3] [0]))))))
section GraphLemmas

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G H : Graph ι}
  {X Y Z : Finset ι} {t a b : ι}

omit [Fintype ι] [DecidableEq ι] in
private lemma iter_subset {f g : Finset ι → Finset ι}
    (h : ∀ S R, S ⊆ R → f S ⊆ g R) (h₀ : X ⊆ Y) (n : ℕ) :
    f^[n] X ⊆ g^[n] Y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

omit [Fintype ι] [DecidableEq ι] in
private lemma iter_bound {f : Finset ι → Finset ι}
    (h : ∀ S, S ⊆ Y → f S ⊆ Y) (h₀ : X ⊆ Y) (n : ℕ) :
    f^[n] X ⊆ Y := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

private lemma par_ext (G : Graph ι) (S : Finset ι) : S ⊆ addParents G S :=
  fun _ hi => mem_union_left _ hi

private lemma par_mem {S : Finset ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ G i) :
    j ∈ addParents G S :=
  mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private lemma anc_self (G : Graph ι) (X : Finset ι) : X ⊆ ancestors G X := by
  unfold ancestors
  induction Fintype.card ι with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (par_ext _ _)

private lemma anc_closed (G : Graph ι) (X : Finset ι) :
    ∀ i ∈ ancestors G X, G i ⊆ ancestors G X := by
  have growth (n : ℕ) : let S := (addParents G)^[n] X;
    addParents G S = S ∨ n ≤ S.card := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inl (congrArg (addParents G) h)
      by_cases he : addParents G ((addParents G)^[n] X) = (addParents G)^[n] X
      · exact Or.inl (congrArg (addParents G) he)
      exact Or.inr (Nat.lt_of_le_of_lt h (card_lt_card
        ⟨par_ext _ _, fun hsub => he (Subset.antisymm hsub (par_ext _ _))⟩))
  have fix : addParents G (ancestors G X) = ancestors G X := by
    rcases growth (Fintype.card ι) with h | h
    · exact h
    by_contra hn
    have lt := card_lt_card (show ancestors G X ⊂ addParents G (ancestors G X) from
      ⟨par_ext _ _, fun hs => hn (Subset.antisymm hs (par_ext _ _))⟩)
    exact (Nat.not_lt_of_ge (card_le_univ _)) (Nat.lt_of_le_of_lt h lt)
  intro i hi j hj
  exact fix ▸ (par_mem hi hj : j ∈ addParents G (ancestors G X))

private lemma anc_sub (hG : H.Sub G) (h : X ⊆ Y) :
    ancestors H X ⊆ ancestors G Y := by
  apply iter_subset _ h
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact par_ext _ _ (hs hj)
  obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
  exact par_mem (hs hi) (hG i he)

private lemma dir_sub (hG : H.Sub G) (h : DSepDir G X Y Z) : DSepDir H X Y Z := by
  have ha := anc_sub hG (Subset.rfl : X ∪ Y ∪ Z ⊆ X ∪ Y ∪ Z)
  apply Finset.disjoint_of_subset_left _ h
  apply iter_subset _ Subset.rfl
  intro S R hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hs hj)
  obtain ⟨_, hz, i, hi, hiA, hjA, he⟩ := mem_filter.mp hj
  refine mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, hz, i, hs hi, ha hiA, ha hjA, ?_⟩)
  rcases he with he | he | ⟨c, hc, hi', hj'⟩
  · exact Or.inl (hG _ he)
  · exact Or.inr (Or.inl (hG _ he))
  · exact Or.inr (Or.inr ⟨c, ha hc, hG c hi', hG c hj'⟩)

private lemma sep_sub (hG : H.Sub G) (h : DSep G X Y Z) : DSep H X Y Z :=
  ⟨dir_sub hG h.1, dir_sub hG h.2⟩

-- Unconditional separation puts every ancestor of X outside Y.
private lemma anc_disjoint (h : DSep G X Y ∅) : Disjoint (ancestors G X) Y := by
  have hd := h.1
  simp only [DSepDir, sdiff_empty, union_empty] at hd
  let D := ancestors G (X ∪ Y)
  have hx : X ⊆ D := Subset.trans subset_union_left (anc_self _ _)
  have step (S : Finset ι) (hs : S ⊆ D) : addParents G S ⊆ D := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    exact anc_closed _ _ _ (hs hi) he
  apply Finset.disjoint_of_subset_left _ hd
  unfold ancestors
  change (addParents G)^[Fintype.card ι] X ⊆ (addNeighbours G D ∅)^[Fintype.card ι] X
  generalize Fintype.card ι = n
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact mem_union_left _ (ih hj)
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    have hiD := iter_bound step hx n hi
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, notMem_empty _, i, ih hi, hiD, anc_closed _ _ _ hiD he, Or.inl he⟩)

-- A parent-closed set avoiding t is separated from t after intervening on t.
private lemma sep_root {D : Finset ι} (hX : X ⊆ D) (ht : t ∉ D)
    (hc : ∀ i ∈ D, G i ⊆ D) : DSep (bar G {t}) X {t} ∅ := by
  let K := bar G {t}
  let A := ancestors K (insert t X)
  have hp (i : ι) (hi : i ∈ insert t D) : K i ⊆ D := by
    by_cases he : i = t
    · simp [K, bar, he]
    simpa [K, bar, he] using hc i ((mem_insert.mp hi).resolve_left he)
  have ha : A ⊆ insert t D := by
    apply iter_bound _ (insert_subset_insert t hX)
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
    exact mem_insert_of_mem (hp i (hs hi) he)
  have adj (i j : ι) (h : moralAdj K A i j) : i ∈ D ∧ j ∈ D := by
    have he (u v : ι) (hu : u ∈ A) (hv : v ∈ K u) : u ∈ D ∧ v ∈ D := by
      refine ⟨(mem_insert.mp (ha hu)).resolve_left ?_, hp u (ha hu) hv⟩
      intro hut
      simp [K, bar, hut] at hv
    rcases h with ⟨hi, hj, h | h | ⟨c, hca, hi', hj'⟩⟩
    · exact he i j hi h
    · exact (he j i hj h).symm
    · exact ⟨hp c (ha hca) hi', hp c (ha hca) hj'⟩
  have hd : Disjoint D {t} := disjoint_singleton_right.mpr ht
  simp only [DSep, DSepDir, union_empty, sdiff_empty, union_singleton, ← insert_eq]
  constructor
  · apply Finset.disjoint_of_subset_left _ hd
    apply iter_bound _ hX
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, _, i, _, he⟩ := mem_filter.mp hj
    exact (adj i j he).2
  · apply Finset.disjoint_of_subset_left _ (Finset.disjoint_of_subset_right hX hd.symm)
    apply iter_bound _ Subset.rfl
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, _, i, hi, he⟩ := mem_filter.mp hj
    exact (disjoint_left.mp hd (adj i j he).1 (hs hi)).elim

private lemma sep_reverse (h : DSep (under G {t}) {t} {a} ∅) :
    DSep (bar G {a}) {t} {a} ∅ := by
  let D := ancestors (under G {t}) {t}
  have ht : {t} ⊆ D := anc_self _ _
  refine sep_root ht (disjoint_singleton_right.mp (anc_disjoint h)) ?_
  intro i hi j hj
  by_cases hjt : j ∈ ({t} : Finset ι)
  · exact ht hjt
  exact anc_closed (under G {t}) {t} i hi (mem_sdiff.mpr ⟨hj, hjt⟩)

private lemma sep_pair (ha : DSep G {t} {a} ∅)
    (hb : DSep (bar G {a,t}) {t} {b} ∅) : DSep (bar G {t}) {a,b} {t} ∅ := by
  let U := ancestors G {a}
  let W := ancestors (bar G {a,t}) {b}
  have hu : t ∉ U := disjoint_singleton_right.mp (anc_disjoint ha.symm)
  have hw : t ∉ W := disjoint_singleton_right.mp (anc_disjoint hb.symm)
  have hau : a ∈ U := anc_self G {a} (mem_singleton_self a)
  have hbw : b ∈ W := anc_self _ {b} (mem_singleton_self b)
  refine sep_root (D := U ∪ W) ?_ (by simp [hu, hw]) ?_
  · exact insert_subset (mem_union_left _ hau) (singleton_subset_iff.mpr (mem_union_right _ hbw))
  intro i hi j hj
  by_cases hiu : i ∈ U
  · exact mem_union_left _ (anc_closed G {a} i hiu hj)
  have hiw := (mem_union.mp hi).resolve_left hiu
  have ine : i ∉ ({a,t} : Finset ι) := by
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun e => hiu (e.symm ▸ hau), fun e => hw (e ▸ hiw)⟩
  exact mem_union_right _ (anc_closed (bar G {a,t}) {b} i hiw (by simpa [bar, ine] using hj))

-- Conditioning on a parentless vertex cannot open a connection.
private lemma dir_given_root (ha : G a = ∅) (h : DSepDir G X Y ∅) :
    DSepDir G X Y {a} := by
  let D := ancestors G (X ∪ Y)
  let E := ancestors G (X ∪ Y ∪ {a})
  have he : E ⊆ insert a D := by
    apply iter_bound _ (by rw [union_singleton]; exact insert_subset_insert _ (anc_self _ _))
    intro S hs j hj
    rcases mem_union.mp hj with hj | hj
    · exact hs hj
    obtain ⟨_, i, hi, hij⟩ := mem_filter.mp hj
    rcases mem_insert.mp (hs hi) with rfl | hiD
    · simp [ha] at hij
    exact mem_insert_of_mem (anc_closed _ _ i hiD hij)
  have adj (i j : ι) (hi : i ∉ ({a} : Finset ι)) (hj : j ∉ ({a} : Finset ι))
      (e : moralAdj G E i j) : moralAdj G D i j := by
    refine ⟨(mem_insert.mp (he e.1)).resolve_left (by simpa using hi),
      (mem_insert.mp (he e.2.1)).resolve_left (by simpa using hj), ?_⟩
    rcases e.2.2 with e | e | ⟨c, hc, hi', hj'⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    rcases mem_insert.mp (he hc) with rfl | hcD
    · simp [ha] at hi'
    exact Or.inr (Or.inr ⟨c, hcD, hi', hj'⟩)
  have hr (n : ℕ) : (addNeighbours G E {a})^[n] (X \ {a}) ⊆
      ((addNeighbours G D ∅)^[n] X) \ {a} := by
    induction n with
    | zero => exact Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨hm, hn⟩ := mem_sdiff.mp (ih hj)
        exact mem_sdiff.mpr ⟨mem_union_left _ hm, hn⟩
      obtain ⟨_, hj', i, hi, e⟩ := mem_filter.mp hj
      obtain ⟨hm, hn⟩ := mem_sdiff.mp (ih hi)
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, notMem_empty _, i, hm, adj i j hn hj' e⟩), hj'⟩
  simp only [DSepDir, sdiff_empty, union_empty] at h
  exact Finset.disjoint_of_subset_left (Subset.trans (hr _) sdiff_subset)
    (Finset.disjoint_of_subset_right sdiff_subset h)

private lemma sep_given_root (ha : G a = ∅) (h : DSep G X Y ∅) : DSep G X Y {a} :=
  ⟨dir_given_root ha h.1, dir_given_root ha h.2⟩

end GraphLemmas

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
  {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  (M : Model G V) {X S D : Finset ι} {t y a b w : ι}

open Function (update)

-- X is the intervention, S the event, and D the observations.
private def pr (X S D : Finset ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) S D z

private lemma pr_const (hw : w ∉ X) (hs : w ∉ S) (hd : w ∉ D)
    (z : ∀ j, V j) (u : V w) :
    pr M X S D (update z w u) = pr M X S D z := by
  unfold pr
  rw [M.doJoint_congr X (x0 := update z w u) (x0' := z)
    (fun i hi => Function.update_of_ne (by rintro rfl; exact hw hi) _ _)]
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by rintro rfl; simp [hs, hd] at hi) _ _

private lemma pr_norm (hw : w ∉ X) (hd : w ∉ D) (z : ∀ j, V j) :
    ∑ u : V w, pr M X {w} D (update z w u) = 1 := by
  have h (u : V w) : M.doJoint X (update z w u) = M.doJoint X z :=
    M.doJoint_congr X fun i hi => Function.update_of_ne (by rintro rfl; exact hw hi) _ _
  simp only [pr, h]
  exact sum_cond_one _ hd z (M.marg_doJoint_pos X D z)

private lemma pr_chain (X S D : Finset ι) (w : ι) (z : ∀ j, V j) :
    pr M X {w} D z * pr M X S (insert w D) z = pr M X (insert w S) D z := by
  simp only [pr, cond, singleton_union, union_insert, insert_union]
  rw [div_mul_div_comm, mul_comm (marg _ D z), mul_div_mul_left _ _
    (M.marg_doJoint_pos X (insert w D) z).ne']

-- Total probability for a set S, including the joint event {a,b}.
private lemma pr_total (hw : w ∉ X) (hs : w ∉ S) (hd : w ∉ D) (z : ∀ j, V j) :
    pr M X S D z =
      ∑ u : V w, pr M X {w} D (update z w u) *
        pr M X S (insert w D) (update z w u) := by
  have hx (u : V w) : M.doJoint X (update z w u) = M.doJoint X z :=
    M.doJoint_congr X fun i hi => Function.update_of_ne (by rintro rfl; exact hw hi) _ _
  have hD (u : V w) : marg (M.doJoint X z) D (update z w u) = marg (M.doJoint X z) D z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hd hi) _ _
  simp only [pr_chain]
  simp only [pr, cond, hx, hD, insert_union]
  rw [← Finset.sum_div, sum_marg_insert _ (by simp [hs, hd])]

private lemma sum_single (w : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {w} x, f z = ∑ u : V w, f (update x w u) := by
  rw [← LawfulSingleton.insert_empty_eq, sum_off_insert (notMem_empty _), off_empty,
    Finset.sum_singleton]

private lemma sum_pair (hab : a ≠ b) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {a,b} x, f z = ∑ u : V a, ∑ v : V b, f (update (update x a u) b v) := by
  rw [pair_comm a b, sum_off_insert (by simp [hab.symm] : b ∉ ({a} : Finset ι)),
    sum_single]

private def avg (t a b : ι) (z : ∀ j, V j) : ℝ :=
  ∑ u : V t, pr M ∅ {b} {t,a} (update z t u) * pr M ∅ {t} ∅ (update z t u)

private def expr (t y a b : ι) (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off {a,b} x, pr M ∅ {a} {t} z *
    (pr M ∅ {y} {t,a,b} z * avg M t a b z)

private lemma avg_norm (hbt : b ≠ t) (hba : b ≠ a) (z : ∀ j, V j) :
    ∑ v : V b, avg M t a b (update z b v) = 1 := by
  unfold avg
  rw [Finset.sum_comm]
  have ht (u : V t) (v : V b) :
      pr M ∅ {t} ∅ (update (update z t u) b v) = pr M ∅ {t} ∅ (update z t u) :=
    pr_const M (notMem_empty _) (by simp [hbt]) (notMem_empty _) _ _
  simp only [Function.update_comm hbt, ht, ← Finset.sum_mul,
    pr_norm M (w := b) (X := ∅) (D := {t,a}) (notMem_empty _) (by simp [hbt, hba]), one_mul]
  exact pr_norm M (notMem_empty _) (notMem_empty _) z

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
private lemma obs_drop (hyw : y ≠ w) (hy : y ∉ D) (hw : w ∉ D)
    (h : DSep G {y} {w} D) (z : ∀ j, V j) :
    pr M ∅ {y} (insert w D) z = pr M ∅ {y} D z := by
  have e := dc.rule1 G hG M ∅ {y} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hyw]) (by simp [hy]) (by simp [hw])
    (by simpa only [bar_empty, empty_union] using h)
  simpa only [pr, singleton_union] using e

include dc hG in
private lemma obs_do (hyw : y ≠ w) (hy : y ∉ D) (hw : w ∉ D)
    (h : DSep (under G {w}) {y} {w} D) (z : ∀ j, V j) :
    pr M ∅ {y} (insert w D) z = pr M {w} {y} D z := by
  have e := dc.rule2 G hG M ∅ {y} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hyw]) (by simp [hy]) (by simp [hw])
    (by simpa only [bar_empty, empty_union] using h)
  simpa only [pr, singleton_union, empty_union] using e

include dc hG in
private lemma do_drop (hw : w ∉ S) (h : DSep (bar G {w}) S {w} ∅) (z : ∀ j, V j) :
    pr M {w} S ∅ z = pr M ∅ S ∅ z := by
  have e := dc.rule3 G hG M ∅ S {w} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hw]) (by simp) (by simp)
    (by simpa only [bar_empty, ancestors_empty, sdiff_empty, empty_union] using h)
  simpa only [pr, empty_union] using e

omit [Fintype ι] in
private lemma triple (b t a : ι) : insert b ({t,a} : Finset ι) = {t,a,b} := by
  rw [insert_comm b t, pair_comm b a]

-- Both alternatives in the first branch give the same sum over b.
include dc hG in
private lemma observed_inner (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h : DSep G {b} {t} {a} ∨ DSep G {b} {y} {t,a}) (z : ∀ j, V j) :
    ∑ v : V b, pr M ∅ {y} {t,a,b} (update z b v) * avg M t a b (update z b v) =
      pr M ∅ {y} {t,a} z := by
  rcases h with h | h
  · have hav (q : ∀ j, V j) : avg M t a b q = pr M ∅ {b} {t,a} q := by
      have drop := obs_drop M dc hG htb.symm (by simp [hab.symm]) (by simp [hta]) h
      have fix (u : V t) : pr M ∅ {b} {a} (update q t u) = pr M ∅ {b} {a} q :=
        pr_const M (notMem_empty _) (by simp [htb]) (by simp [hta]) _ _
      unfold avg
      simp only [drop, fix, ← Finset.mul_sum]
      rw [pr_norm M (notMem_empty _) (notMem_empty _), mul_one]
    rw [pr_total M (w := b) (notMem_empty _) (by simp [hyb.symm])
      (by simp [htb.symm, hab.symm]) z]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [hav, triple b t a, mul_comm]
  · have drop := obs_drop M dc hG hyb (by simp [hty.symm, hya])
      (by simp [htb.symm, hab.symm]) h.symm
    have fix (v : V b) : pr M ∅ {y} {t,a,b} (update z b v) = pr M ∅ {y} {t,a} z := by
      rw [← triple, drop]
      exact pr_const M (notMem_empty _) (by simp [hyb.symm])
        (by simp [htb.symm, hab.symm]) _ _
    simp only [fix, ← Finset.mul_sum, avg_norm M htb.symm hab.symm, mul_one]

include dc hG in
private lemma observed_branch (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hy : DSep (under G {t}) {t} {y} ∅)
    (h : DSep G {b} {t} {a} ∨ DSep G {b} {y} {t,a}) (x : ∀ j, V j) :
    expr M t y a b x = pr M {t} {y} ∅ x := by
  have e : pr M ∅ {y} {t} x = pr M {t} {y} ∅ x :=
    obs_do M dc hG hty.symm (notMem_empty _) (notMem_empty _) hy.symm x
  rw [← e, pr_total M (w := a) (notMem_empty _) (by simp [hya.symm]) (by simp [hta.symm])]
  unfold expr
  rw [sum_pair hab]
  refine Finset.sum_congr rfl fun u _ => ?_
  have fix (v : V b) : pr M ∅ {a} {t} (update (update x a u) b v) =
      pr M ∅ {a} {t} (update x a u) :=
    pr_const M (notMem_empty _) (by simp [hab.symm]) (by simp [htb.symm]) _ _
  simp only [fix, ← Finset.mul_sum, observed_inner M dc hG hty hta htb hya hyb hab h]
  rw [pair_comm a t]

-- With t and a independent, the whole pair has its observational law.
include dc hG in
private lemma independent_weight (hta : t ≠ a) (htb : t ≠ b)
    (ha : DSep G {t} {a} ∅) (hb : DSep (bar G {a,t}) {t} {b} ∅) (z : ∀ j, V j) :
    pr M {t} {a,b} ∅ z = pr M ∅ {a} {t} z * avg M t a b z := by
  have hdrop (q : ∀ j, V j) : pr M ∅ {a} {t} q = pr M ∅ {a} ∅ q :=
    obs_drop M dc hG hta.symm (notMem_empty _) (notMem_empty _) ha.symm q
  have hconst (u : V t) : pr M ∅ {a} {t} (update z t u) = pr M ∅ {a} {t} z := by
    rw [hdrop, hdrop]
    exact pr_const M (notMem_empty _) (by simp [hta]) (notMem_empty _) _ _
  rw [do_drop M dc hG (by simp [hta, htb]) (sep_pair ha hb),
    pr_total M (w := t) (notMem_empty _) (by simp [hta, htb]) (notMem_empty _),
    avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LawfulSingleton.insert_empty_eq, ← pr_chain M ∅ {b} {t} a, hconst, pair_comm a t]
  ring

include dc hG in
private lemma mediated_weight (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (ha : DSep (under G {t}) {t} {a} ∅)
    (hb : DSep (bar G {a,t}) {t} {b} ∅)
    (hab' : DSep (under G {a}) {a} {b} {t}) (z : ∀ j, V j) :
    pr M {t} {a,b} ∅ z = pr M ∅ {a} {t} z * avg M t a b z := by
  have hA : pr M ∅ {a} {t} z = pr M {t} {a} ∅ z :=
    obs_do M dc hG hta.symm (notMem_empty _) (notMem_empty _) ha.symm z
  have hsub : (under (bar G {t}) {a}).Sub (under G {a}) := by
    intro i
    by_cases hi : i = t
    · simp [under, bar, hi]
    simp [under, bar, hi]
  have hAB : pr M {t} {b} {a} z = pr M {t,a} {b} ∅ z := by
    have e := dc.rule2 G hG M {t} {b} {a} ∅ z z (fun _ _ => rfl)
      (by simp [htb]) (by simp [hta]) (by simp) (by simp [hab.symm])
      (by simp) (by simp) (by simpa only [union_empty] using sep_sub hsub hab'.symm)
    simpa only [pr, union_empty, singleton_union] using e
  have hB : pr M {t,a} {b} ∅ z = pr M {a} {b} ∅ z := by
    have ebar : bar (bar G {a}) {t} = bar G {a,t} := by
      funext i
      by_cases hi : i = t <;> simp [bar, hi]
    have e := dc.rule3 G hG M {a} {b} {t} ∅ z z (fun _ _ => rfl)
      (by simp [hab]) (by simp [hta.symm]) (by simp) (by simp [htb.symm])
      (by simp) (by simp) (by
        rw [ancestors_empty, sdiff_empty, ebar, union_empty]
        exact sep_given_root (by simp [bar]) hb.symm)
    simpa only [pr, singleton_union, pair_comm a t] using e
  rw [← pr_chain M {t} {b} ∅ a, LawfulSingleton.insert_empty_eq, hA, hAB, hB]
  congr 1
  rw [pr_total M (w := t) (by simp [hta]) (by simp [htb]) (notMem_empty _)]
  unfold avg
  refine Finset.sum_congr rfl fun u _ => ?_
  have hc := obs_do M dc hG hab.symm (by simp [htb.symm]) (by simp [hta.symm])
    hab'.symm (update z t u)
  rw [pair_comm a t] at hc
  rw [do_drop M dc hG (by simp [hta.symm]) (sep_reverse ha),
    LawfulSingleton.insert_empty_eq, ← hc, mul_comm]

private lemma pair_total (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) (x : ∀ j, V j) :
    pr M {t} {y} ∅ x = ∑ z ∈ off {a,b} x,
      pr M {t} {a,b} ∅ z * pr M {t} {y} {a,b} z := by
  rw [sum_pair hab, pr_total M (w := a) (by simp [hta.symm]) (by simp [hya.symm])
    (notMem_empty _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [LawfulSingleton.insert_empty_eq, pr_total M (w := b) (S := {y}) (by simp [htb.symm])
    (by simp [hyb.symm]) (by simp [hab.symm]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← pr_chain M {t} {b} ∅ a, LawfulSingleton.insert_empty_eq,
    pr_const M (w := b) (X := {t}) (S := {a}) (D := ∅)
      (by simp [htb.symm]) (by simp [hab.symm]) (notMem_empty _),
    pair_comm b a, mul_assoc]

include dc hG in
private lemma adjusted_branch (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hy : DSep (under G {t}) {t} {y} {a,b})
    (hb : DSep (bar G {a,t}) {t} {b} ∅)
    (h : DSep G {t} {a} ∅ ∨
      (DSep (under G {t}) {t} {a} ∅ ∧ DSep (under G {a}) {a} {b} {t}))
    (x : ∀ j, V j) : expr M t y a b x = pr M {t} {y} ∅ x := by
  rw [pair_total M hta htb hya hyb hab]
  unfold expr
  refine Finset.sum_congr rfl fun z _ => ?_
  have weight : pr M {t} {a,b} ∅ z = pr M ∅ {a} {t} z * avg M t a b z := by
    rcases h with ha | ⟨ha, hab'⟩
    · exact independent_weight M dc hG hta htb ha hb z
    · exact mediated_weight M dc hG hta htb hab ha hb hab' z
  rw [weight, obs_do M dc hG hty.symm (by simp [hya, hyb]) (by simp [hta, htb]) hy.symm]
  ring

private lemma eval_expr {n : ℕ} {G : Graph (Fin n)}
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (N : Model G V) (r : Fin 4 → Fin n) (x : ∀ j, V j) :
    (F.map r).eval N.joint x = expr N (r 0) (r 1) (r 2) (r 3) x := by
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, expr, avg, pr,
    Model.doJoint_empty, ← off.eq_def, sum_single]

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
  rw [eval_expr, M.effect_eq_cond hG]
  rcases hc with ⟨hy, h⟩ | ⟨hy, hb, h⟩
  · exact observed_branch M (dc n card) hG hty hta htb hya hyb hab hy h x
  · exact adjusted_branch M (dc n card) hG hty hta htb hya hyb hab hy hb h x

end IdTheory.Discovered.Shape24

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape24.F IdTheory.Discovered.Shape24.C :=
  IdTheory.Discovered.Shape24.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape24.F IdTheory.Discovered.Shape24.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape24.sufficient

#print axioms IdTheory.Discovered.Shape24.sufficient
