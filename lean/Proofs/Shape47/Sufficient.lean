import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape47

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) (sum_{t} P(t | a) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 3}))))))

/-- The criterion: ((({T} ⊥ {A} | {} in G) ∧ ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G[bar B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [2] []) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0]))) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0]))))) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], [0]⟩ [0] [1] [])))
section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {S X Y Z A : Finset ι} {i j : ι}

-- The two searches in the definition of d-separation only add vertices.
-- At the cardinality bound the search set must be closed.
private theorem closed_search (f : Finset ι → Finset ι) (ext : ∀ R, R ⊆ f R)
    (S : Finset ι) :
    f (f^[Fintype.card ι] S) ⊆ f^[Fintype.card ι] S := by
  have growth : ∀ n : ℕ, ¬ f (f^[n] S) ⊆ f^[n] S → n < (f (f^[n] S)).card := by
    intro n
    induction n with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _) (card_lt_card ⟨ext _, h⟩)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have prev : ¬ f (f^[n] S) ⊆ f^[n] S := by
        intro hs
        have eq := Subset.antisymm hs (ext _)
        apply h
        rw [eq]
        exact hs
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih prev)) (card_lt_card ⟨ext _, h⟩)
  by_contra h
  exact (Nat.not_lt_of_ge (card_le_univ _)) (growth _ h)

omit [Fintype ι] [DecidableEq ι] in
private theorem search_start (f : Finset ι → Finset ι) (ext : ∀ R, R ⊆ f R)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (ext _)

private theorem anc_start (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  search_start (addParents G) (fun _ => subset_union_left) S _

private theorem anc_parent (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S :=
  closed_search (addParents G) (fun _ => subset_union_left) S
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩))

private theorem anc_ind (P : ι → Prop) (start : ∀ k ∈ S, P k)
    (step : ∀ k l, P k → l ∈ G k → P l) : ∀ k ∈ ancestors G S, P k := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro k hk
    rcases mem_union.mp hk with h | h
    · exact ih k h
    · obtain ⟨l, hl, he⟩ := (mem_filter.mp h).2
      exact step l k (ih l hl) he

private def reach (G : Graph ι) (A Z X : Finset ι) :=
  (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)

private theorem reach_start (G : Graph ι) (A Z X : Finset ι) :
    X \ Z ⊆ reach G A Z X :=
  search_start (addNeighbours G A Z) (fun _ => subset_union_left) _ _

private theorem reach_adj (hi : i ∈ reach G A Z X) (hj : j ∉ Z)
    (he : moralAdj G A i j) : j ∈ reach G A Z X :=
  closed_search (addNeighbours G A Z) (fun _ => subset_union_left) (X \ Z)
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, he⟩))

private theorem reach_ind (P : ι → Prop) (start : ∀ k ∈ X \ Z, P k)
    (step : ∀ k l, P k → l ∉ Z → moralAdj G A k l → P l) :
    ∀ k ∈ reach G A Z X, P k := by
  unfold reach
  generalize Fintype.card ι = n
  induction n with
  | zero => exact start
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro k hk
    rcases mem_union.mp hk with h | h
    · exact ih k h
    · obtain ⟨hz, l, hl, he⟩ := (mem_filter.mp h).2
      exact step l k (ih l hl) hz he

private theorem dir_sub (sub : G.Sub H) (h : DSepDir H X Y Z) : DSepDir G X Y Z := by
  let S := X ∪ Y ∪ Z
  have ha : ancestors G S ⊆ ancestors H S := by
    intro k hk
    exact anc_ind (G := G) (S := S) (fun l => l ∈ ancestors H S)
      (fun _ hl => anc_start H S hl)
      (fun l _ hl he => anc_parent hl (sub l he)) k hk
  apply disjoint_of_subset_left _ h
  intro k hk
  refine reach_ind (G := G) (A := ancestors G S) (X := X) (Z := Z)
    (fun l => l ∈ reach H (ancestors H S) Z X)
    (fun _ hl => reach_start H _ _ _ hl) ?_ k hk
  rintro u v hu hv ⟨hua, hva, he⟩
  refine reach_adj hu hv ⟨ha hua, ha hva, ?_⟩
  rcases he with h1 | h2 | ⟨c, hc, h1, h2⟩
  · exact Or.inl (sub u h1)
  · exact Or.inr (Or.inl (sub v h2))
  · exact Or.inr (Or.inr ⟨c, ha hc, sub c h1, sub c h2⟩)

private theorem sep_sub (sub : G.Sub H) (h : DSep H X Y Z) : DSep G X Y Z :=
  ⟨dir_sub sub h.1, dir_sub sub h.2⟩

-- Every ancestor of t is reachable from t even after cutting the arrows out of t.
private theorem not_anc_under {t b : ι} (h : DSep (under G {t}) {t} {b} ∅) :
    b ∉ ancestors G {t} := by
  let H := under G {t}
  let S : Finset ι := {t} ∪ {b} ∪ ∅
  let A := ancestors H S
  let R := reach H A ∅ {t}
  have ht : t ∈ A ∧ t ∈ R := ⟨anc_start H S (by simp [S]),
    reach_start H A ∅ {t} (by simp)⟩
  intro hb
  have hb' : b ∈ A ∧ b ∈ R := by
    refine anc_ind (G := G) (S := {t}) (fun k => k ∈ A ∧ k ∈ R) ?_ ?_ b hb
    · simpa using ht
    rintro k l ⟨hk, hr⟩ he
    by_cases hl : l = t
    · exact hl.symm ▸ ht
    have he' : l ∈ H k := mem_sdiff.mpr ⟨he, by simp [hl]⟩
    have hl' : l ∈ A := anc_parent hk he'
    exact ⟨hl', reach_adj hr (notMem_empty _) ⟨hk, hl', Or.inl he'⟩⟩
  exact disjoint_left.mp h.1 hb'.2 (by simp)

-- In the twice-mutilated graph, t has no parent and no child in the
-- relevant ancestral set. It is therefore isolated after moralization.
private theorem sep_nonancestor {t y : ι} (hne : t ≠ y)
    (hna : t ∉ ancestors (bar G X) {y}) :
    DSep (bar (bar G X) {t}) {y} {t} X := by
  let H := bar G X
  let K := bar H {t}
  let S : Finset ι := {y} ∪ {t} ∪ X
  let A := ancestors K S
  have root : ∀ k, k = t ∨ k ∈ X → K k = ∅ := by
    rintro k (rfl | hk)
    · simp [K, bar]
    · simp [K, H, bar, hk]
  have child : ∀ k ∈ A, t ∉ K k := by
    have ha : ∀ k ∈ A, (k = t ∨ k ∈ X) ∨ k ∈ ancestors H {y} := by
      refine anc_ind (G := K) (S := S) _ ?_ ?_
      · intro k hk
        simp only [S, mem_union, mem_singleton] at hk
        rcases hk with (rfl | h) | h
        · exact Or.inr (anc_start H _ (mem_singleton_self _))
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
      · rintro k l (hk | hk) he
        · rw [root k hk] at he
          exact (notMem_empty _ he).elim
        · apply Or.inr
          apply anc_parent hk
          unfold K bar at he
          split at he
          · exact (notMem_empty _ he).elim
          · exact he
    intro k hk ht
    rcases ha k hk with h | h
    · rw [root k h] at ht
      exact notMem_empty _ ht
    apply hna
    apply anc_parent h
    unfold K bar at ht
    split at ht
    · exact (notMem_empty _ ht).elim
    · exact ht
  have iso : ∀ k l, moralAdj K A k l → k ≠ t ∧ l ≠ t := by
    rintro k l ⟨hk, hl, he⟩
    have empty : K t = ∅ := root _ (Or.inl rfl)
    rcases he with he | he | ⟨c, hc, h1, h2⟩
    · constructor
      · rintro rfl
        rw [empty] at he
        exact notMem_empty _ he
      · rintro rfl
        exact child k hk he
    · constructor
      · rintro rfl
        exact child l hl he
      · rintro rfl
        rw [empty] at he
        exact notMem_empty _ he
    · exact ⟨fun eq => child c hc (eq ▸ h1), fun eq => child c hc (eq ▸ h2)⟩
  constructor
  · change Disjoint (reach K A X {y}) ({t} \ X)
    refine disjoint_left.mpr (fun k hk ht => ?_)
    have hn := reach_ind (G := K) (A := A) (Z := X) (X := {y}) (fun i => i ≠ t)
      (fun i hi => (mem_singleton.mp (mem_sdiff.mp hi).1).symm ▸ hne.symm)
      (fun i j _ _ he => (iso i j he).2) k hk
    exact hn (mem_singleton.mp (mem_sdiff.mp ht).1)
  · unfold DSepDir
    rw [union_comm ({t} : Finset ι) {y}]
    change Disjoint (reach K A X {t}) ({y} \ X)
    refine disjoint_left.mpr (fun k hk hy => ?_)
    have eq := reach_ind (G := K) (A := A) (Z := X) (X := {t}) (fun i => i = t)
      (fun i hi => mem_singleton.mp (mem_sdiff.mp hi).1)
      (fun i j hi _ he => ((iso i j he).1 hi).elim) k hk
    exact hne (eq.symm.trans (mem_singleton.mp (mem_sdiff.mp hy).1))

end GraphFacts

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t y a b : ι} {D X : Finset ι}

private theorem drop_obs (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    (hyt : y ≠ t) (hy : y ∉ D) (ht : t ∉ D) (hs : DSep G {y} {t} D)
    (z : ∀ i, V i) :
    cond M.joint {y} (insert t D) z = cond M.joint {y} D z := by
  have e := dc.rule1 G hg M ∅ {y} {t} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hyt]) (by simp [hy]) (by simp [ht])
    (by simpa using hs)
  simpa only [M.doJoint_empty, singleton_union] using e

private theorem exchange_obs (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    (hyt : y ≠ t) (hy : y ∉ D) (ht : t ∉ D) (hs : DSep (under G {t}) {y} {t} D)
    (z : ∀ i, V i) :
    cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
  have e := dc.rule2 G hg M ∅ {y} {t} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hyt]) (by simp [hy]) (by simp [ht])
    (by simpa using hs)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using e

private theorem remove_action (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    (hyt : y ≠ t) (hy : y ∉ X) (ht : t ∉ X) (hna : t ∉ ancestors (bar G X) {y})
    (z : ∀ i, V i) :
    cond (M.doJoint (X ∪ {t}) z) {y} ∅ z = cond (M.doJoint X z) {y} ∅ z := by
  apply dc.rule3 G hg M X {y} {t} ∅ z z (fun _ _ => rfl)
    (by simp [hy]) (by simp [ht]) (by simp) (by simp [hyt]) (by simp) (by simp)
  simpa using sep_nonancestor hyt.symm hna

private theorem no_effect (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    (hyt : y ≠ t) (hna : t ∉ ancestors G {y}) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) {y} ∅ z = cond M.joint {y} ∅ z := by
  simpa only [empty_union, M.doJoint_empty] using
    remove_action dc hg M hyt (notMem_empty _) (notMem_empty _) (by simpa) z

private theorem obs_pos (M : Model G V) (D : Finset ι) (z : ∀ i, V i) :
    0 < marg M.joint D z := by
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos _ _ _

private theorem obs_total (M : Model G V) (hb : b ∉ D) (hyb : y ≠ b) (z : ∀ i, V i) :
    cond M.joint {y} D z = ∑ u : V b,
      cond M.joint {b} D (Function.update z b u) *
      cond M.joint {y} (insert b D) (Function.update z b u) :=
  cond_total _ hb hyb z fun _ => obs_pos M _ _

private theorem obs_one (M : Model G V) (hb : b ∉ D) (z : ∀ i, V i) :
    ∑ u : V b, cond M.joint {b} D (Function.update z b u) = 1 :=
  sum_cond_one _ hb z (obs_pos M _ _)

private theorem cond_update (f : (∀ i, V i) → ℝ) (hay : a ≠ y) (ha : a ∉ D)
    (z : ∀ i, V i) (u : V a) :
    cond f {y} D (Function.update z a u) = cond f {y} D z := by
  refine cond_congr _ _ _ fun i hi => Function.update_of_ne ?_ _ _
  rintro rfl
  simp [hay, ha] at hi

private theorem do_total (M : Model G V) (hbt : b ≠ t) (hyb : y ≠ b) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) {y} ∅ z = ∑ u : V b,
      cond (M.doJoint {t} (Function.update z b u)) {b} ∅ (Function.update z b u) *
      cond (M.doJoint {t} (Function.update z b u)) {y} {b} (Function.update z b u) := by
  have eq : ∀ u, M.doJoint {t} (Function.update z b u) = M.doJoint {t} z := by
    intro u
    apply M.doJoint_congr
    simp [Function.update_of_ne hbt.symm]
  simp only [eq]
  apply cond_total _ (notMem_empty _) hyb
  intro u
  rw [← eq u]
  exact M.marg_doJoint_pos _ _ _

-- The value of the inner sum rebinds only t.
private noncomputable def inner (M : Model G V) (t y a b : ι) (z : ∀ i, V i) : ℝ :=
  ∑ u : V t, cond M.joint {t} {a} (Function.update z t u) *
    cond M.joint {y} {t, b} (Function.update z t u)

private noncomputable def outer (M : Model G V) (t y a b : ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off {a, b} x, cond M.joint {a} {t} z *
    (cond M.joint {b} {t} z * inner M t y a b z)

private theorem sum_off_one (w : ι) (z : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ x ∈ off {w} z, f x = ∑ u : V w, f (Function.update z w u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty w) z f

-- Sum out a once the inner sum has been evaluated independently of a.
private theorem outer_eq (M : Model G V) (hat : a ≠ t) (hab : a ≠ b)
    (k : (∀ i, V i) → ℝ)
    (hk : ∀ z u, inner M t y a b (Function.update z a u) = k z) (x : ∀ i, V i) :
    outer M t y a b x = ∑ v : V b,
      cond M.joint {b} {t} (Function.update x b v) * k (Function.update x b v) := by
  unfold outer
  have hn : a ∉ ({b} : Finset ι) := by simp [hab]
  have hnt : a ∉ ({t} : Finset ι) := by simp [hat]
  rw [sum_off_insert hn, sum_off_one]
  refine sum_congr rfl fun v _ => ?_
  simp only [hk, cond_update M.joint hab hnt, ← sum_mul, obs_one M hnt, one_mul]

private theorem outer_obs (M : Model G V) (hat : a ≠ t) (hab : a ≠ b)
    (hay : a ≠ y) (ha : a ∉ D)
    (hk : ∀ z, inner M t y a b z = cond M.joint {y} D z) (x : ∀ i, V i) :
    outer M t y a b x = ∑ v : V b,
      cond M.joint {b} {t} (Function.update x b v) *
      cond M.joint {y} D (Function.update x b v) :=
  outer_eq M hat hab (cond M.joint {y} D)
    (fun z u => (hk _).trans (cond_update _ hay ha z u)) x

-- First identify the response to intervening on b by averaging over t.
private theorem inner_frontdoor (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    (hta : t ≠ a) (htb : t ≠ b) (hyt : y ≠ t) (hyb : y ≠ b)
    (ha : DSep G {t} {a} ∅) (ht : DSep (under G {t}) {t} {b} ∅)
    (hb : DSep (under G {b}) {b} {y} {t}) (z : ∀ i, V i) :
    inner M t y a b z = cond (M.doJoint {b} z) {y} ∅ z := by
  rw [do_total M htb hyt]
  unfold inner
  refine sum_congr rfl fun u _ => ?_
  have weight : ∀ w, cond M.joint {t} {a} w = cond (M.doJoint {b} w) {t} ∅ w :=
    fun w => (drop_obs dc hg M hta (notMem_empty _) (notMem_empty _) ha w).trans
      (no_effect dc hg M htb (not_anc_under ht) w).symm
  rw [weight, Finset.pair_comm t b]
  exact congrArg (_ * ·) (exchange_obs dc hg M hyb (by simp [hyt])
    (by simp [htb.symm]) hb.symm _)

-- Under do(t), exchange observing b for do(b), then delete do(t).
private theorem mediator_response (dc : DoCalculus ι V) (hg : Acyclic G)
    (M : Model G V) (htb : t ≠ b) (hyt : y ≠ t) (hyb : y ≠ b)
    (hna : t ∉ ancestors (bar G {b}) {y}) (hb : DSep (under G {b}) {b} {y} {t})
    (z : ∀ i, V i) :
    cond (M.doJoint {t} z) {y} {b} z = cond (M.doJoint {b} z) {y} ∅ z := by
  have sub : Graph.Sub (under (bar G {t}) {b}) (under G {b}) := by
    intro i
    apply sdiff_subset_sdiff_left
    simp only [bar]
    split
    · exact empty_subset _
    · exact Subset.rfl
  have e := dc.rule2 G hg M {t} {y} {b} ∅ z z (fun _ _ => rfl)
    (by simp [hyt.symm]) (by simp [htb]) (by simp) (by simp [hyb]) (by simp) (by simp)
    (by simpa using sep_sub sub hb.symm)
  rw [union_empty, union_comm ({t} : Finset ι) {b}] at e
  exact e.trans (remove_action dc hg M hyt (by simp [hyb]) (by simp [htb]) hna z)

private theorem frontdoor (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    (hta : t ≠ a) (htb : t ≠ b) (hyt : y ≠ t) (hyb : y ≠ b) (hay : a ≠ y)
    (hab : a ≠ b) (ha : DSep G {t} {a} ∅) (hna : t ∉ ancestors (bar G {b}) {y})
    (ht : DSep (under G {t}) {t} {b} ∅) (hb : DSep (under G {b}) {b} {y} {t})
    (x : ∀ i, V i) :
    outer M t y a b x = cond (M.doJoint {t} x) {y} ∅ x := by
  have hk : ∀ z u, inner M t y a b (Function.update z a u) =
      cond (M.doJoint {b} z) {y} ∅ z := by
    intro z u
    rw [inner_frontdoor dc hg M hta htb hyt hyb ha ht hb]
    have eq : M.doJoint {b} (Function.update z a u) = M.doJoint {b} z := by
      apply M.doJoint_congr
      simp [Function.update_of_ne hab.symm]
    rw [eq, cond_update _ hay (notMem_empty _)]
  rw [outer_eq M hta.symm hab (fun z => cond (M.doJoint {b} z) {y} ∅ z) hk,
    do_total M htb.symm hyb]
  refine sum_congr rfl fun u _ => ?_
  exact congrArg₂ (· * ·)
    (exchange_obs dc hg M htb.symm (notMem_empty _) (notMem_empty _) ht.symm _)
    (mediator_response dc hg M htb hyt hyb hna hb _).symm

-- When t is independent of both a and b, the inner weight is P(t | b).
private theorem independent_b (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    (hta : t ≠ a) (htb : t ≠ b) (hyt : y ≠ t) (hyb : y ≠ b) (hay : a ≠ y)
    (hab : a ≠ b) (ha : DSep G {t} {a} ∅) (hb : DSep G {t} {b} ∅) (x : ∀ i, V i) :
    outer M t y a b x = cond M.joint {y} ∅ x := by
  have hk : ∀ z, inner M t y a b z = cond M.joint {y} {b} z := by
    intro z
    rw [obs_total M (by simp [htb] : t ∉ ({b} : Finset ι)) hyt]
    unfold inner
    refine sum_congr rfl fun u _ => ?_
    exact congrArg (· * _) ((drop_obs dc hg M hta (notMem_empty _) (notMem_empty _) ha _).trans
      (drop_obs dc hg M htb (notMem_empty _) (notMem_empty _) hb _).symm)
  rw [outer_obs M hta.symm hab hay (by simp [hab]) hk,
    obs_total M (notMem_empty _) hyb]
  refine sum_congr rfl fun u _ => ?_
  exact congrArg (· * _) (drop_obs dc hg M htb.symm (notMem_empty _)
    (notMem_empty _) hb.symm _)

-- When y is independent of b given t, the inner sum already equals P(y).
private theorem irrelevant_b (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    (hta : t ≠ a) (htb : t ≠ b) (hyt : y ≠ t) (hyb : y ≠ b) (hay : a ≠ y)
    (hab : a ≠ b) (ha : DSep G {t} {a} ∅) (hb : DSep G {b} {y} {t}) (x : ∀ i, V i) :
    outer M t y a b x = cond M.joint {y} ∅ x := by
  have hk : ∀ z, inner M t y a b z = cond M.joint {y} ∅ z := by
    intro z
    rw [obs_total M (notMem_empty _) hyt]
    unfold inner
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.pair_comm t b]
    exact congrArg₂ (· * ·)
      (drop_obs dc hg M hta (notMem_empty _) (notMem_empty _) ha _)
      (drop_obs dc hg M hyb (by simp [hyt]) (by simp [htb.symm]) hb.symm _)
  rw [outer_obs M hta.symm hab hay (notMem_empty _) hk]
  have hbt : b ∉ ({t} : Finset ι) := by simp [htb.symm]
  simp only [cond_update M.joint hyb.symm (notMem_empty _), ← sum_mul,
    obs_one M hbt, one_mul]

-- Here a is unrestricted. The outcome ignores the copy of t once b is fixed.
private theorem unrestricted_a (dc : DoCalculus ι V) (hg : Acyclic G) (M : Model G V)
    (hta : t ≠ a) (htb : t ≠ b) (hyt : y ≠ t) (hyb : y ≠ b) (hay : a ≠ y)
    (hab : a ≠ b) (hs : DSep G {t} {y} {b}) (ht : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ i, V i) :
    outer M t y a b x = cond (M.doJoint {t} x) {y} ∅ x := by
  have drop : ∀ z, cond M.joint {y} {t, b} z = cond M.joint {y} {b} z :=
    drop_obs dc hg M hyt (by simp [hyb]) (by simp [htb]) hs.symm
  have hk : ∀ z, inner M t y a b z = cond M.joint {y} {b} z := by
    intro z
    have h₁ : t ∉ ({b} : Finset ι) := by simp [htb]
    have h₂ : t ∉ ({a} : Finset ι) := by simp [hta]
    simp only [inner, drop, cond_update M.joint hyt.symm h₁, ← sum_mul, obs_one M h₂, one_mul]
  have e : cond M.joint {y} {t} x = cond (M.doJoint {t} x) {y} ∅ x :=
    exchange_obs dc hg M hyt (notMem_empty _) (notMem_empty _) ht.symm x
  rw [outer_obs M hta.symm hab hay (by simp [hab]) hk, ← e,
    obs_total M (by simp [htb.symm] : b ∉ ({t} : Finset ι)) hyb]
  simp only [Finset.pair_comm b t, drop]

end Probability

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hg r hr hc card M x
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hay : r 2 ≠ r 1 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have hf : (F.map r).eval M.joint x = outer M (r 0) (r 1) (r 2) (r 3) x := by
    simp only [F, Formula.map, image_insert, image_singleton, Formula.eval_sum,
      Formula.eval_mul, Formula.eval_prob, outer, inner]
    refine sum_congr rfl fun z _ => ?_
    exact congrArg (cond M.joint {r 2} {r 0} z * ·)
      (congrArg (cond M.joint {r 3} {r 0} z * ·)
        (sum_off_one (r 0) z fun w =>
          cond M.joint {r 0} {r 2} w * cond M.joint {r 1} {r 0, r 3} w))
  rw [hf, M.effect_eq_cond hg]
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have d := dc n card
  rcases hc with ⟨ha, (⟨hna, hb⟩ | ⟨hna, ht, hb⟩)⟩ | ⟨hs, ht⟩
  · rw [no_effect d hg M hyt hna]
    rcases hb with hb | hb
    · exact independent_b d hg M hta htb hyt hyb hay hab ha hb x
    · exact irrelevant_b d hg M hta htb hyt hyb hay hab ha hb x
  · exact frontdoor d hg M hta htb hyt hyb hay hab ha hna ht hb x
  · exact unrestricted_a d hg M hta htb hyt hyb hay hab hs ht x

end IdTheory.Discovered.Shape47

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape47.F IdTheory.Discovered.Shape47.C :=
  IdTheory.Discovered.Shape47.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape47.F IdTheory.Discovered.Shape47.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape47.sufficient

#print axioms IdTheory.Discovered.Shape47.sufficient
