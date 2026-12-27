import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape45

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t | a) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 3}))))))

/-- The criterion: ((({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ((({T} ⊥ {A} | {} in G) ∨ ({B} ⊥ {A} | {} in G)) ∧ (¬(T ∈ An(Y) in G[bar B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B]))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({B} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({B} ⊥ {A} | {} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({B} ⊥ {Y} | {T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] [])) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0])))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [3] [1] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0])))))))
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- The two searches used in DSep are inflationary. After card ι steps
-- their answers are closed under a further step.
private theorem saturated (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) :
    f (f^[Fintype.card ι] S) ⊆ f^[Fintype.card ι] S := by
  have growth : ∀ n : ℕ, f (f^[n] S) = f^[n] S ∨ n < (f (f^[n] S)).card := by
    intro n
    induction n with
    | zero =>
      by_cases he : f S = S
      · exact Or.inl he
      · exact Or.inr (lt_of_le_of_lt (Nat.zero_le S.card)
          (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf S, Ne.symm he⟩)))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | h
      · exact Or.inl (congrArg f e)
      · by_cases he : f (f (f^[n] S)) = f (f^[n] S)
        · exact Or.inl he
        · exact Or.inr (lt_of_le_of_lt h
            (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm he⟩)))
  rcases growth (Fintype.card ι) with h | h
  · exact h.le
  · exact (not_lt_of_ge (card_le_univ _) h).elim

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_invariant (f : Finset ι → Finset ι) (P : ι → Prop)
    (S : Finset ι) (hs : ∀ i ∈ S, P i)
    (step : ∀ R, (∀ i ∈ R, P i) → ∀ i ∈ f R, P i) (n : ℕ) :
    ∀ i ∈ f^[n] S, P i := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_sub (f g : Finset ι → Finset ι)
    (step : ∀ R R', R ⊆ R' → f R ⊆ g R') (S : Finset ι) (n : ℕ) :
    f^[n] S ⊆ g^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step _ _ ih

omit [Fintype ι] [DecidableEq ι] in
private theorem seed_mem (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

variable {G H : Graph ι} {X Y Z : Finset ι}

private theorem anc_seed (G : Graph ι) (S : Finset ι) :
    S ⊆ ancestors G S :=
  seed_mem (addParents G) (fun _ => subset_union_left) S _

private theorem anc_parent {S : Finset ι} {i j : ι}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  apply saturated (addParents G) (fun _ => subset_union_left) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem anc_induction (G : Graph ι) (S : Finset ι) (P : ι → Prop)
    (hs : ∀ i ∈ S, P i) (hp : ∀ i j, P i → j ∈ G i → P j) :
    ∀ i ∈ ancestors G S, P i := by
  apply iter_invariant (addParents G) P S hs
  intro R h j hj
  rcases mem_union.mp hj with h' | h'
  · exact h j h'
  · obtain ⟨_, i, hi, he⟩ := mem_filter.mp h'
    exact hp i j (h i hi) he

private theorem anc_sub (h : G.Sub H) (S : Finset ι) :
    ancestors G S ⊆ ancestors H S := by
  intro i hi
  exact anc_induction G S (· ∈ ancestors H S)
    (fun _ hj => anc_seed H S hj) (fun k _ hk he => anc_parent hk (h k he)) i hi

private theorem dir_sub (h : G.Sub H) (d : DSepDir H X Y Z) : DSepDir G X Y Z := by
  apply Finset.disjoint_of_subset_left _ d
  apply iter_sub
  intro R R' hr j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hr hj)
  obtain ⟨_, hz, i, hi, hiA, hjA, ha⟩ := mem_filter.mp hj
  have sub := anc_sub h (X ∪ Y ∪ Z)
  refine mem_union_right _ (mem_filter.mpr
    ⟨mem_univ _, hz, i, hr hi, sub hiA, sub hjA, ?_⟩)
  rcases ha with e | e | ⟨c, hc, h1, h2⟩
  · exact Or.inl (h i e)
  · exact Or.inr (Or.inl (h j e))
  · exact Or.inr (Or.inr ⟨c, sub hc, h c h1, h c h2⟩)

private theorem sep_sub (h : G.Sub H) (d : DSep H X Y Z) : DSep G X Y Z :=
  ⟨dir_sub h d.1, dir_sub h d.2⟩

-- Every ancestor of t can be reached from t even after cutting its outgoing edges.
private theorem no_reverse {t b : ι} (d : DSep (under G {t}) {t} {b} ∅) :
    b ∉ ancestors G {t} := by
  let H := under G {t}
  let S : Finset ι := {t} ∪ {b} ∪ ∅
  let A := ancestors H S
  let f := addNeighbours H A ∅
  let R := f^[Fintype.card ι] ({t} \ ∅)
  have hf : ∀ U, U ⊆ f U := fun _ => subset_union_left
  have ht : t ∈ A ∧ t ∈ R :=
    ⟨anc_seed H S (by simp [S]), seed_mem f hf _ _ (by simp)⟩
  intro hb
  have hreach : ∀ i ∈ ancestors G {t}, i ∈ A ∧ i ∈ R := by
    apply anc_induction
    · simpa using ht
    intro i j hi he
    by_cases hj : j = t
    · exact hj.symm ▸ ht
    have he' : j ∈ H i := mem_sdiff.mpr ⟨he, by simpa using hj⟩
    have hjA : j ∈ A := anc_parent hi.1 he'
    refine ⟨hjA, saturated f hf _ ?_⟩
    exact mem_union_right _ (mem_filter.mpr
      ⟨mem_univ _, notMem_empty _, i, hi.2, hi.1, hjA, Or.inl he'⟩)
  exact Finset.disjoint_left.mp d.1 (hreach b hb).2 (by simp)

-- A node with no incident moral edges cannot be reached from another
-- node and cannot reach another node.
private theorem sep_isolated {t y : ι} (hne : t ≠ y)
    (hi : ∀ i j, moralAdj G (ancestors G ({t} ∪ {y} ∪ Z)) i j → i ≠ t ∧ j ≠ t) :
    DSep G {y} {t} Z := by
  constructor
  · unfold DSepDir
    rw [union_comm ({y} : Finset ι) {t}]
    apply Finset.disjoint_left.mpr
    intro i h h'
    suffices i ≠ t from this (mem_singleton.mp (mem_sdiff.mp h').1)
    refine iter_invariant _ (fun j => j ≠ t) _ ?_ ?_ _ i h
    · intro j hj
      exact (mem_singleton.mp (mem_sdiff.mp hj).1).symm ▸ hne.symm
    intro R hr j hj
    rcases mem_union.mp hj with hR | hR
    · exact hr j hR
    obtain ⟨_, _, k, _, he⟩ := mem_filter.mp hR
    exact (hi k j he).2
  · apply Finset.disjoint_left.mpr
    intro i h h'
    have hy := mem_singleton.mp (mem_sdiff.mp h').1
    suffices i = t from hne (this.symm.trans hy)
    refine iter_invariant _ (fun j => j = t) _ ?_ ?_ _ i h
    · exact fun _ hj => mem_singleton.mp (mem_sdiff.mp hj).1
    intro R hr j hj
    rcases mem_union.mp hj with hR | hR
    · exact hr j hR
    obtain ⟨_, _, k, hk, he⟩ := mem_filter.mp hR
    exact ((hi k j he).1 (hr k hk)).elim

-- With X already intervened on, cutting the incoming edges of t
-- isolates t in the ancestral moral graph if t is not an ancestor of y.
private theorem sep_nonanc {t y : ι} (hne : t ≠ y)
    (hn : t ∉ ancestors G {y}) (hx : ∀ i ∈ X, G i = ∅) :
    DSep (bar G {t}) {y} {t} X := by
  let H := bar G {t}
  let A := ancestors H ({t} ∪ {y} ∪ X)
  have ht : H t = ∅ := by simp [H, bar]
  have sub : H.Sub G := by
    intro i
    simp only [H, bar]
    split <;> simp
  have ha : ∀ i ∈ A, i = t ∨ i ∈ X ∨ i ∈ ancestors G {y} := by
    apply anc_induction
    · intro i hi
      rcases mem_union.mp hi with e | e
      · rcases mem_union.mp e with e | e
        · exact Or.inl (mem_singleton.mp e)
        · exact Or.inr (Or.inr (anc_seed G _ e))
      · exact Or.inr (Or.inl e)
    intro i j hi hj
    have e := sub i hj
    rcases hi with rfl | h | h
    · rw [ht] at hj
      exact (notMem_empty _ hj).elim
    · rw [hx i h] at e
      exact (notMem_empty _ e).elim
    · exact Or.inr (Or.inr (anc_parent h e))
  have noChild : ∀ i ∈ A, t ∉ H i := by
    intro i hi e
    have e' := sub i e
    rcases ha i hi with rfl | h | h
    · rw [ht] at e
      exact notMem_empty _ e
    · rw [hx i h] at e'
      exact notMem_empty _ e'
    · exact hn (anc_parent h e')
  apply sep_isolated hne
  intro i j he
  change moralAdj H A i j at he
  obtain ⟨hi, hj, e⟩ := he
  have noParent : ∀ k l, l ∈ H k → k ≠ t := by
    rintro k l h rfl
    rw [ht] at h
    exact notMem_empty _ h
  rcases e with e | e | ⟨c, hc, ic, jc⟩
  · exact ⟨noParent i j e, fun eq => noChild i hi (eq ▸ e)⟩
  · exact ⟨fun eq => noChild j hj (eq ▸ e), noParent j i e⟩
  · exact ⟨fun eq => noChild c hc (eq ▸ ic), fun eq => noChild c hc (eq ▸ jc)⟩

end GraphFacts

noncomputable section

open Function

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

-- All probability identities below are equalities of functions on
-- assignments, so that we can also use them inside a nested sum.
private def p (v : ι) (D : Finset ι) : (∀ i, V i) → ℝ :=
  cond M.joint {v} D

private def q (X : Finset ι) (v : ι) (D : Finset ι) (x : ∀ i, V i) : ℝ :=
  cond (M.doJoint X x) {v} D x

private def mix (w : ι) (weight f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ u : V w, weight (update x w u) * f (update x w u)

private theorem q_empty (v : ι) (D : Finset ι) : q M ∅ v D = p M v D := by
  funext x
  simp [q, p, M.doJoint_empty]

variable {v w z t b a y : ι} {X D : Finset ι}

private theorem q_total (hwX : w ∉ X) (hwD : w ∉ D) (hvw : v ≠ w) :
    mix w (q M X w D) (q M X v (insert w D)) = q M X v D := by
  funext x
  have he : ∀ u, M.doJoint X (update x w u) = M.doJoint X x := fun u =>
    M.doJoint_congr X fun i hi => update_of_ne (by rintro rfl; exact hwX hi) _ _
  simp only [mix, q, he]
  exact (cond_total (M.doJoint X x) hwD hvw x fun u => by
    rw [← he u]
    exact M.marg_doJoint_pos _ _ _).symm

private theorem p_total (hwD : w ∉ D) (hvw : v ≠ w) :
    mix w (p M w D) (p M v (insert w D)) = p M v D := by
  simpa only [q_empty] using q_total M (notMem_empty w) hwD hvw

private theorem total_empty (hvw : v ≠ w) :
    mix w (p M w ∅) (p M v {w}) = p M v ∅ :=
  p_total M (notMem_empty w) hvw

private theorem p_update (hwv : w ≠ v) (hwD : w ∉ D) (x : ∀ i, V i) (u : V w) :
    p M v D (update x w u) = p M v D x := by
  apply cond_congr
  intro i hi
  exact update_of_ne (by
    rintro rfl
    rcases mem_union.mp hi with h | h
    · exact hwv (mem_singleton.mp h)
    · exact hwD h) _ _

private theorem p_skip {E : Finset ι} (hwE : w ∉ E) (hwv : w ≠ v) (hwD : w ∉ D) :
    mix w (p M w E) (p M v D) = p M v D := by
  funext x
  simp only [mix, p_update M hwv hwD, ← Finset.sum_mul]
  have pos : 0 < marg M.joint E x := by
    rw [← M.doJoint_empty x]
    exact M.marg_doJoint_pos _ _ _
  rw [p, sum_cond_one M.joint hwE x pos, one_mul]

-- Reorder two sums when the outer weight does not read the inner
-- variable and the last factor does not read the outer variable.
private theorem mix_swap {u : ι} {E L : Finset ι} (middle : (∀ i, V i) → ℝ)
    (hwu : w ≠ u) (huE : u ∉ E) (hwv : w ≠ v) (hwL : w ∉ L) :
    mix w (p M w E) (mix u middle (p M v L)) =
      mix u (mix w (p M w E) middle) (p M v L) := by
  funext x
  simp only [mix, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [update_comm hwu, p_update M hwv hwL, ← update_comm hwu, p_update M hwu.symm huE]
  exact (mul_assoc _ _ _).symm

private theorem sum_single (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = ∑ u, f (update x i u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, Finset.sum_singleton]
    using sum_off_insert (notMem_empty i) x f

private theorem as_mix (r : Fin 4 → ι) (hr : Injective r) (x : ∀ i, V i) :
    (F.map r).eval M.joint x =
      mix (r 3) (p M (r 3) {r 0})
        (mix (r 2) (p M (r 2) {r 3})
          (mix (r 0) (p M (r 0) {r 2}) (p M (r 1) {r 0, r 3}))) x := by
  have ha : r 2 ≠ r 3 := hr.ne (by decide)
  have hat : r 2 ≠ r 0 := hr.ne (by decide)
  simp only [F, Formula.map, image_insert, image_singleton, Formula.eval_sum,
    Formula.eval_mul, Formula.eval_prob]
  change (∑ z ∈ off {r 2, r 3} x, p M (r 2) {r 3} z *
      (p M (r 3) {r 0} z * ∑ u ∈ off {r 0} z,
        p M (r 0) {r 2} u * p M (r 1) {r 0, r 3} u)) = _
  rw [sum_off_insert (show r 2 ∉ ({r 3} : Finset ι) by simpa using ha), sum_single]
  unfold mix
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_single, p_update M ha (by simpa using hat), mul_left_comm]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem indep (hzv : z ≠ v) (hzD : z ∉ D) (hvD : v ∉ D)
    (d : DSep G {z} {v} D) :
    p M v (insert z D) = p M v D := by
  funext x
  have e := dc.rule1 G hG M ∅ {v} {z} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hzv.symm])
    (disjoint_singleton_left.mpr hvD) (disjoint_singleton_left.mpr hzD)
    (by simpa using d.symm)
  simpa only [p, M.doJoint_empty, Finset.insert_eq] using e

private theorem observe (hzv : z ≠ v) (hzD : z ∉ D) (hvD : v ∉ D)
    (hzX : z ∉ X) (hvX : v ∉ X) (hXD : Disjoint X D)
    (d : DSep (under (bar G X) {z}) {z} {v} (X ∪ D)) :
    q M X v (insert z D) = q M (X ∪ {z}) v D := by
  funext x
  rw [Finset.insert_eq]
  exact dc.rule2 G hG M X {v} {z} D x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hvX) (disjoint_singleton_right.mpr hzX)
    hXD (by simp [hzv.symm]) (disjoint_singleton_left.mpr hvD)
    (disjoint_singleton_left.mpr hzD) d.symm

private theorem observe_empty (hzv : z ≠ v) (hzD : z ∉ D) (hvD : v ∉ D)
    (d : DSep (under G {z}) {z} {v} D) :
    p M v (insert z D) = q M {z} v D := by
  simpa only [q_empty, empty_union] using
    observe M dc hG hzv hzD hvD (notMem_empty z) (notMem_empty v)
      (by simp) (by simpa using d)

private theorem indep0 (hzv : z ≠ v) (d : DSep G {z} {v} ∅) :
    p M v {z} = p M v ∅ :=
  by simpa only [LawfulSingleton.insert_empty_eq] using indep M dc hG hzv (notMem_empty z) (notMem_empty v) d

private theorem observe0 (hzv : z ≠ v) (d : DSep (under G {z}) {z} {v} ∅) :
    p M v {z} = q M {z} v ∅ :=
  by simpa only [LawfulSingleton.insert_empty_eq] using observe_empty M dc hG hzv (notMem_empty z) (notMem_empty v) d

private theorem drop_do (hzv : z ≠ v) (hzX : z ∉ X) (hvX : v ∉ X)
    (hn : z ∉ ancestors (bar G X) {v}) :
    q M (X ∪ {z}) v ∅ = q M X v ∅ := by
  have ds := sep_nonanc (X := X) hzv hn (fun i hi => by simp [bar, hi])
  funext x
  exact dc.rule3 G hG M X {v} {z} ∅ x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hvX) (disjoint_singleton_right.mpr hzX)
    (by simp) (by simp [hzv.symm]) (by simp) (by simp) (by simpa using ds)

private theorem no_effect (hzv : z ≠ v) (hn : z ∉ ancestors G {v}) :
    q M {z} v ∅ = p M v ∅ := by
  simpa only [q_empty, empty_union] using
    drop_do M dc hG hzv (notMem_empty z) (notMem_empty v) (by simpa using hn)

-- First identify the conditional response at given b under do(t),
-- then average it against the observational distribution of b given t.
private theorem front_door (hty : t ≠ y) (htb : t ≠ b) (hby : b ≠ y)
    (hn : t ∉ ancestors (bar G {b}) {y})
    (ht : DSep (under G {t}) {t} {b} ∅)
    (hb : DSep (under G {b}) {b} {y} {t}) :
    mix b (p M b {t}) (mix t (p M t ∅) (p M y {t, b})) = q M {t} y ∅ := by
  have sub : (under (bar G {t}) {b}).Sub (under G {b}) := by
    intro i
    by_cases hi : i = t <;> simp [under, bar, hi]
  have doB : mix t (p M t ∅) (p M y {t, b}) = q M {b} y ∅ := by
    rw [Finset.pair_comm t b,
      observe_empty M dc hG hby (by simpa using htb.symm) (by simpa using hty.symm) hb,
      ← no_effect M dc hG htb.symm (no_reverse ht)]
    exact q_total M (by simpa using htb) (notMem_empty t) hty.symm
  have doT : q M {t} y {b} = q M {b} y ∅ := by
    have e := observe M dc hG hby (notMem_empty b) (notMem_empty y)
      (X := {t}) (by simpa using htb.symm) (by simpa using hty.symm)
      (by simp) (by simpa using sep_sub sub hb)
    rw [union_comm] at e
    exact e.trans (drop_do M dc hG hty (by simpa using htb) (by simpa using hby.symm) hn)
  rw [doB, ← doT, observe0 M dc hG htb ht]
  exact q_total M (by simpa using htb.symm) (notMem_empty b) hby.symm

-- If either marginal independence holds, the distribution of the
-- treatment copy obtained by first drawing a given b is just P(t).
private theorem copy_marginal (hta : t ≠ a) (hba : b ≠ a)
    (d : DSep G {t} {a} ∅ ∨ DSep G {b} {a} ∅) :
    mix a (p M a {b}) (p M t {a}) = p M t ∅ := by
  rcases d with h | h
  · rw [indep0 M dc hG hta.symm h.symm]
    exact p_skip M (by simpa using hba.symm) hta.symm (notMem_empty a)
  · rw [indep0 M dc hG hba h]
    exact total_empty M hta

-- In the last disjunct the copy may depend on b. Once b is averaged
-- with P(b), its resulting distribution is again P(t).
omit dc hG in
private theorem copy_averaged (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b) (hba : b ≠ a)
    (hby : b ≠ y) :
    mix b (p M b ∅) (mix t (mix a (p M a {b}) (p M t {a})) (p M y {t})) =
      p M y ∅ := by
  rw [mix_swap M _ htb.symm (notMem_empty t) hby (by simpa using htb.symm),
      mix_swap M _ hba (notMem_empty a) htb.symm (by simpa using hba),
      total_empty M hba.symm, total_empty M hta]
  exact total_empty M hty.symm

end

theorem sufficient : Formula.Sufficient F C := by
  intro allDC n G hG r hr hc card M x
  have dc := allDC n card
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  rw [as_mix M r hr x, M.effect_eq_cond hG]
  refine congrFun (g := q M {r 0} (r 1) ∅) ?_ x
  set t := r 0
  set y := r 1
  set a := r 2
  set b := r 3
  have hty : t ≠ y := hr.ne (by decide)
  have hta : t ≠ a := hr.ne (by decide)
  have htb : t ≠ b := hr.ne (by decide)
  have hay : a ≠ y := hr.ne (by decide)
  have hba : b ≠ a := hr.ne (by decide)
  have hby : b ≠ y := hr.ne (by decide)
  have swap := mix_swap M (p M t {a}) hta.symm (E := {b}) (by simpa using htb)
    hay (L := {t, b}) (by simp [hta.symm, hba.symm])
  have by_given_t (h : DSep G {b} {y} {t}) : p M y {t, b} = p M y {t} := by
    rw [Finset.pair_comm]
    exact indep M dc hG hby (by simpa using htb.symm) (by simpa using hty.symm) h
  rcases hc with ⟨h1, h2⟩ | ⟨ha, hn, ht, hb⟩ | ⟨hn, ht, hb⟩ | ⟨hn, ha, hor⟩ | ⟨hn, ht, hb⟩
  · -- T is ignorable for Y, and conditioning on B removes dependence on T.
    have e := indep M dc hG hty (by simpa using htb) (by simpa using hby.symm) h1
    rw [e, p_skip M (by simpa using hta) hty (by simpa using htb),
      p_skip M (by simpa using hba.symm) hay (by simpa using hba.symm),
      ← e, Finset.pair_comm t b, p_total M (by simpa using htb.symm) hby.symm]
    exact observe0 M dc hG hty h2
  · -- The treatment copy has the marginal law required for front-door adjustment.
    rw [swap, copy_marginal M dc hG hta hba ha]
    exact front_door M dc hG hty htb hby hn ht hb
  · -- Here the treatment copy has law P(t|b).
    have e := indep M dc hG htb.symm (by simpa using hba) (by simpa using hta) ht.symm
    rw [no_effect M dc hG hty hn, swap, ← e, Finset.pair_comm b a,
      p_total M (by simpa using hba.symm) hta,
      p_total M (by simpa using htb) hty.symm, indep0 M dc hG hby hb]
    exact p_skip M (by simpa using htb.symm) hby (notMem_empty b)
  · rw [no_effect M dc hG hty hn, swap, copy_marginal M dc hG hta hba ha]
    rcases hor with ht | hb
    · rw [indep0 M dc hG htb ht, ← indep0 M dc hG htb.symm ht.symm,
        p_total M (by simpa using htb) hty.symm]
      exact total_empty M hby.symm
    · rw [by_given_t hb, total_empty M hty.symm]
      exact p_skip M (by simpa using htb.symm) hby (notMem_empty b)
  · rw [no_effect M dc hG hty hn, swap, indep0 M dc hG htb ht, by_given_t hb]
    exact copy_averaged M hty hta htb hba hby

end IdTheory.Discovered.Shape45

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape45.F IdTheory.Discovered.Shape45.C :=
  IdTheory.Discovered.Shape45.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape45.F IdTheory.Discovered.Shape45.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape45.sufficient

#print axioms IdTheory.Discovered.Shape45.sufficient
