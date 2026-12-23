import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape19

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({A} ⊥ {Y} | {T} in G))) ∨ ((({B} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G)) ∧ ({T} ⊥ {Y} | {} in G[bar A,T]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A])) ∨ (({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [2] [1] [0]))) (.or (.and (.or (.dsep ⟨[], []⟩ [3] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.and (.dsep ⟨[2, 0], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0])))) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [2] [3])))))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G H : Graph ι}

-- Both graph closures use exactly as many iterations as there are vertices.
private theorem saturated (f : Finset ι → Finset ι) (hf : ∀ U, U ⊆ f U)
    (S : Finset ι) : f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S := by
  have aux (n : ℕ) : n ≤ (f^[n] S).card ∨ f (f^[n] S) = f^[n] S := by
    induction n with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases e : f (f^[n] S) = f^[n] S
      · right
        rw [e, e]
      · exact Or.inl (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_right e)
          (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm e⟩))))
  by_contra e
  exact (not_lt_of_ge (card_le_univ _)) (lt_of_le_of_lt
    ((aux (Fintype.card ι)).resolve_right e)
    (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm e⟩)))

omit [Fintype ι] [DecidableEq ι] in
private theorem in_iter (f : Finset ι → Finset ι) (hf : ∀ U, U ⊆ f U)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

private theorem seeds (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  in_iter (addParents G) (fun _ => subset_union_left) _ _

private theorem parent_mem {S : Finset ι} {i j : ι} (hi : i ∈ ancestors G S)
    (hj : j ∈ G i) : j ∈ ancestors G S := by
  have e : addParents G (ancestors G S) = ancestors G S :=
    saturated (addParents G) (fun _ => subset_union_left) S
  rw [← e]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem anc_bound {S U : Finset ι} (hS : S ⊆ U)
    (h : ∀ i ∈ U, G i ⊆ U) : ancestors G S ⊆ U := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact ih hj
    · obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
      exact h i (ih hi) he

-- A separating set of reached vertices is a witness for directional separation.
private theorem dir_iff (G : Graph ι) (X Y Z : Finset ι) :
    DSepDir G X Y Z ↔ ∃ R : Finset ι, X \ Z ⊆ R ∧ Disjoint R (Y \ Z) ∧
      ∀ i ∈ R, ∀ j ∉ Z, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → j ∈ R := by
  let step := addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z
  have grows : ∀ U, U ⊆ step U := fun _ => subset_union_left
  constructor
  · intro hs
    refine ⟨step^[Fintype.card ι] (X \ Z), in_iter step grows _ _, hs, ?_⟩
    intro i hi j hj hadj
    rw [← saturated step grows (X \ Z)]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, hadj⟩)
  · rintro ⟨R, hX, hY, hc⟩
    apply Finset.disjoint_of_subset_left _ hY
    change step^[Fintype.card ι] (X \ Z) ⊆ R
    generalize Fintype.card ι = n
    induction n with
    | zero => exact hX
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      · obtain ⟨_, hj, i, hi, he⟩ := mem_filter.mp hj
        exact hc i (ih hi) j hj he

private theorem sep_sub {X Y Z : Finset ι} (h : H.Sub G)
    (hs : DSep G X Y Z) : DSep H X Y Z := by
  have aux (U W : Finset ι) (hd : DSepDir G U W Z) : DSepDir H U W Z := by
    obtain ⟨R, hU, hW, hc⟩ := (dir_iff ..).mp hd
    refine (dir_iff ..).mpr ⟨R, hU, hW, ?_⟩
    have ha : ancestors H (U ∪ W ∪ Z) ⊆ ancestors G (U ∪ W ∪ Z) :=
      anc_bound (seeds _ _) fun i hi _ hj => parent_mem hi (h i hj)
    rintro i hi j hj ⟨hai, haj, he⟩
    apply hc i hi j hj
    refine ⟨ha hai, ha haj, ?_⟩
    rcases he with he | he | ⟨c, hca, hic, hjc⟩
    · exact Or.inl (h i he)
    · exact Or.inr (Or.inl (h j he))
    · exact Or.inr (Or.inr ⟨c, ha hca, h c hic, h c hjc⟩)
  exact ⟨aux _ _ hs.1, aux _ _ hs.2⟩

-- A root added to the ancestral set contributes no new moral edges.
private theorem root_edge {r i j : ι} {S : Finset ι} (hr : G r = ∅)
    (he : moralAdj G (ancestors G (S ∪ {r})) i j) :
    moralAdj G (ancestors G S) i j := by
  have hb : ancestors G (S ∪ {r}) ⊆ ancestors G S ∪ {r} := by
    apply anc_bound (union_subset_union (seeds G S) Subset.rfl)
    intro k hk
    rcases mem_union.mp hk with hk | hk
    · exact fun _ hp => mem_union_left _ (parent_mem hk hp)
    · rw [mem_singleton.mp hk, hr]
      exact empty_subset _
  have child (k p : ι) (hk : k ∈ ancestors G (S ∪ {r})) (hp : p ∈ G k) :
      k ∈ ancestors G S := by
    rcases mem_union.mp (hb hk) with h | h
    · exact h
    · rw [mem_singleton.mp h, hr] at hp
      exact (notMem_empty _ hp).elim
  rcases he with ⟨hi, hj, e | e | ⟨c, hc, h1, h2⟩⟩
  · have h := child i j hi e
    exact ⟨h, parent_mem h e, Or.inl e⟩
  · have h := child j i hj e
    exact ⟨parent_mem h e, h, Or.inr (Or.inl e)⟩
  · have h := child c i hc h1
    exact ⟨parent_mem h h1, parent_mem h h2, Or.inr (Or.inr ⟨c, h, h1, h2⟩)⟩

private theorem sep_root {X Y : Finset ι} {r : ι} (hr : G r = ∅)
    (hs : DSep G X Y ∅) : DSep G X Y {r} := by
  have aux (U W : Finset ι) (hd : DSepDir G U W ∅) : DSepDir G U W {r} := by
    obtain ⟨R, hU, hW, hc⟩ := (dir_iff ..).mp hd
    simp only [sdiff_empty, union_empty] at hU hW hc
    exact (dir_iff ..).mpr ⟨R, Subset.trans sdiff_subset hU,
      Finset.disjoint_of_subset_right sdiff_subset hW,
      fun i hi j _ he => hc i hi j (notMem_empty _) (root_edge hr he)⟩
  exact ⟨aux _ _ hs.1, aux _ _ hs.2⟩

private theorem sep_bar {t v : ι} (h : t ∉ ancestors G {v}) :
    DSep (bar G {t}) {v} {t} ∅ := by
  let H := bar G {t}
  have hr : H t = ∅ := by simp [H, bar]
  have hb : ancestors H {v} ⊆ ancestors G {v} := by
    apply anc_bound (seeds G _)
    intro i hi j hj
    have hn : i ≠ t := by rintro rfl; exact h hi
    exact parent_mem hi (by simpa [H, bar, hn] using hj)
  constructor
  · apply (dir_iff ..).mpr
    simp only [sdiff_empty, union_empty]
    exact ⟨ancestors G {v}, seeds G _, disjoint_singleton_right.mpr h,
      fun _ _ _ _ he => hb (root_edge hr he).2.1⟩
  · apply (dir_iff ..).mpr
    simp only [sdiff_empty, union_empty]
    rw [union_comm {t} {v}]
    refine ⟨{t}, Subset.rfl, disjoint_singleton_left.mpr (fun ht => h (seeds G _ ht)), ?_⟩
    intro i hi j _ he
    have hi' := hb (root_edge hr he).1
    rw [mem_singleton.mp hi] at hi'
    exact (h hi').elim

-- Every ancestor of t is reachable from it even after cutting its outgoing edges.
private theorem under_nonanc {t a : ι} (h : DSep (under G {t}) {t} {a} ∅) :
    a ∉ ancestors G {t} := by
  obtain ⟨R, ht, ha, hc⟩ := (dir_iff ..).mp h.1
  simp only [sdiff_empty, union_empty] at ht ha hc
  let A := ancestors (under G {t}) ({t} ∪ {a})
  have hstart : {t} ⊆ R ∩ A := subset_inter ht (Subset.trans subset_union_left (seeds _ _))
  have hb : ancestors G {t} ⊆ R ∩ A := by
    apply anc_bound hstart
    intro i hi j hj
    by_cases e : j = t
    · exact hstart (mem_singleton.mpr e)
    have he : j ∈ under G {t} i := mem_sdiff.mpr ⟨hj, by simpa using e⟩
    obtain ⟨hiR, hiA⟩ := mem_inter.mp hi
    have hjA := parent_mem hiA he
    exact mem_inter.mpr ⟨hc i hiR j (notMem_empty _) ⟨hiA, hjA, Or.inl he⟩, hjA⟩
  exact fun hm => disjoint_singleton_right.mp ha (mem_inter.mp (hb hm)).1

noncomputable section

open Function (update)

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) {t y a b : ι}

-- Use the same assignment for the intervention and the conditional.
private def p (X : Finset ι) (v : ι) (D : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond (M.doJoint X z) {v} D z

private theorem obs (v : ι) (D : Finset ι) (z : ∀ i, V i) :
    cond M.joint {v} D z = p M ∅ v D z := by
  simp only [p, M.doJoint_empty]

private theorem ignore_val {w v : ι} {X D : Finset ι}
    (h : w ∉ X ∪ insert v D) (z : ∀ i, V i) (u : V w) :
    p M X v D (update z w u) = p M X v D z :=
  Factor.sem_congr M ⟨X, v, D⟩ fun i hi =>
    Function.update_of_ne (by rintro rfl; exact h hi) _ _

private theorem total {w v : ι} {X D : Finset ι}
    (hwX : w ∉ X) (hwD : w ∉ D) (hvw : v ≠ w) (z : ∀ i, V i) :
    p M X v D z = ∑ u : V w, p M X w D (update z w u) *
      p M X v (insert w D) (update z w u) := by
  have e (u : V w) : M.doJoint X (update z w u) = M.doJoint X z :=
    M.doJoint_congr X fun i hi => Function.update_of_ne (by rintro rfl; exact hwX hi) _ _
  simp only [p, e]
  apply cond_total _ hwD hvw
  intro u
  rw [← e u]
  exact M.marg_doJoint_pos _ _ _

private theorem norm {w : ι} {D : Finset ι} (hwD : w ∉ D) (z : ∀ i, V i) :
    ∑ u : V w, p M ∅ w D (update z w u) = 1 := by
  simp only [p, M.doJoint_empty]
  apply sum_cond_one _ hwD
  rw [← M.doJoint_empty z]
  exact M.marg_doJoint_pos _ _ _

private theorem swap_obs (v w : ι) (z : ∀ i, V i) :
    p M ∅ v ∅ z * p M ∅ w {v} z = p M ∅ w ∅ z * p M ∅ v {w} z := by
  have e (i j : ι) := cond_mul_cond (M.doJoint ∅ z) i j ∅ z
    (M.marg_doJoint_pos ∅ _ z).ne'
  simp only [LawfulSingleton.insert_empty_eq] at e
  unfold p
  rw [e v w, e w v, Finset.pair_comm]

variable (dc : DoCalculus ι V) (hG : Acyclic G)

include dc hG in
private theorem drop_obs {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hvD : v ∉ D) (hwD : w ∉ D)
    (hs : DSep G {v} {w} D) (z : ∀ i, V i) :
    p M ∅ v (insert w D) z = p M ∅ v D z := by
  have h := dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hvD]) (by simp [hwD])
    (by simpa using hs)
  simpa only [p, singleton_union] using h

include dc hG in
private theorem exchange {v w : ι} {X D : Finset ι}
    (hvX : v ∉ X) (hwX : w ∉ X) (hXD : Disjoint X D)
    (hvw : v ≠ w) (hvD : v ∉ D) (hwD : w ∉ D)
    (hs : DSep (under (bar G X) {w}) {v} {w} (X ∪ D)) (z : ∀ i, V i) :
    p M X v (insert w D) z = p M (X ∪ {w}) v D z := by
  have h := dc.rule2 G hG M X {v} {w} D z z (fun _ _ => rfl)
    (by simp [hvX]) (by simp [hwX]) hXD (by simp [hvw])
    (by simp [hvD]) (by simp [hwD]) hs
  simpa only [p, singleton_union] using h

include dc hG in
private theorem act {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hvD : v ∉ D) (hwD : w ∉ D)
    (hs : DSep (under G {w}) {v} {w} D) (z : ∀ i, V i) :
    p M {w} v D z = p M ∅ v (insert w D) z := by
  have h := exchange M dc hG (X := ∅) (by simp) (by simp) (by simp)
    hvw hvD hwD (by simpa using hs) z
  simpa only [empty_union] using h.symm

include dc hG in
private theorem delete_act {v w : ι} (hvw : v ≠ w)
    (hna : w ∉ ancestors G {v}) (z : ∀ i, V i) :
    p M {w} v ∅ z = p M ∅ v ∅ z := by
  have h := dc.rule3 G hG M ∅ {v} {w} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp) (by simp)
    (by simpa using sep_bar hna)
  simpa only [p, empty_union] using h

-- Under the front-door separations the conditional given the mediator
-- is the law obtained by intervening on the mediator alone.
include dc hG in
private theorem front_y (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hsep : DSep (bar G {a,t}) {t} {y} ∅)
    (hback : DSep (under G {a}) {a} {y} {t}) (z : ∀ i, V i) :
    p M {t} y {a} z = p M {a} y ∅ z := by
  have hs : (under (bar G {t}) {a}).Sub (under G {a}) := by
    intro i
    apply sdiff_subset_sdiff _ Subset.rfl
    by_cases e : i = t <;> simp [bar, e]
  have h1 := exchange M dc hG (X := {t}) (D := ∅)
    (by simp [hty.symm]) (by simp [hta.symm]) (by simp) hya
    (by simp) (by simp) (by simpa using sep_sub hs hback.symm) z
  have he : bar (bar G {a}) {t} = bar G {a,t} := by
    funext i
    by_cases e : i = t <;> simp [bar, e]
  have h2 := dc.rule3 G hG M {a} {y} {t} ∅ z z (fun _ _ => rfl)
    (by simp [hya.symm]) (by simp [hta.symm]) (by simp)
    (by simp [hty.symm]) (by simp) (by simp)
    (by
      simp only [ancestors_empty, sdiff_empty, he, union_empty]
      exact sep_root (by simp [bar]) hsep.symm)
  rw [union_comm] at h1
  exact h1.trans h2

-- Fix the value of a in the outer sum. Only the factors inside the
-- innermost sum use the new value u of the treatment.
private def slice (t y a b : ι) (z : ∀ i, V i) : ℝ :=
  ∑ k : V b, p M ∅ a {t,b} (update z b k) *
      (p M ∅ b ∅ (update z b k) *
        ∑ u : V t, p M ∅ t {b} (update (update z b k) t u) *
          p M ∅ y {t,a} (update (update z b k) t u))

private theorem sum_one_var (w : ι) (z : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z' ∈ off {w} z, f z' = ∑ u : V w, f (update z w u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty w) z f

private theorem eval_slices (r : Fin 4 → ι) (hr : Function.Injective r)
    (x : ∀ i, V i) :
    (F.map r).eval M.joint x =
      ∑ s : V (r 2), slice M (r 0) (r 1) (r 2) (r 3) (update x (r 2) s) := by
  have h : r 3 ∉ ({r 2} : Finset ι) := by simp [hr.ne (show (3 : Fin 4) ≠ 2 by decide)]
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, obs, ← off.eq_def]
  rw [Finset.pair_comm, sum_off_insert h, sum_one_var]
  simp only [sum_one_var, slice]

-- Reorder the sum by the treatment copy u. The weight averages P(a|t,b)
-- against P(b|u), so the original treatment in P(a|t,b) stays fixed.
private def weight (t a b : ι) (z : ∀ i, V i) (u : V t) : ℝ :=
  ∑ k : V b, p M ∅ b {t} (update (update z t u) b k) *
    p M ∅ a {t,b} (update z b k)

private theorem collect (htb : t ≠ b) (hyb : y ≠ b) (hab : a ≠ b)
    (z : ∀ i, V i) :
    slice M t y a b z = ∑ u : V t, p M ∅ t ∅ (update z t u) *
      weight M t a b z u * p M ∅ y {t,a} (update z t u) := by
  unfold slice weight
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hB := ignore_val M (X := ∅) (v := b) (D := ∅)
    (by simp [htb] : t ∉ (∅ : Finset ι) ∪ insert b ∅) (update z b k) u
  have hT := ignore_val M (X := ∅) (v := t) (D := ∅)
    (by simp [htb.symm] : b ∉ (∅ : Finset ι) ∪ insert t ∅) (update z t u) k
  have hY := ignore_val M (X := ∅) (v := y) (D := {t,a})
    (by simp [htb.symm, hyb.symm, hab.symm] :
      b ∉ (∅ : Finset ι) ∪ insert y {t,a}) (update z t u) k
  rw [← hB, Function.update_comm htb.symm, hY]
  rw [← mul_assoc (p M ∅ b ∅ _), swap_obs, hT]
  ring

private theorem weight_sum (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (x : ∀ i, V i) (u : V t) :
    ∑ s : V a, weight M t a b (update x a s) u = 1 := by
  unfold weight
  rw [Finset.sum_comm]
  have hb : b ∉ ({t} : Finset ι) := by simp [htb.symm]
  have ha : a ∉ ({t,b} : Finset ι) := by simp [hta.symm, hab]
  have e := ignore_val M (w := a) (v := b) (D := {t}) (X := ∅)
    (by simp [hab, hta.symm])
  simp only [Function.update_comm hab, Function.update_comm hta.symm,
    e, ← Finset.mul_sum, norm M ha, mul_one, norm M hb]

include dc hG in
private theorem weight_copy (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {a} {b}) (z : ∀ i, V i) (u : V t) :
    weight M t a b z u = p M ∅ a {t} (update z t u) := by
  rw [total M (w := b) (notMem_empty _) (by simp [htb.symm]) hab]
  unfold weight
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.pair_comm b t]
  have e := drop_obs M dc hG hta.symm (by simp [hab]) (by simp [htb]) hs.symm
  rw [e, e, Function.update_comm htb,
    ignore_val M (w := t) (X := ∅) (v := a) (D := {b}) (by simp [hta, htb])]

include dc hG in
private theorem weight_fixed (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hs : DSep G {b} {t} ∅ ∨ DSep G {a} {b} {t})
    (z : ∀ i, V i) (u : V t) :
    weight M t a b z u = p M ∅ a {t} z := by
  unfold weight
  rcases hs with hs | hs
  · rw [total M (w := b) (notMem_empty _) (by simp [htb.symm]) hab]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e := drop_obs M dc hG htb.symm (notMem_empty _) (notMem_empty _) hs
    simp only [LawfulSingleton.insert_empty_eq] at e
    rw [Finset.pair_comm b t, e, e, Function.update_comm htb,
      ignore_val M (w := t) (X := ∅) (v := b) (D := ∅) (by simp [htb])]
  · have e := drop_obs M dc hG hab (by simp [hta.symm]) (by simp [htb.symm]) hs
    have hb : b ∉ ({t} : Finset ι) := by simp [htb.symm]
    simp only [Finset.pair_comm t b, e,
      ignore_val M (w := b) (X := ∅) (v := a) (D := {t}) (by simp [hab.symm, htb.symm]),
      ← Finset.sum_mul, norm M hb, one_mul]

-- The two no-effect cases reduce to the observational law of y.
include dc hG in
private theorem no_effect (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hna : t ∉ ancestors G {y})
    (hs : DSep G {t} {a} {b} ∨ DSep G {a} {y} {t}) (x : ∀ i, V i) :
    ∑ s : V a, slice M t y a b (update x a s) = p M {t} y ∅ x := by
  rw [delete_act M dc hG hty.symm hna,
    total M (notMem_empty t) (notMem_empty _) hty.symm]
  simp only [collect M htb hyb hab, LawfulSingleton.insert_empty_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e := ignore_val M (w := a) (v := t) (X := ∅) (D := ∅) (by simp [hta.symm])
  simp only [Function.update_comm hta.symm, e, mul_assoc, ← Finset.mul_sum]
  apply congrArg (p M ∅ t ∅ (update x t u) * ·)
  rcases hs with hs | hs
  · rw [total M (notMem_empty a) (by simp [hta.symm]) hya]
    simp only [weight_copy M dc hG hta htb hab hs, Function.update_comm hta.symm,
      Finset.pair_comm a t]
  · have hy := drop_obs M dc hG hya (by simp [hty.symm]) (by simp [hta.symm]) hs.symm
    simp only [Finset.pair_comm t a, hy,
      ignore_val M (w := a) (v := y) (X := ∅) (D := {t}) (by simp [hya.symm, hta.symm]),
      ← Finset.sum_mul, weight_sum M hta htb hab, one_mul]

-- In the front-door case each slice is P(a|t) times P_a(y).
include dc hG in
private theorem front (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hind : DSep G {b} {t} ∅ ∨ DSep G {a} {b} {t})
    (hsep : DSep (bar G {a,t}) {t} {y} ∅)
    (hta' : DSep (under G {t}) {t} {a} ∅)
    (hay' : DSep (under G {a}) {a} {y} {t}) (x : ∀ i, V i) :
    ∑ s : V a, slice M t y a b (update x a s) = p M {t} y ∅ x := by
  rw [total M (w := a) (by simp [hta.symm]) (notMem_empty _) hya]
  simp only [LawfulSingleton.insert_empty_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [front_y M dc hG hty hta hya hsep hay',
    act M dc hG hta.symm (notMem_empty _) (notMem_empty _) hta'.symm,
    total M (w := t) (by simp [hta]) (notMem_empty _) hty.symm,
    collect M htb hyb hab, Finset.mul_sum]
  simp only [LawfulSingleton.insert_empty_eq]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [weight_fixed M dc hG hta htb hab hind,
    delete_act M dc hG hta (under_nonanc hta'),
    act M dc hG hya (by simp [hty.symm]) (by simp [hta.symm]) hay'.symm,
    Finset.pair_comm a t]
  ring

-- If y is independent of t given a, the inner sum reduces to P(y|a).
include dc hG in
private theorem inner_sum (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hs : DSep G {y} {t} {a}) (z : ∀ i, V i) :
    (∑ u : V t, p M ∅ t {b} (update z t u) * p M ∅ y {t,a} (update z t u)) =
      p M ∅ y {a} z := by
  have ht : t ∉ ({b} : Finset ι) := by simp [htb]
  simp only [drop_obs M dc hG hty.symm (by simp [hya]) (by simp [hta]) hs,
    ignore_val M (w := t) (v := y) (X := ∅) (D := {a}) (by simp [hty, hta]),
    ← Finset.sum_mul, norm M ht, one_mul]

include dc hG in
private theorem adjust (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {y} {t} {a}) (hna : t ∉ ancestors G {b})
    (hback : DSep (under G {t}) {t} {a} {b}) (x : ∀ i, V i) :
    ∑ s : V a, slice M t y a b (update x a s) = p M {t} y ∅ x := by
  have hu : (under G {t}).Sub G := fun _ => sdiff_subset
  rw [total M (w := a) (by simp [hta.symm]) (notMem_empty _) hya]
  simp only [LawfulSingleton.insert_empty_eq, slice, inner_sum M dc hG hty hta htb hya hs]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [act M dc hG hty.symm (by simp [hya]) (by simp [hta]) (sep_sub hu hs),
    drop_obs M dc hG hty.symm (by simp [hya]) (by simp [hta]) hs,
    total M (w := b) (by simp [htb.symm]) (notMem_empty _) hab, Finset.sum_mul]
  simp only [LawfulSingleton.insert_empty_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [delete_act M dc hG htb.symm hna,
    act M dc hG hta.symm (by simp [hab]) (by simp [htb]) hback.symm,
    ignore_val M (w := b) (v := y) (X := ∅) (D := {a}) (by simp [hyb.symm, hab.symm])]
  ring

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
  rw [eval_slices M r hr, M.effect_eq_cond hG]
  rcases hc with ⟨hna, hi⟩ | ⟨hi, hs, h1, h2⟩ | ⟨hi, hna, hs⟩
  · exact no_effect M (dc n card) hG hty hta htb hya hyb hab hna hi x
  · exact front M (dc n card) hG hty hta htb hya hyb hab hi hs h1 h2 x
  · exact adjust M (dc n card) hG hty hta htb hya hyb hab hi hna hs x

end IdTheory.Discovered.Shape19

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape19.F IdTheory.Discovered.Shape19.C :=
  IdTheory.Discovered.Shape19.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape19.F IdTheory.Discovered.Shape19.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape19.sufficient

#print axioms IdTheory.Discovered.Shape19.sufficient
