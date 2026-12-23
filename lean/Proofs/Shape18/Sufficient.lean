import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape18

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3])))))))
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {t y a b : ι} {X D : Finset ι}

-- Iteration of an expanding operation reaches a fixed point in at most
-- as many steps as there are vertices.
private theorem iter_closed (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) : f (f^[Fintype.card ι] S) ⊆ f^[Fintype.card ι] S := by
  suffices h : ∀ n : ℕ, ∀ U : Finset ι, Fintype.card ι ≤ n + U.card →
      f (f^[n] U) ⊆ f^[n] U from h _ S (by omega)
  intro n
  induction n with
  | zero =>
    intro U h
    change f U ⊆ U
    by_contra he
    have := card_lt_card (show U ⊂ f U from ⟨hf U, he⟩)
    have := card_le_univ (f U)
    omega
  | succ n ih =>
    intro U h
    rw [Function.iterate_succ_apply]
    by_cases he : f U ⊆ U
    · have eq := Subset.antisymm he (hf U)
      rw [eq, Function.iterate_fixed eq]
      exact he
    · have := card_lt_card (show U ⊂ f U from ⟨hf U, he⟩)
      exact ih (f U) (by omega)

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_start (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

private theorem anc_start (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  iter_start (addParents G) (fun _ => subset_union_left) S _

private theorem anc_par {i j : ι} (hi : i ∈ ancestors G X) (hj : j ∈ G i) :
    j ∈ ancestors G X :=
  iter_closed (addParents G) (fun _ => subset_union_left) X
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩))

private theorem anc_ind {P : ι → Prop} (start : ∀ i ∈ X, P i)
    (step : ∀ i j, P i → j ∈ G i → P j) {k : ι} (hk : k ∈ ancestors G X) :
    P k := by
  unfold ancestors at hk
  generalize Fintype.card ι = n at hk
  induction n generalizing k with
  | zero => exact start k hk
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hk
    rcases mem_union.mp hk with h | h
    · exact ih h
    obtain ⟨i, hi, hp⟩ := (mem_filter.mp h).2
    exact step i k (ih hi) hp

private theorem anc_sub (h : H.Sub G) (S : Finset ι) :
    ancestors H S ⊆ ancestors G S := by
  intro i hi
  exact anc_ind (P := fun j => j ∈ ancestors G S) (fun _ hj => anc_start G _ hj)
    (fun j _ hj hp => anc_par hj (h j hp)) hi

omit [Fintype ι] in
private theorem bar_sub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

private def reached (G : Graph ι) (A D S : Finset ι) :=
  (addNeighbours G A D)^[Fintype.card ι] (S \ D)

private theorem reach_start {A S : Finset ι} {i : ι} (h : i ∈ S) (hd : i ∉ D) :
    i ∈ reached G A D S :=
  iter_start (addNeighbours G A D) (fun _ => subset_union_left) (S \ D)
    (Fintype.card ι) (mem_sdiff.mpr ⟨h, hd⟩)

private theorem reach_step {A S : Finset ι} {i j : ι} (h : i ∈ reached G A D S)
    (hd : j ∉ D) (he : moralAdj G A i j) : j ∈ reached G A D S := by
  apply iter_closed (addNeighbours G A D) (fun _ => subset_union_left) (S \ D)
  unfold addNeighbours
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ j, hd, i, h, he⟩)

private theorem reach_ind {A S : Finset ι} {P : ι → Prop}
    (start : ∀ i ∈ S, i ∉ D → P i)
    (step : ∀ i j, P i → j ∉ D → moralAdj G A i j → P j)
    {k : ι} (hk : k ∈ reached G A D S) : P k := by
  unfold reached at hk
  generalize Fintype.card ι = n at hk
  induction n generalizing k with
  | zero =>
    change k ∈ S \ D at hk
    exact start k (mem_sdiff.mp hk).1 (mem_sdiff.mp hk).2
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at hk
    unfold addNeighbours at hk
    rcases mem_union.mp hk with h | h
    · exact ih h
    obtain ⟨hd, i, hi, he⟩ := (mem_filter.mp h).2
    exact step i k (ih hi) hd he

private theorem sep_dir_sub (h : H.Sub G) {S R : Finset ι}
    (e : DSepDir G S R D) : DSepDir H S R D := by
  let A := ancestors H (S ∪ R ∪ D)
  let B := ancestors G (S ∪ R ∪ D)
  have hab : A ⊆ B := anc_sub h _
  have adj : ∀ i j, moralAdj H A i j → moralAdj G B i j := by
    rintro i j ⟨hi, hj, hp⟩
    refine ⟨hab hi, hab hj, ?_⟩
    rcases hp with hp | hp | ⟨c, hc, h1, h2⟩
    · exact Or.inl (h i hp)
    · exact Or.inr (Or.inl (h j hp))
    · exact Or.inr (Or.inr ⟨c, hab hc, h c h1, h c h2⟩)
  have sub : reached H A D S ⊆ reached G B D S := by
    intro i hi
    exact reach_ind (P := fun j => j ∈ reached G B D S)
      (fun _ hs hd => reach_start hs hd)
      (fun j k hj hd he => reach_step hj hd (adj j k he)) hi
  exact Finset.disjoint_of_subset_left sub e

private theorem sep_sub (h : H.Sub G) {U W : Finset ι} (hs : DSep G U W D) :
    DSep H U W D := ⟨sep_dir_sub h hs.1, sep_dir_sub h hs.2⟩

-- A root with no descendants among the outcome and controls is isolated
-- in the ancestral moral graph.
private theorem root_sep (root : G t = ∅) (hy : t ∉ ancestors G {y})
    (hd : t ∉ ancestors G D) : DSep G {y} {t} D := by
  let A := ancestors G ({y} ∪ {t} ∪ D)
  have ty : t ≠ y := fun h => hy (anc_start G _ (mem_singleton.mpr h))
  have noc : ∀ c ∈ A, t ∉ G c := by
    intro c hc
    have cases' : c = t ∨ c ∈ ancestors G {y} ∨ c ∈ ancestors G D := by
      refine anc_ind (G := G) (X := {y} ∪ {t} ∪ D)
        (P := fun i => i = t ∨ i ∈ ancestors G {y} ∨ i ∈ ancestors G D) ?_ ?_ hc
      · intro i hi
        rcases mem_union.mp hi with h | h
        · rcases mem_union.mp h with h | h
          · exact Or.inr (Or.inl (anc_start G _ h))
          · exact Or.inl (mem_singleton.mp h)
        · exact Or.inr (Or.inr (anc_start G _ h))
      · rintro i j (rfl | h | h) hp
        · simp [root] at hp
        · exact Or.inr (Or.inl (anc_par h hp))
        · exact Or.inr (Or.inr (anc_par h hp))
    intro hp
    rcases cases' with h | h | h
    · simp [h, root] at hp
    · exact hy (anc_par h hp)
    · exact hd (anc_par h hp)
  have left : ∀ j, ¬ moralAdj G A t j := by
    rintro j ⟨_, hj, hp | hp | ⟨c, hc, h, _⟩⟩
    · simp [root] at hp
    · exact noc j hj hp
    · exact noc c hc h
  have right : ∀ i, ¬ moralAdj G A i t := by
    rintro i ⟨hi, _, hp | hp | ⟨c, hc, _, h⟩⟩
    · exact noc i hi hp
    · simp [root] at hp
    · exact noc c hc h
  constructor
  · change Disjoint (reached G A D {y}) ({t} \ D)
    apply disjoint_left.mpr
    intro k hk hm
    exact reach_ind (P := fun i => i ≠ t)
      (fun _ h _ => (mem_singleton.mp h).trans_ne ty.symm)
      (fun i j _ _ he e => right i (e ▸ he)) hk (mem_singleton.mp (mem_sdiff.mp hm).1)
  · unfold DSepDir
    rw [Finset.union_comm ({t} : Finset ι) {y}]
    change Disjoint (reached G A D {t}) ({y} \ D)
    apply disjoint_left.mpr
    intro k hk hm
    have e : k = t := reach_ind (P := fun i => i = t)
      (fun _ h _ => mem_singleton.mp h)
      (fun i j hi _ he => (left j (hi ▸ he)).elim) hk
    exact ty (e.symm.trans (mem_singleton.mp (mem_sdiff.mp hm).1))

-- Cutting incoming edges at A also breaks all T-to-Y paths that used A.
private theorem through (hta : t ≠ a) (h : t ∉ ancestors (under G {a}) {y}) :
    t ∉ ancestors (bar G {a}) {y} := by
  intro ht
  have aux : t = a ∨ t ∈ ancestors (under G {a}) {y} := by
    refine anc_ind (P := fun i => i = a ∨ i ∈ ancestors (under G {a}) {y}) ?_ ?_ ht
    · exact fun _ hi => Or.inr (anc_start _ _ hi)
    · intro i j hi hj
      by_cases e : j = a
      · exact Or.inl e
      rcases hi with rfl | hi
      · simp [bar] at hj
      · exact Or.inr (anc_par hi (mem_sdiff.mpr
          ⟨bar_sub G {a} i hj, by simpa using e⟩))
  exact aux.elim hta h

private theorem bar_aux (hx : t ∉ X) (hd : t ∉ ancestors G D) :
    t ∉ ancestors (bar G X) (X ∪ D) := by
  intro ht
  have aux : t ∈ X ∨ t ∈ ancestors G D := by
    refine anc_ind (P := fun i => i ∈ X ∨ i ∈ ancestors G D) ?_ ?_ ht
    · intro i hi
      exact (mem_union.mp hi).imp_right (fun e => anc_start G D e)
    · intro i j hi hj
      rcases hi with hi | hi
      · simp [bar, hi] at hj
      · exact Or.inr (anc_par hi (bar_sub G X i hj))
  exact aux.elim hx hd

private theorem drop_sep (hx : t ∉ X) (hy : t ∉ ancestors (bar G X) {y})
    (hd : t ∉ ancestors G D) :
    DSep (bar (bar G X) ({t} \ ancestors (bar G X) D)) {y} {t} (X ∪ D) := by
  have noD : t ∉ ancestors (bar G X) D := fun e => hd (anc_sub (bar_sub G X) D e)
  rw [sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr noD)]
  apply root_sep (by simp [bar])
  · exact fun e => hy (anc_sub (bar_sub _ _) _ e)
  · exact fun e => bar_aux hx hd (anc_sub (bar_sub _ _) _ e)

-- Follow parents of T. Each ancestor is either ancestral to the controls,
-- or reachable from T without crossing a control in the moral graph.
private theorem no_reverse (ht : t ∉ D) (ha : a ∉ ancestors G D)
    (hs : DSep (under G {t}) {t} {a} D) : a ∉ ancestors G {t} := by
  let H := under G {t}
  let A := ancestors H ({t} ∪ {a} ∪ D)
  let R := reached H A D {t}
  have base : t ∈ A ∧ t ∈ R :=
    ⟨anc_start H _ (by simp), reach_start (mem_singleton_self t) ht⟩
  intro han
  have part : a ∈ ancestors G D ∨ (a ∈ A ∧ a ∈ R) := by
    refine anc_ind (P := fun i => i ∈ ancestors G D ∨ (i ∈ A ∧ i ∈ R)) ?_ ?_ han
    · intro i hi
      rw [mem_singleton.mp hi]
      exact Or.inr base
    · intro i j hi hj
      rcases hi with hi | ⟨hi, hr⟩
      · exact Or.inl (anc_par hi hj)
      by_cases jt : j = t
      · rw [jt]
        exact Or.inr base
      by_cases jd : j ∈ D
      · exact Or.inl (anc_start G _ jd)
      have hp : j ∈ H i := mem_sdiff.mpr ⟨hj, by simpa using jt⟩
      have hm : j ∈ A := anc_par hi hp
      exact Or.inr ⟨hm, reach_step hr jd ⟨hi, hm, Or.inl hp⟩⟩
  have dis : Disjoint R ({a} \ D) := hs.1
  exact disjoint_left.mp dis (part.resolve_left ha).2
    (mem_sdiff.mpr ⟨mem_singleton_self a, fun e => ha (anc_start G D e)⟩)

open Function
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

-- Evaluate both interventions and observations at the current assignment.
private noncomputable def q (M : Model G V) (X : Finset ι) (y : ι)
    (D : Finset ι) (x : ∀ i, V i) : ℝ :=
  cond (M.doJoint X x) {y} D x

section Probability
variable (M : Model G V)

private theorem q_obs (y : ι) (D : Finset ι) (x : ∀ i, V i) :
    q M ∅ y D x = cond M.joint {y} D x := by
  rw [q, M.doJoint_empty]

private theorem q_update (ht : t ≠ y) (hd : t ∉ D) (x : ∀ i, V i) (u : V t) :
    q M ∅ y D (update x t u) = q M ∅ y D x := by
  rw [q_obs, q_obs]
  apply cond_congr
  intro i hi
  apply update_of_ne
  rintro rfl
  simp [ht, hd] at hi

private theorem q_total (hx : t ∉ X) (hd : t ∉ D) (hyt : y ≠ t) (x : ∀ i, V i) :
    q M X y D x = ∑ u : V t, q M X t D (update x t u) *
      q M X y (insert t D) (update x t u) := by
  have he : ∀ u, M.doJoint X (update x t u) = M.doJoint X x := by
    intro u
    apply M.doJoint_congr
    exact fun i hi => update_of_ne (by rintro rfl; exact hx hi) _ _
  simp only [q, he]
  refine cond_total _ hd hyt x (fun u => ?_)
  rw [← he u]
  exact M.marg_doJoint_pos _ _ _

private theorem obs_total (hd : t ∉ D) (hyt : y ≠ t) (x : ∀ i, V i) :
    q M ∅ y D x = ∑ u : V t, q M ∅ t D (update x t u) *
      q M ∅ y (insert t D) (update x t u) :=
  q_total M (notMem_empty t) hd hyt x

private theorem obs_one (hd : t ∉ D) (x : ∀ i, V i) :
    ∑ u : V t, q M ∅ t D (update x t u) = 1 := by
  simp only [q_obs]
  apply sum_cond_one _ hd
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private theorem obs_swap (t b : ι) (x : ∀ i, V i) :
    q M ∅ t ∅ x * q M ∅ b {t} x = q M ∅ b ∅ x * q M ∅ t {b} x := by
  unfold q
  change cond _ {t} ∅ x * cond _ {b} (insert t ∅) x =
    cond _ {b} ∅ x * cond _ {t} (insert b ∅) x
  rw [cond_mul_cond _ _ _ _ _ (M.marg_doJoint_pos _ _ _).ne',
      cond_mul_cond _ _ _ _ _ (M.marg_doJoint_pos _ _ _).ne', Finset.insert_comm]

variable (dc : DoCalculus ι V) (hg : Acyclic G)
include dc hg

private theorem observe_less (hyt : y ≠ t) (hy : y ∉ D) (ht : t ∉ D)
    (hs : DSep G {y} {t} D) (x : ∀ i, V i) :
    q M ∅ y (insert t D) x = q M ∅ y D x := by
  rw [Finset.insert_eq]
  exact dc.rule1 G hg M ∅ {y} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hyt]) (by simp [hy]) (by simp [ht])
    (by simpa using hs)

private theorem exchange (hyx : y ∉ X) (htx : t ∉ X) (hxd : Disjoint X D)
    (hyt : y ≠ t) (hy : y ∉ D) (ht : t ∉ D)
    (hs : DSep (under (bar G X) {t}) {y} {t} (X ∪ D)) (x : ∀ i, V i) :
    q M X y (insert t D) x = q M (X ∪ {t}) y D x := by
  rw [Finset.insert_eq]
  exact dc.rule2 G hg M X {y} {t} D x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hyx) (disjoint_singleton_right.mpr htx) hxd
    (by simp [hyt]) (by simp [hy]) (by simp [ht]) hs

private theorem exchange_obs (hyt : y ≠ t) (hy : y ∉ D) (ht : t ∉ D)
    (hs : DSep (under G {t}) {y} {t} D) (x : ∀ i, V i) :
    q M ∅ y (insert t D) x = q M {t} y D x := by
  simpa only [empty_union] using exchange M dc hg (notMem_empty y) (notMem_empty t)
    (by simp) hyt hy ht (by simpa using hs) x

private theorem remove_do (hyx : y ∉ X) (htx : t ∉ X) (hxd : Disjoint X D)
    (hyt : y ≠ t) (hy : y ∉ D) (ht : t ∉ D)
    (hanc : t ∉ ancestors (bar G X) {y}) (hd : t ∉ ancestors G D) (x : ∀ i, V i) :
    q M (X ∪ {t}) y D x = q M X y D x :=
  dc.rule3 G hg M X {y} {t} D x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hyx) (disjoint_singleton_right.mpr htx) hxd
    (by simp [hyt]) (by simp [hy]) (by simp [ht]) (drop_sep htx hanc hd)

private theorem remove_obs (hyt : y ≠ t) (hy : y ∉ D) (ht : t ∉ D)
    (hanc : t ∉ ancestors G {y}) (hd : t ∉ ancestors G D) (x : ∀ i, V i) :
    q M {t} y D x = q M ∅ y D x := by
  simpa only [empty_union] using remove_do M dc hg (notMem_empty y) (notMem_empty t)
    (by simp) hyt hy ht (by simpa using hanc) hd x

end Probability

-- The inner treatment sum is taken after assigning the mediator.
private noncomputable def innerSum (M : Model G V) (t y a : ι) (D : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ v : V t, q M ∅ t D (update x t v) *
    q M ∅ y (insert a (insert t D)) (update x t v)

private noncomputable def mix (M : Model G V) (t y a : ι) (D : Finset ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ u : V a, q M ∅ a (insert t D) (update x a u) *
    innerSum M t y a D (update x a u)

private noncomputable def adjusted (M : Model G V) (t y a b : ι)
    (x : ∀ i, V i) : ℝ :=
  ∑ w : V b, q M ∅ b ∅ (update x b w) * mix M t y a {b} (update x b w)

section FrontDoor
variable (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)
include dc hg

-- Exchange observation of A for intervention and then remove T.
private theorem mediated (hta : t ≠ a) (hyt : y ≠ t) (hya : y ≠ a)
    (ht : t ∉ D) (ha : a ∉ D) (hy : y ∉ D)
    (hpath : t ∉ ancestors (under G {a}) {y}) (htd : t ∉ ancestors G D)
    (hs : DSep (under G {a}) {a} {y} (insert t D)) (x : ∀ i, V i) :
    q M {t} y (insert a D) x = q M {a} y D x := by
  have sub : (under (bar G {t}) {a}).Sub (under G {a}) := by
    intro i j hj
    exact mem_sdiff.mpr ⟨bar_sub G _ i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  have sep : DSep (under (bar G {t}) {a}) {y} {a} ({t} ∪ D) := by
    rw [singleton_union]
    exact sep_sub sub hs.symm
  rw [exchange M dc hg (by simp [hyt]) (by simp [hta.symm]) (by simp [ht])
    hya hy ha sep x, Finset.union_comm]
  exact remove_do M dc hg (by simp [hya]) (by simp [hta]) (by simp [ha]) hyt hy ht
    (through hta hpath) htd x

private theorem inner_identifies (hta : t ≠ a) (hyt : y ≠ t) (hya : y ≠ a)
    (ht : t ∉ D) (ha : a ∉ D) (hy : y ∉ D)
    (had : a ∉ ancestors G D) (hs : DSep (under G {t}) {t} {a} D)
    (hs' : DSep (under G {a}) {a} {y} (insert t D)) (x : ∀ i, V i) :
    q M {a} y D x = innerSum M t y a D x := by
  rw [q_total M (by simp [hta]) ht hyt x, innerSum]
  refine sum_congr rfl fun v _ => ?_
  rw [remove_obs M dc hg hta ht ha (no_reverse ht had hs) had,
    exchange_obs M dc hg hya (by simp [hyt, hy]) (by simp [hta.symm, ha]) hs'.symm]

-- The same argument covers empty controls and adjustment for B.
private theorem front (hta : t ≠ a) (hyt : y ≠ t) (hya : y ≠ a)
    (ht : t ∉ D) (ha : a ∉ D) (hy : y ∉ D)
    (hpath : t ∉ ancestors (under G {a}) {y}) (htd : t ∉ ancestors G D)
    (had : a ∉ ancestors G D) (hs : DSep (under G {t}) {t} {a} D)
    (hs' : DSep (under G {a}) {a} {y} (insert t D)) (x : ∀ i, V i) :
    q M {t} y D x = mix M t y a D x := by
  rw [q_total M (by simp [hta.symm]) ha hya x, mix]
  refine sum_congr rfl fun u _ => ?_
  rw [exchange_obs M dc hg hta.symm ha ht hs.symm,
    mediated M dc hg hta hyt hya ht ha hy hpath htd hs',
    inner_identifies M dc hg hta hyt hya ht ha hy had hs hs']

end FrontDoor

section NoEffect
variable (M : Model G V)

-- Summing over the copy of T first leaves the original T only in the
-- conditional weight of A.
private theorem mix_comm (hta : t ≠ a) (ha : a ∉ D)
    (y : ι) (x : ∀ i, V i) :
    mix M t y a D x =
      ∑ v : V t, q M ∅ t D (update x t v) *
        ∑ u : V a, q M ∅ a (insert t D) (update x a u) *
          q M ∅ y (insert a (insert t D)) (update (update x t v) a u) := by
  unfold mix innerSum
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [update_comm hta.symm, q_update M hta.symm ha, mul_left_comm]

variable (dc : DoCalculus ι V) (hg : Acyclic G)
include dc hg

private theorem mix_obs (hta : t ≠ a) (hyt : y ≠ t) (hya : y ≠ a)
    (ht : t ∉ D) (ha : a ∉ D) (hy : y ∉ D)
    (hs : DSep G {a} {t} D ∨ DSep G {a} {y} (insert t D)) (x : ∀ i, V i) :
    q M ∅ y D x = mix M t y a D x := by
  have ha' : a ∉ insert t D := by simp [hta.symm, ha]
  rw [mix_comm M hta ha, obs_total M ht hyt x]
  refine sum_congr rfl fun v _ => congrArg (fun r : ℝ => q M ∅ t D (update x t v) * r) ?_
  rcases hs with hs | hs
  · rw [obs_total M ha' hya (update x t v)]
    refine sum_congr rfl fun u _ => ?_
    rw [observe_less M dc hg hta.symm ha ht hs, observe_less M dc hg hta.symm ha ht hs,
      update_comm hta, q_update M hta ht]
  · have hy' : y ∉ insert t D := by simp [hyt, hy]
    have ey (u : V a) : q M ∅ y (insert a (insert t D)) (update (update x t v) a u) =
        q M ∅ y (insert t D) (update x t v) := by
      rw [observe_less M dc hg hya hy' ha' hs.symm, q_update M hya.symm ha']
    simp only [ey, ← Finset.sum_mul, obs_one M ha' x, one_mul]

end NoEffect

section ExtraControl
variable (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)
include dc hg

-- B may descend from T here. Introduce it only in the observational
-- expression and reverse the order of the two conditional factors.
private theorem inner_expand (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hyb : y ≠ b) (hs : DSep G {a} {b} {t}) (x : ∀ i, V i) :
    innerSum M t y a ∅ x =
      ∑ w : V b, q M ∅ b ∅ (update x b w) * innerSum M t y a {b} (update x b w) := by
  unfold innerSum
  simp only [Finset.mul_sum, LawfulSingleton.insert_empty_eq]
  symm
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v _ => ?_
  have hbt : b ∉ ({t} : Finset ι) := by simp [htb.symm]
  have hbat : b ∉ ({a, t} : Finset ι) := by simp [hab.symm, htb.symm]
  rw [obs_total M hbat hyb (update x t v), Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  have eq : ({b, a, t} : Finset ι) = {a, t, b} := by
    rw [Finset.insert_comm b a, show ({b, t} : Finset ι) = {t, b} from Finset.insert_comm b t ∅]
  rw [observe_less M dc hg hab.symm hbt (by simp [hta.symm]) hs.symm,
    eq, update_comm htb.symm, ← mul_assoc, ← mul_assoc,
    ← q_update M htb.symm (notMem_empty b) (update x t v) w, obs_swap M t b, update_comm htb,
    q_update M htb (notMem_empty t)]

private theorem expand_control (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hyb : y ≠ b) (hs : DSep G {a} {b} {t}) (x : ∀ i, V i) :
    mix M t y a ∅ x = adjusted M t y a b x := by
  unfold adjusted mix
  simp only [inner_expand M dc hg hta htb hab hyb hs, Finset.mul_sum,
    LawfulSingleton.insert_empty_eq]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun u _ => ?_
  have eq : ({t, b} : Finset ι) = {b, t} := Finset.insert_comm t b ∅
  rw [eq, observe_less M dc hg hab (by simp [hta.symm]) (by simp [htb.symm]) hs,
    update_comm hab.symm, q_update M hab.symm (by simp [htb.symm]),
    update_comm hab, q_update M hab (notMem_empty a), mul_left_comm]

end ExtraControl

-- Convert the two assignment filters of the formula to ordinary sums.
private theorem sum_single (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = ∑ v : V i, f (update x i v) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty i) x f

private theorem formula_value (M : Model G V) (r : Fin 4 → ι) (hab : r 2 ≠ r 3)
    (x : ∀ j, V j) :
    (F.map r).eval M.joint x = adjusted M (r 0) (r 1) (r 2) (r 3) x := by
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, ← off.eq_def]
  rw [sum_off_insert (show r 2 ∉ ({r 3} : Finset ι) by simp [hab]), sum_single, adjusted]
  refine sum_congr rfl fun w _ => ?_
  rw [mix, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_single, innerSum, ← q_update M hab (notMem_empty (r 2)) (update x (r 3) w) u,
    mul_left_comm]
  simp only [q_obs, Finset.insert_comm (r 2) (r 0)]

theorem sufficient : Formula.Sufficient F C := by
  intro allDc n G hg r hr hc card M x
  have dc := allDc n card
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have ht : r 0 ∉ ({r 3} : Finset (Fin n)) := by simp [htb]
  have hy : r 1 ∉ ({r 3} : Finset (Fin n)) := by simp [hyb]
  have ha : r 2 ∉ ({r 3} : Finset (Fin n)) := by simp [hab]
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  rw [formula_value M r hab, M.effect_eq_cond hg]
  symm
  change q M {r 0} (r 1) ∅ x = adjusted M (r 0) (r 1) (r 2) (r 3) x
  rcases hc with ⟨hpath, hs⟩ | ⟨hpath, hs, hs', hAB⟩ | ⟨hpath, htd, had, hs, hs'⟩
  · rw [remove_obs M dc hg hyt (by simp) (by simp) hpath (by simp),
      obs_total M (notMem_empty (r 3)) hyb, adjusted]
    have e : ({r 3, r 0} : Finset (Fin n)) = {r 0, r 3} :=
      Finset.insert_comm _ _ ∅
    rw [e] at hs
    refine sum_congr rfl fun w _ => ?_
    rw [LawfulSingleton.insert_empty_eq, mix_obs M dc hg hta hyt hya ht ha hy hs]
  · exact (front M dc hg hta hyt hya (notMem_empty _) (notMem_empty _)
      (notMem_empty _) hpath (by simp) (by simp) hs hs' x).trans
        (expand_control M dc hg hta htb hab hyb hAB x)
  · rw [q_total M (show r 3 ∉ ({r 0} : Finset (Fin n)) by simp [htb.symm])
      (notMem_empty _) hyb, adjusted]
    refine sum_congr rfl fun w _ => ?_
    rw [remove_obs M dc hg htb.symm (by simp) (by simp) htd (by simp),
      LawfulSingleton.insert_empty_eq, front M dc hg hta hyt hya ht ha hy hpath htd had hs hs']

end IdTheory.Discovered.Shape18

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape18.F IdTheory.Discovered.Shape18.C :=
  IdTheory.Discovered.Shape18.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape18.F IdTheory.Discovered.Shape18.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape18.sufficient

#print axioms IdTheory.Discovered.Shape18.sufficient
