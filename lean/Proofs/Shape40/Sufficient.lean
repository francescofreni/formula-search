import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape40

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t | b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {T, B} in G)) ∨ (¬(T ∈ An(Y) in G[bar A]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G)) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [0, 3])) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))
section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An expanding operation on subsets of a finite type stabilizes by the
    time it has been applied once for each element of the type. -/
private theorem stable (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S) (S : Finset ι) :
    f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S := by
  have bound (n : ℕ) : f (f^[n] S) = f^[n] S ∨ n ≤ (f^[n] S).card := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases e : f (f^[n] S) = f^[n] S
      · exact Or.inl (congrArg f e)
      · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left e)
          (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm e⟩))))
  rcases bound (Fintype.card ι) with h | h
  · exact h
  · rw [eq_univ_of_card _ (le_antisymm (card_le_univ _) h)]
    exact Subset.antisymm (subset_univ _) (hf _)

omit [Fintype ι] [DecidableEq ι] in
private theorem seed (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

variable {G H : Graph ι} {S X Y Z A : Finset ι} {i j y t a : ι}

private theorem anc_start (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  seed (addParents G) (fun _ => subset_union_left) S _

private theorem anc_parent (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S := by
  have eq : addParents G (ancestors G S) = ancestors G S :=
    stable (addParents G) (fun _ => subset_union_left) S
  rw [← eq]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem anc_ind {P : ι → Prop} (hs : ∀ i ∈ S, P i)
    (hp : ∀ i j, P i → j ∈ G i → P j) :
    ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨i, hi, he⟩ := (mem_filter.mp h).2
      exact hp i j (ih i hi) he

private def reached (G : Graph ι) (A Z X : Finset ι) :=
  (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)

private theorem reach_start (G : Graph ι) (A Z X : Finset ι) :
    X \ Z ⊆ reached G A Z X :=
  seed (addNeighbours G A Z) (fun _ => subset_union_left) _ _

private theorem reach_step (hi : i ∈ reached G A Z X) (hj : j ∉ Z)
    (he : moralAdj G A i j) : j ∈ reached G A Z X := by
  have eq : addNeighbours G A Z (reached G A Z X) = reached G A Z X :=
    stable (addNeighbours G A Z) (fun _ => subset_union_left) _
  rw [← eq]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, he⟩)

private theorem reach_ind {P : ι → Prop} (hs : ∀ i ∈ X \ Z, P i)
    (hp : ∀ i j, P i → j ∉ Z → moralAdj G A i j → P j) :
    ∀ i ∈ reached G A Z X, P i := by
  unfold reached
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨hz, i, hi, he⟩ := (mem_filter.mp h).2
      exact hp i j (ih i hi) hz he

private theorem sep_dir_sub (sub : G.Sub H) (d : DSepDir H X Y Z) :
    DSepDir G X Y Z := by
  let U := X ∪ Y ∪ Z
  have ha : ∀ i ∈ ancestors G U, i ∈ ancestors H U :=
    anc_ind (fun _ h => anc_start H U h) (fun i _ h e => anc_parent h (sub i e))
  have hr : ∀ i ∈ reached G (ancestors G U) Z X, i ∈ reached H (ancestors H U) Z X := by
    apply reach_ind (fun _ h => reach_start _ _ _ _ h)
    rintro i j hi hj ⟨hi', hj', e⟩
    refine reach_step hi hj ⟨ha _ hi', ha _ hj', ?_⟩
    rcases e with e | e | ⟨c, hc, h₁, h₂⟩
    · exact Or.inl (sub i e)
    · exact Or.inr (Or.inl (sub j e))
    · exact Or.inr (Or.inr ⟨c, ha _ hc, sub c h₁, sub c h₂⟩)
  exact disjoint_left.mpr fun _ h => disjoint_left.mp d (hr _ h)

private theorem sep_sub (sub : G.Sub H) (d : DSep H X Y Z) : DSep G X Y Z :=
  ⟨sep_dir_sub sub d.1, sep_dir_sub sub d.2⟩

/-- Without conditioning, every ancestor can be reached in the moral graph. -/
private theorem sep_no_anc (d : DSep G {y} {t} ∅) : t ∉ ancestors G {y} := by
  let U := ancestors G ({y} ∪ {t} ∪ ∅)
  have h : ∀ i ∈ ancestors G {y}, i ∈ U ∧ i ∈ reached G U ∅ {y} := by
    apply anc_ind
    · intro i hi
      exact ⟨anc_start G _ (mem_union_left _ (mem_union_left _ hi)),
        reach_start _ _ _ _ (mem_sdiff.mpr ⟨hi, notMem_empty _⟩)⟩
    · intro i j hi he
      have hj : j ∈ U := anc_parent hi.1 he
      exact ⟨hj, reach_step hi.2 (notMem_empty _) ⟨hi.1, hj, Or.inl he⟩⟩
  intro ht
  exact disjoint_left.mp d.1 (h t ht).2 (by simp)

private theorem no_anc_under (d : DSep (under G {t}) {t} {a} ∅) :
    a ∉ ancestors G {t} := by
  have h : ∀ i ∈ ancestors G {t}, i ∈ ancestors (under G {t}) {t} := by
    apply anc_ind (fun _ hi => anc_start _ _ hi)
    intro i j hi e
    by_cases hj : j ∈ ({t} : Finset ι)
    · exact anc_start _ _ hj
    · exact anc_parent hi (mem_sdiff.mpr ⟨e, hj⟩)
  exact fun ha => sep_no_anc d (h a ha)

private theorem no_anc_via (h : t ∉ ancestors (bar G {a}) {y})
    (d : DSep G {t} {a} ∅) : t ∉ ancestors G {y} := by
  have hs : ∀ i ∈ ancestors G {y},
      i ∈ ancestors (bar G {a}) {y} ∨ i ∈ ancestors G {a} := by
    apply anc_ind (fun _ hi => Or.inl (anc_start _ _ hi))
    intro i j hi e
    rcases hi with hi | hi
    · by_cases ha : i ∈ ({a} : Finset ι)
      · exact Or.inr (anc_parent (anc_start G _ ha) e)
      · exact Or.inl (anc_parent hi (by simpa [bar, ha] using e))
    · exact Or.inr (anc_parent hi e)
  exact fun ht => (hs t ht).elim h (sep_no_anc d.symm)

/-- After cutting incoming edges at a nonancestor t, t is isolated in the
    ancestral moral graph, even when conditioning on a set of roots. -/
private theorem sep_bar (h : t ∉ ancestors G {y}) (roots : ∀ i ∈ X, G i = ∅) :
    DSep (bar G {t}) {y} {t} X := by
  let J := bar G {t}
  let U := ancestors J ({y} ∪ {t} ∪ X)
  have hy : y ≠ t := by
    intro e
    exact h (anc_start _ _ (by simp [e]))
  have par (i j : ι) (e : j ∈ J i) : i ≠ t ∧ j ∈ G i := by
    by_cases hi : i = t
    · simp [J, bar, hi] at e
    · exact ⟨hi, by simpa [J, bar, hi] using e⟩
  have hu : ∀ i ∈ U, i ∈ ancestors G {y} ∨ i = t ∨ i ∈ X := by
    apply anc_ind
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · rcases mem_union.mp hi with hi | hi
        · exact Or.inl (anc_start _ _ hi)
        · exact Or.inr (Or.inl (mem_singleton.mp hi))
      · exact Or.inr (Or.inr hi)
    · intro i j hi e
      obtain ⟨hne, he⟩ := par i j e
      rcases hi with hi | hi | hi
      · exact Or.inl (anc_parent hi he)
      · exact (hne hi).elim
      · rw [roots i hi] at he
        exact (notMem_empty _ he).elim
  have noChild (i : ι) (hi : i ∈ U) (e : t ∈ J i) : False := by
    obtain ⟨hne, he⟩ := par i t e
    rcases hu i hi with hi | hi | hi
    · exact h (anc_parent hi he)
    · exact hne hi
    · rw [roots i hi] at he
      exact notMem_empty _ he
  have iso (i : ι) (e : moralAdj J U t i) : False := by
    rcases e with ⟨_, hi, e | e | ⟨c, hc, he, _⟩⟩
    · exact (par t i e).1 rfl
    · exact noChild i hi e
    · exact noChild c hc he
  constructor
  · have hr : ∀ i ∈ reached J U X {y}, i ≠ t := by
      apply reach_ind
      · intro i hi
        exact (mem_singleton.mp (mem_sdiff.mp hi).1).trans_ne hy
      · rintro i j _ _ ⟨hi, hj, e⟩ rfl
        apply iso i
        refine ⟨hj, hi, ?_⟩
        rcases e with e | e | ⟨c, hc, h₁, h₂⟩
        · exact Or.inr (Or.inl e)
        · exact Or.inl e
        · exact Or.inr (Or.inr ⟨c, hc, h₂, h₁⟩)
    exact disjoint_left.mpr fun i hi ht => hr i hi (mem_singleton.mp (mem_sdiff.mp ht).1)
  · have hr : ∀ i ∈ reached J U X {t}, i = t := by
      apply reach_ind (fun _ hi => mem_singleton.mp (mem_sdiff.mp hi).1)
      rintro _ j rfl _ e
      exact (iso j e).elim
    unfold DSepDir
    rw [Finset.union_comm ({t} : Finset ι) {y}]
    exact disjoint_left.mpr fun i hi hey =>
      hy ((mem_singleton.mp (mem_sdiff.mp hey).1).symm.trans (hr i hi))

omit [Fintype ι] in
private theorem cut_sub (G : Graph ι) (X Z : Finset ι) :
    (under (bar G X) Z).Sub (under G Z) := by
  intro i j hj
  obtain ⟨he, hz⟩ := mem_sdiff.mp hj
  refine mem_sdiff.mpr ⟨?_, hz⟩
  by_cases hi : i ∈ X
  · simp [bar, hi] at he
  · simpa [bar, hi] using he

end GraphFacts

open Function

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {t y a b v w : ι} {X D : Finset ι}

private theorem pos_obs (D : Finset ι) (x : ∀ i, V i) : 0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos ∅ D x

private theorem obs_total (hw : w ∉ D) (hne : v ≠ w) (x : ∀ i, V i) :
    cond M.joint {v} D x =
      ∑ u : V w, cond M.joint {w} D (update x w u) *
        cond M.joint {v} (insert w D) (update x w u) :=
  cond_total _ hw hne x fun _ => pos_obs M _ _

private theorem do_total (hw : w ∉ X) (hne : v ≠ w) (x : ∀ i, V i) :
    cond (M.doJoint X x) {v} ∅ x =
      ∑ u : V w, cond (M.doJoint X (update x w u)) {w} ∅ (update x w u) *
        cond (M.doJoint X (update x w u)) {v} {w} (update x w u) := by
  have same (u : V w) : M.doJoint X x = M.doJoint X (update x w u) :=
    M.doJoint_congr X fun i hi => (update_of_ne (by rintro rfl; exact hw hi) _ _).symm
  rw [cond_total _ (notMem_empty w) hne x (fun u => by
    rw [same u]
    exact M.marg_doJoint_pos _ _ _)]
  refine sum_congr rfl fun u _ => ?_
  rw [same u]
  rfl

private theorem cond_skip (P : (∀ i, V i) → ℝ) (hv : v ≠ w) (hw : w ∉ D)
    (x : ∀ i, V i) (u : V w) :
    cond P {v} D (update x w u) = cond P {v} D x := by
  apply cond_congr
  intro i hi
  apply update_of_ne
  rintro rfl
  rcases mem_union.mp hi with hi | hi
  · exact hv (mem_singleton.mp hi).symm
  · exact hw hi

private theorem swap_factors (x : ∀ i, V i) :
    cond M.joint {b} ∅ x * cond M.joint {t} {b} x =
    cond M.joint {t} ∅ x * cond M.joint {b} {t} x := by
  have e₁ := cond_mul_cond M.joint b t ∅ x (pos_obs M _ _).ne'
  have e₂ := cond_mul_cond M.joint t b ∅ x (pos_obs M _ _).ne'
  rw [Finset.insert_comm] at e₁
  exact e₁.trans e₂.symm

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem observe (hne : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (d : DSep G {v} {w} D) (x : ∀ i, V i) :
    cond M.joint {v} (insert w D) x = cond M.joint {v} D x := by
  have e := dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hne]) (by simp [hv]) (by simp [hw])
    (by simpa using d)
  simpa only [Model.doJoint_empty, Finset.insert_eq] using e

private theorem exchange (hne : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (hvx : v ∉ X) (hwx : w ∉ X) (hxd : Disjoint X D)
    (d : DSep (under (bar G X) {w}) {v} {w} (X ∪ D)) (x : ∀ i, V i) :
    cond (M.doJoint X x) {v} (insert w D) x =
      cond (M.doJoint (insert w X) x) {v} D x := by
  have e := dc.rule2 G hG M X {v} {w} D x x (fun _ _ => rfl)
    (by simp [hvx]) (by simp [hwx]) hxd (by simp [hne]) (by simp [hv]) (by simp [hw]) d
  simpa only [Finset.insert_eq, Finset.union_comm X {w}] using e

private theorem exchange_obs (hne : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (d : DSep (under G {w}) {v} {w} D) (x : ∀ i, V i) :
    cond M.joint {v} (insert w D) x = cond (M.doJoint {w} x) {v} D x := by
  simpa only [Model.doJoint_empty, LawfulSingleton.insert_empty_eq] using
    exchange M dc hG hne hv hw (notMem_empty v) (notMem_empty w) (by simp)
      (by simpa using d) x

private theorem drop_do (hne : v ≠ w) (hv : v ∉ X) (hw : w ∉ X)
    (h : w ∉ ancestors (bar G X) {v}) (x : ∀ i, V i) :
    cond (M.doJoint (insert w X) x) {v} ∅ x = cond (M.doJoint X x) {v} ∅ x := by
  have d : DSep (bar (bar G X) {w}) {v} {w} X :=
    sep_bar h (fun i hi => by simp [bar, hi])
  have e := dc.rule3 G hG M X {v} {w} ∅ x x (fun _ _ => rfl)
    (by simp [hv]) (by simp [hw]) (by simp) (by simp [hne]) (by simp) (by simp)
    (by simpa using d)
  simpa only [Finset.insert_eq, Finset.union_comm X {w}] using e

private theorem null_do (hne : v ≠ w) (h : w ∉ ancestors G {v}) (x : ∀ i, V i) :
    cond (M.doJoint {w} x) {v} ∅ x = cond M.joint {v} ∅ x := by
  simpa only [Model.doJoint_empty, LawfulSingleton.insert_empty_eq] using
    drop_do M dc hG hne (notMem_empty v) (notMem_empty w) (by simpa using h) x

end Probability

section Averages

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {t y a b v w : ι} {D E : Finset ι}

/-- Average a function of assignments using the observational law of w given D. -/
private noncomputable def avg (w : ι) (D : Finset ι) (f : (∀ i, V i) → ℝ)
    (x : ∀ i, V i) : ℝ :=
  ∑ u : V w, cond M.joint {w} D (update x w u) * f (update x w u)

private theorem avg_total (hw : w ∉ D) (hne : v ≠ w) :
    avg M w D (cond M.joint {v} (insert w D)) = cond M.joint {v} D :=
  funext fun x => (obs_total M hw hne x).symm

private theorem avg_unused (hw : w ∉ D) (hne : v ≠ w) (he : w ∉ E) :
    avg M w D (cond M.joint {v} E) = cond M.joint {v} E := by
  funext x
  unfold avg
  simp only [cond_skip M.joint hne he]
  rw [← Finset.sum_mul, sum_cond_one _ hw _ (pos_obs M _ _), one_mul]

/-- Both orders of sampling two variables have the same joint weights. -/
private theorem avg_swap (hbt : b ≠ t) (f : (∀ i, V i) → ℝ) :
    avg M b ∅ (avg M t {b} f) = avg M t ∅ (avg M b {t} f) := by
  funext x
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => ?_
  rw [← mul_assoc, ← mul_assoc, update_comm hbt,
    ← cond_skip M.joint hbt (notMem_empty t) (update x b z) u,
    update_comm hbt,
    ← cond_skip M.joint hbt.symm (notMem_empty b) (update x t u) z,
    swap_factors M]

private theorem sum_one_off (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = ∑ u : V i, f (update x i u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty i) x f

/-- Factor out the outer treatment value before summing over its copy. -/
private theorem expand (hab : a ≠ b) (htb : t ≠ b) (x : ∀ i, V i) :
    (∑ z ∈ off {a,b} x, cond M.joint {a} {t} z *
      (cond M.joint {b} ∅ z *
        ∑ q ∈ off {t} z, cond M.joint {t} {b} q * cond M.joint {y} {t,a,b} q)) =
    avg M a {t} (avg M t ∅ (avg M b {t} (cond M.joint {y} {t,a,b}))) x := by
  rw [← avg_swap M htb.symm, Finset.pair_comm a b,
    sum_off_insert (show b ∉ ({a} : Finset ι) by simp [hab.symm]), sum_one_off]
  refine sum_congr rfl fun u _ => ?_
  dsimp only [avg]
  rw [Finset.mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [cond_skip M.joint hab (show b ∉ ({t} : Finset ι) by simp [htb.symm]),
    sum_one_off]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem avg_observe (hne : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (d : DSep G {v} {w} D) (f : (∀ i, V i) → ℝ) :
    avg M v (insert w D) f = avg M v D f := by
  funext x
  unfold avg
  simp only [observe M dc hG hne hv hw d]

end Averages

section Cases

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
variable {t y a b : ι}
include dc hG

/-- When A can be removed from the outcome conditional, averaging over B
    and then T gives the observational outcome law. -/
private theorem remove_a (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (d : DSep G {a} {y} {t,b}) :
    avg M a {t} (avg M t ∅ (avg M b {t} (cond M.joint {y} {t,a,b}))) =
      cond M.joint {y} ∅ := by
  have e : cond M.joint {y} {t,a,b} = cond M.joint {y} {t,b} := by
    rw [Finset.insert_comm t a]
    exact funext (observe M dc hG hya (by simp [hty.symm, hyb])
      (by simp [hta.symm, hab]) d.symm)
  have eb : avg M b {t} (cond M.joint {y} {t,b}) = cond M.joint {y} {t} := by
    rw [Finset.pair_comm t b]
    exact avg_total M (by simp [htb.symm]) hyb
  rw [e, eb]
  have et : avg M t ∅ (cond M.joint {y} {t}) = cond M.joint {y} ∅ :=
    avg_total M (notMem_empty _) hty.symm
  rw [et]
  exact avg_unused M (by simp [hta.symm]) hya (notMem_empty _)

/-- Either independence in the middle disjunction permits integrating out B. -/
private theorem remove_b (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (e : DSep G {a} {b} {t} ∨ DSep G {y} {b} {a,t}) :
    avg M b {t} (cond M.joint {y} {t,a,b}) = cond M.joint {y} {a,t} := by
  have order : ({t,a,b} : Finset ι) = insert b {a,t} := by
    ext i
    simp only [Finset.mem_insert, mem_singleton]
    tauto
  rw [order]
  have hb : b ∉ ({a,t} : Finset ι) := by simp [hab.symm, htb.symm]
  rcases e with e | e
  · rw [← avg_observe M dc hG hab.symm (by simp [htb.symm]) (by simp [hta.symm])
      e.symm]
    exact avg_total M hb hyb
  · rw [funext (observe M dc hG hyb (by simp [hya, hty.symm]) hb e)]
    exact avg_unused M (by simp [htb.symm]) hyb hb

/-- With T and A independent the remaining averages give P(y). -/
private theorem independent (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (d : DSep G {t} {a} ∅) :
    avg M a {t} (avg M t ∅ (cond M.joint {y} {a,t})) = cond M.joint {y} ∅ := by
  have ha (f : (∀ i, V i) → ℝ) : avg M a {t} f = avg M a ∅ f :=
    avg_observe M dc hG hta.symm (notMem_empty _) (notMem_empty _) d.symm f
  have ht (f : (∀ i, V i) → ℝ) : avg M t {a} f = avg M t ∅ f :=
    avg_observe M dc hG hta (notMem_empty _) (notMem_empty _) d f
  rw [ha, ← ht, avg_swap M hta.symm,
    avg_total M (show a ∉ ({t} : Finset ι) by simp [hta.symm]) hya]
  exact avg_total M (notMem_empty _) hty.symm

/-- Expand the law under intervention on A over the possible values of T. -/
private theorem inner_do (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (l : DSep (under G {t}) {t} {a} ∅) (r : DSep (under G {a}) {a} {y} {t})
    (z : ∀ i, V i) :
    avg M t ∅ (cond M.joint {y} {a,t}) z = cond (M.doJoint {a} z) {y} ∅ z := by
  rw [do_total M (show t ∉ ({a} : Finset ι) by simp [hta]) hty.symm]
  unfold avg
  refine sum_congr rfl fun u _ => ?_
  rw [null_do M dc hG hta (no_anc_under l),
    exchange_obs M dc hG hya (by simp [hty.symm]) (by simp [hta.symm]) r.symm]

/-- Exchange observation of A for action under do(T), then remove do(T). -/
private theorem outer_do (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (h : t ∉ ancestors (bar G {a}) {y}) (r : DSep (under G {a}) {a} {y} {t})
    (z : ∀ i, V i) :
    cond (M.doJoint {t} z) {y} {a} z = cond (M.doJoint {a} z) {y} ∅ z := by
  have d := sep_sub (cut_sub G {t} {a}) r.symm
  have e : cond (M.doJoint {t} z) {y} {a} z =
      cond (M.doJoint {a,t} z) {y} ∅ z :=
    exchange M dc hG hya (notMem_empty _) (notMem_empty _) (by simp [hty.symm])
      (by simp [hta.symm]) (by simp) (by simpa using d) z
  rw [e, Finset.pair_comm a t]
  exact drop_do M dc hG hty.symm (by simp [hya]) (by simp [hta]) h z

private theorem mediated (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (h : t ∉ ancestors (bar G {a}) {y})
    (l : DSep (under G {t}) {t} {a} ∅) (r : DSep (under G {a}) {a} {y} {t})
    (x : ∀ i, V i) :
    avg M a {t} (avg M t ∅ (cond M.joint {y} {a,t})) x =
      cond (M.doJoint {t} x) {y} ∅ x := by
  have e : ∀ z, cond M.joint {a} {t} z = cond (M.doJoint {t} z) {a} ∅ z :=
    by simpa only [LawfulSingleton.insert_empty_eq] using
      exchange_obs M dc hG hta.symm (notMem_empty a) (notMem_empty t) l.symm
  refine Eq.trans ?_ (do_total M (show a ∉ ({t} : Finset ι) by simp [hta.symm]) hya x).symm
  rw [avg]
  refine sum_congr rfl fun u _ => ?_
  let z := update x a u
  exact congrArg₂ (· * ·) (e z) ((inner_do M dc hG hty hta hya l r z).trans
    (outer_do M dc hG hty hta hya h r z).symm)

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
  have rules := dc n card
  simp only [F, Formula.map, image_empty, image_insert, image_singleton,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
  refine (expand M (y := r 1) hab htb x).trans ?_
  rw [M.effect_eq_cond hG]
  rcases hc with ⟨hn, hd⟩ | ⟨hh, he, hi⟩
  · rw [remove_a M rules hG hty hta htb hya hyb hab hd]
    exact (null_do M rules hG hty.symm hn x).symm
  · rw [remove_b M rules hG hty hta htb hya hyb hab he]
    rcases hi with hi | ⟨hl, hr'⟩
    · rw [independent M rules hG hty hta hya hi]
      exact (null_do M rules hG hty.symm (no_anc_via hh hi) x).symm
    · exact mediated M rules hG hty hta hya hh hl hr' x

end IdTheory.Discovered.Shape40

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape40.F IdTheory.Discovered.Shape40.C :=
  IdTheory.Discovered.Shape40.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape40.F IdTheory.Discovered.Shape40.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape40.sufficient

#print axioms IdTheory.Discovered.Shape40.sufficient
