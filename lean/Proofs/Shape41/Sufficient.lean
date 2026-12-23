import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape41

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: (({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (((({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {} in G))))). -/
def C : Crit 4 := (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0])))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [])))))
section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {t b y : ι}

/-- An expanding operation on finite sets stabilizes within the size of the type. -/
private theorem stable (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s) (s : Finset ι) :
    f (f^[Fintype.card ι] s) ⊆ f^[Fintype.card ι] s := by
  have grow : ∀ n : ℕ, f (f^[n] s) ≠ f^[n] s → n < (f (f^[n] s)).card := by
    intro n
    induction n with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _) (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have hp : f (f^[n] s) ≠ f^[n] s := fun e => h (congrArg f e)
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih hp))
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
  have e : f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s := by
    by_contra h
    exact (not_lt_of_ge (card_le_univ _)) (grow _ h)
  exact e.subset

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_start (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s)
    (s : Finset ι) (n : ℕ) : s ⊆ f^[n] s := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_sub {f g : Finset ι → Finset ι}
    (h : ∀ s s', s ⊆ s' → f s ⊆ g s') {s s' : Finset ι}
    (hs : s ⊆ s') (n : ℕ) : f^[n] s ⊆ g^[n] s' := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_inv (f : Finset ι → Finset ι) (S : Finset ι) (P : ι → Prop)
    (base : ∀ i ∈ S, P i)
    (step : ∀ s, (∀ i ∈ s, P i) → ∀ i ∈ f s, P i)
    (n : ℕ) : ∀ i ∈ f^[n] S, P i := by
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

private theorem anc_start {s : Finset ι} : s ⊆ ancestors G s :=
  iter_start (addParents G) (fun _ => subset_union_left) _ _

private theorem anc_parent {s : Finset ι} {i j : ι} (hi : i ∈ ancestors G s)
    (hj : j ∈ G i) : j ∈ ancestors G s :=
  stable (addParents G) (fun _ => subset_union_left) s
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩))

private theorem anc_inv (G : Graph ι) (s : Finset ι) (P : ι → Prop)
    (base : ∀ i ∈ s, P i) (step : ∀ i j, P i → j ∈ G i → P j) :
    ∀ i ∈ ancestors G s, P i := by
  apply iter_inv (addParents G) s P base
  intro a ha j hj
  rcases mem_union.mp hj with h | h
  · exact ha j h
  obtain ⟨i, hi, he⟩ := (mem_filter.mp h).2
  exact step i j (ha i hi) he

private theorem anc_sub (h : G.Sub H) {s u : Finset ι} (hs : s ⊆ u) :
    ancestors G s ⊆ ancestors H u :=
  anc_inv G s (fun i => i ∈ ancestors H u) (fun _ hi => anc_start (hs hi))
    (fun i _ hi he => anc_parent hi (h i he))

private theorem dir_sub (h : G.Sub H) {X Y Z : Finset ι}
    (d : DSepDir H X Y Z) : DSepDir G X Y Z := by
  let s := X ∪ Y ∪ Z
  have ha : ancestors G s ⊆ ancestors H s := anc_sub h Subset.rfl
  have hm : ∀ i j, moralAdj G (ancestors G s) i j →
      moralAdj H (ancestors H s) i j := by
    rintro i j ⟨hi, hj, he⟩
    refine ⟨ha hi, ha hj, ?_⟩
    rcases he with he | he | ⟨c, hc, h1, h2⟩
    · exact Or.inl (h i he)
    · exact Or.inr (Or.inl (h j he))
    · exact Or.inr (Or.inr ⟨c, ha hc, h c h1, h c h2⟩)
  have hs : ∀ a a', a ⊆ a' → addNeighbours G (ancestors G s) Z a ⊆
      addNeighbours H (ancestors H s) Z a' := by
    intro a a' haa j hj
    rcases mem_union.mp hj with h1 | h1
    · exact mem_union_left _ (haa h1)
    obtain ⟨hz, i, hi, he⟩ := (mem_filter.mp h1).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hz, i, haa hi, hm i j he⟩)
  exact Disjoint.mono_left (iter_sub hs Subset.rfl _) d

private theorem sep_sub (h : G.Sub H) {X Y Z : Finset ι}
    (d : DSep H X Y Z) : DSep G X Y Z :=
  ⟨dir_sub h d.1, dir_sub h d.2⟩

/-- A parent path to y is also a path in the moral graph starting from y. -/
private theorem no_anc (d : DSep G {t} {y} ∅) : t ∉ ancestors G {y} := by
  let A := ancestors G ({y} ∪ {t} ∪ ∅)
  let f := addNeighbours G A ∅
  let R := f^[Fintype.card ι] {y}
  have hf : ∀ s, s ⊆ f s := fun _ => subset_union_left
  have h : ∀ i ∈ ancestors G {y}, i ∈ A ∧ i ∈ R := by
    apply anc_inv
    · intro i hi
      exact ⟨anc_start (by simp [mem_singleton.mp hi]), iter_start f hf _ _ hi⟩
    · rintro i j ⟨hi, hr⟩ he
      have hj : j ∈ A := anc_parent hi he
      refine ⟨hj, stable f hf {y} ?_⟩
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, notMem_empty _, i, hr,
        hi, hj, Or.inl he⟩)
  have hd := d.2
  simp only [DSepDir, sdiff_empty, disjoint_singleton_right] at hd
  exact fun ht => hd (h t ht).2

private theorem isolated_dir {X Y Z : Finset ι} (p : ι → Prop)
    (hx : ∀ i ∈ X, p i) (hy : ∀ i ∈ Y, ¬ p i)
    (hstep : ∀ i j, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → p i → p j) :
    DSepDir G X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  have inv : ∀ n : ℕ, ∀ i ∈ (addNeighbours G A Z)^[n] (X \ Z), p i := by
    apply iter_inv
    · exact fun i hi => hx i (mem_sdiff.mp hi).1
    · intro a ha j hj
      rcases mem_union.mp hj with h | h
      · exact ha j h
      obtain ⟨_, i, hi, he⟩ := (mem_filter.mp h).2
      exact hstep i j he (ha i hi)
  exact disjoint_left.mpr fun i hi hj => hy i (mem_sdiff.mp hj).1 (inv _ i hi)

/-- A root outside the ancestors of y is isolated in the relevant moral
graph, even when conditioning on other roots. -/
private theorem root_sep {Z : Finset ι} (ht : G t = ∅)
    (hz : ∀ i ∈ Z, G i = ∅) (hn : t ∉ ancestors G {y}) :
    DSep G {t} {y} Z := by
  let A := ancestors G ({t} ∪ {y} ∪ Z)
  have ha : ∀ i ∈ A, i = t ∨ i ∈ Z ∨ i ∈ ancestors G {y} := by
    apply anc_inv
    · intro i hi
      simp only [mem_union, mem_singleton] at hi
      rcases hi with (rfl | rfl) | hi
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (anc_start (mem_singleton_self _)))
      · exact Or.inr (Or.inl hi)
    · intro i j hi he
      rcases hi with rfl | h | h
      · simp [ht] at he
      · simp [hz i h] at he
      · exact Or.inr (Or.inr (anc_parent h he))
  have he : ∀ i ∈ A, t ∉ G i := by
    intro i hi h
    rcases ha i hi with rfl | h' | h'
    · simp [ht] at h
    · simp [hz i h'] at h
    · exact hn (anc_parent h' h)
  have hty : y ≠ t := by
    rintro rfl
    exact hn (anc_start (mem_singleton_self _))
  constructor
  · apply isolated_dir (fun i => i = t) (by simp) (by simp [hty])
    rintro i j ⟨_, hj, h⟩ rfl
    rcases h with h | h | ⟨c, hc, h, _⟩
    · simp [ht] at h
    · exact (he _ hj h).elim
    · exact (he c hc h).elim
  · apply isolated_dir (fun i => i ≠ t) (by simp [hty]) (by simp)
    rw [union_comm ({y} : Finset ι) {t}]
    rintro i j ⟨hi, _, h⟩ _ rfl
    rcases h with h | h | ⟨c, hc, _, h⟩
    · exact he _ hi h
    · simp [ht] at h
    · exact he c hc h

omit [Fintype ι] in
private theorem bar_sub (G : Graph ι) (Z : Finset ι) : (bar G Z).Sub G := by
  intro i
  by_cases hi : i ∈ Z <;> simp [bar, hi]

private theorem bar_sep (h : t ∉ ancestors G {y}) :
    DSep (bar G {t}) {t} {y} ∅ := by
  apply root_sep (by simp [bar]) (by simp)
  exact fun ht => h (anc_sub (bar_sub G _) Subset.rfl ht)

private theorem back_sep (q : DSep (under G {t}) {t} {b} ∅) :
    DSep (bar G {b}) {b} {t} ∅ := by
  apply bar_sep
  have h : ∀ i ∈ ancestors G {t}, i ∈ ancestors (under G {t}) {t} := by
    apply anc_inv
    · exact fun _ hi => anc_start hi
    · intro i j hi he
      by_cases hj : j = t
      · exact anc_start (mem_singleton.mpr hj)
      · exact anc_parent hi (mem_sdiff.mpr ⟨he, by simp [hj]⟩)
  exact fun hb => no_anc q.symm (h _ hb)

/-- Any parent path from y back to t that was lost when cutting incoming
edges to t and b must first reach b. -/
private theorem mediation_sep (d : DSep (bar G {t, b}) {t} {y} ∅)
    (h : DSep G {t} {b} ∅ ∨ DSep G {b} {y} ∅) : DSep (bar G {t}) {t} {y} ∅ := by
  apply bar_sep
  let A := ancestors (bar G {t, b}) {y}
  have ht : t ∉ A := no_anc d
  have inv : ∀ i ∈ ancestors G {y}, i ∈ A ∨ (b ∈ A ∧ i ∈ ancestors G {b}) := by
    apply anc_inv
    · exact fun _ hi => Or.inl (anc_start hi)
    · intro i j hi he
      rcases hi with hi | ⟨hb, hi⟩
      · by_cases e : i = b
        · subst i
          exact Or.inr ⟨hi, anc_parent (anc_start (mem_singleton_self _)) he⟩
        · have ne : i ≠ t := fun eq => ht (eq ▸ hi)
          exact Or.inl (anc_parent hi (by simp [bar, ne, e, he]))
      · exact Or.inr ⟨hb, anc_parent hi he⟩
  intro ha
  obtain ⟨hb, htb⟩ := (inv _ ha).resolve_left ht
  rcases h with s | n
  · exact no_anc s htb
  · exact no_anc n (anc_sub (bar_sub G _) Subset.rfl hb)

end GraphFacts

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) {v w t y a b : ι} {D E X : Finset ι}

open Function (update)

/-- Average over w with weights from the observational conditional given D. -/
private noncomputable def avg (w : ι) (D : Finset ι) (f : (∀ j, V j) → ℝ)
    (x : ∀ j, V j) : ℝ :=
  ∑ u : V w, cond M.joint {w} D (update x w u) * f (update x w u)

private theorem pos_marg (D : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private theorem total (hw : w ∉ D) (hvw : v ≠ w) :
    avg M w D (cond M.joint {v} (insert w D)) = cond M.joint {v} D := by
  funext x
  exact (cond_total M.joint hw hvw x (fun _ => pos_marg M _ _)).symm

private theorem unchanged (hw : w ∉ D) (hvw : v ≠ w) (x : ∀ j, V j) (u : V w) :
    cond M.joint {v} D (update x w u) = cond M.joint {v} D x := by
  apply cond_congr
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  simp [hw, Ne.symm hvw] at hi

private theorem avg_swap (hvw : v ≠ w) (hw : w ∉ D) (hv : v ∉ E)
    (f : (∀ j, V j) → ℝ) :
    avg M v D (avg M w E f) = avg M w E (avg M v D f) := by
  funext x
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Function.update_comm hvw s u x, unchanged M hv hvw.symm,
    Function.update_comm hvw.symm u s x, unchanged M hw hvw,
    mul_left_comm]

private theorem sum_one_var (w : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {w} x, f z = ∑ u : V w, f (update x w u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty w) x f

private theorem shape_avg (r : Fin 4 → ι) (hr : Function.Injective r) (x : ∀ j, V j) :
    (F.map r).eval M.joint x =
      avg M (r 3) {r 0} (avg M (r 2) {r 3} (avg M (r 0) ∅
        (cond M.joint {r 1} {r 0, r 2, r 3}))) x := by
  have h23 : r 2 ≠ r 3 := hr.ne (by decide)
  have h20 : r 2 ≠ r 0 := hr.ne (by decide)
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, ← off.eq_def]
  rw [sum_off_insert (by simp [h23] : r 2 ∉ ({r 3} : Finset ι)), sum_one_var]
  unfold avg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [unchanged M (by simp [h20] : r 2 ∉ ({r 0} : Finset ι)) h23.symm,
    sum_one_var, mul_left_comm]

/-- Conditional evaluated under the intervention on X at the current assignment. -/
private noncomputable def post (X : Finset ι) (v : ι) (D : Finset ι)
    (x : ∀ j, V j) : ℝ := cond (M.doJoint X x) {v} D x

private theorem post_empty (v : ι) (D : Finset ι) :
    post M ∅ v D = cond M.joint {v} D := by
  funext x
  simp only [post, M.doJoint_empty]

private theorem post_total (hw : w ∉ X) (hvw : v ≠ w)
    (weight : post M X w ∅ = cond M.joint {w} E) :
    post M X v ∅ = avg M w E (post M X v {w}) := by
  funext x
  have he : ∀ u : V w, M.doJoint X (update x w u) = M.doJoint X x := fun u =>
    M.doJoint_congr X fun i hi => Function.update_of_ne (by rintro rfl; exact hw hi) _ _
  have ht := cond_total (M.doJoint X x) (notMem_empty w) hvw x fun u => by
    rw [← he u]
    exact M.marg_doJoint_pos _ _ _
  unfold avg
  rw [← weight]
  simpa only [post, he, LawfulSingleton.insert_empty_eq] using ht

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem observe (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (h : DSep G {v} {w} D) :
    cond M.joint {v} (insert w D) = cond M.joint {v} D := by
  funext x
  have he := dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (by simpa using h)
  simpa only [M.doJoint_empty, singleton_union] using he

private theorem avg_weight (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (h : DSep G {v} {w} D) (f : (∀ j, V j) → ℝ) :
    avg M v (insert w D) f = avg M v D f := by
  funext x
  simp only [avg, observe M dc hG hvw hv hw h]

private theorem avg_drop (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (hwE : w ∉ E) (h : DSep G {v} {w} D) :
    avg M w E (cond M.joint {v} (insert w D)) = cond M.joint {v} D := by
  rw [observe M dc hG hvw hv hw h]
  funext x
  simp only [avg, unchanged M hw hvw, ← Finset.sum_mul,
    sum_cond_one M.joint hwE x (pos_marg M E x), one_mul]

private theorem exchange (hvX : v ∉ X) (hwX : w ∉ X) (hXD : Disjoint X D)
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (h : DSep (under (bar G X) {w}) {w} {v} (X ∪ D)) :
    post M X v (insert w D) = post M (X ∪ {w}) v D := by
  funext x
  exact dc.rule2 G hG M X {v} {w} D x x (fun _ _ => rfl)
    (by simp [hvX]) (by simp [hwX]) hXD (by simp [hvw]) (by simp [hv]) (by simp [hw])
    h.symm

private theorem remove_action (hvX : v ∉ X) (hwX : w ∉ X) (hvw : v ≠ w)
    (h : DSep (bar (bar G X) {w}) {w} {v} ∅) :
    post M (X ∪ {w}) v ∅ = post M X v ∅ := by
  have hd : DSep (bar (bar G X) {w}) {w} {v} X := by
    apply root_sep (by simp [bar]) _ (no_anc h)
    intro i hi
    by_cases e : i = w <;> simp [bar, hi, e]
  funext x
  exact dc.rule3 G hG M X {v} {w} ∅ x x (fun _ _ => rfl)
    (by simp [hvX]) (by simp [hwX]) (by simp) (by simp [hvw]) (by simp) (by simp)
    (by simpa using hd.symm)

private theorem no_action (hvw : v ≠ w) (h : DSep (bar G {w}) {w} {v} ∅) :
    post M {w} v ∅ = cond M.joint {v} ∅ := by
  simpa only [empty_union, post_empty] using
    remove_action M dc hG (notMem_empty v) (notMem_empty w) hvw (by simpa using h)

private theorem as_observation (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (h : DSep (under G {w}) {w} {v} D) :
    post M {w} v D = cond M.joint {v} (insert w D) := by
  simpa only [empty_union, post_empty] using
    (exchange M dc hG (notMem_empty v) (notMem_empty w) (by simp)
      hvw hv hw (by simpa using h)).symm

/-- Either independence involving A allows the A-average to be taken
inside the sum over the copy of T and eliminated. -/
private theorem reduce_a (hat : a ≠ t) (hab : a ≠ b) (htb : t ≠ b)
    (hya : y ≠ a) (hyt : y ≠ t) (hyb : y ≠ b)
    (kl : DSep G {t} {a} {b} ∨ DSep G {y} {a} {b, t}) :
    avg M a {b} (avg M t ∅ (cond M.joint {y} {t, a, b})) =
      avg M t ∅ (cond M.joint {y} {t, b}) := by
  rw [avg_swap M hat (by simp [htb]) (by simp), Finset.insert_comm t a]
  rcases kl with k | l
  · rw [← avg_weight M dc hG hat (by simp [hab]) (by simp [htb]) k.symm,
      total M (by simp [hat, hab]) hya]
  · rw [Finset.pair_comm b t] at l
    rw [avg_drop M dc hG hya (by simp [hyt, hyb]) (by simp [hat, hab])
      (by simp [hab]) l]

/-- In the two null-effect cases the weighted B-average of P(y | b)
equals the observational marginal. -/
private theorem null_effect (hyt : y ≠ t) (hyb : y ≠ b) (htb : t ≠ b)
    (d : DSep (bar G {t, b}) {t} {y} ∅)
    (sn : DSep G {t} {b} ∅ ∨ DSep G {b} {y} ∅) :
    post M {t} y ∅ = avg M b {t} (cond M.joint {y} {b}) := by
  rw [no_action M dc hG hyt (mediation_sep d sn)]
  symm
  rcases sn with s | n
  · have he := avg_weight M dc hG htb.symm (notMem_empty _) (notMem_empty _) s.symm
    rw [LawfulSingleton.insert_empty_eq] at he
    rw [he]
    simpa only [LawfulSingleton.insert_empty_eq] using total M (notMem_empty b) hyb
  · simpa only [LawfulSingleton.insert_empty_eq] using
      avg_drop M dc hG (E := {t}) hyb (notMem_empty _) (notMem_empty _) (by simp [htb.symm]) n.symm

private theorem front_door (hyt : y ≠ t) (hyb : y ≠ b) (htb : t ≠ b)
    (d : DSep (bar G {t, b}) {t} {y} ∅)
    (q : DSep (under G {t}) {t} {b} ∅) (r : DSep (under G {b}) {b} {y} {t}) :
    post M {t} y ∅ = avg M b {t} (avg M t ∅ (cond M.joint {y} {t, b})) := by
  have r' : DSep (under (bar G {t}) {b}) {b} {y} {t} := by
    apply sep_sub _ r
    intro i j hj
    exact mem_sdiff.mpr ⟨bar_sub G {t} i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  have cut : bar (bar G {b}) {t} = bar G {t, b} := by
    funext i
    by_cases h : i = t <;> simp [bar, h]
  have step : post M {t} y {b} = post M {b} y ∅ := by
    calc
      _ = post M ({t} ∪ {b}) y ∅ := by
        simpa only [LawfulSingleton.insert_empty_eq] using
          exchange M dc hG (X := {t}) (by simp [hyt]) (by simp [htb.symm]) (by simp)
            hyb (notMem_empty _) (notMem_empty _) (by simpa only [union_empty] using r')
      _ = post M ({b} ∪ {t}) y ∅ := by rw [union_comm]
      _ = post M {b} y ∅ :=
        remove_action M dc hG (X := {b}) (by simp [hyb]) (by simp [htb]) hyt (by rw [cut]; exact d)
  have pb : post M {t} b ∅ = cond M.joint {b} {t} := by
    simpa only [LawfulSingleton.insert_empty_eq] using
      as_observation M dc hG htb.symm (notMem_empty _) (notMem_empty _) q
  have pt := no_action M dc hG htb (back_sep q)
  rw [post_total M (by simp [htb.symm]) hyb pb, step,
    post_total M (by simp [htb]) hyt pt,
    as_observation M dc hG hyb (by simp [hyt]) (by simp [htb.symm]) r,
    Finset.pair_comm b t]

private theorem identify (hat : a ≠ t) (hab : a ≠ b) (htb : t ≠ b)
    (hya : y ≠ a) (hyt : y ≠ t) (hyb : y ≠ b)
    (d : DSep (bar G {t, b}) {t} {y} ∅)
    (casesC :
      ((DSep G {t} {a} {b} ∨ DSep G {y} {a} {b, t}) ∧
        (DSep G {t} {b} ∅ ∨
          (DSep (under G {t}) {t} {b} ∅ ∧ DSep (under G {b}) {b} {y} {t}))) ∨
      (DSep G {t} {y} {a, b} ∧ (DSep G {t} {b} ∅ ∨ DSep G {b} {y} ∅))) :
    avg M b {t} (avg M a {b} (avg M t ∅ (cond M.joint {y} {t, a, b}))) =
      post M {t} y ∅ := by
  rcases casesC with ⟨kl, hs⟩ | ⟨m, sn⟩
  · rw [reduce_a M dc hG hat hab htb hya hyt hyb kl]
    rcases hs with s | ⟨q, r⟩
    · have hw := avg_weight M dc hG htb (notMem_empty _) (notMem_empty _) s
      rw [LawfulSingleton.insert_empty_eq] at hw
      rw [null_effect M dc hG hyt hyb htb d (Or.inl s), ← hw,
        total M (by simp [htb]) hyt]
    · exact (front_door M dc hG hyt hyb htb d q r).symm
  · rw [avg_drop M dc hG hyt (by simp [hya, hyb]) (by simp [hat.symm, htb])
        (notMem_empty _) m.symm,
      total M (by simp [hab]) hya, null_effect M dc hG hyt hyb htb d sn]

end Probability

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil,
    LawfulSingleton.insert_empty_eq, bar_empty, under_empty] at hc
  rw [shape_avg M r hr x, M.effect_eq_cond hG]
  exact congrFun (identify M (dc n card) hG
    (a := r 2) (t := r 0) (b := r 3) (y := r 1)
    (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide))
    (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide)) hc.1 hc.2) x

end IdTheory.Discovered.Shape41

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape41.F IdTheory.Discovered.Shape41.C :=
  IdTheory.Discovered.Shape41.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape41.F IdTheory.Discovered.Shape41.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape41.sufficient

#print axioms IdTheory.Discovered.Shape41.sufficient
