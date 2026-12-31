import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape31

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | a) P(t | b) P(y | a, b, t))) / ((sum_{b, y} P(b | a) P(t | b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {2}) (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 {2}) (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: (((({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {B} | {T, A} in G)) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({Y} ⊥ {A, B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A, B} in G[under T])) ∨ (({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {T, B} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [3] [0, 2])) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.or (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [3]))))))
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Both closures in the definition of d-separation grow by inflationary steps.
omit [Fintype ι] [DecidableEq ι] in
private theorem grows (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) (k : ℕ) : S ⊆ f^[k] S := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

private theorem closed_iter (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) : f (f^[Fintype.card ι] S) ⊆ f^[Fintype.card ι] S := by
  have bound : ∀ k : ℕ, ¬ f (f^[k] S) ⊆ f^[k] S → k < (f (f^[k] S)).card := by
    intro k
    induction k with
    | zero =>
      intro h
      exact Nat.zero_le _ |>.trans_lt (card_lt_card (ssubset_def.mpr ⟨hf _, h⟩))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have prev : ¬ f (f^[k] S) ⊆ f^[k] S := by
        intro hs
        have e := Subset.antisymm hs (hf _)
        exact h (by rw [e]; exact hs)
      exact lt_of_le_of_lt (ih prev) (card_lt_card (ssubset_def.mpr ⟨hf _, h⟩))
  by_contra h
  exact (not_lt_of_ge (card_le_univ _)) (bound _ h)

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_bound (f : Finset ι → Finset ι) {S D : Finset ι}
    (h : S ⊆ D) (step : ∀ R, R ⊆ D → f R ⊆ D) (k : ℕ) : f^[k] S ⊆ D := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

private theorem anc_self (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  grows (addParents G) (fun _ => subset_union_left) S _

private theorem anc_parent (G : Graph ι) (S : Finset ι) {i j : ι}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S :=
  closed_iter (addParents G) (fun _ => subset_union_left) S
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩))

private theorem anc_bound (G : Graph ι) {S D : Finset ι}
    (h : S ⊆ D) (hp : ∀ i ∈ D, G i ⊆ D) : ancestors G S ⊆ D := by
  apply iter_bound (addParents G) h
  intro R hr j hj
  rcases mem_union.mp hj with hj | hj
  · exact hr hj
  obtain ⟨_, i, hi, he⟩ := mem_filter.mp hj
  exact hp i (hr hi) he

private theorem not_anc_pair {G : Graph ι} {t a b : ι}
    (ha : t ∉ ancestors G {a}) (hb : t ∉ ancestors G {b}) :
    t ∉ ancestors G {a,b} := by
  have h : ancestors G {a,b} ⊆ ancestors G {a} ∪ ancestors G {b} := by
    apply anc_bound
    · rw [Finset.insert_eq]
      exact union_subset_union (anc_self _ _) (anc_self _ _)
    · intro i hi j hj
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (anc_parent _ _ hi hj)
      · exact mem_union_right _ (anc_parent _ _ hi hj)
  exact fun ht => (mem_union.mp (h ht)).elim ha hb

-- Every ancestor of b is reachable from b in the relevant moral graph.
private theorem not_anc_of_sep {G : Graph ι} {t b : ι} (h : DSep G {t} {b} ∅) :
    t ∉ ancestors G {b} := by
  let A := ancestors G ({b} ∪ {t} ∪ ∅)
  let f := addNeighbours G A ∅
  let R := f^[Fintype.card ι] {b}
  have hf : ∀ S, S ⊆ f S := fun _ => subset_union_left
  have sub : ancestors G {b} ⊆ A ∩ R := by
    apply anc_bound
    · apply subset_inter
      · exact Subset.trans (by simp : ({b} : Finset ι) ⊆ {b} ∪ {t} ∪ ∅) (anc_self _ _)
      · exact grows f hf _ _
    · intro i hi j hj
      obtain ⟨hiA, hiR⟩ := mem_inter.mp hi
      have hjA : j ∈ A := anc_parent _ _ hiA hj
      exact mem_inter.mpr ⟨hjA, closed_iter f hf {b}
        (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, notMem_empty _,
          i, hiR, hiA, hjA, Or.inl hj⟩))⟩
  have dis : Disjoint R {t} := by
    have hd := h.2
    unfold DSepDir at hd
    simpa only [sdiff_empty] using hd
  exact fun ht => disjoint_left.mp dis (mem_inter.mp (sub ht)).2 (mem_singleton_self _)

-- In the barred graph t is isolated on the ancestors of S and t.
private theorem sep_bar {G : Graph ι} {t : ι} {S : Finset ι}
    (ht : t ∉ ancestors G S) : DSep (bar G {t}) S {t} ∅ := by
  let H := bar G {t}
  let A := ancestors H (S ∪ {t} ∪ ∅)
  have hts : t ∉ S := fun h => ht (anc_self G S h)
  have hpar : ∀ i ∈ A, H i ⊆ ancestors G S := by
    have hl : ∀ i ∈ insert t (ancestors G S), H i ⊆ ancestors G S := by
      intro i hi
      by_cases e : i = t
      · simp [H, bar, e]
      · have hi' := (mem_insert.mp hi).resolve_left e
        simp only [H, bar, mem_singleton, ite_eq_right e]
        exact fun _ hj => anc_parent G S hi' hj
    have sub : A ⊆ insert t (ancestors G S) := by
      apply anc_bound
      · rw [union_empty, union_comm, ← Finset.insert_eq]
        exact insert_subset_insert t (anc_self _ _)
      · exact fun i hi => Subset.trans (hl i hi) (subset_insert _ _)
    exact fun i hi => hl i (sub hi)
  have iso : ∀ i j, moralAdj H A i j → i ≠ t ∧ j ≠ t := by
    intro i j he
    obtain ⟨hi, hj, he⟩ := he
    rcases he with he | he | ⟨c, hc, hi', hj'⟩
    · exact ⟨by rintro rfl; simp [H, bar] at he, fun e => ht (e ▸ hpar i hi he)⟩
    · exact ⟨fun e => ht (e ▸ hpar j hj he), by rintro rfl; simp [H, bar] at he⟩
    · exact ⟨fun e => ht (e ▸ hpar c hc hi'), fun e => ht (e ▸ hpar c hc hj')⟩
  constructor
  · unfold DSepDir
    simp only [sdiff_empty, disjoint_singleton_right]
    have sub : (addNeighbours H A ∅)^[Fintype.card ι] S ⊆ univ.erase t := by
      apply iter_bound
      · intro i hi
        exact mem_erase.mpr ⟨by rintro rfl; exact hts hi, mem_univ _⟩
      · intro R hr j hj
        rcases mem_union.mp hj with hj | hj
        · exact hr hj
        obtain ⟨_, _, i, _, he⟩ := mem_filter.mp hj
        exact mem_erase.mpr ⟨(iso i j he).2, mem_univ _⟩
    exact fun h => notMem_erase t _ (sub h)
  · unfold DSepDir
    rw [union_comm ({t} : Finset ι) S]
    simp only [sdiff_empty]
    have sub : (addNeighbours H A ∅)^[Fintype.card ι] {t} ⊆ {t} := by
      apply iter_bound _ (Subset.rfl)
      intro R hr j hj
      rcases mem_union.mp hj with hj | hj
      · exact hr hj
      obtain ⟨_, _, i, hi, he⟩ := mem_filter.mp hj
      exact ((iso i j he).1 (mem_singleton.mp (hr hi))).elim
    exact Disjoint.mono_left sub (disjoint_singleton_left.mpr hts)

end GraphFacts

section Probability

open Function (update)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t y a b : ι}

private theorem marg_update (f : (∀ j, V j) → ℝ) {S : Finset ι}
    (ha : a ∉ S) (x : ∀ j, V j) (u : V a) :
    marg f S (update x a u) = marg f S x :=
  marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact ha hi) _ _

private theorem cond_update (f : (∀ j, V j) → ℝ) {S W : Finset ι}
    (ha : a ∉ S ∪ W) (x : ∀ j, V j) (u : V a) :
    cond f S W (update x a u) = cond f S W x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact ha hi) _ _

private theorem obs_pos (M : Model G V) (S : Finset ι) (z : ∀ j, V j) :
    0 < marg M.joint S z := by
  simpa only [Model.doJoint_empty] using M.marg_doJoint_pos ∅ S z

private theorem obs_cond_pos (M : Model G V) (S W : Finset ι) (z : ∀ j, V j) :
    0 < cond M.joint S W z := div_pos (obs_pos M _ _) (obs_pos M _ _)

private theorem obs_empty (hG : Acyclic G) (M : Model G V)
    (S : Finset ι) (z : ∀ j, V j) :
    cond M.joint S ∅ z = marg M.joint S z := by
  have h := M.sum_doJoint hG ∅ z
  rw [M.doJoint_empty] at h
  rw [cond, union_empty, marg_empty, h, div_one]

private theorem drop_obs (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {v : ι} {Z W : Finset ι} (hvz : v ∉ Z) (hvw : v ∉ W) (hzw : Disjoint Z W)
    (hsep : DSep G {v} Z W) (z : ∀ j, V j) :
    cond M.joint {v} (Z ∪ W) z = cond M.joint {v} W z := by
  have h := dc.rule1 G hG M ∅ {v} Z W z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simpa using hvz) (by simpa using hvw)
    hzw (by simpa using hsep)
  simpa only [Model.doJoint_empty] using h

private theorem exchange (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {S : Finset ι} (hty : t ≠ y) (ht : t ∉ S) (hy : y ∉ S)
    (hsep : DSep (under G {t}) {t} {y} S) (z : ∀ j, V j) :
    cond M.joint {y} (insert t S) z = cond (M.doJoint {t} z) {y} S z := by
  have h := dc.rule2 G hG M ∅ {y} {t} S z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simpa using hy)
    (by simpa using ht) (by simpa using hsep.symm)
  simpa only [Model.doJoint_empty, empty_union, singleton_union] using h

-- One summand of adjustment, with the intervention read from x.
private theorem adjust_term (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    {S : Finset ι} (hty : t ≠ y) (hy : y ∉ S) (hna : t ∉ ancestors G S)
    (hsep : DSep (under G {t}) {t} {y} S) (x z : ∀ j, V j) (hz : z t = x t) :
    marg M.joint S z * cond M.joint {y} (insert t S) z =
      marg (M.doJoint {t} x) (insert y S) z := by
  have ht : t ∉ S := fun h => hna (anc_self G S h)
  have h := dc.rule3 G hG M ∅ S {t} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simpa using ht) (by simp) (by simp)
    (by simpa using sep_bar hna)
  simp only [empty_union, Model.doJoint_empty, obs_empty hG M] at h
  rw [cond, union_empty, marg_empty, M.sum_doJoint hG, div_one] at h
  have he : M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr _ (by simpa using hz)
  rw [exchange dc hG M hty ht hy hsep, ← h, cond, singleton_union,
    mul_div_cancel₀ _ (M.marg_doJoint_pos _ _ _).ne', he]

private theorem adjust_one (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hna : t ∉ ancestors G {a}) (hsep : DSep (under G {t}) {t} {y} {a})
    (x : ∀ j, V j) :
    (∑ u : V a, marg M.joint {a} (update x a u) *
      cond M.joint {y} {t,a} (update x a u)) = M.effect t y x := by
  unfold Model.effect
  rw [← sum_marg_insert _ (w := a) (S := {y}) (by simp [hya.symm]) x]
  refine sum_congr rfl fun u _ => ?_
  rw [pair_comm a y]
  exact adjust_term dc hG M hty (by simp [hya]) hna hsep x _
    (Function.update_of_ne hta _ _)

private theorem adjust_pair (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hab : a ≠ b) (hna : t ∉ ancestors G {a,b})
    (hsep : DSep (under G {t}) {t} {y} {a,b}) (x : ∀ j, V j) :
    (∑ u : V a, ∑ v : V b, marg M.joint {a,b} (update (update x a u) b v) *
      cond M.joint {y} {t,a,b} (update (update x a u) b v)) = M.effect t y x := by
  unfold Model.effect
  rw [← sum_marg_insert _ (w := a) (S := {y}) (by simp [hya.symm]) x]
  refine sum_congr rfl fun u _ => ?_
  rw [← sum_marg_insert _ (w := b) (S := {a,y}) (by simp [hab.symm, hyb.symm])]
  refine sum_congr rfl fun v _ => ?_
  rw [show ({b,a,y} : Finset ι) = {y,a,b} by
    ext i; simp only [mem_insert, mem_singleton]; tauto]
  exact adjust_term dc hG M hty (by simp [hya,hyb]) hna hsep x _
    (by rw [Function.update_of_ne htb, Function.update_of_ne hta])

end Probability

section Normalization

open Function (update)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t y a b : ι}

private theorem sum_off_one (a : ι) (x : ∀ j, V j) (g : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {a} x, g z = ∑ u : V a, g (update x a u) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty a) x g

private noncomputable def weight (P : (∀ j, V j) → ℝ) (t a b : ι) (z : ∀ j, V j) :=
  cond P {b} {a} z * cond P {t} {b} z

private noncomputable def ratio (P : (∀ j, V j) → ℝ) (t y a b : ι) (x : ∀ j, V j) :=
  (∑ v : V b, weight P t a b (update x b v) *
    cond P {y} {t,a,b} (update x b v)) / (∑ v : V b, weight P t a b (update x b v))

private theorem denom (M : Model G V) (hty : t ≠ y) (hya : y ≠ a) (hyb : y ≠ b)
    (x : ∀ j, V j) :
    (∑ z ∈ off {y,b} x, weight M.joint t a b z * cond M.joint {y} {t,a,b} z) =
      ∑ v : V b, weight M.joint t a b (update x b v) := by
  rw [sum_off_insert (by simp [hyb] : y ∉ ({b} : Finset ι)), sum_off_one]
  refine sum_congr rfl fun v _ => ?_
  have hw (z : ∀ j, V j) (u : V y) :
      weight M.joint t a b (update z y u) = weight M.joint t a b z := by
    unfold weight
    rw [cond_update _ (by simp [hyb,hya]), cond_update _ (by simp [hty.symm,hyb])]
  simp only [hw, ← Finset.mul_sum]
  rw [sum_cond_one _ (by simp [hty.symm,hya,hyb]) _ (obs_pos M _ _), mul_one]

private theorem shape_eval (hG : Acyclic G) (M : Model G V)
    (r : Fin 4 → ι) (hr : Function.Injective r) (x : ∀ j, V j) :
    (F.map r).eval M.joint x =
      ∑ u : V (r 2), marg M.joint {r 2} (update x (r 2) u) *
        ratio M.joint (r 0) (r 1) (r 2) (r 3) (update x (r 2) u) := by
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_div, Formula.eval_prob,
    ← off.eq_def, ← mul_assoc, ← weight.eq_def, sum_off_one, obs_empty hG M]
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  simp only [denom M hty hya hyb, ratio]

private theorem ratio_const (M : Model G V) (x : ∀ j, V j) (q : ℝ)
    (h : ∀ v : V b, cond M.joint {y} {t,a,b} (update x b v) = q) :
    ratio M.joint t y a b x = q := by
  have pos : 0 < ∑ v : V b, weight M.joint t a b (update x b v) :=
    sum_pos (fun _ _ => mul_pos (obs_cond_pos M _ _ _) (obs_cond_pos M _ _ _))
      ⟨x b, mem_univ _⟩
  unfold ratio
  simp only [h, ← Finset.sum_mul, mul_div_cancel_left₀ _ pos.ne']

-- A common positive factor cancels when the remaining weights sum to one.
private theorem ratio_scaled (M : Model G V) (x : ∀ j, V j)
    (p : V b → ℝ) (c : ℝ) (hc : 0 < c) (hp : ∑ v, p v = 1)
    (hw : ∀ v, weight M.joint t a b (update x b v) = c * p v) :
    ratio M.joint t y a b x =
      ∑ v, p v * cond M.joint {y} {t,a,b} (update x b v) := by
  unfold ratio
  simp only [hw, mul_assoc, ← Finset.mul_sum, hp, mul_one, mul_div_cancel_left₀ _ hc.ne']

end Normalization

section Cases

open Function (update)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t y a b : ι}

-- The first disjunct gives P(y | t,a) by either of two cancellations.
private theorem ratio_A (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hab : a ≠ b) (h : DSep G {t} {a} {b} ∨ DSep G {y} {b} {t,a})
    (x : ∀ j, V j) :
    ratio M.joint t y a b x = cond M.joint {y} {t,a} x := by
  have hb : b ∉ ({t,a} : Finset ι) := by simp [htb.symm,hab.symm]
  rcases h with h | h
  · have chain (z : ∀ j, V j) :
        weight M.joint t a b z =
          cond M.joint {t} {a} z * cond M.joint {b} {t,a} z := by
      have hta' := drop_obs dc hG M (by simp [hta]) (by simp [htb])
        (by simp [hab]) h z
      rw [singleton_union, pair_comm a b] at hta'
      unfold weight
      rw [← hta', cond_mul_cond _ b t {a} _ (obs_pos M _ _).ne',
        cond_mul_cond _ t b {a} _ (obs_pos M _ _).ne', Finset.insert_comm t b]
    rw [cond_total M.joint hb hyb x (fun _ => obs_pos M _ _)]
    have e : ({b,t,a} : Finset ι) = {t,a,b} := by
      rw [Finset.insert_comm b t, pair_comm b a]
    rw [e]
    apply ratio_scaled M x (fun v => cond M.joint {b} {t,a} (update x b v))
      (cond M.joint {t} {a} x) (obs_cond_pos M _ _ _) (sum_cond_one _ hb x (obs_pos M _ _))
    intro v
    rw [chain, cond_update _ (by simp [htb.symm,hab.symm])]
  · apply ratio_const
    intro v
    have he := drop_obs dc hG M (by simp [hyb]) (by simp [hty.symm,hya])
      (by simpa using hb) h (update x b v)
    rw [singleton_union, Finset.insert_comm b t, pair_comm b a,
      cond_update _ (S := {y}) (W := {t,a}) (by simp [hyb.symm,htb.symm,hab.symm])] at he
    exact he

-- With Y independent of the whole pair the average is constant in a and b.
private theorem unconditional (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (h : DSep G {y} {a,b} {t}) (hsep : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ j, V j) :
    (∑ u : V a, marg M.joint {a} (update x a u) *
        ratio M.joint t y a b (update x a u)) = M.effect t y x := by
  have eq (u : V a) : ratio M.joint t y a b (update x a u) =
      cond M.joint {y} {t} x := by
    apply ratio_const
    intro v
    have he := drop_obs dc hG M (by simp [hya,hyb]) (by simp [hty.symm])
      (by simp [hta,htb]) h (update (update x a u) b v)
    rw [union_singleton,
      cond_update _ (S := {y}) (W := {t}) (by simp [hyb.symm,htb.symm]),
      cond_update _ (S := {y}) (W := {t}) (by simp [hya.symm,hta.symm])] at he
    exact he
  have norm := sum_cond_one M.joint (notMem_empty a) x (obs_pos M _ _)
  simp only [obs_empty hG M] at norm
  have he := exchange dc hG M hty (notMem_empty t) (notMem_empty y) hsep x
  rw [LawfulSingleton.insert_empty_eq] at he
  simp only [eq, ← Finset.sum_mul, norm, one_mul, he, M.effect_eq_cond hG]

-- With T independent of B, the normalized distribution of B is P(b | a).
private theorem joint_sum (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    (y : ι) (htb : t ≠ b) (hab : a ≠ b) (h : DSep G {t} {b} ∅)
    (x : ∀ j, V j) :
    (∑ u : V a, marg M.joint {a} (update x a u) *
      ratio M.joint t y a b (update x a u)) =
    (∑ u : V a, ∑ v : V b, marg M.joint {a,b} (update (update x a u) b v) *
      cond M.joint {y} {t,a,b} (update (update x a u) b v)) := by
  have hb : b ∉ ({a} : Finset ι) := by simp [hab.symm]
  have eq (z : ∀ j, V j) : ratio M.joint t y a b z =
      ∑ v : V b, cond M.joint {b} {a} (update z b v) *
        cond M.joint {y} {t,a,b} (update z b v) := by
    apply ratio_scaled M z _ (cond M.joint {t} ∅ z) (obs_cond_pos M _ _ _)
      (sum_cond_one _ hb z (obs_pos M _ _))
    intro v
    have he := drop_obs dc hG M (by simp [htb]) (by simp) (by simp) h (update z b v)
    rw [union_empty, cond_update _ (S := {t}) (W := ∅) (by simp [htb.symm])] at he
    rw [weight, he, mul_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [eq, Finset.mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← marg_update M.joint hb (update x a u) v]
  congr 1
  rw [cond, singleton_union, mul_div_cancel₀ _ (obs_pos M _ _).ne', pair_comm b a]

-- In the last case the joint sum marginalizes over A before adjustment for B.
private theorem reduce_B (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
    (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a) (hyb : y ≠ b)
    (hab : a ≠ b) (h : DSep G {y} {a} {t,b}) (x : ∀ j, V j) :
    (∑ u : V a, ∑ v : V b, marg M.joint {a,b} (update (update x a u) b v) *
      cond M.joint {y} {t,a,b} (update (update x a u) b v)) =
    (∑ v : V b, marg M.joint {b} (update x b v) *
      cond M.joint {y} {t,b} (update x b v)) := by
  rw [Finset.sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_marg_insert M.joint (w := a) (S := {b}) (by simp [hab]), Finset.sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [Function.update_comm hab]
  have he := drop_obs dc hG M (by simp [hya]) (by simp [hty.symm,hyb])
    (by simp [hta.symm,hab]) h (update (update x b v) a u)
  rw [singleton_union, Finset.insert_comm a t,
    cond_update _ (S := {y}) (W := {t,b}) (by simp [hya.symm,hta.symm,hab])] at he
  rw [he]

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
  specialize dc n card
  rw [shape_eval hG M r hr]
  rcases hc with ⟨h, hna, hsep⟩ | ⟨h, hsep⟩ | ⟨h, hna, hsep⟩ | ⟨h, hi, hsep⟩
  · simp only [ratio_A dc hG M hty hta htb hya hyb hab h]
    exact adjust_one dc hG M hty hta hya hna hsep x
  · exact unconditional dc hG M hty hta htb hya hyb h hsep x
  · rw [joint_sum dc hG M (r 1) htb hab h]
    exact adjust_pair dc hG M hty hta htb hya hyb hab
      (not_anc_pair hna (not_anc_of_sep h)) hsep x
  · rw [joint_sum dc hG M (r 1) htb hab h, reduce_B dc hG M hty hta hya hyb hab hi]
    exact adjust_one dc hG M hty htb hyb (not_anc_of_sep h) hsep x

end IdTheory.Discovered.Shape31

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape31.F IdTheory.Discovered.Shape31.C :=
  IdTheory.Discovered.Shape31.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape31.F IdTheory.Discovered.Shape31.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape31.sufficient

#print axioms IdTheory.Discovered.Shape31.sufficient
