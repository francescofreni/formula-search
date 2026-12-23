import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape48

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {} in G) ∨ (({A} ⊥ {Y} | {} in G) ∧ (({T} ⊥ {B} | {A} in G) ∨ ({B} ⊥ {Y} | {A} in G))))) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ¬(T ∈ An(Y) in G[bar A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.and (.dsep ⟨[], []⟩ [2] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [3] [1] [2]))))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.not (.anc ⟨[2], []⟩ 0 1))))))
section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {X Y Z A : Finset ι} {t a y : ι}

/- An increasing sequence of sets obtained by iteration has stabilized
   after as many steps as there are vertices. -/
private theorem closed_iter (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) :
    f (f^[Fintype.card ι] S) ⊆ f^[Fintype.card ι] S := by
  have grow (n : ℕ) (h : ¬ f (f^[n] S) ⊆ f^[n] S) :
      n < (f (f^[n] S)).card := by
    have hlt := Finset.card_lt_card (Finset.ssubset_def.mpr ⟨hf _, h⟩)
    induction n with
    | zero => exact lt_of_le_of_lt (Nat.zero_le _) hlt
    | succ n ih =>
      have hn : ¬ f (f^[n] S) ⊆ f^[n] S := by
        intro he
        have eq := Finset.Subset.antisymm he (hf _)
        rw [Function.iterate_succ_apply', eq] at h
        exact h he
      have ih' := ih hn (Finset.card_lt_card (Finset.ssubset_def.mpr ⟨hf _, hn⟩))
      rw [Function.iterate_succ_apply'] at hlt ⊢
      exact lt_of_le_of_lt ih' hlt
  intro i hi
  by_contra hn
  exact (Finset.card_le_univ _).not_gt (grow (Fintype.card ι) (fun e => hn (e hi)))

omit [Fintype ι] [DecidableEq ι] in
private theorem start_iter (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Finset.Subset.trans ih (hf _)

private theorem anc_start (G : Graph ι) (X : Finset ι) : X ⊆ ancestors G X :=
  start_iter _ (fun _ => Finset.subset_union_left) _ _

private theorem anc_parent {i j : ι} (hi : i ∈ ancestors G X) (hj : j ∈ G i) :
    j ∈ ancestors G X := by
  apply closed_iter (addParents G) (fun _ => Finset.subset_union_left) X
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem anc_ind (P : ι → Prop) (init : ∀ i ∈ X, P i)
    (step : ∀ i j, P i → j ∈ G i → P j) : ∀ i ∈ ancestors G X, P i := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨i, hi, hij⟩ := (mem_filter.mp h).2
      exact step i j (ih i hi) hij

private def reached (G : Graph ι) (A Z S : Finset ι) :=
  (addNeighbours G A Z)^[Fintype.card ι] S

private theorem reach_start (G : Graph ι) (A Z S : Finset ι) :
    S ⊆ reached G A Z S :=
  start_iter _ (fun _ => Finset.subset_union_left) _ _

private theorem reach_next {S : Finset ι} {i j : ι} (hi : i ∈ reached G A Z S)
    (hj : j ∉ Z) (hadj : moralAdj G A i j) : j ∈ reached G A Z S := by
  apply closed_iter (addNeighbours G A Z) (fun _ => Finset.subset_union_left) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, hadj⟩)

private theorem reach_ind {S : Finset ι} (P : ι → Prop) (init : ∀ i ∈ S, P i)
    (step : ∀ i j, P i → j ∉ Z → moralAdj G A i j → P j) :
    ∀ i ∈ reached G A Z S, P i := by
  unfold reached
  generalize Fintype.card ι = n
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨hn, i, hi, hij⟩ := (mem_filter.mp h).2
      exact step i j (ih i hi) hn hij

private theorem sep_sub_dir (sub : G.Sub H) (h : DSepDir H X Y Z) :
    DSepDir G X Y Z := by
  let S := X ∪ Y ∪ Z
  have ha : ancestors G S ⊆ ancestors H S :=
    anc_ind (fun i => i ∈ ancestors H S) (fun _ hi => anc_start H S hi)
      (fun i _ hi hj => anc_parent hi (sub i hj))
  apply Finset.disjoint_of_subset_left _ h
  apply reach_ind (fun i => i ∈ reached H (ancestors H S) Z (X \ Z))
    (fun _ hi => reach_start _ _ _ _ hi)
  rintro i j hi hj ⟨hiA, hjA, e⟩
  refine reach_next hi hj ⟨ha hiA, ha hjA, ?_⟩
  rcases e with e | e | ⟨c, hc, h1, h2⟩
  · exact Or.inl (sub i e)
  · exact Or.inr (Or.inl (sub j e))
  · exact Or.inr (Or.inr ⟨c, ha hc, sub c h1, sub c h2⟩)

private theorem sep_sub (sub : G.Sub H) (h : DSep H X Y Z) : DSep G X Y Z :=
  ⟨sep_sub_dir sub h.1, sep_sub_dir sub h.2⟩

/- An ancestor of t can still be reached from t by following parents
   when the outgoing edges of t have been cut. -/
private theorem no_anc_under (h : DSep (under G {t}) {t} {a} ∅) :
    a ∉ ancestors G {t} := by
  let H := under G {t}
  let A := ancestors H ({t} ∪ {a} ∪ ∅)
  let R := reached H A ∅ ({t} \ ∅)
  have ht : t ∈ A ∧ t ∈ R :=
    ⟨anc_start _ _ (by simp), reach_start _ _ _ _ (by simp)⟩
  have all : ∀ i ∈ ancestors G {t}, i ∈ A ∧ i ∈ R := by
    refine anc_ind (fun i => i ∈ A ∧ i ∈ R) (by simpa using ht) ?_
    intro i j hi hj
    by_cases eq : j = t
    · exact eq.symm ▸ ht
    have e : j ∈ H i := mem_sdiff.mpr ⟨hj, by simpa using eq⟩
    have hjA := anc_parent hi.1 e
    exact ⟨hjA, reach_next hi.2 (notMem_empty _) ⟨hi.1, hjA, Or.inl e⟩⟩
  intro ha
  exact Finset.disjoint_left.mp h.1 (all a ha).2 (by simp)

/- In the ancestral moral graph for rule 3, t is isolated. The other
   intervention vertices X are also roots, so conditioning on X creates
   no new adjacency at t. -/
private theorem sep_nonanc (h : t ∉ ancestors (bar G X) {y}) :
    DSep (bar (bar G X) {t}) {y} {t} X := by
  let H := bar (bar G X) {t}
  let A := ancestors H ({y} ∪ {t} ∪ X)
  have hy : y ≠ t := by
    rintro rfl
    exact h (anc_start _ _ (by simp))
  have roots (i : ι) (hi : i = t ∨ i ∈ X) : H i = ∅ := by
    rcases hi with rfl | hi
    · simp [H, bar]
    · simp [H, bar, hi]
  have sub (i : ι) : H i ⊆ bar G X i := by
    by_cases ht : i = t
    · rw [roots i (Or.inl ht)]
      exact empty_subset _
    · simp [H, bar, ht]
  have cover : ∀ i ∈ A, (i = t ∨ i ∈ X) ∨ i ∈ ancestors (bar G X) {y} := by
    refine anc_ind (fun i => (i = t ∨ i ∈ X) ∨ i ∈ ancestors (bar G X) {y}) ?_ ?_
    · intro i hi
      simp only [mem_union, mem_singleton] at hi
      rcases hi with (rfl | ht) | hx
      · exact Or.inr (anc_start _ _ (by simp))
      · exact Or.inl (Or.inl ht)
      · exact Or.inl (Or.inr hx)
    · intro i j hi hj
      rcases hi with hi | hi
      · rw [roots i hi] at hj
        exact False.elim (notMem_empty _ hj)
      · exact Or.inr (anc_parent hi (sub i hj))
  have noChild (i : ι) (hi : i ∈ A) : t ∉ H i := by
    rcases cover i hi with hi | hi
    · rw [roots i hi]
      exact notMem_empty _
    · exact fun ht => h (anc_parent hi (sub i ht))
  have noParent : H t = ∅ := roots t (Or.inl rfl)
  have iso (j : ι) : ¬ moralAdj H A t j := by
    rintro ⟨_, hj, e | e | ⟨c, hc, he, _⟩⟩
    · rw [noParent] at e
      exact notMem_empty _ e
    · exact noChild _ hj e
    · exact noChild _ hc he
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hit
    have e := mem_singleton.mp (mem_sdiff.mp hit).1
    have away : ∀ j ∈ reached H A X ({y} \ X), j ≠ t := by
      refine reach_ind (fun j => j ≠ t) ?_ ?_
      · intro j hj
        exact (mem_singleton.mp (mem_sdiff.mp hj).1).symm ▸ hy
      · rintro j k _ _ ⟨hj, hk, edge⟩ rfl
        apply iso j
        refine ⟨hk, hj, ?_⟩
        rcases edge with e | e | ⟨c, hc, h1, h2⟩
        · exact Or.inr (Or.inl e)
        · exact Or.inl e
        · exact Or.inr (Or.inr ⟨c, hc, h2, h1⟩)
    exact away i hi e
  · unfold DSepDir
    rw [union_comm ({t} : Finset ι) {y}]
    apply Finset.disjoint_left.mpr
    intro i hi hiy
    have onlyT : ∀ j ∈ reached H A X ({t} \ X), j = t := by
      refine reach_ind (fun j => j = t) (fun _ hj => mem_singleton.mp (mem_sdiff.mp hj).1) ?_
      rintro j k rfl _ he
      exact False.elim (iso k he)
    exact hy ((mem_singleton.mp (mem_sdiff.mp hiy).1).symm.trans (onlyT i hi))

end GraphFacts

section Probability

open Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t y a b : ι}
variable (p : (∀ i, V i) → ℝ)

/- The weight for b averages over a fresh value of t. -/
private noncomputable def weight (t a b : ι) (z : ∀ i, V i) : ℝ :=
  ∑ u : V t, cond p {b} {t, a} (update z t u) * cond p {t} ∅ (update z t u)

private noncomputable def response (t y a b : ι) (z : ∀ i, V i) : ℝ :=
  ∑ v : V b, weight p t a b (update z b v) * cond p {y} {a, b} (update z b v)

private noncomputable def expression (t y a b : ι) (x : ∀ i, V i) : ℝ :=
  ∑ u : V a, cond p {a} {t} (update x a u) * response p t y a b (update x a u)

private theorem sum_off_one (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = ∑ u : V i, f (update x i u) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty i) x f

private theorem cond_update {i j : ι} {D : Finset ι} (h : i ≠ j) (hd : i ∉ D)
    (x : ∀ k, V k) (u : V i) :
    cond p {j} D (update x i u) = cond p {j} D x :=
  cond_congr p _ _ fun k hk =>
    update_of_ne (by intro e; subst k; exact (show i ∉ ({j} : Finset ι) ∪ D by simp [h, hd]) hk) _ _

private theorem eval_expression (htb : t ≠ b) (hab : a ≠ b)
    (x : ∀ i, V i) :
    (Formula.sum {a, b} (.mul (.prob a {t}) (.mul (.prob y {a, b})
      (.sum {t} (.mul (.prob b {t, a}) (.prob t ∅)))))).eval p x =
    expression p t y a b x := by
  simp only [Formula.eval_sum, Formula.eval_prob, Formula.eval_mul, ← off.eq_def]
  rw [Finset.pair_comm a b, sum_off_insert (by simpa using hab.symm : b ∉ ({a} : Finset ι)),
      sum_off_one]
  unfold expression
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold response
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [pair_comm b a, sum_off_one,
      cond_update p hab.symm (by simpa using htb.symm : b ∉ ({t} : Finset ι))]
  unfold weight
  rw [mul_comm (cond p {y} _ _)]

variable (M : Model G V)

private theorem obs_pos (D : Finset ι) (x : ∀ i, V i) : 0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private theorem obs_sum {v : ι} {D : Finset ι} (hv : v ∉ D) (x : ∀ i, V i) :
    ∑ u : V v, cond M.joint {v} D (update x v u) = 1 :=
  sum_cond_one _ hv x (obs_pos M D x)

private theorem obs_total {v w : ι} {D : Finset ι} (hw : w ∉ D) (hvw : v ≠ w)
    (x : ∀ i, V i) :
    cond M.joint {v} D x =
      ∑ u : V w, cond M.joint {w} D (update x w u) *
        cond M.joint {v} (insert w D) (update x w u) :=
  cond_total _ hw hvw x (fun _ => obs_pos M _ _)

private theorem do_total {v w i : ι} (hiw : i ≠ w) (hvw : v ≠ w) (x : ∀ j, V j) :
    cond (M.doJoint {i} x) {v} ∅ x =
      ∑ u : V w, cond (M.doJoint {i} (update x w u)) {w} ∅ (update x w u) *
        cond (M.doJoint {i} (update x w u)) {v} {w} (update x w u) := by
  have e (u : V w) : M.doJoint {i} (update x w u) = M.doJoint {i} x := by
    apply M.doJoint_congr
    simpa only [mem_singleton, forall_eq] using (update_of_ne hiw u x)
  simp only [e]
  exact cond_total _ (notMem_empty w) hvw x fun u => by
    rw [← e u]
    exact M.marg_doJoint_pos _ _ _

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem obs_drop {v w : ι} {D : Finset ι} (hvw : v ≠ w)
    (hv : v ∉ D) (hw : w ∉ D) (hs : DSep G {v} {w} D) (x : ∀ i, V i) :
    cond M.joint {v} (insert w D) x = cond M.joint {v} D x := by
  have e := dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (by simpa using hs)
  simpa only [M.doJoint_empty, singleton_union] using e

private theorem obs_exchange {v w : ι} {D : Finset ι} (hvw : v ≠ w)
    (hv : v ∉ D) (hw : w ∉ D) (hs : DSep (under G {w}) {v} {w} D) (x : ∀ i, V i) :
    cond M.joint {v} (insert w D) x = cond (M.doJoint {w} x) {v} D x := by
  have e := dc.rule2 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (by simpa using hs)
  simpa only [M.doJoint_empty, empty_union, singleton_union] using e

private theorem remove_do {v w : ι} {X : Finset ι} (hvw : v ≠ w)
    (hv : v ∉ X) (hw : w ∉ X) (h : w ∉ ancestors (bar G X) {v}) (x : ∀ i, V i) :
    cond (M.doJoint (X ∪ {w}) x) {v} ∅ x = cond (M.doJoint X x) {v} ∅ x := by
  exact dc.rule3 G hG M X {v} {w} ∅ x x (fun _ _ => rfl)
    (by simp [hv]) (by simp [hw]) (by simp) (by simp [hvw]) (by simp) (by simp)
    (by simpa using sep_nonanc h)

private theorem no_effect {v w : ι} (hvw : v ≠ w) (h : w ∉ ancestors G {v})
    (x : ∀ i, V i) : cond (M.doJoint {w} x) {v} ∅ x = cond M.joint {v} ∅ x := by
  simpa only [M.doJoint_empty, empty_union] using
    remove_do M dc hG hvw (notMem_empty _) (notMem_empty _) (by simpa using h) x

/- Change the order of the two inner sums, keeping the value of the
   treatment outside the sum over its copy unchanged. -/
omit dc hG in
private theorem weight_sum (htb : t ≠ b) (a : ι) (x : ∀ i, V i) (g : V b → ℝ) :
    ∑ v : V b, weight p t a b (update x b v) * g v =
      ∑ u : V t, cond p {t} ∅ (update x t u) *
        ∑ v : V b, cond p {b} {t, a} (update (update x t u) b v) * g v := by
  unfold weight
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [update_comm htb.symm, cond_update p htb.symm (notMem_empty _)]
  ring

omit dc hG in
private theorem weight_total (htb : t ≠ b) (hab : a ≠ b) (x : ∀ i, V i) :
    ∑ v : V b, weight M.joint t a b (update x b v) = 1 := by
  have hb : b ∉ ({t, a} : Finset ι) := by simp [htb.symm, hab.symm]
  simpa only [mul_one, obs_sum M hb, obs_sum M (notMem_empty t)] using
    weight_sum M.joint htb a x (fun _ => 1)

private theorem weight_eq (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hs : DSep G {a} {t} ∅ ∨ DSep G {t} {b} {a}) (x : ∀ i, V i) :
    weight M.joint t a b x = cond M.joint {b} {a} x := by
  unfold weight
  rcases hs with hs | hs
  · rw [obs_total M (by simp [hta] : t ∉ ({a} : Finset ι)) htb.symm x]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e := obs_drop M dc hG hta (notMem_empty _) (notMem_empty _) hs.symm (update x t u)
    rw [mul_comm, show cond M.joint {t} {a} (update x t u) = _ from e]
  · have e (u : V t) : cond M.joint {b} {t, a} (update x t u) = cond M.joint {b} {a} x := by
      rw [obs_drop M dc hG htb.symm (by simp [hab.symm]) (by simp [hta]) hs.symm,
        cond_update M.joint htb (by simp [hta])]
    simp only [e, ← Finset.mul_sum, obs_sum M (notMem_empty t), mul_one]

/- In the first two cases the weights equal P(b | a). In the third
   case P(y | a,b) is constant in b, so the weights only need to sum to one. -/
private theorem response_obs (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b)
    (hs : (DSep G {a} {t} ∅ ∨ DSep G {t} {b} {a}) ∨ DSep G {b} {y} {a})
    (x : ∀ i, V i) : response M.joint t y a b x = cond M.joint {y} {a} x := by
  unfold response
  rcases hs with hs | hs
  · rw [obs_total M (by simp [hab.symm] : b ∉ ({a} : Finset ι)) hyb x]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [weight_eq M dc hG hta htb hab hs, Finset.pair_comm a b]
  · have e (v : V b) : cond M.joint {y} {a, b} (update x b v) = cond M.joint {y} {a} x := by
      rw [Finset.pair_comm a b,
        obs_drop M dc hG hyb (by simp [hya]) (by simp [hab.symm]) hs.symm,
        cond_update M.joint hyb.symm (by simp [hab.symm])]
    simp only [e, ← Finset.sum_mul, weight_total M htb hab, one_mul]

private theorem inactive (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) (hn : t ∉ ancestors G {y})
    (hs : DSep G {a} {t} ∅ ∨
      (DSep G {a} {y} ∅ ∧ (DSep G {t} {b} {a} ∨ DSep G {b} {y} {a})))
    (x : ∀ i, V i) : expression M.joint t y a b x = M.effect t y x := by
  rw [M.effect_eq_cond hG, no_effect M dc hG hty.symm hn]
  have h : (DSep G {a} {t} ∅ ∨ DSep G {t} {b} {a}) ∨ DSep G {b} {y} {a} := by
    rcases hs with h | ⟨_, h | h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  unfold expression
  simp only [response_obs M dc hG hta htb hab hya hyb h]
  rcases hs with hs | ⟨hs, _⟩
  · rw [obs_total M (notMem_empty a) hya x]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e : cond M.joint {a} {t} (update x a u) = cond M.joint {a} ∅ (update x a u) :=
      obs_drop M dc hG hta.symm (notMem_empty _) (notMem_empty _) hs _
    rw [e]
    rfl
  · have e (u : V a) : cond M.joint {y} {a} (update x a u) = cond M.joint {y} ∅ x :=
      (obs_drop M dc hG hya (notMem_empty _) (notMem_empty _) hs.symm _).trans
        (cond_update M.joint hya.symm (notMem_empty _) _ _)
    have ha : a ∉ ({t} : Finset ι) := by simp [hta.symm]
    simp only [e, ← Finset.sum_mul, obs_sum M ha, one_mul]

/- In the front-door case, summing out b and exchanging observation
   of a with intervention gives the law under do(a). -/
private theorem response_do (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {y} {a, b}) (ht : DSep (under G {t}) {t} {a} ∅)
    (ha : DSep (under G {a}) {a} {y} {t}) (x : ∀ i, V i) :
    response M.joint t y a b x = cond (M.doJoint {a} x) {y} ∅ x := by
  unfold response
  rw [weight_sum M.joint htb a x, do_total M hta.symm hty.symm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [no_effect M dc hG hta (no_anc_under ht),
      ← obs_exchange M dc hG hya (by simp [hty.symm]) (by simp [hta.symm]) ha.symm]
  apply congrArg (cond M.joint {t} ∅ (update x t u) * ·)
  have hb : b ∉ ({t, a} : Finset ι) := by simp [htb.symm, hab.symm]
  rw [Finset.pair_comm a t, obs_total M hb hyb]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.insert_comm b t, Finset.pair_comm b a,
      obs_drop M dc hG hty.symm (by simp [hya, hyb]) (by simp [hta, htb]) hs.symm,
      update_comm htb]
  rw [cond_update M.joint hty (by simp [hta, htb])]

/- Under do(t), rule 2 turns observation of a into intervention.
   Interception by a then permits removing do(t) by rule 3. -/
private theorem mediator (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (ha : DSep (under G {a}) {a} {y} {t}) (hn : t ∉ ancestors (bar G {a}) {y})
    (x : ∀ i, V i) :
    cond (M.doJoint {t} x) {y} {a} x = cond (M.doJoint {a} x) {y} ∅ x := by
  have sub : Graph.Sub (under (bar G {t}) {a}) (under G {a}) := by
    intro i
    by_cases hi : i = t
    · simp [under, bar, hi]
    · simp [under, bar, hi]
  have e := dc.rule2 G hG M {t} {y} {a} ∅ x x (fun _ _ => rfl)
    (by simp [hty]) (by simp [hta]) (by simp) (by simp [hya]) (by simp) (by simp)
    (by simpa using sep_sub sub ha.symm)
  rw [union_empty, union_comm ({t} : Finset ι) {a}] at e
  exact e.trans (remove_do M dc hG hty.symm (by simp [hya]) (by simp [hta]) hn x)

private theorem front_door (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {t} {y} {a, b}) (ht : DSep (under G {t}) {t} {a} ∅)
    (ha : DSep (under G {a}) {a} {y} {t}) (hn : t ∉ ancestors (bar G {a}) {y})
    (x : ∀ i, V i) : expression M.joint t y a b x = M.effect t y x := by
  rw [M.effect_eq_cond hG, do_total M hta hya]
  unfold expression
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : cond M.joint {a} {t} (update x a u) =
      cond (M.doJoint {t} (update x a u)) {a} ∅ (update x a u) :=
    obs_exchange M dc hG hta.symm (notMem_empty _) (notMem_empty _) ht.symm _
  rw [e, mediator M dc hG hty hta hya ha hn,
      response_do M dc hG hty hta htb hya hyb hab hs ht ha]

end Probability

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
  simp only [F, Formula.map, image_insert, image_singleton, image_empty]
  rw [eval_expression M.joint htb hab x]
  rcases hc with ⟨hn, hs⟩ | ⟨hs, ht, ha, hn⟩
  · exact inactive M (dc n card) hG hty hta htb hya hyb hab hn hs x
  · exact front_door M (dc n card) hG hty hta htb hya hyb hab hs ht ha hn x

end IdTheory.Discovered.Shape48

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape48.F IdTheory.Discovered.Shape48.C :=
  IdTheory.Discovered.Shape48.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape48.F IdTheory.Discovered.Shape48.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape48.sufficient

#print axioms IdTheory.Discovered.Shape48.sufficient
