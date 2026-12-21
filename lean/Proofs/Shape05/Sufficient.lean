import IdTheory

namespace IdTheory.Discovered.Shape05

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b, t) P(b | t) P(y | a, b). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0, 3}), (3, {0}), (1, {2, 3})] }

/-- The criterion: (((T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G))). -/
def C : Crit 4 := (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [3] []) (.dsep ⟨[], []⟩ [0] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [2] []) (.dsep ⟨[], []⟩ [0] [3] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [3] [2])))))))))
section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem iterate_finset_subset (f : Finset ι → Finset ι) {S U : Finset ι}
    (hS : S ⊆ U) (hf : ∀ R ⊆ U, f R ⊆ U) (n : ℕ) :
    (f^[n]) S ⊆ U := by
  induction n with
  | zero => exact hS
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact hf _ ih

private theorem iterate_finset_fixed (f : Finset ι → Finset ι)
    (hf : ∀ S, S ⊆ f S) (S : Finset ι) :
    f ((f^[Fintype.card ι]) S) = (f^[Fintype.card ι]) S := by
  have h : ∀ n, f ((f^[n]) S) = (f^[n]) S ∨ n ≤ ((f^[n]) S).card := by
    intro n
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with e | hcard
      · exact Or.inl (congrArg f e)
      · by_cases e : f (f ((f^[n]) S)) = f ((f^[n]) S)
        · exact Or.inl e
        · by_cases e' : f ((f^[n]) S) = (f^[n]) S
          · exact False.elim (e (congrArg f e'))
          · have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne (hf _) (Ne.symm e'))
            exact Or.inr (Nat.lt_of_le_of_lt hcard hlt)
  rcases h (Fintype.card ι) with e | hcard
  · exact e
  · by_contra hne
    have hlt := Finset.card_lt_card (ssubset_of_subset_of_ne (hf _) (Ne.symm hne))
    exact (not_lt_of_ge (Finset.card_le_univ _)) (Nat.lt_of_le_of_lt hcard hlt)

private theorem dsep_bar_of_not_ancestor {G : Graph ι} {t y : ι}
    (hty : t ≠ y) (ht : t ∉ ancestors G {y}) :
    DSep (bar G {t}) {y} {t} ∅ := by
  let H := bar G {t}
  let U := ancestors G {y}
  let A := ancestors H ({y} ∪ {t} ∪ ∅)
  have hy : y ∈ U := by
    change y ∈ ((addParents G)^[Fintype.card ι]) {y}
    generalize Fintype.card ι = n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have hclosed : addParents G U = U :=
    iterate_finset_fixed (addParents G) (fun _ _ hi => mem_union_left _ hi) {y}
  have hparent {i j : ι} (hi : i ∈ U) (hj : j ∈ G i) : j ∈ U := by
    rw [← hclosed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, ⟨i, hi, hj⟩⟩)
  have Ht : H t = ∅ := by simp [H, bar]
  have HA : A ⊆ insert t U := by
    apply iterate_finset_subset
    · intro i hi
      simp only [union_empty, mem_union, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact mem_insert_of_mem hy
      · exact mem_insert_self _ _
    · intro R hR j hj
      rcases mem_union.mp hj with hj | hj
      · exact hR hj
      · obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
        rcases Finset.mem_insert.mp (hR hi) with rfl | hi'
        · simp [Ht] at hp
        · apply mem_insert_of_mem
          apply hparent hi'
          by_cases e : i = t
          · subst i
            simp [Ht] at hp
          · simpa [H, bar, e] using hp
  have Hno {i : ι} (hi : i ∈ A) : t ∉ H i := by
    intro hp
    rcases Finset.mem_insert.mp (HA hi) with rfl | hi'
    · simp [Ht] at hp
    · apply ht (hparent hi' ?_)
      by_cases e : i = t
      · subst i
        simp [Ht] at hp
      · simpa [H, bar, e] using hp
  have no_adj_in (i : ι) : ¬ moralAdj H A i t := by
    rintro ⟨hi, _, hp | hp | ⟨c, hc, _, hp⟩⟩
    · exact Hno hi hp
    · simp [Ht] at hp
    · exact Hno hc hp
  have no_adj_out (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hp | hp | ⟨c, hc, hp, _⟩⟩
    · simp [Ht] at hp
    · exact Hno hi hp
    · exact Hno hc hp
  constructor
  · change Disjoint (((addNeighbours H A ∅)^[Fintype.card ι]) ({y} \ ∅)) ({t} \ ∅)
    simp only [sdiff_empty, disjoint_singleton_right]
    have hreach : ((addNeighbours H A ∅)^[Fintype.card ι]) {y} ⊆ univ.erase t := by
      apply iterate_finset_subset
      · simp [hty.symm]
      · intro R hR j hj
        rcases mem_union.mp hj with hj | hj
        · exact hR hj
        · obtain ⟨i, _, hji⟩ := (mem_filter.mp hj).2.2
          exact mem_erase.mpr ⟨fun e => no_adj_in i (e ▸ hji), mem_univ _⟩
    exact fun hj => (notMem_erase t univ) (hreach hj)
  · change Disjoint
      (((addNeighbours H (ancestors H ({t} ∪ {y} ∪ ∅)) ∅)^[Fintype.card ι])
        ({t} \ ∅)) ({y} \ ∅)
    rw [union_comm ({t} : Finset ι) {y}]
    change Disjoint (((addNeighbours H A ∅)^[Fintype.card ι]) ({t} \ ∅)) ({y} \ ∅)
    have hfixed : addNeighbours H A ∅ {t} = {t} := by
      apply subset_antisymm
      · intro j hj
        rcases mem_union.mp hj with hj | hj
        · exact hj
        · obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2.2
          obtain rfl := mem_singleton.mp hi
          exact False.elim (no_adj_out j hji)
      · exact fun _ hj => mem_union_left _ hj
    simp [Function.iterate_fixed hfixed, hty]

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem obs_drop {G : Graph ι} (dc : DoCalculus ι V) (hG : Acyclic G)
    (M : Model G V) {Y Z W : Finset ι} (hYZ : Disjoint Y Z)
    (hYW : Disjoint Y W) (hZW : Disjoint Z W) (h : DSep G Y Z W) (z : ∀ i, V i) :
    cond M.joint Y (Z ∪ W) z = cond M.joint Y W z := by
  simpa only [bar_empty, empty_union, M.doJoint_empty] using
    dc.rule1 G hG M ∅ Y Z W z z (fun _ _ => rfl)
      (disjoint_empty_left _) (disjoint_empty_left _) (disjoint_empty_left _) hYZ hYW hZW
      (by simpa only [bar_empty, empty_union] using h)

private theorem cond_update_same (P : (∀ i, V i) → ℝ) {w v : ι} {D : Finset ι}
    (hwv : w ≠ v) (hwD : w ∉ D) (z : ∀ i, V i) (u : V w) :
    cond P {v} D (Function.update z w u) = cond P {v} D z :=
  cond_congr P _ _ fun i hi =>
    Function.update_of_ne (by rintro rfl; simp [hwv, hwD] at hi) _ _

private theorem sum_cond_fixed (P : (∀ i, V i) → ℝ) {w : ι} {D : Finset ι}
    (hw : w ∉ D) (z : ∀ i, V i) (hpos : 0 < marg P D z) (q : (∀ i, V i) → ℝ)
    (hq : ∀ u : V w, q (Function.update z w u) = q z) :
    (∑ u : V w, cond P {w} D (Function.update z w u) * q (Function.update z w u)) =
      q z := by
  simp only [hq, ← Finset.sum_mul, sum_cond_one P hw z hpos, one_mul]

private noncomputable def pair_sum (P : (∀ i, V i) → ℝ) (a b : ι) (D : Finset ι)
    (q : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off {a, b} x, (cond P {b} D z * cond P {a} (insert b D) z) * q z

private theorem pair_weight (P : (∀ i, V i) → ℝ) (a b : ι) (D : Finset ι)
    (z : ∀ i, V i) (hpos : 0 < marg P (insert b D) z) :
    cond P {b} D z * cond P {a} (insert b D) z = cond P {a, b} D z := by
  rw [cond_mul_cond P b a D z hpos.ne']
  simp [cond, insert_union, singleton_union]

private theorem pair_sum_swap (P : (∀ i, V i) → ℝ) (a b : ι) (D : Finset ι)
    (q : (∀ i, V i) → ℝ) (x : ∀ i, V i) (hpos : ∀ S z, 0 < marg P S z) :
    pair_sum P a b D q x = pair_sum P b a D q x := by
  simp only [pair_sum, pair_weight P _ _ _ _ (hpos _ _)]
  rw [pair_comm a b]

private theorem pair_sum_reduce (P : (∀ i, V i) → ℝ) {a b : ι} {D : Finset ι}
    (hab : a ≠ b) (haD : a ∉ D) (q g : (∀ i, V i) → ℝ) (x : ∀ i, V i)
    (hinner : ∀ z,
      (∑ u : V a, cond P {a} (insert b D) (Function.update z a u) *
        q (Function.update z a u)) = g z) :
    pair_sum P a b D q x =
      ∑ u : V b, cond P {b} D (Function.update x b u) * g (Function.update x b u) := by
  unfold pair_sum
  rw [sum_off_insert (show a ∉ ({b} : Finset ι) by simpa using hab),
    ← (show insert b ∅ = ({b} : Finset ι) by simp), sum_off_insert (notMem_empty b), off_empty, sum_singleton]
  simp only [LawfulSingleton.insert_empty_eq]
  apply Finset.sum_congr rfl
  intro u _
  rw [← hinner, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [cond_update_same P hab haD, mul_assoc]

private theorem pair_sum_total (P : (∀ i, V i) → ℝ) {a b y : ι} {D : Finset ι}
    (hab : a ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (haD : a ∉ D) (hbD : b ∉ D)
    (hpos : ∀ S z, 0 < marg P S z) (x : ∀ i, V i) :
    pair_sum P a b D (cond P {y} (insert a (insert b D))) x = cond P {y} D x := by
  rw [pair_sum_reduce P hab haD _ (cond P {y} (insert b D)) x]
  · exact (cond_total P hbD hyb x (fun _ => hpos _ _)).symm
  · intro z
    exact (cond_total P (show a ∉ insert b D by simp [hab, haD]) hya z
      (fun _ => hpos _ _)).symm

private theorem pair_sum_marginal (P : (∀ i, V i) → ℝ) {a b y : ι} {D : Finset ι}
    (hab : a ≠ b) (hay : a ≠ y) (hby : b ≠ y) (haD : a ∉ D) (hbD : b ∉ D)
    (hpos : ∀ S z, 0 < marg P S z) (x : ∀ i, V i) :
    pair_sum P a b D (cond P {y} ∅) x = cond P {y} ∅ x := by
  rw [pair_sum_reduce P hab haD _ (cond P {y} ∅) x]
  · exact sum_cond_fixed P hbD x (hpos _ _) _ (cond_update_same P hby (notMem_empty b) x)
  · intro z
    exact sum_cond_fixed P (by simp [hab, haD]) z (hpos _ _) _
      (cond_update_same P hay (notMem_empty a) z)

private theorem pair_sum_drop_weight (P : (∀ i, V i) → ℝ) {t y a b : ι}
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (hya : y ≠ a) (hyb : y ≠ b)
    (hpos : ∀ S z, 0 < marg P S z) (x : ∀ i, V i)
    (hy : ∀ z, cond P {y} {b} z = cond P {y} ∅ z)
    (ha : ∀ z, cond P {a} (insert b {t}) z = cond P {a} {b} z) :
    pair_sum P a b {t} (cond P {y} {a, b}) x = cond P {y} ∅ x := by
  rw [pair_sum_reduce P hab (by simpa using hat) _ (cond P {y} {b}) x]
  · simp only [hy]
    exact sum_cond_fixed P (by simpa using hbt) x (hpos _ _) _
      (cond_update_same P hyb.symm (notMem_empty b) x)
  · intro z
    simp only [ha]
    exact (cond_total P (by simpa using hab) hya z (fun _ => hpos _ _)).symm

private theorem pair_sum_drop_outcome (P : (∀ i, V i) → ℝ) {t y a b : ι}
    (hab : a ≠ b) (hat : a ≠ t) (hay : a ≠ y) (hyb : y ≠ b)
    (hpos : ∀ S z, 0 < marg P S z) (x : ∀ i, V i)
    (hb : ∀ z, cond P {b} {t} z = cond P {b} ∅ z)
    (hy : ∀ z, cond P {y} {a, b} z = cond P {y} {b} z) :
    pair_sum P a b {t} (cond P {y} {a, b}) x = cond P {y} ∅ x := by
  rw [pair_sum_reduce P hab (by simpa using hat) _ (cond P {y} {b}) x]
  · simp only [hb]
    simpa using (cond_total P (notMem_empty b) hyb x (fun _ => hpos _ _)).symm
  · intro z
    simp only [hy]
    exact sum_cond_fixed P (by simp [hab, hat]) z (hpos _ _) _
      (cond_update_same P hay (by simpa using hab) z)

end

theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  simp only [F, Term.map, Term.eval, image_insert, image_singleton, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  set t := r 0
  set y := r 1
  set a := r 2
  set b := r 3
  let P := M.joint
  have hpos (D : Finset (Fin n)) (z : ∀ i, Fin (card i)) : 0 < marg P D z := by
    simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ D z
  have hform :
      (∑ z ∈ off {a, b} x, cond P {a} {t, b} z *
        (cond P {b} {t} z * cond P {y} {a, b} z)) =
      pair_sum P a b {t} (cond P {y} {a, b}) x := by
    simp only [pair_sum, pair_comm t b, mul_assoc, mul_left_comm]
  suffices h : (∑ z ∈ off {a, b} x, cond P {a} {t, b} z *
      (cond P {b} {t} z * cond P {y} {a, b} z)) = M.effect t y x by
    refine (Finset.sum_congr ?_ fun _ _ => rfl).trans h
    ext z
    simp [off]
  rw [hform, M.effect_eq_cond hG]
  have observe {U Z W : Finset (Fin n)} (hs : DSep G U Z W)
      (hUZ : Disjoint U Z) (hUW : Disjoint U W) (hZW : Disjoint Z W)
      (z : ∀ i, Fin (card i)) : cond P U (Z ∪ W) z = cond P U W z :=
    obs_drop (dc n card) hG M hUZ hUW hZW hs z
  have no_effect (hn : t ∉ ancestors G {y}) :
      cond (M.doJoint {t} x) {y} ∅ x = cond P {y} ∅ x := by
    simpa only [bar_empty, empty_union, ancestors_empty, sdiff_empty, M.doJoint_empty] using
      (dc n card).rule3 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
        (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
        (by simpa only [bar_empty, empty_union, ancestors_empty, sdiff_empty] using
          dsep_bar_of_not_ancestor hty hn)
  rcases hc with ⟨_, hs, hi⟩ | ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hn, hs, hi⟩ |
    ⟨hn, hs, hi⟩ | ⟨hn, hs, hi⟩ | ⟨hn, hs, hi⟩
  · have exchange : cond P {y} {t} x = cond (M.doJoint {t} x) {y} ∅ x := by
      simpa only [bar_empty, empty_union, union_empty, M.doJoint_empty] using
        (dc n card).rule2 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
          (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
          (by simpa only [bar_empty, empty_union] using hs.symm)
    have hsets : ({t} : Finset (Fin n)) ∪ {a, b} = insert a (insert b {t}) := by
      ext i
      simp [or_left_comm, or_comm]
    have hy' : cond P {y} (insert a (insert b {t})) = cond P {y} {a, b} := by
      funext z
      rw [← hsets]
      exact observe hi.symm (by simp [hty.symm])
        (by simp [hya, hyb])
        (by simp [hta, htb]) z
    rw [← exchange, ← pair_sum_total P hab hya hyb (by simpa using hta.symm)
      (by simpa using htb.symm) hpos x]
    rw [hy']
  · rw [no_effect hn]
    have hab' (z : ∀ i, Fin (card i)) :
        cond P {a, b} {t} z = cond P {a, b} ∅ z := by
      simpa only [union_empty] using
        observe hs.symm (by simp [hta, htb])
          (by simp) (by simp) z
    calc
      _ = pair_sum P a b ∅ (cond P {y} {a, b}) x := by
        simp only [pair_sum, pair_weight P _ _ _ _ (hpos _ _), hab']
      _ = _ := by
        simpa using pair_sum_total P hab hya hyb (notMem_empty a) (notMem_empty b) hpos x
  · rw [no_effect hn]
    have hy' : cond P {y} {a, b} = cond P {y} ∅ := by
      funext z
      simpa only [union_empty] using
        observe hs (by simp [hya, hyb])
          (by simp) (by simp) z
    rw [hy']
    exact pair_sum_marginal P hab hya.symm hyb.symm (by simpa using hta.symm)
      (by simpa using htb.symm) hpos x
  · rw [no_effect hn]
    apply pair_sum_drop_weight P hab hta.symm htb.symm hya hyb hpos x
    · intro z
      simpa only [union_empty] using
        observe hs (by simp [hyb]) (by simp) (by simp) z
    · intro z
      rw [← pair_comm t b, ← singleton_union]
      exact observe hi.symm (by simp [hta.symm]) (by simp [hab]) (by simp [htb]) z
  · rw [no_effect hn]
    apply pair_sum_drop_outcome P hab hta.symm hya.symm hyb hpos x
    · intro z
      simpa only [union_empty] using
        observe hs.symm (by simp [htb.symm]) (by simp) (by simp) z
    · intro z
      rw [← singleton_union]
      exact observe hi (by simp [hya]) (by simp [hyb]) (by simp [hab]) z
  · rw [no_effect hn, pair_sum_swap P a b {t} _ x hpos, pair_comm a b]
    apply pair_sum_drop_weight P hab.symm htb.symm hta.symm hyb hya hpos x
    · intro z
      simpa only [union_empty] using
        observe hs (by simp [hya]) (by simp) (by simp) z
    · intro z
      rw [← pair_comm t a, ← singleton_union]
      exact observe hi.symm (by simp [htb.symm]) (by simp [hab.symm]) (by simp [hta]) z
  · rw [no_effect hn, pair_sum_swap P a b {t} _ x hpos, pair_comm a b]
    apply pair_sum_drop_outcome P hab.symm htb.symm hyb.symm hya hpos x
    · intro z
      simpa only [union_empty] using
        observe hs.symm (by simp [hta.symm]) (by simp) (by simp) z
    · intro z
      rw [← singleton_union]
      exact observe hi (by simp [hyb]) (by simp [hya]) (by simp [hab.symm]) z

end IdTheory.Discovered.Shape05

example : IdTheory.Sufficient IdTheory.Discovered.Shape05.F IdTheory.Discovered.Shape05.C :=
  IdTheory.Discovered.Shape05.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape05.F IdTheory.Discovered.Shape05.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape05.sufficient

#print axioms IdTheory.Discovered.Shape05.sufficient
