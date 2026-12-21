import IdTheory

namespace IdTheory.Discovered.Shape08

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b, t) P(b) P(y | a, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0, 3}), (3, ∅), (1, {0, 2})] }

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {B} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0])) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [3] [1] [2, 0]))))))
private theorem addParents_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) : Monotone (addParents G) := by
  intro S U hSU j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hSU hj)
  · obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hSU hi, hp⟩)

private theorem parents_mem_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {S : Finset ι} {i j : ι}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  let A (k : ℕ) := (addParents G)^[k] S
  have step (k : ℕ) : A (k + 1) = addParents G (A k) :=
    Function.iterate_succ_apply' _ k S
  have inc (k : ℕ) : A k ⊆ A (k + 1) := by
    rw [step]
    exact subset_union_left
  have stable (k : ℕ) (h : (A k).card = (A (k + 1)).card) :
      (A (k + 1)).card = (A (k + 2)).card := by
    have e := eq_of_subset_of_card_le (inc k) h.ge
    rw [step (k + 1), ← e, ← step k]
    exact h
  -- The increasing parent closure has stabilized after at most |ι| steps.
  have eqCard : (A (Fintype.card ι + 1)).card = (A (Fintype.card ι)).card :=
    Nat.stabilises_of_monotone
      (monotone_nat_of_le_succ fun k => card_le_card (inc k))
      (fun k => card_le_univ (A k)) stable (Nat.le_succ _)
  have fixed := eq_of_subset_of_card_le (inc (Fintype.card ι)) eqCard.le
  change j ∈ A (Fintype.card ι)
  rw [fixed, step]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem dsep_bar_of_not_ancestor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {t b : ι} (htb : t ≠ b) (h : t ∉ ancestors G {b}) :
    DSep (bar G {t}) {b} {t} ∅ := by
  let H := bar G {t}
  let K := insert t (ancestors G {b})
  have root : H t = ∅ := by simp [H, bar]
  have parent {i j : ι} (hi : i ∈ K) (hj : j ∈ H i) : j ∈ ancestors G {b} := by
    have hit : i ≠ t := by
      rintro rfl
      simp [root] at hj
    have hi' := (mem_insert.mp hi).resolve_left hit
    exact parents_mem_ancestors hi' (by simpa [H, bar, hit] using hj)
  have closed : addParents H K ⊆ K := by
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hj
    · obtain ⟨i, hi, hp⟩ := (mem_filter.mp hj).2
      exact mem_insert_of_mem (parent hi hp)
  have seed : ({t} ∪ {b} : Finset ι) ⊆ K := by
    have self (k : ℕ) : b ∈ (addParents G)^[k] ({b} : Finset ι) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact mem_union_left _ ih
    exact union_subset (singleton_subset_iff.mpr (mem_insert_self _ _))
      (singleton_subset_iff.mpr (mem_insert_of_mem (self _)))
  have contained (k : ℕ) : (addParents H)^[k] ({t} ∪ {b}) ⊆ K := by
    induction k with
    | zero => exact seed
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (addParents_mono H ih).trans closed
  let A := ancestors H ({t} ∪ {b})
  -- Every parent of a node in A is an ancestor of b in G, so t is isolated.
  have noAdj (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hp | hp | ⟨c, hc, hp, _⟩⟩
    · simp [root] at hp
    · exact h (parent (contained _ hi) hp)
    · exact h (parent (contained _ hc) hp)
  have fromRoot : addNeighbours H A ∅ {t} = {t} := by
    ext i
    simp [addNeighbours, noAdj]
  have avoidsRoot (k : ℕ) : t ∉ (addNeighbours H A ∅)^[k] ({b} : Finset ι) := by
    induction k with
    | zero => simpa using htb
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro ht
      rcases mem_union.mp ht with ht | ht
      · exact ih ht
      · obtain ⟨i, _, ha⟩ := (mem_filter.mp ht).2.2
        exact noAdj i ⟨ha.2.1, ha.1, by
          rcases ha.2.2 with hp | hp | ⟨c, hc, hp, hq⟩
          · exact Or.inr (Or.inl hp)
          · exact Or.inl hp
          · exact Or.inr (Or.inr ⟨c, hc, hq, hp⟩)⟩
  simp only [DSep, DSepDir, sdiff_empty, union_empty, union_comm ({b} : Finset ι) {t}]
  change Disjoint ((addNeighbours H A ∅)^[Fintype.card ι] {b}) {t} ∧
    Disjoint ((addNeighbours H A ∅)^[Fintype.card ι] {t}) {b}
  rw [Function.iterate_fixed fromRoot]
  exact ⟨disjoint_singleton_right.mpr (avoidsRoot _), by simpa using htb⟩

theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  have hty : t ≠ y := hr.ne (by decide)
  have hta : t ≠ a := hr.ne (by decide)
  have htb : t ≠ b := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  have hab : a ≠ b := hr.ne (by decide)
  change (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {t} {b} ∅) ∨
    (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {a} {b} {t}) ∨
    (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {a} {y} {t}) ∨
    ((t ∉ ancestors G {b}) ∧ DSep (under G {t}) {t} {y} {b} ∧
      DSep G {b} {y} {a, t}) at hc
  have mapped : F.map r =
      ({ summed := {a, b}, factors := [(a, {t, b}), (b, ∅), (y, {t, a})] } : Term (Fin n)) := by
    simp [F, Term.map, t, y, a, b]
  change ValidAll G (F.map r) t y
  rw [mapped]
  have ba : ({b, a} : Finset (Fin n)) = {a, b} := pair_comm _ _
  have bt : ({b, t} : Finset (Fin n)) = {t, b} := pair_comm _ _
  have at' : ({a, t} : Finset (Fin n)) = {t, a} := pair_comm _ _
  rcases hc with ⟨h, h1⟩ | ⟨h, h2⟩ | ⟨h, h3⟩ | ⟨hanc, h, h4⟩
  · apply Certifies.validAll dc hG
      (steps := [.rule2out {t}, .insert a, .insert b, .rule1 ∅])
    refine ⟨{a, b}, [⟨∅, b, ∅⟩, ⟨∅, a, {t, b}⟩, ⟨∅, y, {t, a}⟩], ?_, rfl, ?_⟩
    · simp [run, Step.apply, hty.symm, h.symm, Factor.deps, Factor.WF, rule1Ok, h1.symm,
        hta.symm, hya.symm, htb.symm, hyb.symm, hab.symm, ba, bt, at']
    · exact List.Perm.swap _ _ _
  · have diff : ({t, b} : Finset (Fin n)) \ {t} = {b} := by
      rw [← bt]
      exact insert_sdiff_cancel (by simp [htb.symm])
    have perm : List.Perm
        ([⟨∅, b, ∅⟩, ⟨∅, a, {t}⟩, ⟨∅, y, {t, a}⟩] : List (Factor (Fin n)))
        [⟨∅, a, {t}⟩, ⟨∅, b, ∅⟩, ⟨∅, y, {t, a}⟩] := List.Perm.swap _ _ _
    apply Certifies.validAll dc hG (steps := [.rule2out {t}, .insert a, .addOne b ∅,
      .perm [⟨∅, a, {t}⟩, ⟨∅, b, ∅⟩, ⟨∅, y, {t, a}⟩], .rule1 {t, b}])
    refine ⟨{a, b}, [⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩, ⟨∅, y, {t, a}⟩], ?_, rfl, .refl _⟩
    simp [run, Step.apply, hty.symm, h.symm, Factor.deps, Factor.WF, rule1Ok, diff, h2, perm,
      hta.symm, hya.symm, htb, htb.symm, hyb.symm, hab, hab.symm, ba, at']
  · have diff : ({t, a} : Finset (Fin n)) \ {t} = {a} := by
      rw [← at']
      exact insert_sdiff_cancel (by simp [hta.symm])
    have perm : List.Perm
        ([⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩, ⟨∅, y, {t}⟩] : List (Factor (Fin n)))
        [⟨∅, y, {t}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩] :=
      (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    apply Certifies.validAll dc hG (steps := [.rule2out {t}, .addOne b ∅, .addOne a {t, b},
      .perm [⟨∅, y, {t}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩], .rule1 {t, a}])
    refine ⟨{a, b}, [⟨∅, y, {t, a}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩], ?_, rfl, ?_⟩
    · simp [run, Step.apply, h.symm, Factor.deps, Factor.WF, rule1Ok, diff, h3.symm, perm,
        hty.symm, hta, hta.symm, hya, hya.symm, htb.symm, hyb.symm, hab]
    · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  · have hb := dsep_bar_of_not_ancestor htb hanc
    have reordered : ({a, t, b} : Finset (Fin n)) = insert b {t, a} := by
      ext i
      simp only [mem_insert, mem_singleton]
      tauto
    have included : ({t, a} : Finset (Fin n)) ⊆ {a, t, b} := by
      rw [reordered]
      exact subset_insert _ _
    have diff : ({a, t, b} : Finset (Fin n)) \ {t, a} = {b} := by
      rw [reordered]
      exact insert_sdiff_cancel (by simp [htb.symm, hab.symm])
    have ci : DSep G {y} {b} {t, a} := by
      rw [← at']
      exact h4.symm
    have perm₁ : List.Perm
        ([⟨∅, b, ∅⟩, ⟨{t}, y, {b}⟩] : List (Factor (Fin n)))
        [⟨{t}, y, {b}⟩, ⟨∅, b, ∅⟩] := List.Perm.swap _ _ _
    have perm₂ : List.Perm
        ([⟨∅, a, {t, b}⟩, ⟨∅, y, {a, t, b}⟩, ⟨∅, b, ∅⟩] : List (Factor (Fin n)))
        [⟨∅, y, {a, t, b}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩] := List.Perm.swap _ _ _
    apply Certifies.validAll dc hG (steps := [.insert b, .rule3 {t},
      .perm [⟨{t}, y, {b}⟩, ⟨∅, b, ∅⟩], .rule2out {t}, .insert a,
      .perm [⟨∅, y, {a, t, b}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩], .rule1 {t, a}])
    refine ⟨{a, b}, [⟨∅, y, {t, a}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩], ?_, rfl, ?_⟩
    · simp [run, Step.apply, Factor.deps, Factor.WF, rule1Ok, hb, h.symm, included, diff, ci,
        perm₁, perm₂, hty.symm, hta.symm, hya, hya.symm, htb, htb.symm, hyb, hyb.symm, hab]
    · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))

end IdTheory.Discovered.Shape08

example : IdTheory.Sufficient IdTheory.Discovered.Shape08.F IdTheory.Discovered.Shape08.C :=
  IdTheory.Discovered.Shape08.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape08.F IdTheory.Discovered.Shape08.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape08.sufficient

#print axioms IdTheory.Discovered.Shape08.sufficient
