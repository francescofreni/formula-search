import IdTheory

namespace IdTheory.Discovered.Shape13

open IdTheory Finset

/-- The shape: sum_{a, b} P(a) P(b) P(y | a, b, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, ∅), (3, ∅), (1, {0, 2, 3})] }

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))
private theorem parentClosure_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have step (R : Finset ι) : R ⊆ f R := by
    exact subset_union_left
  -- Every earlier step was strict if the current iterate is still growing.
  have growth (k : ℕ) : f (f^[k] S) ≠ f^[k] S → k ≤ (f^[k] S).card := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have hne : f (f^[k] S) ≠ f^[k] S := fun e => h (congrArg f e)
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨step _, hne.symm⟩)
      exact Nat.lt_of_le_of_lt (ih hne) hlt
  by_contra h
  change f (f^[Fintype.card ι] S) ≠ f^[Fintype.card ι] S at h
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨step _, h.symm⟩)
  exact (not_lt_of_ge (card_le_univ _)) (lt_of_le_of_lt (growth _ h) hlt)

private theorem parentClosure_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H : Graph ι} (hGH : G.Sub H) (S : Finset ι) (k : ℕ) :
    (addParents G)^[k] S ⊆ (addParents H)^[k] S := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨i, hi, hp⟩
    · exact Or.inl (ih hj)
    · exact Or.inr ⟨i, ih hi, hGH i hp⟩

private theorem ancestors_union_shape13 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S R : Finset ι) :
    ancestors G (S ∪ R) = ancestors G S ∪ ancestors G R := by
  have step (U V : Finset ι) : addParents G (U ∪ V) =
      addParents G U ∪ addParents G V := by
    ext j
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ((hu | hv) | ⟨i, (hi | hi), hp⟩)
      · exact Or.inl (Or.inl hu)
      · exact Or.inr (Or.inl hv)
      · exact Or.inl (Or.inr ⟨i, hi, hp⟩)
      · exact Or.inr (Or.inr ⟨i, hi, hp⟩)
    · rintro ((hu | ⟨i, hi, hp⟩) | (hv | ⟨i, hi, hp⟩))
      · exact Or.inl (Or.inl hu)
      · exact Or.inr ⟨i, Or.inl hi, hp⟩
      · exact Or.inl (Or.inr hv)
      · exact Or.inr ⟨i, Or.inr hi, hp⟩
  unfold ancestors
  induction Fintype.card ι with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, step]

/-- After cutting the incoming edges of a nonancestor, it is isolated in the
ancestral moral graph used for this separation. -/
private theorem separated_after_cut {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {t : ι} {X W : Finset ι}
    (h : t ∉ ancestors G (X ∪ W)) :
    DSep (bar G {t}) X {t} W := by
  let H := bar G {t}
  let A := ancestors H (X ∪ W ∪ {t})
  have hsub : H.Sub G := by
    intro i
    by_cases hi : i = t <;> simp [H, bar, hi]
  have htH : H t = ∅ := by simp [H, bar]
  have htXW : t ∉ X ∪ W := by
    apply mt _ h
    intro ht
    unfold ancestors
    induction Fintype.card ι with
    | zero => exact ht
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have htX : t ∉ X := fun hx => htXW (mem_union_left _ hx)
  have htW : t ∉ W := fun hw => htXW (mem_union_right _ hw)
  have hroot : ancestors H {t} = {t} := by
    unfold ancestors
    exact Function.iterate_fixed (by simp [addParents, htH]) _
  have hA : A = ancestors H (X ∪ W) ∪ {t} := by
    simp only [A, ancestors_union_shape13 H (X ∪ W) {t}, hroot]
  have hnoParent {i : ι} (hi : i ∈ A) : t ∉ H i := by
    rw [hA, mem_union, mem_singleton] at hi
    rcases hi with hi | rfl
    · intro hp
      apply h
      have hi' : i ∈ ancestors G (X ∪ W) := parentClosure_mono hsub _ _ hi
      rw [← parentClosure_fixed G (X ∪ W)]
      apply mem_union_right
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨i, hi', hsub i hp⟩
    · simp [htH]
  have hleft (i : ι) : ¬ moralAdj H A i t := by
    rintro ⟨hi, _, hp | hp | ⟨c, hc, _, hp⟩⟩
    · exact hnoParent hi hp
    · simp [htH] at hp
    · exact hnoParent hc hp
  have hright (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hp | hp | ⟨c, hc, hp, _⟩⟩
    · simp [htH] at hp
    · exact hnoParent hi hp
    · exact hnoParent hc hp
  have htDiff : ({t} : Finset ι) \ W = {t} := sdiff_eq_left.mpr (by simp [htW])
  have hfwd (k : ℕ) : t ∉ (addNeighbours H A W)^[k] (X \ W) := by
    induction k with
    | zero => exact fun ht => htX (mem_sdiff.mp ht).1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and]
      rintro (hm | ⟨_, i, _, hadj⟩)
      · exact ih hm
      · exact hleft i hadj
  have hrev : addNeighbours H A W {t} = {t} := by
    ext j
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, mem_singleton,
      exists_eq_left, hright, and_false, or_false]
  constructor
  · unfold DSepDir
    rw [show X ∪ {t} ∪ W = X ∪ W ∪ {t} by ac_rfl, htDiff]
    exact disjoint_singleton_right.mpr (hfwd _)
  · unfold DSepDir
    rw [show {t} ∪ X ∪ W = X ∪ W ∪ {t} by ac_rfl, htDiff]
    change Disjoint ((addNeighbours H A W)^[Fintype.card ι] {t}) (X \ W)
    rw [Function.iterate_fixed hrev]
    exact disjoint_singleton_left.mpr (fun hm => htX (mem_sdiff.mp hm).1)

private theorem add_observations {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {y : ι} {D E D' : Finset ι} (hy : y ∉ D')
    (hle : D ⊆ D') (hdiff : D' \ D = E) (h : DSep G {y} E D) :
    rule1Ok G ⟨∅, y, D⟩ D' := by
  have hyD : y ∉ D := fun hm => hy (hle hm)
  refine ⟨by simp [Factor.WF, hyD], by simp, hy, Or.inr ⟨hle, ?_⟩⟩
  simpa [hdiff] using h

private theorem one_adjustment_route {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {t y a b : ι} (hyt : y ≠ t) (hay : a ≠ y) (hat : a ≠ t)
    (hby : b ≠ y) (hbt : b ≠ t) (hba : b ≠ a)
    (hci : DSep G {y} {b} {t, a}) (hn : t ∉ ancestors G {a})
    (hex : DSep (under G {t}) {y} {t} {a}) :
    run G (∅, [⟨{t}, y, ∅⟩])
      [.insert a, .rule3 {t}, .perm [⟨{t}, y, {a}⟩, ⟨∅, a, ∅⟩],
       .rule2out {t}, .addOne b ∅, .perm [⟨∅, y, {t, a}⟩, ⟨∅, b, ∅⟩, ⟨∅, a, ∅⟩],
       .rule1 {t, a, b}] =
      some ({b, a}, [⟨∅, y, {t, a, b}⟩, ⟨∅, b, ∅⟩, ⟨∅, a, ∅⟩]) := by
  have hsep : DSep (bar G {t}) {a} {t} ∅ :=
    separated_after_cut (by simpa using hn)
  have ht_a : ({t} : Finset ι) ∪ {a} = {t, a} := by simp
  have hdiff : ({t, a, b} : Finset ι) \ {t, a} = {b} := by
    simp [insert_sdiff_of_mem, hbt, hba, sdiff_eq_left]
  have hok : rule1Ok G ⟨∅, y, {t, a}⟩ {t, a, b} :=
    add_observations (by simp [hyt, hay.symm, hby.symm]) (by simp [insert_subset_iff])
      hdiff hci
  have p1 : [⟨∅, a, ∅⟩, ⟨{t}, y, {a}⟩].Perm
      ([⟨{t}, y, {a}⟩, ⟨∅, a, ∅⟩] : List (Factor ι)) := List.Perm.swap _ _ _
  have p2 : [⟨∅, b, ∅⟩, ⟨∅, y, {t, a}⟩, ⟨∅, a, ∅⟩].Perm
      ([⟨∅, y, {t, a}⟩, ⟨∅, b, ∅⟩, ⟨∅, a, ∅⟩] : List (Factor ι)) := List.Perm.swap _ _ _
  simp [run, Step.apply, Factor.deps, Factor.WF, hat, hay, hyt, hay.symm,
    hat.symm, hbt, hby, hba, hsep, hex, ht_a, hok, p1, p2]

private theorem rotate_three {α : Type*} (u v w : α) :
    [u, v, w].Perm [w, u, v] :=
  List.perm_append_comm (l₁ := [u, v]) (l₂ := [w])

theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  have hyt : y ≠ t := hr.ne (by decide)
  have hay : a ≠ y := hr.ne (by decide)
  have hat : a ≠ t := hr.ne (by decide)
  have hby : b ≠ y := hr.ne (by decide)
  have hbt : b ≠ t := hr.ne (by decide)
  have hba : b ≠ a := hr.ne (by decide)
  have hab : ({b, a} : Finset (Fin n)) = {a, b} := pair_comm _ _
  have hs : (F.map r).summed = {a, b} := by simp [F, Term.map, a, b]
  have hf : (F.map r).factorsNF = [⟨∅, a, ∅⟩, ⟨∅, b, ∅⟩, ⟨∅, y, {t, a, b}⟩] := by
    simp [F, Term.map, Term.factorsNF, t, y, a, b]
  change (
    (DSep G {y} {a, b} {t} ∧ DSep (under G {t}) {y} {t} ∅) ∨
    (DSep G {y} {b} {t, a} ∧ t ∉ ancestors G {a} ∧ DSep (under G {t}) {y} {t} {a}) ∨
    (DSep G {y} {a} {t, b} ∧ t ∉ ancestors G {b} ∧ DSep (under G {t}) {y} {t} {b}) ∨
    (DSep G {a} {b} ∅ ∧ t ∉ ancestors G {a} ∧ t ∉ ancestors G {b} ∧
      DSep (under G {t}) {y} {t} {a, b})) at hc
  change ValidAll G (F.map r) t y
  rcases hc with ⟨hci, hex⟩ | ⟨hci, hn, hex⟩ | ⟨hci, hn, hex⟩ | ⟨hci, hna, hnb, hex⟩
  · -- Exchange the treatment, then insert two normalized marginal factors.
    apply Certifies.validAll dc hG (steps :=
      [.rule2out {t}, .addOne b ∅, .addOne a ∅,
       .perm [⟨∅, y, {t}⟩, ⟨∅, a, ∅⟩, ⟨∅, b, ∅⟩], .rule1 {t, a, b}])
    refine ⟨{a, b}, [⟨∅, y, {t, a, b}⟩, ⟨∅, a, ∅⟩, ⟨∅, b, ∅⟩], ?_, hs.symm, ?_⟩
    · have hdiff : ({t, a, b} : Finset (Fin n)) \ {t} = {a, b} := by
        have hb : ({b} : Finset (Fin n)) \ {t} = {b} := sdiff_eq_left.mpr (by simp [hbt])
        simp [insert_sdiff_of_mem, insert_sdiff_of_notMem, hat, hb]
      have hok : rule1Ok G ⟨∅, y, {t}⟩ {t, a, b} :=
        add_observations (by simp [hyt, hay.symm, hby.symm]) (by simp) hdiff hci
      have p : [⟨∅, a, ∅⟩, ⟨∅, b, ∅⟩, ⟨∅, y, {t}⟩].Perm
          ([⟨∅, y, {t}⟩, ⟨∅, a, ∅⟩, ⟨∅, b, ∅⟩] : List (Factor (Fin n))) :=
        rotate_three _ _ _
      simp [run, Step.apply, Factor.deps, Factor.WF, hex, hyt, hba.symm, hat, hay,
        hbt, hby, p, hok]
    · rw [hf]
      exact (rotate_three _ _ _).symm
  · -- Adjust for A and insert the normalized marginal of B.
    apply Certifies.validAll dc hG
    refine ⟨{b, a}, _, one_adjustment_route hyt hay hat hby hbt hba hci hn hex, ?_, ?_⟩
    · exact hab.trans hs.symm
    · rw [hf]
      exact List.reverse_perm (α := Factor (Fin n))
        [⟨∅, a, ∅⟩, ⟨∅, b, ∅⟩, ⟨∅, y, {t, a, b}⟩]
  · -- Adjust for B by exchanging the roles of A and B.
    apply Certifies.validAll dc hG
    refine ⟨{a, b}, _, one_adjustment_route hyt hby hbt hay hat hba.symm hci hn hex,
      hs.symm, ?_⟩
    rw [hf, hab]
    exact (rotate_three _ _ _).symm
  · -- Factor the joint adjustment law as P(a) P(b | a), then use independence.
    have hnab : t ∉ ancestors G ({a, b} : Finset (Fin n)) := by
      rw [show ({a, b} : Finset (Fin n)) = {a} ∪ {b} by simp, ancestors_union_shape13]
      simp [hna, hnb]
    have hsepA : DSep (bar G {t}) {a} {t} ∅ :=
      separated_after_cut (by simpa using hna)
    have hsepB : DSep (bar G {t}) {b} {t} {a} :=
      separated_after_cut (by simpa [hab] using hnab)
    apply Certifies.validAll dc hG (steps :=
      [.insert a, .perm [⟨{t}, y, {a}⟩, ⟨{t}, a, ∅⟩],
       .insert b, .rule3 {t}, .rule1 ∅,
       .perm [⟨{t}, a, ∅⟩, ⟨∅, b, ∅⟩, ⟨{t}, y, {b, a}⟩],
       .rule3 {t}, .perm [⟨{t}, y, {b, a}⟩, ⟨∅, a, ∅⟩, ⟨∅, b, ∅⟩],
       .rule2out {t}])
    refine ⟨{b, a}, [⟨∅, y, {t, b, a}⟩, ⟨∅, a, ∅⟩, ⟨∅, b, ∅⟩], ?_, ?_, ?_⟩
    · have hcut : ({t} : Finset (Fin n)) \ ancestors G {a} = {t} := by
        exact sdiff_eq_left.mpr (by simp [hna])
      have hex' : DSep (under G {t}) {y} {t} {b, a} := by simpa [hab] using hex
      have hok : rule1Ok G ⟨∅, b, {a}⟩ ∅ := by
        simp [rule1Ok, Factor.WF, hba, hci.symm]
      have p1 : [⟨{t}, a, ∅⟩, ⟨{t}, y, {a}⟩].Perm
          ([⟨{t}, y, {a}⟩, ⟨{t}, a, ∅⟩] : List (Factor (Fin n))) := List.Perm.swap _ _ _
      have p2 : [⟨∅, b, ∅⟩, ⟨{t}, y, {b, a}⟩, ⟨{t}, a, ∅⟩].Perm
          ([⟨{t}, a, ∅⟩, ⟨∅, b, ∅⟩, ⟨{t}, y, {b, a}⟩] : List (Factor (Fin n))) :=
        rotate_three _ _ _
      have p3 : [⟨∅, a, ∅⟩, ⟨∅, b, ∅⟩, ⟨{t}, y, {b, a}⟩].Perm
          ([⟨{t}, y, {b, a}⟩, ⟨∅, a, ∅⟩, ⟨∅, b, ∅⟩] : List (Factor (Fin n))) :=
        rotate_three _ _ _
      simp [run, Step.apply, Factor.deps, Factor.WF, hyt, hat, hat.symm, hay, hay.symm,
        hbt, hbt.symm, hby, hby.symm, hba, hcut, hsepA, hsepB, hok, hex', p1, p2, p3]
      exact insert_comm b t {a}
    · exact hab.trans hs.symm
    · rw [hf, hab]
      exact (rotate_three _ _ _).symm

end IdTheory.Discovered.Shape13

example : IdTheory.Sufficient IdTheory.Discovered.Shape13.F IdTheory.Discovered.Shape13.C :=
  IdTheory.Discovered.Shape13.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape13.F IdTheory.Discovered.Shape13.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape13.sufficient

#print axioms IdTheory.Discovered.Shape13.sufficient
