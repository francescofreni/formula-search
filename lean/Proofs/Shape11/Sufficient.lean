import IdTheory

namespace IdTheory.Discovered.Shape11

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | t) P(b) P(y | a, b). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0}), (3, ∅), (1, {2, 3})] }

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({A} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A} in G[bar T,A]) ∧ ¬(A ∈ An(B) in G) ∧ ({Y} ⊥ {A} | {B} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [3] [2]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0]) (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.dsep ⟨[], [2]⟩ [1] [2] [3]))))))))))
/-- Iterating parent closure for the number of vertices reaches a fixed point. -/
private theorem ancestors_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : addParents G (ancestors G S) = ancestors G S := by
  let U : ℕ → Finset ι := fun i => (addParents G)^[i] S
  have step (i : ℕ) : U (i + 1) = addParents G (U i) :=
    Function.iterate_succ_apply' _ _ _
  let N := Fintype.card ι
  change addParents G (U N) = U N
  by_contra h
  have strict (i : ℕ) (hi : i ≤ N) : U i ⊂ U (i + 1) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨by rw [step]; exact subset_union_left, ?_⟩
    intro he
    have fixed : addParents G (U i) = U i := (step i).symm.trans he.symm
    have e : U N = U i := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
      rw [hj, Nat.add_comm]
      exact (Function.iterate_add_apply _ _ _ _).trans (Function.iterate_fixed fixed j)
    exact h (e ▸ fixed)
  have lower (i : ℕ) (hi : i ≤ N + 1) : i ≤ (U i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt := Finset.card_lt_card (strict i (by omega))
      have hle := ih (by omega)
      omega
  have hle := lower (N + 1) le_rfl
  have hu : (U (N + 1)).card ≤ N := Finset.card_le_univ _
  omega

/-- After cutting its incoming edges, a non-ancestor is isolated in the relevant moral graph. -/
private theorem dsep_bar_of_not_ancestor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {t v : ι} (h : t ∉ ancestors G {v}) :
    DSep (bar G {t}) {v} {t} ∅ := by
  let A := ancestors G {v}
  let H := bar G {t}
  let B := ancestors H ({v} ∪ {t} ∪ ∅)
  have parents {i j : ι} (hi : i ∈ A) (hj : j ∈ G i) : j ∈ A := by
    change j ∈ ancestors G {v}
    rw [← ancestors_closed G {v}]
    exact mem_union_right _ (by simp only [mem_filter, mem_univ, true_and]; exact ⟨i, hi, hj⟩)
  have vA : v ∈ A := by
    suffices ∀ k : ℕ, v ∈ (addParents G)^[k] ({v} : Finset ι) from this _
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; exact mem_union_left _ ih
  have root : H t = ∅ := by simp [H, bar]
  have sub (k : ℕ) : (addParents H)^[k] ({v} ∪ {t} ∪ ∅) ⊆ insert t A := by
    induction k with
    | zero =>
      simp only [Function.iterate_zero, id_eq, union_empty]
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · rw [mem_singleton.mp hj]
        exact mem_insert_of_mem vA
      · rw [mem_singleton.mp hj]
        exact mem_insert_self _ _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      · obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
        by_cases hit : i = t
        · subst i
          simp [root] at hji
        · have hiA := (mem_insert.mp (ih hi)).resolve_left hit
          have hjG : j ∈ G i := by simpa [H, bar, hit] using hji
          exact mem_insert_of_mem (parents hiA hjG)
  have noParent {i : ι} (hi : i ∈ B) : t ∉ H i := by
    by_cases hit : i = t
    · subst i
      simp [root]
    · have hiA := (mem_insert.mp (sub _ hi)).resolve_left hit
      intro hti
      exact h (parents hiA (by simpa [H, bar, hit] using hti))
  have noEdge (i : ι) : ¬ moralAdj H B t i := by
    rintro ⟨_, hi, he | he | ⟨c, hc, ht, _⟩⟩
    · simp [root] at he
    · exact noParent hi he
    · exact noParent hc ht
  have noEdge' (i : ι) : ¬ moralAdj H B i t := by
    rintro ⟨hi, _, he | he | ⟨c, hc, _, ht⟩⟩
    · exact noParent hi he
    · simp [root] at he
    · exact noParent hc ht
  have htv : t ≠ v := by
    rintro rfl
    exact h vA
  have avoid (k : ℕ) : t ∉ (addNeighbours H B ∅)^[k] ({v} : Finset ι) := by
    induction k with
    | zero => simpa using htv
    | succ k ih => rw [Function.iterate_succ_apply']; simp [addNeighbours, ih, noEdge']
  have fixed : addNeighbours H B ∅ {t} = {t} := by simp [addNeighbours, noEdge]
  have eq : ({t} ∪ {v} ∪ ∅ : Finset ι) = {v} ∪ {t} ∪ ∅ := by
    rw [Finset.union_comm ({t} : Finset ι) {v}]
  constructor
  · simpa only [DSepDir, sdiff_empty, disjoint_singleton_right] using avoid (Fintype.card ι)
  · simp only [DSepDir, eq, sdiff_empty, disjoint_singleton_right]
    change v ∉ (addNeighbours H B ∅)^[Fintype.card ι] {t}
    rw [Function.iterate_fixed fixed]
    simpa using htv.symm

private theorem perm_cycle {α : Type*} (a b c : α) :
    [a, b, c].Perm [c, a, b] :=
  List.perm_middle (l₁ := [a, b]) (l₂ := [])

private theorem perm_cycle_back {α : Type*} (a b c : α) :
    [a, b, c].Perm [b, c, a] :=
  (perm_cycle b c a).symm

private theorem perm_reverse_three {α : Type*} (a b c : α) :
    [a, b, c].Perm [c, b, a] :=
  (perm_cycle a b c).trans (.cons c (.swap b a []))

private theorem sdiff_inserted_singleton {ι : Type*} [DecidableEq ι]
    (i : ι) (S : Finset ι) : insert i S \ {i} = S \ {i} :=
  Finset.insert_sdiff_of_mem S (mem_singleton_self i)

private theorem sdiff_singleton_of_notMem {ι : Type*} [DecidableEq ι]
    {i : ι} {S : Finset ι} (h : i ∉ S) : S \ {i} = S :=
  Finset.sdiff_eq_self_of_disjoint (disjoint_singleton_right.mpr h)

theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  set t := r 0
  set y := r 1
  set a := r 2
  set b := r 3
  have hty : t ≠ y := hr.ne (by decide : (0 : Fin 4) ≠ 1)
  have hta : t ≠ a := hr.ne (by decide : (0 : Fin 4) ≠ 2)
  have htb : t ≠ b := hr.ne (by decide : (0 : Fin 4) ≠ 3)
  have hya : y ≠ a := hr.ne (by decide : (1 : Fin 4) ≠ 2)
  have hyb : y ≠ b := hr.ne (by decide : (1 : Fin 4) ≠ 3)
  have hab : a ≠ b := hr.ne (by decide : (2 : Fin 4) ≠ 3)
  have hba : ({b, a} : Finset (Fin n)) = {a, b} := Finset.pair_comm _ _
  let fa : Factor (Fin n) := ⟨∅, a, {t}⟩
  let fb : Factor (Fin n) := ⟨∅, b, ∅⟩
  let fy : Factor (Fin n) := ⟨∅, y, {a, b}⟩
  have certify (steps : List (Step (Fin n)))
      (h : run G (∅, [⟨{t}, y, ∅⟩]) steps = some ({a, b}, [fa, fb, fy])) :
      ValidAll G (F.map r) t y := by
    apply Certifies.validAll dc hG (steps := steps)
    refine ⟨_, _, h, ?_, ?_⟩
    · simp [F, Term.map, a, b]
    · simp [F, Term.map, Term.factorsNF, fa, fb, fy, t, y, a, b]
  rcases hc with ⟨hnt, hyab⟩ | ⟨hnt, hat, hyba⟩ | ⟨hnt, hat, habs⟩ |
    ⟨hyba, hyta, hyt⟩ | ⟨hnt, hytb, hytab, habt⟩ | ⟨hat, hyat, hyta, hna, hyab⟩
  · have hs := dsep_bar_of_not_ancestor hnt
    apply certify [.rule3 {t}, .insert b, .addOne a {t}, .perm [⟨∅, y, {b}⟩, fa, fb],
      .rule1 {a, b}, .perm [fa, fb, fy]]
    simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, fa, fb, fy, hs, hyab, perm_cycle,
      perm_cycle_back, hya, hyb, hab, hty.symm, hta.symm, hya.symm, hyb.symm]
  · have hs := dsep_bar_of_not_ancestor hnt
    apply certify [.rule3 {t}, .insert a, .rule1 {t}, .addOne b ∅,
      .perm [⟨∅, y, {a}⟩, fb, fa], .rule1 {a, b}, .perm [fa, fb, fy]]
    simp [run, Step.apply, sdiff_singleton_of_notMem, sdiff_inserted_singleton, hba, Factor.WF,
      Factor.deps, rule1Ok, fa, fb, fy, hs, hat, hyba, perm_cycle, perm_reverse_three, hya, hyb,
      hab, hty.symm, hta.symm, htb.symm, hya.symm, hyb.symm, hab.symm]
  · have hs := dsep_bar_of_not_ancestor hnt
    apply certify [.rule3 {t}, .insert b, .perm [⟨∅, y, {b}⟩, fb],
      .insert a, .rule1 ∅, .rule1 {t}, .perm [fa, fb, fy]]
    simp [run, Step.apply, sdiff_singleton_of_notMem, Factor.WF, Factor.deps, rule1Ok, fa, fb, fy,
      hs, hat, habs, List.Perm.swap, hab, hty.symm, hta.symm, hya.symm, hyb.symm]
  · apply certify [.rule2out {t}, .insert a, .perm [⟨∅, y, {a, t}⟩, fa],
      .rule1 {a}, .addOne b ∅, .perm [⟨∅, y, {a}⟩, fa, fb],
      .rule1 {a, b}, .perm [fa, fb, fy]]
    simp [run, Step.apply, sdiff_singleton_of_notMem, sdiff_inserted_singleton, hba, Factor.WF,
      Factor.deps, rule1Ok, fa, fb, fy, hyt, hyta, hyba, List.Perm.swap, perm_cycle_back, hya,
      hyb, hab, hty.symm, hta.symm, htb.symm, hya.symm, hyb.symm, hab.symm]
  · have hs := dsep_bar_of_not_ancestor hnt
    have hdiff : ({a, t, b} : Finset (Fin n)) \ {a, b} = {t} := by
      ext i
      by_cases hi : i = t
      · simp [hi, hta, htb]
      · simp [hi]
        tauto
    apply certify [.insert b, .rule3 {t}, .perm [⟨{t}, y, {b}⟩, fb], .rule2out {t},
      .insert a, .rule1 {t}, .perm [⟨∅, y, {a, t, b}⟩, fa, fb],
      .rule1 {a, b}, .perm [fa, fb, fy]]
    simp [run, Step.apply, sdiff_singleton_of_notMem, sdiff_inserted_singleton, Factor.WF,
      Factor.deps, rule1Ok, fa, fb, fy, hs, hytb, hytab, habt, hdiff, Finset.singleton_union,
      List.Perm.swap, perm_cycle_back, htb, hya, hyb, hab, hty.symm, hta.symm, htb.symm, hya.symm,
      hyb.symm]
  · have hs := dsep_bar_of_not_ancestor hna
    have hbar : bar (bar G {a}) {t} = bar G {t, a} := by
      funext i
      by_cases hit : i = t <;> by_cases hia : i = a <;> simp [bar, hit, hia]
    apply certify [.insert a, .rule2out {t}, .perm [⟨{t}, y, {a}⟩, fa],
      .rule2in {a}, .rule3 {t}, .insert b, .rule3 {a},
      .perm [⟨{a}, y, {b}⟩, fb, fa], .rule2out {a}, .perm [fa, fb, fy]]
    simp [run, Step.apply, sdiff_singleton_of_notMem, sdiff_inserted_singleton, hba, Factor.WF,
      Factor.deps, rule1Ok, fa, fb, fy, hs, hat, hyat, hyta, hyab, hbar, Finset.singleton_union,
      List.Perm.swap, perm_reverse_three, hta, hya, hyb, hab, hty.symm, hta.symm, htb.symm,
      hya.symm, hyb.symm, hab.symm]

end IdTheory.Discovered.Shape11

example : IdTheory.Sufficient IdTheory.Discovered.Shape11.F IdTheory.Discovered.Shape11.C :=
  IdTheory.Discovered.Shape11.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape11.F IdTheory.Discovered.Shape11.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape11.sufficient

#print axioms IdTheory.Discovered.Shape11.sufficient
