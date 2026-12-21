import IdTheory

namespace IdTheory.Discovered.Shape12

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | t) P(b) P(y | a, b, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0}), (3, ∅), (1, {0, 2, 3})] }

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))
private theorem addParents_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let A (m : ℕ) := (addParents G)^[m] S
  have next (m : ℕ) : A (m + 1) = addParents G (A m) :=
    Function.iterate_succ_apply' _ _ _
  have strict (m : ℕ) (h : A m ≠ A (m + 1)) : A m ⊂ A (m + 1) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, h⟩
    rw [next m]
    exact Finset.subset_union_left
  have growth (m : ℕ) : A m ≠ A (m + 1) → m + 1 ≤ (A (m + 1)).card := by
    induction m with
    | zero =>
      intro h
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (card_lt_card (strict 0 h)))
    | succ m ih =>
      intro h
      have prev : A m ≠ A (m + 1) := by
        intro e
        apply h
        exact (next m).trans ((congrArg (addParents G) e).trans (next (m + 1)).symm)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih prev) (card_lt_card (strict (m + 1) h)))
  change addParents G (A (Fintype.card ι)) = A (Fintype.card ι)
  rw [← next]
  by_contra h
  exact (Nat.not_succ_le_self _) (le_trans (growth _ (Ne.symm h)) (card_le_univ _))

private theorem seed_subset_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left

private theorem barDsep_of_not_ancestor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) {t b : ι} (ht : t ∉ ancestors G {b}) :
    DSep (bar G {t}) {b} {t} ∅ := by
  let H := bar G {t}
  let B := ancestors G {b}
  have hb : b ∈ B := seed_subset_ancestors G {b} (mem_singleton_self b)
  have hbt : b ≠ t := fun e => ht (e ▸ hb)
  have root : H t = ∅ := by simp [H, bar]
  have parent_closed {i j : ι} (hi : i ∈ B) (hj : j ∈ G i) : j ∈ B := by
    change j ∈ ancestors G {b}
    rw [← addParents_ancestors G {b}]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  have ancestry (m : ℕ) : (addParents H)^[m] ({b} ∪ {t}) ⊆ insert t B := by
    induction m with
    | zero => simp [insert_subset_iff, hb]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      · obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
        have hit : i ≠ t := by rintro rfl; simp [root] at hji
        have hiB := (mem_insert.mp (ih hi)).resolve_left hit
        exact mem_insert_of_mem (parent_closed hiB (by simpa [H, bar, hit] using hji))
  let U := ancestors H ({b} ∪ {t})
  have isolated (i : ι) : ¬ moralAdj H U t i := by
    rintro ⟨_, hiU, hi | hi | ⟨c, hcU, hc, _⟩⟩
    · simp [root] at hi
    · have hit : i ≠ t := by rintro rfl; simp [root] at hi
      exact ht (parent_closed ((mem_insert.mp (ancestry _ hiU)).resolve_left hit)
        (by simpa [H, bar, hit] using hi))
    · have hct : c ≠ t := by rintro rfl; simp [root] at hc
      exact ht (parent_closed ((mem_insert.mp (ancestry _ hcU)).resolve_left hct)
        (by simpa [H, bar, hct] using hc))
  have forward (m : ℕ) : t ∉ (addNeighbours H U ∅)^[m] {b} := by
    induction m with
    | zero => simpa using hbt.symm
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro h
      rcases mem_union.mp h with h | h
      · exact ih h
      · obtain ⟨i, _, hi, htU, edge⟩ := (mem_filter.mp h).2.2
        apply isolated i
        refine ⟨htU, hi, ?_⟩
        rcases edge with edge | edge | ⟨c, hc, hic, htc⟩
        · exact Or.inr (Or.inl edge)
        · exact Or.inl edge
        · exact Or.inr (Or.inr ⟨c, hc, htc, hic⟩)
  have backward (m : ℕ) : (addNeighbours H U ∅)^[m] {t} = {t} := by
    apply Function.iterate_fixed
    ext i
    constructor
    · intro hi
      rcases mem_union.mp hi with hi | hi
      · exact hi
      · obtain ⟨j, hj, hji⟩ := (mem_filter.mp hi).2.2
        obtain rfl := mem_singleton.mp hj
        exact (isolated i hji).elim
    · exact mem_union_left _
  constructor
  · simpa [DSepDir, H, U, disjoint_singleton_right] using forward (Fintype.card ι)
  · change DSepDir H {t} {b} ∅
    unfold DSepDir
    rw [union_empty, union_comm ({t} : Finset ι) {b}, sdiff_empty, sdiff_empty]
    change Disjoint ((addNeighbours H U ∅)^[Fintype.card ι] {t}) {b}
    rw [backward]
    exact disjoint_singleton_left.mpr (by simpa using hbt.symm)

private theorem rule1_insert {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {S D : Finset ι} {v w : ι} {fs : List (Factor ι)}
    (hv : v ∉ D) (hw : w ∉ D) (hvw : v ≠ w) (h : DSep G {v} {w} D) :
    Step.apply G (S, ⟨∅, v, D⟩ :: fs) (.rule1 (insert w D)) =
      some (S, ⟨∅, v, insert w D⟩ :: fs) := by
  have diff : insert w D \ D = {w} := by
    rw [insert_sdiff_of_notMem D hw, sdiff_self]
    rfl
  have ok : rule1Ok G ⟨∅, v, D⟩ (insert w D) := by
    refine ⟨by simp [Factor.WF, hv], by simp, by simp [hvw, hv], Or.inr ⟨?_, ?_⟩⟩
    · exact subset_insert w D
    · simpa only [bar_empty, empty_union, diff] using h
  simp [Step.apply, ok]

private theorem run_append_steps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (st : Finset ι × List (Factor ι)) (p q : List (Step ι)) :
    run G st (p ++ q) = (run G st p).bind (fun st' => run G st' q) := by
  induction p generalizing st with
  | nil => rfl
  | cons s p ih =>
    simp only [List.cons_append, run]
    cases Step.apply G st s with
    | none => rfl
    | some st' => exact ih st'

theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  change (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {y} {b} {a, t}) ∨
    (t ∉ ancestors G {b} ∧ DSep (under G {t}) {t} {y} {b} ∧ DSep G {a} {b} {t}) ∨
    (t ∉ ancestors G {b} ∧ DSep (under G {t}) {t} {y} {b} ∧ DSep G {y} {a} {b, t}) at hc
  have hty : t ≠ y := hr.ne (by decide)
  have hta : t ≠ a := hr.ne (by decide)
  have htb : t ≠ b := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  have hab : a ≠ b := hr.ne (by decide)
  let fa : Factor (Fin n) := ⟨∅, a, {t}⟩
  let fb : Factor (Fin n) := ⟨∅, b, ∅⟩
  let fy : Factor (Fin n) := ⟨∅, y, {t, a, b}⟩
  have hsum : ({a, b} : Finset (Fin n)) = (F.map r).summed := by simp [F, Term.map, a, b]
  have hfs : (F.map r).factorsNF = [fa, fb, fy] := by
    simp [F, Term.map, Term.factorsNF, fa, fb, fy, t, y, a, b]
  have finish (steps : List (Step (Fin n))) (fs : List (Factor (Fin n)))
      (route : run G (∅, [⟨{t}, y, ∅⟩]) steps = some ({a, b}, fs))
      (perm : fs.Perm [fa, fb, fy]) : ValidAll G (F.map r) t y := by
    apply Certifies.validAll dc hG (steps := steps)
    exact ⟨{a, b}, fs, route, hsum, hfs.symm ▸ perm⟩
  have hy₁ : insert b ({a, t} : Finset (Fin n)) = {t, a, b} := by
    ext i
    simp only [mem_insert, mem_singleton]
    tauto
  have hy₂ : insert a ({t, b} : Finset (Fin n)) = {t, a, b} := insert_comm _ _ _
  rcases hc with ⟨h1, h2⟩ | hadj
  · let fy' : Factor (Fin n) := ⟨∅, y, {a, t}⟩
    have perm : [fb, fa, fy'].Perm [fy', fb, fa] :=
      List.perm_middle (l₁ := [fb, fa]) (l₂ := [])
    have extend : Step.apply G ({a, b}, [fy', fb, fa]) (.rule1 {t, a, b}) =
        some ({a, b}, [fy, fb, fa]) := by
      simpa only [hy₁] using
        (rule1_insert (S := {a, b}) (fs := [fb, fa])
          (by simp [hya, hty.symm]) (by simp [hab.symm, htb.symm]) hyb h2)
    have observe : Step.apply G (∅, [⟨{t}, y, ∅⟩]) (.rule2out {t}) =
        some (∅, [⟨∅, y, {t}⟩]) := by
      simp [Step.apply, Factor.WF, hty.symm, h1.symm]
    have expand : Step.apply G (∅, [⟨∅, y, {t}⟩]) (.insert a) =
        some ({a}, [fa, fy']) := by
      simp [Step.apply, Factor.deps, hya.symm, hta.symm, fa, fy']
    have add : Step.apply G ({a}, [fa, fy']) (.addOne b ∅) =
        some ({a, b}, [fb, fa, fy']) := by
      have sum_swap : ({b, a} : Finset (Fin n)) = {a, b} := by
        ext i
        simp [or_comm]
      simp [Step.apply, Factor.deps, fa, fy', fb, htb.symm, hyb.symm, hab.symm, sum_swap]
    have move : Step.apply G ({a, b}, [fb, fa, fy']) (.perm [fy', fb, fa]) =
        some ({a, b}, [fy', fb, fa]) := by
      simp [Step.apply, perm]
    apply finish [.rule2out {t}, .insert a, .addOne b ∅,
      .perm [fy', fb, fa], .rule1 {t, a, b}] [fy, fb, fa]
    · simp only [run, observe, expand, add, move, extend, Option.bind_some]
    · exact (List.perm_middle (l₁ := [fb, fa]) (l₂ := [])).symm.trans
        (List.Perm.swap fa fb [fy])
  · have common : t ∉ ancestors G {b} ∧ DSep (under G {t}) {y} {t} {b} := by
      rcases hadj with ⟨h, h', _⟩ | ⟨h, h', _⟩ <;> exact ⟨h, h'.symm⟩
    let fy' : Factor (Fin n) := ⟨∅, y, {t, b}⟩
    let fyDo : Factor (Fin n) := ⟨{t}, y, {b}⟩
    let prefixSteps : List (Step (Fin n)) :=
      [.insert b, .rule3 {t}, .perm [fyDo, fb], .rule2out {t}]
    have initial : run G (∅, [⟨{t}, y, ∅⟩]) prefixSteps = some ({b}, [fy', fb]) := by
      have sep := barDsep_of_not_ancestor G common.1
      have perm : [fb, fyDo].Perm [fyDo, fb] := List.Perm.swap _ _ _
      simp [prefixSteps, run, Step.apply, Factor.deps, Factor.WF,
        hty.symm, htb, htb.symm, hyb, hyb.symm, sep, common.2, fyDo, fy', fb, perm]
    have adjusted (steps : List (Step (Fin n))) (fs : List (Factor (Fin n)))
        (route : run G ({b}, [fy', fb]) steps = some ({a, b}, fs))
        (perm : fs.Perm [fa, fb, fy]) : ValidAll G (F.map r) t y := by
      apply finish (prefixSteps ++ steps) fs _ perm
      simpa only [run_append_steps, initial, Option.bind_some] using route
    have tb_swap : ({b, t} : Finset (Fin n)) = {t, b} := by
      ext i
      simp [or_comm]
    rcases hadj with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · let fa' : Factor (Fin n) := ⟨∅, a, {t, b}⟩
      have reduce : Step.apply G ({a, b}, [fa', fy, fb]) (.rule1 {t}) =
          some ({a, b}, [fa, fy, fb]) := by
        have diff : ({t, b} : Finset (Fin n)) \ {t} = {b} := by
          rw [← tb_swap, insert_sdiff_of_notMem _ (by simpa using htb.symm), sdiff_self]
          rfl
        simp [Step.apply, rule1Ok, Factor.WF, fa', fa, diff, hta.symm, hab, h]
      apply adjusted [.insert a, .rule1 {t}] [fa, fy, fb]
      · have expand : Step.apply G ({b}, [fy', fb]) (.insert a) =
            some ({a, b}, [fa', fy, fb]) := by
          simp [Step.apply, Factor.deps, fy', fb, fa', fy, hy₂, hab, hya.symm, hta.symm]
        simp only [run, expand, reduce, Option.bind_some]
      · exact List.Perm.cons fa (List.Perm.swap _ _ _)
    · have h' : DSep G {y} {a} {t, b} := by
        simpa only [tb_swap] using h
      have extend : Step.apply G ({a, b}, [fy', fa, fb]) (.rule1 {t, a, b}) =
          some ({a, b}, [fy, fa, fb]) := by
        simpa only [hy₂] using
          (rule1_insert (S := {a, b}) (fs := [fa, fb])
            (by simp [hty.symm, hyb]) (by simp [hta.symm, hab]) hya h')
      have add : Step.apply G ({b}, [fy', fb]) (.addOne a {t}) =
          some ({a, b}, [fa, fy', fb]) := by
        simp [Step.apply, Factor.deps, fy', fb, fa, hab, hya.symm, hta.symm]
      have perm : Step.apply G ({a, b}, [fa, fy', fb]) (.perm [fy', fa, fb]) =
          some ({a, b}, [fy', fa, fb]) := by
        simp [Step.apply, List.Perm.swap fy' fa [fb]]
      apply adjusted [.addOne a {t}, .perm [fy', fa, fb], .rule1 {t, a, b}] [fy, fa, fb]
      · simp only [run, add, perm, extend, Option.bind_some]
      · exact (List.perm_middle (l₁ := [fa, fb]) (l₂ := [])).symm

end IdTheory.Discovered.Shape12

example : IdTheory.Sufficient IdTheory.Discovered.Shape12.F IdTheory.Discovered.Shape12.C :=
  IdTheory.Discovered.Shape12.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape12.F IdTheory.Discovered.Shape12.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape12.sufficient

#print axioms IdTheory.Discovered.Shape12.sufficient
