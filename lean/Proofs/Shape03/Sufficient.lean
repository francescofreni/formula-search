import IdTheory

namespace IdTheory.Discovered.Shape03

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b) P(b | t) P(y | a, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {3}), (3, {0}), (1, {0, 2})] }

/-- The criterion: ((({Y} ⊥ {A} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({A} ⊥ {T} | {B} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({B} ⊥ {T} | {} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [3] [0] []))))))
theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  let obs (v : Fin n) (D : Finset (Fin n)) : Factor (Fin n) := ⟨∅, v, D⟩
  let doT (v : Fin n) (D : Finset (Fin n)) : Factor (Fin n) := ⟨{t}, v, D⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  change
    (DSep G {y} {a} {t} ∧ DSep (under G {t}) {y} {t} ∅) ∨
    (DSep G {a} {t} {b} ∧ DSep (under G {t}) {y} {t} ∅) ∨
    (DSep (under G {t}) {y} {t} {a} ∧ DSep (bar G {t}) {a} {t} ∅ ∧
      DSep G {a} {b} ∅) ∨
    (DSep (under G {t}) {y} {t} {a} ∧ DSep (bar G {t}) {a} {t} ∅ ∧
      DSep G {b} {t} ∅) at hc
  have certify (steps : List (Step (Fin n))) (fs : List (Factor (Fin n)))
      (hRun : run G (∅, [doT y ∅]) steps = some ({b, a}, fs))
      (hPerm : fs.Perm [obs a {b}, obs b {t}, obs y {t, a}]) :
      ValidAll G (F.map r) t y := by
    apply Certifies.validAll dc hG (steps := steps)
    refine ⟨{b, a}, fs, hRun, ?_, ?_⟩
    · simpa [F, Term.map, a, b] using Finset.pair_comm b a
    · simpa [F, Term.map, Term.factorsNF, obs, t, y, a, b] using hPerm
  rcases hc with ⟨hYA, hYT⟩ | ⟨hAT, hYT⟩ | ⟨hYT, hAT, hAB⟩ | ⟨hYT, hAT, hBT⟩
  · apply certify [.rule2out {t}, .addOne b {t}, .addOne a {b},
      .perm [obs y {t}, obs a {b}, obs b {t}], .rule1 {t, a}]
      [obs y {t, a}, obs a {b}, obs b {t}]
    · have hp : [obs a {b}, obs b {t}, obs y {t}].Perm
          [obs y {t}, obs a {b}, obs b {t}] :=
        (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      simp [obs, t, y, a, b] at hp hYA hYT
      simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, obs, doT,
        t, y, a, b, hr.eq_iff, hp, hYA, hYT,
        Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem, Finset.pair_comm (r 2) (r 3)]
    · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
  · apply certify [.rule2out {t}, .insert a, .insert b,
      .perm [obs a {b, t}, obs b {t}, obs y {a, t}], .rule1 {b}]
      [obs a {b}, obs b {t}, obs y {a, t}]
    · have hp : [obs b {t}, obs a {b, t}, obs y {a, t}].Perm
          [obs a {b, t}, obs b {t}, obs y {a, t}] := List.Perm.swap _ _ _
      simp [obs, t, y, a, b] at hp hAT hYT
      simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, obs, doT,
        t, y, a, b, hr.eq_iff, hp, hAT, hYT,
        Finset.sdiff_singleton_eq_erase, Finset.erase_eq_of_notMem]
    · rw [Finset.pair_comm a t]
  · apply certify [.insert a, .rule3 {t}, .perm [doT y {a}, obs a ∅],
      .rule2out {t}, .addOne b {t}, .perm [obs a ∅, obs b {t}, obs y {t, a}],
      .rule1 {b}] [obs a {b}, obs b {t}, obs y {t, a}]
    · have hp : [obs a ∅, doT y {a}].Perm [doT y {a}, obs a ∅] :=
        List.Perm.swap _ _ _
      have hq : [obs b {t}, obs y {t, a}, obs a ∅].Perm
          [obs a ∅, obs b {t}, obs y {t, a}] :=
        (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
      simp [obs, doT, t, y, a, b] at hp hq hYT hAT hAB
      simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, obs, doT,
        t, y, a, b, hr.eq_iff, hp, hq, hYT, hAT, hAB]
    · exact List.Perm.refl _
  · apply certify [.insert a, .rule3 {t}, .insert b, .rule1 {t},
      .perm [doT y {a}, obs a {b}, obs b {t}], .rule2out {t}]
      [obs y {t, a}, obs a {b}, obs b {t}]
    · have hp : [obs b {t}, obs a {b}, doT y {a}].Perm
          [doT y {a}, obs a {b}, obs b {t}] :=
        (List.Perm.swap _ _ _).trans
          ((List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _))
      simp [obs, doT, t, y, a, b] at hp hYT hAT hBT
      simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, obs, doT,
        t, y, a, b, hr.eq_iff, hp, hYT, hAT, hBT]
    · exact (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))

end IdTheory.Discovered.Shape03

example : IdTheory.Sufficient IdTheory.Discovered.Shape03.F IdTheory.Discovered.Shape03.C :=
  IdTheory.Discovered.Shape03.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape03.F IdTheory.Discovered.Shape03.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape03.sufficient

#print axioms IdTheory.Discovered.Shape03.sufficient
