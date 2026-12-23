import IdTheory

namespace IdTheory.Discovered.Shape14

open IdTheory Finset

/-- The shape: sum_{a} P(a | t) P(y | a). -/
def F : Term (Fin 3) := { summed := {2}, factors := [(2, {0}), (1, {2})] }

/-- The criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))
theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  let t := r 0
  let y := r 1
  let a := r 2
  have hty : t ≠ y := hr.ne (by decide)
  have hta : t ≠ a := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  let start : Finset (Fin n) × List (Factor (Fin n)) := (∅, [⟨{t}, y, ∅⟩])
  let adjustment : Factor (Fin n) := ⟨∅, a, {t}⟩
  let target : List (Factor (Fin n)) := [adjustment, ⟨∅, y, {a}⟩]
  suffices h : ∃ steps fs, run G start steps = some ({a}, fs) ∧ fs.Perm target by
    obtain ⟨steps, fs, hrun, hperm⟩ := h
    apply Certifies.validAll dc hG (steps := steps)
    refine ⟨{a}, fs, hrun, ?_, ?_⟩
    · simp [F, Term.map, a]
    · simpa [target, adjustment, F, Term.map, Term.factorsNF, t, y, a] using hperm
  have dropTreatment (h : DSep (bar G {t}) {t} {y} ∅) :
      Step.apply G start (.rule3 {t}) = some (∅, [⟨∅, y, ∅⟩]) := by
    simp [start, Step.apply, Factor.WF, hty.symm, h.symm]
  have permute (f g : Factor (Fin n)) :
      Step.apply G ({a}, [f, g]) (.perm [g, f]) = some ({a}, [g, f]) := by
    have hp : [f, g].Perm [g, f] := List.Perm.swap _ _ _
    simp [Step.apply, hp]
  rcases hc with ⟨hbar, htaSep⟩ | ⟨hbar, haySep⟩ | ⟨hunder, hcond⟩
  · refine ⟨[.rule3 {t}, .insert a, .rule1 {t}], target, ?_, List.Perm.refl _⟩
    have hsep : DSep G {a} {t} ∅ := htaSep.symm
    simp only [run, dropTreatment hbar, Option.bind_some]
    simp [Step.apply, Factor.deps, rule1Ok, Factor.WF, hta.symm, hya.symm, hsep,
      target, adjustment]
  · let outcome : Factor (Fin n) := ⟨∅, y, ∅⟩
    refine ⟨[.rule3 {t}, .addOne a {t}, .perm [outcome, adjustment], .rule1 {a}],
      [⟨∅, y, {a}⟩, adjustment], ?_, List.Perm.swap _ _ _⟩
    have hsep : DSep G {y} {a} ∅ := haySep.symm
    have hadd : Step.apply G (∅, [⟨∅, y, ∅⟩]) (.addOne a {t}) =
        some ({a}, [adjustment, outcome]) := by
      simp [Step.apply, Factor.deps, adjustment, outcome, hta.symm, hya.symm]
    simp only [run, dropTreatment hbar, hadd, permute, Option.bind_some]
    simp [Step.apply, rule1Ok, Factor.WF, outcome, hya, hsep]
  · let outcome : Factor (Fin n) := ⟨∅, y, {a, t}⟩
    refine ⟨[.rule2out {t}, .insert a, .perm [outcome, adjustment], .rule1 {a}],
      [⟨∅, y, {a}⟩, adjustment], ?_, List.Perm.swap _ _ _⟩
    have hsep : DSep (under G {t}) {y} {t} ∅ := hunder.symm
    have hsep' : DSep G {y} {t} {a} := hcond.symm
    have hout : Step.apply G start (.rule2out {t}) = some (∅, [⟨∅, y, {t}⟩]) := by
      simp [start, Step.apply, Factor.WF, hty.symm, hsep]
    have hins : Step.apply G (∅, [⟨∅, y, {t}⟩]) (.insert a) =
        some ({a}, [adjustment, outcome]) := by
      simp [Step.apply, Factor.deps, adjustment, outcome, hya.symm, hta.symm]
    have hdiff : ({a, t} : Finset (Fin n)) \ {a} = {t} := by
      simp [Finset.sdiff_singleton_eq_erase, hta.symm]
    simp only [run, hout, hins, permute, Option.bind_some]
    simp [Step.apply, rule1Ok, Factor.WF, outcome, hty.symm, hya, hdiff, hsep']

end IdTheory.Discovered.Shape14

example : IdTheory.Sufficient IdTheory.Discovered.Shape14.F IdTheory.Discovered.Shape14.C :=
  IdTheory.Discovered.Shape14.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape14.F IdTheory.Discovered.Shape14.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape14.sufficient

#print axioms IdTheory.Discovered.Shape14.sufficient
