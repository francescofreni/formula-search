/-! Back-door adjustment with one variable, `∑_a P(a) P(y | t, a)`: if
`a ⊥ t` in `G` with the edges into `t` removed (so `a` is not a descendant
of `t`) and `y ⊥ t | a` in `G` with the edges out of `t` removed, the
formula identifies `P(y | do t)`. -/

theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  obtain ⟨h1, h2⟩ := hc
  have h01 : r 0 ≠ r 1 := hr.ne (by decide)
  have h02 : r 0 ≠ r 2 := hr.ne (by decide)
  have h12 : r 1 ≠ r 2 := hr.ne (by decide)
  apply Certifies.validAll dc hG
    (steps := [.insert (r 2), .rule3 {r 0},
      .perm [⟨{r 0}, r 1, {r 2}⟩, ⟨∅, r 2, ∅⟩], .rule2out {r 0}])
  refine ⟨{r 2}, [⟨∅, r 1, {r 0, r 2}⟩, ⟨∅, r 2, ∅⟩], ?_, ?_, ?_⟩
  · have s1 : Step.apply G (∅, [⟨{r 0}, r 1, ∅⟩]) (.insert (r 2)) =
        some ({r 2}, [⟨{r 0}, r 2, ∅⟩, ⟨{r 0}, r 1, {r 2}⟩]) := by
      simp [Step.apply, Factor.deps, h02.symm, h12.symm]
    have s2 : Step.apply G ({r 2}, [⟨{r 0}, r 2, ∅⟩, ⟨{r 0}, r 1, {r 2}⟩])
        (.rule3 {r 0}) = some ({r 2}, [⟨∅, r 2, ∅⟩, ⟨{r 0}, r 1, {r 2}⟩]) := by
      simp [Step.apply, Factor.WF, h02.symm, h1]
    have s3 : Step.apply G ({r 2}, [⟨∅, r 2, ∅⟩, ⟨{r 0}, r 1, {r 2}⟩])
        (.perm [⟨{r 0}, r 1, {r 2}⟩, ⟨∅, r 2, ∅⟩]) =
        some ({r 2}, [⟨{r 0}, r 1, {r 2}⟩, ⟨∅, r 2, ∅⟩]) := by
      simp only [Step.apply]
      rw [if_pos (List.Perm.swap _ _ _)]
    have s4 : Step.apply G ({r 2}, [⟨{r 0}, r 1, {r 2}⟩, ⟨∅, r 2, ∅⟩])
        (.rule2out {r 0}) = some ({r 2}, [⟨∅, r 1, {r 0, r 2}⟩, ⟨∅, r 2, ∅⟩]) := by
      have e : ({r 0} : Finset (Fin n)) ∪ {r 2} = {r 0, r 2} := rfl
      simp [Step.apply, Factor.WF, h01.symm, h12, h02, h2, e]
    simp only [run, Term.factorsNF, s1, s2, s3, s4, Option.bind_some]
  · simp [F, Term.map]
  · simp only [F, Term.map, Term.factorsNF, List.map]
    simp only [image_empty, image_insert, image_singleton]
    exact List.Perm.swap _ _ _
