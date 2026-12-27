import IdTheory

namespace IdTheory.Discovered.Shape10

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | t) P(b | t) P(y | a, b, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0}), (3, {0}), (1, {0, 2, 3})] }

/-- The criterion: (({Y} ⊥ {T} | {} in G[under T]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {A} | {B, T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G))). -/
def C : Crit 4 := (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.or (.dsep ⟨[], []⟩ [1] [2] [3, 0]) (.dsep ⟨[], []⟩ [1] [3] [2, 0]))))
private theorem extendCondition {n : ℕ} {G : Graph (Fin n)} {v w : Fin n}
    {D S : Finset (Fin n)} {rest : List (Factor (Fin n))}
    (hv : v ∉ D) (hw : w ∉ D) (hvw : v ≠ w) (hs : DSep G {v} {w} D) :
    Step.apply G (S, ⟨∅, v, D⟩ :: rest) (.rule1 (insert w D)) =
      some (S, ⟨∅, v, insert w D⟩ :: rest) := by
  simp only [Step.apply]
  apply ite_eq_left
  refine ⟨by simp [Factor.WF, hv], by simp, by simp [hvw, hv], Or.inr ⟨?_, ?_⟩⟩
  · exact subset_insert _ _
  · simpa [insert_sdiff_of_notMem D hw] using hs

private theorem dropCondition {n : ℕ} {G : Graph (Fin n)} {v w : Fin n}
    {D S : Finset (Fin n)} {rest : List (Factor (Fin n))}
    (hv : v ∉ D) (hw : w ∉ D) (hvw : v ≠ w) (hs : DSep G {v} {w} D) :
    Step.apply G (S, ⟨∅, v, insert w D⟩ :: rest) (.rule1 D) =
      some (S, ⟨∅, v, D⟩ :: rest) := by
  simp only [Step.apply]
  apply ite_eq_left
  refine ⟨by simp [Factor.WF, hv, hvw], by simp, hv, Or.inl ⟨?_, ?_⟩⟩
  · exact subset_insert _ _
  · simpa [insert_sdiff_of_notMem D hw] using hs

theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  change DSep (under G {t}) {y} {t} ∅ ∧
    (DSep G {a} {b} {t} ∨ DSep G {y} {a} {b, t} ∨ DSep G {y} {b} {a, t}) at hc
  obtain ⟨hyt, hcases⟩ := hc
  have hty : t ≠ y := hr.ne (by decide)
  have hat : a ≠ t := hr.ne (by decide)
  have hbt : b ≠ t := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  have hab : a ≠ b := hr.ne (by decide)

  have start : Step.apply G (∅, [⟨{r 0}, r 1, ∅⟩]) (.rule2out {t}) =
      some (∅, [⟨∅, y, {t}⟩]) := by
    change Step.apply G (∅, [⟨{t}, y, ∅⟩]) (.rule2out {t}) =
      some (∅, [⟨∅, y, {t}⟩])
    simp [Step.apply, Factor.WF, hty.symm, hyt]

  let pa : Factor (Fin n) := ⟨∅, a, {t}⟩
  let pb : Factor (Fin n) := ⟨∅, b, {t}⟩
  let pya : Factor (Fin n) := ⟨∅, y, {a, t}⟩
  let pyb : Factor (Fin n) := ⟨∅, y, {b, t}⟩
  let pyab : Factor (Fin n) := ⟨∅, y, {a, b, t}⟩
  let pab : Factor (Fin n) := ⟨∅, a, {b, t}⟩
  have hsum : (F.map r).summed = {a, b} := by
    simp [F, Term.map, a, b]
  have hfs : (F.map r).factorsNF = [pa, pb, pyab] := by
    simp [F, Term.map, Term.factorsNF, pa, pb, pyab, t, y, a, b]
    ext i
    simp [or_comm, or_left_comm]
  have insertB : Step.apply G (∅, [⟨∅, y, {t}⟩]) (.insert b) =
      some ({b}, [pb, pyb]) := by
    simp [Step.apply, Factor.deps, pb, pyb, hyb.symm, hbt]

  rcases hcases with habSep | hyaSep | hybSep
  · -- Expand the joint conditional by first summing B and then A.
    apply Certifies.validAll dc hG
      (steps := [.rule2out {t}, .insert b, .perm [pyb, pb], .insert a, .rule1 {t}])
    refine ⟨{a, b}, [pa, pyab, pb], ?_, hsum.symm, ?_⟩
    · have moveY : Step.apply G ({b}, [pb, pyb]) (.perm [pyb, pb]) =
          some ({b}, [pyb, pb]) := by
        simp only [Step.apply, ite_eq_left (List.Perm.swap _ _ _)]
      have insertA : Step.apply G ({b}, [pyb, pb]) (.insert a) =
          some ({a, b}, [pab, pyab, pb]) := by
        simp [Step.apply, Factor.deps, pyb, pb, pab, pyab, hya.symm, hab, hat]
      have dropB : Step.apply G ({a, b}, [pab, pyab, pb]) (.rule1 {t}) =
          some ({a, b}, [pa, pyab, pb]) :=
        dropCondition (by simpa using hat) (by simpa using hbt) hab habSep
      simp only [run, start, insertB, moveY, insertA, dropB, Option.bind_some]
    · rw [hfs]
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · -- Sum over B and insert the normalized factor for A.
    apply Certifies.validAll dc hG
      (steps := [.rule2out {t}, .insert b, .addOne a {t},
        .perm [pyb, pa, pb], .rule1 {a, b, t}])
    refine ⟨{a, b}, [pyab, pa, pb], ?_, hsum.symm, ?_⟩
    · have addA : Step.apply G ({b}, [pb, pyb]) (.addOne a {t}) =
          some ({a, b}, [pa, pb, pyb]) := by
        simp [Step.apply, Factor.deps, pa, pb, pyb, hya.symm, hab, hat]
      have moveY : Step.apply G ({a, b}, [pa, pb, pyb]) (.perm [pyb, pa, pb]) =
          some ({a, b}, [pyb, pa, pb]) := by
        simp only [Step.apply]
        exact ite_eq_left ((List.Perm.cons pa (List.Perm.swap pyb pb [])).trans
          (List.Perm.swap pyb pa [pb]))
      have addACond : Step.apply G ({a, b}, [pyb, pa, pb]) (.rule1 {a, b, t}) =
          some ({a, b}, [pyab, pa, pb]) :=
        extendCondition (by simp [hyb, hty.symm]) (by simp [hab, hat]) hya hyaSep
      simp only [run, start, insertB, addA, moveY, addACond, Option.bind_some]
    · rw [hfs]
      exact (List.Perm.swap pa pyab [pb]).trans (List.Perm.cons pa (List.Perm.swap pb pyab []))
  · -- Sum over A and insert the normalized factor for B.
    apply Certifies.validAll dc hG
      (steps := [.rule2out {t}, .insert a, .addOne b {t},
        .perm [pya, pa, pb], .rule1 {b, a, t}])
    refine ⟨{b, a}, [⟨∅, y, {b, a, t}⟩, pa, pb], ?_, ?_, ?_⟩
    · have insertA : Step.apply G (∅, [⟨∅, y, {t}⟩]) (.insert a) =
          some ({a}, [pa, pya]) := by
        simp [Step.apply, Factor.deps, pa, pya, hya.symm, hat]
      have addB : Step.apply G ({a}, [pa, pya]) (.addOne b {t}) =
          some ({b, a}, [pb, pa, pya]) := by
        simp [Step.apply, Factor.deps, pa, pb, pya, hyb.symm, hab.symm, hbt]
      have moveY : Step.apply G ({b, a}, [pb, pa, pya]) (.perm [pya, pa, pb]) =
          some ({b, a}, [pya, pa, pb]) := by
        simp only [Step.apply]
        exact ite_eq_left (List.reverse_perm [pya, pa, pb])
      have addBCond : Step.apply G ({b, a}, [pya, pa, pb]) (.rule1 {b, a, t}) =
          some ({b, a}, [⟨∅, y, {b, a, t}⟩, pa, pb]) :=
        extendCondition (by simp [hya, hty.symm]) (by simp [hab.symm, hbt]) hyb hybSep
      simp only [run, start, insertA, addB, moveY, addBCond, Option.bind_some]
    · rw [hsum, pair_comm]
    · rw [hfs, insert_comm b a]
      exact (List.Perm.swap pa pyab [pb]).trans (List.Perm.cons pa (List.Perm.swap pb pyab []))

end IdTheory.Discovered.Shape10

example : IdTheory.Sufficient IdTheory.Discovered.Shape10.F IdTheory.Discovered.Shape10.C :=
  IdTheory.Discovered.Shape10.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape10.F IdTheory.Discovered.Shape10.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape10.sufficient

#print axioms IdTheory.Discovered.Shape10.sufficient
