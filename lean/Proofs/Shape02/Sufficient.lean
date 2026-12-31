import IdTheory

namespace IdTheory.Discovered.Shape02

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b) P(b | t) P(y | a, b, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {3}), (3, {0}), (1, {0, 2, 3})] }

/-- The criterion: ((({Y} ⊥ {T} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G)) ∨ (({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G)) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({B} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({Y} ⊥ {B} | {T} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[], [0]⟩ [3] [0] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[0], []⟩ [1] [3] [0]))))))
private theorem iterate_subset {ι : Type*} [DecidableEq ι]
    {f g : Finset ι → Finset ι} (step : ∀ {S U}, S ⊆ U → f S ⊆ g U)
    (S : Finset ι) (n : ℕ) : f^[n] S ⊆ g^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step ih

-- Deleting edges can only shrink the ancestral set and moral reachability.
private theorem dsep_of_subgraph {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H : Graph ι} (hGH : G.Sub H) {X Y Z : Finset ι} (h : DSep H X Y Z) :
    DSep G X Y Z := by
  have ha (S : Finset ι) : ancestors G S ⊆ ancestors H S := by
    unfold ancestors
    apply iterate_subset
    intro U W hUW j hj
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨i, hi, hj⟩
    · exact Or.inl (hUW hj)
    · exact Or.inr ⟨i, hUW hi, hGH i hj⟩
  have reach (S U : Finset ι) :
      (addNeighbours G (ancestors G S) Z)^[Fintype.card ι] U ⊆
        (addNeighbours H (ancestors H S) Z)^[Fintype.card ι] U := by
    apply iterate_subset
    intro R R' hRR' j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨hjZ, i, hiR, hi, hj, hadj⟩
    · exact Or.inl (hRR' hj)
    · refine Or.inr ⟨hjZ, i, hRR' hiR, ha S hi, ha S hj, ?_⟩
      rcases hadj with hj | hi | ⟨c, hc, hi, hj⟩
      · exact Or.inl (hGH i hj)
      · exact Or.inr (Or.inl (hGH j hi))
      · exact Or.inr (Or.inr ⟨c, ha S hc, hGH c hi, hGH c hj⟩)
  exact ⟨disjoint_of_subset_left (reach _ _) h.1, disjoint_of_subset_left (reach _ _) h.2⟩

private theorem run_append {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Graph ι)
    (st : Finset ι × List (Factor ι)) (initial final : List (Step ι)) :
    run G st (initial ++ final) = (run G st initial).bind (fun s => run G s final) := by
  induction initial generalizing st with
  | nil => rfl
  | cons step rest ih =>
    simp only [List.cons_append, run]
    cases Step.apply G st step with
    | none => rfl
    | some s => exact ih s

theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  set t := r 0
  set y := r 1
  set a := r 2
  set b := r 3
  have hty : t ≠ y := hr.ne (by decide)
  have hta : t ≠ a := hr.ne (by decide)
  have htb : t ≠ b := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  have hab : a ≠ b := hr.ne (by decide)
  have hsets : ({t, a, b} : Finset (Fin n)) = {a, b, t} := by
    ext i
    simp only [mem_insert, mem_singleton]
    tauto
  have hremove : ({b, t} : Finset (Fin n)) \ {b} = {t} := by
    ext i
    simp only [mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun ⟨h, hi⟩ => h.resolve_left hi, fun e => ⟨Or.inr e, e ▸ htb⟩⟩
  have finish {steps : List (Step (Fin n))} {fs : List (Factor (Fin n))}
      (route : run G (∅, [⟨{t}, y, ∅⟩]) steps = some ({a, b}, fs))
      (order : fs.Perm [⟨∅, a, {b}⟩, ⟨∅, b, {t}⟩, ⟨∅, y, {t, a, b}⟩]) :
      ValidAll G (F.map r) t y := by
    apply Certifies.validAll dc hG (steps := steps)
    refine ⟨{a, b}, fs, route, ?_, ?_⟩
    · simp [F, Term.map, a, b]
    · simpa only [F, Term.map, Term.factorsNF, List.map, image_empty, image_insert,
        image_singleton, t, y, a, b] using order
  -- Both interventional branches reach P(b | t) P_t(y | b) summed over B.
  have fromIntervention
      (hy : DSep (under G {t}) {y} {t} {a, b})
      (ha : DSep G {a} {t} {b} ∨
        (t ∉ ancestors G {b} ∧ DSep (bar G {t}) {a} {t} {b}))
      {initial : List (Step (Fin n))}
      (start : run G (∅, [⟨{t}, y, ∅⟩]) initial =
        some ({b}, [⟨{t}, y, {b}⟩, ⟨∅, b, {t}⟩])) :
      ValidAll G (F.map r) t y := by
    have ha' : DSep (bar G ({t} \ ancestors G {b})) {a} {t} {b} := by
      rcases ha with ha | ⟨hnt, ha⟩
      · apply dsep_of_subgraph _ ha
        intro i
        by_cases hi : i ∈ ({t} : Finset (Fin n)) \ ancestors G {b} <;> simp [bar, hi]
      · have hs : ({t} : Finset (Fin n)) \ ancestors G {b} = {t} := by
          ext i
          simp only [mem_sdiff, mem_singleton]
          exact ⟨And.left, fun e => ⟨e, e ▸ hnt⟩⟩
        rwa [hs]
    apply finish (steps := initial ++ [.insert a, .rule3 {t},
      .perm [⟨{t}, y, {a, b}⟩, ⟨∅, a, {b}⟩, ⟨∅, b, {t}⟩], .rule2out {t}])
      (fs := [⟨∅, y, {t, a, b}⟩, ⟨∅, a, {b}⟩, ⟨∅, b, {t}⟩])
    · rw [run_append, start, Option.bind_some]
      simp [run, Step.apply, Factor.deps, Factor.WF, hab, hta, hta.symm,
        htb, hty.symm, hya, hya.symm, hyb, ha', hy,
        singleton_union, List.Perm.swap]
      exact insert_comm a t {b}
    · exact (List.perm_middle (l₁ := [_, _]) (l₂ := [])).symm
  rcases hc with ⟨hy, ha⟩ | ⟨hy, hyaSep⟩ | ⟨hy, ha, hb⟩ | ⟨hy, ha, hybSep⟩
  · -- Drop T from the observational conditional for A.
    apply finish (steps := [.rule2out {t}, .insert b,
      .perm [⟨∅, y, {b, t}⟩, ⟨∅, b, {t}⟩], .insert a, .rule1 {b}])
      (fs := [⟨∅, a, {b}⟩, ⟨∅, y, {t, a, b}⟩, ⟨∅, b, {t}⟩])
    · simp [run, Step.apply, Factor.deps, Factor.WF, rule1Ok, hsets, hty.symm,
        hyb.symm, htb.symm, hta.symm, hab, hya.symm, ha, hy, hremove, List.Perm.swap]
    · exact List.Perm.cons _ (List.Perm.swap _ _ _)
  · -- Insert the normalized factor for A, then condition Y on A.
    apply finish (steps := [.rule2out {t}, .insert b,
      .perm [⟨∅, y, {b, t}⟩, ⟨∅, b, {t}⟩], .addOne a {b},
      .perm [⟨∅, y, {b, t}⟩, ⟨∅, a, {b}⟩, ⟨∅, b, {t}⟩], .rule1 {a, b, t}])
      (fs := [⟨∅, y, {t, a, b}⟩, ⟨∅, a, {b}⟩, ⟨∅, b, {t}⟩])
    · simp [run, Step.apply, Factor.deps, Factor.WF, rule1Ok, hsets, hty.symm,
        hyb.symm, htb.symm, hta.symm, hab, hya, hya.symm, hyb, hy, hyaSep, List.Perm.swap]
    · exact (List.perm_middle (l₁ := [_, _]) (l₂ := [])).symm
  · -- Exchange the intervention for observation in the factor for B.
    apply fromIntervention hy ha (initial := [.insert b, .rule2out {t},
      .perm [⟨{t}, y, {b}⟩, ⟨∅, b, {t}⟩]])
    simp [run, Step.apply, Factor.deps, Factor.WF, hyb.symm, htb.symm, hb, List.Perm.swap]
  · -- Insert the normalized factor for B, then condition Y on B under intervention.
    apply fromIntervention hy ha (initial := [.addOne b {t},
      .perm [⟨{t}, y, ∅⟩, ⟨∅, b, {t}⟩], .rule1 {b}])
    simp [run, Step.apply, Factor.deps, Factor.WF, rule1Ok, hty.symm, hyb, hyb.symm,
      htb, htb.symm, hybSep, List.Perm.swap]

end IdTheory.Discovered.Shape02

example : IdTheory.Sufficient IdTheory.Discovered.Shape02.F IdTheory.Discovered.Shape02.C :=
  IdTheory.Discovered.Shape02.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape02.F IdTheory.Discovered.Shape02.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape02.sufficient

#print axioms IdTheory.Discovered.Shape02.sufficient
