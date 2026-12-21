import IdTheory

namespace IdTheory.Discovered.Shape06

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b, t) P(b) P(y | a). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0, 3}), (3, ∅), (1, {2})] }

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))
section GraphLemmas

variable {ι : Type*}

private theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ ⦃U W⦄, U ⊆ W → f U ⊆ g W)
    {U W : Finset ι} (hUW : U ⊆ W) (k : ℕ) :
    f^[k] U ⊆ g^[k] W := by
  induction k with
  | zero => exact hUW
  | succ k ih => simpa only [Function.iterate_succ_apply'] using h ih

private theorem iterate_stays {f : Finset ι → Finset ι} {S U : Finset ι}
    (h : ∀ ⦃R⦄, R ⊆ U → f R ⊆ U) (hS : S ⊆ U) (k : ℕ) :
    f^[k] S ⊆ U := by
  induction k with
  | zero => exact hS
  | succ k ih => simpa only [Function.iterate_succ_apply'] using h ih

variable [Fintype ι] [DecidableEq ι]

private theorem addParents_subset {G H : Graph ι} (hGH : G.Sub H)
    {U W : Finset ι} (hUW : U ⊆ W) : addParents G U ⊆ addParents H W := by
  intro j hj
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj with hj | ⟨i, hi, hji⟩
  · exact Or.inl (hUW hj)
  · exact Or.inr ⟨i, hUW hi, hGH i hji⟩

private theorem neighbours_subset {G H : Graph ι} (hGH : G.Sub H)
    {U W Z R Q : Finset ι} (hUW : U ⊆ W) (hRQ : R ⊆ Q) :
    addNeighbours G U Z R ⊆ addNeighbours H W Z Q := by
  intro j hj
  simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
  rcases hj with hj | ⟨hjZ, i, hiR, hi, hj, hEdge⟩
  · exact Or.inl (hRQ hj)
  refine Or.inr ⟨hjZ, i, hRQ hiR, hUW hi, hUW hj, ?_⟩
  rcases hEdge with hjG | hiG | ⟨c, hc, hic, hjc⟩
  · exact Or.inl (hGH i hjG)
  · exact Or.inr (Or.inl (hGH j hiG))
  · exact Or.inr (Or.inr ⟨c, hUW hc, hGH c hic, hGH c hjc⟩)

private theorem dsep_of_sub {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z : Finset ι} (hsep : DSep H X Y Z) : DSep G X Y Z := by
  have dir {U W : Finset ι} (hd : DSepDir H U W Z) : DSepDir G U W Z := by
    have hAnc : ancestors G (U ∪ W ∪ Z) ⊆ ancestors H (U ∪ W ∪ Z) :=
      iterate_subset (fun _ _ h => addParents_subset hGH h) Subset.rfl _
    exact Finset.disjoint_of_subset_left
      (iterate_subset (fun _ _ h => neighbours_subset hGH hAnc h) Subset.rfl _) hd
  exact ⟨dir hsep.1, dir hsep.2⟩

private theorem addParents_ancestors (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have step (k : ℕ) : f^[k] S ⊆ f^[k + 1] S := by
    rw [Function.iterate_succ_apply']
    exact subset_union_left
  change f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S
  by_contra h
  -- If the closure still grows at the cardinality bound, every earlier step was strict.
  have strict (k : ℕ) (hk : k ≤ Fintype.card ι) : f^[k] S ⊂ f^[k + 1] S := by
    apply ssubset_of_subset_of_ne (step k)
    intro he
    have hFix : f (f^[k] S) = f^[k] S := by
      rw [← Function.iterate_succ_apply' f k S]
      exact he.symm
    apply h
    have hStable : f^[Fintype.card ι] S = f^[k] S := by
      rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply, Function.iterate_fixed hFix]
    rwa [hStable]
  have size (k : ℕ) (hk : k ≤ Fintype.card ι + 1) : k ≤ (f^[k] S).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hl := Finset.card_lt_card (strict k (by omega))
      have hp := ih (by omega)
      omega
  have hl := size (Fintype.card ι + 1) le_rfl
  have hu := Finset.card_le_univ (f^[Fintype.card ι + 1] S)
  omega

private theorem seed_subset_ancestors (G : Graph ι) (S : Finset ι) :
    S ⊆ ancestors G S := by
  have grow (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans subset_union_left
  exact grow _

private theorem parent_mem_ancestors {G : Graph ι} {S : Finset ι} {i j : ι}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  rw [← addParents_ancestors G S]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem dsep_bar_of_not_ancestor {G : Graph ι} {t v : ι}
    (ht : t ∉ ancestors G {v}) : DSep (bar G {t}) {v} {t} ∅ := by
  let H := bar G {t}
  let U := ancestors G {v}
  let A := ancestors H ({v} ∪ {t} ∪ ∅)
  have hv : v ∈ U := seed_subset_ancestors G {v} (mem_singleton_self v)
  -- The mutilated ancestral graph can only contain the ancestors of v and the root t.
  have hA : A ⊆ insert t U := by
    apply iterate_stays
    · intro R hR j hj
      simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | ⟨i, hi, hji⟩
      · exact hR hj
      have hit : i ≠ t := by
        intro e
        subst i
        simp [H, bar] at hji
      have hiU := (mem_insert.mp (hR hi)).resolve_left hit
      exact mem_insert_of_mem (parent_mem_ancestors hiU (by simpa [H, bar, hit] using hji))
    · exact union_subset (union_subset (singleton_subset_iff.mpr (mem_insert_of_mem hv))
        (singleton_subset_iff.mpr (mem_insert_self t U))) (empty_subset _)
  have noParents : H t = ∅ := by simp [H, bar]
  have noChild {i : ι} (hi : i ∈ A) : t ∉ H i := by
    rcases mem_insert.mp (hA hi) with rfl | hiU
    · simp [noParents]
    · intro hti
      have hit : i ≠ t := fun e => ht (e ▸ hiU)
      exact ht (parent_mem_ancestors hiU (by simpa [H, bar, hit] using hti))
  have isolated (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hti | hit | ⟨c, hc, htc, _⟩⟩
    · simp [noParents] at hti
    · exact noChild hi hit
    · exact noChild hc htc
  have isolated' (i : ι) : ¬ moralAdj H A i t := by
    rintro ⟨hi, _, hit | hti | ⟨c, hc, _, htc⟩⟩
    · exact noChild hi hit
    · simp [noParents] at hti
    · exact noChild hc htc
  have hvt : v ≠ t := fun e => ht (e ▸ hv)
  have forward : (addNeighbours H A ∅)^[Fintype.card ι] {v} ⊆ univ.erase t := by
    apply iterate_stays _ (by simp [hvt])
    intro R hR j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with hj | ⟨_, i, _, hij⟩
    · exact hR hj
    · refine mem_erase.mpr ⟨?_, mem_univ _⟩
      rintro rfl
      exact isolated' i hij
  have backward : (addNeighbours H A ∅)^[Fintype.card ι] {t} ⊆ {t} := by
    apply iterate_stays _ Subset.rfl
    intro R hR j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with hj | ⟨_, i, hi, hij⟩
    · exact hR hj
    · have e := mem_singleton.mp (hR hi)
      subst i
      exact (isolated j hij).elim
  constructor
  · unfold DSepDir
    simp only [sdiff_empty]
    exact Finset.disjoint_of_subset_left forward (by simp)
  · unfold DSepDir
    simp only [sdiff_empty, union_comm ({t} : Finset ι) {v}]
    exact Finset.disjoint_of_subset_left backward (by simp [hvt.symm])

end GraphLemmas

private theorem perm_rotate {α : Type*} (u v w : α) :
    [u, v, w].Perm [v, w, u] :=
  (List.Perm.swap v u [w]).trans ((List.Perm.swap w u []).cons v)

private theorem pair_sdiff_right {α : Type*} [DecidableEq α] {u v : α}
    (h : u ≠ v) : ({u, v} : Finset α) \ {v} = {u} := by
  ext j
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · exact fun ⟨h', hjv⟩ => h'.resolve_right hjv
  · rintro rfl
    exact ⟨Or.inl rfl, h⟩

theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  change
    (t ∉ ancestors G {y} ∧ DSep G {a} {y} ∅) ∨
    (t ∉ ancestors G {y} ∧ DSep G {a} {t} {b}) ∨
    (t ∈ ancestors G {y} ∧ DSep G {y} {t} {a} ∧ t ∉ ancestors G {b} ∧
      DSep (under G {t}) {a} {t} {b}) ∨
    (t ∈ ancestors G {y} ∧ DSep G {y} {t} {a} ∧ t ∈ ancestors G {b} ∧
      DSep G {a} {b} {t} ∧ DSep (under G {t}) {a} {t} ∅) at hc
  change ValidAll G (F.map r) t y
  have mapped : F.map r = ⟨{a, b}, [(a, {t, b}), (b, ∅), (y, {a})]⟩ := by
    simp [F, Term.map, t, y, a, b]
  rw [mapped]
  have hty : t ≠ y := hr.ne (by decide)
  have hta : t ≠ a := hr.ne (by decide)
  have htb : t ≠ b := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  have hab : a ≠ b := hr.ne (by decide)
  have cutY (h : DSep G {y} {t} {a}) : DSep (under G {t}) {y} {t} {a} :=
    dsep_of_sub (fun _ => sdiff_subset) h
  have outTA : ({t, a} : Finset (Fin n)) \ {a} = {t} := pair_sdiff_right hta
  have outTB : ({t, b} : Finset (Fin n)) \ {b} = {t} := pair_sdiff_right htb
  have intoTA : ({t} : Finset (Fin n)) ∪ {a} = {t, a} := rfl
  have intoTB : ({t} : Finset (Fin n)) ∪ {b} = {t, b} := rfl
  have bFirst : ({b, a} : Finset (Fin n)) = {a, b} := Finset.pair_comm b a
  rcases hc with ⟨hny, hay⟩ | ⟨hny, hat⟩ | ⟨_, hyt, hnb, hat⟩ | ⟨_, hyt, _, habt, hat⟩
  · have hDrop := dsep_bar_of_not_ancestor hny
    have hAdd := hay.symm
    apply Certifies.validAll dc hG
      (steps := [.rule3 {t}, .addOne b ∅, .addOne a {t, b},
        .perm [⟨∅, y, ∅⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩], .rule1 {a}])
    refine ⟨{a, b}, [⟨∅, y, {a}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩], ?_, rfl, ?_⟩
    · have hPerm : ([⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩, ⟨∅, y, ∅⟩] : List (Factor (Fin n))).Perm
          [⟨∅, y, ∅⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩] :=
        (perm_rotate _ _ _).symm
      simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok,
        hty.symm, hta.symm, hya, hya.symm, hyb.symm, hab, hDrop, hAdd, hPerm]
    · exact perm_rotate _ _ _
  · have hDrop := dsep_bar_of_not_ancestor hny
    apply Certifies.validAll dc hG
      (steps := [.rule3 {t}, .insert a, .insert b,
        .perm [⟨∅, a, {b}⟩, ⟨∅, b, ∅⟩, ⟨∅, y, {a}⟩], .rule1 {t, b}])
    refine ⟨{a, b}, [⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩, ⟨∅, y, {a}⟩], ?_, rfl, List.Perm.refl _⟩
    have hPerm : ([⟨∅, b, ∅⟩, ⟨∅, a, {b}⟩, ⟨∅, y, {a}⟩] : List (Factor (Fin n))).Perm
          [⟨∅, a, {b}⟩, ⟨∅, b, ∅⟩, ⟨∅, y, {a}⟩] := List.Perm.swap _ _ _
    simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, hty.symm, hta.symm,
      hya.symm, hyb.symm, hab, hab.symm, hDrop, hat, hPerm, outTB, bFirst]
  · have hDrop := dsep_bar_of_not_ancestor hnb
    have hOut := cutY hyt
    apply Certifies.validAll dc hG
      (steps := [.insert a, .insert b, .rule3 {t},
        .perm [⟨{t}, a, {b}⟩, ⟨{t}, y, {a}⟩, ⟨∅, b, ∅⟩], .rule2out {t},
        .perm [⟨{t}, y, {a}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩],
        .rule2out {t}, .rule1 {a}])
    refine ⟨{a, b}, [⟨∅, y, {a}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩], ?_, rfl,
      perm_rotate _ _ _⟩
    have hPerm₁ : ([⟨∅, b, ∅⟩, ⟨{t}, a, {b}⟩, ⟨{t}, y, {a}⟩] : List (Factor (Fin n))).Perm
        [⟨{t}, a, {b}⟩, ⟨{t}, y, {a}⟩, ⟨∅, b, ∅⟩] := perm_rotate _ _ _
    have hPerm₂ : ([⟨∅, a, {t, b}⟩, ⟨{t}, y, {a}⟩, ⟨∅, b, ∅⟩] : List (Factor (Fin n))).Perm
        [⟨{t}, y, {a}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩] := List.Perm.swap _ _ _
    simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, hty.symm, hta.symm,
      hta, htb, htb.symm, hya, hya.symm, hyb.symm, hab, hab.symm, hDrop, hOut, hyt,
      hat, hPerm₁, hPerm₂, outTA, intoTA, intoTB, bFirst]
  · have hOut := cutY hyt
    apply Certifies.validAll dc hG
      (steps := [.insert a, .rule2out {t}, .addOne b ∅,
        .perm [⟨∅, a, {t}⟩, ⟨{t}, y, {a}⟩, ⟨∅, b, ∅⟩], .rule1 {t, b},
        .perm [⟨{t}, y, {a}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩],
        .rule2out {t}, .rule1 {a}])
    refine ⟨{a, b}, [⟨∅, y, {a}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩], ?_, rfl,
      perm_rotate _ _ _⟩
    have hPerm₁ : ([⟨∅, b, ∅⟩, ⟨∅, a, {t}⟩, ⟨{t}, y, {a}⟩] : List (Factor (Fin n))).Perm
        [⟨∅, a, {t}⟩, ⟨{t}, y, {a}⟩, ⟨∅, b, ∅⟩] := perm_rotate _ _ _
    have hPerm₂ : ([⟨∅, a, {t, b}⟩, ⟨{t}, y, {a}⟩, ⟨∅, b, ∅⟩] : List (Factor (Fin n))).Perm
        [⟨{t}, y, {a}⟩, ⟨∅, a, {t, b}⟩, ⟨∅, b, ∅⟩] := List.Perm.swap _ _ _
    have outTB' : ({t, b} : Finset (Fin n)) \ {t} = {b} := by
      rw [Finset.pair_comm t b]
      exact pair_sdiff_right htb.symm
    simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, hty.symm, hta.symm,
      hta, htb.symm, hya, hya.symm, hyb.symm, hab, hab.symm, hOut, hyt, habt,
      hat, hPerm₁, hPerm₂, outTA, outTB', intoTA, bFirst]

end IdTheory.Discovered.Shape06

example : IdTheory.Sufficient IdTheory.Discovered.Shape06.F IdTheory.Discovered.Shape06.C :=
  IdTheory.Discovered.Shape06.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape06.F IdTheory.Discovered.Shape06.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape06.sufficient

#print axioms IdTheory.Discovered.Shape06.sufficient
