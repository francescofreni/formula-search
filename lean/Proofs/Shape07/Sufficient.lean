import IdTheory

namespace IdTheory.Discovered.Shape07

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b, t) P(b) P(y | a, b). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0, 3}), (3, ∅), (1, {2, 3})] }

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))
section GraphLemmas

variable {ι : Type*}

private theorem iterate_subset {f g : Finset ι → Finset ι}
    (h : ∀ U V, U ⊆ V → f U ⊆ g V) {U V : Finset ι} (hUV : U ⊆ V) (k : ℕ) :
    (f^[k]) U ⊆ (g^[k]) V := by
  induction k with
  | zero => exact hUV
  | succ k ih =>
    simpa only [Function.iterate_succ_apply'] using h _ _ ih

private theorem iterate_subset_fixed {f : Finset ι → Finset ι} (hf : Monotone f)
    {U V : Finset ι} (hUV : U ⊆ V) (hV : f V ⊆ V) (k : ℕ) :
    (f^[k]) U ⊆ V := by
  induction k with
  | zero => exact hUV
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (hf ih).trans hV

variable [Fintype ι] [DecidableEq ι]

private theorem addParents_subset {G H : Graph ι} (hGH : G.Sub H)
    {U V : Finset ι} (hUV : U ⊆ V) : addParents G U ⊆ addParents H V := by
  intro i hi
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi ⊢
  rcases hi with hi | ⟨j, hj, hij⟩
  · exact Or.inl (hUV hi)
  · exact Or.inr ⟨j, hUV hj, hGH j hij⟩

private theorem subset_ancestors (G : Graph ι) (U : Finset ι) : U ⊆ ancestors G U := by
  simpa [ancestors] using iterate_subset (f := id) (g := addParents G)
    (fun _ _ h => h.trans subset_union_left) Subset.rfl (Fintype.card ι)

private theorem ancestors_parents (G : Graph ι) (U : Finset ι) :
    addParents G (ancestors G U) = ancestors G U := by
  let f := addParents G
  have hgrow (S : Finset ι) : S ⊆ f S := subset_union_left
  have lower (k : ℕ) : f ((f^[k]) U) ≠ (f^[k]) U → k ≤ ((f^[k]) U).card := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have hne : f ((f^[k]) U) ≠ (f^[k]) U := fun e => h (congrArg f e)
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hgrow ((f^[k]) U), Ne.symm hne⟩)
      have := ih hne
      omega
  change f ((f^[Fintype.card ι]) U) = (f^[Fintype.card ι]) U
  by_contra h
  have hlow := lower (Fintype.card ι) h
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hgrow ((f^[Fintype.card ι]) U), Ne.symm h⟩)
  have hub := card_le_card (subset_univ (f ((f^[Fintype.card ι]) U)))
  rw [card_univ] at hub
  omega

private theorem dsepDir_restrict {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z X' Y' Z' : Finset ι} (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (ha : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) (h : DSepDir H X Y Z) :
    DSepDir G X' Y' Z' := by
  have hanc : ancestors G (X' ∪ Y' ∪ Z') ⊆ ancestors H (X ∪ Y ∪ Z) :=
    iterate_subset (fun _ _ => addParents_subset hGH) ha _
  have hdiff (U V : Finset ι) (hUV : U ⊆ V) : U \ Z' ⊆ V \ Z :=
    fun _ hi => mem_sdiff.mpr ⟨hUV (mem_sdiff.mp hi).1, fun h => (mem_sdiff.mp hi).2 (hz h)⟩
  have hstep (U V : Finset ι) (hUV : U ⊆ V) :
      addNeighbours G (ancestors G (X' ∪ Y' ∪ Z')) Z' U ⊆
        addNeighbours H (ancestors H (X ∪ Y ∪ Z)) Z V := by
    intro j hj
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨hjz, i, hi, hia, hja, he⟩
    · exact Or.inl (hUV hj)
    · refine Or.inr ⟨fun hj => hjz (hz hj), i, hUV hi, hanc hia, hanc hja, ?_⟩
      rcases he with he | he | ⟨c, hc, hi, hj⟩
      · exact Or.inl (hGH i he)
      · exact Or.inr (Or.inl (hGH j he))
      · exact Or.inr (Or.inr ⟨c, hanc hc, hGH c hi, hGH c hj⟩)
  exact h.mono (iterate_subset hstep (hdiff _ _ hx) _) (hdiff _ _ hy)

private theorem dsep_restrict {G H : Graph ι} (hGH : G.Sub H)
    {X Y Z X' Y' Z' : Finset ι} (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (ha : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) (h : DSep H X Y Z) :
    DSep G X' Y' Z' :=
  ⟨dsepDir_restrict hGH hx hy hz ha h.1,
    dsepDir_restrict hGH hy hx hz (by simpa only [union_comm Y' X', union_comm Y X] using ha) h.2⟩

omit [Fintype ι] in
private theorem bar_sub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  unfold bar
  split
  · exact empty_subset _
  · exact Subset.rfl

private theorem dsep_bar_of_dsep {G : Graph ι} {X Y Z : Finset ι}
    (h : DSep G X Y Z) (S : Finset ι) : DSep (bar G S) X Y Z :=
  dsep_restrict (bar_sub G S) Subset.rfl Subset.rfl Subset.rfl Subset.rfl h

private theorem dsep_bar_of_not_ancestor {G : Graph ι} {t v : ι}
    (h : t ∉ ancestors G {v}) : DSep (bar G {t}) {v} {t} ∅ := by
  let H := bar G {t}
  let B := ancestors G {v}
  have ht : H t = ∅ := by simp [H, bar]
  have hv : v ∈ B := subset_ancestors G {v} (mem_singleton_self v)
  have hvt : v ≠ t := fun e => h (e ▸ hv)
  have hparent {j : ι} (hj : j ∈ B) : t ∉ H j := by
    intro he
    apply h
    rw [← ancestors_parents G {v}]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, j, hj, bar_sub G {t} j he⟩)
  have hclosed : addParents H (insert t B) ⊆ insert t B := by
    intro i hi
    rcases mem_union.mp hi with hi | hi
    · exact hi
    · obtain ⟨_, j, hj, hij⟩ := mem_filter.mp hi
      rcases mem_insert.mp hj with rfl | hj
      · simp [ht] at hij
      · apply mem_insert_of_mem
        change i ∈ ancestors G {v}
        rw [← ancestors_parents G {v}]
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, j, hj, bar_sub G {t} j hij⟩)
  have isolated (X Y : Finset ι) (hXY : X ∪ Y ⊆ insert t B) (i : ι) :
      ¬ moralAdj H (ancestors H (X ∪ Y ∪ ∅)) t i := by
    have ha : ancestors H (X ∪ Y ∪ ∅) ⊆ insert t B :=
      iterate_subset_fixed (fun _ _ hUV => addParents_subset (fun _ => Subset.rfl) hUV)
        (by simpa only [union_empty] using hXY) hclosed _
    have noEdge {j : ι} (hj : j ∈ ancestors H (X ∪ Y ∪ ∅)) : t ∉ H j := by
      rcases mem_insert.mp (ha hj) with rfl | hj
      · simp [ht]
      · exact hparent hj
    rintro ⟨_, hi, he | he | ⟨j, hj, htj, _⟩⟩
    · simp [ht] at he
    · exact noEdge hi he
    · exact noEdge hj htj
  have hleft : {v} ∪ {t} ⊆ insert t B := by
    apply union_subset
    · exact singleton_subset_iff.mpr (mem_insert_of_mem hv)
    · exact singleton_subset_iff.mpr (mem_insert_self _ _)
  have hright : {t} ∪ {v} ⊆ insert t B := by simpa only [union_comm] using hleft
  constructor
  · change DSepDir H {v} {t} ∅
    unfold DSepDir
    simp only [sdiff_empty, disjoint_singleton_right]
    let Q := ancestors H ({v} ∪ {t} ∪ ∅)
    have fixed : addNeighbours H Q ∅ (univ.erase t) = univ.erase t := by
      ext i
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, notMem_empty, not_false_eq_true, true_and]
      refine or_iff_left_of_imp ?_
      rintro ⟨j, _, hj, hi, he⟩
      apply mem_erase.mpr
      refine ⟨?_, mem_univ _⟩
      intro e
      subst i
      apply isolated {v} {t} hleft j
      refine ⟨hi, hj, ?_⟩
      rcases he with he | he | ⟨c, hc, hjc, htc⟩
      · exact Or.inr (Or.inl he)
      · exact Or.inl he
      · exact Or.inr (Or.inr ⟨c, hc, htc, hjc⟩)
    have hsub : ({v} : Finset ι) ⊆ univ.erase t := by simp [hvt]
    have mono : Monotone (addNeighbours H Q ∅) := by
      intro U V hUV _ hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (hUV hi)
      · obtain ⟨_, hj, j, hjU, hadj⟩ := mem_filter.mp hi
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, j, hUV hjU, hadj⟩)
    have reach := iterate_subset_fixed mono hsub (le_of_eq fixed) (Fintype.card ι)
    exact fun h => notMem_erase _ _ (reach h)
  · change DSepDir H {t} {v} ∅
    unfold DSepDir
    simp only [sdiff_empty, disjoint_singleton_right]
    have fixed : addNeighbours H (ancestors H ({t} ∪ {v} ∪ ∅)) ∅ {t} = {t} := by
      ext i
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, notMem_empty, not_false_eq_true, true_and,
        mem_singleton, exists_eq_left]
      exact or_iff_left_of_imp fun hi => False.elim (isolated {t} {v} hright i hi)
    rw [Function.iterate_fixed fixed]
    simpa using hvt

end GraphLemmas
section ProbabilityLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
include dc hG

private theorem observe {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D) (h : DSep G {v} {w} D)
    (z : ∀ i, V i) :
    cond M.joint {v} (insert w D) z = cond M.joint {v} D z := by
  have e := dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simpa using hvw)
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw) (by simpa using h)
  simpa [M.doJoint_empty] using e

private theorem observe_b_given_a {t y a b : ι}
    (hta : t ≠ a) (htb : t ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hyt : y ≠ t) (hab : a ≠ b)
    (hty : DSep G {y} {t} {a}) (hb : DSep G {y} {b} {t, a})
    (z : ∀ i, V i) :
    cond M.joint {y} {a, b} z = cond M.joint {y} {a} z := by
  have pos (D : Finset ι) (w : ∀ i, V i) : 0 < marg M.joint D w := by
    rw [← M.doJoint_empty w]
    exact M.marg_doJoint_pos ∅ D w
  have ht : t ∉ ({a, b} : Finset ι) := by simp [hta, htb]
  rw [cond_total M.joint ht hyt z (fun u => pos _ (Function.update z t u))]
  calc
    _ = ∑ u : V t, cond M.joint {t} {a, b} (Function.update z t u) *
        cond M.joint {y} {a} z := by
      refine sum_congr rfl fun u _ => ?_
      have hset : insert t ({a, b} : Finset ι) = insert b {t, a} := by
        ext i
        simp only [mem_insert, mem_singleton]
        tauto
      rw [hset, observe dc hG M hyb (by simp [hyt, hya]) (by simp [htb.symm, hab.symm]) hb,
        observe dc hG M hyt (by simp [hya]) (by simp [hta]) hty]
      congr 1
      apply cond_congr
      intro i hi
      apply Function.update_of_ne
      intro e
      subst i
      simp [hyt.symm, hta] at hi
    _ = _ := by rw [← sum_mul, sum_cond_one M.joint ht z (pos _ z), one_mul]

private theorem effect_eq_nf {t y : ι} {S : Finset ι} {fs : List (Factor ι)}
    {steps : List (Step ι)}
    (h : run G (∅, [⟨{t}, y, ∅⟩]) steps = some (S, fs))
    (x : ∀ i, V i) : M.effect t y x = nf M S fs x := by
  rw [M.effect_eq_cond hG, ← run_sound dc hG M h x]
  simp [nf, off_empty, Factor.sem]

end ProbabilityLemmas

private theorem perm_rotate {α : Type*} (x y z : α) : [x, y, z].Perm [z, x, y] := by
  exact (List.Perm.cons x (List.Perm.swap z y [])).trans (List.Perm.swap z x [y])

private theorem perm_swap_head {α : Type*} (x y : α) (l : List α) :
    (x :: y :: l).Perm (y :: x :: l) :=
  List.Perm.swap y x l

set_option maxHeartbeats 1000000 in
theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc card M x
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
  change (F.map r).eval M.joint x = M.effect t y x
  let fA : Factor (Fin n) := ⟨∅, a, {t, b}⟩
  let fB : Factor (Fin n) := ⟨∅, b, ∅⟩
  let fY : Factor (Fin n) := ⟨∅, y, {a, b}⟩
  have heval : (F.map r).eval M.joint x = nf M {a, b} [fA, fB, fY] x := by
    simp [F, Term.map, Term.eval, nf, off, Factor.sem, fA, fB, fY, t, y, a, b, M.doJoint_empty]
  rw [heval]
  have finish {steps : List (Step (Fin n))}
      (h : run G (∅, [⟨{t}, y, ∅⟩]) steps = some ({a, b}, [fA, fB, fY])) :
      nf M {a, b} [fA, fB, fY] x = M.effect t y x :=
    (effect_eq_nf (dc n card) hG M h x).symm
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq, ← show t = r 0 from rfl,
    ← show y = r 1 from rfl, ← show a = r 2 from rfl, ← show b = r 3 from rfl] at hc
  rcases hc with ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨_, hn, ha, hy⟩ | ⟨_, _, ha, hy, hb⟩
  · have hroot := dsep_bar_of_not_ancestor hn
    have hobs := hs.symm
    let fYB : Factor (Fin n) := ⟨∅, y, {b}⟩
    apply finish (steps := [.rule3 {t}, .insert b, .perm [fYB, fB],
      .insert a, .rule1 {t, b}, .perm [fA, fB, fY]])
    simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, fYB, fA, fB, fY,
      hty.symm, hta.symm, htb, hya.symm, hyb.symm, hab, hroot, hobs, perm_swap_head,
      List.Perm.cons _ (perm_swap_head fY fB [])]
  · have hroot := dsep_bar_of_not_ancestor hn
    let fYB : Factor (Fin n) := ⟨∅, y, {b}⟩
    apply finish (steps := [.rule3 {t}, .insert b, .addOne a {t, b},
      .perm [fYB, fA, fB], .rule1 {a, b}, .perm [fA, fB, fY]])
    simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, fYB, fA, fB, fY,
      hty.symm, hta.symm, hya, hya.symm, hyb, hyb.symm, hab, hroot, hs, perm_rotate]
    exact (perm_rotate fA fB fY).symm
  · have hroot := dsep_bar_of_not_ancestor hn
    have hact := ha.symm
    have hdrop := dsep_bar_of_dsep hy.symm ({t} \ ancestors G {a, b})
    let fYB : Factor (Fin n) := ⟨{t}, y, {b}⟩
    let fYAB : Factor (Fin n) := ⟨{t}, y, {a, b}⟩
    apply finish (steps := [.insert b, .rule3 {t}, .perm [fYB, fB], .insert a,
      .rule2out {t}, .perm [fYAB, fA, fB], .rule3 {t}, .perm [fA, fB, fY]])
    simp [run, Step.apply, Factor.WF, Factor.deps, fYB, fYAB, fA, fB, fY,
      hty.symm, hta, hta.symm, htb, htb.symm, hya, hya.symm, hyb, hyb.symm,
      hab, hroot, hact, hdrop, perm_swap_head]
    exact (perm_rotate fA fB fY).symm
  · have hact := ha.symm
    have hdrop := dsep_bar_of_dsep hy.symm ({t} \ ancestors G {a})
    have hAB : DSep G {a} {b} {t} := by
      apply DSep.symm
      refine dsep_restrict (fun _ => Subset.rfl) Subset.rfl ?_ Subset.rfl ?_ hb
      · intro i hi
        simp only [mem_insert, mem_singleton] at hi ⊢
        exact Or.inl hi
      · intro i hi
        simp only [mem_union, mem_insert, mem_singleton] at hi ⊢
        tauto
    have hYB : DSep G {y} {b} {t, a} := by
      apply DSep.symm
      refine dsep_restrict (fun _ => Subset.rfl) Subset.rfl ?_ ?_ ?_ hb
      · intro i hi
        simp only [mem_insert, mem_singleton] at hi ⊢
        exact Or.inr hi
      · intro i hi
        simp only [mem_insert, mem_singleton] at hi ⊢
        exact Or.inl hi
      · intro i hi
        simp only [mem_union, mem_insert, mem_singleton] at hi ⊢
        tauto
    let fYA : Factor (Fin n) := ⟨∅, y, {a}⟩
    let fYdoA : Factor (Fin n) := ⟨{t}, y, {a}⟩
    let fAT : Factor (Fin n) := ⟨∅, a, {t}⟩
    have hdiff : ({t, b} : Finset (Fin n)) \ {t} = {b} := by
      ext i
      simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨he | he, hn⟩
        · exact (hn he).elim
        · exact he
      · rintro rfl
        exact ⟨Or.inr rfl, htb.symm⟩
    have hrun : run G (∅, [⟨{t}, y, ∅⟩])
        [.insert a, .rule2out {t}, .perm [fYdoA, fAT], .rule3 {t}, .addOne b ∅,
          .perm [fAT, fB, fYA], .rule1 {t, b}] = some ({b, a}, [fA, fB, fYA]) := by
      simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, fA, fB, fYA, fYdoA, fAT,
        hty.symm, hta, hta.symm, htb, htb.symm, hya, hya.symm, hyb.symm,
        hab, hab.symm, hact, hdrop, hdiff, hAB, perm_swap_head, perm_rotate]
    have hsum : ({b, a} : Finset (Fin n)) = {a, b} := by
      ext i
      simp only [mem_insert, mem_singleton, or_comm]
    rw [effect_eq_nf (dc n card) hG M hrun x, hsum]
    unfold nf
    refine sum_congr rfl fun z _ => ?_
    have hprob := observe_b_given_a (dc n card) hG M hta htb hya hyb hty.symm hab hy.symm hYB z
    simp [fY, fYA, Factor.sem, M.doJoint_empty, hprob]

end IdTheory.Discovered.Shape07

example : IdTheory.Sufficient IdTheory.Discovered.Shape07.F IdTheory.Discovered.Shape07.C :=
  IdTheory.Discovered.Shape07.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape07.F IdTheory.Discovered.Shape07.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape07.sufficient

#print axioms IdTheory.Discovered.Shape07.sufficient
