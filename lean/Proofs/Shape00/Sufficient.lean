import IdTheory

namespace IdTheory.Discovered.Shape00

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b) P(b | t) P(y | a). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {3}), (3, {0}), (1, {2})] }

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({B} ⊥ {A} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(Y) in G[bar B]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (B ∈ An(A) in G) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {A} | {} in G[under B]) ∧ ({A} ⊥ {Y} | {} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.anc ⟨[], []⟩ 3 2) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[], [3]⟩ [3] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] []))))))))))
section GraphLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem iterate_fixed_card (f : Finset ι → Finset ι) (S : Finset ι)
    (hf : ∀ U, U ⊆ f U) :
    f ((f^[Fintype.card ι]) S) = (f^[Fintype.card ι]) S := by
  have lower : ∀ m, f ((f^[m]) S) ≠ (f^[m]) S → m ≤ ((f^[m]) S).card := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro hn
      have hm : f ((f^[m]) S) ≠ (f^[m]) S := fun e => hn (by rw [e, e])
      have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hf ((f^[m]) S), Ne.symm hm⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hm) ht)
  by_contra h
  have ht := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨hf ((f^[Fintype.card ι]) S), Ne.symm h⟩)
  exact (not_lt_of_ge (Finset.card_le_univ _)) (lt_of_le_of_lt (lower _ h) ht)

private theorem mem_ancestors_iff {G : Graph ι} {S : Finset ι} {u : ι} :
    u ∈ ancestors G S ↔ ∃ v ∈ S, Relation.ReflTransGen (fun i j => j ∈ G i) v u := by
  have grow (m : ℕ) : ∀ i ∈ (addParents G)^[m] S,
      ∃ v ∈ S, Relation.ReflTransGen (fun i j => j ∈ G i) v i := by
    induction m with
    | zero => exact fun i hi => ⟨i, hi, .refl⟩
    | succ m ih =>
      intro i hi
      rw [Function.iterate_succ_apply', addParents, mem_union, mem_filter] at hi
      rcases hi with hi | ⟨_, j, hj, he⟩
      · exact ih i hi
      · obtain ⟨v, hv, hp⟩ := ih j hj
        exact ⟨v, hv, hp.tail he⟩
  refine ⟨grow _ u, ?_⟩
  rintro ⟨v, hv, hp⟩
  have base (m : ℕ) : S ⊆ (addParents G)^[m] S := by
    induction m with
    | zero => exact Subset.rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (subset_union_left)
  have fixed : addParents G (ancestors G S) = ancestors G S :=
    iterate_fixed_card (addParents G) S (fun _ => subset_union_left)
  induction hp with
  | refl => exact base _ hv
  | tail _ he ih =>
    rw [← fixed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, _, ih, he⟩)

private theorem anc_single {G : Graph ι} {u v : ι} :
    u ∈ ancestors G {v} ↔ Relation.ReflTransGen (fun i j => j ∈ G i) v u := by
  simp [mem_ancestors_iff]

omit [Fintype ι] [DecidableEq ι] in
private theorem path_from_root {G : Graph ι} {v u : ι}
    (hr : G v = ∅) (hp : Relation.ReflTransGen (fun i j => j ∈ G i) v u) : u = v := by
  induction hp with
  | refl => rfl
  | tail _ he ih => simp [ih, hr] at he

private theorem ancestors_roots_sub {G H : Graph ι} (hGH : G.Sub H)
    {U S : Finset ι} (hr : ∀ v ∈ S, G v = ∅) :
    ancestors G (U ∪ S) ⊆ ancestors H U ∪ S := by
  intro u hu
  obtain ⟨v, hv, hp⟩ := mem_ancestors_iff.mp hu
  rcases mem_union.mp hv with hv | hv
  · exact mem_union_left _ (mem_ancestors_iff.mpr
      ⟨v, hv, Relation.ReflTransGen.mono (fun i _ he => hGH i he) _ _ hp⟩)
  · exact mem_union_right _ ((path_from_root (hr v hv) hp).symm ▸ hv)

private theorem dsep_with_roots {G H : Graph ι} (hGH : G.Sub H)
    {X Y S : Finset ι} (hr : ∀ v ∈ S, G v = ∅) (hd : DSep H X Y ∅) :
    DSep G X Y S := by
  have go (U W : Finset ι) (h : DSepDir H U W ∅) : DSepDir G U W S := by
    let D := ancestors G (U ∪ W ∪ S)
    let E := ancestors H (U ∪ W ∪ ∅)
    have hDE : D ⊆ E ∪ S := by
      simpa [D, E] using (ancestors_roots_sub (U := U ∪ W) hGH hr)
    have edge {i j : ι} (hi : i ∉ S) (hj : j ∉ S) (he : moralAdj G D i j) :
        moralAdj H E i j := by
      refine ⟨(mem_union.mp (hDE he.1)).resolve_right hi,
        (mem_union.mp (hDE he.2.1)).resolve_right hj, ?_⟩
      rcases he.2.2 with hij | hji | ⟨c, hc, hic, hjc⟩
      · exact Or.inl (hGH i hij)
      · exact Or.inr (Or.inl (hGH j hji))
      · have hcS : c ∉ S := fun h => by simp [hr c h] at hic
        exact Or.inr (Or.inr ⟨c, (mem_union.mp (hDE hc)).resolve_right hcS,
          hGH c hic, hGH c hjc⟩)
    have reach (m : ℕ) : ∀ j ∈ (addNeighbours G D S)^[m] (U \ S),
        j ∉ S ∧ j ∈ (addNeighbours H E ∅)^[m] (U \ ∅) := by
      induction m with
      | zero =>
        intro j hj
        exact ⟨(mem_sdiff.mp hj).2, by simpa using (mem_sdiff.mp hj).1⟩
      | succ m ih =>
        intro j hj
        rw [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter] at hj
        rw [Function.iterate_succ_apply']
        rcases hj with hj | ⟨_, hjS, i, hi, hij⟩
        · exact ⟨(ih j hj).1, mem_union_left _ (ih j hj).2⟩
        · exact ⟨hjS, mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _, notMem_empty _, i, (ih i hi).2, edge (ih i hi).1 hjS hij⟩)⟩
    apply Finset.disjoint_left.mpr
    intro j h1 h2
    exact Finset.disjoint_left.mp h (reach _ j h1).2 (by simpa using (mem_sdiff.mp h2).1)
  exact ⟨go X Y hd.1, go Y X hd.2⟩

private theorem dsep_root {G : Graph ι} {u v : ι} (hu : G u = ∅)
    (hn : u ∉ ancestors G {v}) : DSep G {v} {u} ∅ := by
  have huv : u ≠ v := fun h => hn (anc_single.mpr (h ▸ Relation.ReflTransGen.refl))
  have iso (W : Finset ι) (hW : W ⊆ {v} ∪ {u}) (i : ι) :
      ¬ moralAdj G (ancestors G W) u i := by
    have noChild {c : ι} (hc : c ∈ ancestors G W) (he : u ∈ G c) : False := by
      obtain ⟨w, hw, hp⟩ := mem_ancestors_iff.mp hc
      rcases (show w = v ∨ w = u by simpa using hW hw) with rfl | rfl
      · exact hn (anc_single.mpr (hp.tail he))
      · have e := path_from_root hu hp
        simp [e, hu] at he
    rintro ⟨_, hi, he | he | ⟨c, hc, he, _⟩⟩
    · simp [hu] at he
    · exact noChild hi he
    · exact noChild hc he
  have dir (X Y : Finset ι) (hXY : X ∪ Y ⊆ {v} ∪ {u}) (hd : Disjoint X Y)
      (hside : X = {u} ∨ Y = {u}) : DSepDir G X Y ∅ := by
    let W := ancestors G (X ∪ Y ∪ ∅)
    have hi (i : ι) : ¬ moralAdj G W u i := iso _ (by simpa only [union_empty] using hXY) i
    have hj (i : ι) : ¬ moralAdj G W i u := by
      rintro ⟨h1, h2, he | he | ⟨c, hc, hci, hcu⟩⟩
      · exact hi i ⟨h2, h1, Or.inr (Or.inl he)⟩
      · exact hi i ⟨h2, h1, Or.inl he⟩
      · exact hi i ⟨h2, h1, Or.inr (Or.inr ⟨c, hc, hcu, hci⟩)⟩
    rcases hside with rfl | rfl
    · have fixed : addNeighbours G W ∅ {u} = {u} := by
        ext i
        simp [addNeighbours, hi]
      unfold DSepDir
      change Disjoint ((addNeighbours G W ∅)^[Fintype.card ι] ({u} \ ∅)) (Y \ ∅)
      simpa only [sdiff_empty, Function.iterate_fixed fixed] using hd
    · have hnX : u ∉ X := disjoint_singleton_right.mp hd
      have reach (m : ℕ) : u ∉ (addNeighbours G W ∅)^[m] (X \ ∅) := by
        induction m with
        | zero => simpa using hnX
        | succ m ih => simpa [Function.iterate_succ_apply', addNeighbours, hj] using ih
      unfold DSepDir
      simpa only [sdiff_empty, disjoint_singleton_right] using (show
        u ∉ (addNeighbours G W ∅)^[Fintype.card ι] (X \ ∅) from reach _)
  have hd : Disjoint ({v} : Finset ι) {u} := by simp [Ne.symm huv]
  exact ⟨dir _ _ Subset.rfl hd (Or.inr rfl),
    dir _ _ (by rw [union_comm]) hd.symm (Or.inl rfl)⟩

omit [Fintype ι] in
private theorem bar_sub (G : Graph ι) (S : Finset ι) : (bar G S).Sub G := by
  intro i
  by_cases h : i ∈ S <;> simp [bar, h]

private theorem cut_avoiding_ancestor {G : Graph ι} {a y : ι}
    (ha : a ∉ ancestors G {y}) {t : ι} (ht : t ∈ ancestors G {y}) :
    t ∈ ancestors (bar G {a}) {y} := by
  have p := anc_single.mp ht
  clear ht
  apply anc_single.mpr
  induction p with
  | refl => exact .refl
  | tail p he ih =>
    have ne : _ ≠ a := fun e => ha (anc_single.mpr (e ▸ p))
    exact ih.tail (by simpa [bar, ne] using he)

omit [Fintype ι] [DecidableEq ι] in
private theorem rank_path {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i, ∀ j ∈ G i, rank j < rank i) {u v : ι}
    (hp : Relation.ReflTransGen (fun i j => j ∈ G i) v u) :
    rank u ≤ rank v := by
  induction hp with
  | refl => exact le_rfl
  | tail _ he ih => exact (hr _ _ he).le.trans ih

private theorem anc_before {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i, ∀ j ∈ G i, rank j < rank i) {a b : ι}
    (hb : b ∈ ancestors G {a}) (hne : b ≠ a) : rank b < rank a := by
  have hp := anc_single.mp hb
  cases hp with
  | refl => exact (hne rfl).elim
  | tail p he => exact (hr _ _ he).trans_le (rank_path hr p)

private theorem cut_behind {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i, ∀ j ∈ G i, rank j < rank i) {a b y : ι}
    (hb : rank b < rank a) (ha : a ∈ ancestors G {y}) :
    a ∈ ancestors (bar G {b}) {y} := by
  have hp := anc_single.mp ha
  have lift {x : ι} (p : Relation.ReflTransGen (fun i j => j ∈ G i) y x)
      (hx : rank b < rank x) : Relation.ReflTransGen (fun i j => j ∈ bar G {b} i) y x := by
    induction p with
    | refl => exact .refl
    | @tail i j p he ih =>
      have hi := hx.trans (hr i j he)
      have ne : i ≠ b := fun e => (Nat.lt_irrefl _ (e ▸ hi))
      exact (ih hi).tail (by simpa [bar, ne] using he)
  exact anc_single.mpr (lift hp hb)

private theorem dsep_drop {G : Graph ι} {t v : ι}
    (hn : t ∉ ancestors G {v}) : DSep (bar G {t}) {v} {t} ∅ := by
  apply dsep_root (by simp [bar])
  intro ht
  exact hn (anc_single.mpr (Relation.ReflTransGen.mono (fun i _ h => bar_sub G {t} i h) _ _ (anc_single.mp ht)))

private theorem dsep_drop_after {G : Graph ι} {t w v : ι} (hw : w ≠ t)
    (hn : t ∉ ancestors (bar G {w}) {v}) :
    DSep (bar (bar G {w}) {t}) {v} {t} {w} := by
  refine dsep_with_roots (fun _ => Subset.rfl) ?_ (dsep_drop hn)
  intro i hi
  have e : i = w := mem_singleton.mp hi
  subst i
  simp [bar, hw]

private theorem dsep_exchange {G : Graph ι} {t w v : ι}
    (hs : DSep (under G {w}) {v} {w} ∅) :
    DSep (under (bar G {t}) {w}) {v} {w} {t} := by
  refine dsep_with_roots (G := under (bar G {t}) {w}) (H := under G {w}) ?_ ?_ hs
  · intro i j hj
    exact mem_sdiff.mpr ⟨bar_sub G {t} i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  intro i hi
  have e : i = t := mem_singleton.mp hi
  subst i
  simp [bar, under]

end GraphLemmas

section Routes

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem run_permute {G : Graph ι} {S : Finset ι} {fs fs' : List (Factor ι)}
    (hp : fs.Perm fs') (ss : List (Step ι)) :
    run G (S, fs) (.perm fs' :: ss) = run G (S, fs') ss := by
  simp only [run, Step.apply, ite_eq_left hp, Option.bind_some]

private theorem serial_exchange {G : Graph ι} {S : Finset ι}
    {t w v : ι} (htw : t ≠ w) (hvt : v ≠ t) (hvw : v ≠ w)
    (hin : DSep (under (bar G {t}) {w}) {v} {w} {t})
    (hdrop : DSep (bar (bar G {w}) {t}) {v} {t} {w})
    (hout : DSep (under G {w}) {v} {w} ∅)
    (fs : List (Factor ι)) (ss : List (Step ι)) :
    run G (S, ⟨{t}, v, {w}⟩ :: fs) (.rule2in {w} :: .rule3 {t} :: .rule2out {w} :: ss) =
      run G (S, ⟨∅, v, {w}⟩ :: fs) ss := by
  have e : ({t} : Finset ι) ∪ {w} = {t, w} := rfl
  have eDrop : ({t, w} : Finset ι) \ {t} = {w} := by
    simp [insert_sdiff_of_mem, Ne.symm htw]
  simp [run, Step.apply, Factor.WF, htw, hvt, hvw, e, eDrop, hin, hdrop, hout]

end Routes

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
  have habSet : ({b, a} : Finset (Fin n)) = {a, b} := by ext i; simp [or_comm]
  let fa : Factor (Fin n) := ⟨∅, a, {b}⟩
  let fb : Factor (Fin n) := ⟨∅, b, {t}⟩
  let fy : Factor (Fin n) := ⟨∅, y, {a}⟩
  have finish {steps : List (Step (Fin n))} {fs : List (Factor (Fin n))}
      (he : run G (∅, [⟨{t}, y, ∅⟩]) steps = some ({a, b}, fs))
      (hp : fs.Perm [fa, fb, fy]) : ValidAll G (F.map r) t y := by
    apply Certifies.validAll dc hG (steps := steps)
    refine ⟨{a, b}, fs, he, ?_, ?_⟩
    · simp [F, Term.map, a, b]
    · simpa [fa, fb, fy, a, b, t, y, F, Term.map, Term.factorsNF] using hp
  rcases hc with ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hn, hs⟩ | ⟨hy, hby, hay, hba, hTB, hBA, hAY⟩
  · have hd := dsep_drop hn
    have hs' := hs.symm
    refine finish (steps := [.rule3 {t}, .insert a, .insert b, .rule1 {t}])
      (fs := [fb, fa, fy]) ?_ (List.Perm.swap _ _ _)
    simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, fa, fb, fy, hd, hs',
      hty.symm, htb.symm, hya.symm, hyb.symm, hab.symm, habSet]
  · have hd := dsep_drop hn
    have hs' := hs.symm
    let ga : Factor (Fin n) := ⟨∅, a, ∅⟩
    have hp : [fb, ga, fy].Perm [ga, fb, fy] := List.Perm.swap _ _ _
    refine finish (steps := [.rule3 {t}, .insert a, .addOne b {t},
        .perm [ga, fb, fy], .rule1 {b}])
      (fs := [fa, fb, fy]) ?_ (List.Perm.refl _)
    simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, fa, fb, fy, ga, hd, hs', hp,
      hty.symm, htb.symm, hya.symm, hyb.symm, hab, hab.symm, habSet]
  · have hd := dsep_drop hn
    have hs' := hs.symm
    let gy : Factor (Fin n) := ⟨∅, y, ∅⟩
    have hp : [fa, fb, gy].Perm [gy, fa, fb] :=
      (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    have hf : [fy, fa, fb].Perm [fa, fb, fy] :=
      (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    refine finish (steps := [.rule3 {t}, .addOne b {t}, .addOne a {b},
        .perm [gy, fa, fb], .rule1 {a}]) (fs := [fy, fa, fb]) ?_ hf
    simp [run, Step.apply, Factor.WF, Factor.deps, rule1Ok, fa, fb, fy, gy, hd, hs', hp,
      hty.symm, hta.symm, htb.symm, hya, hya.symm, hyb.symm, hab]
  · have hay' : a ∈ ancestors G {y} := by
      by_contra ha
      exact hay (cut_avoiding_ancestor ha hy)
    obtain ⟨rank, hrank⟩ := hG
    have htba : t ∉ ancestors (bar G {b}) {a} := by
      intro ht
      have hp := cut_behind hrank (anc_before hrank hba hab.symm) hay'
      exact hby (anc_single.mpr ((anc_single.mp hp).trans (anc_single.mp ht)))
    have hsTB := hTB.symm
    have hsBA := hBA.symm
    have hsAY := hAY.symm
    have hinB := dsep_exchange (t := t) hsBA
    have hinA := dsep_exchange (t := t) hsAY
    have hdropB := dsep_drop_after htb.symm htba
    have hdropA := dsep_drop_after hta.symm hay
    let ga : Factor (Fin n) := ⟨{t}, a, {b}⟩
    let gy : Factor (Fin n) := ⟨{t}, y, {a}⟩
    have hp1 : [fb, ga, gy].Perm [ga, fb, gy] := List.Perm.swap _ _ _
    have hp2 : [fa, fb, gy].Perm [gy, fa, fb] :=
      (List.Perm.cons _ (List.Perm.swap _ _ _)).trans (List.Perm.swap _ _ _)
    have hf : [fy, fa, fb].Perm [fa, fb, fy] :=
      (List.Perm.swap _ _ _).trans (List.Perm.cons _ (List.Perm.swap _ _ _))
    refine finish (steps := [.insert a, .insert b, .rule2out {t}, .perm [ga, fb, gy],
        .rule2in {b}, .rule3 {t}, .rule2out {b}, .perm [gy, fa, fb],
        .rule2in {a}, .rule3 {t}, .rule2out {a}]) (fs := [fy, fa, fb]) ?_ hf
    have start (ss : List (Step (Fin n))) : run G (∅, [⟨{t}, y, ∅⟩])
        (.insert a :: .insert b :: .rule2out {t} :: ss) =
          run G ({a, b}, [fb, ga, gy]) ss := by
      simp [run, Step.apply, Factor.deps, Factor.WF, fb, ga, gy, hsTB, habSet,
        hta.symm, htb.symm, hya.symm, hyb.symm, hab.symm]
    rw [start, run_permute hp1, serial_exchange htb hta.symm hab hinB hdropB hsBA,
      run_permute hp2, serial_exchange hta hty.symm hya hinA hdropA hsAY]
    rfl

end IdTheory.Discovered.Shape00

example : IdTheory.Sufficient IdTheory.Discovered.Shape00.F IdTheory.Discovered.Shape00.C :=
  IdTheory.Discovered.Shape00.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape00.F IdTheory.Discovered.Shape00.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape00.sufficient

#print axioms IdTheory.Discovered.Shape00.sufficient
