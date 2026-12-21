import IdTheory
import Mathlib.Tactic.FieldSimp

namespace IdTheory.Discovered.Shape08

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b, t) P(b) P(y | a, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0, 3}), (3, ∅), (1, {0, 2})] }

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {B} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({B} ⊥ {Y} | {A, T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [3] [0])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0])) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [3] [1] [2, 0]))))))
section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Reaches (G : Graph ι) (a b : ι) : Prop :=
  Relation.ReflTransGen (fun i j => i ∈ G j) a b

private theorem reaches_of_iterate_addParents (G : Graph ι) (U : Finset ι) (k : ℕ) :
    ∀ i ∈ (addParents G)^[k] U, ∃ j ∈ U, Reaches G i j := by
  induction k with
  | zero =>
    intro i hi
    exact ⟨i, hi, .refl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with hprev | hparent
    · exact ih i hprev
    · obtain ⟨j, hj, hij⟩ := (mem_filter.mp hparent).2
      obtain ⟨l, hl, hjl⟩ := ih j hj
      exact ⟨l, hl, hjl.head hij⟩

private theorem sep_dir_empty_of_no_common_source (G : Graph ι) (T Y : ι)
    (h : ∀ q, Reaches G q T → Reaches G q Y → False) :
    DSepDir G {T} {Y} ∅ := by
  let U : Finset ι := {T} ∪ {Y} ∪ ∅
  let A := ancestors G U
  have hA (i : ι) (hi : i ∈ A) : Reaches G i T ∨ Reaches G i Y := by
    obtain ⟨j, hj, hij⟩ := reaches_of_iterate_addParents G U (Fintype.card ι) i hi
    simp [U] at hj
    rcases hj with rfl | rfl
    · exact Or.inl hij
    · exact Or.inr hij
  have hstep (i j : ι) (hi : Reaches G i T) (hij : moralAdj G A i j) : Reaches G j T := by
    rcases hA j hij.2.1 with hj | hj
    · exact hj
    · rcases hij.2.2 with hji | hij | ⟨c, hc, hic, hjc⟩
      · exact (h j (hi.head hji) hj).elim
      · exact (h i hi (hj.head hij)).elim
      · rcases hA c hc with hc | hc
        · exact (h j (hc.head hjc) hj).elim
        · exact (h i hi (hc.head hic)).elim
  have hreach (k : ℕ) : ∀ i ∈ (addNeighbours G A ∅)^[k] {T}, Reaches G i T := by
    induction k with
    | zero =>
      intro i hi
      have hi' : i = T := mem_singleton.mp hi
      subst i
      exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hprev | hneigh
      · exact ih i hprev
      · obtain ⟨j, hj, hji⟩ := (mem_filter.mp hneigh).2.2
        exact hstep j i (ih j hj) hji
  change Disjoint ((addNeighbours G A ∅)^[Fintype.card ι] ({T} \ ∅)) ({Y} \ ∅)
  simp only [sdiff_empty]
  apply disjoint_left.mpr
  intro i hi hiy
  rw [mem_singleton] at hiy
  subst i
  exact h Y (hreach _ Y hi) .refl

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem iterate_finset_fixed (f : Finset ι → Finset ι)
    (hf : ∀ U, U ⊆ f U) (U : Finset ι) :
    f (f^[Fintype.card ι] U) = f^[Fintype.card ι] U := by
  let S (k : ℕ) := f^[k] U
  have hstep (k : ℕ) : S (k + 1) = f (S k) := Function.iterate_succ_apply' f k U
  have hconstant {k : ℕ} (he : f (S k) = S k) (j : ℕ) : S (k + j) = S k := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Nat.add_succ, hstep, ih, he]
  change f (S (Fintype.card ι)) = S (Fintype.card ι)
  by_contra hne
  have hlt (k : ℕ) (hk : k ≤ Fintype.card ι) : (S k).card < (S (k + 1)).card := by
    rw [hstep]
    apply card_lt_card
    refine ssubset_of_subset_of_ne (hf _) ?_
    intro he
    obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
    exact hne (by rw [hj, hconstant he.symm]; exact he.symm)
  have hlower (k : ℕ) (hk : k ≤ Fintype.card ι + 1) : k ≤ (S k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h₁ := ih (by omega)
      have h₂ := hlt k (by omega)
      omega
  exact (Nat.not_succ_le_self _) ((hlower _ le_rfl).trans (card_le_univ _))

omit [Fintype ι] [DecidableEq ι] in
private theorem subset_iterate_finset (f : Finset ι → Finset ι)
    (hf : ∀ U, U ⊆ f U) (U : Finset ι) (n : ℕ) :
    U ⊆ f^[n] U := by
  induction n with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

private theorem not_sep_of_common_source (G H : Graph ι) (hsub : H.Sub G)
    (X Y : ι) (D : Finset ι) (hx : X ∉ D) (hy : Y ∉ D)
    (hH : ∀ i j, i ∈ H j → i ∉ D)
    (q : ι) (hqX : Reaches H q X) (hqY : Reaches H q Y) :
    ¬ DSep G {X} {Y} D := by
  intro h
  let U : Finset ι := {X} ∪ {Y} ∪ D
  let A := ancestors G U
  let R := (addNeighbours G A D)^[Fintype.card ι] ({X} \ D)
  have hA₀ : U ⊆ A := subset_iterate_finset (addParents G)
    (fun _ => subset_union_left) U _
  have hpar : addParents G A = A :=
    iterate_finset_fixed (addParents G) (fun _ => subset_union_left) U
  have hR₀ : {X} \ D ⊆ R := subset_iterate_finset (addNeighbours G A D)
    (fun _ => subset_union_left) _ _
  have hneigh : addNeighbours G A D R = R :=
    iterate_finset_fixed (addNeighbours G A D) (fun _ => subset_union_left) _
  have hstep (i j : ι) (hjA : j ∈ A) (hjD : j ∉ D) (hij : i ∈ H j) :
      i ∈ A ∧ i ∉ D ∧ (i ∈ R ↔ j ∈ R) := by
    have hiA : i ∈ A := by
      rw [← hpar]
      apply mem_union_right
      exact mem_filter.mpr ⟨mem_univ _, j, hjA, hsub j hij⟩
    have hiD := hH i j hij
    refine ⟨hiA, hiD, ?_⟩
    constructor
    · intro hiR
      rw [← hneigh]
      apply mem_union_right
      exact mem_filter.mpr ⟨mem_univ _, hjD, i, hiR, hiA, hjA, Or.inr (Or.inl (hsub j hij))⟩
    · intro hjR
      rw [← hneigh]
      apply mem_union_right
      exact mem_filter.mpr ⟨mem_univ _, hiD, j, hjR, hjA, hiA, Or.inl (hsub j hij)⟩
  have hpath {a b : ι} (p : Reaches H a b) :
      b ∈ A → b ∉ D → a ∈ A ∧ a ∉ D ∧ (a ∈ R ↔ b ∈ R) := by
    induction p with
    | refl => exact fun h₁ h₂ => ⟨h₁, h₂, Iff.rfl⟩
    | @tail i j _ hij ih =>
      intro hjA hjD
      obtain ⟨hiA, hiD, hiR⟩ := hstep i j hjA hjD hij
      obtain ⟨haA, haD, haR⟩ := ih hiA hiD
      exact ⟨haA, haD, haR.trans hiR⟩
  have hXA : X ∈ A := hA₀ (by simp [U])
  have hYA : Y ∈ A := hA₀ (by simp [U])
  have hXR : X ∈ R := hR₀ (by simp [hx])
  have hqR : q ∈ R := (hpath hqX hXA hx).2.2.mpr hXR
  have hYR : Y ∈ R := (hpath hqY hYA hy).2.2.mp hqR
  exact disjoint_left.mp h.1 hYR (by simp [hy])

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def isolate (G : Graph ι) (v : ι) : Graph ι :=
  fun i => if i = v then ∅ else G i \ {v}

omit [Fintype ι] [DecidableEq ι] in
private theorem root_source {G : Graph ι} {v q : ι} (hroot : G v = ∅)
    (h : Reaches G q v) : q = v := by
  rcases h.cases_tail with h | ⟨p, _, hp⟩
  · exact h.symm
  · simp [hroot] at hp

omit [Fintype ι] in
private theorem reaches_isolate_or_through {G : Graph ι} {q w v : ι}
    (h : Reaches G q w) :
    Reaches (isolate G v) q w ∨ (Reaches G q v ∧ Reaches G v w) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail u w hqu huw ih =>
    rcases ih with hqu' | ⟨hqv, hvu⟩
    · by_cases hw : w = v
      · subst w
        exact Or.inr ⟨hqu.tail huw, .refl⟩
      · by_cases hu : u = v
        · subst u
          exact Or.inr ⟨hqu, .single huw⟩
        · exact Or.inl (hqu'.tail (by simp [isolate, hw, hu, huw]))
    · exact Or.inr ⟨hqv, hvu.tail huw⟩

private theorem anc_iff_reaches {G : Graph ι} {S : Finset ι} {q : ι} :
    q ∈ ancestors G S ↔ ∃ w ∈ S, Reaches G q w := by
  constructor
  · exact reaches_of_iterate_addParents G S _ q
  · rintro ⟨w, hw, h⟩
    have hbase : S ⊆ ancestors G S :=
      subset_iterate_finset (addParents G) (fun _ => subset_union_left) S _
    have hclosed : addParents G (ancestors G S) = ancestors G S :=
      iterate_finset_fixed (addParents G) (fun _ => subset_union_left) S
    have aux {i j : ι} (p : Reaches G i j) : j ∈ ancestors G S → i ∈ ancestors G S := by
      induction p with
      | refl => exact id
      | @tail u j _ huj ih =>
        intro hj
        apply ih
        rw [← hclosed]
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, j, hj, huj⟩)
    exact aux h (hbase hw)

end

section

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
private theorem parent_on_path {G : Graph ι} {u v : ι} (h : Reaches G u v) (hne : v ≠ u) :
    ∃ p, Reaches G u p ∧ p ∈ G v := by
  rcases h.cases_tail with h | ⟨p, hup, hpv⟩
  · exact (hne h).elim
  · exact ⟨p, hup, hpv⟩

omit [DecidableEq ι] in
private theorem rank_le_reaches {G : Graph ι} {rank : ι → ℕ}
    (hrank : ∀ i, ∀ j ∈ G i, rank j < rank i) {u v : ι} (p : Reaches G u v) :
    rank u ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (hrank _ _ h).le

omit [DecidableEq ι] in
private theorem mem_parent_no_reverse {G : Graph ι} (hG : Acyclic G)
    {u v : ι} (hp : u ∈ G v) : ¬ Reaches G v u := by
  intro h
  obtain ⟨rank, hrank⟩ := hG
  exact (Nat.not_lt_of_ge (rank_le_reaches hrank h)) (hrank _ _ hp)

omit [DecidableEq ι] in
private theorem reaches_asymm_of_ne {G : Graph ι} (hG : Acyclic G)
    {u v : ι} (h : Reaches G u v) (hne : v ≠ u) : ¬ Reaches G v u := by
  intro p
  obtain ⟨w, huw, hwv⟩ := parent_on_path h hne
  exact mem_parent_no_reverse hG hwv (p.trans huw)

omit [DecidableEq ι] in
private theorem reaches_sub {G H : Graph ι} (hsub : H.Sub G)
    {u v : ι} (p : Reaches H u v) : Reaches G u v := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hsub _ h)

private theorem reach_cut_out {G : Graph ι} {u v b : ι} (p : Reaches G u v)
    (h : ∀ j, b ∈ G j → ¬ Reaches G j v) : Reaches (under G {b}) u v := by
  induction p with
  | refl => exact .refl
  | @tail w v _ hwv ih =>
    have hw : w ≠ b := by
      rintro rfl
      exact h v hwv .refl
    exact (ih (fun j hj hjw => h j hj (hjw.tail hwv))).tail
      (mem_sdiff.mpr ⟨hwv, by simpa using hw⟩)

private theorem reach_cut_out_of_no_reaches {G : Graph ι} {u v b : ι}
    (p : Reaches G u v) (h : ¬ Reaches G u b) : Reaches (under G {b}) u v := by
  induction p with
  | refl => exact .refl
  | @tail w v huw hwv ih =>
    have hw : w ≠ b := fun he => h (he ▸ huw)
    exact ih.tail (mem_sdiff.mpr ⟨hwv, by simpa using hw⟩)

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sep_dir_of_closed (G : Graph ι) (X Y : ι) (Z : Finset ι)
    (hx : X ∉ Z) (hy : Y ∉ Z) (P : ι → Prop) (hPX : P X) (hnPY : ¬ P Y)
    (hstep : ∀ i j, P i → i ∉ Z → j ∉ Z →
      moralAdj G (ancestors G ({X} ∪ {Y} ∪ Z)) i j → P j) :
    DSepDir G {X} {Y} Z := by
  let An := ancestors G ({X} ∪ {Y} ∪ Z)
  have hiter (k : ℕ) : ∀ i ∈ (addNeighbours G An Z)^[k] {X}, P i ∧ i ∉ Z := by
    induction k with
    | zero =>
      intro i hi
      obtain rfl : i = X := mem_singleton.mp hi
      exact ⟨hPX, hx⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact ih i hi
      · obtain ⟨hiZ, j, hj, hji⟩ := (mem_filter.mp hi).2
        exact ⟨hstep j i (ih j hj).1 (ih j hj).2 hiZ hji, hiZ⟩
  change Disjoint ((addNeighbours G An Z)^[Fintype.card ι] ({X} \ Z)) ({Y} \ Z)
  have hX : ({X} : Finset ι) \ Z = {X} := by
    ext i
    simp only [mem_sdiff, mem_singleton]
    exact ⟨And.left, fun h => ⟨h, h ▸ hx⟩⟩
  have hY : ({Y} : Finset ι) \ Z = {Y} := by
    ext i
    simp only [mem_sdiff, mem_singleton]
    exact ⟨And.left, fun h => ⟨h, h ▸ hy⟩⟩
  rw [hX, hY]
  apply disjoint_left.mpr
  intro j hj hjY
  obtain rfl : j = Y := mem_singleton.mp hjY
  exact hnPY (hiter _ _ hj).1


end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem isolate_sub (G : Graph ι) (B : ι) : (isolate G B).Sub G := by
  intro i j hj
  by_cases he : i = B
  · simp [isolate, he] at hj
  · exact (mem_sdiff.mp (by simpa [isolate, he] using hj : j ∈ G i \ {B})).1

private theorem sep_of_one_sided_ancestors (G : Graph ι) (X Y B : ι)
    (hx : X ≠ B) (hy : Y ≠ B)
    (hno : ∀ q, Reaches (isolate G B) q X → Reaches (isolate G B) q Y → False)
    (hn : ∀ q, Reaches G q B → ¬ Reaches (isolate G B) q Y) :
    DSep G {X} {Y} {B} := by
  let H := isolate G B
  let S : Finset ι := {X} ∪ {Y} ∪ {B}
  let P (i : ι) : Prop := Reaches G i B ∨ Reaches H i X
  have hright {i : ι} (hi : P i) (h : Reaches H i Y) : False :=
    hi.elim (fun hb => hn i hb h) (fun hx => hno i hx h)
  have hlabel (i : ι) (hi : i ∈ ancestors G S) : P i ∨ Reaches H i Y := by
    obtain ⟨w, hw, hiw⟩ := anc_iff_reaches.mp hi
    simp only [S, mem_union, mem_singleton] at hw
    rcases hw with (rfl | rfl) | rfl
    · rcases reaches_isolate_or_through (v := B) hiw with h | ⟨h, _⟩
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
    · rcases reaches_isolate_or_through (v := B) hiw with h | ⟨h, _⟩
      · exact Or.inr h
      · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inl hiw)
  have hedge {i j : ι} (hi : i ≠ B) (hj : j ≠ B) (h : i ∈ G j) : i ∈ H j := by
    simp [H, isolate, hi, hj, h]
  have hup {i j : ι} (hi : i ≠ B) (hj : j ≠ B) (he : i ∈ G j)
      (h : P j) : P i :=
    h.elim (fun hp => Or.inl (hp.head he)) (fun hp => Or.inr (hp.head (hedge hi hj he)))
  have hstep (i j : ι) (hi : i ≠ B) (hj : j ≠ B) (h : P i)
      (hm : moralAdj G (ancestors G S) i j) : P j := by
    rcases hm.2.2 with hji | hij | ⟨c, hc, hic, hjc⟩
    · exact hup hj hi hji h
    · rcases hlabel j hm.2.1 with hP | hY
      · exact hP
      · exact (hright h (hY.head (hedge hi hj hij))).elim
    · by_cases hcb : c = B
      · exact Or.inl (.single (hcb ▸ hjc))
      · rcases hlabel c hc with hP | hY
        · exact hup hj hcb hjc hP
        · exact (hright h (hY.head (hedge hi hcb hic))).elim
  have hY : ¬ P Y := fun h => hright h .refl
  have hX : P X := Or.inr .refl
  have hx' : X ∉ ({B} : Finset ι) := by simpa using hx
  have hy' : Y ∉ ({B} : Finset ι) := by simpa using hy
  refine ⟨sep_dir_of_closed G X Y {B} hx' hy' P hX hY (fun i j h hi hj hm =>
    hstep i j (by simpa using hi) (by simpa using hj) h hm), ?_⟩
  apply sep_dir_of_closed G Y X {B} hy' hx' (fun i => ¬ P i) hY (fun h => h hX)
  intro i j h hi hj hm hp
  have hs : moralAdj G (ancestors G S) j i := by
    have he : ({Y} : Finset ι) ∪ {X} ∪ {B} = S := by simp [S]
    rw [he] at hm
    refine ⟨hm.2.1, hm.1, ?_⟩
    rcases hm.2.2 with ha | ha | ⟨c, hc, hic, hjc⟩
    · exact Or.inr (Or.inl ha)
    · exact Or.inl ha
    · exact Or.inr (Or.inr ⟨c, hc, hjc, hic⟩)
  exact h (hstep j i (by simpa using hj) (by simpa using hi) hp hs)

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

private def weighted (M : Model G V) (x : ∀ i, V i) (U : Finset ι)
    (f : (∀ i, V i) → ℝ) : ℝ :=
  ∑ z ∈ off U x, f z * ∏ i ∈ U, M.cpt i z (z i)

private theorem weighted_eliminate (M : Model G V) (x : ∀ i, V i)
    {U : Finset ι} {m : ι} (hm : m ∈ U)
    (hchild : ∀ i ∈ U, m ∉ G i) (f : (∀ i, V i) → ℝ) :
    weighted M x U f =
      weighted M x (U.erase m)
        (fun z => ∑ u : V m, f (Function.update z m u) * M.cpt m z u) := by
  classical
  have hme : m ∉ U.erase m := notMem_erase m U
  unfold weighted
  conv_lhs => rw [← insert_erase hm, sum_off_insert hme]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun u _ => ?_
  rw [prod_insert hme, Function.update_self, mul_assoc]
  have hl : M.cpt m (Function.update z m u) = M.cpt m z :=
    M.local_ m _ _ fun j hj =>
      Function.update_of_ne (show j ≠ m from fun e => hchild m hm (e ▸ hj)) _ _
  rw [hl]
  apply congrArg (fun q : ℝ => f (Function.update z m u) * (M.cpt m z u * q))
  refine prod_congr rfl fun i hi => ?_
  have hn := ne_of_mem_erase hi
  rw [Function.update_of_ne hn]
  exact congrFun (M.local_ i (Function.update z m u) z fun j hj =>
    Function.update_of_ne (show j ≠ m from fun e => hchild i (mem_of_mem_erase hi) (e ▸ hj)) _ _) (z i)

private theorem weighted_local (M : Model G V) (x : ∀ i, V i)
    (rank : ι → ℕ) (hr : ∀ i, ∀ j ∈ G i, rank j < rank i)
    (i : ι) (g : (∀ j, V j) → ℝ) (f : V i → ℝ)
    (hg : ∀ j, rank i ≤ rank j → ∀ z v, g (Function.update z j v) = g z)
    (U : Finset ι) (hi : i ∈ U) :
    weighted M x U (fun z => g z * f (z i)) =
      weighted M x U (fun z => g z * ∑ v, f v * M.cpt i z v) := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    obtain ⟨m, hm, hmax⟩ := U.exists_max_image rank ⟨i, hi⟩
    have hchild : ∀ j ∈ U, m ∉ G j := by
      intro j hj hjm
      exact (not_lt_of_ge (hmax j hj)) (hr j m hjm)
    rw [weighted_eliminate M x hm hchild, weighted_eliminate M x hm hchild]
    have hgi (z : ∀ j, V j) (v : V m) :
        g (Function.update z m v) = g z := hg m (hmax i hi) z v
    have hci (z : ∀ j, V j) (v : V m) :
        M.cpt i (Function.update z m v) = M.cpt i z :=
      M.local_ i _ _ fun j hj =>
        Function.update_of_ne (by rintro rfl; exact hchild i hi hj) _ _
    simp only [hgi, hci]
    by_cases he : m = i
    · subst m
      simp only [Function.update_self, mul_assoc, ← mul_sum, M.norm, mul_one]
    · have him : i ≠ m := Ne.symm he
      simp only [Function.update_of_ne him, ← mul_sum, M.norm, mul_one]
      exact ih _ (erase_ssubset hm) (mem_erase.mpr ⟨him, hi⟩)

private theorem weighted_add (M : Model G V) (x : ∀ i, V i)
    (U : Finset ι) (f g : (∀ i, V i) → ℝ) :
    weighted M x U (fun z => f z + g z) =
      weighted M x U f + weighted M x U g := by
  simp only [weighted, add_mul, sum_add_distrib]

private theorem weighted_mul (M : Model G V) (x : ∀ i, V i)
    (U : Finset ι) (c : ℝ) (f : (∀ i, V i) → ℝ) :
    weighted M x U (fun z => c * f z) = c * weighted M x U f := by
  simp only [weighted, mul_assoc, mul_sum]

private theorem weighted_sum {κ : Type*} (M : Model G V) (x : ∀ i, V i)
    (U : Finset ι) (S : Finset κ) (f : κ → (∀ i, V i) → ℝ) :
    weighted M x U (fun z => ∑ j ∈ S, f j z) =
      ∑ j ∈ S, weighted M x U (f j) := by
  classical
  simp only [weighted, sum_mul]
  rw [sum_comm]

private theorem weighted_do (M : Model G V) (x : ∀ i, V i) (T : ι)
    (f : (∀ i, V i) → ℝ) :
    weighted M x (univ \ {T}) f = ∑ z, f z * M.doJoint {T} x z := by
  classical
  unfold weighted off Model.doJoint
  rw [sum_filter]
  refine sum_congr rfl fun z _ => ?_
  simp only [mem_sdiff, mem_univ, true_and, not_not]
  split_ifs <;> simp

end

section

variable {n : ℕ}

private def bitSign (v : Fin 2) : ℝ := if v = 0 then -1 else 1

private def rootScore (T i : Fin n) (v : Fin 2) : ℝ :=
  if i = T then if v = 0 then 0 else 1 else bitSign v

private theorem bitSign_sq (v : Fin 2) : bitSign v * bitSign v = 1 := by
  unfold bitSign
  split_ifs <;> norm_num

private theorem rootScore_bounds (T i : Fin n) (v : Fin 2) :
    -1 ≤ rootScore T i v ∧ rootScore T i v ≤ 1 := by
  unfold rootScore bitSign
  split_ifs <;> norm_num

private noncomputable def gain (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private theorem gain_pos (n : ℕ) : 0 < gain n := by unfold gain; positivity

private noncomputable def signal (G : Graph (Fin n)) (T i : Fin n)
    (z : Fin n → Fin 2) : ℝ :=
  gain n * ∑ j ∈ G i, rootScore T j (z j)

private theorem signal_abs_lt (G : Graph (Fin n)) (T i : Fin n) (z : Fin n → Fin 2) :
    |signal G T i z| < 1 := by
  have hS : (G i).card ≤ n := by
    simpa using card_le_univ (G i)
  have hbound : |∑ j ∈ G i, rootScore T j (z j)| ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ j ∈ G i, |rootScore T j (z j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ G i, (1 : ℝ) := sum_le_sum fun j _ =>
        abs_le.mpr (rootScore_bounds T j (z j))
      _ ≤ _ := by simpa using (show ((G i).card : ℝ) ≤ (n : ℝ) by exact_mod_cast hS)
  rw [signal, abs_mul, abs_of_pos (gain_pos n), gain, ← div_eq_inv_mul]
  rw [div_lt_iff₀ (by positivity : 0 < (n : ℝ) + 1)]
  linarith

private noncomputable def signalModel (G : Graph (Fin n)) (T : Fin n) :
    Model G (fun _ => Fin 2) where
  cpt i z v := (1 + bitSign v * signal G T i z) / 2
  local_ i z z' h := by
    have he : signal G T i z = signal G T i z' := by
      unfold signal
      congr 1
      exact sum_congr rfl fun j hj => congrArg (rootScore T j) (h j hj)
    simp only [he]
  pos i z v := by
    have hh := abs_lt.mp (signal_abs_lt G T i z)
    unfold bitSign
    split_ifs <;> linarith
  norm i z := by
    rw [Fin.sum_univ_two]
    norm_num [bitSign]
    ring

private theorem score_average (G : Graph (Fin n)) (T i : Fin n)
    (hi : i ≠ T) (z : Fin n → Fin 2) :
    ∑ v, rootScore T i v * (signalModel G T).cpt i z v = signal G T i z := by
  rw [Fin.sum_univ_two]
  simp [signalModel, rootScore, hi, bitSign]
  ring

private noncomputable abbrev atTreatment {n : ℕ} (G : Graph (Fin n)) (T : Fin n) (t : Fin 2)
    (f : (Fin n → Fin 2) → ℝ) : ℝ :=
  weighted (signalModel G T) (fun _ => t) (univ \ {T}) f

private theorem atTreatment_congr (G : Graph (Fin n)) (T : Fin n) (t : Fin 2)
    (f g : (Fin n → Fin 2) → ℝ)
    (h : ∀ z, z T = t → f z = g z) :
    atTreatment G T t f = atTreatment G T t g := by
  simp only [atTreatment, weighted_do]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : z T = t
  · rw [h z he]
  · simp [Model.doJoint, he]

private theorem atTreatment_const (G : Graph (Fin n)) (hG : Acyclic G)
    (T : Fin n) (t : Fin 2) (c : ℝ) :
    atTreatment G T t (fun _ => c) = c := by
  rw [atTreatment, weighted_do, ← mul_sum, Model.sum_doJoint _ hG, mul_one]

private theorem rank_refine (G : Graph (Fin n)) (hG : Acyclic G) :
    ∃ rank : Fin n → ℕ, Function.Injective rank ∧ ∀ i, ∀ j ∈ G i, rank j < rank i := by
  obtain ⟨rho, hrho⟩ := hG
  let rank (i : Fin n) := rho i * (n + 1) + i.val
  have hmono {i j : Fin n} (h : rho i < rho j) : rank i < rank j := by
    have hmul := Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt h)
    have hi := i.isLt
    dsimp [rank]
    rw [Nat.succ_mul] at hmul
    omega
  refine ⟨rank, ?_, fun i j hj => hmono (hrho i j hj)⟩
  intro i j h
  have he : rho i = rho j := by
    rcases lt_trichotomy (rho i) (rho j) with hlt | he | hgt
    · exact (ne_of_lt (hmono hlt) h).elim
    · exact he
    · exact (ne_of_lt (hmono hgt) h.symm).elim
  apply Fin.ext
  dsimp [rank] at h
  rw [he] at h
  omega

private abbrev scoreAt (T i : Fin n) (z : Fin n → Fin 2) : ℝ :=
  rootScore T i (z i)

private theorem firstMoment_rec (G : Graph (Fin n)) (T : Fin n) (t : Fin 2)
    (rank : Fin n → ℕ) (hr : ∀ i, ∀ j ∈ G i, rank j < rank i)
    (i : Fin n) (hi : i ≠ T) :
    atTreatment G T t (scoreAt T i) =
      gain n * ∑ j ∈ G i, atTreatment G T t (scoreAt T j) := by
  have h := weighted_local (signalModel G T) (fun _ => t) rank hr i
    (fun _ => 1) (rootScore T i) (by intros; rfl) (univ \ {T}) (by simp [hi])
  simp only [one_mul, score_average _ _ _ hi] at h
  change atTreatment G T t (scoreAt T i) =
    gain n * ∑ j ∈ G i, atTreatment G T t (scoreAt T j)
  rw [show atTreatment G T t (scoreAt T i) = atTreatment G T t (signal G T i) from h]
  exact (weighted_mul _ _ _ _ _).trans (congrArg _ (weighted_sum _ _ _ _ _))

private theorem firstMoment_treatment (G : Graph (Fin n)) (hG : Acyclic G)
    (T : Fin n) (t : Fin 2) :
    atTreatment G T t (scoreAt T T) = if t = 0 then 0 else 1 := by
  rw [atTreatment_congr G T t _ (fun _ => if t = 0 then 0 else 1)]
  · exact atTreatment_const G hG T t _
  · intro z hz
    simp [rootScore, hz]

private theorem firstMoment_zero (G : Graph (Fin n)) (hG : Acyclic G) (T : Fin n)
    (i : Fin n) : atTreatment G T 0 (scoreAt T i) = 0 := by
  obtain ⟨rank, hr⟩ := (show Acyclic G from hG)
  have hG : Acyclic G := ⟨rank, hr⟩
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases he : i = T
    · subst i
      simp [firstMoment_treatment G hG]
    · rw [firstMoment_rec G T 0 rank hr i he]
      have hz : ∑ j ∈ G i, atTreatment G T 0 (scoreAt T j) = 0 :=
        sum_eq_zero fun j hj => ih j (hr i j hj)
      rw [hz, mul_zero]

private theorem firstMoment_nonneg (G : Graph (Fin n)) (hG : Acyclic G) (T : Fin n)
    (i : Fin n) : 0 ≤ atTreatment G T 1 (scoreAt T i) := by
  obtain ⟨rank, hr⟩ := (show Acyclic G from hG)
  have hG : Acyclic G := ⟨rank, hr⟩
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases he : i = T
    · subst i
      rw [firstMoment_treatment G hG]
      norm_num
    · rw [firstMoment_rec G T 1 rank hr i he]
      exact mul_nonneg (gain_pos n).le (sum_nonneg fun j hj => ih j (hr i j hj))

private theorem firstMoment_pos (G : Graph (Fin n)) (hG : Acyclic G) (T : Fin n)
    (i : Fin n) (hpath : Reaches G T i) :
    0 < atTreatment G T 1 (scoreAt T i) := by
  obtain ⟨rank, hr⟩ := (show Acyclic G from hG)
  have hG : Acyclic G := ⟨rank, hr⟩
  induction hpath with
  | refl => simp [firstMoment_treatment G hG]
  | @tail j i _ hji ih =>
    by_cases he : i = T
    · subst i
      simp [firstMoment_treatment G hG]
    · rw [firstMoment_rec G T 1 rank hr i he]
      exact mul_pos (gain_pos n) (ih.trans_le (single_le_sum
        (fun k _ => firstMoment_nonneg G hG T k) hji))

end

section

variable {n : ℕ} (G : Graph (Fin n)) (T : Fin n)

private noncomputable abbrev secondMoment (i j : Fin n) : ℝ :=
  atTreatment G T 0 fun z => scoreAt T i z * scoreAt T j z

private theorem secondMoment_symm (i j : Fin n) :
    secondMoment G T i j = secondMoment G T j i := by
  simp only [secondMoment, mul_comm]

private theorem secondMoment_treatment (i : Fin n) :
    secondMoment G T i T = 0 := by
  have h := atTreatment_congr G T 0
    (fun z => scoreAt T i z * scoreAt T T z) (fun _ => 0) (by
      intro z hz
      simp [rootScore, hz])
  unfold secondMoment
  rw [h]
  simp [atTreatment, weighted]

private theorem secondMoment_diag (hG : Acyclic G) (i : Fin n) (hi : i ≠ T) :
    secondMoment G T i i = 1 := by
  have h := atTreatment_congr G T 0
    (fun z => scoreAt T i z * scoreAt T i z) (fun _ => 1) (by
      intro z _
      simp [rootScore, hi, bitSign_sq])
  unfold secondMoment
  rw [h]
  exact atTreatment_const G hG T 0 1

private theorem secondMoment_rec
    (rank : Fin n → ℕ) (hr : ∀ i, ∀ j ∈ G i, rank j < rank i)
    (i j : Fin n) (hij : rank i < rank j) (hj : j ≠ T) :
    secondMoment G T i j = gain n * ∑ k ∈ G j, secondMoment G T i k := by
  have hw : ∀ k, rank j ≤ rank k → ∀ z v,
      scoreAt T i (Function.update z k v) = scoreAt T i z := by
    intro k hk z v
    have hne : i ≠ k := fun h => by subst k; omega
    exact congrArg (rootScore T i) (Function.update_of_ne hne _ _)
  have h := weighted_local (signalModel G T) (fun _ => (0 : Fin 2)) rank hr j
    (scoreAt T i) (rootScore T j) hw (univ \ {T}) (by simp [hj])
  simp only [score_average _ _ _ hj] at h
  change atTreatment G T 0 (fun z => scoreAt T i z * scoreAt T j z) = _
  have h' : atTreatment G T 0 (fun z => scoreAt T i z * scoreAt T j z) =
      atTreatment G T 0 (fun z => scoreAt T i z * signal G T j z) := h
  rw [h']
  have he (z : Fin n → Fin 2) : scoreAt T i z * signal G T j z =
      gain n * ∑ k ∈ G j, scoreAt T i z * scoreAt T k z := by
    rw [signal, ← mul_sum]
    ring
  simp only [he, atTreatment, weighted_mul, weighted_sum]

private theorem secondMoment_nonneg (hG : Acyclic G) (i j : Fin n) :
    0 ≤ secondMoment G T i j := by
  obtain ⟨rank, hinj, hr⟩ := rank_refine G hG
  suffices H : ∀ p : Fin n × Fin n, 0 ≤ secondMoment G T p.1 p.2 by exact H (i, j)
  let r (p : Fin n × Fin n) := rank p.1 + rank p.2
  intro p
  induction p using (measure r).wf.induction with
  | h p ih =>
    rcases p with ⟨i, j⟩
    simp only at ih ⊢
    by_cases hi : i = T
    · subst i
      rw [secondMoment_symm, secondMoment_treatment]
    by_cases hj : j = T
    · subst j
      rw [secondMoment_treatment]
    rcases lt_trichotomy (rank i) (rank j) with hlt | he | hgt
    · rw [secondMoment_rec G T rank hr i j hlt hj]
      apply mul_nonneg (gain_pos n).le
      exact sum_nonneg fun k hk => ih (i, k) (by
        have h := hr j k hk
        show r (i, k) < r (i, j)
        simp only [r]
        omega)
    · obtain rfl := hinj he
      rw [secondMoment_diag G T hG i hi]
      norm_num
    · rw [secondMoment_symm, secondMoment_rec G T rank hr j i hgt hi]
      apply mul_nonneg (gain_pos n).le
      exact sum_nonneg fun k hk => ih (j, k) (by
        have h := hr i k hk
        show r (j, k) < r (i, j)
        simp only [r]
        omega)

private theorem secondMoment_pos (hG : Acyclic G) (q i j : Fin n)
    (hi : i ≠ T) (hj : j ≠ T)
    (hqi : Reaches (isolate G T) q i) (hqj : Reaches (isolate G T) q j) :
    0 < secondMoment G T i j := by
  obtain ⟨rank, hinj, hr⟩ := rank_refine G hG
  let r (p : Fin n × Fin n) := rank p.1 + rank p.2
  suffices H : ∀ p : Fin n × Fin n, p.1 ≠ T → p.2 ≠ T →
      Reaches (isolate G T) q p.1 → Reaches (isolate G T) q p.2 →
      0 < secondMoment G T p.1 p.2 by exact H (i, j) hi hj hqi hqj
  intro p
  induction p using (measure r).wf.induction with
  | h p ih =>
    rcases p with ⟨i, j⟩
    intro hi hj hqi hqj
    have hstep (a b : Fin n) (ha : a ≠ T) (hb : b ≠ T)
        (hqa : Reaches (isolate G T) q a) (hqb : Reaches (isolate G T) q b)
        (hlt : rank a < rank b)
        (hrec : ∀ k ∈ G b, k ≠ T → Reaches (isolate G T) q k →
          0 < secondMoment G T a k) : 0 < secondMoment G T a b := by
      have hbq : b ≠ q := by
        intro he
        subst b
        have hh := rank_le_reaches (G := G) hr
          (reaches_sub (isolate_sub G T) hqa)
        omega
      obtain ⟨k, hqk, hk⟩ := parent_on_path hqb hbq
      have hk' : k ∈ G b \ {T} := by simpa only [isolate, if_neg hb] using hk
      rw [secondMoment_rec G T rank hr a b hlt hb]
      have hpos := hrec k (mem_sdiff.mp hk').1 (by simpa using (mem_sdiff.mp hk').2) hqk
      exact mul_pos (gain_pos n) (hpos.trans_le (single_le_sum
        (fun x _ => secondMoment_nonneg G T hG a x) (mem_sdiff.mp hk').1))
    rcases lt_trichotomy (rank i) (rank j) with hlt | he | hgt
    · apply hstep i j hi hj hqi hqj hlt
      intro k hk hkn hqk
      refine ih (i, k) ?_ hi hkn hqi hqk
      have hh := hr j k hk
      show r (i, k) < r (i, j)
      simp only [r]
      omega
    · obtain rfl := hinj he
      rw [secondMoment_diag G T hG i hi]
      norm_num
    · rw [secondMoment_symm]
      apply hstep j i hj hi hqj hqi hgt
      intro k hk hkn hqk
      refine ih (j, k) ?_ hj hkn hqj hqk
      have hh := hr i k hk
      show r (j, k) < r (i, j)
      simp only [r]
      omega

end

section

variable {n : ℕ} (G : Graph (Fin n)) (T : Fin n)

private noncomputable abbrev doAt (t : Fin 2) (z : Fin n → Fin 2) : ℝ :=
  (signalModel G T).doJoint {T} (fun _ => t) z

private theorem mass_of_sign (v w : Fin 2) :
    (if v = w then (1 : ℝ) else 0) =
      (1 + bitSign v * bitSign w) / 2 := by
  have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h v with rfl | rfl <;> rcases h w with rfl | rfl <;> norm_num [bitSign]

private theorem read_do_marg (t : Fin 2) (S : Finset (Fin n)) (z : Fin n → Fin 2) :
    marg (doAt G T t) S z =
      atTreatment G T t (fun w => if ∀ i ∈ S, w i = z i then 1 else 0) := by
  rw [atTreatment, weighted_do]
  unfold marg
  rw [sum_filter]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

private theorem mass_add (t : Fin 2) (f g : (Fin n → Fin 2) → ℝ) :
    atTreatment G T t (fun z => f z + g z) =
      atTreatment G T t f + atTreatment G T t g :=
  weighted_add _ _ _ _ _

private theorem mass_mul (t : Fin 2) (c : ℝ) (f : (Fin n → Fin 2) → ℝ) :
    atTreatment G T t (fun z => c * f z) = c * atTreatment G T t f :=
  weighted_mul _ _ _ _ _

private theorem do_single (hG : Acyclic G) (t : Fin 2) (i : Fin n) (hi : i ≠ T)
    (z : Fin n → Fin 2) :
    marg (doAt G T t) {i} z =
      (1 + bitSign (z i) * atTreatment G T t (scoreAt T i)) / 2 := by
  rw [read_do_marg]
  have he (w : Fin n → Fin 2) :
      (if ∀ j ∈ ({i} : Finset (Fin n)), w j = z j then (1 : ℝ) else 0) =
        (1 / 2) * (1 + bitSign (z i) * scoreAt T i w) := by
    simp only [mem_singleton, forall_eq, mass_of_sign, rootScore, ite_eq_right hi]
    ring
  simp only [he, mass_mul, mass_add, atTreatment_const G hG]
  ring

private theorem do_pair (hG : Acyclic G) (i j : Fin n) (hi : i ≠ T) (hj : j ≠ T)
    (z : Fin n → Fin 2) :
    marg (doAt G T 0) {i, j} z =
      (1 + bitSign (z i) * bitSign (z j) * secondMoment G T i j) / 4 := by
  rw [read_do_marg]
  have he (w : Fin n → Fin 2) :
      (if ∀ k ∈ ({i, j} : Finset (Fin n)), w k = z k then (1 : ℝ) else 0) =
        (1 / 4) * (1 + bitSign (z i) * scoreAt T i w +
          bitSign (z j) * scoreAt T j w +
          (bitSign (z i) * bitSign (z j)) * (scoreAt T i w * scoreAt T j w)) := by
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
    calc
      (if w i = z i ∧ w j = z j then (1 : ℝ) else 0) =
          (if w i = z i then (1 : ℝ) else 0) * (if w j = z j then (1 : ℝ) else 0) := by
        by_cases p : w i = z i <;> by_cases q : w j = z j <;> simp [p, q]
      _ = _ := by
        simp only [mass_of_sign, rootScore, ite_eq_right hi, ite_eq_right hj]
        ring
  simp only [he, mass_mul, mass_add, atTreatment_const G hG, firstMoment_zero G hG,
    mul_zero, add_zero, secondMoment]
  ring

private theorem joint_do_at (hroot : G T = ∅) (z : Fin n → Fin 2) :
    (signalModel G T).joint z = (1 / 2) * doAt G T (z T) z := by
  simp only [Model.joint, doAt, Model.doJoint, mem_singleton, forall_eq, ite_true]
  have hm : T ∈ (univ : Finset (Fin n)) := mem_univ T
  have hp := mul_prod_erase (s := univ) (fun i => (signalModel G T).cpt i z (z i)) hm
  rw [← hp, erase_eq]
  simp [signalModel, signal, hroot]

private theorem joint_marg_t (hroot : G T = ∅) (S : Finset (Fin n)) (z : Fin n → Fin 2) :
    marg (signalModel G T).joint (insert T S) z =
      (1 / 2) * marg (doAt G T (z T)) S z := by
  unfold marg
  rw [mul_sum]
  simp only [sum_filter, mem_insert, forall_eq_or_imp]
  refine sum_congr rfl fun w _ => ?_
  by_cases hs : ∀ i ∈ S, w i = z i
  · by_cases ht : w T = z T
    · simp [ht, joint_do_at G T hroot w]
    · simp [ht, doAt, Model.doJoint]
  · simp [hs]

private theorem joint_marg_mix (hroot : G T = ∅) (S : Finset (Fin n)) (z : Fin n → Fin 2) :
    marg (signalModel G T).joint S z =
      (marg (doAt G T 0) S z + marg (doAt G T 1) S z) / 2 := by
  unfold marg
  rw [← sum_add_distrib, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [joint_do_at G T hroot]
  have h : w T = 0 ∨ w T = 1 := by
    have hb : ∀ v : Fin 2, v = 0 ∨ v = 1 := by decide
    exact hb (w T)
  rcases h with h | h
  · simp [h, doAt, Model.doJoint]
    ring
  · simp [h, doAt, Model.doJoint]
    ring

private theorem obs_cond_signed (hG : Acyclic G) (hroot : G T = ∅)
    (i j : Fin n) (hi : i ≠ T) (hj : j ≠ T) (z : Fin n → Fin 2)
    (hz : z T = 0) :
    cond (signalModel G T).joint {i} {T, j} z =
      (1 + bitSign (z i) * bitSign (z j) * secondMoment G T i j) / 2 := by
  rw [cond, singleton_union, insert_comm i T, joint_marg_t G T hroot,
    joint_marg_t G T hroot, hz, do_pair G T hG i j hi hj,
    do_single G T hG 0 j hj, firstMoment_zero G hG]
  ring

private theorem obs_marg_signed (hG : Acyclic G) (hroot : G T = ∅)
    (i : Fin n) (hi : i ≠ T) (z : Fin n → Fin 2) :
    cond (signalModel G T).joint {i} ∅ z =
      (1 + bitSign (z i) * atTreatment G T 1 (scoreAt T i) / 2) / 2 := by
  rw [cond, union_empty, joint_marg_mix G T hroot {i}, joint_marg_mix G T hroot ∅,
    do_single G T hG 0 i hi, do_single G T hG 1 i hi, firstMoment_zero G hG]
  simp only [doAt, marg_empty, Model.sum_doJoint _ hG]
  ring

end

private theorem not_valid_of_root_signals
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r) (hroot : G (r 0) = ∅)
    (hTB : Reaches G (r 0) (r 3))
    (hAB : ∃ q, Reaches (isolate G (r 0)) q (r 2) ∧ Reaches (isolate G (r 0)) q (r 3))
    (hAY : ∃ q, Reaches (isolate G (r 0)) q (r 2) ∧ Reaches (isolate G (r 0)) q (r 1)) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  intro hv
  let T := r 0
  let A := r 2
  let B := r 3
  let Y := r 1
  let x : Fin n → Fin 2 := fun _ => 0
  let M := signalModel G T
  let c := secondMoment G T A B
  let d := secondMoment G T Y A
  let m := atTreatment G T 1 (scoreAt T B)
  have hAT : A ≠ T := hr.ne (by decide)
  have hBT : B ≠ T := hr.ne (by decide)
  have hYT : Y ≠ T := hr.ne (by decide)
  have hYA : Y ≠ A := hr.ne (by decide)
  have hYB : Y ≠ B := hr.ne (by decide)
  have hAB' : A ≠ B := hr.ne (by decide)
  have hc : 0 < c := by
    obtain ⟨q, ha, hb⟩ := hAB
    exact secondMoment_pos G T hG q A B hAT hBT ha hb
  have hd : 0 < d := by
    obtain ⟨q, ha, hy⟩ := hAY
    exact secondMoment_pos G T hG q Y A hYT hAT hy ha
  have hm : 0 < m := firstMoment_pos G hG T B hTB
  have heff : M.effect T Y x = 1 / 2 := by
    change marg (doAt G T 0) {Y} x = _
    rw [do_single G T hG 0 Y hYT, firstMoment_zero G hG]
    ring
  have hshape : (F.map r).eval M.joint x = 1 / 2 - c * d * m / 4 := by
    have hsets : (F.map r).summed = {A, B} := by simp [F, Term.map, A, B]
    have hfac : (F.map r).factors =
        [(A, {T, B}), (B, ∅), (Y, {T, A})] := by simp [F, Term.map, T, Y, A, B]
    change (∑ z ∈ off (F.map r).summed x,
      ((F.map r).factors.map (fun f => cond M.joint {f.1} f.2 z)).prod) = _
    simp only [hsets, hfac, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [sum_off_insert (S := {B}) (by simpa using hAB'),
      show off {B} x = off (insert B ∅) x by simp,
      sum_off_insert (S := ∅) (notMem_empty B), off_empty, sum_singleton]
    have hz (a b : Fin 2) : (Function.update (Function.update x B b) A a) T = 0 := by
      simp [Function.update_of_ne hAT.symm, Function.update_of_ne hBT.symm, x]
    simp only [M, obs_cond_signed G T hG hroot A B hAT hBT _ (hz _ _),
      obs_cond_signed G T hG hroot Y A hYT hAT _ (hz _ _),
      obs_marg_signed G T hG hroot B hBT]
    simp only [Function.update_self, Function.update_of_ne hYA,
      Function.update_of_ne hYB, Function.update_of_ne hAB'.symm, x]
    simp only [Fin.sum_univ_two]
    norm_num [bitSign]
    dsimp only [c, d, m]
    ring
  have he := hv (fun _ => 2) M x
  change (F.map r).eval M.joint x = M.effect T Y x at he
  rw [heff, hshape] at he
  have hpos := mul_pos (mul_pos hc hd) hm
  linarith

private theorem no_out_reaches {n : ℕ} {K : Graph (Fin n)} {t i : Fin n}
    (hout : ∀ j, t ∉ K j) (h : Reaches K t i) : i = t := by
  rcases h.cases_head with h | ⟨j, hj, _⟩
  · exact h.symm
  · exact (hout j hj).elim

private theorem bar_reaches_from {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {T i : Fin n} (h : Reaches G T i) : Reaches (bar G {T}) T i := by
  obtain ⟨rank, hr⟩ := hG
  induction h with
  | refl => exact .refl
  | @tail j i hTj hji ih =>
    have hstrict := hr i j hji
    have hweak := rank_le_reaches hr hTj
    have hne : i ≠ T := fun he => by
      rw [he] at hstrict
      omega
    exact ih.tail (by simpa [bar, hne] using hji)

private theorem under_reaches_isolate_bar {n : ℕ} {G : Graph (Fin n)}
    {T q i : Fin n} (hi : i ≠ T) (h : Reaches (under G {T}) q i) :
    Reaches (isolate (bar G {T}) T) q i := by
  induction h with
  | refl => exact .refl
  | @tail j i _ hji ih =>
    have hj := (mem_sdiff.mp hji).2
    have hj' : j ≠ T := by simpa using hj
    exact (ih hj').tail (by simpa [isolate, hi, bar, under] using hji)


section

variable {n : ℕ} (G : Graph (Fin n)) (T : Fin n)

/-- A change in T's table selects the treatment-zero population while
leaving the truncated law unchanged. -/
private noncomputable def selecting (e : ℝ) (he : |e| ≤ 1) :
    Model G (fun _ => Fin 2) where
  cpt i z v := if i = T then (1 - e * bitSign v * signal G T T z) / 2
    else (signalModel G T).cpt i z v
  local_ i z z' h := by
    by_cases hi : i = T
    · subst i
      have hS : signal G T T z = signal G T T z' := by
        unfold signal
        congr 1
        exact sum_congr rfl fun j hj => congrArg (rootScore T j) (h j hj)
      simp [hS]
    · simpa only [ite_eq_right hi] using (signalModel G T).local_ i z z' h
  pos i z v := by
    by_cases hi : i = T
    · subst i
      have habs : |e * bitSign v * signal G T T z| < 1 := by
        rw [abs_mul, abs_mul, show |bitSign v| = 1 by unfold bitSign; split_ifs <;> norm_num,
          mul_one]
        exact (mul_le_mul_of_nonneg_right he (abs_nonneg _)).trans_lt (by
          rw [one_mul]
          exact signal_abs_lt G T T z)
      simp only [ite_true]
      linarith [(abs_lt.mp habs).2]
    · simpa only [ite_eq_right hi] using (signalModel G T).pos i z v
  norm i z := by
    by_cases hi : i = T
    · subst i
      rw [Fin.sum_univ_two]
      norm_num [bitSign]
      ring
    · simpa only [ite_eq_right hi] using (signalModel G T).norm i z

private theorem selecting_do (e : ℝ) (he : |e| ≤ 1) (z w : Fin n → Fin 2) :
    (selecting G T e he).doJoint {T} z w = (signalModel G T).doJoint {T} z w := by
  unfold Model.doJoint
  split_ifs with hw
  · apply prod_congr rfl
    intro i hi
    have hne : i ≠ T := by simpa using (mem_sdiff.mp hi).2
    simp only [selecting, ite_eq_right hne]
  · rfl

private def flipBit (v : Fin 2) : Fin 2 := if v = 0 then 1 else 0

private theorem flipBit_flipBit (v : Fin 2) : flipBit (flipBit v) = v := by decide +revert

private theorem flipBit_sign (v : Fin 2) : bitSign (flipBit v) = -bitSign v := by
  have hh : ∀ w : Fin 2, w = 0 ∨ w = 1 := by decide
  rcases hh v with rfl | rfl <;> norm_num [flipBit, bitSign]

private def flipAt (z : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i = T then z i else flipBit (z i)

private theorem flip_involutive : Function.Involutive (flipAt T) := by
  intro z
  funext i
  by_cases hi : i = T <;> simp [flipAt, hi, flipBit_flipBit]

private def flipEquiv (T : Fin n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
  ⟨flipAt T, flipAt T, flip_involutive T, flip_involutive T⟩

private theorem flip_score (z : Fin n → Fin 2) (hz : z T = 0) (i : Fin n) :
    scoreAt T i (flipAt T z) = -scoreAt T i z := by
  by_cases hi : i = T
  · subst i
    simp [rootScore, flipAt, hz]
  · simp [rootScore, flipAt, hi, flipBit_sign]

private theorem flip_signal (z : Fin n → Fin 2) (hz : z T = 0) (i : Fin n) :
    signal G T i (flipAt T z) = -signal G T i z := by
  simp only [signal]
  change gain n * ∑ j ∈ G i, scoreAt T j (flipAt T z) =
    -(gain n * ∑ j ∈ G i, scoreAt T j z)
  simp only [flip_score T z hz, sum_neg_distrib, mul_neg]

private theorem flip_do (z : Fin n → Fin 2) :
    doAt G T 0 (flipAt T z) = doAt G T 0 z := by
  by_cases hz : z T = 0
  · simp only [doAt, Model.doJoint, mem_singleton, forall_eq, flipAt, ite_true, hz]
    apply prod_congr rfl
    intro i hi
    have hne : i ≠ T := by simpa using (mem_sdiff.mp hi).2
    change (1 + bitSign (flipAt T z i) * signal G T i (flipAt T z)) / 2 =
      (1 + bitSign (z i) * signal G T i z) / 2
    rw [flip_signal G T z hz]
    simp [flipAt, hne, flipBit_sign]
  · simp [doAt, Model.doJoint, flipAt, hz]

private theorem odd_mass_zero (f : (Fin n → Fin 2) → ℝ)
    (hf : ∀ z, z T = 0 → f (flipAt T z) = - f z) :
    atTreatment G T 0 f = 0 := by
  rw [atTreatment, weighted_do]
  have h := Equiv.sum_comp (flipEquiv T) (fun z => f z * doAt G T 0 z)
  change (∑ z, f (flipAt T z) * doAt G T 0 (flipAt T z)) = _ at h
  simp only [flip_do] at h
  have he (z : Fin n → Fin 2) :
      f (flipAt T z) * doAt G T 0 z = -(f z * doAt G T 0 z) := by
    by_cases hz : z T = 0
    · rw [hf z hz, neg_mul]
    · simp [doAt, Model.doJoint, hz]
  simp only [he, sum_neg_distrib] at h
  linarith

private noncomputable abbrev selectMoment (i : Fin n) : ℝ :=
  atTreatment G T 0 (fun z => scoreAt T i z * signal G T T z)

private theorem selectMoment_sum (i : Fin n) : selectMoment G T i =
    gain n * ∑ j ∈ G T, secondMoment G T i j := by
  unfold selectMoment
  have h (z : Fin n → Fin 2) :
      scoreAt T i z * signal G T T z =
        gain n * ∑ j ∈ G T, scoreAt T i z * scoreAt T j z := by
    rw [signal, ← mul_sum]
    ring
  simp only [h, mass_mul, weighted_sum, atTreatment, secondMoment]

private theorem selectMoment_pos (hG : Acyclic G) (i j q : Fin n)
    (hi : i ≠ T) (hj : j ∈ G T) (hqi : Reaches (isolate G T) q i)
    (hqj : Reaches (isolate G T) q j) :
    0 < selectMoment G T i := by
  obtain ⟨rank, hrank⟩ := hG
  have hne : j ≠ T := fun h => (lt_irrefl _ (hrank T j hj |>.trans_le (by rw [h])) )
  rw [selectMoment_sum]
  exact mul_pos (gain_pos n) ((secondMoment_pos G T ⟨rank, hrank⟩ q i j hi hne hqi hqj).trans_le
    (single_le_sum (fun k _ => secondMoment_nonneg G T ⟨rank, hrank⟩ i k) hj))

end

section

variable {n : ℕ} (G : Graph (Fin n)) (T : Fin n)

private theorem secondMoment_zero (hG : Acyclic G) (i j : Fin n)
    (hnot : ∀ q, Reaches (isolate G T) q i → Reaches (isolate G T) q j → False) :
    secondMoment G T i j = 0 := by
  obtain ⟨rank, hinj, hr⟩ := rank_refine G hG
  let r (p : Fin n × Fin n) := rank p.1 + rank p.2
  suffices H : ∀ p : Fin n × Fin n,
      (∀ q, Reaches (isolate G T) q p.1 → Reaches (isolate G T) q p.2 → False) →
        secondMoment G T p.1 p.2 = 0 by exact H (i, j) hnot
  intro p
  induction p using (measure r).wf.induction with
  | h p ih =>
    rcases p with ⟨i,j⟩
    intro hnot
    by_cases hi : i = T
    · subst i
      rw [secondMoment_symm, secondMoment_treatment]
    by_cases hj : j = T
    · subst j
      rw [secondMoment_treatment]
    have hstep {a b : Fin n} (hb : b ≠ T)
        (h : ∀ q, Reaches (isolate G T) q a → Reaches (isolate G T) q b → False)
        (hlt : rank a < rank b)
        (hrec : ∀ k ∈ G b,
          (∀ q, Reaches (isolate G T) q a → Reaches (isolate G T) q k → False) →
          secondMoment G T a k = 0) : secondMoment G T a b = 0 := by
      rw [secondMoment_rec G T rank hr a b hlt hb]
      have he : ∑ k ∈ G b, secondMoment G T a k = 0 := by
        apply sum_eq_zero
        intro k hk
        by_cases ht : k = T
        · subst k
          exact secondMoment_treatment G T a
        · exact hrec k hk (fun q hqa hqk => h q hqa
            (hqk.tail (by simp [isolate, hb, ht, hk])))
      rw [he, mul_zero]
    rcases lt_trichotomy (rank i) (rank j) with hlt | he | hgt
    · apply hstep hj hnot hlt
      intro k hk
      apply ih (i, k)
      have h := hr j k hk
      show r (i, k) < r (i, j)
      simp only [r]
      omega
    · obtain rfl := hinj he
      exact (hnot i .refl .refl).elim
    · rw [secondMoment_symm]
      apply hstep hi (fun q hqj hqi => hnot q hqi hqj) hgt
      intro k hk
      apply ih (j, k)
      have h := hr i k hk
      show r (j, k) < r (i, j)
      simp only [r]
      omega

private theorem selectMoment_zero (hG : Acyclic G) (i : Fin n)
    (h : ∀ j ∈ G T, ∀ q, Reaches (isolate G T) q i → Reaches (isolate G T) q j → False) :
    selectMoment G T i = 0 := by
  rw [selectMoment_sum]
  have he : ∑ j ∈ G T, secondMoment G T i j = 0 :=
    sum_eq_zero fun j hj => secondMoment_zero G T hG i j (h j hj)
  rw [he, mul_zero]

private theorem selectedMarg (e : ℝ) (he : |e| ≤ 1)
    (S : Finset (Fin n)) (z : Fin n → Fin 2) (hz : z T = 0) :
    marg (selecting G T e he).joint (insert T S) z =
      (1 / 2) * atTreatment G T 0
        (fun w => if ∀ j ∈ S, w j = z j then 1 + e * signal G T T w else 0) := by
  rw [atTreatment, weighted_do]
  unfold marg
  rw [sum_filter, mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [mem_insert, forall_eq_or_imp, hz]
  by_cases hs : ∀ j ∈ S, w j = z j <;> by_cases ht : w T = 0
  · have hp := mul_prod_erase (s := univ) (fun i => (selecting G T e he).cpt i w (w i))
      (mem_univ T)
    simp only [hs, ht, true_and, ite_true, Model.joint]
    rw [← hp, erase_eq]
    have hprod : ∏ i ∈ univ \ {T}, (selecting G T e he).cpt i w (w i) =
        doAt G T 0 w := by
      rw [doAt, ← selecting_do G T e he (fun _ => 0) w]
      simp [Model.doJoint, ht]
    rw [hprod]
    simp [selecting, ht, bitSign]
    ring
  · simp [hs, ht, Model.doJoint]
  · simp [hs]
  · simp [hs]

private theorem selectedOdds
    (hG : Acyclic G) (e : ℝ) (i : Fin n) (hi : i ≠ T) (z : Fin n → Fin 2) :
    atTreatment G T 0
        (fun w => if w i = z i then 1 + e * signal G T T w else 0) =
      (1 + bitSign (z i) * (e * selectMoment G T i)) / 2 := by
  have h (w : Fin n → Fin 2) :
      (if w i = z i then 1 + e * signal G T T w else 0) =
        (1 / 2) * (1 + e * signal G T T w + bitSign (z i) * scoreAt T i w +
          (e * bitSign (z i)) * (scoreAt T i w * signal G T T w)) := by
    have hf :
        (if w i = z i then (1 : ℝ) else 0) * (1 + e * signal G T T w) =
          (if w i = z i then 1 + e * signal G T T w else 0) := by
      split_ifs <;> simp
    rw [← hf, mass_of_sign]
    simp only [rootScore, ite_eq_right hi]
    ring
  have hz : atTreatment G T 0 (signal G T T) = 0 :=
    odd_mass_zero G T _ (fun w hw => flip_signal G T w hw T)
  simp only [h, mass_add, mass_mul, atTreatment_const G hG, firstMoment_zero G hG,
    hz, mul_zero, add_zero, selectMoment]
  ring

private theorem selectedPair
    (hG : Acyclic G) (e : ℝ) (i j : Fin n) (hi : i ≠ T) (hj : j ≠ T)
    (z : Fin n → Fin 2) :
    atTreatment G T 0
        (fun w => if w i = z i ∧ w j = z j then 1 + e * signal G T T w else 0) =
      (1 + bitSign (z i) * (e * selectMoment G T i) +
        bitSign (z j) * (e * selectMoment G T j) +
        bitSign (z i) * bitSign (z j) * secondMoment G T i j) / 4 := by
  have h (w : Fin n → Fin 2) :
      (if w i = z i ∧ w j = z j then 1 + e * signal G T T w else 0) =
        (1 / 4) * (1 + e * signal G T T w + bitSign (z i) * scoreAt T i w +
          bitSign (z j) * scoreAt T j w +
          (e * bitSign (z i)) * (scoreAt T i w * signal G T T w) +
          (e * bitSign (z j)) * (scoreAt T j w * signal G T T w) +
          (bitSign (z i) * bitSign (z j)) * (scoreAt T i w * scoreAt T j w) +
          (e * bitSign (z i) * bitSign (z j)) * (scoreAt T i w * scoreAt T j w * signal G T T w)) := by
    have hf :
        (if w i = z i then (1 : ℝ) else 0) * (if w j = z j then (1 : ℝ) else 0) *
          (1 + e * signal G T T w) =
          (if w i = z i ∧ w j = z j then 1 + e * signal G T T w else 0) := by
      by_cases p : w i = z i <;> by_cases q : w j = z j <;> simp [p, q]
    rw [← hf, mass_of_sign, mass_of_sign]
    simp only [rootScore, ite_eq_right hi, ite_eq_right hj]
    ring
  have hz : atTreatment G T 0 (signal G T T) = 0 :=
    odd_mass_zero G T _ (fun w hw => flip_signal G T w hw T)
  have ho : atTreatment G T 0 (fun w => scoreAt T i w * scoreAt T j w * signal G T T w) = 0 := by
    apply odd_mass_zero G T
    intro w hw
    simp only [flip_signal G T w hw, flip_score T w hw, neg_mul, mul_neg, neg_neg]
  simp only [h, mass_add, mass_mul, atTreatment_const G hG, firstMoment_zero G hG, hz, ho,
    mul_zero, add_zero, selectMoment, secondMoment]
  ring

end

section

variable {n : ℕ} (G : Graph (Fin n)) (T : Fin n)

private theorem selectedCond (hG : Acyclic G) (e : ℝ) (he : |e| ≤ 1)
    (i j : Fin n) (hi : i ≠ T) (hj : j ≠ T) (z : Fin n → Fin 2) (hz : z T = 0) :
    cond (selecting G T e he).joint {i} {T, j} z =
      (1 + bitSign (z i) * (e * selectMoment G T i) +
        bitSign (z j) * (e * selectMoment G T j) +
        bitSign (z i) * bitSign (z j) * secondMoment G T i j) /
      (2 * (1 + bitSign (z j) * (e * selectMoment G T j))) := by
  rw [cond, singleton_union, insert_comm i T,
    selectedMarg G T e he _ z hz, selectedMarg G T e he _ z hz]
  simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  rw [selectedPair G T hG e i j hi hj, selectedOdds G T hG e j hj]
  by_cases hh : 1 + bitSign (z j) * (e * selectMoment G T j) = 0
  · simp [hh]
  · field_simp [hh] <;> ring

private theorem selection_den (hG : Acyclic G) (e : ℝ) (he : |e| ≤ 1)
    (j : Fin n) (hj : j ≠ T) (v : Fin 2) :
    1 + bitSign v * (e * selectMoment G T j) ≠ 0 := by
  let z : Fin n → Fin 2 := Function.update (fun _ => 0) j v
  have hz : z T = 0 := Function.update_of_ne hj.symm _ _
  have hjz : z j = v := Function.update_self _ _ _
  let M := selecting G T e he
  have hp (w : Fin n → Fin 2) : 0 < M.joint w :=
    prod_pos fun i _ => M.pos i w (w i)
  have hs : 0 < marg M.joint {T, j} z := marg_pos (fun w => (hp w).le) _ (hp z)
  dsimp only [M] at hs
  rw [selectedMarg G T e he _ z hz] at hs
  simp only [mem_singleton, forall_eq] at hs
  rw [selectedOdds G T hG e j hj, hjz] at hs
  intro h
  rw [h] at hs
  norm_num at hs

private theorem selectedUncond (hG : Acyclic G) (e : ℝ) (he : |e| ≤ 1)
    (hout : ∀ i, T ∉ G i) (j : Fin n) (hj : j ≠ T) (z : Fin n → Fin 2) :
    cond (selecting G T e he).joint {j} ∅ z = 1 / 2 := by
  let M := selecting G T e he
  let x : Fin n → Fin 2 := fun _ => 0
  let f (w : Fin n → Fin 2) : ℝ := if w j = z j then 1 else 0
  have htot : marg M.joint ∅ z = 1 := by
    rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hG]
  rw [cond, union_empty]
  change marg M.joint {j} z / marg M.joint ∅ z = _
  rw [htot, div_one]
  have hleft : marg M.joint {j} z = weighted M x univ f := by
    simp [marg, sum_filter, weighted, off, Model.joint, f]
  have hr : (fun w => ∑ u, f (Function.update w T u) * M.cpt T w u) = f := by
    funext w
    simp only [f, Function.update_of_ne hj]
    rw [← mul_sum, M.norm, mul_one]
  rw [hleft, weighted_eliminate M x (mem_univ T) (fun i _ => hout i), hr, erase_eq]
  have hsame : weighted M x (univ \ {T}) f = atTreatment G T 0 f := by
    unfold atTreatment weighted
    refine sum_congr rfl fun w _ => ?_
    apply congrArg (fun q : ℝ => f w * q)
    refine prod_congr rfl fun i hi => ?_
    have hn : i ≠ T := by simpa using (mem_sdiff.mp hi).2
    simp [M, selecting, hn]
  have hmarg : marg (doAt G T 0) {j} z = atTreatment G T 0 f := by
    simpa [f] using read_do_marg G T 0 {j} z
  rw [hsame, ← hmarg, do_single G T hG 0 j hj, firstMoment_zero G hG]
  ring

private theorem selection_polynomial
    (hG : Acyclic G) (hout : ∀ i, T ∉ G i)
    (r : Fin 4 → Fin n) (hr : Function.Injective r) (htr : T = r 0)
    (hv : ValidAll G (F.map r) T (r 1))
    (e : ℝ) (he : |e| ≤ 1) :
    let a := e * selectMoment G T (r 2)
    let b := e * selectMoment G T (r 3)
    let f := e * selectMoment G T (r 1)
    let c := secondMoment G T (r 2) (r 3)
    let d := secondMoment G T (r 1) (r 2)
    f * (1 - b ^ 2 - a ^ 2 + a * b * c) - b * d * (c - a * b) = 0 := by
  let A := r 2
  let B := r 3
  let Y := r 1
  let x : Fin n → Fin 2 := fun _ => 0
  let M := selecting G T e he
  let a := e * selectMoment G T A
  let b := e * selectMoment G T B
  let c := secondMoment G T A B
  let d := secondMoment G T Y A
  let f := e * selectMoment G T Y
  have hAT : A ≠ T := htr ▸ hr.ne (by decide)
  have hBT : B ≠ T := htr ▸ hr.ne (by decide)
  have hYT : Y ≠ T := htr ▸ hr.ne (by decide)
  have hYA : Y ≠ A := hr.ne (by decide)
  have hYB : Y ≠ B := hr.ne (by decide)
  have hAB : A ≠ B := hr.ne (by decide)
  have heff : M.effect T Y x = 1 / 2 := by
    change marg (M.doJoint {T} x) {Y} x = _
    have hh : M.doJoint {T} x = (signalModel G T).doJoint {T} x := by
      funext w
      exact selecting_do G T e he x w
    rw [hh]
    change marg (doAt G T 0) {Y} x = _
    rw [do_single G T hG 0 Y hYT, firstMoment_zero G hG]
    ring
  have h0a : 1 + -1 * a ≠ 0 := by
    simpa only [bitSign, ite_true, a] using selection_den G T hG e he A hAT 0
  have h1a : 1 + 1 * a ≠ 0 := by
    simpa only [bitSign, show (1 : Fin 2) ≠ 0 by decide, ite_false, a]
      using selection_den G T hG e he A hAT 1
  have h0b : 1 + -1 * b ≠ 0 := by
    simpa only [bitSign, ite_true, b] using selection_den G T hG e he B hBT 0
  have h1b : 1 + 1 * b ≠ 0 := by
    simpa only [bitSign, show (1 : Fin 2) ≠ 0 by decide, ite_false, b]
      using selection_den G T hG e he B hBT 1
  have h0a' : 1 - a ≠ 0 := by convert h0a using 1 <;> ring
  have h1a' : 1 + a ≠ 0 := by simpa only [one_mul] using h1a
  have h0b' : 1 - b ≠ 0 := by convert h0b using 1 <;> ring
  have h1b' : 1 + b ≠ 0 := by simpa only [one_mul] using h1b
  change f * (1 - b ^ 2 - a ^ 2 + a * b * c) - b * d * (c - a * b) = 0
  have hshape : (F.map r).eval M.joint x =
      1 / 2 - (f * (1 - b ^ 2 - a ^ 2 + a * b * c) - b * d * (c - a * b)) /
        (2 * (1 - a) * (1 + a) * (1 - b) * (1 + b)) := by
    have hsets : (F.map r).summed = {A, B} := by simp [F, Term.map, A, B]
    have hfac : (F.map r).factors =
        [(A, {T, B}), (B, ∅), (Y, {T, A})] := by simp [F, Term.map, htr, Y, A, B]
    change (∑ z ∈ off (F.map r).summed x,
      ((F.map r).factors.map (fun f => cond M.joint {f.1} f.2 z)).prod) = _
    simp only [hsets, hfac, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [sum_off_insert (S := {B}) (by simpa using hAB),
      show off {B} x = off (insert B ∅) x by simp,
      sum_off_insert (S := ∅) (notMem_empty B), off_empty, sum_singleton]
    have hz (u v : Fin 2) : (Function.update (Function.update x B v) A u) T = 0 := by
      simp [Function.update_of_ne hAT.symm, Function.update_of_ne hBT.symm, x]
    simp only [M, selectedCond G T hG e he A B hAT hBT _ (hz _ _),
      selectedCond G T hG e he Y A hYT hAT _ (hz _ _),
      selectedUncond G T hG e he hout B hBT]
    simp only [Function.update_self, Function.update_of_ne hYA,
      Function.update_of_ne hYB, Function.update_of_ne hAB.symm, x]
    simp only [Fin.sum_univ_two]
    norm_num [bitSign]
    change
      (1 + -a + -b + c) / (2 * (1 + -b)) * (1 / 2 * ((1 + -f + -a + d) / (2 * (1 + -a)))) +
      (1 + a + -b + -c) / (2 * (1 + -b)) * (1 / 2 * ((1 + -f + a + -d) / (2 * (1 + a)))) +
      ((1 + -a + b + -c) / (2 * (1 + b)) * (1 / 2 * ((1 + -f + -a + d) / (2 * (1 + -a)))) +
      (1 + a + b + c) / (2 * (1 + b)) * (1 / 2 * ((1 + -f + a + -d) / (2 * (1 + a))))) = _
    rw [show 1 + -a = 1 - a by ring, show 1 + -b = 1 - b by ring]
    field_simp [h0a', h1a', h0b', h1b']
    ring
  have hval := hv (fun _ => 2) M x
  change (F.map r).eval M.joint x = M.effect T Y x at hval
  rw [heff, hshape] at hval
  have hzero : (f * (1 - b ^ 2 - a ^ 2 + a * b * c) - b * d * (c - a * b)) /
      (2 * (1 - a) * (1 + a) * (1 - b) * (1 + b)) = 0 := by
    linarith
  exact (div_eq_zero_iff.mp hzero).resolve_right (by
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h0a') h1a') h0b') h1b')

private theorem selection_identity
    (hG : Acyclic G) (hout : ∀ i, T ∉ G i)
    (r : Fin 4 → Fin n) (hr : Function.Injective r) (htr : T = r 0)
    (hv : ValidAll G (F.map r) T (r 1))
    (hY : selectMoment G T (r 1) = 0) (e : ℝ) (he : |e| ≤ 1) :
    (e * selectMoment G T (r 3)) * secondMoment G T (r 1) (r 2) *
      (secondMoment G T (r 2) (r 3) -
        (e * selectMoment G T (r 2)) * (e * selectMoment G T (r 3))) = 0 := by
  have h := selection_polynomial G T hG hout r hr htr hv e he
  dsimp only at h
  rw [hY, mul_zero, zero_mul, zero_sub, neg_eq_zero] at h
  exact h

end

section

variable {n : ℕ}

private theorem common_source_of_not_sep_empty (G : Graph (Fin n)) (i j : Fin n)
    (h : ¬ DSep G {i} {j} ∅) :
    ∃ q, Reaches G q i ∧ Reaches G q j := by
  by_contra hn
  have hf q (hi : Reaches G q i) (hj : Reaches G q j) : False := hn ⟨q, hi, hj⟩
  exact h ⟨sep_dir_empty_of_no_common_source G i j hf,
    sep_dir_empty_of_no_common_source G j i (fun q hj hi => hf q hi hj)⟩

private theorem isolate_under_same (G : Graph (Fin n)) (T : Fin n) :
    isolate (under G {T}) T = isolate G T := by
  funext i
  ext j
  by_cases hi : i = T <;> simp [isolate, under, hi]

private theorem under_into_t (G : Graph (Fin n)) (hG : Acyclic G)
    (T q : Fin n) (h : Reaches G q T) : Reaches (under G {T}) q T :=
  reach_cut_out h (fun _ hP => mem_parent_no_reverse hG hP)

private theorem isolate_to_under (G : Graph (Fin n)) (T : Fin n) :
    (isolate G T).Sub (under G {T}) := by
  intro i j h
  by_cases hi : i = T
  · simp [isolate, hi] at h
  · simpa [isolate, under, hi] using h

private theorem selectMoment_of_source (K : Graph (Fin n)) (hK : Acyclic K)
    (T i q : Fin n) (hi : i ≠ T) (hout : ∀ j, T ∉ K j)
    (hT : Reaches K q T) (hI : Reaches K q i) :
    0 < selectMoment K T i := by
  have hq : q ≠ T := fun he => hi (no_out_reaches hout (he ▸ hI))
  obtain ⟨p, hqp, hp⟩ := parent_on_path hT hq.symm
  have hpne : p ≠ T := fun e => hout T (e ▸ hp)
  have via {v : Fin n} (hv : v ≠ T) (h : Reaches K q v) : Reaches (isolate K T) q v := by
    rcases reaches_isolate_or_through (v := T) h with h | ⟨_, h⟩
    · exact h
    · exact (hv (no_out_reaches hout h)).elim
  exact selectMoment_pos K T hK i p q hi hp (via hi hI) (via hpne hqp)

end

section

variable {n : ℕ} (G : Graph (Fin n)) (T : Fin n)

private theorem selection_linear
    (hG : Acyclic G) (hout : ∀ i, T ∉ G i)
    (r : Fin 4 → Fin n) (hr : Function.Injective r) (htr : T = r 0)
    (hv : ValidAll G (F.map r) T (r 1)) :
    selectMoment G T (r 1) = selectMoment G T (r 3) *
      secondMoment G T (r 1) (r 2) * secondMoment G T (r 2) (r 3) := by
  have h1 := selection_polynomial G T hG hout r hr htr hv 1 (by norm_num)
  have h2 := selection_polynomial G T hG hout r hr htr hv (1/2) (by norm_num)
  dsimp only at h1 h2
  ring_nf at h1 h2 ⊢
  linarith only [h1, h2]

end

section

variable {n : ℕ}

private theorem isolate_of_no_forward {K : Graph (Fin n)} {u v w : Fin n}
    (h : Reaches K u v) (hn : ¬ Reaches K w v) : Reaches (isolate K w) u v := by
  rcases reaches_isolate_or_through (v := w) h with h | ⟨_, h⟩
  · exact h
  · exact (hn h).elim

private theorem acyclic_subgraph {G H : Graph (Fin n)} (hG : Acyclic G)
    (hH : H.Sub G) : Acyclic H := by
  obtain ⟨rk, hrk⟩ := hG
  exact ⟨rk, fun i j hj => hrk i j (hH i hj)⟩

private theorem moment_pos_of_source {H : Graph (Fin n)} (hH : Acyclic H)
    {T X Y q : Fin n} (hout : ∀ i, T ∉ H i) (hx : X ≠ T) (hy : Y ≠ T)
    (hqx : Reaches H q X) (hqy : Reaches H q Y) :
    0 < secondMoment H T X Y :=
  secondMoment_pos H T hH q X Y hx hy
    (isolate_of_no_forward hqx (fun h => hx (no_out_reaches hout h)))
    (isolate_of_no_forward hqy (fun h => hy (no_out_reaches hout h)))

private theorem moment_zero_of_no_source {H : Graph (Fin n)} (hH : Acyclic H)
    (T X Y : Fin n) (hn : ∀ q, Reaches H q X → Reaches H q Y → False) :
    secondMoment H T X Y = 0 :=
  secondMoment_zero H T hH X Y (fun q hx hy =>
    hn q (reaches_sub (isolate_sub H T) hx) (reaches_sub (isolate_sub H T) hy))

end


private theorem no_common_source_after_isolating
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (v : Fin 4) (hvrole : v = 2 ∨ v = 3)
    (q : Fin n) (ht : Reaches (isolate (under G {r 0}) (r v)) q (r 0))
    (hy : Reaches (isolate (under G {r 0}) (r v)) q (r 1)) : False := by
  let K := isolate (under G {r 0}) (r v)
  have hK : K.Sub G := fun i _ h => (mem_sdiff.mp (isolate_sub _ _ i h)).1
  have hKa := acyclic_subgraph hG hK
  have hout (i : Fin n) : r 0 ∉ K i := by
    intro h
    exact (mem_sdiff.mp (isolate_sub _ _ i h)).2 (mem_singleton_self _)
  have hroot : K (r v) = ∅ := by simp [K, isolate]
  have hvout (i : Fin n) : r v ∉ K i := by
    by_cases e : i = r v <;> simp [K, isolate, e]
  have hc : secondMoment K (r 0) (r 2) (r 3) = 0 := by
    apply moment_zero_of_no_source hKa
    intro p ha hb
    rcases hvrole with rfl | rfl
    · have he := root_source hroot ha
      subst p
      exact hr.ne (by decide : (3 : Fin 4) ≠ 2) (no_out_reaches hvout hb)
    · have he := root_source hroot hb
      subst p
      exact hr.ne (by decide : (2 : Fin 4) ≠ 3) (no_out_reaches hvout ha)
  have hp := selectMoment_of_source K hKa (r 0) (r 1) q (hr.ne (by decide)) hout ht hy
  have h := selection_linear K (r 0) hKa hout r hr rfl (fun card => (hv card).anti hK)
  rw [hc, mul_zero] at h
  exact hp.ne' h

theorem necessary_trek_support
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (v : Fin 4) (hvrole : v = 2 ∨ v = 3) (q : Fin n)
    (ht : Reaches (under G {r 0}) q (r 0))
    (hy : Reaches (under G {r 0}) q (r 1)) :
    Reaches (under G {r 0}) q (r v) ∧
      (Reaches (under G {r 0}) (r v) (r 0) ∨
       Reaches (under G {r 0}) (r v) (r 1)) := by
  rcases reaches_isolate_or_through (v := r v) ht with ht' | ⟨hq, hvT⟩
  · rcases reaches_isolate_or_through (v := r v) hy with hy' | ⟨hq, hvY⟩
    · exact (no_common_source_after_isolating hG r hr hv v hvrole q ht' hy').elim
    · exact ⟨hq, Or.inr hvY⟩
  · exact ⟨hq, Or.inl hvT⟩

private theorem b_blocking
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (h : let K := under G {r 0}; let H := isolate K (r 3)
      (∀ q, Reaches K q (r 3) → ¬ Reaches H q (r 0)) ∨
      (∀ q, Reaches K q (r 3) → ¬ Reaches H q (r 1))) :
    DSep (under G {r 0}) {r 0} {r 1} {r 3} := by
  have hT : r 0 ≠ r 3 := hr.ne (by decide)
  have hY : r 1 ≠ r 3 := hr.ne (by decide)
  have hno := no_common_source_after_isolating hG r hr hv 3 (Or.inr rfl)
  rcases h with h | h
  · exact (sep_of_one_sided_ancestors _ _ _ _ hY hT (fun q hy ht => hno q ht hy) h).symm
  · exact sep_of_one_sided_ancestors _ _ _ _ hT hY hno h

/-- In a valid graph with a back-door connection, B is not downstream
of treatment. The proof randomizes T by deleting its incoming edges
and retains the common-source signals needed for a countermodel. -/
theorem necessary_nonancestor_of_backdoor
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hback : ¬ DSep (under G {r 0}) {r 0} {r 1} ∅) :
    r 0 ∉ ancestors G {r 3} := by
  classical
  intro hAnc
  let T := r 0
  let Y := r 1
  let K := under G {T}
  let H := bar G {T}
  have hH : H.Sub G := by intro i j hj; by_cases hi : i = T <;> simpa [H, bar, hi] using hj
  have hHac : Acyclic H := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j h => hrank i j (hH i h)⟩
  have hvH : ValidAll H (F.map r) T Y := fun card => (hv card).anti hH
  obtain ⟨i, hi, hTi⟩ := anc_iff_reaches.mp hAnc
  obtain rfl := mem_singleton.mp hi
  have htB : Reaches H T (r 3) := bar_reaches_from hG hTi
  obtain ⟨q, hqT, hqY⟩ : ∃ q, Reaches K q T ∧ Reaches K q Y := by
    by_contra hn
    have hh q (h1 : Reaches K q T) (h2 : Reaches K q Y) : False := hn ⟨q, h1, h2⟩
    exact hback ⟨sep_dir_empty_of_no_common_source K _ _ hh,
      sep_dir_empty_of_no_common_source K _ _ (fun q h2 h1 => hh q h1 h2)⟩
  have hqA := (necessary_trek_support hG r hr hv 2 (Or.inl rfl) q hqT hqY).1
  have hqB := (necessary_trek_support hG r hr hv 3 (Or.inr rfl) q hqT hqY).1
  have hqA' := under_reaches_isolate_bar (hr.ne (by decide : (2 : Fin 4) ≠ 0)) hqA
  have hqB' := under_reaches_isolate_bar (hr.ne (by decide : (3 : Fin 4) ≠ 0)) hqB
  have hqY' := under_reaches_isolate_bar (hr.ne (by decide : (1 : Fin 4) ≠ 0)) hqY
  exact not_valid_of_root_signals hHac r hr (by simp [H, bar, T]) htB
    ⟨q, hqA', hqB'⟩ ⟨q, hqA', hqY'⟩ hvH

private theorem fourth_disjunct
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hback : ¬ DSep (under G {r 0}) {r 0} {r 1} ∅)
    (hsep : DSep (under G {r 0}) {r 0} {r 1} {r 3})
    (hBY : DSep G {r 3} {r 1} {r 2, r 0}) :
    C.Holds G r := by
  have hn := necessary_nonancestor_of_backdoor hG r hr hv hback
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  exact Or.inr (Or.inr (Or.inr ⟨hn, hsep, hBY⟩))

section
variable {n : ℕ}


/-- When there is no back-door connection, validity forces at least one
of the three observational separations in the criterion. -/
theorem observational_separation_of_no_backdoor
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hback : DSep (under G {r 0}) {r 0} {r 1} ∅) :
    DSep G {r 0} {r 3} ∅ ∨ DSep G {r 2} {r 3} {r 0} ∨
      DSep G {r 2} {r 1} {r 0} := by
  classical
  let T := r 0
  let Y := r 1
  let A := r 2
  let B := r 3
  let K := under G {T}
  let H := isolate G T
  have hAT : A ≠ T := hr.ne (by decide)
  have hBT : B ≠ T := hr.ne (by decide)
  have hYT : Y ≠ T := hr.ne (by decide)
  have hsK : K.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hKH : Acyclic K := by
    obtain ⟨rk, hrk⟩ := hG
    exact ⟨rk, fun i j h => hrk i j (hsK i h)⟩
  have hKout (i : Fin n) : T ∉ K i := by simp [K, under]
  have hiso : isolate K T = H := isolate_under_same G T
  have hkY q (ht : Reaches K q T) (hy : Reaches K q Y) : False :=
    not_sep_of_common_source K K (fun _ _ h => h) T Y ∅ (by simp) (by simp)
      (by simp) q ht hy hback
  have hnY q (ht : Reaches G q T) (hy : Reaches H q Y) : False :=
    hkY q (under_into_t G hG T q ht) (reaches_sub (isolate_to_under G T) hy)
  by_cases ho : DSep G {r 0} {r 3} ∅ ∨ DSep G {r 2} {r 3} {r 0} ∨
      DSep G {r 2} {r 1} {r 0}
  · exact ho
  have hAY : ∃ q, Reaches H q A ∧ Reaches H q Y := by
    by_contra hn
    apply ho
    exact Or.inr (Or.inr (sep_of_one_sided_ancestors G A Y T hAT hYT
      (fun q ha hy => hn ⟨q, ha, hy⟩) hnY))
  by_cases hb : ∃ q, Reaches K q T ∧ Reaches K q B
  · obtain ⟨q, ht, hqB⟩ := hb
    have hbpos := selectMoment_of_source K hKH T B q hBT hKout ht hqB
    have hyzero : selectMoment K T Y = 0 := by
      apply selectMoment_zero K T hKH
      intro j hj q hy hqj
      exact hkY q ((reaches_sub (isolate_sub K T) hqj).tail hj)
        (reaches_sub (isolate_sub K T) hy)
    obtain ⟨p, hpA, hpY⟩ := hAY
    rw [← hiso] at hpA hpY
    have hd : 0 < secondMoment K T Y A := secondMoment_pos K T hKH p Y A hYT hAT hpY hpA
    have hvalK : ValidAll K (F.map r) T Y := fun card => (hv card).anti hsK
    have ee (e : ℝ) (he : 0 < e) (he' : |e| ≤ 1) :
        secondMoment K T A B = (e * selectMoment K T A) * (e * selectMoment K T B) := by
      have hh := selection_identity K T hKH hKout r hr rfl hvalK hyzero e he'
      change (e * selectMoment K T B) * secondMoment K T Y A *
        (secondMoment K T A B - (e * selectMoment K T A) * (e * selectMoment K T B)) = 0 at hh
      exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (ne_of_gt (mul_pos (mul_pos he hbpos) hd)))
    have h1 := ee (1/2) (by norm_num) (by norm_num)
    have h2 := ee 1 (by norm_num) (by norm_num)
    have habzero : selectMoment K T A * selectMoment K T B = 0 := by
      nlinarith [h1, h2]
    have hazero := (mul_eq_zero.mp habzero).resolve_right (ne_of_gt hbpos)
    have hczero : secondMoment K T A B = 0 := by simpa [hazero] using h2
    have hnAB p (hpA : Reaches H p A) (hpB : Reaches H p B) : False := by
      rw [← hiso] at hpA hpB
      have hh := secondMoment_pos K T hKH p A B hAT hBT hpA hpB
      rw [hczero] at hh
      exact (lt_irrefl 0 hh)
    have hnA p (hpT : Reaches G p T) (hpA : Reaches H p A) : False := by
      have hh := selectMoment_of_source K hKH T A p hAT hKout (under_into_t G hG T p hpT)
        (reaches_sub (isolate_to_under G T) hpA)
      rw [hazero] at hh
      exact (lt_irrefl 0 hh)
    exact (ho (Or.inr (Or.inl
      (sep_of_one_sided_ancestors G B A T hBT hAT (fun p hb ha => hnAB p ha hb) hnA).symm))).elim
  · have hnB q (ht : Reaches G q T) (hqB : Reaches H q B) : False :=
      hb ⟨q, under_into_t G hG T q ht, reaches_sub (isolate_to_under G T) hqB⟩
    have hAB : ∃ q, Reaches H q A ∧ Reaches H q B := by
      by_contra hn
      exact ho (Or.inr (Or.inl (sep_of_one_sided_ancestors G A B T hAT hBT
        (fun q ha hb => hn ⟨q, ha, hb⟩) hnB)))
    obtain ⟨p, hpT, hpB⟩ := common_source_of_not_sep_empty G T B (fun h => ho (Or.inl h))
    have htB : Reaches G T B := by
      rcases reaches_isolate_or_through (v := T) hpB with h | ⟨_, h⟩
      · exact (hnB p hpT h).elim
      · exact h
    let L := bar G {T}
    have hL : L.Sub G := by
      intro i j hj
      by_cases hi : i = T
      · simp [L, bar, hi] at hj
      · simpa [L, bar, hi] using hj
    have hLa : Acyclic L := by
      obtain ⟨rk, hrk⟩ := hG
      exact ⟨rk, fun i j hj => hrk i j (hL i hj)⟩
    have hiL : isolate L T = H := by
      funext i
      by_cases hi : i = T <;> simp [L, H, bar, isolate, hi]
    rw [← hiL] at hAB hAY
    exact (not_valid_of_root_signals hLa r hr (by simp [L, T, bar])
      (bar_reaches_from hG htB) hAB hAY (fun card => (hv card).anti hL)).elim

end
theorem necessary_without_backdoor
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hback : DSep (under G {r 0}) {r 0} {r 1} ∅) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  rcases observational_separation_of_no_backdoor hG r hr hv hback with h | h | h
  · exact Or.inl ⟨hback, h⟩
  · exact Or.inr (Or.inl ⟨hback, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hback, h⟩))

theorem observational_separation_after_cutting_summed
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (v : Fin 4) (hvrole : v = 2 ∨ v = 3) :
    let H := under G {r v}
    DSep H {r 0} {r 3} ∅ ∨ DSep H {r 2} {r 3} {r 0} ∨ DSep H {r 2} {r 1} {r 0} := by
  let H := under G {r v}
  let K := under G {r 0}
  let L := under H {r 0}
  have hH : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hL : L.Sub K := by
    intro i j h
    exact mem_sdiff.mpr ⟨hH i (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have hLout (i : Fin n) : r v ∉ L i := by simp [L, H, under]
  have hvT : r 0 ≠ r v := hr.ne (by rcases hvrole with rfl | rfl <;> decide)
  have hvY : r 1 ≠ r v := hr.ne (by rcases hvrole with rfl | rfl <;> decide)
  have htransfer {q i : Fin n} (hi : i ≠ r v) (h : Reaches L q i) :
      Reaches (isolate K (r v)) q i := by
    have hh : Reaches (isolate L (r v)) q i := by
      rcases reaches_isolate_or_through (v := r v) h with h | ⟨_, h⟩
      · exact h
      · exact (hi (no_out_reaches hLout h)).elim
    refine reaches_sub (fun j p hp => ?_) hh
    by_cases he : j = r v
    · simp [isolate, he] at hp
    · have hh : p ∈ L j \ {r v} := by simpa [isolate, he] using hp
      simp only [isolate, ite_eq_right he]
      exact mem_sdiff.mpr ⟨hL j (mem_sdiff.mp hh).1, (mem_sdiff.mp hh).2⟩
  have hn q (ht : Reaches L q (r 0)) (hy : Reaches L q (r 1)) : False :=
    no_common_source_after_isolating hG r hr hv v hvrole q (htransfer hvT ht) (htransfer hvY hy)
  have hsep : DSep L {r 0} {r 1} ∅ := ⟨sep_dir_empty_of_no_common_source L _ _ hn,
    sep_dir_empty_of_no_common_source L _ _ (fun q hy ht => hn q ht hy)⟩
  have hac : Acyclic H := by
    obtain ⟨rk, hrk⟩ := hG
    exact ⟨rk, fun i j h => hrk i j (hH i h)⟩
  exact observational_separation_of_no_backdoor hac r hr (fun card => (hv card).anti hH) hsep

private theorem sep_from_summed_child
    {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G) (A B Y T : Fin n)
    (hAT : A ≠ T) (hBT : B ≠ T) (hYT : Y ≠ T) (hBA' : B ≠ A) (hYA : Y ≠ A)
    (hBA : Reaches (under (under G {A}) {T}) B A)
    (hsep : DSep (under G {A}) {A} {Y} {T}) :
    DSep G {B} {Y} {A, T} := by
  let H := under G {A}
  let K := under H {T}
  let S : Finset (Fin n) := {A} ∪ {Y} ∪ {T}
  let U : Finset (Fin n) := {B} ∪ {Y} ∪ {A, T}
  let M := ancestors H S
  let R := (addNeighbours H M {T})^[n] ({A} \ {T})
  have hs : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hk : K.Sub H := fun _ _ h => (mem_sdiff.mp h).1
  have hR : addNeighbours H M {T} R = R := by
    simpa [R] using (iterate_finset_fixed (addNeighbours H M {T}) (fun _ => subset_union_left)
      ({A} \ {T}))
  have he : ancestors G U = M := by
    ext i
    rw [anc_iff_reaches]
    change (∃ j ∈ U, Reaches G i j) ↔ i ∈ ancestors H S
    rw [anc_iff_reaches]
    constructor
    · rintro ⟨j, hj, hij⟩
      have hop : j = B ∨ j ∈ S := by
        simpa [U, S, or_assoc, or_left_comm, or_comm] using hj
      rcases hop with rfl | hj
      · exact ⟨A, by simp [S], under_into_t G hG A i (hij.trans (reaches_sub
          (fun k p hp => hs k (hk k hp)) hBA))⟩
      · by_cases hiA : Reaches G i A
        · exact ⟨A, by simp [S], under_into_t G hG A i hiA⟩
        · exact ⟨j, hj, reach_cut_out_of_no_reaches hij hiA⟩
    · rintro ⟨j, hj, hij⟩
      exact ⟨j, by
        simp only [S, U, mem_union, mem_insert, mem_singleton] at hj ⊢
        tauto, reaches_sub hs hij⟩
  have hmove {i j : Fin n} (hi : i ∈ R) (hj : j ≠ T) (hm : moralAdj H M i j) :
      j ∈ R := by
    rw [← hR]
    unfold addNeighbours
    apply mem_union.mpr
    right
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by simpa using hj, i, hi, hm⟩
  have hA : A ∈ R :=
    subset_iterate_finset (addNeighbours H M {T}) (fun _ => subset_union_left) _ _
      (by simp [hAT])
  have hY : Y ∉ R := by
    intro hy
    have hy' : Y ∈ ({Y} : Finset (Fin n)) \ {T} := by simp [hYT]
    have hd := hsep.1
    change Disjoint ((addNeighbours H M {T})^[Fintype.card (Fin n)] ({A} \ {T}))
      ({Y} \ {T}) at hd
    rw [Fintype.card_fin] at hd
    exact disjoint_left.mp hd hy hy'
  have hpath {i j : Fin n} (h : Reaches K i j) (hj : j ∈ M) (hjT : j ≠ T)
      (hjR : j ∈ R) : i ∈ R := by
    induction h with
    | refl => exact hjR
    | @tail k j _ hkj ih =>
      have hkj' := hk j hkj
      have hkT : k ≠ T := by simpa using (mem_sdiff.mp hkj).2
      have hkM : k ∈ M := by
        obtain ⟨z, hz, hjz⟩ := anc_iff_reaches.mp hj
        exact anc_iff_reaches.mpr ⟨z, hz, hjz.head hkj'⟩
      exact ih hkM hkT (hmove hjR hkT ⟨hj, hkM, Or.inl hkj'⟩)
  have hB : B ∈ R :=
    hpath hBA (anc_iff_reaches.mpr ⟨A, by simp [S], .refl⟩) hAT hA
  have hconvert {i j : Fin n} (hi : i ≠ A) (hj : j ≠ A)
      (h : moralAdj G (ancestors G U) i j) : moralAdj H M i j := by
    rw [he] at h
    refine ⟨h.1, h.2.1, ?_⟩
    rcases h.2.2 with h | h | ⟨k, hkM, hik, hjk⟩
    · exact Or.inl (by simp [H, under, hj, h])
    · exact Or.inr (Or.inl (by simp [H, under, hi, h]))
    · exact Or.inr (Or.inr ⟨k, hkM, by simp [H, under, hi, hik], by simp [H, under, hj, hjk]⟩)
  have hb : B ∉ ({A, T} : Finset (Fin n)) := by simp [hBA', hBT]
  have hy : Y ∉ ({A, T} : Finset (Fin n)) := by simp [hYA, hYT]
  refine ⟨sep_dir_of_closed G B Y {A, T} hb hy (· ∈ R) hB hY ?_, ?_⟩
  · intro i j hi hiZ hjZ hm
    simp only [mem_insert, mem_singleton, not_or] at hiZ hjZ
    exact hmove hi hjZ.2 (hconvert hiZ.1 hjZ.1 hm)
  · apply sep_dir_of_closed G Y B {A, T} hy hb (· ∉ R) hY (fun h => h hB)
    intro i j hi hiZ hjZ hm hj
    simp only [mem_insert, mem_singleton, not_or] at hiZ hjZ
    have hu : ({Y} : Finset (Fin n)) ∪ {B} ∪ {A, T} = U := by simp [U, union_comm]
    rw [hu] at hm
    have hm' : moralAdj G (ancestors G U) j i := by
      refine ⟨hm.2.1, hm.1, ?_⟩
      rcases hm.2.2 with ha | ha | ⟨c, hc, hic, hjc⟩
      · exact Or.inr (Or.inl ha)
      · exact Or.inl ha
      · exact Or.inr (Or.inr ⟨c, hc, hjc, hic⟩)
    exact hi (hmove hj hiZ.2 (hconvert hjZ.1 hiZ.1 hm'))

section

variable {n : ℕ}

private theorem secondMoment_lt_one (G : Graph (Fin n)) (hG : Acyclic G)
    (T i j : Fin n) (hi : i ≠ T) (hj : j ≠ T) (hij : i ≠ j) :
    secondMoment G T i j < 1 := by
  let z : Fin n → Fin 2 := Function.update (fun _ => 0) j 1
  have hzT : z T = 0 := Function.update_of_ne hj.symm _ _
  have hzi : z i = 0 := Function.update_of_ne hij _ _
  have hzj : z j = 1 := Function.update_self _ _ _
  have hp : 0 < marg (doAt G T 0) {i, j} z := by
    change 0 < marg ((signalModel G T).doJoint {T} (fun _ => 0)) {i, j} z
    exact marg_pos (fun _ => (signalModel G T).doJoint_nonneg _ _ _) _
      ((signalModel G T).doJoint_pos _ (by simpa using hzT))
  rw [do_pair G T hG i j hi hj, hzi, hzj] at hp
  norm_num [bitSign] at hp
  linarith

end

section

variable {n : ℕ}

private theorem treatment_relay
    (G : Graph (Fin n)) (hG : Acyclic G) (T S : Fin n) (hne : T ≠ S)
    (hsT : Reaches G S T) :
    ∃ H : Graph (Fin n), H.Sub G ∧
      (∀ u v, Reaches G u v → (v = S ∨ ¬ Reaches G S v) → Reaches H u v) ∧
      ∃ l : ℝ, 0 < l ∧ ∀ i, (i = S ∨ ¬ Reaches G S i) →
        selectMoment H T i = l * secondMoment H T i S := by
  classical
  let D (i : Fin n) := Reaches G S i
  have hpred (i : Fin n) (hi : D i ∧ i ≠ S) : ∃ j, D j ∧ j ∈ G i :=
    parent_on_path hi.1 hi.2
  let parent (i : Fin n) :=
    if hi : D i ∧ i ≠ S then Classical.choose (hpred i hi) else S
  have hparent {i : Fin n} (hi : D i ∧ i ≠ S) : D (parent i) ∧ parent i ∈ G i := by
    simpa only [parent, dite_eq_left hi] using Classical.choose_spec (hpred i hi)
  let H : Graph (Fin n) := fun i => if D i ∧ i ≠ S then {parent i} else G i
  have hH : H.Sub G := by
    intro i j hj
    by_cases hi : D i ∧ i ≠ S
    · have hj' : j = parent i := by simpa [H, hi] using hj
      rw [hj']
      exact (hparent hi).2
    · simpa [H, hi] using hj
  have hHv {i : Fin n} (hi : i = S ∨ ¬ D i) : H i = G i := by
    rcases hi with hi | hi <;> simp [H, hi]
  have hkeep {u v : Fin n} (h : Reaches G u v) (hv : v = S ∨ ¬ D v) :
      Reaches H u v := by
    induction h with
    | refl => exact .refl
    | @tail j i _ hji ih =>
      have hj : ¬ D j := by
        intro hj
        rcases hv with hi | hi
        · subst i
          exact mem_parent_no_reverse hG hji hj
        · exact hi (hj.tail hji)
      exact (ih (Or.inr hj)).tail (by rw [hHv hv]; exact hji)
  obtain ⟨rk, hrk⟩ := hG
  let top := univ.sup rk + 1
  let rank (i : Fin n) := rk i + if D i then top else 0
  have hlow {i j : Fin n} (hi : ¬ D i) (hj : D j) : rank i < rank j := by
    have hs : rk i ≤ univ.sup rk := le_sup (mem_univ i)
    simp only [rank, hi, hj, ite_false, ite_true, add_zero]
    dsimp [top]
    omega
  have hrank (i j : Fin n) (hj : j ∈ H i) : rank j < rank i := by
    have hji := hH i hj
    have hlt := hrk i j hji
    by_cases hd : D j
    · have hdi : D i := hd.tail hji
      simp [rank, hd, hdi, hlt]
    · by_cases hdi : D i
      · exact hlow hd hdi
      · simp [rank, hd, hdi, hlt]
  have hnT {j : Fin n} (hj : Reaches G j (parent T)) : j ≠ T := by
    rintro rfl
    exact mem_parent_no_reverse ⟨rk, hrk⟩ (hparent ⟨hsT, hne⟩).2 hj
  have moments (j : Fin n) (hj : D j) (hjt : Reaches G j (parent T)) :
      ∃ l : ℝ, 0 < l ∧ ∀ i, (i = S ∨ ¬ D i) →
        secondMoment H T i j = l * secondMoment H T i S := by
    induction j using (measure rk).wf.induction with
    | h j ih =>
      by_cases hjs : j = S
      · subst j
        exact ⟨1, zero_lt_one, fun i _ => (one_mul _).symm⟩
      · have hp := hparent ⟨hj, hjs⟩
        obtain ⟨l, hl, hm⟩ := ih (parent j) (hrk j _ hp.2) hp.1 (hjt.head hp.2)
        refine ⟨gain n * l, mul_pos (gain_pos n) hl, ?_⟩
        intro i hi
        have hlt : rank i < rank j := by
          rcases hi with hei | hi
          · rw [hei]
            have he : rk S < rk j := by
              exact lt_of_le_of_ne (rank_le_reaches hrk hj) (fun he => by
                obtain ⟨p, hp', hpj⟩ := parent_on_path hj hjs
                have hw := rank_le_reaches hrk hp'
                have hlt := hrk j p hpj
                omega)
            have hdS : D S := .refl
            simpa [rank, hdS, hj] using he
          · exact hlow hi hj
        rw [secondMoment_rec H T rank hrank i j hlt (hnT hjt)]
        simp only [H, ite_eq_left (show D j ∧ j ≠ S from ⟨hj, hjs⟩), sum_singleton]
        rw [hm i hi, mul_assoc]
  obtain ⟨l, hl, he⟩ := moments (parent T) (hparent ⟨hsT, hne⟩).1 .refl
  refine ⟨H, hH, fun _ _ => hkeep, gain n * l, mul_pos (gain_pos n) hl, ?_⟩
  intro i hi
  rw [selectMoment_sum]
  simp only [H, ite_eq_left (show D T ∧ T ≠ S from ⟨hsT, hne⟩), sum_singleton]
  rw [he i hi, mul_assoc]

private theorem invalid_of_a_to_t
    {K : Graph (Fin n)} (hKa : Acyclic K)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll K (F.map r) (r 0) (r 1))
    (houtK : ∀ i, r 0 ∉ K i)
    (hAT : Reaches K (r 2) (r 0))
    (hnAB : ¬ Reaches K (r 2) (r 3)) (hnAY : ¬ Reaches K (r 2) (r 1))
    (q : Fin n) (hqA : Reaches K q (r 2)) (hqY : Reaches K q (r 1)) : False := by
  let T := r 0
  let A := r 2
  let B := r 3
  let Y := r 1
  obtain ⟨H, hH, hkeep, l, hl, hmoment⟩ :=
    treatment_relay K hKa T A (hr.ne (by decide)) hAT
  have hHa : Acyclic H := by
    obtain ⟨rk, hrk⟩ := hKa
    exact ⟨rk, fun i j hj => hrk i j (hH i hj)⟩
  have hout (i : Fin n) : T ∉ H i := fun h => houtK i (hH i h)
  have hd : 0 < secondMoment H T Y A := secondMoment_pos H T hHa q Y A
    (hr.ne (by decide)) (hr.ne (by decide))
    (by
      have he := hkeep _ _ hqY (Or.inr hnAY)
      rcases reaches_isolate_or_through (v := T) he with h | ⟨_, h⟩
      · exact h
      · exact ((hr.ne (by decide : (1 : Fin 4) ≠ 0)) (no_out_reaches hout h)).elim)
    (by
      have he := hkeep _ _ hqA (Or.inl rfl)
      rcases reaches_isolate_or_through (v := T) he with h | ⟨_, h⟩
      · exact h
      · exact ((hr.ne (by decide : (2 : Fin 4) ≠ 0)) (no_out_reaches hout h)).elim)
  have hc0 : 0 ≤ secondMoment H T A B := secondMoment_nonneg H T hHa A B
  have hc1 : secondMoment H T A B < 1 := secondMoment_lt_one H hHa T A B
    (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide))
  have eq := selection_linear H T hHa hout r hr rfl (fun card => (hv card).anti hH)
  change selectMoment H T Y = selectMoment H T B * secondMoment H T Y A *
    secondMoment H T A B at eq
  rw [hmoment Y (Or.inr hnAY), hmoment B (Or.inr hnAB), secondMoment_symm H T B A] at eq
  let c := secondMoment H T A B
  let d := secondMoment H T Y A
  have hc' : 0 < 1 - c * c := by nlinarith [mul_nonneg hc0 (sub_nonneg.mpr hc1.le)]
  have he : l * d * (1 - c * c) = 0 := by
    calc
      _ = l * d - l * c * d * c := by ring
      _ = 0 := sub_eq_zero.mpr eq
  exact (mul_pos (mul_pos hl hd) hc').ne' he

private theorem no_b_to_a_on_treatment_side
    {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hback : ¬ DSep (under G {r 0}) {r 0} {r 1} ∅)
    (hnBY : ¬ Reaches (under G {r 0}) (r 3) (r 1)) :
    ¬ Reaches (under G {r 0}) (r 3) (r 2) := by
  intro hBA
  let K := under G {r 0}
  let T := r 0
  let A := r 2
  let B := r 3
  let Y := r 1
  have hK : K.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hKa : Acyclic K := by
    obtain ⟨rk, hrk⟩ := hG
    exact ⟨rk, fun i j hj => hrk i j (hK i hj)⟩
  have hnAY : ¬ Reaches K A Y := fun h => hnBY (hBA.trans h)
  have hnAB : ¬ Reaches K A B := reaches_asymm_of_ne hKa hBA (hr.ne (by decide))
  obtain ⟨q, hqT, hqY⟩ := common_source_of_not_sep_empty K T Y hback
  obtain ⟨hqA, hAT | hAY⟩ := necessary_trek_support hG r hr hv 2 (Or.inl rfl) q hqT hqY
  · exact invalid_of_a_to_t hKa r hr (fun card => (hv card).anti hK)
      (by simp [K, under]) hAT hnAB hnAY q hqA hqY
  · exact hnAY hAY

end

/-- If the second summed role is a common source of treatment and outcome,
validity places the first summed role on the outcome side. -/
theorem necessary_trek_from_b
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hBT : Reaches (under G {r 0}) (r 3) (r 0))
    (hBY : Reaches (under G {r 0}) (r 3) (r 1)) :
    Reaches (under G {r 0}) (r 2) (r 1) ∧
      ¬ Reaches (under G {r 0}) (r 2) (r 0) := by
  let K := under G {r 0}
  have hsub : K.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hTout (i : Fin n) : r 0 ∉ K i := by simp [K, under]
  have hK : Acyclic K := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j h => hrank i j (hsub i h)⟩
  obtain ⟨hBA, _⟩ := necessary_trek_support hG r hr hv 2 (Or.inl rfl) (r 3) hBT hBY
  have hnAB : ¬ Reaches K (r 2) (r 3) :=
    reaches_asymm_of_ne hK hBA (hr.ne (by decide))
  have hnAT : ¬ Reaches K (r 2) (r 0) := by
    intro hAT
    have hnAY : ¬ Reaches K (r 2) (r 1) := by
      intro hAY
      exact hnAB (necessary_trek_support hG r hr hv 3 (Or.inr rfl) (r 2) hAT hAY).1
    exact invalid_of_a_to_t hK r hr (fun card => (hv card).anti hsub)
      hTout hAT hnAB hnAY (r 3) hBA hBY
  exact ⟨(necessary_trek_support hG r hr hv 2 (Or.inl rfl) (r 3) hBT hBY).2.resolve_left hnAT,
    hnAT⟩

/-- The fourth disjunct follows on any graph with a back-door connection
when B reaches A and A reaches Y without passing through treatment. -/
theorem necessary_of_outcome_side_chain
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hback : ¬ DSep (under G {r 0}) {r 0} {r 1} ∅)
    (hBA : Reaches (under G {r 0}) (r 3) (r 2))
    (hAY : Reaches (under G {r 0}) (r 2) (r 1)) :
    C.Holds G r := by
  classical
  let T := r 0
  let A := r 2
  let B := r 3
  let Y := r 1
  let K := under G {T}
  have hK : Acyclic K := by
    obtain ⟨rk, hk⟩ := hG
    exact ⟨rk, fun i j h => hk i j (mem_sdiff.mp h).1⟩
  have hAT : A ≠ T := hr.ne (by decide)
  have hBT : B ≠ T := hr.ne (by decide)
  have hYT : Y ≠ T := hr.ne (by decide)
  have hBA' : B ≠ A := hr.ne (by decide)
  have hYA' : Y ≠ A := hr.ne (by decide)
  have hnAT : ¬ Reaches K A T := fun hat =>
    (necessary_trek_from_b hG r hr hv (hBA.trans hat) (hBA.trans hAY)).2 hat
  have hnAB : ¬ Reaches K A B := reaches_asymm_of_ne hK hBA hBA'.symm
  have hcomm (v : Fin n) : (under K {v}).Sub (under (under G {v}) {T}) := by
    intro i j
    simp [K, under]
    tauto
  have hsub (v : Fin n) : (under (under G {v}) {T}).Sub (under G {v}) :=
    fun _ _ h => (mem_sdiff.mp h).1
  have hcut (v : Fin n) (i j : Fin n) (h : i ∈ under (under G {v}) {T} j) :
      i ∉ ({T} : Finset (Fin n)) := (mem_sdiff.mp h).2
  obtain ⟨q, hqT, hqY⟩ := common_source_of_not_sep_empty K T Y hback
  have hqB := (necessary_trek_support hG r hr hv 3 (Or.inr rfl) q hqT hqY).1
  let H := under G {A}
  let L := under H {T}
  have hbA : Reaches L B A :=
    reaches_sub (hcomm A) (reach_cut_out hBA (fun _ h => mem_parent_no_reverse hK h))
  have habs : ¬ DSep H {A} {B} {T} :=
    not_sep_of_common_source H L (hsub A) A B {T} (by simpa using hAT) (by simpa using hBT)
      (hcut A) B hbA .refl
  have htbs : ¬ DSep H {T} {B} ∅ :=
    not_sep_of_common_source H L (hsub A) T B ∅ (by simp) (by simp) (by simp) q
      (reaches_sub (hcomm A) (reach_cut_out hqT (fun _ h p => hnAT (p.head h))))
      (reaches_sub (hcomm A) (reach_cut_out hqB (fun _ h p => hnAB (p.head h))))
  have hsepAY : DSep H {A} {Y} {T} :=
    ((observational_separation_after_cutting_summed hG r hr hv 2 (Or.inl rfl)).resolve_left
      htbs).resolve_left habs
  have hsepBY : DSep G {B} {Y} {A, T} :=
    sep_from_summed_child G hG A B Y T hAT hBT hYT hBA' hYA' hbA hsepAY
  have hblock : DSep K {T} {Y} {B} := by
    classical
    by_contra hnot
    have hn := fun (h : (∀ q, Reaches K q B → ¬ Reaches (isolate K B) q T) ∨
        (∀ q, Reaches K q B → ¬ Reaches (isolate K B) q Y)) =>
      hnot (b_blocking hG r hr hv h)
    obtain ⟨p, hpB, hpT⟩ : ∃ p, Reaches K p B ∧ Reaches (isolate K B) p T := by
      by_contra hh
      exact hn (Or.inl (fun p h1 h2 => hh ⟨p, h1, h2⟩))
    obtain ⟨s, hsB, hsY⟩ : ∃ s, Reaches K s B ∧ Reaches (isolate K B) s Y := by
      by_contra hh
      exact hn (Or.inr (fun s h1 h2 => hh ⟨s, h1, h2⟩))
    have hsYK : Reaches K s Y := reaches_sub (isolate_sub K B) hsY
    have hisoA : (isolate (isolate K B) A).Sub L :=
      fun i j h => hcomm A i (isolate_to_under K A i (by
        by_cases hi : i = A
        · simp [isolate, hi] at h
        · have hh : j ∈ isolate K B i \ {A} := by simpa [isolate, hi] using h
          simp [isolate, hi, isolate_sub K B i (mem_sdiff.mp hh).1, (mem_sdiff.mp hh).2]))
    have hsA : Reaches (isolate K B) s A := by
      rcases reaches_isolate_or_through (v := A) hsY with hs | ⟨hs, _⟩
      · exact (not_sep_of_common_source H L (hsub A) A Y {T}
          (by simpa using hAT) (by simpa using hYT) (hcut A) s
          ((reaches_sub (hcomm A) (reach_cut_out hsB (fun _ h p => hnAB (p.head h)))).trans hbA)
          (reaches_sub hisoA hs) hsepAY).elim
      · exact hs
    let J := under G {B}
    let P := under J {T}
    have keep (i : Fin n) (h : Reaches K i B) : Reaches P i B :=
      reaches_sub (hcomm B) (reach_cut_out h (fun _ h => mem_parent_no_reverse hK h))
    have fromIso {i j : Fin n} (h : Reaches (isolate K B) i j) : Reaches P i j :=
      reaches_sub (fun i j h => hcomm B i (isolate_to_under K B i h)) h
    have h1 : ¬ DSep J {T} {B} ∅ :=
      not_sep_of_common_source J P (hsub B) T B ∅ (by simp) (by simp) (by simp)
        p (fromIso hpT) (keep p hpB)
    have h2 : ¬ DSep J {A} {B} {T} :=
      not_sep_of_common_source J P (hsub B) A B {T} (by simpa using hAT) (by simpa using hBT)
        (hcut B) s (fromIso hsA) (keep s hsB)
    have h3 : ¬ DSep J {A} {Y} {T} :=
      not_sep_of_common_source J P (hsub B) A Y {T} (by simpa using hAT) (by simpa using hYT)
        (hcut B) A .refl (reaches_sub (hcomm B) (reach_cut_out_of_no_reaches hAY hnAB))
    exact h3 (((observational_separation_after_cutting_summed hG r hr hv 3 (Or.inr rfl)).resolve_left
      h1).resolve_left h2)
  exact fourth_disjunct hG r hr hv hback hblock hsepBY

section

variable {n : ℕ}

/-- If B reaches Y while reaching neither A nor T, transmission down
a single-parent subgraph makes the selected Y moment proportional to
the selected B moment. Validity would force perfect A–B correlation. -/
private theorem not_valid_of_outcome_relay
    {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hout : ∀ i, r 0 ∉ G i)
    (hBY : Reaches G (r 3) (r 1))
    (hnBA : ¬ Reaches G (r 3) (r 2)) (hnBT : ¬ Reaches G (r 3) (r 0))
    (q : Fin n) (hqB : Reaches G q (r 3)) (hqT : Reaches G q (r 0)) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  intro hv
  let T := r 0
  let Y := r 1
  let A := r 2
  let B := r 3
  let D (i : Fin n) := Reaches G B i
  have hAT : A ≠ T := hr.ne (by decide)
  have hBT : B ≠ T := hr.ne (by decide)
  have hAB : A ≠ B := hr.ne (by decide)
  have hpred (i : Fin n) (hi : D i ∧ i ≠ B) : ∃ j, D j ∧ j ∈ G i :=
    parent_on_path hi.1 hi.2
  let parent (i : Fin n) :=
    if hi : D i ∧ i ≠ B then Classical.choose (hpred i hi) else B
  have hparent {i : Fin n} (hi : D i ∧ i ≠ B) : D (parent i) ∧ parent i ∈ G i := by
    simpa only [parent, dite_eq_left hi] using Classical.choose_spec (hpred i hi)
  let H : Graph (Fin n) := fun i =>
    if D i ∧ i ≠ B then {parent i} else G i
  have hH : H.Sub G := by
    intro i j hj
    by_cases hi : D i ∧ i ≠ B
    · have hj' : j = parent i := by simpa [H, hi] using hj
      rw [hj']
      exact (hparent hi).2
    · simpa [H, hi] using hj
  obtain ⟨rk, hrk⟩ := hG
  have hHa : Acyclic H := ⟨rk, fun i j hj => hrk i j (hH i hj)⟩
  have hHo i : T ∉ H i := fun hi => hout i (hH i hi)
  have hHv {i : Fin n} (hi : ¬ D i ∨ i = B) : H i = G i := by
    rcases hi with hi | hi <;> simp [H, hi]
  have hkeep {u v : Fin n} (h : Reaches G u v) (hv : ¬ D v ∨ v = B) :
      Reaches H u v := by
    induction h with
    | refl => exact .refl
    | @tail j i _ hji ih =>
      have hj : ¬ D j := by
        intro hj
        rcases hv with hi | hi
        · exact hi (hj.tail hji)
        · subst i
          exact mem_parent_no_reverse ⟨rk, hrk⟩ hji hj
      exact (ih (Or.inl hj)).tail (by rw [hHv hv]; exact hji)
  have hsB : 0 < selectMoment H T B :=
    selectMoment_of_source H hHa T B q hBT hHo
      (hkeep hqT (Or.inl hnBT)) (hkeep hqB (Or.inr rfl))
  let top := univ.sup rk + 1
  let rank (i : Fin n) := rk i + if D i then top else 0
  have hlow {i j : Fin n} (hi : ¬ D i) (hj : D j) : rank i < rank j := by
    have hs : rk i ≤ univ.sup rk := le_sup (mem_univ i)
    simp only [rank, hi, hj, ite_false, ite_true, add_zero]
    dsimp [top]
    omega
  have hrank (i j : Fin n) (hj : j ∈ H i) : rank j < rank i := by
    have hji := hH i hj
    have hlt := hrk i j hji
    by_cases hd : D j
    · have hdi : D i := hd.tail hji
      simp [rank, hd, hdi, hlt]
    · by_cases hdi : D i
      · exact hlow hd hdi
      · simp [rank, hd, hdi, hlt]
  have ha (i : Fin n) (hi : D i) (hiB : i ≠ B)
      (j : Fin n) (hj : ¬ D j) :
      secondMoment H T i j = gain n * secondMoment H T (parent i) j := by
    have hit : i ≠ T := fun h => hnBT (show D T from h ▸ hi)
    rw [secondMoment_symm H T i j, secondMoment_rec H T rank hrank j i (hlow hj hi) hit]
    simp only [H, ite_eq_left (show D i ∧ i ≠ B from ⟨hi, hiB⟩), sum_singleton]
    rw [secondMoment_symm H T j (parent i)]
  have hy (i : Fin n) (hi : D i) :
      ∃ l : ℝ, 0 < l ∧
        selectMoment H T i = l * selectMoment H T B ∧
        secondMoment H T i A = l * secondMoment H T B A := by
    induction i using (measure rk).wf.induction with
    | h i ih =>
      by_cases hb : i = B
      · subst i
        exact ⟨1, zero_lt_one, (one_mul _).symm, (one_mul _).symm⟩
      · obtain ⟨hpD, hpG⟩ := hparent ⟨hi, hb⟩
        obtain ⟨l, hl, hs, hc⟩ := ih (parent i) (hrk i _ hpG) hpD
        have hsame : selectMoment H T i = gain n * selectMoment H T (parent i) := by
          rw [selectMoment_sum, selectMoment_sum]
          apply congrArg (fun z : ℝ => gain n * z)
          rw [mul_sum]
          apply sum_congr rfl
          intro j hj
          exact ha i hi hb j (fun hj' => hnBT (hj'.tail (hH T hj)))
        refine ⟨gain n * l, mul_pos (gain_pos n) hl, ?_, ?_⟩
        · rw [hsame, hs, mul_assoc]
        · rw [ha i hi hb A hnBA, hc, mul_assoc]
  obtain ⟨l, hl, hs, hc⟩ := hy Y hBY
  have he := selection_linear H T hHa hHo r hr rfl (fun card => (hv card).anti hH)
  change selectMoment H T Y = selectMoment H T B *
    secondMoment H T Y A * secondMoment H T A B at he
  rw [hs, hc, secondMoment_symm H T B A] at he
  let c := secondMoment H T A B
  have hnc : 0 ≤ c := secondMoment_nonneg H T hHa A B
  have hlt : c < 1 := secondMoment_lt_one H hHa T A B hAT hBT hAB
  have he' : l * selectMoment H T B * (1 - c * c) = 0 := by
    change l * selectMoment H T B = selectMoment H T B * (l * c) * c at he
    calc
      _ = l * selectMoment H T B - selectMoment H T B * (l * c) * c := by ring
      _ = 0 := sub_eq_zero.mpr he
  have hc' : 0 < 1 - c * c := by nlinarith [mul_nonneg hnc (sub_nonneg.mpr hlt.le)]
  exact (mul_pos (mul_pos hl hsB) hc').ne' he'

/-- With a back-door connection, if B is on the outcome side then
the two directed links B to A and A to Y are both necessary. -/
theorem necessary_outcome_side_of_b
    {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hback : ¬ DSep (under G {r 0}) {r 0} {r 1} ∅)
    (hBY : Reaches (under G {r 0}) (r 3) (r 1)) :
    C.Holds G r := by
  let K := under G {r 0}
  have hK : K.Sub G := fun _ _ hi => (mem_sdiff.mp hi).1
  have hKa : Acyclic K := by
    obtain ⟨rk, hrk⟩ := hG
    exact ⟨rk, fun i j hj => hrk i j (hK i hj)⟩
  obtain ⟨q, hqT, hqY⟩ := common_source_of_not_sep_empty K (r 0) (r 1) hback
  have hsA := necessary_trek_support hG r hr hv 2 (Or.inl rfl) q hqT hqY
  have hqB := (necessary_trek_support hG r hr hv 3 (Or.inr rfl) q hqT hqY).1
  by_cases hp : Reaches K (r 3) (r 2) ∧ Reaches K (r 2) (r 1)
  · exact necessary_of_outcome_side_chain hG r hr hv hback hp.1 hp.2
  · have hnBT : ¬ Reaches K (r 3) (r 0) := by
      intro ht
      have hB := (necessary_trek_support hG r hr hv 2 (Or.inl rfl) (r 3) ht hBY).1
      exact hp ⟨hB, (necessary_trek_from_b hG r hr hv ht hBY).1⟩
    have hnBA : ¬ Reaches K (r 3) (r 2) := by
      intro ha
      rcases hsA.2 with ht | hy
      · exact hnBT (ha.trans ht)
      · exact hp ⟨ha, hy⟩
    exact (not_valid_of_outcome_relay hKa r hr (by simp [K, under]) hBY hnBA hnBT
      q hqB hqT (fun card => (hv card).anti hK)).elim

end

section

variable {n : ℕ}

private theorem treatment_relay_relation
    {P : Graph (Fin n)} (hP : Acyclic P)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll P (F.map r) (r 0) (r 1))
    (hout : ∀ i, r 0 ∉ P i) (hBT : Reaches P (r 3) (r 0))
    (hnBA : ¬ Reaches P (r 3) (r 2)) (hnBY : ¬ Reaches P (r 3) (r 1)) :
    ∃ H : Graph (Fin n), H.Sub P ∧
      (∀ q i, Reaches P q i → (i = r 3 ∨ ¬ Reaches P (r 3) i) → Reaches H q i) ∧
      secondMoment H (r 0) (r 1) (r 3) =
        secondMoment H (r 0) (r 1) (r 2) * secondMoment H (r 0) (r 2) (r 3) := by
  let T := r 0
  let A := r 2
  let B := r 3
  let Y := r 1
  obtain ⟨H, hH, hkeep, l, hl, hmoment⟩ := treatment_relay P hP T B (hr.ne (by decide)) hBT
  refine ⟨H, hH, hkeep, ?_⟩
  have eq := selection_linear H T (acyclic_subgraph hP hH) (fun i hi => hout i (hH i hi))
    r hr rfl (fun card => (hv card).anti hH)
  change selectMoment H T Y = selectMoment H T B *
    secondMoment H T Y A * secondMoment H T A B at eq
  rw [hmoment Y (Or.inr hnBY), hmoment B (Or.inl rfl),
    secondMoment_diag H T (acyclic_subgraph hP hH) B (hr.ne (by decide)), mul_one] at eq
  exact mul_left_cancel₀ hl.ne' (by rw [eq, mul_assoc])

private theorem outcome_separation_before_conditioning_on_treatment
    {K : Graph (Fin n)} (hK : Acyclic K)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll K (F.map r) (r 0) (r 1)) (hout : ∀ i, r 0 ∉ K i)
    (hBT : Reaches K (r 3) (r 0))
    (hnBA : ¬ Reaches K (r 3) (r 2)) (hnBY : ¬ Reaches K (r 3) (r 1)) :
    DSep K {r 3} {r 1} {r 2} := by
  classical
  let T := r 0
  let A := r 2
  let B := r 3
  let Y := r 1
  let L := isolate K A
  let P := under K {A}
  have hL := isolate_sub K A
  have hP : P.Sub K := fun _ _ h => (mem_sdiff.mp h).1
  have hLP : L.Sub P := isolate_to_under K A
  have hAT : A ≠ T := hr.ne (by decide)
  have hBT' : B ≠ T := hr.ne (by decide)
  have hYT : Y ≠ T := hr.ne (by decide)
  have hBA' : B ≠ A := hr.ne (by decide)
  have hYA : Y ≠ A := hr.ne (by decide)
  have hbtL : Reaches L B T := by
    rcases reaches_isolate_or_through (v := A) hBT with h | ⟨h, _⟩
    · exact h
    · exact (hnBA h).elim
  have test (J : Graph (Fin n)) (hJ : J.Sub K) (hb : Reaches J B T) :=
    treatment_relay_relation (acyclic_subgraph hK hJ) r hr (fun card => (hv card).anti hJ)
      (fun i hi => hout i (hJ i hi)) hb
      (fun h => hnBA (reaches_sub hJ h)) (fun h => hnBY (reaches_sub hJ h))
  have hn q (hb : Reaches L q B) (hy : Reaches L q Y) : False := by
    obtain ⟨H, hH, hkeep, he⟩ := test L hL hbtL
    have hacy := acyclic_subgraph hK (fun i _ hi => hL i (hH i hi))
    have ho i hi := hout i (hL i (hH i hi))
    have hc := moment_pos_of_source hacy ho hYT hBT'
      (hkeep q Y hy (Or.inr (fun h => hnBY (reaches_sub hL h))))
      (hkeep q B hb (Or.inl rfl))
    have hzero : secondMoment H T A B = 0 := by
      apply moment_zero_of_no_source hacy
      intro p hpA hpB
      have hp := root_source (show L A = ∅ by simp [L, isolate]) (reaches_sub hH hpA)
      subst p
      exact hBA' (no_out_reaches (fun i => by by_cases hi : i = A <;> simp [L, isolate, hi]) (reaches_sub hH hpB))
    change secondMoment H T Y B = secondMoment H T Y A * secondMoment H T A B at he
    rw [hzero, mul_zero] at he
    exact hc.ne' he
  by_cases hside : ∀ q, Reaches K q A → ¬ Reaches L q Y
  · exact sep_of_one_sided_ancestors K B Y A hBA' hYA hn hside
  by_cases hside' : ∀ q, Reaches K q A → ¬ Reaches L q B
  · exact (sep_of_one_sided_ancestors K Y B A hYA hBA' (fun q hy hb => hn q hb hy) hside').symm
  exfalso
  push_neg at hside hside'
  obtain ⟨q, hqA, hqY⟩ := hside
  obtain ⟨p, hpA, hpB⟩ := hside'
  obtain ⟨H, hH, hkeep, he⟩ := test P hP (reaches_sub hLP hbtL)
  have hacy := acyclic_subgraph hK (fun i _ hi => hP i (hH i hi))
  have ho i hi := hout i (hP i (hH i hi))
  have hkeep' {q i : Fin n} (h : Reaches P q i) (hi : ¬ Reaches K B i) : Reaches H q i :=
    hkeep q i h (Or.inr (fun h' => hi (reaches_sub hP h')))
  have hd := moment_pos_of_source hacy ho hYT hAT
    (hkeep' (reaches_sub hLP hqY) hnBY)
    (hkeep' (under_into_t K hK A q hqA) hnBA)
  have hc := moment_pos_of_source hacy ho hAT hBT'
    (hkeep' (under_into_t K hK A p hpA) hnBA) (hkeep p B (reaches_sub hLP hpB) (Or.inl rfl))
  have hzero : secondMoment H T Y B = 0 := by
    apply moment_zero_of_no_source hacy
    intro w hy hb
    have keep {i : Fin n} (hi : i ≠ A) (h : Reaches P w i) : Reaches L w i := by
      induction h with
      | refl => exact .refl
      | @tail j i _ hji ih =>
        have hj : j ≠ A := by simpa using (mem_sdiff.mp hji).2
        exact (ih hj).tail (by simpa [L, P, under, isolate, hi] using hji)
    exact hn w (keep hBA' (reaches_sub hH hb)) (keep hYA (reaches_sub hH hy))
  change secondMoment H T Y B = secondMoment H T Y A * secondMoment H T A B at he
  rw [hzero] at he
  exact (mul_pos hd hc).ne' he.symm

end

private theorem no_ancestor_b_bypass_in_treatment_case
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hback : ¬ DSep (under G {r 0}) {r 0} {r 1} ∅)
    (hnBA : ¬ Reaches (under G {r 0}) (r 3) (r 2))
    (hnBY : ¬ Reaches (under G {r 0}) (r 3) (r 1)) :
    ∀ p, Reaches (under G {r 0}) p (r 3) →
      ¬ Reaches (isolate (under G {r 0}) (r 3)) p (r 0) := by
  let T := r 0
  let Y := r 1
  let A := r 2
  let B := r 3
  let K := under G {T}
  let J := under G {B}
  let P := under J {T}
  have hAT : A ≠ T := hr.ne (by decide)
  have hBT : B ≠ T := hr.ne (by decide)
  have hYT : Y ≠ T := hr.ne (by decide)
  have hK : K.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hKa := acyclic_subgraph hG hK
  have hP : P.Sub J := fun _ _ h => (mem_sdiff.mp h).1
  have ht (i j : Fin n) (h : i ∈ P j) : i ∉ ({T} : Finset (Fin n)) := (mem_sdiff.mp h).2
  have hcomm : (under K {B}).Sub P := by
    intro i j
    simp [K, J, P, under]
    tauto
  have hIso : (isolate K B).Sub P := fun i j h => hcomm i (isolate_to_under K B i h)
  have keep {q : Fin n} (h : Reaches K q B) : Reaches P q B :=
    reaches_sub hcomm (reach_cut_out h (fun _ h => mem_parent_no_reverse hKa h))
  obtain ⟨q, hqT, hqY⟩ := common_source_of_not_sep_empty K T Y hback
  have hqA := (necessary_trek_support hG r hr hv 2 (Or.inl rfl) q hqT hqY).1
  have hqB := (necessary_trek_support hG r hr hv 3 (Or.inr rfl) q hqT hqY).1
  have hqA' := reaches_sub hIso (isolate_of_no_forward hqA hnBA)
  have hqY' := reaches_sub hIso (isolate_of_no_forward hqY hnBY)
  intro p hpB hpT
  have h1 : ¬ DSep J {T} {B} ∅ :=
    not_sep_of_common_source J P hP T B ∅ (by simp) (by simp) (by simp)
      p (reaches_sub hIso hpT) (keep hpB)
  have h2 : ¬ DSep J {A} {B} {T} :=
    not_sep_of_common_source J P hP A B {T} (by simpa using hAT) (by simpa using hBT)
      ht q hqA' (keep hqB)
  have h3 : ¬ DSep J {A} {Y} {T} :=
    not_sep_of_common_source J P hP A Y {T} (by simpa using hAT) (by simpa using hYT)
      ht q hqA' hqY'
  exact h3 (((observational_separation_after_cutting_summed hG r hr hv 3 (Or.inr rfl)).resolve_left
    h1).resolve_left h2)

private theorem no_common_source_a_t_after_isolating_b
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hback : ¬ DSep (under G {r 0}) {r 0} {r 1} ∅)
    (hnBA : ¬ Reaches (under G {r 0}) (r 3) (r 2))
    (hnBY : ¬ Reaches (under G {r 0}) (r 3) (r 1))
    (hno : ∀ p, Reaches (under G {r 0}) p (r 3) →
      ¬ Reaches (isolate (under G {r 0}) (r 3)) p (r 0)) :
    ∀ p, Reaches (isolate (under G {r 0}) (r 3)) p (r 0) →
      Reaches (isolate (under G {r 0}) (r 3)) p (r 2) → False := by
  let K := under G {r 0}
  let L := isolate K (r 3)
  obtain ⟨q, hqT, hqY⟩ := common_source_of_not_sep_empty K (r 0) (r 1) hback
  obtain ⟨hqA, hA⟩ := necessary_trek_support hG r hr hv 2 (Or.inl rfl) q hqT hqY
  have hqB := (necessary_trek_support hG r hr hv 3 (Or.inr rfl) q hqT hqY).1
  intro p hpT hpA
  by_cases hAB : Reaches K (r 2) (r 3)
  · exact hno p ((reaches_sub (isolate_sub K (r 3)) hpA).trans hAB) hpT
  have hAY : Reaches K (r 2) (r 1) := by
    apply hA.resolve_left
    intro hAT
    rcases reaches_isolate_or_through (v := r 3) hAT with h | ⟨h, _⟩
    · exact hno q hqB ((isolate_of_no_forward hqA hnBA).trans h)
    · exact hAB h
  exact no_common_source_after_isolating hG r hr hv 3 (Or.inr rfl) p hpT
    (hpA.trans (isolate_of_no_forward hAY hnBY))

/-- Adding T to the conditioning set adds ancestral vertices to the
moral graph. Their only possible attachment to the former graph is B. -/
private theorem extend_outcome_separation
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (T Y A B : Fin n)
    (hYT : Y ≠ T) (hBT : B ≠ T) (hYA : Y ≠ A) (hBA : B ≠ A)
    (hnBA : ¬ Reaches (under G {T}) B A)
    (hnBY : ¬ Reaches (under G {T}) B Y)
    (hnB : ∀ p, Reaches (under G {T}) p B →
      ¬ Reaches (isolate (under G {T}) B) p T)
    (hnA : ∀ p, Reaches (isolate (under G {T}) B) p T →
      Reaches (isolate (under G {T}) B) p A → False)
    (hnY : ∀ p, Reaches (isolate (under G {T}) B) p T →
      Reaches (isolate (under G {T}) B) p Y → False)
    (hsep : DSep (under G {T}) {B} {Y} {A}) :
    DSep G {B} {Y} {A, T} := by
  classical
  let K := under G {T}
  let L := isolate K B
  let S : Finset (Fin n) := {B} ∪ {Y} ∪ {A}
  let U : Finset (Fin n) := {B} ∪ {Y} ∪ {A, T}
  let M := ancestors K S
  let N := ancestors K U
  let R := (addNeighbours K M {A})^[n] ({B} \ {A})
  have sub : M ⊆ N := by
    intro i hi
    obtain ⟨j, hj, hij⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨j, by simp [S, U] at hj ⊢; tauto, hij⟩
  have hn (i : Fin n) (hi : i ∈ N) (hiM : i ∉ M) : Reaches K i T := by
    obtain ⟨j, hj, hij⟩ := anc_iff_reaches.mp hi
    have hs : j ∈ S ∨ j = T := by simp [S, U] at hj ⊢; tauto
    rcases hs with hs | rfl
    · exact (hiM (anc_iff_reaches.mpr ⟨j, hs, hij⟩)).elim
    · exact hij
  have hB : B ∈ R := by
    exact subset_iterate_finset _ (fun _ => subset_union_left) _ _ (by simp [hBA])
  have hY : Y ∉ R := by
    have hd := hsep.1
    change Disjoint ((addNeighbours K M {A})^[Fintype.card (Fin n)] ({B} \ {A})) ({Y} \ {A}) at hd
    rw [Fintype.card_fin] at hd
    exact fun hy => disjoint_left.mp hd hy (by simp [hYA])
  have close {i j : Fin n} (hi : i ∈ R) (hj : j ≠ A) (hm : moralAdj K M i j) : j ∈ R := by
    have hf : addNeighbours K M {A} R = R := by
      simpa [R] using (iterate_finset_fixed (addNeighbours K M {A})
        (fun _ => subset_union_left) ({B} \ {A}))
    rw [← hf]
    unfold addNeighbours
    apply mem_union.mpr
    right
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by simpa using hj, i, hi, hm⟩
  have attached {p c : Fin n} (hp : p ∈ M) (hc : c ∈ N) (hcM : c ∉ M)
      (hpc : p ∈ K c) : p = B := by
    by_contra hpB
    have hcb : ¬ Reaches K c B := fun he =>
      hcM (anc_iff_reaches.mpr ⟨B, by simp [S], he⟩)
    have hcB : c ≠ B := fun he => hcb (he ▸ Relation.ReflTransGen.refl)
    have hcT : Reaches L c T := by
      rcases reaches_isolate_or_through (v := B) (hn c hc hcM) with he | ⟨he, _⟩
      · exact he
      · exact (hcb he).elim
    have hpT : Reaches L p T := hcT.head (by simp [L, isolate, hpB, hcB, hpc])
    obtain ⟨j, hj, hpj⟩ := anc_iff_reaches.mp hp
    simp only [S, mem_union, mem_singleton] at hj
    rcases hj with (rfl | rfl) | rfl
    · exact hnB p hpj hpT
    · exact hnY p hpT (isolate_of_no_forward hpj hnBY)
    · exact hnA p hpT (isolate_of_no_forward hpj hnBA)
  have restrict {i j : Fin n} (hi : i ∈ M) (hiB : i ≠ B)
      (hm : moralAdj K N i j) : moralAdj K M i j := by
    rcases hm.2.2 with hji | hij | ⟨c, hc, hic, hjc⟩
    · have hj : j ∈ M := by
        obtain ⟨v, hv, hiv⟩ := anc_iff_reaches.mp hi
        exact anc_iff_reaches.mpr ⟨v, hv, hiv.head hji⟩
      exact ⟨hi, hj, Or.inl hji⟩
    · have hj : j ∈ M := by
        by_contra hj
        exact hiB (attached hi hm.2.1 hj hij)
      exact ⟨hi, hj, Or.inr (Or.inl hij)⟩
    · have hcM : c ∈ M := by
        by_contra hcM
        exact hiB (attached hi hc hcM hic)
      obtain ⟨v, hv, hcv⟩ := anc_iff_reaches.mp hcM
      have hj : j ∈ M := anc_iff_reaches.mpr ⟨v, hv, hcv.head hjc⟩
      exact ⟨hi, hj, Or.inr (Or.inr ⟨c, hcM, hic, hjc⟩)⟩
  have same_anc : ancestors G U = N := by
    ext i
    rw [anc_iff_reaches]
    change (∃ j ∈ U, Reaches G i j) ↔ i ∈ ancestors K U
    rw [anc_iff_reaches]
    constructor
    · rintro ⟨j, hj, hij⟩
      by_cases hit : Reaches G i T
      · exact ⟨T, by simp [U], under_into_t G hG T i hit⟩
      · exact ⟨j, hj, reach_cut_out_of_no_reaches hij hit⟩
    · rintro ⟨j, hj, hij⟩
      exact ⟨j, hj, reaches_sub (fun _ _ h => (mem_sdiff.mp h).1) hij⟩
  have convert {i j : Fin n} (hi : i ≠ T) (hj : j ≠ T)
      (hm : moralAdj G (ancestors G U) i j) : moralAdj K N i j := by
    rw [same_anc] at hm
    refine ⟨hm.1, hm.2.1, ?_⟩
    rcases hm.2.2 with hji | hij | ⟨c, hc, hic, hjc⟩
    · exact Or.inl (by simp [K, under, hj, hji])
    · exact Or.inr (Or.inl (by simp [K, under, hi, hij]))
    · exact Or.inr (Or.inr ⟨c, hc, by simp [K, under, hi, hic], by simp [K, under, hj, hjc]⟩)
  have sym {J : Graph (Fin n)} {D : Finset (Fin n)} {i j : Fin n}
      (h : moralAdj J D i j) : moralAdj J D j i := by
    refine ⟨h.2.1, h.1, ?_⟩
    rcases h.2.2 with x | x | ⟨c, hc, hi, hj⟩
    · exact Or.inr (Or.inl x)
    · exact Or.inl x
    · exact Or.inr (Or.inr ⟨c, hc, hj, hi⟩)
  let Q (i : Fin n) := i ∈ M ∧ i ∉ R
  have hQB : ¬ Q B := fun h => h.2 hB
  have hQY : Q Y := ⟨anc_iff_reaches.mpr ⟨Y, by simp [S], .refl⟩, hY⟩
  have stay {i j : Fin n} (hi : Q i) (hiT : i ≠ T) (hjT : j ≠ T) (hiA : i ≠ A)
      (hm : moralAdj G (ancestors G U) i j) : Q j := by
    have hm' := restrict hi.1 (fun e => hQB (e ▸ hi)) (convert hiT hjT hm)
    exact ⟨hm'.2.1, fun hj => hi.2 (close hj hiA (sym hm'))⟩
  have hb : B ∉ ({A, T} : Finset (Fin n)) := by simp [hBA, hBT]
  have hy : Y ∉ ({A, T} : Finset (Fin n)) := by simp [hYA, hYT]
  refine ⟨sep_dir_of_closed G B Y {A, T} hb hy (fun i => ¬ Q i) hQB (fun h => h hQY) ?_, ?_⟩
  · intro i j si hi hj hm sj
    simp only [mem_insert, mem_singleton, not_or] at hi hj
    exact si (stay sj hj.2 hi.2 hj.1 (sym hm))
  · apply sep_dir_of_closed G Y B {A, T} hy hb Q hQY hQB
    intro i j si hi hj hm
    simp only [mem_insert, mem_singleton, not_or] at hi hj
    have he : ({Y} : Finset (Fin n)) ∪ {B} ∪ {A, T} = U := by simp [U, union_comm]
    rw [he] at hm
    exact stay si hi.2 hj.2 hi.1 hm

theorem necessary : Necessary F C := by
  intro n G hG r hr hv
  let T := r 0
  let A := r 2
  let B := r 3
  let Y := r 1
  let K := under G {T}
  by_cases hback : DSep K {T} {Y} ∅
  · exact necessary_without_backdoor hG r hr hv hback
  by_cases hBY : Reaches K B Y
  · exact necessary_outcome_side_of_b hG r hr hv hback hBY
  have hnBA := no_b_to_a_on_treatment_side hG r hr hv hback hBY
  have hnB := no_ancestor_b_bypass_in_treatment_case hG r hr hv hback hnBA hBY
  have hnA := no_common_source_a_t_after_isolating_b hG r hr hv hback hnBA hBY hnB
  obtain ⟨q, hqT, hqY⟩ := common_source_of_not_sep_empty K T Y hback
  have hBT := (necessary_trek_support hG r hr hv 3 (Or.inr rfl) q hqT hqY).2.resolve_right hBY
  have hK : K.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hsep := outcome_separation_before_conditioning_on_treatment (acyclic_subgraph hG hK)
    r hr (fun card => (hv card).anti hK) (by simp [K, under, T]) hBT hnBA hBY
  have hnY := no_common_source_after_isolating hG r hr hv 3 (Or.inr rfl)
  have hBYsep := extend_outcome_separation hG T Y A B (hr.ne (by decide)) (hr.ne (by decide))
    (hr.ne (by decide)) (hr.ne (by decide)) hnBA hBY hnB hnA hnY hsep
  have hblock := b_blocking hG r hr hv (Or.inl hnB)
  exact fourth_disjunct hG r hr hv hback hblock hBYsep

end IdTheory.Discovered.Shape08

example : IdTheory.Necessary IdTheory.Discovered.Shape08.F IdTheory.Discovered.Shape08.C :=
  IdTheory.Discovered.Shape08.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape08.F IdTheory.Discovered.Shape08.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape08.necessary

#print axioms IdTheory.Discovered.Shape08.necessary
