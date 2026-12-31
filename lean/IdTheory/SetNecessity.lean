import IdTheory
import IdTheory.SetFormula

/-!
# Lemmas for necessity

General facts used by the proofs that a condition on sets of variables is necessary: reachability and ancestors, the global Markov property,
d-separation on changed graphs, polynomial families of models, and completeness of d-separation for binary models
(`Binary.complete`, `Binary.separate`). None of them mentions a particular formula.
-/

open Finset

namespace IdTheory.SetTools

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Reaches (G : Graph ι) (a b : ι) : Prop :=
  Relation.ReflTransGen (fun i j => i ∈ G j) a b

theorem reaches_of_iterate_addParents (G : Graph ι) (U : Finset ι) (k : ℕ) :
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

theorem sep_dir_empty_of_no_common_source (G : Graph ι) (T Y : ι)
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

theorem iterate_finset_fixed (f : Finset ι → Finset ι)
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
theorem subset_iterate_finset (f : Finset ι → Finset ι)
    (hf : ∀ U, U ⊆ f U) (U : Finset ι) (n : ℕ) :
    U ⊆ f^[n] U := by
  induction n with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

theorem not_sep_of_common_source (G H : Graph ι) (hsub : H.Sub G)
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

def isolate (G : Graph ι) (v : ι) : Graph ι :=
  fun i => if i = v then ∅ else G i \ {v}

omit [Fintype ι] [DecidableEq ι] in
theorem root_source {G : Graph ι} {v q : ι} (hroot : G v = ∅)
    (h : Reaches G q v) : q = v := by
  rcases h.cases_tail with h | ⟨p, _, hp⟩
  · exact h.symm
  · simp [hroot] at hp

omit [Fintype ι] in
theorem reaches_isolate_or_through {G : Graph ι} {q w v : ι}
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

theorem anc_iff_reaches {G : Graph ι} {S : Finset ι} {q : ι} :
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
theorem parent_on_path {G : Graph ι} {u v : ι} (h : Reaches G u v) (hne : v ≠ u) :
    ∃ p, Reaches G u p ∧ p ∈ G v := by
  rcases h.cases_tail with h | ⟨p, hup, hpv⟩
  · exact (hne h).elim
  · exact ⟨p, hup, hpv⟩

omit [DecidableEq ι] in
theorem rank_le_reaches {G : Graph ι} {rank : ι → ℕ}
    (hrank : ∀ i, ∀ j ∈ G i, rank j < rank i) {u v : ι} (p : Reaches G u v) :
    rank u ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (hrank _ _ h).le

omit [DecidableEq ι] in
theorem mem_parent_no_reverse {G : Graph ι} (hG : Acyclic G)
    {u v : ι} (hp : u ∈ G v) : ¬ Reaches G v u := by
  intro h
  obtain ⟨rank, hrank⟩ := hG
  exact (Nat.not_lt_of_ge (rank_le_reaches hrank h)) (hrank _ _ hp)

omit [DecidableEq ι] in
theorem reaches_asymm_of_ne {G : Graph ι} (hG : Acyclic G)
    {u v : ι} (h : Reaches G u v) (hne : v ≠ u) : ¬ Reaches G v u := by
  intro p
  obtain ⟨w, huw, hwv⟩ := parent_on_path h hne
  exact mem_parent_no_reverse hG hwv (p.trans huw)

omit [DecidableEq ι] in
theorem reaches_sub {G H : Graph ι} (hsub : H.Sub G)
    {u v : ι} (p : Reaches H u v) : Reaches G u v := by
  induction p with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hsub _ h)

theorem reach_cut_out {G : Graph ι} {u v b : ι} (p : Reaches G u v)
    (h : ∀ j, b ∈ G j → ¬ Reaches G j v) : Reaches (under G {b}) u v := by
  induction p with
  | refl => exact .refl
  | @tail w v _ hwv ih =>
    have hw : w ≠ b := by
      rintro rfl
      exact h v hwv .refl
    exact (ih (fun j hj hjw => h j hj (hjw.tail hwv))).tail
      (mem_sdiff.mpr ⟨hwv, by simpa using hw⟩)

theorem reach_cut_out_of_no_reaches {G : Graph ι} {u v b : ι}
    (p : Reaches G u v) (h : ¬ Reaches G u b) : Reaches (under G {b}) u v := by
  induction p with
  | refl => exact .refl
  | @tail w v huw hwv ih =>
    have hw : w ≠ b := fun he => h (he ▸ huw)
    exact ih.tail (mem_sdiff.mpr ⟨hwv, by simpa using hw⟩)

end

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sep_dir_of_closed (G : Graph ι) (X Y : ι) (Z : Finset ι)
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
theorem isolate_sub (G : Graph ι) (B : ι) : (isolate G B).Sub G := by
  intro i j hj
  by_cases he : i = B
  · simp [isolate, he] at hj
  · exact (mem_sdiff.mp (by simpa [isolate, he] using hj : j ∈ G i \ {B})).1

theorem sep_of_one_sided_ancestors (G : Graph ι) (X Y B : ι)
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

def weighted (M : Model G V) (x : ∀ i, V i) (U : Finset ι)
    (f : (∀ i, V i) → ℝ) : ℝ :=
  ∑ z ∈ off U x, f z * ∏ i ∈ U, M.cpt i z (z i)

theorem weighted_eliminate (M : Model G V) (x : ∀ i, V i)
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

theorem weighted_local (M : Model G V) (x : ∀ i, V i)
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

theorem weighted_add (M : Model G V) (x : ∀ i, V i)
    (U : Finset ι) (f g : (∀ i, V i) → ℝ) :
    weighted M x U (fun z => f z + g z) =
      weighted M x U f + weighted M x U g := by
  simp only [weighted, add_mul, sum_add_distrib]

theorem weighted_mul (M : Model G V) (x : ∀ i, V i)
    (U : Finset ι) (c : ℝ) (f : (∀ i, V i) → ℝ) :
    weighted M x U (fun z => c * f z) = c * weighted M x U f := by
  simp only [weighted, mul_assoc, mul_sum]

theorem weighted_sum {κ : Type*} (M : Model G V) (x : ∀ i, V i)
    (U : Finset ι) (S : Finset κ) (f : κ → (∀ i, V i) → ℝ) :
    weighted M x U (fun z => ∑ j ∈ S, f j z) =
      ∑ j ∈ S, weighted M x U (f j) := by
  classical
  simp only [weighted, sum_mul]
  rw [sum_comm]

theorem weighted_do (M : Model G V) (x : ∀ i, V i) (T : ι)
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

def bitSign (v : Fin 2) : ℝ := if v = 0 then -1 else 1

def rootScore (T i : Fin n) (v : Fin 2) : ℝ :=
  if i = T then if v = 0 then 0 else 1 else bitSign v

theorem bitSign_sq (v : Fin 2) : bitSign v * bitSign v = 1 := by
  unfold bitSign
  split_ifs <;> norm_num

theorem rootScore_bounds (T i : Fin n) (v : Fin 2) :
    -1 ≤ rootScore T i v ∧ rootScore T i v ≤ 1 := by
  unfold rootScore bitSign
  split_ifs <;> norm_num

noncomputable def gain (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

theorem gain_pos (n : ℕ) : 0 < gain n := by unfold gain; positivity

noncomputable def signal (G : Graph (Fin n)) (T i : Fin n)
    (z : Fin n → Fin 2) : ℝ :=
  gain n * ∑ j ∈ G i, rootScore T j (z j)

theorem signal_abs_lt (G : Graph (Fin n)) (T i : Fin n) (z : Fin n → Fin 2) :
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

noncomputable def signalModel (G : Graph (Fin n)) (T : Fin n) :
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

theorem score_average (G : Graph (Fin n)) (T i : Fin n)
    (hi : i ≠ T) (z : Fin n → Fin 2) :
    ∑ v, rootScore T i v * (signalModel G T).cpt i z v = signal G T i z := by
  rw [Fin.sum_univ_two]
  simp [signalModel, rootScore, hi, bitSign]
  ring

noncomputable abbrev atTreatment {n : ℕ} (G : Graph (Fin n)) (T : Fin n) (t : Fin 2)
    (f : (Fin n → Fin 2) → ℝ) : ℝ :=
  weighted (signalModel G T) (fun _ => t) (univ \ {T}) f

theorem atTreatment_congr (G : Graph (Fin n)) (T : Fin n) (t : Fin 2)
    (f g : (Fin n → Fin 2) → ℝ)
    (h : ∀ z, z T = t → f z = g z) :
    atTreatment G T t f = atTreatment G T t g := by
  simp only [atTreatment, weighted_do]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : z T = t
  · rw [h z he]
  · simp [Model.doJoint, he]

theorem atTreatment_const (G : Graph (Fin n)) (hG : Acyclic G)
    (T : Fin n) (t : Fin 2) (c : ℝ) :
    atTreatment G T t (fun _ => c) = c := by
  rw [atTreatment, weighted_do, ← mul_sum, Model.sum_doJoint _ hG, mul_one]

theorem rank_refine (G : Graph (Fin n)) (hG : Acyclic G) :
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

abbrev scoreAt (T i : Fin n) (z : Fin n → Fin 2) : ℝ :=
  rootScore T i (z i)

theorem firstMoment_rec (G : Graph (Fin n)) (T : Fin n) (t : Fin 2)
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

theorem firstMoment_treatment (G : Graph (Fin n)) (hG : Acyclic G)
    (T : Fin n) (t : Fin 2) :
    atTreatment G T t (scoreAt T T) = if t = 0 then 0 else 1 := by
  rw [atTreatment_congr G T t _ (fun _ => if t = 0 then 0 else 1)]
  · exact atTreatment_const G hG T t _
  · intro z hz
    simp [rootScore, hz]

theorem firstMoment_zero (G : Graph (Fin n)) (hG : Acyclic G) (T : Fin n)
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

theorem firstMoment_nonneg (G : Graph (Fin n)) (hG : Acyclic G) (T : Fin n)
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

theorem firstMoment_pos (G : Graph (Fin n)) (hG : Acyclic G) (T : Fin n)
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

noncomputable abbrev secondMoment (i j : Fin n) : ℝ :=
  atTreatment G T 0 fun z => scoreAt T i z * scoreAt T j z

theorem secondMoment_symm (i j : Fin n) :
    secondMoment G T i j = secondMoment G T j i := by
  simp only [secondMoment, mul_comm]

theorem secondMoment_treatment (i : Fin n) :
    secondMoment G T i T = 0 := by
  have h := atTreatment_congr G T 0
    (fun z => scoreAt T i z * scoreAt T T z) (fun _ => 0) (by
      intro z hz
      simp [rootScore, hz])
  unfold secondMoment
  rw [h]
  simp [atTreatment, weighted]

theorem secondMoment_diag (hG : Acyclic G) (i : Fin n) (hi : i ≠ T) :
    secondMoment G T i i = 1 := by
  have h := atTreatment_congr G T 0
    (fun z => scoreAt T i z * scoreAt T i z) (fun _ => 1) (by
      intro z _
      simp [rootScore, hi, bitSign_sq])
  unfold secondMoment
  rw [h]
  exact atTreatment_const G hG T 0 1

theorem secondMoment_rec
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

theorem secondMoment_nonneg (hG : Acyclic G) (i j : Fin n) :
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

theorem secondMoment_pos (hG : Acyclic G) (q i j : Fin n)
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

noncomputable abbrev doAt (t : Fin 2) (z : Fin n → Fin 2) : ℝ :=
  (signalModel G T).doJoint {T} (fun _ => t) z

theorem mass_of_sign (v w : Fin 2) :
    (if v = w then (1 : ℝ) else 0) =
      (1 + bitSign v * bitSign w) / 2 := by
  have h : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
  rcases h v with rfl | rfl <;> rcases h w with rfl | rfl <;> norm_num [bitSign]

theorem read_do_marg (t : Fin 2) (S : Finset (Fin n)) (z : Fin n → Fin 2) :
    marg (doAt G T t) S z =
      atTreatment G T t (fun w => if ∀ i ∈ S, w i = z i then 1 else 0) := by
  rw [atTreatment, weighted_do]
  unfold marg
  rw [sum_filter]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> simp

theorem mass_add (t : Fin 2) (f g : (Fin n → Fin 2) → ℝ) :
    atTreatment G T t (fun z => f z + g z) =
      atTreatment G T t f + atTreatment G T t g :=
  weighted_add _ _ _ _ _

theorem mass_mul (t : Fin 2) (c : ℝ) (f : (Fin n → Fin 2) → ℝ) :
    atTreatment G T t (fun z => c * f z) = c * atTreatment G T t f :=
  weighted_mul _ _ _ _ _

theorem do_single (hG : Acyclic G) (t : Fin 2) (i : Fin n) (hi : i ≠ T)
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

theorem do_pair (hG : Acyclic G) (i j : Fin n) (hi : i ≠ T) (hj : j ≠ T)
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

theorem joint_do_at (hroot : G T = ∅) (z : Fin n → Fin 2) :
    (signalModel G T).joint z = (1 / 2) * doAt G T (z T) z := by
  simp only [Model.joint, doAt, Model.doJoint, mem_singleton, forall_eq, ite_true]
  have hm : T ∈ (univ : Finset (Fin n)) := mem_univ T
  have hp := mul_prod_erase (s := univ) (fun i => (signalModel G T).cpt i z (z i)) hm
  rw [← hp, erase_eq]
  simp [signalModel, signal, hroot]

theorem joint_marg_t (hroot : G T = ∅) (S : Finset (Fin n)) (z : Fin n → Fin 2) :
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

theorem joint_marg_mix (hroot : G T = ∅) (S : Finset (Fin n)) (z : Fin n → Fin 2) :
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

theorem obs_cond_signed (hG : Acyclic G) (hroot : G T = ∅)
    (i j : Fin n) (hi : i ≠ T) (hj : j ≠ T) (z : Fin n → Fin 2)
    (hz : z T = 0) :
    cond (signalModel G T).joint {i} {T, j} z =
      (1 + bitSign (z i) * bitSign (z j) * secondMoment G T i j) / 2 := by
  rw [cond, singleton_union, insert_comm i T, joint_marg_t G T hroot,
    joint_marg_t G T hroot, hz, do_pair G T hG i j hi hj,
    do_single G T hG 0 j hj, firstMoment_zero G hG]
  ring

theorem obs_marg_signed (hG : Acyclic G) (hroot : G T = ∅)
    (i : Fin n) (hi : i ≠ T) (z : Fin n → Fin 2) :
    cond (signalModel G T).joint {i} ∅ z =
      (1 + bitSign (z i) * atTreatment G T 1 (scoreAt T i) / 2) / 2 := by
  rw [cond, union_empty, joint_marg_mix G T hroot {i}, joint_marg_mix G T hroot ∅,
    do_single G T hG 0 i hi, do_single G T hG 1 i hi, firstMoment_zero G hG]
  simp only [doAt, marg_empty, Model.sum_doJoint _ hG]
  ring

end

theorem no_out_reaches {n : ℕ} {K : Graph (Fin n)} {t i : Fin n}
    (hout : ∀ j, t ∉ K j) (h : Reaches K t i) : i = t := by
  rcases h.cases_head with h | ⟨j, hj, _⟩
  · exact h.symm
  · exact (hout j hj).elim


theorem bar_reaches_from {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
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


theorem under_reaches_isolate_bar {n : ℕ} {G : Graph (Fin n)}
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
noncomputable def selecting (e : ℝ) (he : |e| ≤ 1) :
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

theorem selecting_do (e : ℝ) (he : |e| ≤ 1) (z w : Fin n → Fin 2) :
    (selecting G T e he).doJoint {T} z w = (signalModel G T).doJoint {T} z w := by
  unfold Model.doJoint
  split_ifs with hw
  · apply prod_congr rfl
    intro i hi
    have hne : i ≠ T := by simpa using (mem_sdiff.mp hi).2
    simp only [selecting, ite_eq_right hne]
  · rfl

def flipBit (v : Fin 2) : Fin 2 := if v = 0 then 1 else 0

theorem flipBit_flipBit (v : Fin 2) : flipBit (flipBit v) = v := by decide +revert

theorem flipBit_sign (v : Fin 2) : bitSign (flipBit v) = -bitSign v := by
  have hh : ∀ w : Fin 2, w = 0 ∨ w = 1 := by decide
  rcases hh v with rfl | rfl <;> norm_num [flipBit, bitSign]

def flipAt (z : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if i = T then z i else flipBit (z i)

theorem flip_involutive : Function.Involutive (flipAt T) := by
  intro z
  funext i
  by_cases hi : i = T <;> simp [flipAt, hi, flipBit_flipBit]

def flipEquiv (T : Fin n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
  ⟨flipAt T, flipAt T, flip_involutive T, flip_involutive T⟩

theorem flip_score (z : Fin n → Fin 2) (hz : z T = 0) (i : Fin n) :
    scoreAt T i (flipAt T z) = -scoreAt T i z := by
  by_cases hi : i = T
  · subst i
    simp [rootScore, flipAt, hz]
  · simp [rootScore, flipAt, hi, flipBit_sign]

theorem flip_signal (z : Fin n → Fin 2) (hz : z T = 0) (i : Fin n) :
    signal G T i (flipAt T z) = -signal G T i z := by
  simp only [signal]
  change gain n * ∑ j ∈ G i, scoreAt T j (flipAt T z) =
    -(gain n * ∑ j ∈ G i, scoreAt T j z)
  simp only [flip_score T z hz, sum_neg_distrib, mul_neg]

theorem flip_do (z : Fin n → Fin 2) :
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

theorem odd_mass_zero (f : (Fin n → Fin 2) → ℝ)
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

noncomputable abbrev selectMoment (i : Fin n) : ℝ :=
  atTreatment G T 0 (fun z => scoreAt T i z * signal G T T z)

theorem selectMoment_sum (i : Fin n) : selectMoment G T i =
    gain n * ∑ j ∈ G T, secondMoment G T i j := by
  unfold selectMoment
  have h (z : Fin n → Fin 2) :
      scoreAt T i z * signal G T T z =
        gain n * ∑ j ∈ G T, scoreAt T i z * scoreAt T j z := by
    rw [signal, ← mul_sum]
    ring
  simp only [h, mass_mul, weighted_sum, atTreatment, secondMoment]

theorem selectMoment_pos (hG : Acyclic G) (i j q : Fin n)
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

theorem secondMoment_zero (hG : Acyclic G) (i j : Fin n)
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

theorem selectMoment_zero (hG : Acyclic G) (i : Fin n)
    (h : ∀ j ∈ G T, ∀ q, Reaches (isolate G T) q i → Reaches (isolate G T) q j → False) :
    selectMoment G T i = 0 := by
  rw [selectMoment_sum]
  have he : ∑ j ∈ G T, secondMoment G T i j = 0 :=
    sum_eq_zero fun j hj => secondMoment_zero G T hG i j (h j hj)
  rw [he, mul_zero]

theorem selectedMarg (e : ℝ) (he : |e| ≤ 1)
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

theorem selectedOdds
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

theorem selectedPair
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

theorem selectedCond (hG : Acyclic G) (e : ℝ) (he : |e| ≤ 1)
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
  · apply (div_eq_div_iff (mul_ne_zero (by norm_num) (div_ne_zero hh (by norm_num))) (mul_ne_zero (by norm_num) hh)).mpr
    ring

theorem selection_den (hG : Acyclic G) (e : ℝ) (he : |e| ≤ 1)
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

end

section

variable {n : ℕ}

theorem common_source_of_not_sep_empty (G : Graph (Fin n)) (i j : Fin n)
    (h : ¬ DSep G {i} {j} ∅) :
    ∃ q, Reaches G q i ∧ Reaches G q j := by
  by_contra hn
  have hf q (hi : Reaches G q i) (hj : Reaches G q j) : False := hn ⟨q, hi, hj⟩
  exact h ⟨sep_dir_empty_of_no_common_source G i j hf,
    sep_dir_empty_of_no_common_source G j i (fun q hj hi => hf q hi hj)⟩

theorem isolate_under_same (G : Graph (Fin n)) (T : Fin n) :
    isolate (under G {T}) T = isolate G T := by
  funext i
  ext j
  by_cases hi : i = T <;> simp [isolate, under, hi]

theorem under_into_t (G : Graph (Fin n)) (hG : Acyclic G)
    (T q : Fin n) (h : Reaches G q T) : Reaches (under G {T}) q T :=
  reach_cut_out h (fun _ hP => mem_parent_no_reverse hG hP)

theorem isolate_to_under (G : Graph (Fin n)) (T : Fin n) :
    (isolate G T).Sub (under G {T}) := by
  intro i j h
  by_cases hi : i = T
  · simp [isolate, hi] at h
  · simpa [isolate, under, hi] using h

theorem selectMoment_of_source (K : Graph (Fin n)) (hK : Acyclic K)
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

variable {n : ℕ}

theorem isolate_of_no_forward {K : Graph (Fin n)} {u v w : Fin n}
    (h : Reaches K u v) (hn : ¬ Reaches K w v) : Reaches (isolate K w) u v := by
  rcases reaches_isolate_or_through (v := w) h with h | ⟨_, h⟩
  · exact h
  · exact (hn h).elim

theorem acyclic_subgraph {G H : Graph (Fin n)} (hG : Acyclic G)
    (hH : H.Sub G) : Acyclic H := by
  obtain ⟨rk, hrk⟩ := hG
  exact ⟨rk, fun i j hj => hrk i j (hH i hj)⟩

theorem moment_pos_of_source {H : Graph (Fin n)} (hH : Acyclic H)
    {T X Y q : Fin n} (hout : ∀ i, T ∉ H i) (hx : X ≠ T) (hy : Y ≠ T)
    (hqx : Reaches H q X) (hqy : Reaches H q Y) :
    0 < secondMoment H T X Y :=
  secondMoment_pos H T hH q X Y hx hy
    (isolate_of_no_forward hqx (fun h => hx (no_out_reaches hout h)))
    (isolate_of_no_forward hqy (fun h => hy (no_out_reaches hout h)))

theorem moment_zero_of_no_source {H : Graph (Fin n)} (hH : Acyclic H)
    (T X Y : Fin n) (hn : ∀ q, Reaches H q X → Reaches H q Y → False) :
    secondMoment H T X Y = 0 :=
  secondMoment_zero H T hH X Y (fun q hx hy =>
    hn q (reaches_sub (isolate_sub H T) hx) (reaches_sub (isolate_sub H T) hy))

end

theorem sep_from_summed_child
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

theorem secondMoment_lt_one (G : Graph (Fin n)) (hG : Acyclic G)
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

theorem treatment_relay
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

end

/-- Adding T to the conditioning set adds ancestral vertices to the
moral graph. Their only possible attachment to the former graph is B. -/
theorem extend_outcome_separation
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


section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem paClosed (G : Graph ι) (S : Finset ι)
    {i : ι} (hi : i ∈ ancestors G S) : G i ⊆ ancestors G S := by
  intro j hj
  have h : addParents G (ancestors G S) = ancestors G S :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  rw [← h]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

theorem ancSelf (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  subset_iterate_finset (addParents G) (fun _ => subset_union_left) _ _

theorem marginalAnc (hG : Acyclic G) (M : Model G V) {A : Finset ι}
    (hA : ∀ i ∈ A, G i ⊆ A) {S : Finset ι} (hs : S ⊆ A) (x : ∀ i, V i) :
    marg M.joint S x = ∑ z ∈ off (A \ S) x, ∏ i ∈ A, M.cpt i z (z i) := by
  obtain ⟨r, hr⟩ := hG
  have drop (U : Finset ι) (hu : A ⊆ U) :
      (∑ z ∈ off (U \ S) x, ∏ i ∈ U, M.cpt i z (z i)) =
      ∑ z ∈ off (A \ S) x, ∏ i ∈ A, M.cpt i z (z i) := by
    induction U using Finset.strongInduction with
    | H U ih =>
      by_cases he : U = A
      · rw [he]
      obtain ⟨i, hi, hi'⟩ := (ssubset_iff_of_subset hu).mp (ssubset_of_subset_of_ne hu (Ne.symm he))
      obtain ⟨m, hm, hmax⟩ := (U \ A).exists_max_image r ⟨i, mem_sdiff.mpr ⟨hi, hi'⟩⟩
      obtain ⟨hmU, hmA⟩ := mem_sdiff.mp hm
      have hchild (j) (hj : j ∈ U) : m ∉ G j := by
        intro h
        have hjA : j ∉ A := fun e => hmA (hA j e h)
        exact (not_lt_of_ge (hmax j (mem_sdiff.mpr ⟨hj,hjA⟩))) (hr j m h)
      have hsub : A ⊆ U.erase m := fun j hj =>
        mem_erase.mpr ⟨fun e => hmA (e ▸ hj), hu hj⟩
      have hmem : m ∈ U \ S := mem_sdiff.mpr ⟨hmU,fun h => hmA (hs h)⟩
      have her : (U \ S).erase m = U.erase m \ S := by
        ext; simp [and_assoc]
      rw [← ih _ (erase_ssubset hmU) hsub, ← insert_erase hmem,
        sum_off_insert (notMem_erase _ _), her]
      refine sum_congr rfl fun z _ => ?_
      calc
        _ = ∑ u : V m, M.cpt m z u * ∏ j ∈ U.erase m, M.cpt j z (z j) := by
          refine sum_congr rfl fun u _ => ?_
          have localEq (j) (hj : j ∈ U) : M.cpt j (Function.update z m u) = M.cpt j z :=
            M.local_ j _ _ fun k hk =>
              Function.update_of_ne (by rintro rfl; exact hchild j hj hk) _ _
          conv_lhs => arg 1; rw [← insert_erase hmU]
          rw [prod_insert (notMem_erase _ _), Function.update_self, localEq m hmU]
          congr 1
          exact prod_congr rfl fun j hj => by
            rw [Function.update_of_ne (ne_of_mem_erase hj), localEq j (mem_of_mem_erase hj)]
        _ = _ := by rw [← sum_mul, M.norm, one_mul]
  rw [← drop univ (subset_univ A)]
  unfold marg Model.joint
  congr 1
  ext; simp [off]

theorem massPos (M : Model G V) (S : Finset ι) (x : ∀ i, V i) :
    marg M.joint S x ≠ 0 := by
  have h (z : ∀ i, V i) : 0 < M.joint z := prod_pos fun i _ => M.pos i z _
  exact (marg_pos (fun z => (h z).le) S (h x)).ne'

set_option maxHeartbeats 1000000 in
theorem markov (hG : Acyclic G) (M : Model G V) {X Y Z : Finset ι}
    (h : DSep G X Y Z) (x : ∀ i, V i) :
    cond M.joint X (Y ∪ Z) x = cond M.joint X Z x := by
  let A := ancestors G (X ∪ Y ∪ Z)
  let R := (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)
  have hR : X \ Z ⊆ R :=
    subset_iterate_finset (addNeighbours G A Z) (fun _ => subset_union_left) _ _
  have hd : Disjoint R (Y \ Z) := h.1
  have hcl : addNeighbours G A Z R = R :=
    iterate_finset_fixed _ (fun _ => subset_union_left) _
  have hpa : ∀ i ∈ A, G i ⊆ A := fun _ => paClosed G _
  have hadj {i j : ι} (hi : i ∈ R) (hj : j ∉ Z) (e : moralAdj G A i j) : j ∈ R := by
    rw [← hcl]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, e⟩)
  let mix (u v : ∀ i, V i) := fun i => if i ∈ R then u i else v i
  let sw (p : (∀ i, V i) × (∀ i, V i)) := (mix p.1 p.2, mix p.2 p.1)
  have inv (p) : sw (sw p) = p := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ R <;> simp [sw, mix, hi]
  have he {S} {u : ∀ i, V i} (hu : u ∈ off (A \ S) x) (i) (hi : i ∉ A ∨ i ∈ S) :
      u i = x i := (mem_filter.mp hu).2 i (by simp only [mem_sdiff]; tauto)
  have hsub : X ∪ Y ∪ Z ⊆ A := ancSelf _ _
  unfold cond
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _), ← union_assoc,
    marginalAnc hG M hpa hsub, marginalAnc hG M hpa (show Z ⊆ A from subset_union_right.trans hsub),
    marginalAnc hG M hpa (show X ∪ Z ⊆ A from union_subset
      (subset_union_left.trans (subset_union_left.trans hsub)) (subset_union_right.trans hsub)),
    marginalAnc hG M hpa (show Y ∪ Z ⊆ A from union_subset
      (subset_union_right.trans (subset_union_left.trans hsub)) (subset_union_right.trans hsub)),
    sum_mul_sum, sum_mul_sum, ← sum_product', ← sum_product']
  refine sum_nbij' sw sw ?_ ?_ (fun p _ => inv p) (fun p _ => inv p) ?_
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    apply mem_product.mpr
    constructor <;> refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    · change mix u v i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hu; simp only [mem_union]; tauto
      · apply he hv
        by_contra hn
        exact ‹i ∉ R› (hR (mem_sdiff.mpr (by tauto)))
    · change mix v u i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hv
        by_contra hn
        exact disjoint_left.mp hd ‹i ∈ R› (mem_sdiff.mpr (by tauto))
      · apply he hu; simp only [mem_union]; tauto
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    apply mem_product.mpr
    constructor <;> refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    · change mix u v i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hu
        by_contra hn
        simp only [mem_union] at hn
        exact disjoint_left.mp hd ‹i ∈ R› (mem_sdiff.mpr (by tauto))
      · apply he hv
        by_contra hn
        simp only [mem_union] at hn
        exact ‹i ∉ R› (hR (mem_sdiff.mpr (by tauto)))
    · change mix v u i = _
      simp only [mix, mem_sdiff, mem_union] at hi ⊢
      split
      · apply he hv; simp only [mem_union]; tauto
      · apply he hu; simp only [mem_union]; tauto
  · rintro ⟨u,v⟩ hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    have hz (i) (hi : i ∈ Z) : u i = v i :=
      (he hu i (Or.inr (mem_union_right _ hi))).trans (he hv i (Or.inr hi)).symm
    dsimp only [sw]
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i hi => ?_
    have eq (a b c : ∀ i, V i) (e : ∀ j ∈ insert i (G i), mix a b j = c j) :
        M.cpt i (mix a b) (mix a b i) = M.cpt i c (c i) := by
      rw [e i (mem_insert_self _ _), M.local_ i _ c (fun j hj => e j (mem_insert_of_mem hj))]
    by_cases hl : ∃ j ∈ insert i (G i), j ∈ R ∧ j ∉ Z
    · obtain ⟨j,hj,hjr,_⟩ := hl
      have reach (k) (hk : k ∈ insert i (G i)) (hkz : k ∉ Z) : k ∈ R := by
        rcases mem_insert.mp hj with rfl | hj
        · rcases mem_insert.mp hk with rfl | hk
          · exact hjr
          · exact hadj hjr hkz ⟨hi,hpa _ hi hk,Or.inl hk⟩
        · rcases mem_insert.mp hk with rfl | hk
          · exact hadj hjr hkz ⟨hpa _ hi hj,hi,Or.inr (Or.inl hj)⟩
          · exact hadj hjr hkz ⟨hpa _ hi hj,hpa _ hi hk,Or.inr (Or.inr ⟨i,hi,hj,hk⟩)⟩
      rw [eq u v u, eq v u v] <;> intro k hk <;> by_cases h : k ∈ Z
      all_goals first | simp [mix, hz _ h] | simp [mix, reach k hk h]
    · rw [eq u v v, eq v u u, mul_comm] <;> intro k hk <;> by_cases h : k ∈ Z
      all_goals first | simp [mix, hz _ h] | simp [mix, show k ∉ R from fun h' => hl ⟨k,hk,h',h⟩]

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem condEq (f : (∀ j, V j) → ℝ) {U W : Finset ι} {c : ι}
    (hc : c ∉ U ∪ W) (z : ∀ i, V i) (u : V c) :
    cond f U W (Function.update z c u) = cond f U W z :=
  cond_congr f _ _ fun j hj =>
    Function.update_of_ne (show j ≠ c by rintro rfl; exact hc hj) _ _

theorem condChain (M : Model G V) (U W D : Finset ι) (x : ∀ i, V i) :
    cond M.joint (W ∪ U) D x =
    cond M.joint U D x * cond M.joint W (U ∪ D) x := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg _ D _), mul_div_mul_left _ _ (massPos M _ _)]

theorem sumCond (M : Model G V) {A D : Finset ι} {c : ι} (hc : c ∉ A ∪ D)
    (x : ∀ i, V i) :
    (∑ u : V c, cond M.joint (insert c A) D (Function.update x c u)) =
      cond M.joint A D x := by
  have h (u : V c) : marg M.joint D (Function.update x c u) = marg M.joint D x :=
    marg_congr _ D fun j hj => Function.update_of_ne
      (show j ≠ c by rintro rfl; exact hc (mem_union_right _ hj)) _ _
  simp only [cond, insert_union, h, ← sum_div, sum_marg_insert _ hc]

theorem eliminatePair (M : Model G V) {A D Y E : Finset ι} {c : ι}
    (h₁ : c ∉ A ∪ D) (h₂ : c ∉ Y ∪ E)
    (h : (∀ z, cond M.joint Y (insert c E) z = cond M.joint Y E z) ∨
      (∀ z, cond M.joint {c} (A ∪ D) z = cond M.joint {c} E z))
    (x : ∀ i, V i) :
    (∑ u : V c, cond M.joint (insert c A) D (Function.update x c u) *
      cond M.joint Y (insert c E) (Function.update x c u)) =
      cond M.joint A D x * cond M.joint Y E x := by
  rcases h with h|h
  · simp only [h, condEq _ h₂, ← sum_mul, sumCond M h₁]
  · have eq (z : ∀ i, V i) :
        cond M.joint (insert c A) D z * cond M.joint Y (insert c E) z =
        cond M.joint A D z * cond M.joint (insert c Y) E z := by
      have e := condChain M A {c} D z
      have e' := condChain M {c} Y E z
      rw [singleton_union] at e
      rw [union_comm Y, singleton_union, singleton_union] at e'
      rw [e, e', h, mul_assoc]
    simp only [eq, condEq _ h₁, ← mul_sum, sumCond M h₂]

def form (A B : Finset ι) (t y : ι) : SetFormula ι :=
  .sum (A ∪ B) (.mul (.prob A (B ∪ {t})) (.mul (.prob B ∅) (.prob {y} (A ∪ {t}))))

theorem removeA (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (hA : c ∉ A) (hB : c ∉ B) (ht : c ≠ t) (hy : c ≠ y)
    (h : DSep G {y} {c} (A ∪ {t}) ∨ DSep G {c} B (A ∪ {t})) (x : ∀ i, V i) :
    (form (insert c A) B t y).eval M.joint x = (form A B t y).eval M.joint x := by
  simp only [form, SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    insert_union]
  have aux := sum_off_insert (show c ∉ A ∪ B by simp [hA,hB]) (V := V) x
  unfold off at aux
  rw [aux]
  refine sum_congr rfl fun z _ => ?_
  have hh := eliminatePair M (A := A) (D := B ∪ {t}) (Y := {y}) (E := A ∪ {t})
    (c := c) (by simp [hA,hB,ht]) (by simp [hA,ht,hy])
  have hb (u : V c) := condEq M.joint (U := B) (W := ∅) (c := c) (by simp [hB]) z u
  have e (a b : ℝ) : a * (cond M.joint B ∅ z * b) = cond M.joint B ∅ z * (a * b) := mul_left_comm _ _ _
  simp only [hb, e, ← mul_sum]
  refine congrArg (cond M.joint B ∅ z * ·) (hh ?_ z)
  rcases h with h|h
  · left; intro w; simpa only [singleton_union] using markov hG M h w
  · right; intro w; rw [← union_assoc, union_comm A B, union_assoc]
    exact markov hG M h w

theorem removeB (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (hA : c ∉ A) (hB : c ∉ B) (ht : c ≠ t) (hy : c ≠ y)
    (h : DSep G {t} {c} B ∨ DSep G A {c} (B ∪ {t})) (x : ∀ i, V i) :
    (form A (insert c B) t y).eval M.joint x = (form A B t y).eval M.joint x := by
  simp only [form, SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob,
    insert_union, union_insert]
  have aux := sum_off_insert (show c ∉ A ∪ B by simp [hA,hB]) (V := V) x
  unfold off at aux
  rw [aux]
  refine sum_congr rfl fun z _ => ?_
  have hh := eliminatePair M (A := B) (D := ∅) (Y := A) (E := B ∪ {t})
    (c := c) (by simp [hB]) (by simp [hA,hB,ht])
  have hy' (u : V c) := condEq M.joint (U := {y}) (W := A ∪ {t}) (c := c) (by simp [hA,ht,hy]) z u
  have e (a b : ℝ) : a * (b * cond M.joint {y} (A ∪ {t}) z) = b * a * cond M.joint {y} (A ∪ {t}) z := by ring
  simp only [hy', e, ← sum_mul]
  refine congrArg (· * cond M.joint {y} (A ∪ {t}) z) (hh ?_ z)
  rcases h with h|h
  · right; intro w; rw [union_empty, union_comm B]; exact (markov hG M h.symm w).symm
  · left; intro w; simpa only [singleton_union] using markov hG M h w

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

def canA (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) (v : Fin n) :=
  DSep G {y} {v} (A.erase v ∪ {t}) ∨ DSep G {v} B (A.erase v ∪ {t})

def canB (G : Graph (Fin n)) (t : Fin n) (A B : Finset (Fin n)) (v : Fin n) :=
  DSep G {t} {v} (B.erase v) ∨ DSep G A {v} (B.erase v ∪ {t})

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem sepEmpty (G : Graph (Fin n)) (X Z : Finset (Fin n)) :
    DSep G X ∅ Z := by
  constructor
  · simp [DSepDir]
  · have hh (A) : (addNeighbours G A Z)^[n] ∅ = ∅ :=
      Function.iterate_fixed (by simp [addNeighbours]) _
    simp [DSepDir, hh]

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem noObsBias (hG : Acyclic G) (hy : y ≠ t)
    (hv : ∀ (M : Model G fun _ => Fin 2) (x : Fin n → Fin 2),
      cond M.joint {y} {t} x = M.effect t y x) :
    DSep (under G {t}) {t} {y} ∅ := by
  by_contra hn
  let K := under G {t}
  have hK : K.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hk := acyclic_subgraph hG hK
  have ho (i) : t ∉ K i := by simp [K, under]
  obtain ⟨q,ht,hq⟩ := common_source_of_not_sep_empty K t y hn
  have hp := selectMoment_of_source K hk t y q hy ho ht hq
  let x : Fin n → Fin 2 := fun _ => 0
  have h1 : |(1:ℝ)| ≤ 1 := by norm_num
  let M := selecting K t 1 h1
  have h := hv (M.lift hK) x
  change cond M.joint {y} {t} x = M.effect t y x at h
  have heff : M.effect t y x = 1/2 := by
    change marg (M.doJoint {t} x) {y} x = _
    have he : M.doJoint {t} x = (signalModel K t).doJoint {t} x :=
      funext fun w => selecting_do K t 1 h1 x w
    rw [he]
    change marg (doAt K t 0) {y} x = _
    rw [do_single K t hk 0 y hy, firstMoment_zero K hk]
    ring
  have he (v : Fin 2) :
      marg M.joint (insert y {t}) (Function.update x y v) =
      (1 / 2) * ((1 + bitSign v * (1 * selectMoment K t y)) / 2) := by
    rw [Finset.pair_comm, selectedMarg K t 1 h1 _ _ (by simp [Function.update_of_ne hy.symm, x])]
    simp only [mem_singleton, forall_eq]
    rw [selectedOdds K t hk 1 y hy, Function.update_self]
  have hmass := sum_marg_insert M.joint (show y ∉ ({t} : Finset _) by simp [hy]) x
  simp only [Fin.sum_univ_two, he] at hmass
  have hz := he 0
  rw [show Function.update x y 0 = x from Function.update_eq_self _ _] at hz
  rw [heff, cond, singleton_union, hz, ← hmass] at h
  norm_num [bitSign] at h
  have hd : (1 / 2 : ℝ) * ((1 + -selectMoment K t y) / 2) +
      1 / 2 * ((1 + selectMoment K t y) / 2) = 1 / 2 := by ring
  rw [hd] at h
  linarith

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

def Detached (G : Graph (Fin n)) (v : Fin n) : Prop := G v = ∅ ∧ ∀ j, v ∉ G j

theorem sepDetached {v u : Fin n} (h : Detached G v) (hne : u ≠ v)
    {Z : Finset (Fin n)} (hu : u ∉ Z) (hv : v ∉ Z) : DSep G {u} {v} Z := by
  have he {S : Finset (Fin n)} {i j} (e : moralAdj G S i j) : i ≠ v ∧ j ≠ v := by
    rcases e.2.2 with hj|hi|⟨w,_,hi,hj⟩
    · exact ⟨by rintro rfl; simp [h.1] at hj, fun e => h.2 _ (e ▸ hj)⟩
    · exact ⟨fun e => h.2 _ (e ▸ hi), by rintro rfl; simp [h.1] at hi⟩
    · exact ⟨fun e => h.2 _ (e ▸ hi), fun e => h.2 _ (e ▸ hj)⟩
  exact ⟨sep_dir_of_closed G u v Z hu hv (· ≠ v) hne (fun h => h rfl)
      (fun _ _ _ _ _ e => (he e).2),
    sep_dir_of_closed G v u Z hv hu (· = v) rfl hne
      (fun _ _ hi _ _ e => ((he e).1 hi).elim)⟩

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem sepMoveDir {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι} {X Y Z U V W : Finset ι}
    (h : DSepDir G X Y Z)
    (he : U ∪ V ∪ W = X ∪ Y ∪ Z)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hw : Z ⊆ W) : DSepDir G U V W := by
  unfold DSepDir
  rw [he]
  let A := ancestors G (X ∪ Y ∪ Z)
  let L := (addNeighbours G A Z)^[Fintype.card ι] (X \ Z)
  have hL : addNeighbours G A Z L = L := iterate_finset_fixed _ (fun _ => subset_union_left) _
  have hs (k : ℕ) : (addNeighbours G A W)^[k] (U \ W) ⊆ L := by
    induction k with
    | zero =>
      have hi : X \ Z ⊆ L := subset_iterate_finset (addNeighbours G A Z)
        (fun _ => subset_union_left) _ _
      exact fun j hj => hi (mem_sdiff.mpr ⟨hu (mem_sdiff.mp hj).1,fun e => (mem_sdiff.mp hj).2 (hw e)⟩)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact ih hi
      obtain ⟨hiW,j,hj,he⟩ := (mem_filter.mp hi).2
      rw [← hL]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun e => hiW (hw e), j, ih hj, he⟩)
  exact Disjoint.mono (hs _) (fun _ hj => mem_sdiff.mpr
    ⟨hv (mem_sdiff.mp hj).1, fun e => (mem_sdiff.mp hj).2 (hw e)⟩) h

theorem sepMove {X Y Z : Finset (Fin n)} (h : DSep G X Y Z) {v : Fin n} (hv : v ∈ Y) :
    DSep G X {v} (Y.erase v ∪ Z) := by
  have he : X ∪ {v} ∪ (Y.erase v ∪ Z) = X ∪ Y ∪ Z := by
    rw [← union_assoc, union_assoc X, singleton_union, insert_erase hv]
  have hr : ({v} : Finset (Fin n)) ∪ X ∪ (Y.erase v ∪ Z) = Y ∪ X ∪ Z := by
    rw [union_comm _ X, he, union_comm X Y]
  exact ⟨sepMoveDir h.1 he Subset.rfl (singleton_subset_iff.mpr hv) subset_union_right,
    sepMoveDir h.2 hr (singleton_subset_iff.mpr hv) Subset.rfl subset_union_right⟩

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem transferDir {G H : Graph ι} {X Y Z : Finset ι}
    (h : DSepDir H X Y Z)
    (ht : ∀ i j, i ∉ Z → j ∉ Z →
      moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → moralAdj H (ancestors H (X ∪ Y ∪ Z)) i j) :
    DSepDir G X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  let B := ancestors H (X ∪ Y ∪ Z)
  let S := X \ Z
  let L := (addNeighbours H B Z)^[Fintype.card ι] S
  have hL : addNeighbours H B Z L = L := iterate_finset_fixed _ (fun _ => subset_union_left) _
  have hi : S ⊆ L := subset_iterate_finset (addNeighbours H B Z) (fun _ => subset_union_left) _ _
  have aux (k : ℕ) : ∀ i ∈ (addNeighbours G A Z)^[k] S, i ∈ L ∧ i ∉ Z := by
    induction k with
    | zero => exact fun i hii => ⟨hi hii,(mem_sdiff.mp hii).2⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hii
      rcases mem_union.mp hii with hii|hii
      · exact ih i hii
      obtain ⟨hz,j,hj,e⟩ := (mem_filter.mp hii).2
      refine ⟨?_,hz⟩
      rw [← hL]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hz,j,(ih j hj).1,
        ht j i (ih j hj).2 hz e⟩)
  change Disjoint ((addNeighbours G A Z)^[Fintype.card ι] S) (Y \ Z)
  change Disjoint L (Y \ Z) at h
  exact Disjoint.mono_left (fun i hii => (aux (Fintype.card ι) i hii).1) h

theorem transferSep {G H : Graph ι} {X Y Z : Finset ι}
    (h : DSep H X Y Z)
    (ht : ∀ i j, i ∉ Z → j ∉ Z →
      moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → moralAdj H (ancestors H (X ∪ Y ∪ Z)) i j) :
    DSep G X Y Z := by
  refine ⟨transferDir h.1 ht, transferDir h.2 ?_⟩
  rw [union_comm Y X]
  exact ht

theorem ancCut {G : Graph ι} {S : Finset ι} {t : ι}
    (h : t ∈ S ∨ t ∉ ancestors G S) :
    ancestors G S ⊆ ancestors (under G {t}) S := by
  intro i hi
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hi
  rcases reaches_isolate_or_through (v := t) p with h'|⟨p',p''⟩
  · apply anc_iff_reaches.mpr
    refine ⟨w,hw,reaches_sub ?_ h'⟩
    intro j k hk
    by_cases hj : j = t
    · simp [isolate,hj] at hk
    · simpa only [isolate,hj,ite_false,under] using hk
  · have ht := h.resolve_right (fun hn => hn (anc_iff_reaches.mpr ⟨w,hw,p''⟩))
    suffices ∀ q, Reaches G q t → Reaches (under G {t}) q t from
      anc_iff_reaches.mpr ⟨t,ht,this i p'⟩
    intro q pq
    induction pq using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b e _ ih =>
      by_cases ha : a = t
      · subst a; exact .refl
      · exact ih.head (mem_sdiff.mpr ⟨e,by simp [ha]⟩)

theorem uncutCond {G : Graph ι} {t : ι} {X Y Z : Finset ι}
    (ht : t ∈ Z) (h : DSep (under G {t}) X Y Z) : DSep G X Y Z := by
  have hm := ancCut (G := G) (t := t) (S := X ∪ Y ∪ Z) (Or.inl (mem_union_right _ ht))
  apply transferSep h
  intro i j hi hj e
  have hi' : i ∉ ({t} : Finset ι) := by simp; rintro rfl; exact hi ht
  have hj' : j ∉ ({t} : Finset ι) := by simp; rintro rfl; exact hj ht
  refine ⟨hm e.1, hm e.2.1, ?_⟩
  rcases e.2.2 with p|p|⟨k,hk,p,q⟩
  · exact Or.inl (mem_sdiff.mpr ⟨p,hj'⟩)
  · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨p,hi'⟩))
  · exact Or.inr (Or.inr ⟨k,hm hk,mem_sdiff.mpr ⟨p,hi'⟩,mem_sdiff.mpr ⟨q,hj'⟩⟩)

theorem uncutTreatment {G : Graph ι} (hg : Acyclic G) {t : ι} {Y Z : Finset ι}
    (ht : t ∉ ancestors G (Y ∪ Z))
    (h : DSep (under G {t}) {t} Y Z) : DSep G {t} Y Z := by
  let U := ({t} : Finset ι) ∪ Y ∪ Z
  have hm := ancCut (G := G) (t := t) (S := U) (Or.inl (by simp [U]))
  have hsub (i) (hi : i ∈ ancestors G U) : G i ⊆ under G {t} i := by
    intro j hj
    refine mem_sdiff.mpr ⟨hj,?_⟩
    rw [mem_singleton]
    rintro rfl
    obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hi
    rcases mem_union.mp hw with hw|hw
    · rcases mem_union.mp hw with hw|hw
      · obtain rfl := mem_singleton.mp hw
        exact mem_parent_no_reverse hg hj p
      · exact ht (anc_iff_reaches.mpr ⟨w,mem_union_left _ hw,p.head hj⟩)
    · exact ht (anc_iff_reaches.mpr ⟨w,mem_union_right _ hw,p.head hj⟩)
  apply transferSep h
  intro i j _ _ e
  refine ⟨hm e.1, hm e.2.1, ?_⟩
  rcases e.2.2 with p|p|⟨k,hk,p,q⟩
  · exact Or.inl (hsub i e.1 p)
  · exact Or.inr (Or.inl (hsub j e.2.1 p))
  · exact Or.inr (Or.inr ⟨k,hm hk,hsub k hk p,hsub k hk q⟩)

end

section
variable {n : ℕ} {G H : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

def edgeCount (G : Graph (Fin n)) := ∑ i, (G i).card

theorem edgeStrict (h : H.Sub G) (hne : H ≠ G) : edgeCount H < edgeCount G := by
  apply sum_lt_sum (fun i _ => card_le_card (h i))
  by_contra hn
  apply hne
  funext i
  by_contra hi
  exact hn ⟨i, mem_univ i, card_lt_card (ssubset_of_subset_of_ne (h i) hi)⟩

end

section
def Bdd (f : ℝ → ℝ) : Prop := ∃ c : ℝ, ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |f s| ≤ c

theorem bddConst (c : ℝ) : Bdd (fun _ => c) := ⟨|c|, fun _ _ _ => le_rfl⟩

theorem bddId : Bdd (fun s => s) := ⟨1, fun s h e => by rwa [abs_of_nonneg h]⟩

theorem Bdd.plus {f g : ℝ → ℝ} (hf : Bdd f) (hg : Bdd g) :
    Bdd (fun s => f s + g s) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun s h e => (abs_add_le _ _).trans (add_le_add (ha s h e) (hb s h e))⟩

theorem Bdd.times {f g : ℝ → ℝ} (hf : Bdd f) (hg : Bdd g) :
    Bdd (fun s => f s * g s) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a*b,fun s h e => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha s h e) (hb s h e) (abs_nonneg _) ((abs_nonneg _).trans (ha s h e))

def Expansion (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ r : ℝ → ℝ, Bdd r ∧ ∀ s, 0 ≤ s → s ≤ 1 → f s = a + s * (b + s * r s)

theorem Expansion.prod {f g : ℝ → ℝ} {a b c d : ℝ}
    (hf : Expansion f a b) (hg : Expansion g c d) :
    Expansion (fun s => f s * g s) (a*c) (b*c+a*d) := by
  obtain ⟨r,hr,er⟩ := hf
  obtain ⟨u,hu,eu⟩ := hg
  refine ⟨_, ((hr.times (bddConst c)).plus ((bddConst a).times hu)).plus
    (((bddConst b).plus (bddId.times hr)).times ((bddConst d).plus (bddId.times hu))), ?_⟩
  intro s h e
  dsimp only
  rw [er s h e, eu s h e]
  ring

theorem Expansion.sum {κ : Type*} (S : Finset κ)
    {f : ℝ → κ → ℝ} {a b : κ → ℝ}
    (h : ∀ i ∈ S, Expansion (fun s => f s i) (a i) (b i)) :
    Expansion (fun s => ∑ i ∈ S, f s i) (∑ i ∈ S,a i) (∑ i ∈ S,b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨_,bddConst 0,by simp⟩
  | @insert i S hi ih =>
    obtain ⟨r,hr,er⟩ := h i (mem_insert_self _ _)
    obtain ⟨u,hu,eu⟩ := ih (fun j hj => h j (mem_insert_of_mem hj))
    refine ⟨_,hr.plus hu,?_⟩
    intro s hs he
    simp only [sum_insert hi,er s hs he,eu s hs he]
    ring

theorem Expansion.flat {f : ℝ → ℝ} {a b : ℝ} (hf : Expansion f a b)
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → f s = a) : b = 0 := by
  obtain ⟨r,⟨c,hc⟩,er⟩ := hf
  have hc0 : 0 < c + 1 := by linarith [(abs_nonneg _).trans (hc 0 le_rfl (by norm_num))]
  by_contra hn
  let s := min 1 (|b| / (c + 1))
  have hs : 0 < s := lt_min zero_lt_one (div_pos (abs_pos.mpr hn) hc0)
  have he : s ≤ 1 := min_le_left _ _
  have hb : s * (c + 1) ≤ |b| := (le_div_iff₀ hc0).mp (min_le_right _ _)
  have e := er s hs.le he
  rw [h s hs.le he, eq_comm, add_eq_left, mul_eq_zero] at e
  have he' := eq_neg_of_add_eq_zero_left (e.resolve_left hs.ne')
  have hle : |b| ≤ s*c := by
    rw [he',abs_neg,abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (hc s hs.le he) hs.le
  linarith

def blend (s a b : ℝ) : ℝ := (1-s)*a + s*b

theorem ratioExpand (a b c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    Expansion (fun s => blend s a b / blend s c d) (a / c)
      (a / c * (b / a - d / c)) ∨ a = 0 := by
  by_cases ha : a = 0
  · exact Or.inr ha
  left
  have lo (s : ℝ) (h : 0 ≤ s) (e : s ≤ 1) : min c d ≤ blend s c d := by
    unfold blend
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left c d) (sub_nonneg.mpr e),
      mul_le_mul_of_nonneg_left (min_le_right c d) h]
  have hm := lt_min hc hd
  let v := a / c * (b / a - d / c)
  have hv : v * c = b - a / c * d := by
    unfold v
    rw [mul_sub,sub_mul,mul_comm (a/c) (b/a),mul_assoc,div_mul_cancel₀ _ hc.ne',
      div_mul_cancel₀ _ ha, mul_assoc, div_mul_cancel₀ _ hc.ne']
  have hh : Bdd (fun s => (blend s c d)⁻¹) := by
    refine ⟨(min c d)⁻¹,fun s h e => ?_⟩
    rw [abs_of_pos (inv_pos.mpr (hm.trans_le (lo s h e)))]
    exact one_div_le_one_div_of_le hm (lo s h e) |>.trans_eq (one_div _) |>.trans' (one_div _).symm.le
  refine ⟨_, (bddConst (v * (c-d))).times hh, ?_⟩
  intro s h e
  have hn := (hm.trans_le (lo s h e)).ne'
  change blend s a b / blend s c d = a/c + s * (v + s * (v * (c-d) * (blend s c d)⁻¹))
  apply (div_eq_iff hn).mpr
  rw [add_mul, mul_assoc s, add_mul, mul_assoc s (v * (c-d) * _), mul_assoc (v * (c-d)),
    inv_mul_cancel₀ hn, mul_one]
  unfold blend
  have ha' := congrArg (fun x : ℝ => (1-s)*x) (div_mul_cancel₀ a hc.ne')
  have hb' := congrArg (fun x : ℝ => s*x) hv
  linarith only [ha', hb']

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

noncomputable def weight (M : Model G V) (A B : Finset ι) (t y : ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint A (B ∪ {t}) z * (cond M.joint B ∅ z * cond M.joint {y} (A ∪ {t}) z)

noncomputable def relative (M N : Model G V) (S : Finset ι) (z : ∀ i, V i) : ℝ :=
  marg N.joint S z / marg M.joint S z

theorem margBlend (P Q : (∀ i, V i) → ℝ) (s : ℝ) (S : Finset ι) (z : ∀ i, V i) :
    marg (fun w => blend s (P w) (Q w)) S z = blend s (marg P S z) (marg Q S z) := by
  simp only [marg,blend,sum_add_distrib,mul_sum]

theorem condExpand (M N : Model G V) (U W : Finset ι) (z : ∀ i, V i) :
    Expansion (fun s => cond (fun w => blend s (M.joint w) (N.joint w)) U W z)
      (cond M.joint U W z)
      (cond M.joint U W z * (relative M N (U ∪ W) z - relative M N W z)) := by
  have h (K : Model G V) : 0 < marg K.joint W z :=
    marg_pos (fun w => (prod_pos (fun i _ => K.pos i w (w i))).le) W
      (prod_pos (fun i _ => K.pos i z (z i)))
  simp only [cond, margBlend, relative]
  exact (ratioExpand _ _ _ _ (h M) (h N)).resolve_right (massPos M _ z)

def mixedTable (M N : Model G V) (t : ι) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) :
    Model G V where
  cpt i z v := if i = t then blend s (M.cpt i z v) (N.cpt i z v) else M.cpt i z v
  local_ i z w eq := by rw [M.local_ i z w eq,N.local_ i z w eq]
  pos i z v := by
    split
    · unfold blend
      by_cases h : s = 0
      · simpa [h] using M.pos i z v
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he) (M.pos i z v).le)
          (mul_pos (lt_of_le_of_ne hs (Ne.symm h)) (N.pos i z v))
    · exact M.pos i z v
  norm i z := by
    by_cases h : i = t
    · simp only [h, ite_true, blend, sum_add_distrib, ← mul_sum, M.norm, N.norm]
      ring
    · simp [h,M.norm]

theorem mixedLaw (M N : Model G V) (t : ι) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1)
    (hn : ∀ i, i ≠ t → M.cpt i = N.cpt i) :
    (mixedTable M N t s hs he).joint = fun z => blend s (M.joint z) (N.joint z) := by
  funext z
  let L := mixedTable M N t s hs he
  let rest (K : Model G V) := ∏ i ∈ univ.erase t, K.cpt i z (z i)
  have e (K : Model G V) : K.joint z = K.cpt t z (z t) * rest K :=
    (mul_prod_erase _ (fun i => K.cpt i z (z i)) (mem_univ t)).symm
  have hm : rest L = rest M := prod_congr rfl fun i hi => by simp [L,mixedTable,ne_of_mem_erase hi]
  have hn' : rest N = rest M := prod_congr rfl fun i hi => by rw [hn i (ne_of_mem_erase hi)]
  change L.joint z = _
  rw [e L,e M,e N,hm,hn']
  simp only [L,mixedTable,ite_true,blend]
  ring

theorem mixedDo (M N : Model G V) (t : ι) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1)
    (x : ∀ i, V i) : (mixedTable M N t s hs he).doJoint {t} x = M.doJoint {t} x := by
  funext z
  unfold Model.doJoint
  split
  · refine prod_congr rfl fun i hi => ?_
    have h : i ≠ t := by simpa using (mem_sdiff.mp hi).2
    simp [mixedTable,h]
  · rfl

/-- A first-order constraint for every replacement of the treatment table.
The coefficients are computed from the two observational laws. -/
theorem responseZero (M N : Model G V) (t y : ι) (A B : Finset ι)
    (hn : ∀ i, i ≠ t → M.cpt i = N.cpt i)
    (hv : SetFormula.Valid G V (form A B t y) t y) (x : ∀ i, V i) :
    (∑ z ∈ off (A ∪ B) x, weight M A B t y z *
      ((relative M N (A ∪ (B ∪ {t})) z - relative M N (B ∪ {t}) z) +
        (relative M N B z - relative M N ∅ z) +
        (relative M N ({y} ∪ (A ∪ {t})) z - relative M N (A ∪ {t}) z))) = 0 := by
  let f (s : ℝ) := fun z => blend s (M.joint z) (N.joint z)
  apply Expansion.flat (f := fun s => (form A B t y).eval (f s) x)
    (a := (form A B t y).eval M.joint x)
  · simp only [form, SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, off]
    apply Expansion.sum
    intro z _
    have e := (condExpand M N A (B ∪ {t}) z).prod
      ((condExpand M N B ∅ z).prod (condExpand M N {y} (A ∪ {t}) z))
    simp only [union_empty] at e
    unfold weight
    convert e using 1
    ring
  · intro s hs he
    unfold f
    rw [← mixedLaw M N t s hs he hn,hv,hv,Model.effect,mixedDo]
    rfl

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem splitSum {A B : Finset ι} (hd : Disjoint A B)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ z ∈ off A x, ∑ w ∈ off B z, f w := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert c B hc ih =>
    obtain ⟨ha,hb⟩ := disjoint_insert_right.mp hd
    rw [union_insert,sum_off_insert (by simp [hc,ha])]
    simp only [ih hb, sum_off_insert hc]

theorem sumMargSet (P : (∀ i, V i) → ℝ) {A B : Finset ι} (h : Disjoint B A) (z : ∀ i, V i) :
    (∑ w ∈ off B z, marg P (B ∪ A) w) = marg P A z := by
  induction B using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert c B hc ih =>
    obtain ⟨ha,hb⟩ := disjoint_insert_left.mp h
    rw [insert_union,sum_off_insert hc]
    simp only [sum_marg_insert P (show c ∉ B ∪ A by simp [ha,hc])]
    exact ih hb

theorem relativeMul (M N : Model G V) (S : Finset ι) (z : ∀ i, V i) :
    marg M.joint S z * relative M N S z = marg N.joint S z := by
  exact mul_div_cancel₀ _ (massPos M _ _)

theorem projectionTest (hG : Acyclic G) (M N : Model G V) (t y : ι) (A B : Finset ι)
    (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B) (hd : Disjoint A B)
    (hn : ∀ i, i ≠ t → M.cpt i = N.cpt i)
    (hb : ∀ z, cond M.joint B {t} z = cond M.joint B ∅ z)
    (he : ∀ z, marg N.joint B z = marg M.joint B z)
    (hv : SetFormula.Valid G V (form A B t y) t y) (x : ∀ i, V i) :
    (∑ z ∈ off (A ∪ B) x, marg M.joint (A ∪ (B ∪ {t})) z *
      cond M.joint {y} (A ∪ {t}) z * relative M N (B ∪ {t}) z) =
    marg N.joint ({y} ∪ {t}) x := by
  let J := A ∪ (B ∪ {t})
  let U := A ∪ {t}
  let W := {y} ∪ U
  let g := cond M.joint {y} U
  let d (z : ∀ i, V i) := relative M N W z - relative M N U z
  have hu : Disjoint B U := by
    have htB := (not_or.mp (mt mem_union.mpr ht)).2
    simp [U,hd.symm,htB]
  have htA : t ∉ A := fun e => ht (mem_union_left _ e)
  have hyA : y ∉ A := fun e => hy (mem_union_left _ e)
  have hj : J = B ∪ U := by simp only [J,U,← union_assoc,union_comm A B]
  have hw (z) : marg M.joint {t} z * weight M A B t y z = marg M.joint J z * g z := by
    unfold weight
    rw [← hb,← mul_assoc (cond M.joint A _ _),mul_comm (cond M.joint A _ _),← condChain]
    unfold cond
    rw [union_assoc,← mul_assoc,mul_div_cancel₀ _ (massPos M _ _)]
    rfl
  have hr (z) (hz : z ∈ off (A ∪ B) x) :
      marg M.joint {t} x = marg M.joint {t} z :=
    marg_congr _ _ fun i hi => by
      obtain rfl := mem_singleton.mp hi
      exact ((mem_filter.mp hz).2 _ ht).symm
  have heq (z) : relative M N B z = 1 := by
    rw [relative,he,div_self (massPos M _ _)]
  have he0 (z) : relative M N ∅ z = 1 := by
    rw [relative,marg_empty,marg_empty,← M.doJoint_empty z, ← N.doJoint_empty z,
      M.sum_doJoint hG,N.sum_doJoint hG,div_one]
  have hconst (z) (w) (hw : w ∈ off B z) : g w = g z ∧ d w = d z := by
    have hyB : y ∉ B := fun e => hy (mem_union_right _ e)
    have hw' : Disjoint B W := by simp [W,hyB,hu]
    have ew (i) (hi : i ∈ W) := (mem_filter.mp hw).2 i (fun e => disjoint_left.mp hw' e hi)
    have eu (i) (hi : i ∈ U) := ew i (mem_union_right _ hi)
    exact ⟨cond_congr _ _ _ ew,by
      unfold d relative
      rw [marg_congr _ _ ew,marg_congr M.joint _ ew,marg_congr _ _ eu,marg_congr M.joint _ eu]⟩
  have hsum :
      (∑ z ∈ off (A ∪ B) x, (marg N.joint J z * g z + marg M.joint J z * g z * d z)) =
      marg N.joint ({y} ∪ {t}) x := by
    rw [splitSum hd, ← sumMargSet N.joint (A := {y} ∪ {t}) (B := A)
      (by simp [htA,hyA]) x]
    refine sum_congr rfl fun z _ => ?_
    have hgz (w) (e : w ∈ off B z) := (hconst z w e).1
    have hdz (w) (e : w ∈ off B z) := (hconst z w e).2
    rw [show A ∪ ({y} ∪ {t}) = W by simp only [W,U,← union_assoc,union_comm A {y}]]
    calc
      _ = ∑ w ∈ off B z, (marg N.joint J w * g z + marg M.joint J w * g z * d z) := by
        exact sum_congr rfl fun w e => by rw [hgz w e,hdz w e]
      _ = marg N.joint W z := by
        rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul, hj,
          sumMargSet _ hu, sumMargSet _ hu]
        have ep : marg M.joint U z * g z = marg M.joint W z :=
          mul_div_cancel₀ _ (massPos M _ _)
        unfold d
        rw [mul_sub]
        have e₁ := congrArg (· * g z) (relativeMul M N U z)
        have e₂ := relativeMul M N W z
        rw [← ep] at e₂
        linarith only [e₁,e₂]
  have hzero := responseZero M N t y A B hn hv x
  have hh := congrArg (marg M.joint {t} x * ·) hzero
  rw [mul_zero,mul_sum] at hh
  rw [← hsum,eq_comm,← sub_eq_zero, ← sum_sub_distrib, ← hh]
  refine sum_congr rfl fun z hz => ?_
  rw [hr z hz,← mul_assoc,hw,heq,he0]
  change marg N.joint J z * g z + marg M.joint J z * g z * d z -
    marg M.joint J z * g z * relative M N (B ∪ {t}) z = _
  rw [← relativeMul M N J z]
  unfold d
  dsimp only [W,U,J,g]
  ring

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem sameMarginSink (hG : Acyclic G) {t : ι} (ho : ∀ i, t ∉ G i)
    (M N : Model G V) (hn : ∀ i, i ≠ t → M.cpt i = N.cpt i)
    (B : Finset ι) (hb : t ∉ B) (z : ∀ i, V i) :
    marg N.joint B z = marg M.joint B z := by
  have h (i) (_ : i ∈ univ.erase t) : G i ⊆ univ.erase t :=
    fun j hj => mem_erase.mpr ⟨fun e => ho i (e ▸ hj),mem_univ _⟩
  have hs : B ⊆ univ.erase t := fun j hj =>
    mem_erase.mpr ⟨fun e => hb (e ▸ hj),mem_univ _⟩
  rw [marginalAnc hG N h hs, marginalAnc hG M h hs]
  exact sum_congr rfl fun w _ => prod_congr rfl fun i hi => by rw [hn i (ne_of_mem_erase hi)]

theorem sepIsolated {t : ι} (ho : ∀ i, t ∉ G i) (hi : G t = ∅)
    {B : Finset ι} (hb : t ∉ B) : DSep G B {t} ∅ := by
  have ne {A : Finset ι} {i j} (e : moralAdj G A i j) : i ≠ t ∧ j ≠ t := by
    rcases e.2.2 with he|he|⟨w,_,h,h'⟩
    · exact ⟨by rintro rfl; simp [hi] at he, fun p => ho _ (p ▸ he)⟩
    · exact ⟨fun p => ho _ (p ▸ he),by rintro rfl; simp [hi] at he⟩
    · exact ⟨fun p => ho _ (p ▸ h),fun p => ho _ (p ▸ h')⟩
  have e₁ (A : Finset ι) (k : ℕ) : t ∉ (addNeighbours G A ∅)^[k] B := by
    induction k with
    | zero => exact hb
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      obtain ⟨j,_,e⟩ := (mem_filter.mp ((mem_union.mp h).resolve_left ih)).2.2
      exact (ne e).2 rfl
  have e₂ (A : Finset ι) : (addNeighbours G A ∅)^[Fintype.card ι] {t} = {t} := by
    apply Function.iterate_fixed
    apply Subset.antisymm _ subset_union_left
    intro i hii
    apply (mem_union.mp hii).elim id
    intro e
    obtain ⟨j,hj,ee⟩ := (mem_filter.mp e).2.2
    exact ((ne ee).1 (mem_singleton.mp hj)).elim
  constructor
  · simp only [DSepDir,sdiff_empty,disjoint_singleton_right,e₁,not_false_eq_true]
  · simp only [DSepDir,sdiff_empty,e₂,disjoint_singleton_left,hb,not_false_eq_true]

theorem testSink (hG : Acyclic G) (M N : Model G V) (t y : ι) (A B : Finset ι)
    (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B) (hd : Disjoint A B)
    (ho : ∀ j, t ∉ G j) (hm : ∀ z w, M.cpt t z = M.cpt t w)
    (hn : ∀ i, i ≠ t → M.cpt i = N.cpt i)
    (hv : SetFormula.Valid G V (form A B t y) t y) (x : ∀ i, V i) :
    (∑ z ∈ off (A ∪ B) x, marg M.joint (A ∪ (B ∪ {t})) z *
      cond M.joint {y} (A ∪ {t}) z * relative M N (B ∪ {t}) z) =
    marg N.joint ({y} ∪ {t}) x := by
  have htB : t ∉ B := fun e => ht (mem_union_right _ e)
  apply projectionTest hG M N t y A B ht hy hd hn _ (sameMarginSink hG ho M N hn B htB) hv x
  let H := bar G {t}
  have hh : Acyclic H := by
    obtain ⟨r,hr⟩ := hG
    refine ⟨r, fun i j hij => hr i j ?_⟩
    by_cases hi : i = t <;> simp [H,bar,hi] at hij
    exact hij
  let K : Model H V := {
    cpt := M.cpt
    norm := M.norm
    pos := M.pos
    local_ := by
      intro i z w e
      by_cases hi : i = t
      · subst i; exact hm z w
      · exact M.local_ i z w (by simpa [H,bar,hi] using e) }
  have sep : DSep H B {t} ∅ :=
    sepIsolated (fun i => by by_cases h : i = t <;> simp [H,bar,h,ho]) (by simp [H,bar]) htB
  intro z
  have he := markov hh K sep z
  rw [union_empty] at he
  exact he

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

noncomputable def tilted (M : Model G V) (t : ι) (x : ∀ i, V i) : Model G V where
  cpt i z v := if i = t then (M.cpt i z v + if v = x i then 1 else 0) / 2 else M.cpt i z v
  local_ i z w h := by rw [M.local_ i z w h]
  pos i z v := by
    have h := M.pos i z v
    split_ifs <;> linarith
  norm i z := by
    by_cases e : i = t
    · simp only [e,ite_true,← sum_div,sum_add_distrib,M.norm]
      norm_num
    · simp [e,M.norm]

theorem tiltedDo (M : Model G V) (t : ι) (x w : ∀ i, V i) :
    (tilted M t w).doJoint {t} x = M.doJoint {t} x := by
  funext z
  unfold Model.doJoint
  split
  · refine prod_congr rfl fun i hi => ?_
    have hn : i ≠ t := by simpa using (mem_sdiff.mp hi).2
    simp [tilted,hn]
  · rfl

theorem tiltedLaw (M : Model G V) (t : ι) (w z : ∀ i, V i) :
    (tilted M t w).joint z = (M.joint z + M.doJoint {t} w z) / 2 := by
  let rest := ∏ i ∈ univ.erase t, M.cpt i z (z i)
  have h (N : Model G V) : N.joint z = N.cpt t z (z t) * ∏ i ∈ univ.erase t, N.cpt i z (z i) :=
    (mul_prod_erase _ (fun i => N.cpt i z (z i)) (mem_univ t)).symm
  have e : (∏ i ∈ univ.erase t, (tilted M t w).cpt i z (z i)) = rest :=
    prod_congr rfl fun i hi => by simp [tilted,ne_of_mem_erase hi]
  rw [h (tilted M t w), h M, e, Model.doJoint,← erase_eq]
  simp only [tilted,ite_true,mem_singleton,forall_eq,rest]
  split <;> ring

theorem tiltedMarg (M : Model G V) (t : ι) (w : ∀ i, V i) (S : Finset ι) (z : ∀ i, V i) :
    marg (tilted M t w).joint S z = (marg M.joint S z + marg (M.doJoint {t} w) S z) / 2 := by
  simp only [marg,tiltedLaw,← sum_div,sum_add_distrib]

theorem tiltedCond (M : Model G V) (t : ι) (w : ∀ i, V i)
    (U W : Finset ι) (ht : t ∈ W) (z : ∀ i, V i) (he : z t ≠ w t) :
    cond (tilted M t w).joint U W z = cond M.joint U W z := by
  have hm (S : Finset ι) (hs : t ∈ S) : marg (M.doJoint {t} w) S z = 0 := by
    apply sum_eq_zero
    intro k hk
    have hn : k t ≠ w t := by rwa [(mem_filter.mp hk).2 _ hs]
    simp [Model.doJoint,hn]
  rw [cond,cond,tiltedMarg,tiltedMarg,hm _ (mem_union_right _ ht),hm _ ht,add_zero,add_zero,
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

/-- The B marginal may come from any *other* treatment intervention,
while both conditional factors stay observational at the target value. -/
theorem alternateTreatment (hG : Acyclic G) (M : Model G V) (t y : ι) (A B : Finset ι)
    (ht : t ∉ A ∪ B) (hv : SetFormula.Valid G V (form A B t y) t y)
    (x w : ∀ i, V i) (hne : x t ≠ w t) :
    (∑ z ∈ off (A ∪ B) x, cond M.joint A (B ∪ {t}) z *
      (marg (M.doJoint {t} w) B z * cond M.joint {y} (A ∪ {t}) z)) =
        M.effect t y x := by
  let L := tilted M t w
  have hp (N : Model G V) (z : ∀ i, V i) : cond N.joint B ∅ z = marg N.joint B z := by
    rw [cond,union_empty,marg_empty,← N.doJoint_empty z,N.sum_doJoint hG,div_one]
  have e (z) (hz : z ∈ off (A ∪ B) x) :
      cond M.joint A (B ∪ {t}) z *
      (marg (M.doJoint {t} w) B z * cond M.joint {y} (A ∪ {t}) z) =
      2 * weight L A B t y z - weight M A B t y z := by
    have h : z t ≠ w t := by rwa [(mem_filter.mp hz).2 _ ht]
    unfold weight
    rw [hp L, hp M]
    unfold L
    rw [tiltedMarg,
      tiltedCond M t w A (B ∪ {t}) (by simp) z h,
      tiltedCond M t w {y} (A ∪ {t}) (by simp) z h]
    ring
  have eq (N : Model G V) : (∑ z ∈ off (A ∪ B) x, weight N A B t y z) = N.effect t y x :=
    hv N x
  rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, eq L, eq M]
  unfold L
  rw [
    Model.effect, tiltedDo,Model.effect]
  ring

end

namespace Lines

def Degree : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | n+1, f => ∀ r, ∃ g, Degree n g ∧ ∀ x, f x = f r + (x-r)*g x

variable {f g : ℝ → ℝ}

theorem dc (n : ℕ) (c : ℝ) : Degree n (fun _ => c) := by
  induction n generalizing c with
  | zero => exact fun _ _ => rfl
  | succ n ih => exact fun _ => ⟨_,ih 0, fun _ => by ring⟩

theorem dm {n m} (hf : Degree n f) (h : n ≤ m) : Degree m f := by
  induction n generalizing m f with
  | zero =>
    have he : f = fun _ => f 0 := funext fun x => hf x 0
    rw [he]; apply dc
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro r
      obtain ⟨g,hg,e⟩ := hf r
      exact ⟨g,ih hg (by omega),e⟩

theorem da {n} (hf : Degree n f) (hg : Degree n g) :
    Degree n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero =>
    intro x y
    dsimp only; rw [hf x y,hg x y]
  | succ n ih =>
    intro r
    obtain ⟨a,ha,ea⟩ := hf r
    obtain ⟨b,hb,eb⟩ := hg r
    exact ⟨_, ih ha hb, fun x => by dsimp only; rw [ea x,eb x]; ring⟩

theorem dt (n m k : ℕ) (hf : Degree n f) (hg : Degree m g) (h : n + m ≤ k) :
    Degree k (fun x => f x * g x) := by
  induction k generalizing n m f g with
  | zero =>
    obtain rfl : n = 0 := by omega
    obtain rfl : m = 0 := by omega
    intro x y
    dsimp only; rw [hf x y,hg x y]
  | succ k ih =>
    intro r
    cases n with
    | zero =>
      have hh := dm hg (show m ≤ k+1 by omega)
      obtain ⟨b,hb,eb⟩ := hh r
      exact ⟨_, ih 0 k hf hb (by omega), fun x => by dsimp only; rw [eb x,hf x r]; ring⟩
    | succ n =>
      obtain ⟨a,ha,ea⟩ := hf r
      obtain ⟨b,hb,eb⟩ := dm hg (show m ≤ k+1 by omega) r
      refine ⟨_, da (ih n m ha hg (by omega)) (ih 0 k (dc 0 (f r)) hb (by omega)),fun x => ?_⟩
      dsimp only; rw [ea x,eb x]; ring

def Poly (f : ℝ → ℝ) : Prop := ∃ n, Degree n f

theorem const (c : ℝ) : Poly (fun _ => c) := ⟨0,dc _ _⟩

theorem linear (a b : ℝ) : Poly (fun s => blend s a b) :=
  ⟨1,fun _ => ⟨_,dc 0 (b-a), fun _ => by unfold blend; ring⟩⟩

theorem Poly.add (hf : Poly f) (hg : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  exact ⟨n+m,da (dm hn (by omega)) (dm hm (by omega))⟩

theorem Poly.mul (hf : Poly f) (hg : Poly g) : Poly (fun x => f x * g x) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  exact ⟨n+m,dt n m _ hn hm le_rfl⟩

theorem Poly.sub (hf : Poly f) (hg : Poly g) : Poly (fun x => f x - g x) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add ((const (-1)).mul hg)

theorem sumP {ι : Type*} (S : Finset ι) (p : ι → ℝ → ℝ)
    (hp : ∀ i ∈ S, Poly (p i)) : Poly (fun x => ∑ i ∈ S, p i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (hp i (mem_insert_self _ _)).add (ih fun j hj => hp j (mem_insert_of_mem hj))

theorem prodP {ι : Type*} (S : Finset ι) (p : ι → ℝ → ℝ)
    (hp : ∀ i ∈ S, Poly (p i)) : Poly (fun x => ∏ i ∈ S, p i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (hp i (mem_insert_self _ _)).mul (ih fun j hj => hp j (mem_insert_of_mem hj))

theorem Poly.zero {S : Set ℝ} (hf : Poly f) (hs : S.Infinite) (h : ∀ s ∈ S, f s = 0) :
    ∀ x, f x = 0 := by
  obtain ⟨n,hn⟩ := hf
  induction n generalizing f S with
  | zero =>
    obtain ⟨s,h₁⟩ := hs.nonempty
    exact fun x => (hn x s).trans (h s h₁)
  | succ n ih =>
    obtain ⟨s,h₁⟩ := hs.nonempty
    obtain ⟨g,hg,he⟩ := hn s
    have hh := ih (f := g) (hs.sdiff (Set.finite_singleton s)) (by
      intro t ht
      exact (mul_eq_zero.mp (by linarith only [he t,h s h₁,h t ht.1] : (t-s)*g t = 0)).resolve_left
        (sub_ne_zero.mpr ht.2)) hg
    intro x
    rw [he x,h s h₁,hh x]; ring

theorem infiniteLine : {x : ℝ | 0 ≤ x ∧ x ≤ 1}.Infinite := by
  let f (n : ℕ) : ℝ := ((n:ℝ) + 1)⁻¹
  have hi : Function.Injective f := by
    intro a b h
    have e : (a:ℝ)+1 = (b:ℝ)+1 := inv_injective h
    exact_mod_cast add_right_cancel e
  apply (Set.infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  have h : (0:ℝ) ≤ n := by positivity
  exact ⟨by unfold f; positivity, inv_le_one_of_one_le₀ (by linarith)⟩

theorem splitZero (hf : Poly f) (hg : Poly g)
    (h : ∀ s, 0 ≤ s → s ≤ 1 → f s = 0 ∨ g s = 0) : f 0 = 0 ∨ g 1 = 0 := by
  by_cases he : {s | f s = 0}.Infinite
  · exact .inl (hf.zero he (fun _ h => h) 0)
  · refine .inr (hg.zero (infiniteLine.sdiff (Set.not_infinite.mp he)) ?_ 1)
    exact fun s hs => (h s hs.1.1 hs.1.2).resolve_left hs.2

end Lines

namespace Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
abbrev Law (ι : Type) := (ι → Fin 2) → ℝ
abbrev Net (G : Graph ι) := Model G (fun _ => Fin 2)

noncomputable def mass (P : Law ι) (Z : Finset ι) := marg P Z (fun _ => 0)
noncomputable def cross (P : Law ι) (Z : Finset ι) (i j : ι) :=
  mass P (insert i (insert j Z)) * mass P Z - mass P (insert i Z) * mass P (insert j Z)

def Indep (G : Graph ι) (X Y Z : Finset ι) :=
  ∀ i ∈ X, ∀ j ∈ Y, ∀ M : Net G, cross M.joint Z i j = 0

theorem sym {X Y Z : Finset ι} (h : Indep G X Y Z) : Indep G Y X Z := by
  intro i hi j hj M
  have he := h j hj i hi M
  unfold cross at *
  rwa [insert_comm, mul_comm (mass _ (insert i Z))]

open Lines

noncomputable def line (M N : Net G) (s : ℝ) : Law ι :=
  fun z => ∏ i, blend s (M.cpt i z (z i)) (N.cpt i z (z i))

noncomputable def along (M N : Net G) (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : Net G where
  cpt i z v := blend s (M.cpt i z v) (N.cpt i z v)
  local_ i z w h := by rw [M.local_ i z w h,N.local_ i z w h]
  pos i z v := by
    by_cases h : s = 0
    · simpa [blend,h] using M.pos i z v
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he) (M.pos i z v).le)
        (mul_pos (lt_of_le_of_ne hs (Ne.symm h)) (N.pos i z v))
  norm i z := by
    simp only [blend, sum_add_distrib, ← mul_sum, M.norm, N.norm]
    ring

theorem massPoly (M N : Net G) (Z : Finset ι) : Poly (fun s => mass (line M N s) Z) := by
  unfold mass marg line
  exact sumP _ (fun z s => ∏ i, blend s (M.cpt i z (z i)) (N.cpt i z (z i)))
    (fun z _ => prodP _ (fun i s => blend s (M.cpt i z (z i)) (N.cpt i z (z i)))
      (fun _ _ => linear _ _))

theorem crossPoly (M N : Net G) (Z : Finset ι) (i j : ι) :
    Poly (fun s => cross (line M N s) Z i j) :=
  ((massPoly M N _).mul (massPoly M N _)).sub ((massPoly M N _).mul (massPoly M N _))

theorem crossOr {i j p q : ι} {Z : Finset ι}
    (h : ∀ M : Net G, cross M.joint Z i p = 0 ∨ cross M.joint Z j q = 0)
    (M N : Net G) : cross M.joint Z i p = 0 ∨ cross N.joint Z j q = 0 := by
  have z := splitZero (crossPoly M N Z i p) (crossPoly M N Z j q)
    (fun s hs he => h (along M N s hs he))
  have e₀ : line M N 0 = M.joint := by funext w; simp [line,blend,Model.joint]
  have e₁ : line M N 1 = N.joint := by funext w; simp [line,blend,Model.joint]
  rwa [e₀,e₁] at z

theorem noSelf {i : ι} {Z : Finset ι} (hi : i ∉ Z) (M : Net G) :
    cross M.joint Z i i ≠ 0 := by
  have h := massPos M (insert i Z) (fun _ => 0)
  have hp : 0 < marg M.joint (insert i Z) (Function.update (fun _ => 0) i 1) :=
    marg_pos (fun z => (prod_pos fun j _ => M.pos j z (z j)).le) _ (prod_pos fun j _ => M.pos j _ _)
  have he := sum_marg_insert M.joint hi (fun _ => 0)
  rw [Fin.sum_univ_two,Function.update_eq_self (f := fun _ => (0 : Fin 2))] at he
  rw [cross,insert_idem,← mul_sub]
  exact mul_ne_zero h (ne_of_gt (by unfold mass; linarith))

noncomputable def fair (G : Graph ι) : Net G where
  cpt _ _ _ := 1/2
  local_ _ _ _ _ := rfl
  pos _ _ _ := by norm_num
  norm _ _ := by rw [Fin.sum_univ_two]; norm_num

structure Tip (G : Graph ι) (L : Finset ι) (m : ι) : Prop where
  mem : m ∈ L
  closed : ∀ i ∈ L, G i ⊆ L
  last : ∀ i ∈ L, m ∉ G i

variable {L : Finset ι} {m : ι}

noncomputable def toss (M : Net G) (m : ι) (f : Law ι)
    (hl : ∀ z w, (∀ i ∈ G m, z i = w i) → f z = f w)
    (hp : ∀ z, 0 < f z ∧ f z < 1) : Net G where
  cpt i z v := if i = m then (if v = 0 then f z else 1 - f z) else M.cpt i z v
  local_ i z w h := by
    by_cases hi : i = m
    · subst i; simp [hl z w h]
    · simp only [hi,ite_false,M.local_ i z w h]
  pos i z v := by
    split
    · split
      · exact (hp z).1
      · exact sub_pos.mpr (hp z).2
    · exact M.pos i z v
  norm i z := by
    by_cases hi : i = m
    · simp [hi, Fin.sum_univ_two]
    · simp [hi,M.norm]

theorem tipMass (hg : Acyclic G) (ht : Tip G L m) (M N : Net G)
    (hn : ∀ i, i ≠ m → N.cpt i = M.cpt i) (S : Finset ι) (hs : S ⊆ L) (hm : m ∉ S) :
    mass N.joint S = ∑ z ∈ off (L.erase m \ S) (fun _ => (0 : Fin 2)),
      ∏ i ∈ L.erase m, M.cpt i z (z i) := by
  have e (i) (hi : i ∈ L.erase m) : G i ⊆ L.erase m := fun j hj => mem_erase.mpr
    ⟨fun h => ht.last i (mem_of_mem_erase hi) (h ▸ hj),ht.closed i (mem_of_mem_erase hi) hj⟩
  rw [mass,marginalAnc hg N e (fun i hi => mem_erase.mpr ⟨by rintro rfl; contradiction,hs hi⟩ : S ⊆ L.erase m)]
  exact sum_congr rfl fun _ _ => prod_congr rfl fun i hi => by rw [hn i (ne_of_mem_erase hi)]

theorem tipAt (hg : Acyclic G) (ht : Tip G L m) (M N : Net G)
    (hn : ∀ i, i ≠ m → N.cpt i = M.cpt i) (S : Finset ι) (hs : S ⊆ L) :
    mass N.joint (insert m S) = ∑ z ∈ off (L.erase m \ S) (fun _ => (0 : Fin 2)),
      N.cpt m z 0 * ∏ i ∈ L.erase m, M.cpt i z (z i) := by
  have he : L \ insert m S = L.erase m \ S := by ext; simp; tauto
  rw [mass,marginalAnc hg N ht.closed (insert_subset ht.mem hs),he]
  refine sum_congr rfl fun z hz => ?_
  have hz0 : z m = 0 := (mem_filter.mp hz).2 m (by simp)
  rw [← mul_prod_erase L _ ht.mem,hz0]
  exact congrArg _ (prod_congr rfl fun i hi => by rw [hn i (ne_of_mem_erase hi)])

end Binary

namespace Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {L Z X Y : Finset ι} {m i j : ι}

theorem probe (hg : Acyclic G) (ht : Tip G L m) (M : Net G) (p : ι) (hp : p ∈ G m) :
    ∃ N : Net G, (∀ k, k ≠ m → N.cpt k = M.cpt k) ∧
      ∀ S ⊆ L, m ∉ S →
      mass N.joint S = mass M.joint S ∧
      mass N.joint (insert m S) = (mass M.joint S + mass M.joint (insert p S))/4 := by
  let f : Law ι := fun w => (1 + (if w p = 0 then 1 else 0))/4
  let N := toss M m f (fun z w e => by simp [f,e p hp])
    (fun z => by unfold f; split <;> norm_num)
  have hn : ∀ k, k ≠ m → N.cpt k = M.cpt k := fun k hk => by simp [N,toss,hk]
  refine ⟨N,hn, fun S hs hm => ?_⟩
  have hmp : m ≠ p := by rintro rfl; exact ht.last _ ht.mem hp
  have hps := insert_subset (ht.closed m ht.mem hp) hs
  have hms : m ∉ insert p S := by simp [hmp,hm]
  have h0 := tipMass hg ht M M (fun _ _ => rfl) S hs hm
  rw [tipMass hg ht M N hn S hs hm,tipAt hg ht M N hn S hs,h0,
    tipMass hg ht M M (fun _ _ => rfl) _ hps hms]
  refine ⟨rfl, ?_⟩
  have eq : off (L.erase m \ insert p S) (fun _ => (0 : Fin 2)) =
      (off (L.erase m \ S) (fun _ => (0 : Fin 2))).filter (fun z => z p = 0) := by
    ext z
    simp only [off,mem_filter,mem_univ,true_and,mem_sdiff,Finset.mem_insert]
    constructor
    · intro h
      exact ⟨fun k hk => h k (fun e => hk ⟨e.1,fun hs => e.2 (.inr hs)⟩),
        h p (fun e => e.2 (.inl rfl))⟩
    · rintro ⟨h,e⟩ k hk
      by_cases he : k = p
      · rwa [he]
      exact h k (fun u => hk ⟨u.1,not_or.mpr ⟨he,u.2⟩⟩)
  rw [eq,sum_filter,← sum_add_distrib,sum_div]
  refine sum_congr rfl fun z _ => ?_
  have ec : N.cpt m z 0 = f z := by simp [N,toss]
  rw [ec]
  unfold f
  split <;> ring

theorem basic (hg : Acyclic G) (ht : Tip G L m) (M : Net G) :
    ∃ N : Net G, (∀ k, k ≠ m → N.cpt k = M.cpt k) ∧
      ∀ S ⊆ L, m ∉ S → mass N.joint (insert m S) = mass M.joint S / 2 := by
  let N := toss M m (fun _ => 1/2) (fun _ _ _ => rfl) (fun _ => by norm_num)
  have hn : ∀ k, k ≠ m → N.cpt k = M.cpt k := fun k hk => by simp [N,toss,hk]
  refine ⟨N,hn,fun S hs hm => ?_⟩
  rw [tipAt hg ht M N hn S hs,tipMass hg ht M M (fun _ _ => rfl) S hs hm,sum_div]
  exact sum_congr rfl fun z _ => by simp [N,toss]; ring

theorem endpoint (hg : Acyclic G) (ht : Tip G L m) (hz : Z ⊆ L) (hm : m ∉ Z)
    (hy : Y ⊆ L) (hn : m ∉ Y) (h : Indep G X Y Z) (hx : m ∈ X) :
    Indep G (X.erase m ∪ G m) Y Z := by
  intro p hp j hj M
  rcases mem_union.mp hp with hp|hp
  · exact h p (mem_of_mem_erase hp) j hj M
  obtain ⟨N,_,e⟩ := probe hg ht M p hp
  have h' := h m hx j hj N
  obtain ⟨e₀,e₁⟩ := e Z hz hm
  obtain ⟨e₂,e₃⟩ := e (insert j Z) (insert_subset (hy hj) hz)
    (by simp [show m ≠ j from fun u => hn (u ▸ hj),hm])
  rw [cross,e₃,e₀,e₁,e₂] at h'
  unfold cross
  linarith only [h']

theorem twoByTwo {a b x z y w u v : ℝ}
    (h : u*a-x*y = 0) (k : v*b-z*w = 0)
    (e : ((1-1/2)*u + 1/2*v)*((1-1/2)*a+1/2*b) -
      ((1-1/2)*x+1/2*z)*((1-1/2)*y+1/2*w) = 0) :
    (x*b-z*a)*(y*b-w*a) = 0 := by
  linarith only [congrArg (fun r => (a*b+b*b)*r) h,congrArg (fun r => (a*b+a*a)*r) k,
    congrArg (fun r => (4*a*b)*r) e]

theorem mid (M N : Net G) (m : ι) (hn : ∀ k, k ≠ m → M.cpt k = N.cpt k)
    (h : ∀ K : Net G, cross K.joint Z i j = 0) :
    mass M.joint (insert i Z) * mass N.joint Z = mass N.joint (insert i Z) * mass M.joint Z ∨
    mass M.joint (insert j Z) * mass N.joint Z = mass N.joint (insert j Z) * mass M.joint Z := by
  have e := h (mixedTable M N m (1/2) (by norm_num) (by norm_num))
  rw [mixedLaw _ _ _ _ _ _ hn] at e
  have hm := h M
  have he := h N
  unfold cross at e hm he
  unfold mass at e hm he ⊢
  simp only [margBlend] at e
  unfold blend at e
  apply (mul_eq_zero.mp (twoByTwo hm he e)).imp sub_eq_zero.mp sub_eq_zero.mp

theorem pairCond (hg : Acyclic G) (ht : Tip G L m) (hz : Z ⊆ L) (hm : m ∉ Z)
    (hi : i ∈ L) (hj : j ∈ L) (ni : i ≠ m) (nj : j ≠ m)
    (h : ∀ M : Net G, cross M.joint (insert m Z) i j = 0) :
    (∀ M : Net G, cross M.joint Z i j = 0) ∧
    ∀ p ∈ G m, ∀ q ∈ G m, ∀ M : Net G,
      cross M.joint Z i p = 0 ∨ cross M.joint Z j q = 0 := by
  have hi' := insert_subset hi hz
  have hj' := insert_subset hj hz
  have ni' : m ∉ insert i Z := by simp [Ne.symm ni,hm]
  have nj' : m ∉ insert j Z := by simp [Ne.symm nj,hm]
  constructor
  · intro M
    obtain ⟨N,_,e⟩ := basic hg ht M
    have he := h N
    rw [cross,insert_comm j m,insert_comm i m,insert_comm i m,
      e Z hz hm,e _ hi' ni',e _ hj' nj',e _ (insert_subset hi hj') (by simp [Ne.symm ni,nj'])] at he
    unfold cross
    linarith only [he]
  intro p hp q hq M
  obtain ⟨N,n,e⟩ := basic hg ht M
  obtain ⟨P,pn,ep⟩ := probe hg ht M p hp
  obtain ⟨Q,qn,eq⟩ := probe hg ht M q hq
  let cmp (v : ι) (K H : Net G) :=
    mass K.joint (insert m (insert v Z)) * mass H.joint (insert m Z) =
    mass H.joint (insert m (insert v Z)) * mass K.joint (insert m Z)
  have hs (K H : Net G) (k : ∀ l, l ≠ m → K.cpt l = M.cpt l)
      (l : ∀ j, j ≠ m → H.cpt j = M.cpt j) : cmp i K H ∨ cmp j K H := by
    have u := mid K H m (fun a ha => (k a ha).trans (l a ha).symm) h
    rwa [insert_comm i m,insert_comm j m] at u
  have hcase : cmp i N P ∨ cmp j N Q := by
    by_contra! hu
    have hjp := (hs N P n pn).resolve_left hu.1
    have hiq := (hs N Q n qn).resolve_right hu.2
    have trans (v : ι) (a b : Net G) (u : cmp v N a) (w : cmp v a b) : cmp v N b := by
      unfold cmp at *
      apply mul_right_cancel₀ (massPos a (insert m Z) (fun _ => 0))
      change _ * mass a.joint (insert m Z) = _ * mass a.joint (insert m Z)
      linarith only [congrArg (fun r => mass b.joint (insert m Z) * r) u,
        congrArg (fun r => mass N.joint (insert m Z) * r) w]
    rcases hs P Q pn qn with he|he
    · exact hu.1 (trans i Q P hiq he.symm)
    · exact hu.2 (trans j P Q hjp he)
  rcases hcase with he|he
  · left
    unfold cmp at he
    rw [e _ hi' ni',e Z hz hm,(ep _ hi' ni').2,(ep Z hz hm).2,insert_comm p i] at he
    unfold cross
    linarith only [he]
  · right
    unfold cmp at he
    rw [e _ hj' nj',e Z hz hm,(eq _ hj' nj').2,(eq Z hz hm).2,insert_comm q j] at he
    unfold cross
    linarith only [he]

end Binary

namespace Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {L Z X Y : Finset ι} {m i j : ι}

theorem eliminate (hg : Acyclic G) (ht : Tip G L m)
    (hx : X ⊆ L) (hy : Y ⊆ L) (hz : Z ⊆ L) (hs : m ∈ X ∪ Y ∪ Z)
    (h : Indep G X Y Z) :
    ((m ∉ Y ∨ m ∈ Z) ∧ Indep G (X.erase m ∪ G m) (Y.erase m) (Z.erase m)) ∨
    ((m ∉ X ∨ m ∈ Z) ∧ Indep G (Y.erase m ∪ G m) (X.erase m) (Z.erase m)) := by
  by_cases hm : m ∈ Z
  · have e (a) (ha : a ∈ X.erase m) (b) (hb : b ∈ Y.erase m) :=
      pairCond hg ht (erase_subset m Z |>.trans hz) (notMem_erase m Z)
        (hx (mem_of_mem_erase ha)) (hy (mem_of_mem_erase hb))
        (ne_of_mem_erase ha) (ne_of_mem_erase hb) (by
          rw [insert_erase hm]; exact h _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb))
    have hxy : Indep G (X.erase m) (Y.erase m) (Z.erase m) :=
      fun a ha b hb => (e a ha b hb).1
    by_cases hp : Indep G (Y.erase m) (G m) (Z.erase m)
    · left
      refine ⟨.inr hm,?_⟩
      apply sym
      intro b hb a ha
      exact (mem_union.mp ha).elim ((sym hxy) b hb a) (hp b hb a)
    right
    unfold Indep at hp
    push Not at hp
    obtain ⟨b,hb,q,hq,N,hno⟩ := hp
    refine ⟨.inr hm,sym ?_⟩
    intro a ha p hp M
    rcases mem_union.mp hp with hp|hp
    · exact hxy a ha p hp M
    · exact (crossOr ((e a ha b hb).2 p hp q hq) M N).resolve_right hno
  rw [erase_eq_of_notMem hm]
  have hn (hu : m ∈ X) (hv : m ∈ Y) :=
    noSelf hm (fair G) (h m hu m hv (fair G))
  rcases mem_union.mp ((mem_union.mp hs).resolve_right hm) with he|he
  · have ne := hn he
    left
    rw [erase_eq_of_notMem ne]
    exact ⟨.inl ne,endpoint hg ht hz hm hy ne h he⟩
  · have ne := fun a => hn a he
    right
    rw [erase_eq_of_notMem ne]
    exact ⟨.inl ne,endpoint hg ht hz hm hx ne (sym h) he⟩

def Painting (G : Graph ι) (L X Y Z : Finset ι) :=
  ∃ P : ι → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ j ∈ Y, j ∉ Z → ¬ P j) ∧
    ∀ k ∈ L, ∀ i ∈ insert k (G k), ∀ j ∈ insert k (G k), i ∉ Z → j ∉ Z → (P i ↔ P j)

theorem mirror (h : Painting G L X Y Z) : Painting G L Y X Z := by
  obtain ⟨P,hx,hy,h⟩ := h
  exact ⟨fun i => ¬ P i,hy,fun i hi he => not_not.mpr (hx i hi he),
    fun k hk i hi j hj a b => not_congr (h k hk i hi j hj a b)⟩

theorem grow (ht : Tip G L m) (h : m ∉ Y ∨ m ∈ Z)
    (e : Painting G (L.erase m) (X.erase m ∪ G m) (Y.erase m) (Z.erase m)) :
    Painting G L X Y Z := by
  obtain ⟨P,hx,hy,hp⟩ := e
  refine ⟨fun i => i = m ∨ P i,?_,?_,?_⟩
  · intro i hi he
    by_cases u : i = m
    · exact .inl u
    exact .inr (hx _ (mem_union_left _ (mem_erase.mpr ⟨u,hi⟩))
      (fun o => he (mem_of_mem_erase o)))
  · intro i hi he
    have u : i ≠ m := by rintro rfl; tauto
    exact not_or.mpr ⟨u,hy _ (mem_erase.mpr ⟨u,hi⟩) (fun o => he (mem_of_mem_erase o))⟩
  · intro k hk i hi j hj a b
    by_cases u : k = m
    · subst k
      have yes (l) (hl : l ∈ insert m (G m)) (hz : l ∉ Z) : l = m ∨ P l :=
        (mem_insert.mp hl).imp id (fun o => hx _ (mem_union_right _ o) (fun e => hz (mem_of_mem_erase e)))
      exact iff_of_true (yes _ hi a) (yes _ hj b)
    have ne (x) (he : x ∈ insert k (G k)) : x ≠ m := by
      rintro rfl
      exact (mem_insert.mp he).elim (Ne.symm u) (ht.last k hk)
    simpa only [ne _ hi,ne _ hj,false_or] using hp k (mem_erase.mpr ⟨u,hk⟩) i hi j hj
      (fun e => a (mem_of_mem_erase e)) (fun e => b (mem_of_mem_erase e))

theorem ancShrink {S : Finset ι} (hL : L = ancestors G S) (ht : Tip G L m) :
    m ∈ S ∧ L.erase m = ancestors G (S.erase m ∪ G m) := by
  have top (i) (hi : i ∈ L) : ∃ j ∈ S, Reaches G i j := anc_iff_reaches.mp (hL ▸ hi)
  have one (i) (j) (hj : j ∈ S) (he : Reaches G i j) : i = m → j = m := by
    rintro rfl
    rcases he.cases_head with h|⟨k,hk,he⟩
    · exact h.symm
    exact (ht.last k (by rw [hL]; exact anc_iff_reaches.mpr ⟨j,hj,he⟩) hk).elim
  obtain ⟨j,hj,r⟩ := top _ ht.mem
  refine ⟨one m j hj r rfl ▸ hj,Subset.antisymm ?_ ?_⟩
  · intro i hi
    obtain ⟨k,hk,rk⟩ := top _ (mem_of_mem_erase hi)
    apply anc_iff_reaches.mpr
    by_cases h : k = m
    · subst k
      obtain ⟨p,e,hp⟩ := parent_on_path rk (Ne.symm (ne_of_mem_erase hi))
      exact ⟨p,mem_union_right _ hp,e⟩
    exact ⟨k,mem_union_left _ (mem_erase.mpr ⟨h,hk⟩),rk⟩
  · intro i hi
    obtain ⟨k,hk,rk⟩ := anc_iff_reaches.mp hi
    have hkL : k ∈ L := by
      rcases mem_union.mp hk with e|e
      · rw [hL]; exact ancSelf G _ (mem_of_mem_erase e)
      · exact ht.closed _ ht.mem e
    obtain ⟨v,hv,rv⟩ := top _ hkL
    have ne : k ≠ m := by
      rintro rfl
      exact (mem_union.mp hk).elim (notMem_erase _ _) (ht.last _ ht.mem)
    refine mem_erase.mpr ⟨?_,by rw [hL]; exact anc_iff_reaches.mpr ⟨v,hv,rk.trans rv⟩⟩
    intro u
    rcases rk.cases_head with e|⟨l,he,p⟩
    · exact ne (e.symm.trans u)
    · exact ht.last l (by rw [hL]; exact anc_iff_reaches.mpr ⟨v,hv,p.trans rv⟩) (u ▸ he)

theorem paint (hg : Acyclic G) (hL : L = ancestors G (X ∪ Y ∪ Z))
    (h : Indep G X Y Z) : Painting G L X Y Z := by
  induction L using Finset.strongInduction generalizing X Y Z with
  | H L ih =>
    have hu : X ∪ Y ∪ Z ⊆ L := hL.symm ▸ ancSelf G _
    have hx : X ⊆ L := fun _ hi => hu (mem_union_left _ (mem_union_left _ hi))
    have hy : Y ⊆ L := fun _ hi => hu (mem_union_left _ (mem_union_right _ hi))
    have hz : Z ⊆ L := subset_union_right.trans hu
    obtain ⟨r,hr⟩ := hg
    by_cases he : L.Nonempty
    · obtain ⟨m,hm,hmax⟩ := L.exists_max_image r he
      have ht : Tip G L m := ⟨hm,fun i hi => by rw [hL] at hi ⊢; exact paClosed G _ hi,
        fun i hi hj => (not_lt_of_ge (hmax _ hi)) (hr i m hj)⟩
      obtain ⟨hs,e⟩ := ancShrink hL ht
      rcases eliminate ⟨r,hr⟩ ht hx hy hz hs h with ⟨hn,h'⟩|⟨hn,h'⟩
      · refine grow ht hn (ih _ (erase_ssubset hm) ?_ h')
        rw [e]; congr 1; ext; simp; tauto
      · refine mirror (grow ht hn (ih _ (erase_ssubset hm) ?_ h'))
        rw [e]; congr 1; ext; simp; tauto
    · exact ⟨fun _ => True,fun _ _ _ => trivial,fun i hi => (he ⟨i,hy hi⟩).elim,
        fun k hk => (he ⟨k,hk⟩).elim⟩

theorem paintedSep (h : Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z) :
    DSepDir G X Y Z := by
  let L := ancestors G (X ∪ Y ∪ Z)
  obtain ⟨P,hx,hy,hp⟩ := h
  have mp (k : ℕ) : ∀ i ∈ (addNeighbours G L Z)^[k] (X \ Z), P i ∧ i ∉ Z := by
    induction k with
    | zero => exact fun i hi => ⟨hx i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2,(mem_sdiff.mp hi).2⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with h|h
      · exact ih i h
      obtain ⟨hiz,j,hj,hjl,hil,e⟩ := (mem_filter.mp h).2
      obtain ⟨u,v⟩ := ih j hj
      refine ⟨?_,hiz⟩
      rcases e with e|e|⟨c,hc,ej,ei⟩
      · exact (hp j hjl j (mem_insert_self _ _) i (mem_insert_of_mem e) v hiz).mp u
      · exact (hp i hil j (mem_insert_of_mem e) i (mem_insert_self _ _) v hiz).mp u
      · exact (hp c hc j (mem_insert_of_mem ej) i (mem_insert_of_mem ei) v hiz).mp u
  exact disjoint_left.mpr fun i hi he => hy i (mem_sdiff.mp he).1 (mem_sdiff.mp he).2 (mp _ i hi).1

/-- It suffices to test one cell of binary tables for every pair of endpoints. -/
theorem complete (hg : Acyclic G) (h : Indep G X Y Z) : DSep G X Y Z :=
  ⟨paintedSep (paint hg rfl h),paintedSep (paint hg rfl (sym h))⟩

end Binary

namespace Binary
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {v t : ι} {B : Finset ι}

abbrev nil (ι : Type) : ι → Fin 2 := fun _ => 0

noncomputable def shrink (M : Net G) (v : ι) : Net G :=
  toss M v (fun z => M.cpt v z 0 / 2)
    (fun z w h => by rw [M.local_ v z w h]) (fun z => by
      have e := M.norm v z
      rw [Fin.sum_univ_two] at e
      constructor <;> linarith only [e,M.pos v z 0,M.pos v z 1])

noncomputable def reset (M : Net G) (v : ι) : Net G :=
  toss M v (fun _ => 1/2) (fun _ _ _ => rfl) (fun _ => by norm_num)

theorem decomp (M : Net G) (v : ι) (z : ι → Fin 2) :
    M.joint z = M.cpt v z (z v) * ∏ i ∈ univ.erase v, M.cpt i z (z i) :=
  (mul_prod_erase _ (fun i => M.cpt i z (z i)) (mem_univ v)).symm


theorem shrinkMass (M : Net G) {S : Finset ι} (hv : v ∈ S) (x : ι → Fin 2) :
    marg (shrink M v).joint S x = marg M.joint S x / 2 +
      (if x v = 0 then 0 else marg (reset M v).joint S x) := by
  let L := univ.filter (fun z : ι → Fin 2 => ∀ i ∈ S, z i = x i)
  have e : (if x v = 0 then 0 else marg (reset M v).joint S x) =
      ∑ z ∈ L, if x v = 0 then 0 else (reset M v).joint z := by
    by_cases h : x v = 0 <;> simp [h,L,marg]
  rw [e,marg,marg,sum_div,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have ht : z v = x v := (mem_filter.mp hz).2 _ hv
  have hn (N : Net G) (h : ∀ j, j ≠ v → N.cpt j = M.cpt j) :
      N.joint z = N.cpt v z (z v) * ∏ i ∈ univ.erase v, M.cpt i z (z i) := by
    rw [decomp N v]; congr 1
    exact prod_congr rfl fun i hi => by rw [h i (ne_of_mem_erase hi)]
  rw [hn (shrink M v) (by intro j hj; simp [shrink,toss,hj]),
      hn (reset M v) (by intro j hj; simp [reset,toss,hj]),decomp M v,← ht]
  have ez := M.norm v z
  rw [Fin.sum_univ_two] at ez
  rcases (show ∀ u : Fin 2, u = 0 ∨ u = 1 by decide) (z v) with e|e
  · simp [e,shrink,toss]; ring
  · have a : M.cpt v z 1 = 1 - M.cpt v z 0 := by linarith
    simp [e,shrink,reset,toss,a]; ring

theorem forgetOne {x z : ι → Fin 2} (hx : x v = 0) (hz : z v ≠ 0)
    (hv : v ∈ B)
    (h : ∀ M : Net G, cond M.joint {t} B x = cond M.joint {t} B z) (M : Net G) :
    cond M.joint {t} B x = cond (reset M v).joint {t} B z := by
  have e := h (shrink M v)
  have e₁ : cond (shrink M v).joint {t} B x = cond M.joint {t} B x := by
    rw [cond,shrinkMass M (mem_union_right _ hv),shrinkMass M hv,if_pos hx,if_pos hx,
      add_zero,add_zero,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
    rfl
  rw [e₁,h M,cond,cond,shrinkMass M (mem_union_right _ hv),shrinkMass M hv,if_neg hz,if_neg hz] at e
  rw [h M,cond,cond,div_eq_div_iff (massPos M _ _) (massPos (reset M v) _ _)]
  have en := massPos (shrink M v) B z
  rw [shrinkMass M hv,if_neg hz] at en
  rw [div_eq_div_iff (massPos M _ _) en] at e
  linarith only [e]

noncomputable def pin (M : Net G) (v : ι) : Net G where
  cpt i z u := M.cpt i (Function.update z v 1) (if i = v then flipBit u else u)
  local_ i z w e := by
    have h : M.cpt i (Function.update z v 1) = M.cpt i (Function.update w v 1) :=
      M.local_ _ _ _ (fun j hj => by
        by_cases hjv : j = v
        · simp [hjv]
        · simp [Function.update_of_ne hjv,e j hj])
    rw [h]
  pos i z u := M.pos _ _ _
  norm i z := by
    have e := M.norm i (Function.update z v 1)
    by_cases hi : i = v
    · rw [Fin.sum_univ_two] at e ⊢
      simpa [hi,flipBit,add_comm] using e
    · simpa [hi] using e

theorem pinZero (M : Net G) {S : Finset ι} (hv : v ∈ S) :
    mass (pin M v).joint S = marg M.joint S (Function.update (nil ι) v 1) := by
  unfold mass marg
  refine sum_nbij' (fun z => Function.update z v 1) (fun z => Function.update z v 0) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases h : i = v
    · simp [h]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
      exact (mem_filter.mp hz).2 _ hi
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    by_cases h : i = v
    · simp [h]
    · rw [Function.update_of_ne h,(mem_filter.mp hz).2 _ hi,Function.update_of_ne h]
  · intro z hz
    have e : z v = 0 := (mem_filter.mp hz).2 _ hv
    rw [Function.update_idem,← e,Function.update_eq_self]
  · intro z hz
    have e := (mem_filter.mp hz).2 v hv
    rw [Function.update_self] at e
    rw [Function.update_idem,← e,Function.update_eq_self]
  · intro z hz
    have e : z v = 0 := (mem_filter.mp hz).2 _ hv
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i = v
    · subst i; simp [pin,e,flipBit]
    · simp [pin,h,Function.update_of_ne h]

theorem pinOne (M : Net G) {S : Finset ι} (hv : v ∈ S)
    {z : ι → Fin 2} (hz : z v = 1) :
    marg (reset (pin M v) v).joint S z = marg (reset M v).joint S z := by
  refine sum_congr rfl fun w hw => prod_congr rfl fun i _ => ?_
  have e : w v = 1 := ((mem_filter.mp hw).2 _ hv).trans hz
  have he : Function.update w v 1 = w := by rw [← e,Function.update_eq_self]
  by_cases h : i = v <;> simp [reset,toss,pin,h,he]

theorem distinguish (hg : Acyclic G) (ht : t ∉ B)
    (hv : v ∈ B) {z : ι → Fin 2} (hz : z v ≠ 0)
    (h : ∀ M : Net G, cond M.joint {t} B (nil ι) = cond M.joint {t} B z) :
    DSep G {t} {v} (B.erase v) := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  have hz1 : z j = 1 := by omega
  have e₁ := forgetOne (x := nil ι) (v := j) rfl hz hv h M
  have e₂ := forgetOne (x := nil ι) (v := j) rfl hz hv h (pin M j)
  unfold cond at e₁ e₂
  rw [pinOne M (mem_union_right _ hv) hz1,pinOne M hv hz1] at e₂
  have ee := e₁.trans e₂.symm
  rw [show marg (pin M j).joint ({i} ∪ B) (nil ι) = _ from pinZero M (mem_union_right _ hv),
    show marg (pin M j).joint B (nil ι) = _ from pinZero M hv,
    div_eq_div_iff (massPos M _ _) (massPos M _ _)] at ee
  have ne : j ≠ i := fun he => ht (he ▸ hv)
  have sum (U : Finset ι) (hu : j ∉ U) :=
    sum_marg_insert M.joint hu (nil ι)
  have a := sum _ (notMem_erase j B)
  have b := sum (insert i (B.erase j)) (by simp [ne])
  have e0 : Function.update (nil ι) j 0 = nil ι := Function.update_eq_self j _
  rw [Fin.sum_univ_two,e0,insert_erase hv] at a
  rw [Fin.sum_univ_two,e0,insert_comm j i,insert_erase hv] at b
  rw [singleton_union] at ee
  rw [cross,insert_erase hv]
  unfold mass
  change marg M.joint _ (nil ι) * marg M.joint _ (nil ι) -
    marg M.joint _ (nil ι) * marg M.joint _ (nil ι) = 0
  rw [← a,← b]
  linarith only [ee]

end Binary

namespace Binary
open Lines
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι} {t y : ι} {B : Finset ι}

def Generic (G : Graph ι) (P : Net G → Prop) : Prop :=
  ∀ M N : Net G, ∃ f, Poly f ∧
    (∀ s (hs : 0 ≤ s) (he : s ≤ 1), P (along M N s hs he) ↔ f s ≠ 0) ∧
    (P M ↔ f 0 ≠ 0) ∧ (P N ↔ f 1 ≠ 0)

theorem genAnd {P Q : Net G → Prop} (hp : Generic G P) (hq : Generic G Q) :
    Generic G (fun M => P M ∧ Q M) := by
  intro M N
  obtain ⟨f,hf,h,e,u⟩ := hp M N
  obtain ⟨g,hg,k,a,b⟩ := hq M N
  exact ⟨_,hf.mul hg,fun s hs he => by dsimp only; rw [h s hs he,k s hs he,mul_ne_zero_iff],
    by dsimp only; rw [e,a,mul_ne_zero_iff],by dsimp only; rw [u,b,mul_ne_zero_iff]⟩

theorem meet {P Q : Net G → Prop} (hp : Generic G P) (hq : Generic G Q)
    (p : ∃ M, P M) (q : ∃ M, Q M) : ∃ M, P M ∧ Q M := by
  obtain ⟨M,hm⟩ := p
  obtain ⟨N,hn⟩ := q
  obtain ⟨f,hf,h,e,_⟩ := hp M N
  obtain ⟨g,hg,k,_,b⟩ := hq M N
  by_contra hno
  apply (splitZero hf hg ?_).elim (e.mp hm) (b.mp hn)
  intro s hs he
  by_contra! h'
  exact hno ⟨_,(h s hs he).mpr h'.1,(k s hs he).mpr h'.2⟩

theorem genMany {κ : Type} (S : Finset κ) (Q : κ → Net G → Prop)
    (hg : ∀ k ∈ S, Generic G (Q k)) (he : ∀ k ∈ S, ∃ M, Q k M) :
    Generic G (fun M => ∀ k ∈ S, Q k M) ∧ ∃ M, ∀ k ∈ S, Q k M := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [notMem_empty,IsEmpty.forall_iff, implies_true]
    exact ⟨fun M N => ⟨_,const 1,by simp⟩,fair _,trivial⟩
  | @insert k S hk ih =>
    obtain ⟨g,e⟩ := ih (fun i hi => hg i (mem_insert_of_mem hi))
      (fun i hi => he i (mem_insert_of_mem hi))
    have h := hg k (mem_insert_self _ _)
    simp only [forall_mem_insert]
    exact ⟨genAnd h g,meet h g (he k (mem_insert_self _ _)) e⟩

theorem genLaw (P : Net G → Prop) (u : Law ι → ℝ)
    (hp : ∀ M, P M ↔ u M.joint ≠ 0) (hu : ∀ M N : Net G, Poly (fun s => u (line M N s))) :
    Generic G P := by
  intro M N
  have e₀ : line M N 0 = M.joint := by funext w; simp [line,blend,Model.joint]
  have e₁ : line M N 1 = N.joint := by funext w; simp [line,blend,Model.joint]
  exact ⟨_,hu M N,fun s hs he => hp _,by rw [e₀,hp],by rw [e₁,hp]⟩

theorem margPoly (M N : Net G) (Z : Finset ι) (x : ι → Fin 2) :
    Poly (fun s => marg (line M N s) Z x) := by
  unfold marg line
  exact sumP _ (fun z s => ∏ i, blend s (M.cpt i z (z i)) (N.cpt i z (z i)))
    (fun z _ => prodP _ (fun i s => blend s (M.cpt i z (z i)) (N.cpt i z (z i)))
      (fun _ _ => linear _ _))

def Different (B : Finset ι) (t : ι) (z : ι → Fin 2) (M : Net G) :=
  cond M.joint {t} B (nil ι) ≠ cond M.joint {t} B z

theorem genDiff (G : Graph ι) (B : Finset ι) (t : ι) (z : ι → Fin 2) :
    Generic G (Different B t z) := by
  apply genLaw _ (fun P => mass P ({t} ∪ B) * marg P B z - marg P ({t} ∪ B) z * mass P B)
  · intro M
    rw [Different,cond,cond,ne_eq,div_eq_div_iff (massPos M _ _) (massPos M _ _),ne_eq,sub_eq_zero]
    rfl
  · exact fun M N => ((massPoly M N _).mul (margPoly M N _ z)).sub
      ((margPoly M N _ z).mul (massPoly M N _))

theorem separate (hg : Acyclic G) (ht : t ∉ B)
    (hb : ∀ v ∈ B, ¬ DSep G {t} {v} (B.erase v))
    (h : ¬ DSep G {t} {y} B) :
    ∃ M : Net G, cross M.joint B t y ≠ 0 ∧
      ∀ z ∈ (off B (nil ι)).erase (nil ι), Different B t z M := by
  obtain ⟨hu,hv⟩ := genMany ((off B (nil ι)).erase (nil ι)) (Different (G := G) B t)
    (fun z _ => genDiff G B t z) (by
      intro z hz
      by_contra hno
      apply ne_of_mem_erase hz
      funext v
      by_cases e : v ∈ B
      · by_contra he
        apply hb _ e
        exact distinguish hg ht e he (fun M => Classical.byContradiction fun hn => hno ⟨M,hn⟩)
      · exact (mem_filter.mp (mem_of_mem_erase hz)).2 _ e)
  apply meet _ hu _ hv
  · exact genLaw _ (fun P => cross P B t y) (fun M => Iff.rfl) (fun M N => crossPoly M N _ _ _)
  · by_contra h'
    apply h
    apply complete hg
    intro i hi j hj M
    obtain rfl := mem_singleton.mp hi
    obtain rfl := mem_singleton.mp hj
    by_contra e
    exact h' ⟨M,e⟩

end Binary

namespace Lines
variable {κ : Type} [DecidableEq κ] {S : Finset κ} {a : κ}

/-- An isolated denominator in a constant sum of quotients of affine functions. -/
theorem isolateRatio (ha : a ∈ S) (D N : κ → ℝ → ℝ) (c : ℝ → ℝ) (u : ℝ) (hc : Poly c)
    (hd : ∀ i, Poly (D i)) (hn : ∀ i, Poly (N i))
    (he : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∑ i ∈ S, N i s / D i s = c s)
    (hp : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ i ∈ S, D i s ≠ 0)
    (hu : D a u = 0) (hv : ∀ i ∈ S.erase a, D i u ≠ 0) : N a u = 0 := by
  let f (i : κ) (s : ℝ) := N i s * ∏ j ∈ S.erase i, D j s
  let g (s : ℝ) := (∑ i ∈ S, f i s) - c s * ∏ i ∈ S, D i s
  have pg : Poly g := (sumP S f (fun i _ => (hn i).mul (prodP _ D (fun j _ => hd j)))).sub
    (hc.mul (prodP S D (fun i _ => hd i)))
  have hg : ∀ s ∈ {s : ℝ | 0 ≤ s ∧ s ≤ 1}, g s = 0 := by
    intro s hs
    unfold g
    rw [← he s hs.1 hs.2,sum_mul,sub_eq_zero]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_prod_erase S (fun j => D j s) hi,← mul_assoc,div_mul_cancel₀ _ (hp s hs.1 hs.2 _ hi)]
  have eg := pg.zero infiniteLine hg u
  unfold g at eg
  rw [prod_eq_zero ha hu,mul_zero,sub_zero,sum_eq_single_of_mem a ha] at eg
  · exact (mul_eq_zero.mp eg).resolve_right (prod_ne_zero_iff.mpr hv)
  · intro b _ h
    unfold f
    rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm h,ha⟩) hu,mul_zero]

end Lines

end IdTheory.SetTools
