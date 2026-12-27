import IdTheory

namespace IdTheory.Discovered.Shape09

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | t) P(b | t) P(y | a, b). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0}), (3, {0}), (1, {2, 3})] }

/-- The criterion: (((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ ((({Y} ⊥ {B} | {A} in G) ∨ (({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {B} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ ((({Y} ⊥ {A} | {B} in G) ∨ (({T} ⊥ {A} | {} in G) ∧ ({B} ⊥ {A} | {} in G))) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A, B} in G))). -/
def C : Crit 4 := (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [3] [2] []))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [3]))) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))))))
open scoped BigOperators

private theorem iterateInvariant {α : Type*} (f : α → α) (P : α → Prop)
    (step : ∀ S, P S → P (f S)) {S : α} (hS : P S) (k : ℕ) : P (f^[k] S) := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem addParents_ancestors (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have hgrow (R : Finset ι) : R ⊆ f R := subset_union_left
  have hsize (k : ℕ) : k ≤ ((f^[k]) S).card ∨ f ((f^[k]) S) = (f^[k]) S := by
    induction k with
    | zero => exact Or.inl (Nat.zero_le _)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with hk | hk
      · by_cases he : f ((f^[k]) S) = (f^[k]) S
        · exact Or.inr (congrArg f he)
        · have hlt := card_lt_card (ssubset_of_subset_of_ne (hgrow ((f^[k]) S)) (Ne.symm he))
          exact Or.inl (by omega)
      · exact Or.inr (congrArg f hk)
  rcases hsize (Fintype.card ι) with h | h
  · change f (ancestors G S) = ancestors G S
    by_contra he
    have hlt := card_lt_card (ssubset_of_subset_of_ne (hgrow (ancestors G S)) (Ne.symm he))
    have hle := card_le_univ (f (ancestors G S))
    change Fintype.card ι ≤ (ancestors G S).card at h
    omega
  · exact h

private theorem dsepBarOfNotAncestor (G : Graph ι) {t y : ι} (hty : t ≠ y)
    (hna : t ∉ ancestors G {y}) : DSep (bar G {t}) {y} {t} ∅ := by
  let H := bar G {t}
  let R := ancestors G {y}
  have hparent {i j : ι} (hi : i ∈ R) (hj : j ∈ G i) : j ∈ R := by
    change j ∈ ancestors G {y}
    rw [← addParents_ancestors G {y}]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  have hy : y ∈ R :=
    iterateInvariant (addParents G) (fun S => y ∈ S)
      (fun _ h => mem_union_left _ h) (mem_singleton_self y) _
  have hroot : H t = ∅ := by simp [H, bar]
  have hsame {i : ι} (hi : i ≠ t) : H i = G i := by simp [H, bar, hi]
  let A := ancestors H ({t} ∪ {y})
  have hA : A ⊆ insert t R := by
    change (addParents H)^[Fintype.card ι] ({t} ∪ {y}) ⊆ insert t R
    apply iterateInvariant (addParents H) (fun S => S ⊆ insert t R)
    · intro S h j hj
      simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | ⟨i, hi, hj⟩
      · exact h hj
      · by_cases hit : i = t
        · subst i
          simp [hroot] at hj
        · rw [hsame hit] at hj
          exact mem_insert_of_mem (hparent ((mem_insert.mp (h hi)).resolve_left hit) hj)
    · intro i hi
      simp only [mem_union, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem hy
  have hedge {i : ι} (hi : i ∈ A) : t ∉ H i := by
    by_cases hit : i = t
    · subst i
      simp [hroot]
    · rw [hsame hit]
      exact fun h => hna (hparent ((mem_insert.mp (hA hi)).resolve_left hit) h)
  have hiso {i j : ι} (h : moralAdj H A i j) : i ≠ t ∧ j ≠ t := by
    rcases h with ⟨hi, hj, h | h | ⟨c, hc, hic, hjc⟩⟩
    · exact ⟨fun e => by subst i; simp [hroot] at h,
        fun e => by subst j; exact hedge hi h⟩
    · exact ⟨fun e => by subst i; exact hedge hj h,
        fun e => by subst j; simp [hroot] at h⟩
    · exact ⟨fun e => by subst i; exact hedge hc hic,
        fun e => by subst j; exact hedge hc hjc⟩
  have hstay (S : Finset ι) (hS : S ⊆ {t}) : addNeighbours H A ∅ S ⊆ {t} := by
    intro j hj
    unfold addNeighbours at hj
    rcases mem_union.mp hj with hj | hj
    · exact hS hj
    · obtain ⟨i, hi, hij⟩ := (mem_filter.mp hj).2.2
      exact ((hiso hij).1 (mem_singleton.mp (hS hi))).elim
  have havoid (S : Finset ι) (hS : t ∉ S) : t ∉ addNeighbours H A ∅ S := by
    intro ht
    unfold addNeighbours at ht
    rcases mem_union.mp ht with ht | ht
    · exact hS ht
    · obtain ⟨i, _, hit⟩ := (mem_filter.mp ht).2.2
      exact (hiso hit).2 rfl
  unfold DSep DSepDir
  simp only [union_empty, sdiff_empty, union_comm ({y} : Finset ι) {t}]
  change Disjoint ((addNeighbours H A ∅)^[Fintype.card ι] {y}) {t} ∧
    Disjoint ((addNeighbours H A ∅)^[Fintype.card ι] {t}) {y}
  constructor
  · rw [disjoint_singleton_right]
    exact iterateInvariant _ (fun S => t ∉ S) havoid (by simp [hty]) _
  · rw [disjoint_singleton_right]
    have h := iterateInvariant (addNeighbours H A ∅) (fun S => S ⊆ {t})
      hstay (Subset.rfl : ({t} : Finset ι) ⊆ {t}) (Fintype.card ι)
    exact fun hy' => hty (mem_singleton.mp (h hy')).symm
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

private theorem obsPos (D : Finset ι) (z : ∀ i, V i) : 0 < marg M.joint D z := by
  simpa only [M.doJoint_empty] using M.marg_doJoint_pos ∅ D z

private theorem dropObs (dc : DoCalculus ι V) (hG : Acyclic G)
    {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hvD : v ∉ D) (hwD : w ∉ D)
    (h : DSep G {v} {w} D) (z : ∀ i, V i) :
    cond M.joint {v} (insert w D) z = cond M.joint {v} D z := by
  simpa only [M.doJoint_empty, ← Finset.insert_eq] using
    dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hvD]) (by simp [hwD])
      (by simpa using h)

private theorem effectNoConfounding (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} (hty : t ≠ y) (h : DSep (under G {t}) {t} {y} ∅)
    (z : ∀ i, V i) : M.effect t y z = cond M.joint {y} {t} z := by
  rw [M.effect_eq_cond hG]
  symm
  simpa only [M.doJoint_empty, empty_union, union_empty] using
    dc.rule2 G hG M ∅ {y} {t} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
      (by simpa using h.symm)

private theorem effectNoAncestor (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} (hty : t ≠ y) (h : t ∉ ancestors G {y}) (z : ∀ i, V i) :
    M.effect t y z = cond M.joint {y} ∅ z := by
  rw [M.effect_eq_cond hG]
  simpa only [M.doJoint_empty, empty_union] using
    dc.rule3 G hG M ∅ {y} {t} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp) (by simp)
      (by simpa using dsepBarOfNotAncestor G hty h)

private theorem obsTotal {v w : ι} {D : Finset ι} (hwD : w ∉ D) (hvw : v ≠ w)
    (z : ∀ i, V i) :
    cond M.joint {v} D z = ∑ u : V w, cond M.joint {w} D (Function.update z w u) *
      cond M.joint {v} (insert w D) (Function.update z w u) :=
  cond_total M.joint hwD hvw z (fun _ => obsPos M _ _)

private theorem obsNorm {w : ι} {D : Finset ι} (hwD : w ∉ D) (z : ∀ i, V i) :
    ∑ u : V w, cond M.joint {w} D (Function.update z w u) = 1 :=
  sum_cond_one M.joint hwD z (obsPos M _ _)

private theorem obsUpdate {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hwD : w ∉ D)
    (z : ∀ i, V i) (u : V w) :
    cond M.joint {v} D (Function.update z w u) = cond M.joint {v} D z := by
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by rintro rfl; simp [hvw.symm, hwD] at hi) _ _

omit [Fintype ι] in
private theorem pairSet_comm (a b : ι) : ({a, b} : Finset ι) = {b, a} := by
  simpa only [LawfulSingleton.insert_empty_eq] using insert_comm a b (∅ : Finset ι)

private def pairTerm (t y a b : ι) : Term ι :=
  ⟨{a, b}, [(a, {t}), (b, {t}), (y, {a, b})]⟩

private theorem pairTerm_comm (t y a b : ι) (x : ∀ i, V i) :
    (pairTerm t y a b).eval M.joint x = (pairTerm t y b a).eval M.joint x := by
  simp only [pairTerm, Term.eval, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  change (∑ z ∈ off {a, b} x, _) = ∑ z ∈ off {b, a} x, _
  rw [pairSet_comm a b]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem evalPair {t y a b : ι} (hab : a ≠ b) (hbt : b ≠ t) (x : ∀ i, V i) :
    (pairTerm t y a b).eval M.joint x =
      ∑ u : V a, cond M.joint {a} {t} (Function.update x a u) *
        ∑ v : V b, cond M.joint {b} {t} (Function.update (Function.update x a u) b v) *
          cond M.joint {y} {a, b} (Function.update (Function.update x a u) b v) := by
  simp only [pairTerm, Term.eval, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one]
  change (∑ z ∈ off {a, b} x, _) = _
  rw [show off {a, b} x = off (insert b {a}) x from congrArg (fun S => off S x) (pairSet_comm a b),
    sum_off_insert (by simp [hab.symm]), show ({a} : Finset ι) = insert a ∅ from rfl,
    sum_off_insert (notMem_empty a), off_empty, sum_singleton]
  simp only [LawfulSingleton.insert_empty_eq]
  apply sum_congr rfl
  intro u _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  rw [obsUpdate M hab (by simp [hbt])]

private theorem collapseInner (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y a b : ι} (hbt : b ≠ t) (hba : b ≠ a) (hyb : y ≠ b) (hya : y ≠ a)
    (h : DSep G {y} {b} {a} ∨ DSep G {t} {b} ∅ ∧ DSep G {a} {b} ∅)
    (z : ∀ i, V i) :
    (∑ v : V b, cond M.joint {b} {t} (Function.update z b v) *
      cond M.joint {y} {a, b} (Function.update z b v)) = cond M.joint {y} {a} z := by
  rw [pairSet_comm a b]
  rcases h with h | ⟨ht, ha⟩
  · simp_rw [dropObs M dc hG hyb (by simp [hya]) (by simp [hba]) h,
      obsUpdate M (D := {a}) hyb (by simp [hba])]
    rw [← sum_mul, obsNorm M (D := {t}) (by simp [hbt]), one_mul]
  · rw [obsTotal M (by simp [hba]) hyb]
    apply sum_congr rfl
    intro v _
    rw [show ({t} : Finset ι) = insert t ∅ from rfl,
      dropObs M dc hG hbt (notMem_empty b) (notMem_empty t) ht.symm,
      show ({a} : Finset ι) = insert a ∅ from rfl,
      dropObs M dc hG hba (notMem_empty b) (notMem_empty a) ha.symm]

private theorem oneRole (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hcollapse : DSep G {y} {b} {a} ∨ DSep G {t} {b} ∅ ∧ DSep G {a} {b} ∅)
    (hmain : (t ∉ ancestors G {y} ∧ (DSep G {t} {a} ∅ ∨ DSep G {y} {a} ∅)) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {t} {y} {a}))
    (x : ∀ i, V i) : (pairTerm t y a b).eval M.joint x = M.effect t y x := by
  rw [evalPair M hab htb.symm]
  simp_rw [collapseInner M dc hG htb.symm hab.symm hyb hya hcollapse]
  rcases hmain with ⟨hna, h | h⟩ | ⟨hunder, h⟩
  · rw [effectNoAncestor M dc hG hty hna, obsTotal M (notMem_empty a) hya]
    simp_rw [show ({t} : Finset ι) = insert t ∅ from rfl,
      dropObs M dc hG hta.symm (notMem_empty a) (notMem_empty t) h.symm]
    simp only [LawfulSingleton.insert_empty_eq]
  · rw [effectNoAncestor M dc hG hty hna]
    simp_rw [show ({a} : Finset ι) = insert a ∅ from rfl,
      dropObs M dc hG hya (notMem_empty y) (notMem_empty a) h,
      obsUpdate M hya (notMem_empty a)]
    simp only [LawfulSingleton.insert_empty_eq]
    rw [← sum_mul, obsNorm M (by simp [hta.symm]), one_mul]
  · rw [effectNoConfounding M dc hG hty hunder, obsTotal M (by simp [hta.symm]) hya]
    have he : insert a ({t} : Finset ι) = insert t {a} := pairSet_comm a t
    simp_rw [he, dropObs M dc hG hty.symm (by simp [hya]) (by simp [hta]) h.symm]

private theorem bothRoles (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y a b : ι} (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hunder : DSep (under G {t}) {t} {y} ∅) (habCI : DSep G {a} {b} {t})
    (hyCI : DSep G {t} {y} {a, b}) (x : ∀ i, V i) :
    (pairTerm t y a b).eval M.joint x = M.effect t y x := by
  rw [evalPair M hab htb.symm, effectNoConfounding M dc hG hty hunder,
    obsTotal M (by simp [hta.symm]) hya]
  apply sum_congr rfl
  intro u _
  congr 1
  rw [obsTotal M (by simp [hab.symm, htb.symm]) hyb]
  have he : insert b (insert a ({t} : Finset ι)) = insert t {a, b} := by
    ext i
    simp only [mem_insert, mem_singleton]
    tauto
  simp_rw [he, dropObs M dc hG hty.symm (by simp [hya, hyb]) (by simp [hta, htb]) hyCI.symm,
    dropObs M dc hG hab.symm (by simp [htb.symm]) (by simp [hta.symm]) habCI.symm]
end

theorem sufficient : Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have hF : F.map r = pairTerm (r 0) (r 1) (r 2) (r 3) := by
    simp [F, Term.map, pairTerm]
  rw [hF]
  rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', h''⟩
  · exact oneRole M (dc n card) hG hty hta htb hya hyb hab h (Or.inl h') x
  · exact oneRole M (dc n card) hG hty hta htb hya hyb hab h (Or.inr h') x
  · rw [pairTerm_comm]
    exact oneRole M (dc n card) hG hty htb hta hyb hya hab.symm h (Or.inl h') x
  · rw [pairTerm_comm]
    exact oneRole M (dc n card) hG hty htb hta hyb hya hab.symm h (Or.inr h') x
  · exact bothRoles M (dc n card) hG hty hta htb hya hyb hab h h' h'' x

end IdTheory.Discovered.Shape09

example : IdTheory.Sufficient IdTheory.Discovered.Shape09.F IdTheory.Discovered.Shape09.C :=
  IdTheory.Discovered.Shape09.sufficient

example : IdTheory.SufficientMixed IdTheory.Discovered.Shape09.F IdTheory.Discovered.Shape09.C :=
  IdTheory.Sufficient.mixed IdTheory.Discovered.Shape09.sufficient

#print axioms IdTheory.Discovered.Shape09.sufficient
