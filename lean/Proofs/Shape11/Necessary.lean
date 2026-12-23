import IdTheory

namespace IdTheory.Discovered.Shape11

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | t) P(b) P(y | a, b). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0}), (3, ∅), (1, {2, 3})] }

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({A} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A} in G[bar T,A]) ∧ ¬(A ∈ An(B) in G) ∧ ({Y} ⊥ {A} | {B} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [3] [2]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0]) (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.dsep ⟨[], [2]⟩ [1] [2] [3]))))))))))
private theorem reachOfAncestorSet {n : ℕ} (G : Graph (Fin n)) {S : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ ancestors G S) :
    ∃ y ∈ S, Relation.ReflTransGen (fun p q => p ∈ G q) i y := by
  have aux : ∀ (k : ℕ) (j : Fin n), j ∈ (addParents G)^[k] S →
      ∃ y ∈ S, Relation.ReflTransGen (fun p q => p ∈ G q) j y := by
    intro k
    induction k with
    | zero => exact fun j hj => ⟨j, hj, .refl⟩
    | succ k ih =>
      intro j hj
      rw [Function.iterate_succ_apply'] at hj
      simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | ⟨q, hq, hj⟩
      · exact ih _ hj
      · obtain ⟨y, hy, hpath⟩ := ih _ hq
        exact ⟨y, hy, (Relation.ReflTransGen.single hj).trans hpath⟩
  exact aux _ _ hi

private theorem reachOfAncestor {n : ℕ} (G : Graph (Fin n)) {i y : Fin n}
    (hi : i ∈ ancestors G {y}) :
    Relation.ReflTransGen (fun p q => p ∈ G q) i y := by
  obtain ⟨j, hj, h⟩ := reachOfAncestorSet G hi
  rwa [mem_singleton.mp hj] at h

private def pathWeight {k : ℕ} (ε : ℝ) (b : Bool) (v : Fin k) : ℝ :=
  if k = 1 then 1 else if v.val = (if b then 1 else 0) then 1 - ε else ε

private theorem pathWeight_norm {k : ℕ} (hk : k = 1 ∨ k = 2) (ε : ℝ) (b : Bool) :
    ∑ v : Fin k, pathWeight ε b v = 1 := by
  rcases hk with rfl | rfl <;> cases b <;> simp [pathWeight, Fin.sum_univ_two]

private theorem prod_lower {ι : Type*} (s : Finset ι) (w : ι → ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hε' : ε ≤ 1) (hw : ∀ i ∈ s, 1 - ε ≤ w i) :
    1 - (s.card : ℝ) * ε ≤ ∏ i ∈ s, w i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hwi := hw i (mem_insert_self _ _)
    have hws : ∀ j ∈ s, 1 - ε ≤ w j := fun j hj => hw j (mem_insert_of_mem hj)
    have hs : 0 ≤ ∏ j ∈ s, w j :=
      prod_nonneg fun j hj => (sub_nonneg.mpr hε').trans (hws j hj)
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, prod_insert hi]
    calc
      1 - ((s.card : ℝ) + 1) * ε ≤ (1 - ε) * (1 - (s.card : ℝ) * ε) := by
        have h : 0 ≤ (s.card : ℝ) * ε * ε :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hε) hε
        linarith only [show (1 - ε) * (1 - (s.card : ℝ) * ε) -
            (1 - ((s.card : ℝ) + 1) * ε) = (s.card : ℝ) * ε * ε by ring, h]
      _ ≤ (1 - ε) * ∏ j ∈ s, w j := mul_le_mul_of_nonneg_left (ih hws) (sub_nonneg.mpr hε')
      _ ≤ w i * ∏ j ∈ s, w j := mul_le_mul_of_nonneg_right hwi hs

private theorem eval_independent_of_treatment {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hr : Function.Injective r)
    {card : Fin n → ℕ} (hc : card (r 2) = 1)
    (M : Model G (fun i => Fin (card i))) (x x' : ∀ i, Fin (card i))
    (hxx' : ∀ i, i ≠ r 0 → x i = x' i) :
    (F.map r).eval M.joint x = (F.map r).eval M.joint x' := by
  have hsub (u v : Fin (card (r 2))) : u = v := by
    apply Fin.ext
    have hu := u.isLt
    have hv := v.isLt
    omega
  have hcond (z : ∀ i, Fin (card i)) : cond M.joint {r 2} {r 0} z = 1 := by
    have hm : marg M.joint ({r 2} ∪ {r 0}) z = marg M.joint {r 0} z := by
      unfold marg
      congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and, singleton_union, mem_insert,
        mem_singleton, forall_eq_or_imp, forall_eq]
      exact and_iff_right (hsub _ _)
    unfold cond
    rw [hm]
    exact div_self (by
      have h := M.marg_doJoint_pos ∅ {r 0} z
      rw [M.doJoint_empty] at h
      exact h.ne')
  have ht (i : Fin 4) (hi : i ≠ 0) : r i ≠ r 0 := hr.ne hi
  have hab : r 2 ∉ ({r 3} : Finset (Fin n)) := by
    simpa only [mem_singleton] using hr.ne (by decide : (2 : Fin 4) ≠ 3)
  have simplify (v : ∀ i, Fin (card i)) :
      (F.map r).eval M.joint v =
        ∑ b : Fin (card (r 3)), ∑ a : Fin (card (r 2)),
          cond M.joint {r 3} ∅ (Function.update (Function.update v (r 3) b) (r 2) a) *
          cond M.joint {r 1} {r 2, r 3} (Function.update (Function.update v (r 3) b) (r 2) a) := by
    simp only [Term.eval, F, Term.map, image_insert, image_singleton, image_empty, List.map,
      List.prod_cons, List.prod_nil, hcond, one_mul, mul_one]
    calc
      _ = ∑ z ∈ off {r 2, r 3} v, cond M.joint {r 3} ∅ z * cond M.joint {r 1} {r 2, r 3} z := by
        refine sum_congr ?_ fun z _ => rfl
        ext z
        simp only [off, mem_filter]
      _ = _ := by
        rw [sum_off_insert hab]
        have hS : off {r 3} v = off (insert (r 3) ∅) v := by simp
        rw [hS, sum_off_insert (notMem_empty (r 3)) v, off_empty, sum_singleton]
  rw [simplify, simplify]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  have hagree (i : Fin n) (hi : i ≠ r 0) :
      Function.update (Function.update x (r 3) b) (r 2) a i =
      Function.update (Function.update x' (r 3) b) (r 2) a i := by
    by_cases h2 : i = r 2
    · subst i
      simp
    by_cases h3 : i = r 3
    · subst i
      simp [Function.update_of_ne h2]
    simp only [Function.update_of_ne h2, Function.update_of_ne h3]
    exact hxx' i hi
  congr 1
  · apply cond_congr
    intro i hi
    simp only [union_empty, mem_singleton] at hi
    subst i
    exact hagree _ (ht 3 (by decide))
  · apply cond_congr
    intro i hi
    simp only [singleton_union, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hagree _ (ht 1 (by decide))
    · exact hagree _ (ht 2 (by decide))
    · exact hagree _ (ht 3 (by decide))

/-- Every directed path from treatment to outcome must pass through A. -/
theorem necessary_no_directed_bypass {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    r 0 ∉ ancestors (bar G {r 2}) {r 1} := by
  intro hbad
  let t : Fin n := r 0
  let y : Fin n := r 1
  let a : Fin n := r 2
  have hta : t ≠ a := hr.ne (by decide)
  have hyt : y ≠ t := hr.ne (by decide)
  let H := bar G {a}
  let R (i : Fin n) := Relation.ReflTransGen (fun p q => p ∈ H q) t i
  have hRy : R y := reachOfAncestor H hbad
  have hstep (i : Fin n) (hi : i ≠ t) (h : R i) : ∃ p ∈ H i, R p := by
    cases h with
    | refl => exact (hi rfl).elim
    | tail h hp => exact ⟨_, hp, h⟩
  have hRa : ¬ R a := by
    intro h
    obtain ⟨p, hp, _⟩ := hstep a hta.symm h
    simp [H, bar] at hp
  let card (i : Fin n) := if i = a then 1 else 2
  have hcard (i : Fin n) : 0 < card i := by unfold card; split <;> decide
  let ε : ℝ := 1 / (4 * ((n : ℝ) + 1))
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεn : (n : ℝ) * ε < 1 / 2 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  have hε' : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let _ : DecidablePred R := Classical.decPred R
  let signal (i : Fin n) (x : ∀ j, Fin (card j)) : Bool :=
    decide (∃ p ∈ H i, R p ∧ (x p).val = 1)
  let M : Model G (fun i => Fin (card i)) :=
    { cpt := fun i x v => pathWeight ε (signal i x) v
      local_ := by
        intro i x x' h
        have hsig : signal i x = signal i x' := by
          unfold signal
          congr 1
          apply propext
          apply exists_congr
          intro p
          apply and_congr_right
          intro hp
          have hp' : p ∈ G i := by
            by_cases hi : i = a
            · simp [H, bar, hi] at hp
            · simpa [H, bar, hi] using hp
          rw [h p hp']
        rw [hsig]
      pos := by
        intro i x v
        unfold pathWeight
        split
        · norm_num
        split_ifs <;> linarith
      norm := by
        intro i x
        apply pathWeight_norm
        unfold card
        split <;> simp }
  let z0 (i : Fin n) : Fin (card i) := ⟨0, hcard i⟩
  let z1 (i : Fin n) : Fin (card i) :=
    ⟨if R i then 1 else 0, by
      by_cases hi : R i
      · have hia : i ≠ a := by rintro rfl; exact hRa hi
        simp [hi, card, hia]
      · simpa [hi] using hcard i⟩
  let x0 := Function.update z1 t (z0 t)
  have hx (i : Fin n) (hi : i ≠ t) : x0 i = z1 i := Function.update_of_ne hi _ _
  have hzero (i : Fin n) : signal i z0 = false := by
    simp [signal, z0]
  have hone (i : Fin n) (hi : i ≠ t) :
      signal i z1 = decide (R i) := by
    unfold signal
    congr 1
    apply propext
    constructor
    · rintro ⟨p, hp, hpr, _⟩
      exact .tail hpr hp
    · intro h
      obtain ⟨p, hp, hpr⟩ := hstep i hi h
      exact ⟨p, hp, hpr, by simp [z1, hpr]⟩
  have hmass (x z : ∀ i, Fin (card i)) (hxt : z t = x t)
      (hw : ∀ i ≠ t, 1 - ε ≤ M.cpt i z (z i)) :
      1 / 2 < M.doJoint {t} x z := by
    unfold Model.doJoint
    rw [ite_eq_left (by simpa using hxt)]
    have hprod := prod_lower (univ \ {t}) (fun i => M.cpt i z (z i)) hε.le hε'.le
      (by simpa using hw)
    have hcard' : ((univ \ {t} : Finset (Fin n)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show (univ \ {t} : Finset (Fin n)).card ≤ n by
        simpa using card_le_card (subset_univ (univ \ {t} : Finset (Fin n))))
    have hm := mul_le_mul_of_nonneg_right hcard' hε.le
    linarith
  have hlow : 1 / 2 < M.doJoint {t} x0 z0 := by
    apply hmass x0 z0
    · simp [x0]
    · intro i hi
      change 1 - ε ≤ pathWeight ε (signal i z0) (z0 i)
      rw [hzero]
      by_cases ha : card i = 1 <;> simp [pathWeight, ha, z0, hε.le]
  have hhigh : 1 / 2 < M.doJoint {t} z1 z1 := by
    apply hmass z1 z1 rfl
    intro i hi
    change 1 - ε ≤ pathWeight ε (signal i z1) (z1 i)
    rw [hone i hi]
    by_cases ha : card i = 1
    · simp [pathWeight, ha, hε.le]
    by_cases hri : R i <;> simp [pathWeight, ha, z1, hri]
  have hy0 : z0 y ≠ x0 y := by
    rw [hx y hyt]
    intro e
    have e' := congrArg Fin.val e
    simp [z0, z1, hRy] at e'
  have he0 : M.effect t y x0 ≤ 1 - M.doJoint {t} x0 z0 := by
    unfold Model.effect marg
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := univ.erase z0) ?_
      (fun i _ _ => M.doJoint_nonneg {t} x0 i)) ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq] at hw
      exact mem_erase.mpr ⟨by rintro rfl; exact hy0 hw, mem_univ _⟩
    · have h := sum_erase_add univ (fun i => M.doJoint {t} x0 i) (mem_univ z0)
      rw [M.sum_doJoint hG] at h
      linarith
  have he1 : M.doJoint {t} z1 z1 ≤ M.effect t y z1 := by
    unfold Model.effect marg
    exact single_le_sum (fun i _ => M.doJoint_nonneg {t} z1 i) (by simp)
  have he : M.effect t y x0 = M.effect t y z1 := by
    rw [← hv card M x0, ← hv card M z1]
    exact eval_independent_of_treatment hr (by simp [card, a]) M x0 z1 hx
  linarith

private theorem parentsClosed {n : ℕ} (G : Graph (Fin n)) (S : Finset (Fin n)) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have hsub (U : Finset (Fin n)) : U ⊆ f U := subset_union_left
  let m := Fintype.card (Fin n)
  change f (f^[m] S) = f^[m] S
  by_contra heq
  have hne (j : ℕ) (hj : j ≤ m) : f (f^[j] S) ≠ f^[j] S := by
    intro hfix
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj
    have hsame : f^[m] S = f^[j] S := by
      rw [hk, Nat.add_comm, Function.iterate_add_apply, Function.iterate_fixed hfix]
    exact heq (by rw [hsame, hfix])
  have hgrow (j : ℕ) (hj : j ≤ m) : ((f^[j] S).card) < ((f^[j + 1] S).card) := by
    rw [Function.iterate_succ_apply']
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub _, (hne j hj).symm⟩)
  have hcard : ∀ j ≤ m + 1, j ≤ ((f^[j] S).card) := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      exact Nat.lt_of_le_of_lt (ih (by omega)) (hgrow j (by omega))
  have hmax : ((f^[m + 1] S).card) ≤ m := card_le_univ _
  have hmin := hcard (m + 1) (Nat.le_refl _)
  omega

private theorem ancestorOfReach {n : ℕ} (G : Graph (Fin n))
    {S : Finset (Fin n)} {i y : Fin n} (hy : y ∈ S)
    (h : Relation.ReflTransGen (fun p q => p ∈ G q) i y) : i ∈ ancestors G S := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    unfold ancestors
    generalize Fintype.card (Fin n) = k
    induction k with
    | zero => exact hy
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  | head hp _ ih =>
    rw [← parentsClosed G S]
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨_, ih, hp⟩

/-- Cutting arrows into treatment and A separates treatment and outcome given A. -/
theorem necessary_mediation_separation {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    DSep (bar G {r 0, r 2}) {r 1} {r 0} {r 2} := by
  let t : Fin n := r 0
  let y : Fin n := r 1
  let a : Fin n := r 2
  let K := bar G {t, a}
  have hta : t ≠ a := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyt : y ≠ t := hr.ne (by decide)
  have hnot := necessary_no_directed_bypass G hG r hr hv
  have hroot (i : Fin n) (hi : i = t ∨ i = a) : K i = ∅ := by
    simp [K, bar, hi]
  have hrootPath {i c : Fin n} (hi : i = t ∨ i = a)
      (hp : Relation.ReflTransGen (fun p q => p ∈ K q) c i) : c = i := by
    cases hp with
    | refl => rfl
    | tail _ hp => rw [hroot _ hi] at hp; simp at hp
  have hsub (p q : Fin n) (hp : p ∈ K q) : p ∈ bar G {a} q := by
    by_cases h : q = a
    · rw [hroot _ (Or.inr h)] at hp
      simp at hp
    · by_cases ht : q = t
      · rw [hroot _ (Or.inl ht)] at hp
        simp at hp
      · simpa [bar, K, h, ht] using hp
  let S : Finset (Fin n) := {y} ∪ {t} ∪ {a}
  let U := ancestors K S
  have hnoparent {c : Fin n} (hc : c ∈ U) (hp : t ∈ K c) : False := by
    obtain ⟨i, hi, hci⟩ := reachOfAncestorSet K hc
    have hi' : i = y ∨ i = t ∨ i = a := by
      simpa only [S, mem_union, mem_singleton, or_assoc] using hi
    rcases hi' with rfl | hi'
    · apply hnot
      exact ancestorOfReach (bar G {a}) (mem_singleton_self y)
        (Relation.ReflTransGen.mono hsub t y ((Relation.ReflTransGen.single hp).trans hci))
    · rw [hrootPath hi' hci, hroot _ hi'] at hp
      simp at hp
  have hrestrict (i : Fin n) : ¬ moralAdj K U t i := by
    rintro ⟨_, hi, hp | hp | ⟨c, hc, hp, _⟩⟩
    · rw [hroot t (Or.inl rfl)] at hp
      simp at hp
    · exact hnoparent hi hp
    · exact hnoparent hc hp
  have hrestrict' (i : Fin n) : ¬ moralAdj K U i t := by
    rintro ⟨hi, ht, hp | hp | ⟨c, hc, hp, hp'⟩⟩
    exact hrestrict i ⟨ht, hi, Or.inr (Or.inl hp)⟩
    exact hrestrict i ⟨ht, hi, Or.inl hp⟩
    exact hrestrict i ⟨ht, hi, Or.inr (Or.inr ⟨c, hc, hp', hp⟩)⟩
  have hfix : addNeighbours K U {a} {t} = {t} := by
    ext i
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, mem_singleton,
      exists_eq_left, hrestrict, and_false, or_false]
  have havoid (k : ℕ) : t ∉ (addNeighbours K U {a})^[k] {y} := by
    induction k with
    | zero => simpa using hyt.symm
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp [addNeighbours, ih, hrestrict']
  have hS : ({t} ∪ {y} ∪ {a} : Finset (Fin n)) = S := by
    ext i
    simp only [S, mem_union, mem_singleton, or_comm, or_assoc]
  have hd (i : Fin n) (hi : i ≠ a) : ({i} : Finset (Fin n)) \ {a} = {i} := by
    ext j
    simp only [mem_sdiff, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hi⟩⟩
  constructor
  · unfold DSepDir
    rw [hd y hya, hd t hta, disjoint_singleton_right]
    exact havoid _
  · unfold DSepDir
    rw [hS, hd y hya, hd t hta]
    change Disjoint ((addNeighbours K U {a})^[Fintype.card (Fin n)] {t}) {y}
    rw [Function.iterate_fixed hfix]
    simpa using hyt.symm

private theorem marg_insert_constant {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : (∀ i, V i) → ℝ) (S : Finset ι) (b : ι) (h : Subsingleton (V b))
    (z : ∀ i, V i) : marg f (insert b S) z = marg f S z := by
  unfold marg
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp]
  exact and_iff_right (h.elim _ _)

private theorem eval_lower_of_constant_b {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} {card : Fin n → ℕ} (hb : Subsingleton (Fin (card (r 3))))
    (M : Model G (fun i => Fin (card i))) (z : ∀ i, Fin (card i)) :
    cond M.joint {r 2} {r 0} z * cond M.joint {r 1} {r 2} z ≤
      (F.map r).eval M.joint z := by
  have hp (w : ∀ i, Fin (card i)) : 0 < M.joint w :=
    prod_pos fun i _ => M.pos i w (w i)
  have hc (X S : Finset (Fin n)) (w : ∀ i, Fin (card i)) : 0 ≤ cond M.joint X S w :=
    div_nonneg (marg_pos (fun u => (hp u).le) _ (hp w)).le
      (marg_pos (fun u => (hp u).le) _ (hp w)).le
  simp only [Term.eval, F, Term.map, image_insert, image_singleton, image_empty, List.map,
    List.prod_cons, List.prod_nil, mul_one]
  refine le_trans ?_ (single_le_sum (a := z) (f := fun w => cond M.joint {r 2} {r 0} w *
      (cond M.joint {r 3} ∅ w * cond M.joint {r 1} {r 2, r 3} w))
    (fun w _ => mul_nonneg (hc _ _ w) (mul_nonneg (hc _ _ w) (hc _ _ w))) (by simp))
  have hb1 : cond M.joint {r 3} ∅ z = 1 := by
    change marg M.joint ({r 3} ∪ ∅) z / marg M.joint ∅ z = 1
    rw [union_empty]
    change marg M.joint (insert (r 3) ∅) z / _ = _
    rw [marg_insert_constant M.joint ∅ (r 3) hb z]
    exact div_self (marg_pos (fun u => (hp u).le) _ (hp z)).ne'
  have hb2 : cond M.joint {r 1} {r 2, r 3} z = cond M.joint {r 1} {r 2} z := by
    have hden : ({r 2, r 3} : Finset (Fin n)) = insert (r 3) {r 2} :=
      pair_comm _ _
    have hnum : ({r 1} ∪ {r 2, r 3} : Finset (Fin n)) = insert (r 3) ({r 1} ∪ {r 2}) := by
      ext i
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    unfold cond
    rw [hnum, hden, marg_insert_constant M.joint ({r 1} ∪ {r 2}) (r 3) hb z,
      marg_insert_constant M.joint {r 2} (r 3) hb z]
  rw [hb1, hb2, one_mul]

private theorem cond_large_of_two_masses {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : (∀ i, V i) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    {w0 w1 : ∀ i, V i} (h0 : 7 / 16 < f w0) (h1 : 7 / 16 < f w1)
    (v d : ι) (hd : w0 d ≠ w1 d) : 3 / 4 < cond f {v} {d} w1 := by
  have hlow : f w1 ≤ marg f ({v} ∪ {d}) w1 := by
    unfold marg
    exact single_le_sum (fun w _ => hf w) (by simp)
  have hupper : marg f {d} w1 ≤ 1 - f w0 := by
    unfold marg
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := univ.erase w0) ?_
      (fun w _ _ => hf w)) ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq] at hw
      exact mem_erase.mpr ⟨by rintro rfl; exact hd hw, mem_univ _⟩
    · have he := sum_erase_add univ f (mem_univ w0)
      rw [hn] at he
      linarith
  unfold cond
  apply (lt_div_iff₀ (marg_pos hf _ (by linarith : 0 < f w1))).2
  linarith

/-- With B held constant and arrows out of T deleted, no vertex can be
    an ancestor of T, A, and Y simultaneously. -/
theorem necessary_no_common_ancestor {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    let H := under (bar G {r 3}) {r 0, r 3}
    ∀ s : Fin n, s ∉ ancestors H {r 0} ∨ s ∉ ancestors H {r 2} ∨ s ∉ ancestors H {r 1} := by
  classical
  dsimp only
  intro s
  by_contra hs
  push Not at hs
  let t : Fin n := r 0
  let y : Fin n := r 1
  let a : Fin n := r 2
  let b : Fin n := r 3
  let H := under (bar G {b}) {t, b}
  let R (i : Fin n) := Relation.ReflTransGen (fun p q => p ∈ H q) s i
  have ht : R t := reachOfAncestor H hs.1
  have ha : R a := reachOfAncestor H hs.2.1
  have hy : R y := reachOfAncestor H hs.2.2
  have hty : t ≠ y := hr.ne (by decide)
  have hbparent : H b = ∅ := by simp [H, bar, under]
  have hparent {i p : Fin n} (hp : p ∈ H i) : p ∈ G i ∧ p ≠ t ∧ p ≠ b := by
    have h := Finset.mem_sdiff.mp hp
    refine ⟨?_, by simpa using h.2⟩
    by_cases hi : i = b
    · subst i
      rw [hbparent] at hp
      exact (notMem_empty _ hp).elim
    · simpa [bar, hi] using h.1
  have hstep (i : Fin n) (hi : i ≠ s) (h : R i) : ∃ p ∈ H i, R p := by
    cases h with
    | refl => exact (hi rfl).elim
    | tail h hp => exact ⟨_, hp, h⟩
  have hst : s ≠ t := by
    intro h
    have hh : Relation.ReflTransGen (fun p q => p ∈ H q) t y := h ▸ hy
    rcases hh.cases_head with e | ⟨p, hp, _⟩
    · exact hty e
    · exact (hparent hp).2.1 rfl
  have hsb : s ≠ b := by
    intro h
    have hh : Relation.ReflTransGen (fun p q => p ∈ H q) b t := h ▸ ht
    rcases hh.cases_head with e | ⟨p, hp, _⟩
    · exact (hr.ne (by decide : (3 : Fin 4) ≠ 0)) e
    · exact (hparent hp).2.2 rfl
  have hnRb : ¬ R b := by
    intro h
    obtain ⟨p, hp, _⟩ := hstep b (Ne.symm hsb) h
    rw [hbparent] at hp
    exact notMem_empty p hp
  let card (i : Fin n) := if i = b then 1 else 2
  have hcard (i : Fin n) : 0 < card i := by unfold card; split <;> decide
  have hsbCard : card s = 2 := by
    simp [card, hsb]
  have hbCard : card b = 1 := by simp [card]
  have hbSub : Subsingleton (Fin (card (r 3))) := by
    change Subsingleton (Fin (card b))
    rw [hbCard]
    infer_instance
  let ε : ℝ := 1 / (16 * ((n : ℝ) + 1))
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεn : (n : ℝ) * ε < 1 / 8 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  have hε' : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let signal (i : Fin n) (x : ∀ j, Fin (card j)) : Bool :=
    decide (∃ p ∈ H i, R p ∧ (x p).val = 1)
  let M : Model G (fun i => Fin (card i)) :=
    { cpt := fun i x v => if i = s then 1 / 2 else pathWeight ε (signal i x) v
      local_ := by
        intro i x x' h
        have he : signal i x = signal i x' := by
          unfold signal
          congr 1
          apply propext
          apply exists_congr
          intro p
          apply and_congr_right
          intro hp
          rw [h p (hparent hp).1]
        simp only [he]
      pos := by
        intro i x v
        split_ifs with hi
        · norm_num
        unfold pathWeight
        split
        · norm_num
        split_ifs <;> linarith
      norm := by
        intro i x
        by_cases hi : i = s
        · simp only [hi, ite_true, sum_const, card_univ, Fintype.card_fin,
            hsbCard, nsmul_eq_mul]
          norm_num
        · simp only [hi, ite_false]
          apply pathWeight_norm
          unfold card
          split <;> simp }
  let z0 (i : Fin n) : Fin (card i) := ⟨0, hcard i⟩
  let z1 (i : Fin n) : Fin (card i) :=
    ⟨if R i then 1 else 0, by
      by_cases hi : R i
      · have hib : i ≠ b := by rintro rfl; exact hnRb hi
        simp [hi, card, hib]
      · simpa [hi] using hcard i⟩
  let w0 := Function.update z0 t (z1 t)
  have hzero (i : Fin n) : signal i z0 = false := by
    simp [signal, z0]
  have hone (i : Fin n) (hi : i ≠ s) : signal i z1 = decide (R i) := by
    unfold signal
    congr 1
    apply propext
    constructor
    · rintro ⟨p, hp, hpr, _⟩
      exact .tail hpr hp
    · intro h
      obtain ⟨p, hp, hpr⟩ := hstep i hi h
      exact ⟨p, hp, hpr, by simp [z1, hpr]⟩
  have hw0 (i : Fin n) : signal i w0 = false := by
    rw [← hzero i]
    unfold signal
    congr 1
    apply propext
    apply exists_congr
    intro p
    apply and_congr_right
    intro hp
    simp [w0, Function.update_of_ne (hparent hp).2.1]
  have hmass (U : Finset (Fin n)) (hsU : s ∈ U) (z : ∀ i, Fin (card i))
      (hw : ∀ i ∈ U.erase s, 1 - ε ≤ M.cpt i z (z i)) :
      7 / 16 < ∏ i ∈ U, M.cpt i z (z i) := by
    have hp := prod_lower (U.erase s) (fun i => M.cpt i z (z i)) hε.le hε'.le hw
    have hcard' : ((U.erase s).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show (U.erase s).card ≤ n by simpa using card_le_univ (U.erase s))
    have hm := mul_le_mul_of_nonneg_right hcard' hε.le
    rw [← insert_erase hsU, prod_insert (notMem_erase s U)]
    have hhalf : M.cpt s z (z s) = 1 / 2 := by simp [M]
    rw [hhalf]
    linarith
  have hlow : 7 / 16 < M.joint z0 := by
    apply hmass univ (mem_univ s)
    intro i hi
    have his := ne_of_mem_erase hi
    change 1 - ε ≤ (if i = s then 1 / 2 else pathWeight ε (signal i z0) (z0 i))
    rw [ite_eq_right his, hzero]
    by_cases h : card i = 1 <;> simp [pathWeight, h, z0, hε.le]
  have hhigh : 7 / 16 < M.joint z1 := by
    apply hmass univ (mem_univ s)
    intro i hi
    have his := ne_of_mem_erase hi
    change 1 - ε ≤ (if i = s then 1 / 2 else pathWeight ε (signal i z1) (z1 i))
    rw [ite_eq_right his, hone i his]
    by_cases h : card i = 1
    · simp [pathWeight, h, hε.le]
    by_cases hri : R i <;> simp [pathWeight, h, z1, hri]
  have hdo : 7 / 16 < M.doJoint {t} z1 w0 := by
    unfold Model.doJoint
    rw [ite_eq_left (by simp [w0])]
    apply hmass _ (by simp [hst])
    intro i hi
    have his := ne_of_mem_erase hi
    have hit : i ≠ t := by simpa using (mem_sdiff.mp (mem_of_mem_erase hi)).2
    change 1 - ε ≤ (if i = s then 1 / 2 else pathWeight ε (signal i w0) (w0 i))
    rw [ite_eq_right his, hw0]
    have he : w0 i = z0 i := Function.update_of_ne hit _ _
    rw [he]
    by_cases h : card i = 1 <;> simp [pathWeight, h, z0, hε.le]
  have hdiff (i : Fin n) (hi : R i) : z0 i ≠ z1 i := by
    intro e
    have he := congrArg Fin.val e
    simp [z0, z1, hi] at he
  have hnorm : ∑ z, M.joint z = 1 := by
    rw [← M.doJoint_empty z0]
    exact M.sum_doJoint hG ∅ z0
  have hp (z : ∀ i, Fin (card i)) : 0 ≤ M.joint z :=
    prod_nonneg fun i _ => (M.pos i z (z i)).le
  have hat := cond_large_of_two_masses M.joint hp hnorm hlow hhigh a t (hdiff t ht)
  have hya := cond_large_of_two_masses M.joint hp hnorm hlow hhigh y a (hdiff a ha)
  have heval := eval_lower_of_constant_b (r := r) hbSub M z1
  have hm := mul_lt_mul'' hat hya (by norm_num) (by norm_num)
  have hwdiff : w0 y ≠ z1 y := by
    change Function.update z0 t (z1 t) y ≠ z1 y
    rw [Function.update_of_ne hty.symm]
    exact hdiff y hy
  have heff : M.effect t y z1 ≤ 1 - M.doJoint {t} z1 w0 := by
    unfold Model.effect marg
    refine le_trans (sum_le_sum_of_subset_of_nonneg (t := univ.erase w0) ?_
      (fun i _ _ => M.doJoint_nonneg {t} z1 i)) ?_
    · intro w hw
      simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq] at hw
      exact mem_erase.mpr ⟨by rintro rfl; exact hwdiff hw, mem_univ _⟩
    · have he := sum_erase_add univ (fun i => M.doJoint {t} z1 i) (mem_univ w0)
      rw [M.sum_doJoint hG] at he
      linarith
  have heq := hv card M z1
  change (F.map r).eval M.joint z1 = M.effect t y z1 at heq
  change cond M.joint {a} {t} z1 * cond M.joint {y} {a} z1 ≤
    (F.map r).eval M.joint z1 at heval
  linarith

private theorem dsepDir_of_no_shared_ancestor {n : ℕ} (G : Graph (Fin n))
    (u v : Fin n) (hdis : Disjoint (ancestors G {u}) (ancestors G {v})) :
    DSepDir G {u} {v} ∅ := by
  let U := ancestors G {u}
  let W := ancestors G {v}
  let S := ancestors G ({u} ∪ {v} ∪ ∅)
  have hsplit {i : Fin n} (hi : i ∈ S) : i ∈ U ∨ i ∈ W := by
    obtain ⟨j, hj, hreach⟩ := reachOfAncestorSet G hi
    simp only [union_empty, mem_union, mem_singleton] at hj
    rcases hj with hj | hj
    · subst j
      exact Or.inl (ancestorOfReach G (mem_singleton_self u) hreach)
    · subst j
      exact Or.inr (ancestorOfReach G (mem_singleton_self v) hreach)
  have hclosed {p q w : Fin n} (hp : p ∈ G q) (hq : q ∈ ancestors G {w}) :
      p ∈ ancestors G {w} :=
    ancestorOfReach G (mem_singleton_self w)
      ((Relation.ReflTransGen.single hp).trans (reachOfAncestor G hq))
  have hmoral {i j : Fin n} (hi : i ∈ U) (h : moralAdj G S i j) : j ∈ U := by
    rcases h with ⟨_, hj, hji | hij | ⟨c, hc, hic, hjc⟩⟩
    · exact hclosed hji hi
    · rcases hsplit hj with hj | hj
      · exact hj
      · exact (Finset.disjoint_left.mp hdis hi (hclosed hij hj)).elim
    · rcases hsplit hc with hc | hc
      · exact hclosed hjc hc
      · exact (Finset.disjoint_left.mp hdis hi (hclosed hic hc)).elim
  have hstart : u ∈ U := ancestorOfReach G (mem_singleton_self u) .refl
  have hend : v ∈ W := ancestorOfReach G (mem_singleton_self v) .refl
  have hreach (k : ℕ) : (addNeighbours G S ∅)^[k] {u} ⊆ U := by
    induction k with
    | zero =>
      intro i hi
      rw [Function.iterate_zero_apply, mem_singleton] at hi
      rwa [hi]
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi
      simp [addNeighbours] at hi
      rcases hi with hi | ⟨j, hj, hm⟩
      · exact ih hi
      · exact hmoral (ih hj) hm
  unfold DSepDir
  simp only [sdiff_empty, disjoint_singleton_right]
  exact fun hv => Finset.disjoint_left.mp hdis (hreach _ hv) hend

private theorem sum_at_two_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ) (hf : ∀ z, 0 ≤ f z) {u v : ι} (hne : u ≠ v)
    (hu : u ∈ S) (hv : v ∈ S) : f u + f v ≤ ∑ z ∈ S, f z := by
  have hsub : ({u, v} : Finset ι) ⊆ S := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hv
  have h := sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun z _ _ => hf z)
  simpa [hne] using h

private theorem sum_at_two_complement {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f : ι → ℝ) (hf : ∀ z, 0 ≤ f z) (hn : ∑ z, f z = 1)
    {u v : ι} (hne : u ≠ v) (hu : u ∉ S) (hv : v ∉ S) :
    (∑ z ∈ S, f z) ≤ 1 - (f u + f v) := by
  have h := sum_at_two_le (univ \ S) f hf hne (by simp [hu]) (by simp [hv])
  have hsplit : (∑ z ∈ (univ \ S), f z) + (∑ z ∈ S, f z) = 1 := by
    rw [sum_sdiff (subset_univ S), hn]
  linarith

private theorem noisy_or_obstruction {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    let H := under (bar G {r 3}) {r 0, r 3}
    Disjoint (ancestors H {r 0}) (ancestors H {r 2}) ∨
      Disjoint (ancestors H {r 1}) (ancestors H {r 2}) := by
  classical
  dsimp only
  by_contra h
  push Not at h
  obtain ⟨s, hst, hsa⟩ := not_disjoint_iff.mp h.1
  obtain ⟨q, hqy, hqa⟩ := not_disjoint_iff.mp h.2
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  let H := under (bar G {b}) {t, b}
  let R := fun i j : Fin n => Relation.ReflTransGen (fun p w => p ∈ H w) i j
  have hS (i j : Fin n) : i ∈ ancestors H {j} ↔ R i j :=
    ⟨reachOfAncestor H, ancestorOfReach H (mem_singleton_self j)⟩
  have hst' : R s t := (hS _ _).mp hst
  have hsa' : R s a := (hS _ _).mp hsa
  have hqy' : R q y := (hS _ _).mp hqy
  have hqa' : R q a := (hS _ _).mp hqa
  have hnsy : ¬ R s y := by
    intro hsy
    rcases necessary_no_common_ancestor G hG r hr hv s with h | h | h
    · exact h hst
    · exact h hsa
    · exact h ((hS _ _).mpr hsy)
  have hnqt : ¬ R q t := by
    intro hqt
    rcases necessary_no_common_ancestor G hG r hr hv q with h | h | h
    · exact h ((hS _ _).mpr hqt)
    · exact h hqa
    · exact h hqy
  have hnsq : ¬ R s q := fun h => hnsy (h.trans hqy')
  have hsq : s ≠ q := fun h => hnsq (h ▸ .refl)
  have htb : t ≠ b := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  have hyt : y ≠ t := hr.ne (by decide)
  have hat : a ≠ t := hr.ne (by decide)
  have hparent {i p : Fin n} (hp : p ∈ H i) : p ∈ G i ∧ p ≠ t ∧ p ≠ b := by
    have hp' := mem_sdiff.mp hp
    refine ⟨?_, by simpa using hp'.2⟩
    by_cases hi : i = b
    · simp [H, bar, under, hi] at hp
    · simpa [bar, hi] using hp'.1
  have hsb : s ≠ b := by
    rintro rfl
    rcases hst'.cases_head with h | ⟨p, hp, _⟩
    · exact htb h.symm
    · exact (hparent hp).2.2 rfl
  have hqb : q ≠ b := by
    rintro rfl
    rcases hqy'.cases_head with h | ⟨p, hp, _⟩
    · exact hyb h.symm
    · exact (hparent hp).2.2 rfl
  have hnt (i : Fin n) (hi : i ≠ t) : ¬ R t i := by
    intro h
    rcases h.cases_head with h | ⟨p, hp, _⟩
    · exact hi h.symm
    · exact (hparent hp).2.1 rfl
  have hst_ne : s ≠ t := fun h => hnt a hat (h ▸ hsa')
  have hqt_ne : q ≠ t := fun h => hnt y hyt (h ▸ hqy')
  have hnb (i : Fin n) (hi : i ≠ b) : ¬ R i b := by
    intro h
    cases h with
    | refl => exact hi rfl
    | tail _ hp => simp [H, bar, under] at hp
  have hstep {u i : Fin n} (hi : i ≠ u) (h : R u i) : ∃ p ∈ H i, R u p := by
    cases h with
    | refl => exact (hi rfl).elim
    | tail h hp => exact ⟨_, hp, h⟩
  let card (i : Fin n) : ℕ := if i = b then 1 else 2
  have hcard (i : Fin n) : 0 < card i := by unfold card; split <;> decide
  have hsub : Subsingleton (Fin (card b)) := by
    have h : card b = 1 := by simp [card]
    rw [h]; infer_instance
  let ε : ℝ := 1 / (100 * ((n : ℝ) + 1))
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεn : (n : ℝ) * ε < 1 / 100 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  have hε' : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let bit (l m : Bool) (i : Fin n) : Prop := (l = true ∧ R s i) ∨ (m = true ∧ R q i)
  let w (l m : Bool) (i : Fin n) : Fin (card i) :=
    ⟨if bit l m i then 1 else 0, by
      by_cases hi : i = b
      · subst i
        simp [bit, card, hnb _ hsb, hnb _ hqb]
      · simp only [card, hi, ite_false]
        split <;> decide⟩
  let signal (i : Fin n) (x : ∀ j, Fin (card j)) : Bool :=
    decide (∃ p ∈ H i, (x p).val = 1)
  let M : Model G (fun i => Fin (card i)) :=
    { cpt := fun i x v => if i = s ∨ i = q then 1 / 2 else pathWeight ε (signal i x) v
      local_ := by
        intro i x x' h
        have he : signal i x = signal i x' := by
          unfold signal
          congr 1
          apply propext
          apply exists_congr
          intro p
          apply and_congr_right
          intro hp
          rw [h p (hparent hp).1]
        simp only [he]
      pos := by
        intro i x v
        split_ifs with hi
        · norm_num
        unfold pathWeight
        split
        · norm_num
        split_ifs <;> linarith
      norm := by
        intro i x
        by_cases hi : i = s ∨ i = q
        · have hib : i ≠ b := hi.elim (fun e => e ▸ hsb) (fun e => e ▸ hqb)
          simp [hi, card, hib]
        · simp only [hi, ite_false]
          apply pathWeight_norm
          unfold card
          split <;> simp }
  have hbitstep (l m : Bool) (i : Fin n) (hi : i ≠ s ∧ i ≠ q) :
      (∃ p ∈ H i, (w l m p).val = 1) ↔ bit l m i := by
    constructor
    · rintro ⟨p, hp, hw⟩
      have hw' : bit l m p := by
        simpa [w, ite_eq_left_iff] using hw
      rcases hw' with ⟨hl, hs⟩ | ⟨hm, hq⟩
      · exact Or.inl ⟨hl, .tail hs hp⟩
      · exact Or.inr ⟨hm, .tail hq hp⟩
    · rintro (⟨hl, hs⟩ | ⟨hm, hq⟩)
      · obtain ⟨p, hp, hsp⟩ := hstep hi.1 hs
        have h : bit l m p := Or.inl ⟨hl, hsp⟩
        exact ⟨p, hp, by simp [w, h]⟩
      · obtain ⟨p, hp, hqp⟩ := hstep hi.2 hq
        have h : bit l m p := Or.inr ⟨hm, hqp⟩
        exact ⟨p, hp, by simp [w, h]⟩
  have hsignal (i : Fin n) (l m : Bool) (hi : i ≠ s ∧ i ≠ q) :
      signal i (w l m) = decide (bit l m i) := by
    unfold signal
    congr 1
    exact propext (hbitstep l m i hi)
  have hwgt (i : Fin n) (x : ∀ j, Fin (card j)) (l m : Bool) (hi : i ≠ s ∧ i ≠ q)
      (hsig : signal i x = signal i (w l m)) :
      1 - ε ≤ M.cpt i x (w l m i) := by
    change 1 - ε ≤ (if i = s ∨ i = q then 1 / 2 else pathWeight ε _ _)
    rw [ite_eq_right (not_or_intro hi.1 hi.2), hsig, hsignal i l m hi]
    by_cases hib : card i = 1
    · simp [pathWeight, hib, hε.le]
    by_cases h : bit l m i <;> simp [pathWeight, hib, w, h]
  have hmasses (U : Finset (Fin n)) (hsU : s ∈ U) (hqU : q ∈ U)
      (x : ∀ j, Fin (card j))
      (hw : ∀ i ∈ (U.erase s).erase q, 1 - ε ≤ M.cpt i x (x i)) :
      99 / 400 < ∏ i ∈ U, M.cpt i x (x i) := by
    let D := (U.erase s).erase q
    have hqE : q ∈ U.erase s := mem_erase.mpr ⟨hsq.symm, hqU⟩
    have hcard' : (D.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show D.card ≤ n by simpa using card_le_univ D)
    have hp := prod_lower D (fun i => M.cpt i x (x i)) hε.le hε'.le hw
    have hm := mul_le_mul_of_nonneg_right hcard' hε.le
    rw [← insert_erase hsU, prod_insert (notMem_erase s U),
      ← insert_erase hqE, prod_insert (notMem_erase q (U.erase s))]
    have hsC : M.cpt s x (x s) = 1 / 2 := by simp [M]
    have hqC : M.cpt q x (x q) = 1 / 2 := by simp [M]
    rw [hsC, hqC]
    linarith
  have hobs (l m : Bool) : 99 / 400 < M.joint (w l m) := by
    apply hmasses _ (mem_univ s) (mem_univ q)
    intro i hi
    exact hwgt i _ l m
      ⟨ne_of_mem_erase (mem_of_mem_erase hi), ne_of_mem_erase hi⟩ rfl
  let z := w true true
  let d (l m : Bool) := Function.update (w l m) t (z t)
  have hdsignal (l m : Bool) (i : Fin n) : signal i (d l m) = signal i (w l m) := by
    unfold signal
    congr 1
    apply propext
    apply exists_congr
    intro p
    apply and_congr_right
    intro hp
    simp [d, Function.update_of_ne (hparent hp).2.1]
  have hdo (l m : Bool) : 99 / 400 < M.doJoint {t} z (d l m) := by
    unfold Model.doJoint
    rw [ite_eq_left (by simp [d])]
    apply hmasses _ (by simp [hst_ne]) (by simp [hqt_ne])
    intro i hi
    have hi' := mem_of_mem_erase (mem_of_mem_erase hi)
    have hit : i ≠ t := by simpa using hi'
    have he : d l m i = w l m i := Function.update_of_ne hit _ _
    rw [he]
    exact hwgt i _ l m ⟨ne_of_mem_erase (mem_of_mem_erase hi), ne_of_mem_erase hi⟩
      (hdsignal l m i)
  have htval (l m : Bool) : (w l m t).val = if l then 1 else 0 := by
    simp [w, bit, hst', hnqt]
  have hyval (l m : Bool) : (w l m y).val = if m then 1 else 0 := by
    simp [w, bit, hqy', hnsy]
  have haval (l m : Bool) : (w l m a).val = if l || m then 1 else 0 := by
    cases l <;> cases m <;> simp [w, bit, hsa', hqa']
  have hnorm : ∑ x, M.joint x = 1 := by
    rw [← M.doJoint_empty z]
    exact M.sum_doJoint hG ∅ z
  have hpos (x : ∀ i, Fin (card i)) : 0 < M.joint x := prod_pos fun i _ => M.pos i x (x i)
  have hnneg (x : ∀ i, Fin (card i)) : 0 ≤ M.joint x := (hpos x).le
  have htEq (l m : Bool) : w l m t = z t ↔ l = true := by
    rw [← Fin.val_inj, htval]
    rw [show (z t).val = 1 from htval true true]
    cases l <;> decide
  have hyEq (l m : Bool) : w l m y = z y ↔ m = true := by
    rw [← Fin.val_inj, hyval, show (z y).val = 1 from hyval true true]
    cases m <;> decide
  have haEq (l m : Bool) : w l m a = z a ↔ (l || m) = true := by
    rw [← Fin.val_inj, haval, show (z a).val = 1 from haval true true]
    cases l <;> cases m <;> decide
  have hdif (l m l' m' : Bool) (h : l ≠ l' ∨ m ≠ m') : w l m ≠ w l' m' := by
    intro e
    rcases h with h | h
    · have he := congrArg (fun x : ∀ i, Fin (card i) => (x t).val) e
      simp only [htval] at he
      cases l <;> cases l' <;> simp_all
    · have he := congrArg (fun x : ∀ i, Fin (card i) => (x y).val) e
      simp only [hyval] at he
      cases m <;> cases m' <;> simp_all
  have hatt : 9 / 10 < cond M.joint {a} {t} z := by
    have hnume : M.joint (w true false) + M.joint z ≤ marg M.joint ({a} ∪ {t}) z := by
      unfold marg
      apply sum_at_two_le _ _ hnneg (hdif _ _ _ _ (Or.inr (by decide)))
      · simp [haEq, htEq]
      · simp [z]
    have hdene : marg M.joint {t} z ≤ 1 - (M.joint (w false false) + M.joint (w false true)) := by
      unfold marg
      exact sum_at_two_complement _ _ hnneg hnorm (hdif _ _ _ _ (Or.inr (by decide)))
        (by simp [htEq]) (by simp [htEq])
    unfold cond
    apply (lt_div_iff₀ (marg_pos hnneg _ (hpos z))).2
    linarith [hobs true false, hobs true true, hobs false false, hobs false true]
  have hyaa : 3 / 5 < cond M.joint {y} {a} z := by
    have hnume : M.joint (w false true) + M.joint z ≤ marg M.joint ({y} ∪ {a}) z := by
      unfold marg
      apply sum_at_two_le _ _ hnneg (hdif _ _ _ _ (Or.inl (by decide)))
      · simp [haEq, hyEq]
      · simp [z]
    have hdene : marg M.joint {a} z ≤ 1 - M.joint (w false false) := by
      unfold marg
      refine le_trans (sum_le_sum_of_subset_of_nonneg (t := univ.erase (w false false)) ?_
        (fun i _ _ => hnneg i)) ?_
      · intro x hx
        simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq] at hx
        exact mem_erase.mpr ⟨by rintro rfl; simp [haEq] at hx, mem_univ _⟩
      · have h := sum_erase_add univ M.joint (mem_univ (w false false))
        rw [hnorm] at h
        linarith
    unfold cond
    apply (lt_div_iff₀ (marg_pos hnneg _ (hpos z))).2
    linarith [hobs false true, hobs true true, hobs false false]
  have hdiffdo : d false false ≠ d true false := by
    intro h
    have e := congrFun h a
    simp only [d, Function.update_of_ne hat] at e
    have ea := congrArg Fin.val e
    simp [haval] at ea
  have heff : M.effect t y z < 51 / 100 := by
    unfold Model.effect marg
    have h := sum_at_two_complement (univ.filter fun x : ∀ i, Fin (card i) =>
      ∀ i ∈ ({y} : Finset (Fin n)), x i = z i) _ (M.doJoint_nonneg {t} z) (M.sum_doJoint hG {t} z)
      hdiffdo
      (by simp [d, Function.update_of_ne hyt, hyEq])
      (by simp [d, Function.update_of_ne hyt, hyEq])
    refine lt_of_le_of_lt ?_ (show 1 - (M.doJoint {t} z (d false false) +
      M.doJoint {t} z (d true false)) < (51 : ℝ) / 100 by
        linarith only [hdo false false, hdo true false])
    convert h using 2
    ext x
    simp
  have hlarge := mul_lt_mul'' hatt hyaa (by norm_num) (by norm_num)
  have hbnd : cond M.joint {a} {t} z * cond M.joint {y} {a} z ≤
      (F.map r).eval M.joint z := eval_lower_of_constant_b (r := r) hsub M z
  have heq : (F.map r).eval M.joint z = M.effect t y z := hv card M z
  linarith

/-- With B isolated and arrows out of T deleted, A cannot be marginally
    connected both to T and to Y. -/
theorem necessary_isolated_b_separation {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    let H := under (bar G {r 3}) {r 0, r 3}
    DSep H {r 2} {r 0} ∅ ∨ DSep H {r 2} {r 1} ∅ := by
  intro H
  rcases noisy_or_obstruction G hG r hr hv with h | h
  · exact Or.inl ⟨dsepDir_of_no_shared_ancestor H _ _ h.symm,
      dsepDir_of_no_shared_ancestor H _ _ h⟩
  · exact Or.inr ⟨dsepDir_of_no_shared_ancestor H _ _ h.symm,
      dsepDir_of_no_shared_ancestor H _ _ h⟩

theorem necessary_partial_stronger : Necessary F
    (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2])
      (.or (.dsep ⟨[3], [0, 3]⟩ [2] [0] []) (.dsep ⟨[3], [0, 3]⟩ [2] [1] []))) := by
  intro n G hG r hr hv
  simp only [Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, under_empty,
    LawfulSingleton.insert_empty_eq]
  exact ⟨necessary_mediation_separation G hG r hr hv,
    necessary_isolated_b_separation G hG r hr hv⟩

private theorem dsepDir_condition_root {n : ℕ} (G : Graph (Fin n))
    (X Y : Finset (Fin n)) (b : Fin n) (hb : G b = ∅)
    (h : DSepDir G X Y ∅) : DSepDir G X Y {b} := by
  let U := ancestors G (X ∪ Y)
  let U' := ancestors G (X ∪ Y ∪ {b})
  have hproject {i : Fin n} (hi : i ∈ U') (hne : i ≠ b) : i ∈ U := by
    obtain ⟨j, hj, hp⟩ := reachOfAncestorSet G hi
    rcases mem_union.mp hj with hj | hj
    · exact ancestorOfReach G hj hp
    · obtain rfl := mem_singleton.mp hj
      cases hp with
      | refl => exact (hne rfl).elim
      | tail _ hp => simp [hb] at hp
  have hmoral {i j : Fin n} (hib : i ≠ b) (hjb : j ≠ b)
      (hm : moralAdj G U' i j) : moralAdj G U i j := by
    refine ⟨hproject hm.1 hib, hproject hm.2.1 hjb, ?_⟩
    rcases hm.2.2 with hp | hp | ⟨c, hc, hic, hjc⟩
    · exact Or.inl hp
    · exact Or.inr (Or.inl hp)
    · have hcb : c ≠ b := by rintro rfl; simp [hb] at hic
      exact Or.inr (Or.inr ⟨c, hproject hc hcb, hic, hjc⟩)
  have hloop (k : ℕ) :
      ∀ i ∈ (addNeighbours G U' {b})^[k] (X \ {b}),
        i ≠ b ∧ i ∈ (addNeighbours G U ∅)^[k] X := by
    induction k with
    | zero => intro i hi; exact ⟨by simpa using (mem_sdiff.mp hi).2, (mem_sdiff.mp hi).1⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter,
        mem_univ, true_and, mem_singleton, notMem_empty]
      intro i hi
      rcases hi with hi | ⟨hib, j, hj, hm⟩
      · exact ⟨(ih i hi).1, Or.inl (ih i hi).2⟩
      · exact ⟨hib, Or.inr ⟨by simp, j, (ih j hj).2, hmoral (ih j hj).1 hib hm⟩⟩
  unfold DSepDir at h ⊢
  simp only [union_empty, sdiff_empty] at h
  exact disjoint_left.mpr fun i hi hj =>
    disjoint_left.mp h (hloop _ i hi).2 (mem_sdiff.mp hj).1

private theorem dsepDir_of_agree_on_ancestors {n : ℕ} (G H : Graph (Fin n))
    (X Y Z : Finset (Fin n))
    (he : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), H i = G i)
    (h : DSepDir H X Y Z) : DSepDir G X Y Z := by
  let S := X ∪ Y ∪ Z
  let U := ancestors G S
  have hstep (W : Finset (Fin n)) (hW : W ⊆ U) : addParents H W = addParents G W := by
    ext i
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    exact or_congr_right (exists_congr fun j =>
      and_congr_right fun hj => by rw [he j (hW hj)])
  have hloop (k : ℕ) : (addParents G)^[k] S ⊆ U ∧
      (addParents H)^[k] S = (addParents G)^[k] S := by
    induction k with
    | zero => exact ⟨fun i hi => ancestorOfReach G hi .refl, rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply']
      refine ⟨?_, by rw [ih.2, hstep _ ih.1]⟩
      intro i hi
      change i ∈ ancestors G S
      rw [← parentsClosed G S]
      simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi ⊢
      rcases hi with hi | ⟨j, hj, hp⟩
      · exact Or.inl (ih.1 hi)
      · exact Or.inr ⟨j, ih.1 hj, hp⟩
  have hU : ancestors H S = U := (hloop _).2
  have hmoral (i j : Fin n) : moralAdj H U i j ↔ moralAdj G U i j := by
    simp only [moralAdj]
    by_cases hi : i ∈ U
    · by_cases hj : j ∈ U
      · simp only [hi, hj, true_and, he i hi, he j hj]
        exact or_congr_right (or_congr_right (exists_congr fun c =>
          and_congr_right fun hc => by rw [he c hc]))
      · simp [hj]
    · simp [hi]
  have hf : addNeighbours H U Z = addNeighbours G U Z := by
    funext R
    ext j
    simp [addNeighbours, hmoral]
  unfold DSepDir at h ⊢
  dsimp only at h ⊢
  rw [hU, hf] at h
  exact h

/-- The full criterion follows when B is isolated and T reaches neither A nor Y. -/
theorem necessary_of_isolated_b {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hba : G (r 3) = ∅) (hbd : ∀ i, r 3 ∉ G i)
    (hta : r 0 ∉ ancestors G {r 2}) (hty : r 0 ∉ ancestors G {r 1}) :
    C.Holds G r := by
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  have hb' : ∀ i, b ∉ G i := hbd
  have hbgraph : under (bar G {b}) {t, b} = under G {t} := by
    funext i
    ext j
    by_cases hi : i = b
    · simp [under, bar, hi, hba, b]
    · simp only [under, bar, mem_singleton, hi, ite_false, mem_sdiff, mem_insert, not_or]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun e => hb' i (e ▸ h.1)⟩⟩
  obtain ⟨rank, hrank⟩ := hG
  have hrankPath {i j : Fin n} (p : Relation.ReflTransGen (fun x y => x ∈ G y) i j) :
      rank i ≤ rank j := by
    induction p with
    | refl => exact le_rfl
    | tail _ hp ih => exact ih.trans (le_of_lt (hrank _ _ hp))
  have hagree (v w : Fin n)
      (hv : v = t ∨ t ∉ ancestors G {v}) (hw : w = t ∨ t ∉ ancestors G {w}) :
      ∀ i ∈ ancestors G ({v} ∪ {w} ∪ (∅ : Finset (Fin n))), under G {t} i = G i := by
    intro i hi
    obtain ⟨j, hj, hp⟩ := reachOfAncestorSet G hi
    have hj' : j = t ∨ t ∉ ancestors G {j} := by
      simp only [union_empty, mem_union, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact hv
      · exact hw
    have hn : t ∉ G i := by
      intro hg
      rcases hj' with rfl | hnoj
      · exact (not_lt_of_ge (hrankPath hp)) (hrank _ _ hg)
      · exact hnoj (ancestorOfReach G (mem_singleton_self j)
          (Relation.ReflTransGen.head hg hp))
    ext j
    by_cases h : j = t
    · subst j; simp [under, hn]
    · simp [under, h]
  have hsep (v w : Fin n) (hv : v = t ∨ t ∉ ancestors G {v})
      (hw : w = t ∨ t ∉ ancestors G {w}) (h : DSep (under G {t}) {v} {w} ∅) :
      DSep G {v} {w} ∅ :=
    ⟨dsepDir_of_agree_on_ancestors G _ _ _ _ (hagree v w hv hw) h.1,
      dsepDir_of_agree_on_ancestors G _ _ _ _ (hagree w v hw hv) h.2⟩
  have hab : DSep G {a} {b} ∅ := by
    have hd : Disjoint (ancestors G {a}) (ancestors G {b}) := by
      apply disjoint_left.mpr
      intro i hia hib
      have hpath : Relation.ReflTransGen (fun x y => x ∈ G y) i b := reachOfAncestor G hib
      have hi : i = b := by
        cases hpath with
        | refl => rfl
        | tail _ hp => simp [b, hba] at hp
      subst i
      rcases (reachOfAncestor G hia).cases_head with he | ⟨j, hp, _⟩
      · exact (hr.ne (by decide : (3 : Fin 4) ≠ 2)) he
      · exact hbd j hp
    exact ⟨dsepDir_of_no_shared_ancestor G _ _ hd,
      dsepDir_of_no_shared_ancestor G _ _ hd.symm⟩
  have hout := necessary_isolated_b_separation G ⟨rank, hrank⟩ r hr hv
  change DSep (under (bar G {b}) {t, b}) {a} {t} ∅ ∨
    DSep (under (bar G {b}) {t, b}) {a} {y} ∅ at hout
  rw [hbgraph] at hout
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  rcases hout with h | h
  · exact Or.inr (Or.inr (Or.inl
      ⟨hty, hsep a t (Or.inr hta) (Or.inl rfl) h, hab⟩))
  · have hs := hsep a y (Or.inr hta) (Or.inr hty) h
    exact Or.inl ⟨hty, dsepDir_condition_root G _ _ b hba hs.2,
      dsepDir_condition_root G _ _ b hba hs.1⟩

private theorem joint_eq_mul_do_of_agree {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i)))
    (U : Finset (Fin n)) (hU : ∀ i ∈ U, G i ⊆ U)
    {v w : ∀ i, Fin (card i)} (hw : ∀ i ∈ U, w i = v i) :
    M.joint w = (∏ i ∈ U, M.cpt i v (v i)) * M.doJoint U v w := by
  unfold Model.joint Model.doJoint
  rw [ite_eq_left hw, ← prod_sdiff (subset_univ U), mul_comm]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [M.local_ i w v fun j hj => hw j (hU i hi hj), hw i hi]

private theorem marg_le_of_uniform_do_bound {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i))) (hG : Acyclic G)
    (U : Finset (Fin n)) (hU : ∀ i ∈ U, G i ⊆ U) {D : Finset (Fin n)}
    (hD : D ⊆ U) (y : Fin n) (x : ∀ i, Fin (card i)) (δ : ℝ)
    (hbound : ∀ v : ∀ i, Fin (card i), (∀ i ∈ D, v i = x i) →
      marg (M.doJoint U v) {y} x ≤ δ) :
    marg M.joint ({y} ∪ D) x ≤ δ * marg M.joint D x := by
  let reset (w : ∀ i, Fin (card i)) (i : Fin n) := if i ∈ U then w i else x i
  have hsplit (S : Finset (Fin n)) :
      marg M.joint S x =
        ∑ v, ∑ w ∈ ((univ.filter fun w : ∀ i, Fin (card i) =>
          ∀ i ∈ S, w i = x i).filter fun w => reset w = v), M.joint w := by
    unfold marg
    rw [← sum_fiberwise _ reset]
    refine sum_congr rfl fun v _ => sum_congr ?_ (fun w _ => rfl)
    ext w
    simp only [mem_filter]
  rw [hsplit, hsplit, mul_sum]
  apply sum_le_sum
  intro v _
  by_cases hv : reset v = v ∧ ∀ i ∈ D, v i = x i
  · have hfiber (w : ∀ i, Fin (card i)) :
        reset w = v ↔ ∀ i ∈ U, w i = v i := by
      constructor
      · intro hw i hi
        simpa [reset, hi] using congrFun hw i
      · intro hw
        funext i
        by_cases hi : i ∈ U
        · simpa [reset, hi] using hw i hi
        · simpa [reset, hi] using congrFun hv.1 i
    have hfull :
        ((univ.filter fun w : ∀ i, Fin (card i) => ∀ i ∈ D, w i = x i).filter
          fun w => reset w = v) =
          univ.filter (fun w : ∀ i, Fin (card i) => ∀ i ∈ U, w i = v i) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, hfiber]
      exact and_iff_right_of_imp fun hw i hi => (hw i (hD hi)).trans (hv.2 i hi)
    have hy :
        ((univ.filter fun w : ∀ i, Fin (card i) => ∀ i ∈ {y} ∪ D, w i = x i).filter
          fun w => reset w = v) =
          univ.filter (fun w : ∀ i, Fin (card i) =>
            w y = x y ∧ ∀ i ∈ U, w i = v i) := by
      ext w
      simp only [mem_filter, mem_univ, true_and, hfiber, singleton_union, mem_insert,
        forall_eq_or_imp]
      constructor
      · rintro ⟨⟨h₁, _⟩, h₂⟩
        exact ⟨h₁, h₂⟩
      · rintro ⟨h₁, h₂⟩
        exact ⟨⟨h₁, fun i hi => (h₂ i (hD hi)).trans (hv.2 i hi)⟩, h₂⟩
    erw [hfull, hy]
    let k := ∏ i ∈ U, M.cpt i v (v i)
    have hk : 0 ≤ k := prod_nonneg fun i _ => (M.pos i v (v i)).le
    have hjoint (w : ∀ i, Fin (card i)) (hw : ∀ i ∈ U, w i = v i) :
        M.joint w = k * M.doJoint U v w := joint_eq_mul_do_of_agree M U hU hw
    have hsum :
        (∑ w ∈ univ.filter (fun w : ∀ i, Fin (card i) => ∀ i ∈ U, w i = v i),
          M.joint w) = k := by
      calc
        _ = ∑ w ∈ univ.filter (fun w : ∀ i, Fin (card i) => ∀ i ∈ U, w i = v i),
            k * M.doJoint U v w := by
          refine sum_congr rfl fun w hw => hjoint w (mem_filter.mp hw).2
        _ = k * ∑ w, M.doJoint U v w := by
          rw [← mul_sum, sum_filter]
          congr 1
          apply sum_congr rfl
          intro w _
          split_ifs with hw
          · rfl
          · simp [Model.doJoint, hw]
        _ = k := by rw [M.sum_doJoint hG, mul_one]
    have hysum :
        (∑ w ∈ univ.filter (fun w : ∀ i, Fin (card i) =>
            w y = x y ∧ ∀ i ∈ U, w i = v i), M.joint w) =
          k * marg (M.doJoint U v) {y} x := by
      calc
        _ = ∑ w ∈ univ.filter (fun w : ∀ i, Fin (card i) =>
            w y = x y ∧ ∀ i ∈ U, w i = v i), k * M.doJoint U v w := by
          refine sum_congr rfl fun w hw => hjoint w (mem_filter.mp hw).2.2
        _ = _ := by
          rw [← mul_sum]
          unfold marg
          congr 1
          simp only [sum_filter, mem_singleton, forall_eq]
          apply sum_congr rfl
          intro w _
          by_cases hw : w y = x y
          · by_cases hU' : ∀ i ∈ U, w i = v i
            · rw [ite_eq_left (And.intro hw hU'), ite_eq_left hw]
            · simp [hw, hU', Model.doJoint]
          · simp [hw]
    rw [hsum, hysum, mul_comm δ]
    exact mul_le_mul_of_nonneg_left (hbound v hv.2) hk
  · have hempty :
        ((univ.filter fun w : ∀ i, Fin (card i) => ∀ i ∈ D, w i = x i).filter
          fun w => reset w = v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      apply hv
      refine ⟨?_, ?_⟩
      · rw [← hw.2]
        funext i
        by_cases hi : i ∈ U <;> simp [reset, hi]
      · intro i hi
        rw [← hw.2]
        simpa [reset, hD hi] using hw.1 i hi
    have hsub :
        ((univ.filter fun w : ∀ i, Fin (card i) => ∀ i ∈ {y} ∪ D, w i = x i).filter
          fun w => reset w = v) ⊆
          ((univ.filter fun w : ∀ i, Fin (card i) => ∀ i ∈ D, w i = x i).filter
            fun w => reset w = v) := by
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw ⊢
      exact ⟨fun i hi => hw.1 i (mem_union_right _ hi), hw.2⟩
    rw [hempty] at hsub
    erw [hempty, subset_empty.mp hsub]
    simp

private theorem margin_complement_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : (∀ i, V i) → ℝ) (hf : ∀ w, 0 ≤ f w) (hnorm : ∑ w, f w = 1)
    (v : ι) (x z : ∀ i, V i) (hne : z v ≠ x v) :
    marg f {v} x ≤ 1 - f z := by
  unfold marg
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := univ.erase z) ?_
    (fun i _ _ => hf i)) ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq] at hw
    exact mem_erase.mpr ⟨by rintro rfl; exact hne hw, mem_univ _⟩
  · have h := sum_erase_add univ f (mem_univ z)
    linarith

private theorem ancestor_rank_le {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (h : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {p q : Fin n} (hpq : Relation.ReflTransGen (fun u v => u ∈ G v) p q) :
    rank p ≤ rank q := by
  induction hpq with
  | refl => exact le_rfl
  | tail _ hp ih => exact ih.trans (le_of_lt (h _ _ hp))

private theorem ancestor_rank_lt {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (h : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {p q : Fin n} (hpq : Relation.ReflTransGen (fun u v => u ∈ G v) p q)
    (hne : p ≠ q) : rank p < rank q := by
  cases hpq with
  | refl => exact (hne rfl).elim
  | tail hp he => exact (ancestor_rank_le h hp).trans_lt (h _ _ he)

private theorem cond_joint_nonneg {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i)))
    (D S : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    0 ≤ cond M.joint S D x := by
  have hf (w : ∀ i, Fin (card i)) : 0 ≤ M.joint w :=
    prod_nonneg fun i _ => (M.pos i w (w i)).le
  exact div_nonneg (sum_nonneg fun w _ => hf w) (sum_nonneg fun w _ => hf w)

private theorem cond_joint_le_one {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i)))
    (D S : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    cond M.joint S D x ≤ 1 := by
  have h := M.marg_doJoint_pos ∅ D x
  rw [M.doJoint_empty] at h
  apply (div_le_iff₀ h).2
  rw [one_mul]
  unfold marg
  refine sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ =>
    prod_nonneg fun i _ => (M.pos i w (w i)).le
  intro w hw
  simp only [mem_filter, mem_univ, true_and] at hw ⊢
  exact fun i hi => hw i (mem_union_right _ hi)

set_option maxHeartbeats 1500000 in
private theorem eval_b_two_bound {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hr : Function.Injective r) (hG : Acyclic G)
    (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2) (δ : ℝ) (hδ : 0 ≤ δ)
    (hb : marg M.joint {r 3} (Function.update x (r 3) 1) ≤ δ)
    (hy : ∀ z : Fin n → Fin 2, z (r 1) = x (r 1) → z (r 3) = 0 →
      cond M.joint {r 1} {r 2, r 3} z ≤ δ) :
    (F.map r).eval M.joint x ≤ 2 * δ := by
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  have hab : a ≠ b := hr.ne (by decide)
  have hat : a ≠ t := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  let z (v u : Fin 2) := Function.update (Function.update x b v) a u
  have heval : (F.map r).eval M.joint x =
      ∑ v : Fin 2, ∑ u : Fin 2, cond M.joint {a} {t} (z v u) *
        cond M.joint {b} ∅ (z v u) * cond M.joint {y} {a, b} (z v u) := by
    simp only [F, Term.map, Term.eval, image_insert, image_singleton, image_empty,
      List.map, List.prod_cons, List.prod_nil, mul_one]
    calc
      _ = ∑ w ∈ off {a, b} x, cond M.joint {a} {t} w *
          (cond M.joint {b} ∅ w * cond M.joint {y} {a, b} w) := by
        refine sum_congr ?_ fun w _ => rfl
        ext w
        simp only [off, mem_filter]
        rfl
      _ = _ := ?_
    have hmem : a ∉ ({b} : Finset (Fin n)) := by simpa using hab
    have hs : off {b} x = off (insert b ∅) x := by simp
    rw [sum_off_insert hmem, hs, sum_off_insert (notMem_empty b), off_empty, sum_singleton]
    simp only [z, mul_assoc]
  have hp (v u : Fin 2) : cond M.joint {b} ∅ (z v u) =
      marg M.joint {b} (Function.update x b v) := by
    unfold cond
    rw [union_empty, marg_empty, ← M.doJoint_empty x, M.sum_doJoint hG, div_one,
      M.doJoint_empty]
    apply marg_congr
    intro i hi
    obtain rfl := mem_singleton.mp hi
    exact Function.update_of_ne hab.symm _ _
  have hone (v : Fin 2) : ∑ u : Fin 2, cond M.joint {a} {t} (z v u) = 1 := by
    have h := M.marg_doJoint_pos ∅ {t} (Function.update x b v)
    rw [M.doJoint_empty] at h
    exact sum_cond_one M.joint (v := a) (C := {t}) (by simpa using hat) _ h
  have hrow (v : Fin 2) (k : ℝ) (hk : ∀ u, cond M.joint {y} {a, b} (z v u) ≤ k) :
      (∑ u : Fin 2, cond M.joint {a} {t} (z v u) *
        cond M.joint {b} ∅ (z v u) * cond M.joint {y} {a, b} (z v u)) ≤
      marg M.joint {b} (Function.update x b v) * k := by
    calc
      _ ≤ ∑ u : Fin 2, cond M.joint {a} {t} (z v u) *
          cond M.joint {b} ∅ (z v u) * k := by
        refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hk u) ?_
        exact mul_nonneg (cond_joint_nonneg M _ _ _) (cond_joint_nonneg M _ _ _)
      _ = _ := by simp only [hp, mul_assoc, ← sum_mul, hone, one_mul]
  have hzero := hrow 0 δ fun u => hy (z 0 u)
    (by change z 0 u y = x y
        simp [z, Function.update_of_ne hya, Function.update_of_ne hyb])
    (by change z 0 u b = 0
        simp [z, Function.update_of_ne hab.symm])
  have hzero' : marg M.joint {b} (Function.update x b 0) ≤ 1 := by
    have h := cond_joint_le_one M ∅ {b} (z 0 0)
    rwa [hp] at h
  have hhigh := hrow 1 1 fun u => cond_joint_le_one M _ _ _
  rw [heval, Fin.sum_univ_two]
  have hle := mul_le_mul_of_nonneg_right hzero' hδ
  linarith

set_option maxHeartbeats 2000000 in
/-- A valid formula cannot omit the treatment dependence of B along a
    directed path passing through T, A, B, and Y in that order. -/
theorem necessary_no_ordered_mediation_through_b {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    r 0 ∈ ancestors G {r 2} → r 2 ∈ ancestors G {r 3} →
      r 3 ∉ ancestors G {r 1} := by
  classical
  intro hta hab hby
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  have hyt : y ≠ t := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  have hbt : b ≠ t := hr.ne (by decide)
  obtain ⟨rank, hrank⟩ := hG
  let U := ancestors G {b}
  have hclosed (i : Fin n) (hi : i ∈ U) : G i ⊆ U := by
    intro p hp
    change p ∈ ancestors G {b}
    rw [← parentsClosed G {b}]
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨i, hi, hp⟩
  have hyU : y ∉ U := by
    intro h
    have h₁ := ancestor_rank_lt hrank (reachOfAncestor G h) hyb
    have h₂ : rank b ≤ rank y := ancestor_rank_le hrank (reachOfAncestor G hby)
    omega
  have haU : a ∈ U := hab
  have hbU : b ∈ U := ancestorOfReach G (mem_singleton_self _) .refl
  let H : Graph (Fin n) := fun i =>
    (G i).filter fun p => i ∈ U ∨ p ∉ U ∨ p = b
  have hsub : H.Sub G := fun i _ hi => (mem_filter.mp hi).1
  have hH : Acyclic H := ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have hHU (i : Fin n) (hi : i ∈ U) : H i ⊆ U :=
    fun _ hj => hclosed i hi (hsub i hj)
  have hpathToB {p : Fin n}
      (h : Relation.ReflTransGen (fun u v => u ∈ G v) p b) :
      Relation.ReflTransGen (fun u v => u ∈ H v) p b := by
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head u v huv hvb ih =>
      exact ih.head (mem_filter.mpr ⟨huv,
        Or.inl (ancestorOfReach G (mem_singleton_self _) hvb)⟩)
  have hpathFromB {p : Fin n}
      (h : Relation.ReflTransGen (fun u v => u ∈ G v) b p) :
      Relation.ReflTransGen (fun u v => u ∈ H v) b p := by
    induction h with
    | refl => exact .refl
    | @tail u v hbu huv ih =>
      refine ih.tail (mem_filter.mpr ⟨huv, Or.inr ?_⟩)
      by_cases hub : u = b
      · exact Or.inr hub
      · refine Or.inl ?_
        intro hu
        have h₁ := ancestor_rank_lt hrank hbu (fun h => hub h.symm)
        have h₂ := ancestor_rank_le hrank (reachOfAncestor G hu)
        omega
  let R (i : Fin n) := Relation.ReflTransGen (fun p q => p ∈ H q) t i
  have hRy : R y := (hpathToB ((reachOfAncestor G hta).trans
    (reachOfAncestor G hab))).trans (hpathFromB (reachOfAncestor G hby))
  let ε : ℝ := 1 / (16 * ((n : ℝ) + 1))
  let δ : ℝ := (n : ℝ) * ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hε' : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hsmall : δ < 1 / 16 := by
    dsimp [δ, ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    ring_nf
    linarith
  let signal (i : Fin n) (x : Fin n → Fin 2) : Bool :=
    decide (∃ p ∈ H i, x p = 1)
  let M : Model H (fun _ => Fin 2) :=
    { cpt := fun i x v => pathWeight ε (signal i x) v
      local_ := by
        intro i x x' h
        have he : signal i x = signal i x' := by
          unfold signal
          congr 1
          apply propext
          exact exists_congr fun p => and_congr_right fun hp => by rw [h p hp]
        rw [he]
      pos := by
        intro i x v
        unfold pathWeight
        split_ifs <;> linarith
      norm := fun _ _ => pathWeight_norm (Or.inr rfl) _ _ }
  let z0 : Fin n → Fin 2 := fun _ => 0
  let z1 : Fin n → Fin 2 := fun i => if R i then 1 else 0
  have hzero (i : Fin n) : signal i z0 = false := by simp [signal, z0]
  have hone (i : Fin n) (hi : i ≠ t) : signal i z1 = decide (R i) := by
    unfold signal
    congr 1
    apply propext
    constructor
    · rintro ⟨p, hp, hz⟩
      have hR : R p := by by_contra hh; simp [z1, hh] at hz
      exact hR.tail hp
    · intro hR
      cases hR with
      | refl => exact (hi rfl).elim
      | tail hp hq => exact ⟨_, hq, ite_eq_left (show R _ from hp)⟩
  have hc0 (i : Fin n) : M.cpt i z0 (z0 i) = 1 - ε := by
    change pathWeight ε (signal i z0) (z0 i) = _
    rw [hzero]
    simp [pathWeight, z0]
  have hc1 (i : Fin n) (hi : i ≠ t) : M.cpt i z1 (z1 i) = 1 - ε := by
    change pathWeight ε (signal i z1) (z1 i) = _
    rw [hone i hi]
    by_cases hh : R i <;> simp [pathWeight, z1, hh]
  have hprod (S : Finset (Fin n)) (w : Fin n → ℝ)
      (hw : ∀ i ∈ S, 1 - ε ≤ w i) : 1 - δ ≤ ∏ i ∈ S, w i := by
    have hs : (S.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show S.card ≤ n by simpa using card_le_univ S)
    have he := mul_le_mul_of_nonneg_right hs hε.le
    exact (sub_le_sub_left he 1).trans (prod_lower S w hε.le hε'.le hw)
  have hmass (S : Finset (Fin n)) (v w : Fin n → Fin 2)
      (he : ∀ i ∈ S, w i = v i)
      (hw : ∀ i ∉ S, 1 - ε ≤ M.cpt i w (w i)) : 1 - δ ≤ M.doJoint S v w := by
    unfold Model.doJoint
    rw [ite_eq_left he]
    refine hprod _ _ fun i hi => hw i ?_
    exact (mem_sdiff.mp hi).2
  have hdo : 1 - δ ≤ M.effect t y z1 := by
    refine (hmass {t} z1 z1 (fun _ _ => rfl) ?_).trans ?_
    · intro i hi
      exact (hc1 i (by simpa using hi)).ge
    · unfold Model.effect marg
      exact single_le_sum (fun i _ => M.doJoint_nonneg _ _ i) (by simp)
  have hz1y : z1 y = 1 := by simp [z1, hRy]
  have hjoint_norm : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty z0, M.sum_doJoint hH]
  have hb1 : marg M.joint {b} (Function.update z1 b 1) ≤ δ := by
    have h₁ : 1 - δ ≤ M.joint z0 := hprod univ _ fun i _ => (hc0 i).ge
    have h₂ := margin_complement_bound M.joint
      (fun w => prod_nonneg fun i _ => (M.pos i w (w i)).le)
      hjoint_norm b (Function.update z1 b 1) z0 (by simp [z0])
    linarith
  have hy0 (x : Fin n → Fin 2) (hxy : x y = z1 y) (hxb : x b = 0) :
      cond M.joint {y} {a, b} x ≤ δ := by
    have hp := M.marg_doJoint_pos ∅ {a, b} x
    rw [M.doJoint_empty] at hp
    apply (div_le_iff₀ hp).2
    have hD : ({a, b} : Finset (Fin n)) ⊆ U := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact haU
      · exact hbU
    refine marg_le_of_uniform_do_bound M hH U hHU hD y x δ ?_
    intro v hvx
    let w : Fin n → Fin 2 := fun i => if i ∈ U then v i else 0
    have he (i : Fin n) (hi : i ∈ U) : w i = v i := ite_eq_left hi
    have hw0 (i : Fin n) (hi : i ∉ U) : w i = z0 i := ite_eq_right hi
    have hwb : w b = z0 b := (he b hbU).trans ((hvx b (by simp)).trans hxb)
    have hlow : 1 - δ ≤ M.doJoint U v w := by
      refine hmass U v w he fun i hi => ?_
      have hc : M.cpt i w = M.cpt i z0 := by
        apply M.local_
        intro j hj
        rcases (mem_filter.mp hj).2 with hu | hn' | rfl
        · exact (hi hu).elim
        · exact hw0 j hn'
        · exact hwb
      rw [hc, hw0 i hi, hc0]
    have hneq : w y ≠ x y := by rw [hw0 y hyU, hxy, hz1y]; decide
    have hup := margin_complement_bound (M.doJoint U v) (M.doJoint_nonneg U v)
      (M.sum_doJoint hH U v) y x w hneq
    linarith
  have hform := eval_b_two_bound hr hH M z1 δ hδ hb1 hy0
  have he := (hv (fun _ => 2)).anti hsub M z1
  linarith

private theorem reach_bar_or_through {n : ℕ} (G : Graph (Fin n)) (a : Fin n)
    {u v : Fin n} (h : Relation.ReflTransGen (fun p q => p ∈ G q) u v) :
    Relation.ReflTransGen (fun p q => p ∈ bar G {a} q) u v ∨
      (Relation.ReflTransGen (fun p q => p ∈ G q) u a ∧
        Relation.ReflTransGen (fun p q => p ∈ G q) a v) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail p q hup hpq ih =>
    rcases ih with hp | ⟨ha, hb⟩
    · by_cases hq : q = a
      · subst q
        exact Or.inr ⟨hup.tail hpq, .refl⟩
      · exact Or.inl (hp.tail (by simpa [bar, hq] using hpq))
    · exact Or.inr ⟨ha, hb.tail hpq⟩

theorem no_b_bypass_of_path_obstructions {n : ℕ} (G : Graph (Fin n))
    (t a b y : Fin n)
    (havoid : ¬ Relation.ReflTransGen (fun p q => p ∈ bar G {a} q) t y)
    (hchain : Relation.ReflTransGen (fun p q => p ∈ G q) t a →
      Relation.ReflTransGen (fun p q => p ∈ G q) a b →
      ¬ Relation.ReflTransGen (fun p q => p ∈ G q) b y)
    (htb : Relation.ReflTransGen (fun p q => p ∈ G q) t b) :
    ¬ Relation.ReflTransGen (fun p q => p ∈ bar G {a} q) b y := by
  intro hby
  rcases reach_bar_or_through G a htb with ht | ⟨hta, hab⟩
  · exact havoid (ht.trans hby)
  · have hsub (i j : Fin n) (h : i ∈ bar G {a} j) : i ∈ G j := by
      by_cases hj : j = a <;> simp_all [bar]
    exact hchain hta hab (Relation.ReflTransGen.mono hsub _ _ hby)

/-- If the treatment reaches B, B cannot reach the outcome along a path
    avoiding A. -/
theorem necessary_no_b_bypass {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    r 0 ∈ ancestors G {r 3} → r 3 ∉ ancestors (bar G {r 2}) {r 1} := by
  intro htb hby
  apply no_b_bypass_of_path_obstructions G (r 0) (r 2) (r 3) (r 1)
    ?_ ?_ (reachOfAncestor G htb) (reachOfAncestor _ hby)
  · intro hp
    exact necessary_no_directed_bypass G hG r hr hv
      (ancestorOfReach _ (mem_singleton_self _) hp)
  · intro hta hab hb
    exact necessary_no_ordered_mediation_through_b G hG r hr hv
      (ancestorOfReach G (mem_singleton_self _) hta)
      (ancestorOfReach G (mem_singleton_self _) hab)
      (ancestorOfReach G (mem_singleton_self _) hb)

theorem necessary_obstructions : Necessary F
    (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2])
      (.and
        (.or (.dsep ⟨[3], [0, 3]⟩ [2] [0] []) (.dsep ⟨[3], [0, 3]⟩ [2] [1] []))
        (.or (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[2], []⟩ 3 1))))) := by
  intro n G hG r hr hv
  simp only [Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, under_empty, bar_empty,
    LawfulSingleton.insert_empty_eq]
  refine ⟨necessary_mediation_separation G hG r hr hv,
    necessary_isolated_b_separation G hG r hr hv, ?_⟩
  by_cases h : r 0 ∈ ancestors G {r 3}
  · exact Or.inr (necessary_no_b_bypass G hG r hr hv h)
  · exact Or.inl h
private abbrev Reach {n : ℕ} (G : Graph (Fin n)) :=
  Relation.ReflTransGen (fun p q => p ∈ G q)

private theorem reach_sub {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {u v : Fin n} (p : Reach G u v) : Reach H u v :=
  Relation.ReflTransGen.mono (fun _ j hp => h j hp) _ _ p

private abbrev binCard {n : ℕ} (b i : Fin n) : ℕ := if i = b then 1 else 2

private def orSignal {n : ℕ} (G : Graph (Fin n)) (b i : Fin n)
    (x : ∀ j, Fin (binCard b j)) : Bool :=
  decide (∃ j ∈ G i, (x j).val = 1)

private noncomputable def orModel {n : ℕ} (G : Graph (Fin n)) (b : Fin n)
    (D : Finset (Fin n)) (hb : b ∉ D) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1) :
    Model G (fun i => Fin (binCard b i)) where
  cpt i x v := if i ∈ D then 1 / 2 else pathWeight ε (orSignal G b i x) v
  local_ i x x' h := by
    have hh : orSignal G b i x = orSignal G b i x' := by
      unfold orSignal
      congr 1
      apply propext
      exact exists_congr fun j => and_congr_right fun hj => by rw [h j hj]
    rw [hh]
  pos i x v := by
    split_ifs with hi
    · norm_num
    unfold pathWeight
    split_ifs <;> linarith
  norm i x := by
    by_cases hi : i ∈ D
    · have hn : i ≠ b := by rintro rfl; exact hb hi
      simp [hi, binCard, hn]
    · simp only [hi, ite_false]
      apply pathWeight_norm
      unfold binCard
      split <;> simp

private def activated {n : ℕ} (G : Graph (Fin n)) (S : Finset (Fin n)) (i : Fin n) : Prop :=
  ∃ s ∈ S, Reach G s i

private noncomputable def orConfig {n : ℕ} (G : Graph (Fin n)) (b : Fin n)
    (hb : G b = ∅) (S : Finset (Fin n)) (hbS : b ∉ S) (i : Fin n) : Fin (binCard b i) := by
  classical
  refine ⟨if activated G S i then 1 else 0, ?_⟩
  by_cases hi : i = b
  · subst i
    have hn : ¬ activated G S b := by
      rintro ⟨s, hs, p⟩
      cases p with
      | refl => exact hbS hs
      | tail _ hp => simp [hb] at hp
    simp [binCard, hn]
  · unfold binCard
    rw [ite_eq_right hi]
    split <;> decide

set_option maxHeartbeats 600000 in
private theorem orConfig_mass {n : ℕ} (G : Graph (Fin n)) (b : Fin n)
    (hb : G b = ∅) (D S X : Finset (Fin n)) (hbD : b ∉ D) (hbS : b ∉ S)
    (hS : S ⊆ D ∪ X) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hsmall : (n : ℝ) * ε < 1 / 100) :
    let M := orModel G b D hbD ε hε hε'
    let w := orConfig G b hb S hbS
    (1 / 2 : ℝ) ^ (D \ X).card * (99 / 100) < M.doJoint X w w := by
  classical
  dsimp only
  let M := orModel G b D hbD ε hε hε'
  let w := orConfig G b hb S hbS
  let U := univ \ X
  let W := U \ D
  have hgood (i : Fin n) (hi : i ∈ W) : 1 - ε ≤ M.cpt i w (w i) := by
    have hiD : i ∉ D := (mem_sdiff.mp hi).2
    have hiX : i ∉ X := (mem_sdiff.mp (mem_sdiff.mp hi).1).2
    have hiS : i ∉ S := fun h => (mem_union.mp (hS h)).elim hiD hiX
    have hsig : (∃ j ∈ G i, (w j).val = 1) ↔ activated G S i := by
      constructor
      · rintro ⟨j, hj, hw⟩
        have hj' : activated G S j := by simpa [w, orConfig, ite_eq_left_iff] using hw
        obtain ⟨s, hs, p⟩ := hj'
        exact ⟨s, hs, p.tail hj⟩
      · rintro ⟨s, hs, p⟩
        cases p with
        | refl => exact (hiS hs).elim
        | tail p hp => exact ⟨_, hp, by simp [w, orConfig, show activated G S _ from ⟨s, hs, p⟩]⟩
    change 1 - ε ≤ if i ∈ D then 1 / 2 else pathWeight ε (orSignal G b i w) (w i)
    have hl : orSignal G b i w = decide (activated G S i) := by
      unfold orSignal
      congr 1
      exact propext hsig
    rw [ite_eq_right hiD, hl]
    by_cases h : binCard b i = 1
    · simp [pathWeight, h, hε.le]
    · by_cases hx : activated G S i <;> simp [pathWeight, h, w, orConfig, hx]
  have hWcard : (W.card : ℝ) ≤ n := by
    exact_mod_cast (show W.card ≤ n by simpa using card_le_univ W)
  have hprod : 99 / 100 < ∏ i ∈ W, M.cpt i w (w i) := by
    have hp := prod_lower W (fun i => M.cpt i w (w i)) hε.le hε'.le hgood
    linarith [mul_le_mul_of_nonneg_right hWcard hε.le]
  have hsplit : U ∩ D = D \ X := by
    ext i
    simp [U, and_comm]
  change _ < M.doJoint X w w
  rw [Model.doJoint, ite_eq_left (fun _ _ => rfl)]
  change _ < ∏ i ∈ U, M.cpt i w (w i)
  rw [← prod_sdiff (inter_subset_left : U ∩ D ⊆ U)]
  have hleft : U \ (U ∩ D) = W := by
    ext i
    simp only [W, mem_sdiff, mem_inter]
    tauto
  rw [hleft]
  have hhalf : (∏ i ∈ U ∩ D, M.cpt i w (w i)) = (1 / 2 : ℝ) ^ (D \ X).card := by
    calc
      _ = ∏ _i ∈ U ∩ D, (1 / 2 : ℝ) := by
        apply prod_congr rfl
        intro i hi
        simp [M, orModel, (mem_inter.mp hi).2]
      _ = _ := by rw [prod_const, hsplit]
  rw [hhalf, mul_comm]
  exact mul_lt_mul_of_pos_right hprod (by positivity)

private theorem orConfig_same {n : ℕ} {G : Graph (Fin n)} {b : Fin n} {hb : G b = ∅}
    {S S' : Finset (Fin n)} {hS : b ∉ S} {hS' : b ∉ S'} {i : Fin n} :
    orConfig G b hb S hS i = orConfig G b hb S' hS' i ↔
      (activated G S i ↔ activated G S' i) := by
  classical
  rw [← Fin.val_inj]
  by_cases h : activated G S i <;> by_cases h' : activated G S' i <;>
    simp [orConfig, h, h']

private theorem activated_one {n : ℕ} {G : Graph (Fin n)} {s i : Fin n} :
    activated G {s} i ↔ Reach G s i := by simp [activated]

private theorem activated_two {n : ℕ} {G : Graph (Fin n)} {s q i : Fin n} :
    activated G {s, q} i ↔ Reach G s i ∨ Reach G q i := by
  simp only [activated, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl | rfl, p⟩
    · exact Or.inl p
    · exact Or.inr p
  · rintro (p | p)
    · exact ⟨s, Or.inl rfl, p⟩
    · exact ⟨q, Or.inr rfl, p⟩

private theorem doJoint_same_on_t {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    (M : Model G (fun i => Fin (card i))) (t : Fin n) {w x : ∀ i, Fin (card i)}
    (h : w t = x t) : M.doJoint {t} x w = M.doJoint {t} w w := by
  unfold Model.doJoint
  simp [h]

private theorem effect_le_of_outside_mass {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    (M : Model G (fun i => Fin (card i))) (hG : Acyclic G)
    (t y : Fin n) (x w : ∀ i, Fin (card i)) (h : w y ≠ x y) :
    M.effect t y x ≤ 1 - M.doJoint {t} x w := by
  unfold Model.effect marg
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := univ.erase w) ?_
    (fun z _ _ => M.doJoint_nonneg {t} x z)) ?_
  · intro z hz
    simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq] at hz
    exact mem_erase.mpr ⟨by rintro rfl; exact h hz, mem_univ _⟩
  · have he := sum_erase_add univ (M.doJoint {t} x) (mem_univ w)
    rw [M.sum_doJoint hG] at he
    linarith

set_option maxHeartbeats 900000 in
private theorem no_shared_t_y_of_t_reaches_a {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hb : G (r 3) = ∅)
    (hbd : ∀ i, r 3 ∉ G i)
    (hta : Reach G (r 0) (r 2)) (hty : ¬ Reach G (r 0) (r 1)) :
    Disjoint (ancestors G {r 0}) (ancestors G {r 1}) := by
  classical
  apply disjoint_left.mpr
  intro s hsT hsY
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  change ¬ Reach G t y at hty
  have hst : Reach G s t := reachOfAncestor G hsT
  have hsy : Reach G s y := reachOfAncestor G hsY
  have hsa : Reach G s a := hst.trans hta
  have hsb : s ≠ b := by
    intro h
    have hp : Reach G b t := h ▸ hst
    rcases hp.cases_head with e | ⟨i, hi, _⟩
    · exact hr.ne (by decide : (3 : Fin 4) ≠ 0) e
    · exact hbd i hi
  have hst_ne : s ≠ t := fun h => hty (h ▸ hsy)
  have htb : t ≠ b := hr.ne (by decide)
  let D : Finset (Fin n) := {s}
  have hbD : b ∉ D := by simp [D, hsb.symm]
  let ε : ℝ := 1 / (100 * ((n : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsmall : (n : ℝ) * ε < 1 / 100 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    ring_nf
    linarith
  let M := orModel G b D hbD ε hε hε'
  let w0 := orConfig G b hb ∅ (by simp)
  let w1 := orConfig G b hb {s} hbD
  let wD := orConfig G b hb {t} (by simp [htb.symm])
  have h0 : 7 / 16 < M.joint w0 := by
    have h := orConfig_mass G b hb D ∅ ∅ hbD (by simp) (by simp)
      ε hε hε' hsmall
    simp only [D, sdiff_empty, card_singleton, Model.doJoint_empty] at h
    change 7 / 16 < M.joint w0
    linarith [show (1 / 2 : ℝ)^1 * (99 / 100) < M.joint w0 from h]
  have h1 : 7 / 16 < M.joint w1 := by
    have h := orConfig_mass G b hb D {s} ∅ hbD hbD (by simp [D])
      ε hε hε' hsmall
    simp only [D, sdiff_empty, card_singleton, Model.doJoint_empty] at h
    linarith [show (1 / 2 : ℝ)^1 * (99 / 100) < M.joint w1 from h]
  have hDt : wD t = w1 t := by
    rw [orConfig_same, activated_one, activated_one]
    exact iff_of_true .refl hst
  have hDy : wD y ≠ w1 y := by
    rw [ne_eq, orConfig_same, activated_one, activated_one]
    simp [hty, hsy]
  have hD : 7 / 16 < M.doJoint {t} w1 wD := by
    rw [doJoint_same_on_t M t hDt]
    have h := orConfig_mass G b hb D {t} {t} hbD (by simp [htb.symm]) (by simp)
      ε hε hε' hsmall
    have hdiff : D \ ({t} : Finset (Fin n)) = {s} := by simp [D, hst_ne]
    rw [hdiff] at h
    linarith [show (1 / 2 : ℝ)^1 * (99 / 100) < M.doJoint {t} wD wD from h]
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty w1]
    exact M.sum_doJoint hG ∅ w1
  have hp (w : ∀ i, Fin (binCard b i)) : 0 ≤ M.joint w :=
    prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hh (i : Fin n) (hi : Reach G s i) : w0 i ≠ w1 i := by
    rw [ne_eq, orConfig_same, activated_one]
    simp [activated, hi]
  have hat := cond_large_of_two_masses M.joint hp hn h0 h1 a t (hh t hst)
  have hya := cond_large_of_two_masses M.joint hp hn h0 h1 y a (hh a hsa)
  have hsub : Subsingleton (Fin (binCard b b)) := by simp [binCard]; infer_instance
  have heval := eval_lower_of_constant_b (r := r) hsub M w1
  have heq := hv (binCard b) M w1
  have heff := effect_le_of_outside_mass M hG t y w1 wD hDy
  have hm := mul_lt_mul'' hat hya (by norm_num) (by norm_num)
  change (F.map r).eval M.joint w1 = M.effect t y w1 at heq
  change cond M.joint {a} {t} w1 * cond M.joint {y} {a} w1 ≤ _ at heval
  linarith

set_option maxHeartbeats 1100000 in
private theorem no_shared_a_y_of_t_reaches_a {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hb : G (r 3) = ∅)
    (hbd : ∀ i, r 3 ∉ G i)
    (hta : Reach G (r 0) (r 2)) (hty : ¬ Reach G (r 0) (r 1)) :
    Disjoint (ancestors G {r 2}) (ancestors G {r 1}) := by
  classical
  apply disjoint_left.mpr
  intro q hqA hqY
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  change ¬ Reach G t y at hty
  have hqa : Reach G q a := reachOfAncestor G hqA
  have hqy : Reach G q y := reachOfAncestor G hqY
  have hqt : ¬ Reach G q t := fun hqt =>
    disjoint_left.mp (no_shared_t_y_of_t_reaches_a G hG r hr hv hb hbd hta hty)
      (ancestorOfReach G (mem_singleton_self _) hqt) hqY
  have hqt_ne : q ≠ t := fun h => hqt (h ▸ .refl)
  have hqb : q ≠ b := by
    intro h
    have hp : Reach G b y := h ▸ hqy
    rcases hp.cases_head with e | ⟨i, hi, _⟩
    · exact hr.ne (by decide : (3 : Fin 4) ≠ 1) e
    · exact hbd i hi
  have htb : t ≠ b := hr.ne (by decide)
  let D : Finset (Fin n) := {t, q}
  have hbD : b ∉ D := by simp [D, htb.symm, hqb.symm]
  let ε : ℝ := 1 / (100 * ((n : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsmall : (n : ℝ) * ε < 1 / 100 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    ring_nf
    linarith
  let M := orModel G b D hbD ε hε hε'
  let w00 := orConfig G b hb ∅ (by simp)
  let w10 := orConfig G b hb {t} (by simp [htb.symm])
  let w01 := orConfig G b hb {q} (by simp [hqb.symm])
  let w11 := orConfig G b hb D hbD
  have hmass (S : Finset (Fin n)) (hS : S ⊆ D) (hSb : b ∉ S) :
      99 / 400 < M.joint (orConfig G b hb S hSb) := by
    have h := orConfig_mass G b hb D S ∅ hbD hSb (by simpa using hS)
      ε hε hε' hsmall
    have hc : D.card = 2 := by simp [D, hqt_ne.symm]
    simp only [sdiff_empty, hc, Model.doJoint_empty] at h
    norm_num at h ⊢
    exact h
  have h00 : 99 / 400 < M.joint w00 := hmass ∅ (by simp) (by simp)
  have h10 : 99 / 400 < M.joint w10 := hmass {t} (by simp [D]) (by simp [htb.symm])
  have h01 : 99 / 400 < M.joint w01 := hmass {q} (by simp [D]) (by simp [hqb.symm])
  have h11 : 99 / 400 < M.joint w11 := hmass D (by simp) hbD
  have h10t : w10 t = w11 t := by
    rw [orConfig_same, activated_one, activated_two]
    simp [show Reach G t t from .refl]
  have h10a : w10 a = w11 a := by
    rw [orConfig_same, activated_one, activated_two]
    simp [show Reach G t a from hta]
  have h01a : w01 a = w11 a := by
    rw [orConfig_same, activated_one, activated_two]
    simp [hqa]
  have h01y : w01 y = w11 y := by
    rw [orConfig_same, activated_one, activated_two]
    simp [hqy]
  have h10y : w10 y ≠ w11 y := by
    rw [ne_eq, orConfig_same, activated_one, activated_two]
    simp [hty, hqy]
  have h00a : w00 a ≠ w11 a := by
    rw [ne_eq, orConfig_same, activated_two]
    simp [activated, hqa]
  have h01t : w01 t ≠ w11 t := by
    rw [ne_eq, orConfig_same, activated_one, activated_two]
    simp [hqt, show Reach G t t from .refl]
  have h00t : w00 t ≠ w11 t := by
    rw [ne_eq, orConfig_same, activated_two]
    simp [activated, show Reach G t t from .refl]
  have h00_01 : w00 ≠ w01 := by
    intro h
    exact h00a ((congrFun h a).trans h01a)
  have h01_11 : w01 ≠ w11 := fun h => h01t (congrFun h t)
  have h10_11 : w10 ≠ w11 := fun h => h10y (congrFun h y)
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty w11]
    exact M.sum_doJoint hG ∅ w11
  have hp (w : ∀ i, Fin (binCard b i)) : 0 < M.joint w :=
    prod_pos fun i _ => M.pos i w (w i)
  have hpn (w : ∀ i, Fin (binCard b i)) : 0 ≤ M.joint w := (hp w).le
  have hatt : 9 / 10 < cond M.joint {a} {t} w11 := by
    have hnum : M.joint w10 + M.joint w11 ≤ marg M.joint ({a} ∪ {t}) w11 := by
      unfold marg
      apply sum_at_two_le _ _ hpn h10_11
      · simp [h10t, h10a]
      · simp
    have hden : marg M.joint {t} w11 ≤ 1 - (M.joint w00 + M.joint w01) := by
      unfold marg
      exact sum_at_two_complement _ _ hpn hn h00_01 (by simp [h00t]) (by simp [h01t])
    unfold cond
    apply (lt_div_iff₀ (marg_pos hpn _ (hp w11))).2
    linarith
  have hyaa : 3 / 5 < cond M.joint {y} {a} w11 := by
    have hnum : M.joint w01 + M.joint w11 ≤ marg M.joint ({y} ∪ {a}) w11 := by
      unfold marg
      apply sum_at_two_le _ _ hpn h01_11
      · simp [h01a, h01y]
      · simp
    have hden : marg M.joint {a} w11 ≤ 1 - M.joint w00 := by
      unfold marg
      refine le_trans (sum_le_sum_of_subset_of_nonneg (t := univ.erase w00) ?_
        (fun j _ _ => hpn j)) ?_
      · intro j hj
        simp only [mem_filter, mem_univ, true_and, mem_singleton, forall_eq] at hj
        exact mem_erase.mpr ⟨by rintro rfl; exact h00a hj, mem_univ _⟩
      · have he := sum_erase_add univ M.joint (mem_univ w00)
        rw [hn] at he
        linarith
    unfold cond
    apply (lt_div_iff₀ (marg_pos hpn _ (hp w11))).2
    linarith
  have hdo : 99 / 200 < M.doJoint {t} w11 w10 := by
    rw [doJoint_same_on_t M t h10t]
    have h := orConfig_mass G b hb D {t} {t} hbD (by simp [htb.symm]) (by simp)
      ε hε hε' hsmall
    have hd : D \ ({t} : Finset (Fin n)) = {q} := by
      ext i
      simp only [D, mem_sdiff, mem_insert, mem_singleton]
      grind
    rw [hd] at h
    norm_num at h ⊢
    exact h
  have heff := effect_le_of_outside_mass M hG t y w11 w10 h10y
  have hsub : Subsingleton (Fin (binCard b b)) := by simp [binCard]; infer_instance
  have heval := eval_lower_of_constant_b (r := r) hsub M w11
  have heq := hv (binCard b) M w11
  have hmul := mul_lt_mul'' hatt hyaa (by norm_num) (by norm_num)
  change (F.map r).eval M.joint w11 = M.effect t y w11 at heq
  change cond M.joint {a} {t} w11 * cond M.joint {y} {a} w11 ≤ _ at heval
  linarith

private theorem reach_of_agree_on_descending_path {n : ℕ} {G H : Graph (Fin n)}
    {i j : Fin n} (h : Reach G i j)
    (hsub : ∀ k, Reach G k j → G k ⊆ H k) : Reach H i j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head u v huv hvj ih =>
    exact ih.head (hsub v hvj huv)

private theorem reach_under_of_no_return {n : ℕ} (G : Graph (Fin n))
    {i j s : Fin n} (h : Reach G i j)
    (hno : ∀ k, s ∈ G k → ¬ Reach G k j) : Reach (under G {s}) i j := by
  apply reach_of_agree_on_descending_path h
  intro k hkj p hp
  exact mem_sdiff.mpr ⟨hp, fun hs => hno k ((mem_singleton.mp hs) ▸ hp) hkj⟩

private theorem cut_a_obstruction {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hba : G (r 3) = ∅)
    (hbd : ∀ i, r 3 ∉ G i) (hta : r 0 ∈ ancestors G {r 2}) :
    Disjoint (ancestors (under G {r 2}) {r 2}) (ancestors (under G {r 2}) {r 1}) := by
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  let H := under G {a}
  obtain ⟨rank, hrank⟩ := hG
  have hsub : H.Sub G := fun _ _ hj => (mem_sdiff.mp hj).1
  have hH : Acyclic H := ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have hvH : ValidAll H (F.map r) t y := fun card => (hv card).anti hsub
  have htaH : Reach H t a := by
    apply reach_under_of_no_return G (reachOfAncestor G hta)
    intro k hk hka
    exact (not_lt_of_ge (ancestor_rank_le hrank hka)) (hrank k a hk)
  have hayH : ¬ Reach H a y := by
    intro h
    rcases h.cases_head with he | ⟨i, hi, _⟩
    · exact hr.ne (by decide : (2 : Fin 4) ≠ 1) he
    · exact (mem_sdiff.mp hi).2 (mem_singleton_self _)
  have htyH : ¬ Reach H t y := by
    intro h
    have ha : Reach (bar G {a}) t y := by
      apply reach_of_agree_on_descending_path h
      intro k hky p hp
      have hk : k ≠ a := fun e => hayH (e ▸ hky)
      simpa [bar, hk] using hsub k hp
    exact necessary_no_directed_bypass G ⟨rank, hrank⟩ r hr hv
      (ancestorOfReach _ (mem_singleton_self _) ha)
  exact no_shared_a_y_of_t_reaches_a H hH r hr hvH
    (by change G b \ {a} = ∅; simp [hba, b]) (fun i hi => hbd i (hsub i hi)) htaH htyH

private theorem dsep_of_disjoint_ancestors {n : ℕ} (G : Graph (Fin n)) (u v : Fin n)
    (h : Disjoint (ancestors G {u}) (ancestors G {v})) : DSep G {u} {v} ∅ :=
  ⟨dsepDir_of_no_shared_ancestor G _ _ h, dsepDir_of_no_shared_ancestor G _ _ h.symm⟩

private theorem disjoint_ancestors_of_sub {n : ℕ} {G H : Graph (Fin n)}
    (h : G.Sub H) {u v : Fin n}
    (hd : Disjoint (ancestors H {u}) (ancestors H {v})) :
    Disjoint (ancestors G {u}) (ancestors G {v}) := by
  apply disjoint_left.mpr
  intro p hp hq
  exact disjoint_left.mp hd
    (ancestorOfReach H (mem_singleton_self _) (reach_sub h (reachOfAncestor G hp)))
    (ancestorOfReach H (mem_singleton_self _) (reach_sub h (reachOfAncestor G hq)))

set_option maxHeartbeats 1000000 in
/-- The full criterion is necessary for every binding whose B vertex is isolated. -/
theorem necessary_with_isolated_b {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hba : G (r 3) = ∅) (hbd : ∀ i, r 3 ∉ G i) : C.Holds G r := by
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  have hb : G b = ∅ := hba
  have hbd' (i : Fin n) : b ∉ G i := hbd i
  have htd : t ≠ y := hr.ne (by decide)
  have had : a ≠ y := hr.ne (by decide)
  have hat : a ≠ t := hr.ne (by decide)
  obtain ⟨rank, hrank⟩ := hG
  have hg : Acyclic G := ⟨rank, hrank⟩
  have havoid := necessary_no_directed_bypass G hg r hr hv
  by_cases hta : t ∈ ancestors G {a}
  · have hta' := reachOfAncestor G hta
    have hdrank := ancestor_rank_lt hrank hta' hat.symm
    have hdis := cut_a_obstruction G hg r hr hv hba hbd hta
    by_cases hty : t ∈ ancestors G {y}
    · have hay : Reach G a y := by
        rcases reach_bar_or_through G a (reachOfAncestor G hty) with h | ⟨_, h⟩
        · exact (havoid (ancestorOfReach _ (mem_singleton_self _) h)).elim
        · exact h
      have hayT : Reach (under G {t}) a y := by
        have hwalk {v : Fin n} (p : Reach G v y) : rank a ≤ rank v → Reach (under G {t}) v y := by
          induction p using Relation.ReflTransGen.head_induction_on with
          | refl => exact fun _ => .refl
          | @head u v huv hvy ih =>
            intro hu
            have hut : u ≠ t := by
              intro h
              rw [h] at hu
              exact (not_lt_of_ge hu) hdrank
            exact (ih (hu.trans (hrank _ _ huv).le)).head
              (mem_sdiff.mpr ⟨huv, by simpa using hut⟩)
        exact hwalk hay le_rfl
      let K := under (bar G {t}) {a}
      have hsub : K.Sub (under G {a}) := by
        intro i j hj
        rcases mem_sdiff.mp hj with ⟨hp, hna⟩
        by_cases hi : i = t
        · simp [bar, hi] at hp
        · exact mem_sdiff.mpr ⟨by simpa [bar, hi] using hp, hna⟩
      have haK : DSep K {y} {a} ∅ :=
        (dsep_of_disjoint_ancestors K a y (disjoint_ancestors_of_sub hsub hdis)).symm
      have htK : K t = ∅ := by simp [K, under, bar]
      have hby : DSep (under G {a}) {y} {a} ∅ :=
        (dsep_of_disjoint_ancestors _ _ _ hdis).symm
      have hbA : under G {a} b = ∅ := by simp [under, hb]
      have hab : a ∉ ancestors G {b} := by
        intro h
        have hp' {i : Fin n} (p : Reach G i b) : i = b := by
          cases p with
          | refl => rfl
          | tail _ hp => simp [hb] at hp
        exact hr.ne (by decide : (2 : Fin 4) ≠ 3) (hp' (reachOfAncestor G h))
      have hbg : under (bar G {b}) {t, b} = under G {t} := by
        funext i
        ext j
        by_cases hi : i = b
        · simp [under, bar, hi, hb]
        · simp only [under, bar, mem_singleton, hi, ite_false, mem_sdiff, mem_insert, not_or]
          exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun e => hbd' i (e ▸ h.1)⟩⟩
      have hsep := noisy_or_obstruction G hg r hr hv
      change Disjoint (ancestors (under (bar G {b}) {t, b}) {t})
          (ancestors (under (bar G {b}) {t, b}) {a}) ∨
        Disjoint (ancestors (under (bar G {b}) {t, b}) {y})
          (ancestors (under (bar G {b}) {t, b}) {a}) at hsep
      rw [hbg] at hsep
      have hat : DSep (under G {t}) {a} {t} ∅ := by
        rcases hsep with h | h
        · exact dsep_of_disjoint_ancestors _ _ _ h.symm
        · exact (disjoint_left.mp h (ancestorOfReach _ (mem_singleton_self _) hayT)
            (ancestorOfReach _ (mem_singleton_self _) .refl)).elim
      simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
        under_empty, LawfulSingleton.insert_empty_eq]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hat, ⟨dsepDir_condition_root K _ _ t htK haK.1,
          dsepDir_condition_root K _ _ t htK haK.2⟩,
          necessary_mediation_separation G hg r hr hv, hab,
          ⟨dsepDir_condition_root _ _ _ b hbA hby.1,
            dsepDir_condition_root _ _ _ b hbA hby.2⟩⟩))))
    · have hagree (u v : Fin n) (huv : ({u} ∪ {v} : Finset (Fin n)) = {a} ∪ {y}) :
          ∀ i ∈ ancestors G ({u} ∪ {v} ∪ (∅ : Finset (Fin n))), under G {a} i = G i := by
        intro i hi
        rw [union_empty, huv] at hi
        obtain ⟨j, hj, p⟩ := reachOfAncestorSet G hi
        have hno : a ∉ G i := by
          intro hp
          rcases mem_union.mp hj with ha | hy
          · have p' : Reach G i a := (mem_singleton.mp ha) ▸ p
            exact (not_lt_of_ge (ancestor_rank_le hrank p')) (hrank i a hp)
          · have p' : Reach G a y := (mem_singleton.mp hy) ▸ p.head hp
            exact hty (ancestorOfReach G (mem_singleton_self _) (hta'.trans p'))
        ext j
        by_cases h : j = a
        · simp [under, h, hno]
        · simp [under, h]
      have hs := dsep_of_disjoint_ancestors _ _ _ hdis
      have hay : DSep G {a} {y} ∅ :=
        ⟨dsepDir_of_agree_on_ancestors G _ _ _ _ (hagree a y rfl) hs.1,
          dsepDir_of_agree_on_ancestors G _ _ _ _ (hagree y a (union_comm _ _)) hs.2⟩
      simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
        under_empty, LawfulSingleton.insert_empty_eq]
      exact Or.inl ⟨hty, dsepDir_condition_root G _ _ b hb hay.2,
        dsepDir_condition_root G _ _ b hb hay.1⟩
  · have hty : t ∉ ancestors G {y} := by
      intro h
      rcases reach_bar_or_through G a (reachOfAncestor G h) with h | ⟨h, _⟩
      · exact havoid (ancestorOfReach _ (mem_singleton_self _) h)
      · exact hta (ancestorOfReach _ (mem_singleton_self _) h)
    exact necessary_of_isolated_b G hg r hr hv hba hbd hta hty

/-- Validity on an arbitrary DAG also forces the criterion on the DAG
    obtained by deleting all edges incident to B. -/
theorem necessary_after_isolating_b {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    C.Holds (under (bar G {r 3}) {r 3}) r := by
  let b := r 3
  let H := under (bar G {b}) {b}
  have hsub : H.Sub G := by
    intro i j h
    have hj := (mem_sdiff.mp h).1
    by_cases hi : i = b
    · simp [bar, hi] at hj
    · simpa [bar, hi] using hj
  obtain ⟨rank, hrank⟩ := hG
  exact necessary_with_isolated_b H ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
    r hr (fun card => (hv card).anti hsub) (by simp [H, bar, under, b])
    (fun i hj => (mem_sdiff.mp hj).2 (mem_singleton_self _))
private def binarySignal {n : ℕ} (G : Graph (Fin n)) (i : Fin n)
    (x : Fin n → Fin 2) : Bool :=
  decide (∃ p ∈ G i, x p = 1)

private def binaryCopyModel {n : ℕ} (G : Graph (Fin n)) (ε : Fin n → ℝ)
    (hp : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1) : Model G (fun _ => Fin 2) where
  cpt i x v := pathWeight (ε i) (binarySignal G i x) v
  local_ i x x' h := by
    have hs : binarySignal G i x = binarySignal G i x' := by
      unfold binarySignal
      congr 1
      apply propext
      exact exists_congr fun p => and_congr_right fun hp => by rw [h p hp]
    rw [hs]
  pos i x v := by
    have h := hp i
    have h' := h1 i
    simp only [pathWeight, show ¬ (2 : ℕ) = 1 by decide, ite_false]
    split_ifs <;> linarith
  norm i x := pathWeight_norm (Or.inr rfl) _ _

private theorem pathWeight_two (ε : ℝ) (b : Bool) (v : Fin 2) :
    pathWeight ε b v = if v = (if b then 1 else 0) then 1 - ε else ε := by
  revert v
  rw [Fin.forall_fin_two]
  cases b <;> exact ⟨rfl, rfl⟩

private theorem binarySignal_spec {n : ℕ} (G : Graph (Fin n)) (i : Fin n)
    (x : Fin n → Fin 2) : binarySignal G i x = true ↔ ∃ p ∈ G i, x p = 1 := by
  simp [binarySignal]

private theorem binarySignal_false {n : ℕ} (G : Graph (Fin n)) (i : Fin n)
    (x : Fin n → Fin 2) : binarySignal G i x = false ↔ ∀ p ∈ G i, x p ≠ 1 := by
  simp [binarySignal]

private theorem joint_binaryCopy_le_of_error {n : ℕ} {G : Graph (Fin n)}
    {ε : Fin n → ℝ} (hp : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1)
    (w : Fin n → Fin 2) (i : Fin n)
    (h : w i ≠ (if binarySignal G i w then 1 else 0)) :
    (binaryCopyModel G ε hp h1).joint w ≤ ε i := by
  let M := binaryCopyModel G ε hp h1
  have hc : M.cpt i w (w i) = ε i := by
    simp [M, binaryCopyModel, pathWeight_two, h]
  change (∏ j, M.cpt j w (w j)) ≤ ε i
  rw [← prod_erase_mul _ _ (mem_univ i), hc]
  have hprod : (∏ j ∈ (univ : Finset (Fin n)).erase i, M.cpt j w (w j)) ≤ 1 := by
    apply prod_le_one₀
    · exact fun j _ => (M.pos j w (w j)).le
    · intro j _
      change pathWeight (ε j) (binarySignal G j w) (w j) ≤ 1
      rw [pathWeight_two]
      have h := hp j
      have h' := h1 j
      split_ifs <;> linarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (hp i).le

private theorem marg_binaryCopy_lower {n : ℕ} {G : Graph (Fin n)}
    {ε : Fin n → ℝ} (hp : ∀ i, 0 < ε i) (h1 : ∀ i, ε i < 1)
    (m : ℝ) (hm : 0 ≤ m) (S : Finset (Fin n)) (z w : Fin n → Fin 2)
    (hag : ∀ i ∈ S, w i = z i)
    (h : ∀ i, m ≤ (binaryCopyModel G ε hp h1).cpt i w (w i)) :
    m ^ n ≤ marg (binaryCopyModel G ε hp h1).joint S z := by
  let M := binaryCopyModel G ε hp h1
  calc
    m ^ n = ∏ _i : Fin n, m := by simp
    _ ≤ M.joint w := prod_le_prod₀ (fun _ _ => hm) (fun i _ => h i)
    _ ≤ _ := by
      unfold marg
      refine single_le_sum (fun v _ => prod_nonneg fun i _ => (M.pos i v (v i)).le) ?_
      simpa using hag

private theorem binary_config_count_bound {n : ℕ} (s : Finset (Fin n → Fin 2)) :
    (s.card : ℝ) ≤ (2 : ℝ) ^ n := by
  have h := card_le_univ s
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h
  exact_mod_cast h

set_option maxHeartbeats 2200000 in
/-- A treatment-reachable fork below A cannot transmit a signal to both
    Y and B while the formula remains valid. -/
theorem necessary_no_reachable_fork {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (pivot : Fin n)
    (htp : Reach G (r 0) pivot) (hpy : Reach G pivot (r 1))
    (hpb : Reach G pivot (r 3)) (hpa : ¬ Reach G pivot (r 2)) : False := by
  classical
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  have hab : a ≠ b := hr.ne (by decide)
  obtain ⟨rank, hrank⟩ := hG
  let D (i : Fin n) : Prop := i ≠ pivot ∧ Reach G pivot i
  let H : Graph (Fin n) := fun i => (G i).filter (fun p => D i → Reach G pivot p)
  have hsub : H.Sub G := fun _ _ h => (mem_filter.mp h).1
  have hH : Acyclic H := ⟨rank, fun i p h => hrank i p (hsub i h)⟩
  have hnotD (i : Fin n) (hi : Reach G i pivot) : ¬ D i := by
    intro hd
    have h₁ := ancestor_rank_lt hrank hd.2 hd.1.symm
    have h₂ := ancestor_rank_le hrank hi
    omega
  have haD : ¬ D a := fun h => hpa h.2
  have htpH : Reach H t pivot := by
    apply reach_of_agree_on_descending_path htp
    intro i hi p hp
    exact mem_filter.mpr ⟨hp, fun hd => (hnotD i hi hd).elim⟩
  have hpH : ∀ {i}, Reach G pivot i → Reach H pivot i := by
    intro i h
    induction h with
    | refl => exact .refl
    | @tail p i h₁ h₂ ih => exact ih.tail (mem_filter.mpr ⟨h₂, fun _ => h₁⟩)
  have htyH : Reach H t y := htpH.trans (hpH hpy)
  let ε : ℝ := 1 / (16 * ((n : ℝ) + 1))
  let δ : ℝ := 1 / 16
  let ε' : ℝ := δ * ε ^ n / (2 : ℝ) ^ n * ε
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεhalf : ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [div_le_iff₀ (by positivity)]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    linarith
  have hnε : (n : ℝ) * ε < δ := by
    dsimp [δ, ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    ring_nf
    linarith
  have hε' : 0 < ε' := by dsimp [ε', δ]; positivity
  have hpε : ε ^ n ≤ (2 : ℝ) ^ n :=
    pow_le_pow_left₀ hε.le (by linarith) _
  have hε'ε : ε' ≤ ε := by
    have hbnd : δ * ε ^ n / (2 : ℝ) ^ n ≤ 1 := by
      rw [div_le_iff₀ (by positivity), one_mul]
      exact le_trans (by dsimp [δ]; linarith [show 0 ≤ ε ^ n by positivity]) hpε
    dsimp [ε']
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hbnd hε.le
  let η (i : Fin n) : ℝ := if D i then ε' else ε
  have hη (i : Fin n) : 0 < η i := by
    by_cases hd : D i <;> simp [η, hd, hε, hε']
  have hηle (i : Fin n) : η i ≤ ε := by
    by_cases hd : D i <;> simp [η, hd, hε'ε]
  have hη1 (i : Fin n) : η i < 1 := by linarith [hηle i]
  let M := binaryCopyModel H η hη hη1
  let z : Fin n → Fin 2 := fun _ => 0
  let x : Fin n → Fin 2 := fun i => if Reach H t i then 1 else 0
  have hxy : x y = 1 := ite_eq_left htyH
  have hzSignal (i : Fin n) : binarySignal H i z = false := by
    simp [binarySignal_false, z]
  have hzero : 1 - (n : ℝ) * ε ≤ M.joint z := by
    apply le_trans _ (prod_lower univ _ hε.le (by linarith) ?_)
    · simp
    · intro i _
      change 1 - ε ≤ pathWeight (η i) (binarySignal H i z) (z i)
      rw [pathWeight_two, hzSignal]
      simp [z]
      linarith [hηle i]
  have hmass : 1 - (n : ℝ) * ε ≤ M.doJoint {t} x x := by
    rw [Model.doJoint, ite_eq_left (fun _ _ => rfl)]
    refine le_trans ?_ (prod_lower _ _ hε.le (by linarith) ?_)
    · have hcard : (((univ : Finset (Fin n)) \ {t}).card : ℝ) ≤ n := by
        exact_mod_cast (show ((univ : Finset (Fin n)) \ {t}).card ≤ n by
          simpa using card_le_univ ((univ : Finset (Fin n)) \ {t}))
      linarith [mul_le_mul_of_nonneg_right hcard hε.le]
    · intro i hi
      have hit : i ≠ t := by simpa using (mem_sdiff.mp hi).2
      have hs : binarySignal H i x = true ↔ Reach H t i := by
        rw [binarySignal_spec]
        constructor
        · rintro ⟨p, hpi, hp⟩
          have h : Reach H t p := by simpa [x] using hp
          exact h.tail hpi
        · intro h
          rcases h.cases_tail with he | ⟨p, hp, hpi⟩
          · exact (hit he).elim
          · exact ⟨p, hpi, ite_eq_left hp⟩
      change 1 - ε ≤ pathWeight (η i) (binarySignal H i x) (x i)
      rw [pathWeight_two]
      by_cases hi : Reach H t i
      · rw [hs.mpr hi]
        simp [x, hi]
        linarith [hηle i]
      · have hsf : binarySignal H i x = false := by
          cases h : binarySignal H i x
          · rfl
          · exact (hi (hs.mp h)).elim
        rw [hsf]
        simp [x, hi]
        linarith [hηle i]
  have hB : marg M.joint {b} (Function.update x b 1) ≤ δ := by
    have hj : M.doJoint ∅ z = M.joint := M.doJoint_empty _
    have h := margin_complement_bound M.joint
      (fun w => prod_nonneg fun i _ => (M.pos i w (w i)).le)
      (by rw [← hj, M.sum_doJoint hH]) b (Function.update x b 1) z
      (by simp [z])
    linarith
  have herr (w : Fin n → Fin 2) (hyw : w y = 1) (hbw : w b = 0) :
      M.joint w ≤ ε' := by
    suffices h : ∃ i, D i ∧ w i ≠ (if binarySignal H i w then 1 else 0) by
      obtain ⟨i, hD, hi⟩ := h
      simpa [M, η, hD] using joint_binaryCopy_le_of_error hη hη1 w i hi
    by_contra! h
    have hreach (i : Fin n) : Reach G pivot i → w i = w pivot := by
      induction i using (measure rank).wf.induction with
      | h i ih =>
        intro hi
        by_cases hiP : i = pivot
        · rw [hiP]
        · have hiD : D i := ⟨hiP, hi⟩
          have hs : binarySignal H i w = true ↔ w pivot = 1 := by
            rw [binarySignal_spec]
            constructor
            · rintro ⟨p, hp, he⟩
              exact (ih p (hrank i p (hsub i hp)) ((mem_filter.mp hp).2 hiD)).symm.trans he
            · intro he
              rcases hi.cases_tail with hi | ⟨p, hpp, hpi⟩
              · exact (hiP hi).elim
              · refine ⟨p, mem_filter.mpr ⟨hpi, fun _ => hpp⟩, ?_⟩
                exact (ih p (hrank i p hpi) hpp).trans he
          by_cases hw : w pivot = 1
          · simpa [hs.mpr hw, hw] using h i hiD
          · have hs' := Bool.eq_false_iff.mpr (fun b => hw (hs.mp b))
            have hz : w pivot = 0 := by
              apply Fin.ext
              have hb := (w pivot).isLt
              have hn : (w pivot).val ≠ 1 := fun e => hw (Fin.ext e)
              change (w pivot).val = 0
              omega
            simpa [hs', hz] using h i hiD
    have hy := hreach y hpy
    have hb := hreach b hpb
    rw [hyw, ← hb, hbw] at hy
    exact (by decide : (1 : Fin 2) ≠ 0) hy
  have hC (w : Fin n → Fin 2) (hy : w y = x y) (hb : w b = 0) :
      cond M.joint {y} {a, b} w ≤ δ := by
    let v : Fin n → Fin 2 := fun i => if i = a then w a else 0
    have hvAgree : ∀ i ∈ ({a, b} : Finset (Fin n)), v i = w i := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · simp [v]
      · simp [v, hab.symm, hb]
    have hfloor (i : Fin n) : ε ≤ M.cpt i v (v i) := by
      change ε ≤ pathWeight (η i) (binarySignal H i v) (v i)
      rw [pathWeight_two]
      by_cases hi : D i
      · have hia : i ≠ a := fun e => haD (e ▸ hi)
        have hsig : binarySignal H i v = false := by
          rw [binarySignal_false]
          intro p hp
          have hyp : Reach G pivot p := (mem_filter.mp hp).2 hi
          have hne : p ≠ a := fun e => hpa (show Reach G pivot a from e ▸ hyp)
          simp [v, hne]
        rw [hsig]
        simp [v, hia]
        linarith [hηle i]
      · have h : η i = ε := ite_eq_right hi
        rw [h]
        split_ifs <;> linarith
    have hden := marg_binaryCopy_lower hη hη1 ε hε.le {a, b} w v hvAgree hfloor
    have hden' : 0 < marg M.joint {a, b} w := lt_of_lt_of_le (by positivity) hden
    unfold cond
    apply (div_le_iff₀ hden').mpr
    calc
      marg M.joint ({y} ∪ {a, b}) w ≤ (2 : ℝ) ^ n * ε' := by
        unfold marg
        calc
          _ ≤ ∑ _u ∈ _, ε' := by
            apply sum_le_sum
            intro u hu
            simp only [mem_filter, mem_univ, true_and] at hu
            exact herr u ((hu y (by simp)).trans (hy.trans hxy))
              ((hu b (by simp)).trans hb)
          _ ≤ (2 : ℝ) ^ n * ε' := by
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (binary_config_count_bound _) hε'.le
      _ ≤ δ * ε ^ n := by
        dsimp [ε']
        rw [← mul_assoc, mul_div_cancel₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
        have hδ : 0 ≤ δ * ε ^ n := by dsimp [δ]; positivity
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (show ε ≤ 1 by linarith) hδ
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by norm_num [δ])
  have hEval : (F.map r).eval M.joint x ≤ 2 * δ :=
    eval_b_two_bound hr hH M x δ (by norm_num [δ]) hB hC
  have heff : M.doJoint {t} x x ≤ M.effect t y x := by
    unfold Model.effect marg
    exact single_le_sum (fun w _ => M.doJoint_nonneg _ _ _) (by simp)
  have heq := (hv (fun _ => 2)).anti hsub M x
  dsimp [δ] at hnε hEval
  linarith
/-- If T reaches Y and Y reaches B, the formula cannot be valid. -/
theorem necessary_no_outcome_ancestor_of_b {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    r 0 ∈ ancestors G {r 1} → r 1 ∉ ancestors G {r 3} := by
  intro hty hyb
  have hp := reachOfAncestor G hty
  obtain ⟨rank, hrank⟩ := hG
  have hay : Reach G (r 2) (r 1) := by
    rcases reach_bar_or_through G (r 2) hp with h | ⟨_, h⟩
    · exact (necessary_no_directed_bypass G ⟨rank, hrank⟩ r hr hv
        (ancestorOfReach _ (mem_singleton_self _) h)).elim
    · exact h
  apply necessary_no_reachable_fork G ⟨rank, hrank⟩ r hr hv (r 1) hp .refl (reachOfAncestor G hyb)
  intro h
  exact (not_lt_of_ge (ancestor_rank_le hrank h)) (ancestor_rank_lt hrank hay (hr.ne (by decide)))

private theorem reach_to_root_eq {n : ℕ} {G : Graph (Fin n)} {b s : Fin n}
    (hb : G b = ∅) (h : Reach G s b) : s = b := by
  cases h with
  | refl => rfl
  | tail _ hp => simp [hb] at hp

private theorem reach_after_removing_root {n : ℕ} {G : Graph (Fin n)} {b s i : Fin n}
    (hb : G b = ∅) (hs : s ≠ b) (p : Reach G s i) : Reach (under G {b}) s i := by
  induction p with
  | refl => exact .refl
  | @tail j i hsj hji ih =>
    exact ih.tail (mem_sdiff.mpr ⟨hji, by
      intro h
      have hj := mem_singleton.mp h
      subst j
      exact hs (reach_to_root_eq hb hsj)⟩)

private theorem disjoint_ancestors_restore_root {n : ℕ} {G : Graph (Fin n)}
    {b u v : Fin n} (hb : G b = ∅) (hu : ¬ Reach G b u)
    (hd : Disjoint (ancestors (under G {b}) {u}) (ancestors (under G {b}) {v})) :
    Disjoint (ancestors G {u}) (ancestors G {v}) := by
  apply disjoint_left.mpr
  intro p hpu hpv
  have hpu' := reachOfAncestor G hpu
  have hpv' := reachOfAncestor G hpv
  have hpb : p ≠ b := fun hp => hu (hp ▸ hpu')
  exact disjoint_left.mp hd
    (ancestorOfReach _ (mem_singleton_self _) (reach_after_removing_root hb hpb hpu'))
    (ancestorOfReach _ (mem_singleton_self _) (reach_after_removing_root hb hpb hpv'))

private theorem reach_after_removing_outgoing {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hrank : ∀ i, ∀ j ∈ G i, rank j < rank i) {s i v : Fin n}
    (hv : v = s ∨ ¬ Reach G s v) (p : Reach G i v) : Reach (under G {s}) i v := by
  apply reach_under_of_no_return G p
  intro k hk p'
  rcases hv with rfl | hv
  · exact (not_lt_of_ge (ancestor_rank_le hrank p')) (hrank k _ hk)
  · exact hv (p'.head hk)

private theorem disjoint_ancestors_restore_outgoing {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hrank : ∀ i, ∀ j ∈ G i, rank j < rank i) {s u v : Fin n}
    (hu : u = s ∨ ¬ Reach G s u) (hv : v = s ∨ ¬ Reach G s v)
    (hd : Disjoint (ancestors (under G {s}) {u}) (ancestors (under G {s}) {v})) :
    Disjoint (ancestors G {u}) (ancestors G {v}) := by
  apply disjoint_left.mpr
  intro p hpu hpv
  exact disjoint_left.mp hd
    (ancestorOfReach _ (mem_singleton_self _)
      (reach_after_removing_outgoing hrank hu (reachOfAncestor G hpu)))
    (ancestorOfReach _ (mem_singleton_self _)
      (reach_after_removing_outgoing hrank hv (reachOfAncestor G hpv)))

private theorem under_singletons_commute {n : ℕ} (G : Graph (Fin n)) (b s : Fin n) :
    under (under G {b}) {s} = under (under G {s}) {b} := by
  funext i
  ext j
  simp only [under, mem_sdiff]
  tauto

set_option maxHeartbeats 1800000 in
/-- The full criterion is necessary when B has no parents and is not an ancestor of A. -/
theorem necessary_when_b_is_root_outside_ancestors_of_a {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hb : G (r 3) = ∅) (hba : r 3 ∉ ancestors G {r 2}) : C.Holds G r := by
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  let H := under G {b}
  have htb : t ≠ b := hr.ne (by decide)
  have hat : a ≠ t := hr.ne (by decide)
  have hab : a ≠ b := hr.ne (by decide)
  have hbG : G b = ∅ := hb
  have hba' : ¬ Reach G b a := fun p => hba (ancestorOfReach _ (mem_singleton_self _) p)
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hHb : H b = ∅ := by simp [H, under, hbG]
  have hbH (i : Fin n) : b ∉ H i := fun hi => (mem_sdiff.mp hi).2 (mem_singleton_self _)
  obtain ⟨rank, hrank⟩ := hG
  have hrankH (i j : Fin n) (h : j ∈ H i) := hrank i j (hsub i h)
  have hg : Acyclic G := ⟨rank, hrank⟩
  have hh : Acyclic H := ⟨rank, hrankH⟩
  have hvH : ValidAll H (F.map r) t y := fun card => (hv card).anti hsub
  have lift_disjoint (s v : Fin n) (h : Disjoint (ancestors (under H {s}) {a})
      (ancestors (under H {s}) {v})) : Disjoint (ancestors (under G {s}) {a})
        (ancestors (under G {s}) {v}) := by
    change Disjoint (ancestors (under (under G {b}) {s}) {a}) _ at h
    rw [under_singletons_commute G b s] at h
    exact disjoint_ancestors_restore_root (by simp [under, hbG])
      (fun p => hba' (reach_sub (fun _ _ hp => (mem_sdiff.mp hp).1) p)) h
  have to_branch1 (hnty : t ∉ ancestors G {y})
      (hd : Disjoint (ancestors G {a}) (ancestors G {y})) : C.Holds G r := by
    have hs := dsep_of_disjoint_ancestors G a y hd
    simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
      under_empty, LawfulSingleton.insert_empty_eq]
    exact Or.inl ⟨hnty, dsepDir_condition_root G _ _ b hbG hs.2,
      dsepDir_condition_root G _ _ b hbG hs.1⟩
  have hgraph : under (bar H {b}) {t, b} = under H {t} := by
    funext i
    ext j
    by_cases hi : i = b
    · simp [under, bar, hi, hHb]
    · simp only [under, bar, mem_singleton, hi, ite_false, mem_sdiff, mem_insert, not_or]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, fun e => hbH i (e ▸ h.1)⟩⟩
  have hnoise := noisy_or_obstruction H hh r hr hvH
  change Disjoint (ancestors (under (bar H {b}) {t, b}) {t})
      (ancestors (under (bar H {b}) {t, b}) {a}) ∨
    Disjoint (ancestors (under (bar H {b}) {t, b}) {y})
      (ancestors (under (bar H {b}) {t, b}) {a}) at hnoise
  rw [hgraph] at hnoise
  by_cases hta : Reach G t a
  · have htaH := reach_after_removing_root hbG htb hta
    have hdA := lift_disjoint a y
      (cut_a_obstruction H hh r hr hvH hHb hbH (ancestorOfReach H (mem_singleton_self _) htaH))
    by_cases hty : t ∈ ancestors G {y}
    · have hayH : Reach H a y := by
        rcases reach_bar_or_through G a (reachOfAncestor G hty) with h | ⟨_, h⟩
        · exact (necessary_no_directed_bypass G hg r hr hv
            (ancestorOfReach _ (mem_singleton_self _) h)).elim
        · exact reach_after_removing_root hbG hab h
      have hra := ancestor_rank_lt hrankH htaH hat.symm
      have hwalk {v : Fin n} (p : Reach H v y) : rank a ≤ rank v → Reach (under H {t}) v y := by
        induction p using Relation.ReflTransGen.head_induction_on with
        | refl => exact fun _ => .refl
        | @head u v huv _ ih =>
          intro hu
          have hut : u ≠ t := by
            intro e
            rw [e] at hu
            omega
          exact (ih (hu.trans (hrankH _ _ huv).le)).head
            (mem_sdiff.mpr ⟨huv, by simpa using hut⟩)
      have hdT : Disjoint (ancestors (under H {t}) {a}) (ancestors (under H {t}) {t}) := by
        rcases hnoise with h | h
        · exact h.symm
        · exact (disjoint_left.mp h (ancestorOfReach _ (mem_singleton_self _) (hwalk hayH le_rfl))
            (ancestorOfReach _ (mem_singleton_self _) .refl)).elim
      have hsAT := dsep_of_disjoint_ancestors _ _ _ (lift_disjoint t t hdT)
      let K := under (bar G {t}) {a}
      have hk : K.Sub (under G {a}) := by
        intro i j hj
        rcases mem_sdiff.mp hj with ⟨hp, hna⟩
        by_cases hi : i = t
        · simp [bar, hi] at hp
        · exact mem_sdiff.mpr ⟨by simpa [bar, hi] using hp, hna⟩
      have hsK := dsep_of_disjoint_ancestors _ _ _ (disjoint_ancestors_of_sub hk hdA)
      have htK : K t = ∅ := by simp [K, under, bar]
      have hsA := dsep_of_disjoint_ancestors _ _ _ hdA
      have hbA : under G {a} b = ∅ := by simp [under, hbG]
      have hnaB : a ∉ ancestors G {b} :=
        fun h => hab (reach_to_root_eq hbG (reachOfAncestor G h))
      simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
        under_empty, LawfulSingleton.insert_empty_eq]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hsAT,
        ⟨dsepDir_condition_root K _ _ t htK hsK.2, dsepDir_condition_root K _ _ t htK hsK.1⟩,
        necessary_mediation_separation G hg r hr hv, hnaB,
        ⟨dsepDir_condition_root _ _ _ b hbA hsA.2, dsepDir_condition_root _ _ _ b hbA hsA.1⟩⟩))))
    · have hnay : ¬ Reach G a y :=
        fun p => hty (ancestorOfReach G (mem_singleton_self _) (hta.trans p))
      exact to_branch1 hty (disjoint_ancestors_restore_outgoing hrank
        (Or.inl rfl) (Or.inr hnay) hdA)
  · have hty : ¬ Reach G t y := by
      intro p
      rcases reach_bar_or_through G a p with h | ⟨h, _⟩
      · exact necessary_no_directed_bypass G hg r hr hv (ancestorOfReach _ (mem_singleton_self _) h)
      · exact hta h
    have hnty : t ∉ ancestors G {y} := fun h => hty (reachOfAncestor G h)
    rcases hnoise with h | h
    · have hsAT := dsep_of_disjoint_ancestors G a t (disjoint_ancestors_restore_outgoing
        hrank (Or.inr hta) (Or.inl rfl) (lift_disjoint t t h.symm))
      have hsAB : DSep G {a} {b} ∅ := by
        apply dsep_of_disjoint_ancestors
        apply disjoint_left.mpr
        intro p hp hp'
        have he := reach_to_root_eq hbG (reachOfAncestor G hp')
        exact hba' (he ▸ reachOfAncestor G hp)
      simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
        under_empty, LawfulSingleton.insert_empty_eq]
      exact Or.inr (Or.inr (Or.inl ⟨hnty, hsAT, hsAB⟩))
    · exact to_branch1 hnty (disjoint_ancestors_restore_outgoing hrank
        (Or.inr hta) (Or.inr hty) (lift_disjoint t y h.symm))

private theorem sub_bar_graph {n : ℕ} (G : Graph (Fin n)) (b : Fin n) :
    (bar G {b}).Sub G := by
  intro i j hj
  by_cases hi : i = b
  · simp [bar, hi] at hj
  · simpa [bar, hi] using hj

private theorem sub_under_graph {n : ℕ} (G : Graph (Fin n)) (a : Fin n) :
    (under G {a}).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

private theorem reach_avoids_b_of_nonancestor {n : ℕ} (G : Graph (Fin n))
    {b i v : Fin n} (hb : ¬ Reach G b v) (p : Reach G i v) : Reach (bar G {b}) i v := by
  rcases reach_bar_or_through G b p with h | ⟨_, h⟩
  · exact h
  · exact (hb h).elim

private theorem reach_ana {n : ℕ} (G : Graph (Fin n)) {i v : Fin n} :
    Reach G i v ↔ i ∈ ancestors G {v} :=
  ⟨ancestorOfReach G (mem_singleton_self _), reachOfAncestor G⟩

private theorem under_bar_commute {n : ℕ} (G : Graph (Fin n)) (a b : Fin n) :
    under (bar G {b}) {a} = bar (under G {a}) {b} := by
  funext i
  by_cases h : i = b <;> simp [bar, under, h]

private theorem restore_disjoint_at_bar {n : ℕ} (G : Graph (Fin n))
    {b u v : Fin n} (hu : ¬ Reach G b u) (hv : ¬ Reach G b v)
    (h : Disjoint (ancestors (bar G {b}) {u}) (ancestors (bar G {b}) {v})) :
    Disjoint (ancestors G {u}) (ancestors G {v}) := by
  apply disjoint_left.mpr
  intro i hiu hiv
  exact disjoint_left.mp h
    ((reach_ana _).mp (reach_avoids_b_of_nonancestor G hu ((reach_ana _).mpr hiu)))
    ((reach_ana _).mp (reach_avoids_b_of_nonancestor G hv ((reach_ana _).mpr hiv)))

private theorem bar_isolates_b_for_validity {n : ℕ} (G : Graph (Fin n))
    (r : Fin 4 → Fin n) (hG : Acyclic G)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    let H := under (bar G {r 3}) {r 3}
    Acyclic H ∧ ValidAll H (F.map r) (r 0) (r 1) ∧
      H (r 3) = ∅ ∧ ∀ i, r 3 ∉ H i := by
  let b := r 3
  let H := under (bar G {b}) {b}
  have hs : H.Sub G := fun i j hj =>
    sub_bar_graph G b i (sub_under_graph (bar G {b}) b i hj)
  obtain ⟨rank, hrank⟩ := hG
  exact ⟨⟨rank, fun i j hj => hrank i j (hs i hj)⟩,
    fun card => (hv card).anti hs, by simp [under, bar],
    fun i hi => (mem_sdiff.mp hi).2 (mem_singleton_self _)⟩

private theorem reach_without_isolated_b {n : ℕ} (G : Graph (Fin n))
    {b i v : Fin n} (hb : ¬ Reach G b v) (p : Reach G i v) :
    Reach (under (bar G {b}) {b}) i v :=
  reach_after_removing_root (by simp [bar])
    (fun h => hb (h ▸ p)) (reach_avoids_b_of_nonancestor G hb p)

private theorem restore_disjoint_at_isolation {n : ℕ} (G : Graph (Fin n))
    {b u v : Fin n} (hu : ¬ Reach G b u) (hv : ¬ Reach G b v)
    (h : Disjoint (ancestors (under (bar G {b}) {b}) {u})
      (ancestors (under (bar G {b}) {b}) {v})) :
    Disjoint (ancestors G {u}) (ancestors G {v}) := by
  apply disjoint_left.mpr
  intro i hiu hiv
  exact disjoint_left.mp h ((reach_ana _).mp (reach_without_isolated_b G hu ((reach_ana _).mpr hiu)))
    ((reach_ana _).mp (reach_without_isolated_b G hv ((reach_ana _).mpr hiv)))

private theorem restore_disjoint_under_at_isolation {n : ℕ} (G : Graph (Fin n))
    {b s u v : Fin n} (hu : ¬ Reach G b u) (hv : ¬ Reach G b v)
    (h : Disjoint (ancestors (under (under (bar G {b}) {b}) {s}) {u})
      (ancestors (under (under (bar G {b}) {b}) {s}) {v})) :
    Disjoint (ancestors (under G {s}) {u}) (ancestors (under G {s}) {v}) := by
  rw [under_singletons_commute, under_bar_commute] at h
  exact restore_disjoint_at_isolation (under G {s})
    (fun p => hu (reach_sub (sub_under_graph G s) p))
    (fun p => hv (reach_sub (sub_under_graph G s) p)) h

private theorem reach_under_or_via {n : ℕ} (G : Graph (Fin n)) (a : Fin n)
    {i v : Fin n} (h : Reach G i v) :
    Reach (under G {a}) i v ∨ (Reach G i a ∧ Reach G a v) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail u w hiu huw ih =>
    rcases ih with h | ⟨hia, hau⟩
    · by_cases e : u = a
      · subst u
        exact Or.inr ⟨hiu, Relation.ReflTransGen.single huw⟩
      · exact Or.inl (h.tail (mem_sdiff.mpr ⟨huw, by simpa using e⟩))
    · exact Or.inr ⟨hia, hau.tail huw⟩

private theorem bar_isolation_obstructions {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    Disjoint (ancestors (under (under (bar G {r 3}) {r 3}) {r 0}) {r 2})
      (ancestors (under (under (bar G {r 3}) {r 3}) {r 0}) {r 0}) ∨
    Disjoint (ancestors (under (under (bar G {r 3}) {r 3}) {r 0}) {r 2})
      (ancestors (under (under (bar G {r 3}) {r 3}) {r 0}) {r 1}) := by
  let H := under (bar G {r 3}) {r 3}
  obtain ⟨hH, hvH, hb, hb'⟩ := bar_isolates_b_for_validity G r hG hv
  change H (r 3) = ∅ at hb
  change ∀ i, r 3 ∉ H i at hb'
  have h := noisy_or_obstruction H hH r hr hvH
  have he : under (bar H {r 3}) {r 0, r 3} = under H {r 0} := by
    funext i
    ext j
    by_cases hi : i = r 3
    · simp [hi, bar, under, hb]
    · simp only [bar, under, mem_singleton, hi, ite_false, mem_sdiff, mem_insert, not_or]
      exact ⟨fun hp => ⟨hp.1, hp.2.1⟩,
        fun hp => ⟨hp.1, hp.2, by
          intro e
          subst j
          exact hb' i hp.1⟩⟩
  dsimp only at h
  rw [he] at h
  change Disjoint (ancestors (under H {r 0}) {r 2}) (ancestors (under H {r 0}) {r 0}) ∨
    Disjoint (ancestors (under H {r 0}) {r 2}) (ancestors (under H {r 0}) {r 1})
  exact h.imp (fun h => h.symm) (fun h => h.symm)

/-- When B cannot reach T, A, or Y, validity and the absence of a treatment
    effect force A to have disjoint ancestry from T or from Y. -/
theorem necessary_no_effect_of_b_outside_role_ancestry {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hbt : r 3 ∉ ancestors G {r 0}) (hba : r 3 ∉ ancestors G {r 2})
    (hby : r 3 ∉ ancestors G {r 1}) (hty : r 0 ∉ ancestors G {r 1}) :
    Disjoint (ancestors G {r 2}) (ancestors G {r 0}) ∨
      Disjoint (ancestors G {r 2}) (ancestors G {r 1}) := by
  let b := r 3
  let H := under (bar G {b}) {b}
  have hbt' : ¬ Reach G b (r 0) := fun p => hbt ((reach_ana _).mp p)
  have hba' : ¬ Reach G b (r 2) := fun p => hba ((reach_ana _).mp p)
  have hby' : ¬ Reach G b (r 1) := fun p => hby ((reach_ana _).mp p)
  have hty' : ¬ Reach G (r 0) (r 1) := fun p => hty ((reach_ana _).mp p)
  obtain ⟨rank, hrank⟩ := hG
  by_cases hta : Reach G (r 0) (r 2)
  · obtain ⟨hH, hvH, hb, hb'⟩ := bar_isolates_b_for_validity G r ⟨rank, hrank⟩ hv
    have ha := cut_a_obstruction H hH r hr hvH hb hb'
      ((reach_ana H).mp (reach_without_isolated_b G hba' hta))
    have hd := restore_disjoint_under_at_isolation G hba' hby' ha
    exact Or.inr (disjoint_ancestors_restore_outgoing hrank (Or.inl rfl)
      (Or.inr (fun p => hty' (hta.trans p))) hd)
  · rcases bar_isolation_obstructions G ⟨rank, hrank⟩ r hr hv with h | h
    · exact Or.inl (disjoint_ancestors_restore_outgoing hrank (Or.inr hta)
        (Or.inl rfl) (restore_disjoint_under_at_isolation G hba' hbt' h))
    · exact Or.inr (disjoint_ancestors_restore_outgoing hrank (Or.inr hta)
        (Or.inr hty') (restore_disjoint_under_at_isolation G hba' hby' h))

private theorem treatment_effect_must_use_a {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∈ ancestors G {r 1}) :
    Reach G (r 0) (r 2) ∧ Reach G (r 2) (r 1) := by
  rcases reach_bar_or_through G (r 2) (reachOfAncestor G hty) with h | h
  · exact (necessary_no_directed_bypass G hG r hr hv ((reach_ana _).mp h)).elim
  · exact h

/-- A directed treatment effect and validity force the treatment-to-A
    back-door separation whenever B is outside the ancestry of A. -/
theorem necessary_effect_without_b_ancestor_of_a {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hba : r 3 ∉ ancestors G {r 2}) (hty : r 0 ∈ ancestors G {r 1}) :
    Disjoint (ancestors (under G {r 0}) {r 2}) (ancestors (under G {r 0}) {r 0}) := by
  let t := r 0
  let a := r 2
  let b := r 3
  let y := r 1
  let H := under (bar G {b}) {b}
  obtain ⟨hta, hay⟩ := treatment_effect_must_use_a G hG r hr hv hty
  have hba' : ¬ Reach G b a := fun p => hba ((reach_ana _).mp p)
  have hbt' : ¬ Reach G b t := fun p => hba' (p.trans hta)
  rcases bar_isolation_obstructions G hG r hr hv with h | h
  · exact restore_disjoint_under_at_isolation G hba' hbt' h
  · have pAY : Reach (bar G {b}) a y := by
      rcases reach_bar_or_through G b hay with p | ⟨pab, pby⟩
      · exact p
      · exact (necessary_no_ordered_mediation_through_b G hG r hr hv
          ((reach_ana _).mp hta) ((reach_ana _).mp pab) ((reach_ana _).mp pby)).elim
    have hab : a ≠ b := hr.ne (by decide)
    have hat : a ≠ t := hr.ne (by decide)
    have hayH : Reach H a y := reach_after_removing_root (by simp [bar]) hab pAY
    obtain ⟨rank, hrank⟩ := hG
    have hsub : H.Sub G := fun i j hp =>
      sub_bar_graph G b i (sub_under_graph (bar G {b}) b i hp)
    have hra : rank t < rank a := ancestor_rank_lt hrank hta hat.symm
    have hwalk {v : Fin n} (p : Reach H v y) : rank a ≤ rank v →
        Reach (under H {t}) v y := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact fun _ => .refl
      | @head u v huv _ ih =>
        intro hu
        have hut : u ≠ t := by
          intro e
          rw [e] at hu
          omega
        exact (ih (hu.trans (hrank _ _ (hsub _ huv)).le)).head
          (mem_sdiff.mpr ⟨huv, by simpa using hut⟩)
    have hAY := hwalk hayH le_rfl
    exact (disjoint_left.mp h ((reach_ana _).mp Relation.ReflTransGen.refl)
      ((reach_ana _).mp hAY)).elim

/-- When B cannot reach A or Y and there is a directed treatment effect,
    validity excludes shared ancestors for the two mediation links in their
    outgoing-edge mutilations. -/
theorem necessary_effect_of_b_outside_role_ancestry {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hba : r 3 ∉ ancestors G {r 2}) (hby : r 3 ∉ ancestors G {r 1})
    (hty : r 0 ∈ ancestors G {r 1}) :
    r 0 ∈ ancestors G {r 2} ∧
    Disjoint (ancestors (under G {r 0}) {r 2}) (ancestors (under G {r 0}) {r 0}) ∧
    Disjoint (ancestors G {r 2}) (ancestors (under G {r 2}) {r 1}) := by
  let a := r 2
  let b := r 3
  let y := r 1
  let H := under (bar G {b}) {b}
  have hba' : ¬ Reach G b a := fun p => hba ((reach_ana _).mp p)
  have hby' : ¬ Reach G b y := fun p => hby ((reach_ana _).mp p)
  have hta := (treatment_effect_must_use_a G hG r hr hv hty).1
  obtain ⟨hH, hvH, hb, hb'⟩ := bar_isolates_b_for_validity G r hG hv
  have has := cut_a_obstruction H hH r hr hvH hb hb'
    ((reach_ana H).mp (reach_without_isolated_b G hba' hta))
  have hd := restore_disjoint_under_at_isolation G hba' hby' has
  obtain ⟨rank, hrank⟩ := hG
  have haEq : ancestors (under G {a}) {a} = ancestors G {a} := by
    ext i
    constructor
    · exact fun hi => (reach_ana _).mp (reach_sub (sub_under_graph G a) ((reach_ana _).mpr hi))
    · exact fun hi => (reach_ana _).mp
        (reach_after_removing_outgoing hrank (Or.inl rfl) ((reach_ana _).mpr hi))
  rw [haEq] at hd
  exact ⟨(reach_ana _).mp hta,
    necessary_effect_without_b_ancestor_of_a G ⟨rank, hrank⟩ r hr hv hba hty, hd⟩

private theorem dsep_of_parent_partition {n : ℕ} (G : Graph (Fin n))
    (u v : Fin n) (Z : Finset (Fin n)) (P : Fin n → Prop)
    (hu : P u) (hv : ¬ P v)
    (he : ∀ c ∈ ancestors G ({u} ∪ {v} ∪ Z), ∀ p ∈ G c, p ∉ Z → (P c ↔ P p)) :
    DSep G {u} {v} Z := by
  let U := ancestors G ({u} ∪ {v} ∪ Z)
  have hm {i j : Fin n} (hi : i ∉ Z) (hj : j ∉ Z) (h : moralAdj G U i j) :
      P i ↔ P j := by
    rcases h with ⟨hiU, hjU, hp | hp | ⟨c, hc, hic, hjc⟩⟩
    · exact he i hiU j hp hj
    · exact (he j hjU i hp hi).symm
    · exact (he c hc i hic hi).symm.trans (he c hc j hjc hj)
  have loop (s w : Fin n) (hsw : ¬ (P s ↔ P w)) :
      Disjoint ((addNeighbours G U Z)^[Fintype.card (Fin n)] ({s} \ Z)) ({w} \ Z) := by
    have inv (k : ℕ) : ∀ i ∈ (addNeighbours G U Z)^[k] ({s} \ Z),
        i ∉ Z ∧ (P s ↔ P i) := by
      induction k with
      | zero =>
        intro i hi
        obtain ⟨hi, hz⟩ := mem_sdiff.mp hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨hz, Iff.rfl⟩
      | succ k ih =>
        simp only [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter,
          mem_univ, true_and]
        intro i hi
        rcases hi with hi | ⟨hz, j, hj, hmij⟩
        · exact ih i hi
        · exact ⟨hz, (ih j hj).2.trans (hm (ih j hj).1 hz hmij)⟩
    apply disjoint_left.mpr
    intro i hi hiw
    obtain rfl := mem_singleton.mp (mem_sdiff.mp hiw).1
    exact hsw (inv _ _ hi).2
  refine ⟨loop u v (fun h => hv (h.mp hu)), ?_⟩
  unfold DSepDir
  rw [union_comm ({v} : Finset (Fin n)) {u}]
  exact loop v u (fun h => hv (h.mpr hu))

private theorem no_ancestor_across_disjoint {n : ℕ} {G H : Graph (Fin n)}
    {u v i : Fin n} (h : Disjoint (ancestors G {u}) (ancestors H {v}))
    (hu : Reach G i u) (hv : Reach H i v) : False :=
  disjoint_left.mp h ((reach_ana _).mp hu) ((reach_ana _).mp hv)

private theorem dsep_outcome_from_ancestor_given_a {n : ℕ} (G : Graph (Fin n))
    (a t y : Fin n) (hta : Reach G t a)
    (hd : Disjoint (ancestors G {a}) (ancestors (under G {a}) {y})) :
    DSep G {y} {t} {a} := by
  apply DSep.symm
  apply dsep_of_parent_partition G t y {a} (fun i => Reach G i a) hta
  · exact fun p => no_ancestor_across_disjoint hd p .refl
  · intro c hc p hp hpn
    constructor
    · exact fun h => h.head hp
    · intro hpa
      obtain ⟨w, hw, hcw⟩ := reachOfAncestorSet G hc
      simp only [mem_union, mem_singleton] at hw
      rcases hw with (rfl | rfl) | rfl
      · exact hcw.trans hta
      · rcases reach_under_or_via G a hcw with h | ⟨h, _⟩
        · exact (no_ancestor_across_disjoint hd hpa (h.head (mem_sdiff.mpr ⟨hp, hpn⟩))).elim
        · exact h
      · exact hcw

private theorem dsep_under_t_of_two_links {n : ℕ} (G : Graph (Fin n)) (a t y : Fin n)
    (hta : Reach G t a)
    (hat : Disjoint (ancestors (under G {t}) {a}) (ancestors (under G {t}) {t}))
    (hay : Disjoint (ancestors G {a}) (ancestors (under G {a}) {y})) :
    DSep (under G {t}) {y} {t} ∅ := by
  apply DSep.symm
  apply dsep_of_disjoint_ancestors
  apply disjoint_left.mpr
  intro i hit hiy
  have p := reachOfAncestor _ hit
  have q := reachOfAncestor _ hiy
  rcases reach_under_or_via (under G {t}) a q with h | ⟨h, _⟩
  · have he : (under (under G {t}) {a}).Sub (under G {a}) :=
      fun _ _ hp => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hp).1).1, (mem_sdiff.mp hp).2⟩
    have hiA := (reach_sub (sub_under_graph G t) p).trans hta
    exact no_ancestor_across_disjoint hay hiA (reach_sub he h)
  · exact no_ancestor_across_disjoint hat h p

private theorem dsep_of_single_parent_given_parent {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (a b y : Fin n)
    (hby : ¬ Reach G b y) (hba : ¬ Reach G b a) (hb : G b ⊆ {a}) (hyb : y ≠ b) :
    DSep G {y} {b} {a} := by
  apply DSep.symm
  apply dsep_of_parent_partition G b y {a} (fun i => i = b) rfl hyb
  intro c hc p hp hpa
  constructor
  · intro e
    subst c
    exact (hpa (hb hp)).elim
  · intro e
    subst p
    obtain ⟨w, hw, hcw⟩ := reachOfAncestorSet G hc
    simp only [mem_union, mem_singleton] at hw
    rcases hw with (rfl | rfl) | rfl
    · obtain ⟨rank, hrank⟩ := hG
      exact (not_lt_of_ge (ancestor_rank_le hrank hcw) (hrank _ _ hp)).elim
    · exact (hby (hcw.head hp)).elim
    · exact (hba (hcw.head hp)).elim

private theorem dsep_given_single_parent_child {n : ℕ} (G : Graph (Fin n))
    (a b y : Fin n) (hby : ¬ Reach G b y) (hb : G b ⊆ {a})
    (hd : Disjoint (ancestors G {a}) (ancestors G {y})) :
    DSep G {y} {a} {b} := by
  apply DSep.symm
  apply dsep_of_parent_partition G a y {b} (fun i => Reach G i a ∨ i = b)
    (Or.inl .refl)
  · rintro (hy | rfl)
    · exact no_ancestor_across_disjoint hd hy .refl
    · exact hby .refl
  · intro c hc p hp hpb
    constructor
    · rintro (hca | rfl)
      · exact Or.inl (hca.head hp)
      · have e := mem_singleton.mp (hb hp)
        subst p
        exact Or.inl .refl
    · rintro (hpa | rfl)
      · obtain ⟨w, hw, hcw⟩ := reachOfAncestorSet G hc
        simp only [mem_union, mem_singleton] at hw
        rcases hw with (rfl | rfl) | rfl
        · exact Or.inl hcw
        · exact (no_ancestor_across_disjoint hd hpa (hcw.head hp)).elim
        · cases hcw with
          | refl => exact Or.inr rfl
          | tail h hcb =>
            have e := mem_singleton.mp (hb hcb)
            exact Or.inl (e ▸ h)
      · exact (hpb (mem_singleton_self _)).elim

/-- In the presence of a directed effect, if B lies outside the ancestry of
    the other roles, the outcome separation given A suffices to obtain the
    fourth disjunct from validity. -/
theorem necessary_effect_with_outcome_separator {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hba : r 3 ∉ ancestors G {r 2})
    (hby : r 3 ∉ ancestors G {r 1}) (hty : r 0 ∈ ancestors G {r 1})
    (hyb : DSep G {r 1} {r 3} {r 2}) : C.Holds G r := by
  obtain ⟨hta, hat, hay⟩ :=
    necessary_effect_of_b_outside_role_ancestry G hG r hr hv hba hby hty
  have hs := dsep_outcome_from_ancestor_given_a G _ _ _ (reachOfAncestor G hta) hay
  have hu := dsep_under_t_of_two_links G _ _ _ (reachOfAncestor G hta) hat hay
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyb, hs, hu⟩)))

/-- The criterion is necessary when B has no parents other than possibly A
    and B is outside the ancestry of all three other roles. -/
theorem necessary_when_b_has_only_a_as_possible_parent {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hb : G (r 3) ⊆ {r 2})
    (hbt : r 3 ∉ ancestors G {r 0}) (hba : r 3 ∉ ancestors G {r 2})
    (hby : r 3 ∉ ancestors G {r 1}) : C.Holds G r := by
  have hby' : ¬ Reach G (r 3) (r 1) := fun p => hby ((reach_ana _).mp p)
  have hba' : ¬ Reach G (r 3) (r 2) := fun p => hba ((reach_ana _).mp p)
  have hsep := dsep_of_single_parent_given_parent G hG _ _ _ hby' hba' hb (hr.ne (by decide))
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · exact necessary_effect_with_outcome_separator G hG r hr hv hba hby hty hsep
  · rcases necessary_no_effect_of_b_outside_role_ancestry G hG r hr hv hbt hba hby hty with h | h
    · have hat := dsep_of_disjoint_ancestors G _ _ h
      simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
        under_empty, LawfulSingleton.insert_empty_eq]
      exact Or.inr (Or.inl ⟨hty, hat, hsep⟩)
    · have hya := dsep_given_single_parent_child G _ _ _ hby' hb h
      simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
        under_empty, LawfulSingleton.insert_empty_eq]
      exact Or.inl ⟨hty, hya⟩

private theorem dsep_outcome_with_b_ancestral_parents {n : ℕ} (G : Graph (Fin n))
    (a b y : Fin n) (hb : G b ⊆ ancestors G {a}) (hby : ¬ Reach G b y)
    (hd : Disjoint (ancestors G {a}) (ancestors (under G {a}) {y})) :
    DSep G {y} {b} {a} := by
  apply DSep.symm
  apply dsep_of_parent_partition G b y {a}
    (fun i => Reach G i a ∨ i = b) (Or.inr rfl)
  · rintro (hy | rfl)
    · exact no_ancestor_across_disjoint hd hy .refl
    · exact hby .refl
  · intro c hc p hp hpa
    constructor
    · rintro (hca | rfl)
      · exact Or.inl (hca.head hp)
      · exact Or.inl (reachOfAncestor G (hb hp))
    · intro hp'
      obtain ⟨w, hw, hcw⟩ := reachOfAncestorSet G hc
      simp only [mem_union, mem_singleton] at hw
      rcases hw with (rfl | rfl) | rfl
      · cases hcw with
        | refl => exact Or.inr rfl
        | tail h hcb => exact Or.inl (h.trans (reachOfAncestor G (hb hcb)))
      · rcases reach_under_or_via G a hcw with h | ⟨h, _⟩
        · rcases hp' with h1 | rfl
          · exact (no_ancestor_across_disjoint hd h1 (h.head (mem_sdiff.mpr ⟨hp, hpa⟩))).elim
          · exact (hby (hcw.head hp)).elim
        · exact Or.inl h
      · exact Or.inl hcw

/-- In the directed-effect case the criterion follows whenever B is outside
    the ancestry of A and Y and each parent of B is an ancestor of A. -/
theorem necessary_effect_with_b_ancestral_parents {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hba : r 3 ∉ ancestors G {r 2}) (hby : r 3 ∉ ancestors G {r 1})
    (hb : G (r 3) ⊆ ancestors G {r 2}) (hty : r 0 ∈ ancestors G {r 1}) :
    C.Holds G r := by
  have hd := (necessary_effect_of_b_outside_role_ancestry G hG r hr hv hba hby hty).2.2
  have hs := dsep_outcome_with_b_ancestral_parents G _ _ _ hb
    (fun p => hby ((reach_ana _).mp p)) hd
  exact necessary_effect_with_outcome_separator G hG r hr hv hba hby hty hs

/-- After deleting arrows out of B, a remaining directed effect forces
    observational separation of Y and T given A, as well as unconditional
    separation of Y and T after additionally deleting arrows out of T. -/
theorem necessary_effect_separations_after_cutting_b {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors (under G {r 3}) {r 1}) :
    DSep (under G {r 3}) {r 1} {r 0} {r 2} ∧
      DSep (under (under G {r 3}) {r 0}) {r 1} {r 0} ∅ := by
  let H := under G {r 3}
  have hs : H.Sub G := sub_under_graph G (r 3)
  obtain ⟨rank, hrank⟩ := hG
  have hH : Acyclic H := ⟨rank, fun i j hj => hrank i j (hs i hj)⟩
  have hb (i : Fin 4) (hi : i ≠ 3) : r 3 ∉ ancestors H {r i} := by
    intro h
    rcases (reachOfAncestor H h).cases_head with e | ⟨j, hj, _⟩
    · exact (hr.ne hi) e.symm
    · exact (mem_sdiff.mp hj).2 (mem_singleton_self _)
  obtain ⟨hta, hat, hay⟩ := necessary_effect_of_b_outside_role_ancestry H hH r hr
    (fun card => (hv card).anti hs) (hb 2 (by decide)) (hb 1 (by decide)) hty
  exact ⟨dsep_outcome_from_ancestor_given_a H _ _ _ (reachOfAncestor H hta) hay,
    dsep_under_t_of_two_links H _ _ _ (reachOfAncestor H hta) hat hay⟩

private noncomputable def binaryConfig {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) : Fin 2 := by
  classical
  exact if activated G S i then 1 else 0

private theorem binaryConfig_one {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) :
    binaryConfig G S i = 1 ↔ activated G S i := by
  classical
  by_cases h : activated G S i <;> simp [binaryConfig, h]

private theorem binaryConfig_zero {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) :
    binaryConfig G S i = 0 ↔ ¬ activated G S i := by
  classical
  by_cases h : activated G S i <;> simp [binaryConfig, h]

set_option maxHeartbeats 800000 in
private theorem binaryConfig_mass {n : ℕ} (G : Graph (Fin n)) (D S X : Finset (Fin n))
    (hS : S ⊆ D) (ε : ℝ) (hε : 0 < ε) (hε' : ε < 1)
    (hsmall : (n : ℝ) * ε < 1 / 100)
    (hpos : ∀ i : Fin n, 0 < (if i ∈ D then (1 / 2 : ℝ) else ε))
    (hlt : ∀ i : Fin n, (if i ∈ D then (1 / 2 : ℝ) else ε) < 1) :
    let M := binaryCopyModel G (fun i => if i ∈ D then 1 / 2 else ε) hpos hlt
    let w := binaryConfig (bar G X) S
    (1 / 2 : ℝ) ^ (D \ X).card * (99 / 100) < M.doJoint X w w := by
  classical
  dsimp only
  let w := binaryConfig (bar G X) S
  let M := binaryCopyModel G (fun i => if i ∈ D then 1 / 2 else ε) hpos hlt
  let U := univ \ X
  let W := U \ D
  have hgood (i : Fin n) (hi : i ∈ W) : 1 - ε ≤ M.cpt i w (w i) := by
    have hiD : i ∉ D := (mem_sdiff.mp hi).2
    have hiX : i ∉ X := (mem_sdiff.mp (mem_sdiff.mp hi).1).2
    have hin : bar G X i = G i := by simp [bar, hiX]
    have hsig : binarySignal G i w = true ↔ activated (bar G X) S i := by
      rw [binarySignal_spec, ← hin]
      constructor
      · rintro ⟨j, hj, hw⟩
        obtain ⟨s, hs, p⟩ := (binaryConfig_one _ _ _).mp hw
        exact ⟨s, hs, p.tail hj⟩
      · rintro ⟨s, hs, p⟩
        cases p with
        | refl => exact (hiD (hS hs)).elim
        | tail p hp => exact ⟨_, hp, (binaryConfig_one _ _ _).mpr ⟨s, hs, p⟩⟩
    change 1 - ε ≤ pathWeight (if i ∈ D then 1 / 2 else ε) (binarySignal G i w) (w i)
    rw [ite_eq_right hiD, pathWeight_two, ite_eq_left]
    by_cases hx : activated (bar G X) S i
    · rw [ite_eq_left (hsig.mpr hx)]
      exact (binaryConfig_one _ _ _).mpr hx
    · have hn : binarySignal G i w = false := Bool.eq_false_iff.mpr (fun h => hx (hsig.mp h))
      rw [hn]
      exact (binaryConfig_zero _ _ _).mpr hx
  have hWcard : (W.card : ℝ) ≤ n := by
    exact_mod_cast (show W.card ≤ n by simpa using card_le_univ W)
  have hprod : 99 / 100 < ∏ i ∈ W, M.cpt i w (w i) := by
    have hp := prod_lower W (fun i => M.cpt i w (w i)) hε.le hε'.le hgood
    linarith [mul_le_mul_of_nonneg_right hWcard hε.le]
  have hsplit : U ∩ D = D \ X := by
    ext i
    simp [U, and_comm]
  change _ < M.doJoint X w w
  rw [Model.doJoint, ite_eq_left (fun _ _ => rfl)]
  change _ < ∏ i ∈ U, M.cpt i w (w i)
  rw [← prod_sdiff (inter_subset_left : U ∩ D ⊆ U)]
  have hleft : U \ (U ∩ D) = W := by
    ext i
    simp only [W, mem_sdiff, mem_inter]
    tauto
  rw [hleft]
  have hhalf : (∏ i ∈ U ∩ D, M.cpt i w (w i)) = (1 / 2 : ℝ) ^ (D \ X).card := by
    calc
      _ = ∏ _i ∈ U ∩ D, (1 / 2 : ℝ) := by
        apply prod_congr rfl
        intro i hi
        simp only [M, binaryCopyModel, ite_eq_left (mem_inter.mp hi).2, pathWeight_two]
        split <;> norm_num
      _ = _ := by rw [prod_const, hsplit]
  rw [hhalf, mul_comm]
  exact mul_lt_mul_of_pos_right hprod (by positivity)

private theorem sum_at_three_le {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (f : ι → ℝ) (hf : ∀ z, 0 ≤ f z) {u v w : ι}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S) :
    f u + f v + f w ≤ ∑ z ∈ S, f z := by
  have hsub : ({u, v, w} : Finset ι) ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have h := sum_le_sum_of_subset_of_nonneg (f := f) hsub (fun z _ _ => hf z)
  simpa [huv, huw, hvw, add_assoc] using h

private theorem cond_lower_after_excluding_three {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : (∀ i, V i) → ℝ) (hf : ∀ z, 0 ≤ f z) (hn : ∑ z, f z = 1)
    (X Z : Finset ι) {u v w x z : ∀ i, V i}
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hu : ¬ ∀ i ∈ Z, u i = z i) (hv : ¬ ∀ i ∈ Z, v i = z i)
    (hw : ¬ ∀ i ∈ Z, w i = z i) (hx : ∀ i ∈ X ∪ Z, x i = z i)
    (fu : 49 / 200 < f u) (fv : 49 / 200 < f v) (fw : 49 / 200 < f w)
    (fx : 49 / 200 < f x) : 9 / 10 < cond f X Z z := by
  let S := univ.filter fun w : ∀ i, V i => ∀ i ∈ Z, w i = z i
  have h := sum_at_three_le (univ \ S) f hf huv huw hvw
    (by simpa [S] using hu) (by simpa [S] using hv) (by simpa [S] using hw)
  have hup : marg f Z z ≤ 1 - (f u + f v + f w) := by
    change (∑ w ∈ S, f w) ≤ _
    have hsplit : (∑ w ∈ univ \ S, f w) + (∑ w ∈ S, f w) = 1 := by
      rw [sum_sdiff (subset_univ S), hn]
    linarith
  have hlow : f x ≤ marg f (X ∪ Z) z := by
    unfold marg
    exact single_le_sum (fun w _ => hf w) (by simpa using hx)
  have hden : 0 < marg f Z z := by
    have hx' : ∀ i ∈ Z, x i = z i := fun i hi => hx i (mem_union_right _ hi)
    rw [← marg_congr f Z hx']
    exact marg_pos hf Z (by linarith)
  unfold cond
  exact (lt_div_iff₀ hden).mpr (by linarith)

private theorem eval_lower_of_configuration {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (M : Model G (fun _ => Fin 2)) (x z : Fin n → Fin 2)
    (hz : ∀ i ∉ ({r 2, r 3} : Finset (Fin n)), z i = x i) :
    cond M.joint {r 2} {r 0} z * (cond M.joint {r 3} ∅ z *
      cond M.joint {r 1} {r 2, r 3} z) ≤ (F.map r).eval M.joint x := by
  simp only [Term.eval, F, Term.map, image_insert, image_singleton, image_empty, List.map,
    List.prod_cons, List.prod_nil, mul_one]
  exact single_le_sum (fun w _ =>
    mul_nonneg (cond_joint_nonneg M _ _ w)
      (mul_nonneg (cond_joint_nonneg M _ _ w) (cond_joint_nonneg M _ _ w))) (by simpa using hz)

set_option maxHeartbeats 1800000 in
/-- With no directed treatment effect and disjoint ancestry for A and Y,
    validity forbids simultaneous marginal treks from T to A and to Y
    whenever T is an ancestor of B. -/
theorem necessary_no_effect_t_ancestor_of_b {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (htb : r 0 ∈ ancestors G {r 3}) (hty : r 0 ∉ ancestors G {r 1})
    (hd : Disjoint (ancestors G {r 2}) (ancestors G {r 1})) :
    Disjoint (ancestors G {r 2}) (ancestors G {r 0}) ∨
      Disjoint (ancestors G {r 0}) (ancestors G {r 1}) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨s, hsa, hst⟩ := not_disjoint_iff.mp h.1
  obtain ⟨q, hqt, hqy⟩ := not_disjoint_iff.mp h.2
  let a := r 2
  let b := r 3
  let t := r 0
  let y := r 1
  have psa : Reach G s a := reachOfAncestor _ hsa
  have pst : Reach G s t := reachOfAncestor _ hst
  have pqt : Reach G q t := reachOfAncestor _ hqt
  have pqy : Reach G q y := reachOfAncestor _ hqy
  have hsy : ¬ Reach G s y := fun p => no_ancestor_across_disjoint hd psa p
  have hqa : ¬ Reach G q a := fun p => no_ancestor_across_disjoint hd p pqy
  have hta : ¬ Reach G t a := fun p => hqa (pqt.trans p)
  have hsq : s ≠ q := fun e => hsy (e ▸ pqy)
  have hst' : s ≠ t := fun e => hta (e ▸ psa)
  have hty' : ¬ Reach G t y := fun p => hty ((reach_ana _).mp p)
  have ptb : Reach G t b := reachOfAncestor _ htb
  have hqt' : q ≠ t := fun e => hty' (e ▸ pqy)
  have hat : a ≠ t := hr.ne (by decide)
  have hyt : y ≠ t := hr.ne (by decide)
  have hbt : b ≠ t := hr.ne (by decide)
  let D : Finset (Fin n) := {s, q}
  let ε : ℝ := 1 / (100 * ((n : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hε' : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hsmall : (n : ℝ) * ε < 1 / 100 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    ring_nf
    linarith
  have hp (i : Fin n) : 0 < (if i ∈ D then (1 / 2 : ℝ) else ε) := by
    split <;> linarith
  have hlt (i : Fin n) : (if i ∈ D then (1 / 2 : ℝ) else ε) < 1 := by
    split <;> linarith
  let M := binaryCopyModel G (fun i => if i ∈ D then 1 / 2 else ε) hp hlt
  let w (S : Finset (Fin n)) := binaryConfig G S
  let o := w ∅
  let u := w {s}
  let v := w {q}
  let k := w D
  let x := Function.update v t 0
  have ho (i : Fin n) : o i = 0 := (binaryConfig_zero _ _ _).mpr (by simp [activated])
  have hua : u a = 1 := (binaryConfig_one _ _ _).mpr ⟨s, mem_singleton_self _, psa⟩
  have hya : v a = 0 := (binaryConfig_zero _ _ _).mpr (by simpa [activated] using hqa)
  have huy : u y = 0 := (binaryConfig_zero _ _ _).mpr (by simpa [activated] using hsy)
  have hvy : v y = 1 := (binaryConfig_one _ _ _).mpr ⟨q, mem_singleton_self _, pqy⟩
  have hka : k a = 1 := (binaryConfig_one _ _ _).mpr ⟨s, by simp [D], psa⟩
  have hky : k y = 1 := (binaryConfig_one _ _ _).mpr ⟨q, by simp [D], pqy⟩
  have hut : u t = 1 := (binaryConfig_one _ _ _).mpr ⟨s, mem_singleton_self _, pst⟩
  have hvt : v t = 1 := (binaryConfig_one _ _ _).mpr ⟨q, mem_singleton_self _, pqt⟩
  have hkt : k t = 1 := (binaryConfig_one _ _ _).mpr ⟨s, by simp [D], pst⟩
  have hub : u b = 1 := (binaryConfig_one _ _ _).mpr ⟨s, mem_singleton_self _, pst.trans ptb⟩
  have hvb : v b = 1 := (binaryConfig_one _ _ _).mpr ⟨q, mem_singleton_self _, pqt.trans ptb⟩
  have hkb : k b = 1 := (binaryConfig_one _ _ _).mpr ⟨s, by simp [D], pst.trans ptb⟩
  have hxa : x a = 0 := by
    dsimp only [x]
    rw [Function.update_of_ne hat, hya]
  have hxt : x t = 0 := Function.update_self _ _ _
  have hxy : x y = 1 := by
    dsimp only [x]
    rw [Function.update_of_ne hyt, hvy]
  have hxb : x b = 1 := by
    dsimp only [x]
    rw [Function.update_of_ne hbt, hvb]
  have hm (S : Finset (Fin n)) (hS : S ⊆ D) : 49 / 200 < M.joint (w S) := by
    have he := binaryConfig_mass G D S ∅ hS ε hε hε' hsmall hp hlt
    dsimp only at he
    simp only [sdiff_empty, bar_empty, Model.doJoint_empty, D, card_pair hsq] at he
    change 49 / 200 < M.joint (w S)
    linarith [show (1 / 2 : ℝ)^2 * (99 / 100) < M.joint (w S) from he]
  have f0 : 49 / 200 < M.joint o := hm ∅ (empty_subset _)
  have fu : 49 / 200 < M.joint u := hm {s} (by simp [D])
  have fv : 49 / 200 < M.joint v := hm {q} (by simp [D])
  have fk : 49 / 200 < M.joint k := hm D Subset.rfl
  have fn : ∀ z, 0 ≤ M.joint z := fun z => prod_nonneg fun i _ => (M.pos i z (z i)).le
  have fsum : ∑ z, M.joint z = 1 := by rw [← M.doJoint_empty x, M.sum_doJoint hG]
  have huv : u ≠ v := by
    intro e
    rw [e, hya] at hua
    exact (by decide : (0 : Fin 2) ≠ 1) hua
  have huk : u ≠ k := by
    intro e
    rw [e, hky] at huy
    exact (by decide : (1 : Fin 2) ≠ 0) huy
  have hvk : v ≠ k := by
    intro e
    rw [e, hka] at hya
    exact (by decide : (1 : Fin 2) ≠ 0) hya
  have hou : o ≠ u := by
    intro e
    have e' := ho a
    rw [e, hua] at e'
    exact (by decide : (1 : Fin 2) ≠ 0) e'
  have hok : o ≠ k := by
    intro e
    have e' := ho a
    rw [e, hka] at e'
    exact (by decide : (1 : Fin 2) ≠ 0) e'
  have hca : 9 / 10 < cond M.joint {a} {t} x := by
    apply cond_lower_after_excluding_three M.joint fn fsum {a} {t} huv huk hvk
      _ _ _ _ fu fv fk f0
    · simp [hut, hxt]
    · simp [hvt, hxt]
    · simp [hkt, hxt]
    · intro i hi
      rcases mem_union.mp hi with h | h
      · obtain rfl := mem_singleton.mp h
        rw [ho, hxa]
      · obtain rfl := mem_singleton.mp h
        rw [ho, hxt]
  have hcy : 9 / 10 < cond M.joint {y} {a, b} x := by
    apply cond_lower_after_excluding_three M.joint fn fsum {y} {a, b} hou hok huk
      _ _ _ _ f0 fu fk fv
    · intro h
      have he := h b (by simp)
      rw [ho, hxb] at he
      exact (by decide : (0 : Fin 2) ≠ 1) he
    · intro h
      have he := h a (by simp)
      rw [hua, hxa] at he
      exact (by decide : (1 : Fin 2) ≠ 0) he
    · intro h
      have he := h a (by simp)
      rw [hka, hxa] at he
      exact (by decide : (1 : Fin 2) ≠ 0) he
    · intro i hi
      have hn : i ≠ t := by
        simp only [mem_union, mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption
      exact (Function.update_of_ne hn _ _).symm
  have hcb : 147 / 200 < cond M.joint {b} ∅ x := by
    have hh := sum_at_three_le (univ.filter fun z : Fin n → Fin 2 => z b = x b)
      M.joint fn huv huk hvk (by simp [hub, hxb]) (by simp [hvb, hxb]) (by simp [hkb, hxb])
    rw [cond, union_empty, marg_empty, fsum, div_one]
    simp only [marg, mem_singleton, forall_eq]
    linarith
  let K := bar G {t}
  let d0 := binaryConfig K ∅
  let du := binaryConfig K {s}
  have hdt0 : d0 t = 0 := (binaryConfig_zero _ _ _).mpr (by simp [activated])
  have hdt1 : du t = 0 := (binaryConfig_zero _ _ _).mpr (by
    intro h
    obtain ⟨i, hi, p⟩ := h
    exact hst' ((mem_singleton.mp hi) ▸ (reach_to_root_eq (by simp [K, bar]) p)))
  have hdy0 : d0 y = 0 := (binaryConfig_zero _ _ _).mpr (by simp [activated])
  have hdy1 : du y = 0 := (binaryConfig_zero _ _ _).mpr (by
    rintro ⟨i, hi, p⟩
    obtain rfl := mem_singleton.mp hi
    exact hsy (reach_sub (sub_bar_graph G t) p))
  have hduA : du a = 1 := (binaryConfig_one _ _ _).mpr
    ⟨s, mem_singleton_self _, reach_avoids_b_of_nonancestor G hta psa⟩
  have hd0A : d0 a = 0 := (binaryConfig_zero _ _ _).mpr (by simp [activated])
  have hdiff : d0 ≠ du := by
    intro e
    rw [e, hduA] at hd0A
    exact (by decide : (1 : Fin 2) ≠ 0) hd0A
  have heqD : D \ {t} = D := by
    ext i
    simp only [D, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨And.left, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
  have hmD (S : Finset (Fin n)) (hS : S ⊆ D) (hd : binaryConfig K S t = 0) :
      49 / 200 < M.doJoint {t} x (binaryConfig K S) := by
    have he := binaryConfig_mass G D S {t} hS ε hε hε' hsmall hp hlt
    dsimp only at he
    rw [heqD, show D.card = 2 from card_pair hsq] at he
    have hsame : M.doJoint {t} (binaryConfig K S) = M.doJoint {t} x :=
      M.doJoint_congr {t} (by
        intro i hi
        obtain rfl := mem_singleton.mp hi
        rw [hd, hxt])
    linarith [show (1 / 2 : ℝ)^2 * (99 / 100) < M.doJoint {t} (binaryConfig K S)
      (binaryConfig K S) from he, congrFun hsame (binaryConfig K S)]
  have hmd0 := hmD ∅ (empty_subset _) hdt0
  have hmdu := hmD {s} (by simp [D]) hdt1
  have htrue : M.effect t y x ≤ 51 / 100 := by
    have hbound := sum_at_two_complement (univ.filter fun z : Fin n → Fin 2 => z y = x y)
      (M.doJoint {t} x) (M.doJoint_nonneg {t} x) (M.sum_doJoint hG {t} x) hdiff
      (by simp [hdy0, hxy]) (by simp [hdy1, hxy])
    unfold Model.effect
    simp only [marg, mem_singleton, forall_eq]
    linarith
  have hlower := eval_lower_of_configuration (r := r) M x x (fun _ _ => rfl)
  change cond M.joint {a} {t} x * (cond M.joint {b} ∅ x *
    cond M.joint {y} {a, b} x) ≤ (F.map r).eval M.joint x at hlower
  have hproduct : (9 / 10 : ℝ) * (147 / 200 * (9 / 10)) ≤
      cond M.joint {a} {t} x * (cond M.joint {b} ∅ x * cond M.joint {y} {a, b} x) := by
    exact mul_le_mul hca.le (mul_le_mul hcb.le hcy.le (by norm_num) ((by norm_num :
      (0 : ℝ) ≤ 147 / 200).trans hcb.le)) (by norm_num)
      ((by norm_num : (0 : ℝ) ≤ 9 / 10).trans hca.le)
  have heq : (F.map r).eval M.joint x = M.effect t y x := hv (fun _ => 2) M x
  linarith only [htrue, hlower, hproduct, heq]

private theorem dsep_a_b_of_parents_ancestral_to_t {n : ℕ} (G : Graph (Fin n)) (a b t : Fin n)
    (hb : G b ⊆ ancestors G {t}) (hba : ¬ Reach G b a)
    (hd : Disjoint (ancestors G {a}) (ancestors G {t})) :
    DSep G {a} {b} ∅ := by
  apply dsep_of_disjoint_ancestors
  apply disjoint_left.mpr
  intro i hia hib
  have p := reachOfAncestor G hib
  cases p with
  | refl => exact hba (reachOfAncestor G hia)
  | tail p hp =>
    exact no_ancestor_across_disjoint hd (reachOfAncestor G hia)
      (p.trans (reachOfAncestor G (hb hp)))

private theorem dsep_given_b_with_parents_ancestral_to_t {n : ℕ} (G : Graph (Fin n))
    (a b t y : Fin n) (hb : G b ⊆ ancestors G {t}) (hby : ¬ Reach G b y)
    (hay : Disjoint (ancestors G {a}) (ancestors G {y}))
    (hty : Disjoint (ancestors G {t}) (ancestors G {y})) :
    DSep G {y} {a} {b} := by
  apply DSep.symm
  apply dsep_of_parent_partition G a y {b}
    (fun i => Reach G i a ∨ Reach G i t ∨ i = b) (Or.inl .refl)
  · rintro (h | h | rfl)
    · exact no_ancestor_across_disjoint hay h .refl
    · exact no_ancestor_across_disjoint hty h .refl
    · exact hby .refl
  · intro c hc p hp hpb
    constructor
    · rintro (h | h | rfl)
      · exact Or.inl (h.head hp)
      · exact Or.inr (Or.inl (h.head hp))
      · exact Or.inr (Or.inl (reachOfAncestor G (hb hp)))
    · intro h
      obtain ⟨w, hw, hcw⟩ := reachOfAncestorSet G hc
      simp only [mem_union, mem_singleton] at hw
      rcases hw with (rfl | rfl) | rfl
      · exact Or.inl hcw
      · rcases h with h | h | rfl
        · exact (no_ancestor_across_disjoint hay h (hcw.head hp)).elim
        · exact (no_ancestor_across_disjoint hty h (hcw.head hp)).elim
        · exact (hpb (mem_singleton_self _)).elim
      · cases hcw with
        | refl => exact Or.inr (Or.inr rfl)
        | tail h hcb =>
          exact Or.inr (Or.inl (h.trans (reachOfAncestor G (hb hcb))))

/-- The criterion is necessary when T is an ancestor of B, all parents
    of B are ancestors of T, and B is outside the ancestry of A and Y. -/
theorem necessary_when_b_has_parents_ancestral_to_t {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (htb : r 0 ∈ ancestors G {r 3}) (hb : G (r 3) ⊆ ancestors G {r 0})
    (hba : r 3 ∉ ancestors G {r 2}) (hby : r 3 ∉ ancestors G {r 1}) : C.Holds G r := by
  obtain ⟨rank, hrank⟩ := hG
  have hG : Acyclic G := ⟨rank, hrank⟩
  have hbt : r 3 ∉ ancestors G {r 0} := by
    intro h
    exact (not_lt_of_ge (ancestor_rank_le hrank (reachOfAncestor G h)))
      (ancestor_rank_lt hrank (reachOfAncestor G htb) (hr.ne (by decide)))
  have hba' : ¬ Reach G (r 3) (r 2) := fun h => hba ((reach_ana _).mp h)
  have hby' : ¬ Reach G (r 3) (r 1) := fun h => hby ((reach_ana _).mp h)
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · have hta := (treatment_effect_must_use_a G hG r hr hv hty).1
    have hp : G (r 3) ⊆ ancestors G {r 2} := by
      intro i hi
      exact (reach_ana _).mp ((reachOfAncestor G (hb hi)).trans hta)
    exact necessary_effect_with_b_ancestral_parents G hG r hr hv hba hby hp hty
  · have hs := necessary_no_effect_of_b_outside_role_ancestry G hG r hr hv hbt hba hby hty
    have ho := fun h => necessary_no_effect_t_ancestor_of_b G hG r hr hv htb hty h
    simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
      under_empty, LawfulSingleton.insert_empty_eq]
    have branch3 (hd : Disjoint (ancestors G {r 2}) (ancestors G {r 0})) :
        r 0 ∉ ancestors G {r 1} ∧ DSep G {r 2} {r 0} ∅ ∧ DSep G {r 2} {r 3} ∅ :=
      ⟨hty, dsep_of_disjoint_ancestors G _ _ hd,
        dsep_a_b_of_parents_ancestral_to_t G _ _ _ hb hba' hd⟩
    rcases hs with ha | ha
    · exact Or.inr (Or.inr (Or.inl (branch3 ha)))
    · rcases ho ha with ht | ht
      · exact Or.inr (Or.inr (Or.inl (branch3 ht)))
      · exact Or.inl ⟨hty, dsep_given_b_with_parents_ancestral_to_t G _ _ _ _ hb hby' ha ht⟩

private theorem dsep_given_third_of_disjoint_sides {n : ℕ} (G : Graph (Fin n))
    (u v w : Fin n) (huv : Disjoint (ancestors G {u}) (ancestors G {v}))
    (huw : Disjoint (ancestors G {u}) (ancestors G {w})) :
    DSep G {u} {v} {w} := by
  apply dsep_of_parent_partition G u v {w} (fun i => Reach G i u) .refl
  · exact fun h => no_ancestor_across_disjoint huv h .refl
  · intro c hc p hp _
    refine ⟨fun h => h.head hp, fun h => ?_⟩
    obtain ⟨d, hd, hcd⟩ := reachOfAncestorSet G hc
    simp only [mem_union, mem_singleton] at hd
    rcases hd with (rfl | rfl) | rfl
    · exact hcd
    · exact (no_ancestor_across_disjoint huv h (hcd.head hp)).elim
    · exact (no_ancestor_across_disjoint huw h (hcd.head hp)).elim

private theorem margin_upper_of_three_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Fin 2) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (Z : Finset ι) (x : ι → Fin 2) {p q r : ι → Fin 2}
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hp : ¬ ∀ i ∈ Z, p i = x i) (hq : ¬ ∀ i ∈ Z, q i = x i)
    (hr : ¬ ∀ i ∈ Z, r i = x i) :
    marg f Z x ≤ 1 - (f p + f q + f r) := by
  let S := univ.filter fun w : ι → Fin 2 => ∀ i ∈ Z, w i = x i
  change (∑ w ∈ S, f w) ≤ _
  have hlower := sum_at_three_le (univ \ S) f hf hpq hpr hqr
    (by simpa [S] using hp) (by simpa [S] using hq) (by simpa [S] using hr)
  have hsplit := sum_sdiff (f := f) (subset_univ S)
  rw [hn] at hsplit
  linarith

set_option maxHeartbeats 2500000 in
private theorem collider_source_countermodel {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (s q : Fin n)
    (hsa' : Reach G s (r 2)) (hsb' : Reach G s (r 3))
    (hqy' : Reach G q (r 1)) (hqb' : Reach G q (r 3))
    (hqa : ¬ Reach G q (r 2)) (hsq' : ¬ Reach G s q) (hqt : q ≠ r 0)
    (hmode : s = r 0 ∨ ¬ Reach G s (r 1)) : False := by
  classical
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  have hsq : s ≠ q := fun e => hsq' (e ▸ .refl)
  have hqt : q ≠ t := hqt
  have hat : a ≠ t := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  have hta : t ≠ a := hat.symm
  have hbt : b ≠ t := hr.ne (by decide)
  have hyt : y ≠ t := hr.ne (by decide)
  have hba : b ≠ a := hr.ne (by decide)
  let D : Finset (Fin n) := {s, q}
  let ε : ℝ := 1 / (128 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := by positivity
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hsmall : (n : ℝ) * ε < 1 / 100 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  have hε' : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hp (i : Fin n) : 0 < (if i ∈ D then (1 / 2 : ℝ) else ε) := by
    split <;> positivity
  have hl (i : Fin n) : (if i ∈ D then (1 / 2 : ℝ) else ε) < 1 := by
    split
    · norm_num
    · exact hε'
  let M := binaryCopyModel G (fun i => if i ∈ D then 1 / 2 else ε) hp hl
  let z := binaryConfig G ∅
  let u := binaryConfig G {s}
  let v := binaryConfig G {q}
  let w := binaryConfig G D
  have hz (i : Fin n) : z i = 0 := (binaryConfig_zero _ _ _).mpr (by simp [activated])
  have hua : u a = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr hsa')
  have hub : u b = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr hsb')
  have huq : u q = 0 := (binaryConfig_zero _ _ _).mpr (fun h => hsq' (activated_one.mp h))
  have hva : v a = 0 := (binaryConfig_zero _ _ _).mpr (fun h => hqa (activated_one.mp h))
  have hvb : v b = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr hqb')
  have hvy : v y = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr hqy')
  have hwa : w a = 1 := (binaryConfig_one _ _ _).mpr (activated_two.mpr (Or.inl hsa'))
  have hwb : w b = 1 := (binaryConfig_one _ _ _).mpr (activated_two.mpr (Or.inl hsb'))
  have hwy : w y = 1 := (binaryConfig_one _ _ _).mpr (activated_two.mpr (Or.inr hqy'))
  have neq {x x' : Fin n → Fin 2} {i : Fin n} (h : x i ≠ x' i) : x ≠ x' :=
    fun e => h (congrFun e i)
  have hzu : z ≠ u := neq (by rw [hz a, hua]; decide)
  have hzv : z ≠ v := neq (by rw [hz y, hvy]; decide)
  have hzw : z ≠ w := neq (by rw [hz a, hwa]; decide)
  have huv : u ≠ v := neq (by rw [hua, hva]; decide)
  have hwq : w q = 1 :=
    (binaryConfig_one _ _ _).mpr (activated_two.mpr (Or.inr .refl))
  have huw : u ≠ w := neq (by rw [huq, hwq]; decide)
  have hvw : v ≠ w := neq (by rw [hva, hwa]; decide)
  have hm (S : Finset (Fin n)) (hS : S ⊆ D) : 99 / 400 < M.joint (binaryConfig G S) := by
    have hm' := binaryConfig_mass G D S ∅ hS ε hε hε' hsmall hp hl
    change _ < M.doJoint ∅ (binaryConfig (bar G ∅) S) (binaryConfig (bar G ∅) S) at hm'
    rw [sdiff_empty, bar_empty, M.doJoint_empty, show D.card = 2 from card_pair hsq] at hm'
    norm_num at hm' ⊢
    exact hm'
  have mz : 99 / 400 < M.joint z := hm ∅ (empty_subset _)
  have mu : 99 / 400 < M.joint u := hm {s} (by simp [D])
  have mv : 99 / 400 < M.joint v := hm {q} (by simp [D])
  have mw : 99 / 400 < M.joint w := hm D Subset.rfl
  have hnon (x : Fin n → Fin 2) : 0 ≤ M.joint x :=
    prod_nonneg fun i _ => (M.pos i x (x i)).le
  have hsum : ∑ x, M.joint x = 1 := by rw [← M.doJoint_empty z, M.sum_doJoint hG]
  have mlo {Z : Finset (Fin n)} {x d : Fin n → Fin 2}
      (hh : ∀ i ∈ Z, d i = x i) : M.joint d ≤ marg M.joint Z x := by
    unfold marg
    exact single_le_sum (fun _ _ => hnon _) (by simpa using hh)
  have mlo₂ {Z : Finset (Fin n)} {x d e : Fin n → Fin 2} (hne : d ≠ e)
      (hd : ∀ i ∈ Z, d i = x i) (he : ∀ i ∈ Z, e i = x i) :
      M.joint d + M.joint e ≤ marg M.joint Z x :=
    sum_at_two_le _ _ hnon hne (by simpa using hd) (by simpa using he)
  have mup {Z : Finset (Fin n)} {x d e : Fin n → Fin 2} (hne : d ≠ e)
      (hd : ¬ ∀ i ∈ Z, d i = x i) (he : ¬ ∀ i ∈ Z, e i = x i) :
      marg M.joint Z x ≤ 1 - (M.joint d + M.joint e) :=
    sum_at_two_complement _ _ hnon hsum hne (by simpa using hd) (by simpa using he)
  have mone (Z : Finset (Fin n)) (x : Fin n → Fin 2) : marg M.joint Z x ≤ 1 := by
    rw [← hsum]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => hnon _)
  have cpos (Z : Finset (Fin n)) (x : Fin n → Fin 2) : 0 < marg M.joint Z x := by
    rw [← M.doJoint_empty x]
    exact M.marg_doJoint_pos ∅ Z x
  let x := Function.update v t 0
  let x' := Function.update x a 1
  have hxA : x a = 0 := by simp [x, hat, hva]
  have hxB : x b = 1 := by simp [x, hbt, hvb]
  have hxY : x y = 1 := by simp [x, hyt, hvy]
  have hxT : x t = 0 := by simp [x]
  have hx'A : x' a = 1 := by simp [x']
  have hx'B : x' b = 1 := by simp [x', hba, hxB]
  have hx'Y : x' y = 1 := by simp [x', hya, hxY]
  have hx'T : x' t = 0 := by simp [x', hta, hxT]
  have ha0 : 12 / 25 < cond M.joint {a} {t} x := by
    unfold cond
    apply (lt_div_iff₀ (cpos _ _)).mpr
    have hzmatch : ∀ i ∈ ({a} ∪ {t} : Finset (Fin n)), z i = x i := by
      simp [hz, hxA, hxT]
    by_cases hqt' : Reach G q t
    · have hvt : v t = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr hqt')
      have hwt : w t = 1 := (binaryConfig_one _ _ _).mpr (activated_two.mpr (Or.inr hqt'))
      have hh := mup (x := x) (Z := {t}) hvw (by simp [hvt, hxT]) (by simp [hwt, hxT])
      linarith [mlo hzmatch]
    · have hvt : v t = 0 :=
        (binaryConfig_zero _ _ _).mpr (fun h => hqt' (activated_one.mp h))
      have hh := mlo₂ hzv hzmatch (by simp [hva, hvt, hxA, hxT])
      linarith [mone {t} x]
  have hy0 : 19 / 20 < cond M.joint {y} {a, b} x := by
    unfold cond
    apply (lt_div_iff₀ (cpos _ _)).mpr
    have hh := margin_upper_of_three_outside _ hnon hsum {a, b} x hzu hzw huw
      (by simp [hz, hxA, hxB]) (by simp [hua, hxA]) (by simp [hwa, hxA])
    have hvmatch : ∀ i ∈ ({y} ∪ {a, b} : Finset (Fin n)), v i = x i := by
      simp [hvy, hva, hvb, hxY, hxA, hxB]
    linarith [mlo hvmatch]
  have hy1 : 12 / 25 < cond M.joint {y} {a, b} x' := by
    unfold cond
    apply (lt_div_iff₀ (cpos _ _)).mpr
    have hh := mup (x := x') (Z := {a, b}) hzv
      (by simp [hz, hx'A]) (by simp [hva, hx'A])
    have hwmatch : ∀ i ∈ ({y} ∪ {a, b} : Finset (Fin n)), w i = x' i := by
      simp [hwy, hwa, hwb, hx'Y, hx'A, hx'B]
    linarith [mlo hwmatch]
  have hb1 : 147 / 200 < cond M.joint {b} ∅ x := by
    rw [cond, union_empty, marg_empty, hsum, div_one]
    have hh := sum_at_three_le (univ.filter fun d : Fin n → Fin 2 => d b = x b)
      M.joint hnon huv huw hvw (by simp [hub, hxB]) (by simp [hvb, hxB]) (by simp [hwb, hxB])
    simp only [marg, mem_singleton, forall_eq]
    linarith
  have hb1' : cond M.joint {b} ∅ x' = cond M.joint {b} ∅ x := by
    apply cond_congr
    simp [hx'B, hxB]
  have hasum : cond M.joint {a} {t} x + cond M.joint {a} {t} x' = 1 := by
    have he := sum_cond_one M.joint (v := a) (C := {t}) (by simpa using hat) x (cpos {t} x)
    rw [Fin.sum_univ_two, Function.update_eq_self_iff.mpr hxA.symm] at he
    exact he
  have hdiff : x ≠ x' := neq (by rw [hxA, hx'A]; decide)
  have heval : cond M.joint {a} {t} x * (cond M.joint {b} ∅ x *
        cond M.joint {y} {a, b} x) +
      cond M.joint {a} {t} x' * (cond M.joint {b} ∅ x' *
        cond M.joint {y} {a, b} x') ≤ (F.map r).eval M.joint x := by
    simp only [Term.eval, F, Term.map, image_insert, image_singleton, image_empty, List.map,
      List.prod_cons, List.prod_nil, mul_one]
    refine sum_at_two_le _ _ (fun w => mul_nonneg (cond_joint_nonneg M _ _ w)
      (mul_nonneg (cond_joint_nonneg M _ _ w) (cond_joint_nonneg M _ _ w))) hdiff
      (by simp) ?_
    simp only [mem_filter, mem_univ, true_and]
    exact fun i hi => Function.update_of_ne (fun e => hi (by simp [a, e])) _ _
  have hbias : 51 / 100 < (F.map r).eval M.joint x := by
    by_cases hst : s = t
    · have ht : Reach G t a := hst ▸ hsa'
      have hqT : ¬ Reach G q t := fun p => hqa (p.trans ht)
      have hut : u t = 1 := (binaryConfig_one _ _ _).mpr
        (activated_one.mpr (hst.symm ▸ .refl))
      have hwt : w t = 1 := (binaryConfig_one _ _ _).mpr
        (activated_two.mpr (Or.inl (hst.symm ▸ .refl)))
      have hvt : v t = 0 :=
        (binaryConfig_zero _ _ _).mpr (fun h => hqT (activated_one.mp h))
      have ha : 19 / 20 < cond M.joint {a} {t} x := by
        unfold cond
        apply (lt_div_iff₀ (cpos _ _)).mpr
        have hnum := mlo₂ (Z := {a} ∪ {t}) (x := x) hzv
          (by simp [hz, hxA, hxT]) (by simp [hva, hvt, hxA, hxT])
        have hden := mup (Z := {t}) (x := x) huw (by simp [hut, hxT]) (by simp [hwt, hxT])
        linarith
      have hh := eval_lower_of_configuration (r := r) M x x (fun _ _ => rfl)
      have hleft := mul_le_mul hb1.le hy0.le (by norm_num) (cond_joint_nonneg M ∅ {b} x)
      have hright := mul_le_mul ha.le hleft (by norm_num)
        (cond_joint_nonneg M {t} {a} x)
      linarith
    have h0 := cond_joint_nonneg M {t} {a} x
    have h1 := cond_joint_nonneg M {t} {a} x'
    have hB := cond_joint_nonneg M ∅ {b} x
    have hbound : (12 / 25 : ℝ) * (19 / 20) + (1 - 12 / 25) * (12 / 25) ≤
        cond M.joint {a} {t} x * cond M.joint {y} {a, b} x +
        cond M.joint {a} {t} x' * cond M.joint {y} {a, b} x' := by
      linarith [mul_le_mul_of_nonneg_left hy0.le h0, mul_le_mul_of_nonneg_left hy1.le h1]
    have hp := mul_le_mul hb1.le hbound (by norm_num) hB
    rw [hb1'] at heval
    nlinarith only [heval, hp]
  let K := bar G {t}
  let d := binaryConfig K ∅
  have hd (i : Fin n) : d i = 0 := (binaryConfig_zero _ _ _).mpr (by simp [activated])
  have hmD (S : Finset (Fin n)) (hS : S ⊆ D) (h0 : binaryConfig K S t = 0) :
      (1 / 2 : ℝ) ^ (D \ {t}).card * (99 / 100) <
        M.doJoint {t} x (binaryConfig K S) := by
    rw [doJoint_same_on_t M t (h0.trans hxT.symm)]
    exact binaryConfig_mass G D S {t} hS ε hε hε' hsmall hp hl
  have ftrue : M.effect t y x ≤ 51 / 100 := by
    have hmass := hmD ∅ (empty_subset _) (hd t)
    by_cases hst : s = t
    · have heq : D \ {t} = {q} := by
        ext i
        simp only [D, hst, mem_sdiff, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | hi, hne⟩
          · exact (hne rfl).elim
          · exact hi
        · rintro rfl
          exact ⟨Or.inr rfl, hqt⟩
      rw [heq, card_singleton, pow_one] at hmass
      have he := effect_le_of_outside_mass M hG t y x d (by simp [hd, hxY])
      linarith
    · have heq : D \ {t} = D := by
        ext i
        simp only [D, mem_sdiff, mem_insert, mem_singleton]
        exact ⟨And.left, fun h => ⟨h, by rcases h with rfl | rfl <;> assumption⟩⟩
      let e := binaryConfig K {s}
      have heT : e t = 0 := (binaryConfig_zero _ _ _).mpr (fun h =>
        hst (reach_to_root_eq (by simp [K, bar]) (activated_one.mp h)))
      have heY : e y = 0 := (binaryConfig_zero _ _ _).mpr (fun h =>
        (hmode.resolve_left hst) (reach_sub (sub_bar_graph G t) (activated_one.mp h)))
      have heS : e s = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr .refl)
      have hmass' := hmD {s} (by simp [D]) heT
      rw [heq, show D.card = 2 from card_pair hsq] at hmass hmass'
      have he := sum_at_two_complement (univ.filter fun z : Fin n → Fin 2 => z y = x y)
        (M.doJoint {t} x) (M.doJoint_nonneg {t} x) (M.sum_doJoint hG {t} x)
        (neq (x := d) (x' := e) (i := s) (by rw [hd s, heS]; decide))
        (by simp [hd, hxY]) (by simp [heY, hxY])
      unfold Model.effect
      simp only [marg, mem_singleton, forall_eq]
      linarith
  linarith only [hbias, ftrue, hv (fun _ => 2) M x]

set_option maxHeartbeats 2500000 in
/-- With no directed treatment effect, two separate sources for A and Y
    that both reach B make the formula invalid. -/
theorem necessary_no_shared_collider_sources {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : ¬ Reach G (r 0) (r 1))
    (hay : Disjoint (ancestors G {r 2}) (ancestors G {r 1})) :
    Disjoint (ancestors G {r 2}) (ancestors G {r 3}) ∨
      Disjoint (ancestors G {r 1}) (ancestors G {r 3}) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨s, hsa, hsb⟩ := not_disjoint_iff.mp h.1
  obtain ⟨q, hqy, hqb⟩ := not_disjoint_iff.mp h.2
  have hsa' := reachOfAncestor G hsa
  have hsb' := reachOfAncestor G hsb
  have hqy' := reachOfAncestor G hqy
  have hqb' := reachOfAncestor G hqb
  have hsy : ¬ Reach G s (r 1) := no_ancestor_across_disjoint hay hsa'
  have hqa : ¬ Reach G q (r 2) := fun h => no_ancestor_across_disjoint hay h hqy'
  have hsq : ¬ Reach G s q := fun h => hsy (h.trans hqy')
  have hqt : q ≠ r 0 := by
    intro e
    subst q
    exact hty hqy'
  exact collider_source_countermodel G hG r hr hv s q hsa' hsb' hqy' hqb'
    hqa hsq hqt (Or.inr hsy)

private theorem separation_after_collider_source_obstruction {n : ℕ} (G : Graph (Fin n))
    (a b y : Fin n) (hay : Disjoint (ancestors G {a}) (ancestors G {y}))
    (h : Disjoint (ancestors G {a}) (ancestors G {b}) ∨
      Disjoint (ancestors G {y}) (ancestors G {b})) :
    DSep G {y} {a} {b} := by
  rcases h with h | h
  · exact (dsep_given_third_of_disjoint_sides G a y b hay h).symm
  · exact dsep_given_third_of_disjoint_sides G y a b hay.symm h

/-- Disjoint A and Y ancestry forces the first disjunct whenever the
    treatment has no directed path to the outcome. -/
theorem necessary_with_disjoint_a_y {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∉ ancestors G {r 1})
    (hay : Disjoint (ancestors G {r 2}) (ancestors G {r 1})) : C.Holds G r := by
  have hh := necessary_no_shared_collider_sources G hG r hr hv (fun h => hty ((reach_ana _).mp h)) hay
  have hs := separation_after_collider_source_obstruction G _ _ _ hay hh
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  exact Or.inl ⟨hty, hs⟩

private theorem treatment_cannot_reach_outcome_after_under_a {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) : ¬ Reach (under G {r 2}) (r 0) (r 1) := by
  let H := under G {r 2}
  intro h
  rcases reach_bar_or_through H (r 2) h with hp | ⟨_, hp⟩
  · have hsub : (bar H {r 2}).Sub (bar G {r 2}) := by
      intro i j hj
      by_cases he : i = r 2
      · simp [bar, he] at hj
      · have hh : j ∈ H i := by simpa [bar, he] using hj
        simpa [bar, he] using sub_under_graph G (r 2) i hh
    exact necessary_no_directed_bypass G hG r hr hv ((reach_ana _).mp (reach_sub hsub hp))
  · rcases hp.cases_head with he | ⟨i, hi, _⟩
    · exact hr.ne (by decide : (2 : Fin 4) ≠ 1) he
    · exact (mem_sdiff.mp hi).2 (mem_singleton_self _)

/-- Disjoint A and Y ancestry after cutting arrows out of A makes B a
    valid adjustment separator for the mediator whenever the formula is valid. -/
theorem necessary_separation_given_b_after_under_a {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hay : Disjoint (ancestors (under G {r 2}) {r 2}) (ancestors (under G {r 2}) {r 1})) :
    DSep (under G {r 2}) {r 1} {r 2} {r 3} := by
  let H := under G {r 2}
  obtain ⟨rank, hRank⟩ := hG
  have hsub := sub_under_graph G (r 2)
  have hH : Acyclic H := ⟨rank, fun i j hj => hRank i j (hsub i hj)⟩
  have hvH : ValidAll H (F.map r) (r 0) (r 1) := fun card => (hv card).anti hsub
  have ht := treatment_cannot_reach_outcome_after_under_a G ⟨rank, hRank⟩ r hr hv
  exact separation_after_collider_source_obstruction H _ _ _ hay
    (necessary_no_shared_collider_sources H hH r hr hvH ht hay)

/-- If the mediation links are marginally unconfounded after the
    corresponding cuts and A cannot reach B, validity forces the sixth
    disjunct. -/
theorem necessary_with_unconfounded_mediation {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hat : Disjoint (ancestors (under G {r 0}) {r 2}) (ancestors (under G {r 0}) {r 0}))
    (hay : Disjoint (ancestors (under G {r 2}) {r 2}) (ancestors (under G {r 2}) {r 1}))
    (hab : r 2 ∉ ancestors G {r 3}) : C.Holds G r := by
  let K := under (bar G {r 0}) {r 2}
  have hsub : K.Sub (under G {r 2}) := by
    intro i j hj
    have h := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨sub_bar_graph G (r 0) i h.1, h.2⟩
  have hroot : K (r 0) = ∅ := by simp [K, bar, under]
  have hsep := dsep_of_disjoint_ancestors K _ _ (disjoint_ancestors_of_sub hsub hay)
  have hs : DSep K {r 1} {r 2} {r 0} :=
    ⟨dsepDir_condition_root K _ _ _ hroot hsep.2, dsepDir_condition_root K _ _ _ hroot hsep.1⟩
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨dsep_of_disjoint_ancestors _ _ _ hat, hs, necessary_mediation_separation G hG r hr hv,
      hab, necessary_separation_given_b_after_under_a G hG r hr hv hay⟩))))

/-- With a directed treatment effect, validity forces the criterion
    whenever B and A are ancestrally incomparable and B cannot reach Y. -/
theorem necessary_effect_with_b_incomparable_to_a {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∈ ancestors G {r 1})
    (hab : r 2 ∉ ancestors G {r 3}) (hba : r 3 ∉ ancestors G {r 2})
    (hby : r 3 ∉ ancestors G {r 1}) : C.Holds G r := by
  obtain ⟨_, hat, hay⟩ := necessary_effect_of_b_outside_role_ancestry G hG r hr hv hba hby hty
  apply necessary_with_unconfounded_mediation G hG r hr hv hat _ hab
  apply disjoint_left.mpr
  intro i hi hy
  exact disjoint_left.mp hay ((reach_ana _).mp (reach_sub (sub_under_graph G (r 2))
    ((reach_ana _).mpr hi))) hy

private theorem reach_bar_of_reach_under {n : ℕ} (G : Graph (Fin n)) (a : Fin n)
    {i v : Fin n} (hv : v ≠ a) (h : Reach (under G {a}) i v) : Reach (bar G {a}) i v := by
  let H := under G {a}
  have ha : ¬ Reach H a v := by
    intro p
    rcases p.cases_head with e | ⟨j, hj, _⟩
    · exact hv e.symm
    · exact (mem_sdiff.mp hj).2 (mem_singleton_self _)
  have hsub : (bar H {a}).Sub (bar G {a}) := by
    intro j k hk
    by_cases he : j = a
    · simp [bar, he] at hk
    · have hh : k ∈ H j := by simpa [bar, he] using hk
      simpa [bar, he] using sub_under_graph G a j hh
  exact reach_sub hsub (reach_avoids_b_of_nonancestor H ha h)

private theorem dsep_condition_on_outgoing_cut {n : ℕ} (G : Graph (Fin n))
    (a b y : Fin n)
    (hay : Disjoint (ancestors G {a}) (ancestors (under G {a}) {y}))
    (hby : Disjoint (ancestors (under G {a}) {b}) (ancestors (under G {a}) {y})) :
    DSep G {y} {b} {a} := by
  let H := under G {a}
  apply dsep_of_parent_partition G y b {a} (fun i => Reach H i y) .refl
  · exact fun h => no_ancestor_across_disjoint hby .refl h
  · intro c hc p hp hpa
    have hpH : p ∈ H c := mem_sdiff.mpr ⟨hp, hpa⟩
    refine ⟨fun hy => hy.head hpH, fun hy => ?_⟩
    obtain ⟨d, hd, hcd⟩ := reachOfAncestorSet G hc
    rcases reach_under_or_via G a hcd with h | ⟨h, _⟩
    · simp only [mem_union, mem_singleton] at hd
      rcases hd with (rfl | rfl) | rfl
      · exact h
      · exact (no_ancestor_across_disjoint hby (h.head hpH) hy).elim
      · exact (no_ancestor_across_disjoint hay (hcd.head hp) hy).elim
    · exact (no_ancestor_across_disjoint hay (h.head hp) hy).elim

/-- If A lies on a directed treatment effect and can reach B, validity
    forbids a shared source for Y and B after cutting arrows out of A,
    provided the A-to-Y link has disjoint ancestry after that cut. -/
theorem necessary_no_b_y_fork_after_under_a {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∈ ancestors G {r 1})
    (hab : r 2 ∈ ancestors G {r 3})
    (hay : Disjoint (ancestors G {r 2}) (ancestors (under G {r 2}) {r 1})) :
    Disjoint (ancestors (under G {r 2}) {r 3}) (ancestors (under G {r 2}) {r 1}) := by
  apply disjoint_left.mpr
  intro q hqb hqy
  let H := under G {r 2}
  have hqb' := reachOfAncestor H hqb
  have hqy' := reachOfAncestor H hqy
  have hqa : ¬ Reach G q (r 2) := fun h => no_ancestor_across_disjoint hay h hqy'
  have hta := (treatment_effect_must_use_a G hG r hr hv hty).1
  have htb := hta.trans (reachOfAncestor G hab)
  have hsub := sub_under_graph G (r 2)
  by_cases haq : Reach G (r 2) q
  · exact necessary_no_reachable_fork G hG r hr hv q (hta.trans haq)
      (reach_sub hsub hqy') (reach_sub hsub hqb') hqa
  · have htq : ¬ Reach G (r 0) q := by
      intro h
      rcases reach_bar_or_through G (r 2) h with hp | ⟨_, hp⟩
      · have hy := reach_bar_of_reach_under G (r 2) (hr.ne (by decide)) hqy'
        exact necessary_no_directed_bypass G hG r hr hv ((reach_ana _).mp (hp.trans hy))
      · exact haq hp
    have hqt : q ≠ r 0 := by
      intro h
      subst q
      exact hqa hta
    exact collider_source_countermodel G hG r hr hv (r 0) q hta htb
      (reach_sub hsub hqy') (reach_sub hsub hqb') hqa htq hqt (Or.inl rfl)

/-- If T reaches Y and B cannot reach A or Y, validity implies the full
    criterion regardless of whether B is downstream of A. -/
theorem necessary_effect_without_b_reaching_a_or_y {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∈ ancestors G {r 1})
    (hba : r 3 ∉ ancestors G {r 2}) (hby : r 3 ∉ ancestors G {r 1}) : C.Holds G r := by
  by_cases hab : r 2 ∈ ancestors G {r 3}
  · obtain ⟨_, _, hay⟩ := necessary_effect_of_b_outside_role_ancestry G hG r hr hv hba hby hty
    have hby' := necessary_no_b_y_fork_after_under_a G hG r hr hv hty hab hay
    exact necessary_effect_with_outcome_separator G hG r hr hv hba hby hty
      (dsep_condition_on_outgoing_cut G _ _ _ hay hby')
  · exact necessary_effect_with_b_incomparable_to_a G hG r hr hv hty hab hba hby

/-- If there is a directed treatment effect, B is downstream of T, and
    B cannot reach A, validity forces the criterion. -/
theorem necessary_effect_when_b_downstream_of_t_but_not_upstream_of_a {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∈ ancestors G {r 3})
    (hba : r 3 ∉ ancestors G {r 2}) : C.Holds G r := by
  have hby : r 3 ∉ ancestors G {r 1} := by
    intro h
    rcases reach_bar_or_through G (r 2) (reachOfAncestor G h) with hp | ⟨hp, _⟩
    · exact necessary_no_b_bypass G hG r hr hv htb ((reach_ana _).mp hp)
    · exact hba ((reach_ana _).mp hp)
  exact necessary_effect_without_b_reaching_a_or_y G hG r hr hv hty hba hby

/-- Any directed treatment effect with B downstream of A forces the
    fourth disjunct when the formula is valid. -/
theorem necessary_effect_when_b_downstream_of_a {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∈ ancestors G {r 1})
    (hab : r 2 ∈ ancestors G {r 3}) :
    DSep G {r 1} {r 3} {r 2} ∧ DSep G {r 1} {r 0} {r 2} ∧
      DSep (under G {r 0}) {r 1} {r 0} ∅ := by
  obtain ⟨rank, hrank⟩ := hG
  have hG : Acyclic G := ⟨rank, hrank⟩
  have hab' := reachOfAncestor G hab
  have hba : r 3 ∉ ancestors G {r 2} := by
    intro h
    exact (not_lt_of_ge (ancestor_rank_le hrank (reachOfAncestor G h)))
      (ancestor_rank_lt hrank hab' (hr.ne (by decide)))
  have hta' := (treatment_effect_must_use_a G hG r hr hv hty).1
  have hby : r 3 ∉ ancestors G {r 1} :=
    necessary_no_ordered_mediation_through_b G hG r hr hv ((reach_ana _).mp hta') hab
  obtain ⟨hta, hat, hay⟩ := necessary_effect_of_b_outside_role_ancestry G hG r hr hv hba hby hty
  have hby' := necessary_no_b_y_fork_after_under_a G hG r hr hv hty hab hay
  exact ⟨dsep_condition_on_outgoing_cut G _ _ _ hay hby',
    dsep_outcome_from_ancestor_given_a G _ _ _ (reachOfAncestor G hta) hay,
    dsep_under_t_of_two_links G _ _ _ (reachOfAncestor G hta) hat hay⟩

/-- If T reaches A and B cannot reach A or Y, validity forces C
    whether or not T has a directed effect on Y. -/
theorem necessary_when_t_reaches_a_and_b_reaches_neither_a_nor_y {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hta : r 0 ∈ ancestors G {r 2}) (hba : r 3 ∉ ancestors G {r 2})
    (hby : r 3 ∉ ancestors G {r 1}) : C.Holds G r := by
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · exact necessary_effect_without_b_reaching_a_or_y G hG r hr hv hty hba hby
  · have hbt : r 3 ∉ ancestors G {r 0} := by
      intro h
      exact hba ((reach_ana _).mp ((reachOfAncestor G h).trans (reachOfAncestor G hta)))
    rcases necessary_no_effect_of_b_outside_role_ancestry G hG r hr hv hbt hba hby hty with
      hd | hd
    · exact (disjoint_left.mp hd hta ((reach_ana _).mp .refl)).elim
    · exact necessary_with_disjoint_a_y G hG r hr hv hty hd

/-- With a directed treatment effect, the two marginal separations for
    the mediation links suffice to force C under validity, with no
    additional ancestry restriction on B. -/
theorem necessary_effect_with_disjoint_mediation_ancestry {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1})
    (hat : Disjoint (ancestors (under G {r 0}) {r 2}) (ancestors (under G {r 0}) {r 0}))
    (hay : Disjoint (ancestors (under G {r 2}) {r 2}) (ancestors (under G {r 2}) {r 1})) :
    C.Holds G r := by
  by_cases hab : r 2 ∈ ancestors G {r 3}
  · have hs := necessary_effect_when_b_downstream_of_a G hG r hr hv hty hab
    simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
      under_empty, LawfulSingleton.insert_empty_eq]
    exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
  · exact necessary_with_unconfounded_mediation G hG r hr hv hat hay hab

private theorem dsep_given_cut_node {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (u v b : Fin n) (h : DSep (under G {b}) {u} {v} {b}) :
    DSep G {u} {v} {b} := by
  let H := under G {b}
  have heq (x y : Fin n) :
      DSepDir H {x} {y} {b} ↔ DSepDir G {x} {y} {b} := by
    let S : Finset (Fin n) := {x} ∪ {y} ∪ {b}
    have hB : b ∈ S := by simp [S]
    have hAnc : ancestors H S = ancestors G S := by
      ext k
      constructor
      · intro hk
        obtain ⟨j, hj, hkj⟩ := reachOfAncestorSet H hk
        exact ancestorOfReach G hj (reach_sub (sub_under_graph G b) hkj)
      · intro hk
        obtain ⟨j, hj, hkj⟩ := reachOfAncestorSet G hk
        rcases reach_under_or_via G b hkj with h | ⟨h, _⟩
        · exact ancestorOfReach H hj h
        · obtain ⟨rank, hrank⟩ := hG
          exact ancestorOfReach H hB (reach_after_removing_outgoing hrank (Or.inl rfl) h)
    let A := ancestors G S
    have hAdj (i j : Fin n) (hi : i ≠ b) (hj : j ≠ b) :
        moralAdj H A i j ↔ moralAdj G A i j := by
      simp [moralAdj, H, under, hi, hj]
    have hStep (R : Finset (Fin n)) (hR : b ∉ R) :
        addNeighbours H A {b} R = addNeighbours G A {b} R := by
      ext j
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and, mem_singleton]
      refine or_congr Iff.rfl (and_congr_right fun hj => ?_)
      exact exists_congr fun i => and_congr_right fun hi => hAdj i j (fun e => hR (e ▸ hi)) hj
    have hAvoid (k : ℕ) :
        b ∉ (addNeighbours G A {b})^[k] ({x} \ {b}) := by
      induction k with
      | zero => simp
      | succ k ih => simpa [Function.iterate_succ_apply', addNeighbours] using ih
    have hIter (k : ℕ) :
        (addNeighbours H A {b})^[k] ({x} \ {b}) =
        (addNeighbours G A {b})^[k] ({x} \ {b}) := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        exact hStep _ (hAvoid k)
    unfold DSepDir
    change Disjoint ((addNeighbours H (ancestors H S) {b})^[Fintype.card (Fin n)]
      ({x} \ {b})) ({y} \ {b}) ↔
      Disjoint ((addNeighbours G A {b})^[Fintype.card (Fin n)] ({x} \ {b})) ({y} \ {b})
    rw [hAnc, hIter]
  exact ⟨(heq u v).mp h.1, (heq v u).mp h.2⟩

private theorem no_effect_outcome_separator_given_b {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∉ ancestors G {r 1})
    (hta : ¬ Disjoint (ancestors (under G {r 3}) {r 2})
      (ancestors (under G {r 3}) {r 0})) : DSep G {r 1} {r 2} {r 3} := by
  let H := under G {r 3}
  have hsub := sub_under_graph G (r 3)
  obtain ⟨rank, hrank⟩ := hG
  have hH : Acyclic H := ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have hvH : ValidAll H (F.map r) (r 0) (r 1) := fun card => (hv card).anti hsub
  have hty' : r 0 ∉ ancestors H {r 1} :=
    fun h => hty ((reach_ana _).mp (reach_sub hsub (reachOfAncestor H h)))
  have hB {v : Fin n} (hn : r 3 ≠ v) : r 3 ∉ ancestors H {v} := by
    intro h
    rcases (reachOfAncestor H h).cases_head with he | ⟨i, hi, _⟩
    · exact hn he
    · exact (mem_sdiff.mp hi).2 (mem_singleton_self _)
  have hay : Disjoint (ancestors H {r 2}) (ancestors H {r 1}) :=
    (necessary_no_effect_of_b_outside_role_ancestry H hH r hr hvH
      (hB (hr.ne (by decide))) (hB (hr.ne (by decide))) (hB (hr.ne (by decide))) hty').resolve_left hta
  have hh := necessary_no_shared_collider_sources H hH r hr hvH
    (fun h => hty' ((reach_ana _).mp h)) hay
  have hs := separation_after_collider_source_obstruction H _ _ _ hay hh
  exact dsep_given_cut_node G ⟨rank, hrank⟩ _ _ _ hs

/-- With no directed treatment effect, shared ancestry between T and A
    after cutting arrows out of B forces the first disjunct under validity. -/
theorem necessary_no_effect_with_shared_t_a_ancestry {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∉ ancestors G {r 1})
    (hta : ¬ Disjoint (ancestors (under G {r 3}) {r 2})
      (ancestors (under G {r 3}) {r 0})) : C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  exact Or.inl ⟨hty, no_effect_outcome_separator_given_b G hG r hr hv hty hta⟩

/-- With no directed treatment effect, T reaching A and B not reaching A
    suffice for validity to force the first disjunct. -/
theorem necessary_no_effect_when_t_reaches_a {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hta : r 0 ∈ ancestors G {r 2}) (hba : r 3 ∉ ancestors G {r 2})
    (hty : r 0 ∉ ancestors G {r 1}) : C.Holds G r := by
  obtain ⟨rank, hrank⟩ := hG
  have ha : ¬ Reach G (r 3) (r 2) := fun h => hba ((reach_ana _).mp h)
  have ht := reach_after_removing_outgoing hrank (Or.inr ha) (reachOfAncestor G hta)
  exact necessary_no_effect_with_shared_t_a_ancestry G ⟨rank, hrank⟩ r hr hv hty
    (fun h => no_ancestor_across_disjoint h ht .refl)

private theorem binaryConfig_signal {n : ℕ} (G : Graph (Fin n))
    (X S : Finset (Fin n)) {i : Fin n} (hiX : i ∉ X) (hiS : i ∉ S) :
    binaryConfig (bar G X) S i =
      (if binarySignal G i (binaryConfig (bar G X) S) then 1 else 0) := by
  let w := binaryConfig (bar G X) S
  have hin : bar G X i = G i := by simp [bar, hiX]
  have hs : binarySignal G i w = true ↔ activated (bar G X) S i := by
    rw [binarySignal_spec, ← hin]
    constructor
    · rintro ⟨j, hj, hw⟩
      obtain ⟨s, hs, p⟩ := (binaryConfig_one _ _ _).mp hw
      exact ⟨s, hs, p.tail hj⟩
    · rintro ⟨s, hs, p⟩
      cases p with
      | refl => exact (hiS hs).elim
      | tail p hp => exact ⟨_, hp, (binaryConfig_one _ _ _).mpr ⟨s, hs, p⟩⟩
  change w i = _
  by_cases ha : activated (bar G X) S i
  · simp [(binaryConfig_one _ _ _).mpr ha, hs.mpr ha, w]
  · have hb := Bool.eq_false_iff.mpr (fun h => ha (hs.mp h))
    simp [(binaryConfig_zero _ _ _).mpr ha, hb, w]

private theorem binary_marg_mass {n : ℕ} {G : Graph (Fin n)} (M : Model G (fun _ => Fin 2))
    {x w : Fin n → Fin 2} {S : Finset (Fin n)} (hw : ∀ i ∈ S, w i = x i) :
    M.joint w ≤ marg M.joint S x := by
  unfold marg
  exact single_le_sum (fun z _ => prod_nonneg fun i _ => (M.pos i z (z i)).le) (by simpa using hw)

private theorem formula_lower_with_high_outcome {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2) (δ : ℝ)
    (hy : ∀ w : Fin n → Fin 2, w (r 1) = x (r 1) → w (r 2) = x (r 2) →
      δ ≤ cond M.joint {r 1} {r 2, r 3} w) :
    cond M.joint {r 2} {r 0} x * δ ≤ (F.map r).eval M.joint x := by
  let a := r 2
  let b := r 3
  let t := r 0
  let y := r 1
  have hab : a ≠ b := hr.ne (by decide)
  have htb : t ≠ b := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  let w (u : Fin 2) := Function.update x b u
  let P (z : Fin n → Fin 2) :=
    cond M.joint {a} {t} z * (cond M.joint {b} ∅ z * cond M.joint {y} {a, b} z)
  have hv : (F.map r).eval M.joint x = ∑ z ∈ off {a, b} x, P z := by
    simp only [F, Term.map, Term.eval, image_insert, image_singleton, image_empty,
      List.map, List.prod_cons, List.prod_nil, mul_one, off, P]
    rfl
  have hs : off {b} x ⊆ off {a, b} x := by
    intro z hz
    simp only [off, mem_filter, mem_univ, true_and] at hz ⊢
    exact fun i hi => hz i (fun hj => hi (mem_insert_of_mem hj))
  have hl := sum_le_sum_of_subset_of_nonneg (f := P) hs
    (fun z _ _ => mul_nonneg (cond_joint_nonneg M _ _ _)
      (mul_nonneg (cond_joint_nonneg M _ _ _) (cond_joint_nonneg M _ _ _)))
  have hsum : ∑ u : Fin 2, cond M.joint {b} ∅ (w u) = 1 := by
    have h := M.marg_doJoint_pos ∅ ∅ x
    rw [M.doJoint_empty] at h
    exact sum_cond_one _ (notMem_empty b) x h
  have hterm (u : Fin 2) : cond M.joint {a} {t} (w u) = cond M.joint {a} {t} x := by
    apply cond_congr
    intro i hi
    simp only [mem_union, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Function.update_of_ne hab _ _
    · exact Function.update_of_ne htb _ _
  rw [show ({b} : Finset (Fin n)) = insert b ∅ by simp,
    sum_off_insert (notMem_empty b), off_empty, sum_singleton] at hl
  rw [hv]
  refine le_trans ?_ hl
  calc
    _ = ∑ u : Fin 2, cond M.joint {a} {t} x * (cond M.joint {b} ∅ (w u) * δ) := by
      rw [← mul_sum, ← sum_mul, hsum, one_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro u _
      rw [← hterm u]
      unfold P
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left
          (hy (w u) (Function.update_of_ne hyb _ _) (Function.update_of_ne hab _ _))
          (cond_joint_nonneg M _ _ _))
        (cond_joint_nonneg M _ _ _)

set_option maxHeartbeats 2500000 in
/-- A shared cause of A and T in the outgoing-edge cut can be detected by
    transmitting A to Y on a path outside B in that cut. -/
private theorem shared_t_a_with_outcome_path_obstruction {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (s : Fin n) (hst : Reach (under G {r 0}) s (r 0))
    (hsa : Reach (under G {r 0}) s (r 2))
    (hay : Reach (bar (under G {r 0}) {r 3}) (r 2) (r 1)) : False := by
  classical
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  let H := under G {t}
  let J := bar H {b}
  let D (i : Fin n) := i ≠ a ∧ Reach J a i
  have hat : a ≠ t := hr.ne (by decide)
  have hab : a ≠ b := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyt : y ≠ t := hr.ne (by decide)
  have hnot_t {i : Fin n} (hne : t ≠ i) : ¬ Reach H t i := by
    intro p
    rcases p.cases_head with he | ⟨j, hj, _⟩
    · exact hne he
    · exact (mem_sdiff.mp hj).2 (mem_singleton_self _)
  have hst' : s ≠ t := fun e => hnot_t hat.symm (e ▸ hsa)
  have haD : ¬ D a := fun h => h.1 rfl
  have hbD : ¬ D b := fun h => hab (reach_to_root_eq (by simp [J, bar]) h.2)
  obtain ⟨rank, hrank⟩ := hG
  have hsub : H.Sub G := sub_under_graph G t
  have hH : Acyclic H := ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have hvH : ValidAll H (F.map r) t y := fun card => (hv card).anti hsub
  let ε : ℝ := 1 / (128 * ((n : ℝ) + 1))
  let η : ℝ := ε ^ n / (2 : ℝ) ^ n * ε / 16
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεhalf : ε ≤ 1 / 2 := by
    dsimp [ε]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsmall : (n : ℝ) * ε < 1 / 100 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  have hη : 0 < η := by dsimp [η]; positivity
  have hηε : η ≤ ε := by
    have hp : ε ^ n ≤ (2 : ℝ) ^ n := pow_le_pow_left₀ hε.le (by linarith) _
    have hq : ε ^ n / (2 : ℝ) ^ n ≤ 1 := (div_le_one (by positivity)).mpr hp
    dsimp [η]
    linarith [mul_le_mul_of_nonneg_right hq hε.le]
  have hscale : (2 : ℝ) ^ n * η ≤ (1 / 16) * ε ^ n := by
    have hcancel : (2 : ℝ) ^ n * (ε ^ n / (2 : ℝ) ^ n) = ε ^ n := by
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (by positivity : (2 : ℝ) ^ n ≠ 0)]
    dsimp [η]
    calc
      _ = ((2 : ℝ) ^ n * (ε ^ n / (2 : ℝ) ^ n)) * ε / 16 := by ring
      _ = ε ^ n * ε / 16 := by rw [hcancel]
      _ ≤ _ := by
        nlinarith only [mul_le_mul_of_nonneg_left (show ε ≤ 1 by linarith)
          (show 0 ≤ ε ^ n by positivity)]
  let noise (i : Fin n) : ℝ := if i = s then 1 / 2 else if D i then η else ε
  have hnoise (i : Fin n) : 0 < noise i := by
    by_cases hs : i = s <;> by_cases hd : D i <;> simp [noise, hs, hd, hη, hε]
  have hnoise1 (i : Fin n) : noise i < 1 := by
    have hε1 : ε < 1 := by linarith
    have hη1 : η < 1 := by linarith
    by_cases hs : i = s <;> by_cases hd : D i <;> norm_num [noise, hs, hd, hη1, hε1]
  have hsD : ¬ D s := by
    intro h
    have hp := ancestor_rank_lt hrank
      (reach_sub hsub (reach_sub (sub_bar_graph H b) h.2)) h.1.symm
    exact (not_lt_of_ge (ancestor_rank_le hrank (reach_sub hsub hsa))) hp
  let M := binaryCopyModel H noise hnoise hnoise1
  have hpos (z : Fin n → Fin 2) : 0 ≤ M.joint z :=
    prod_nonneg fun i _ => (M.pos i z (z i)).le
  have hprob (X S : Finset (Fin n)) (hXs : s ∉ X) (hS : S ⊆ insert s X) :
      99 / 200 < M.doJoint X (binaryConfig (bar H X) S) (binaryConfig (bar H X) S) := by
    let w := binaryConfig (bar H X) S
    let U := (univ : Finset (Fin n)) \ X
    have hsU : s ∈ U := by simp [U, hXs]
    have hgood (i : Fin n) (hi : i ∈ U.erase s) : 1 - ε ≤ M.cpt i w (w i) := by
      have his := ne_of_mem_erase hi
      have hiX := (mem_sdiff.mp (mem_of_mem_erase hi)).2
      have hsS : i ∉ S := fun h => (mem_insert.mp (hS h)).elim his hiX
      change 1 - ε ≤ pathWeight (noise i) (binarySignal H i w) (w i)
      rw [pathWeight_two, ite_eq_left (binaryConfig_signal H X S hiX hsS)]
      by_cases hd : D i <;> simp only [noise, his, ite_false, hd, ite_true] <;> linarith
    have hlow := prod_lower (U.erase s) (fun i => M.cpt i w (w i))
      hε.le (by linarith) hgood
    have hcard : ((U.erase s).card : ℝ) ≤ n := by
      exact_mod_cast (show (U.erase s).card ≤ n by simpa using card_le_univ (U.erase s))
    have hsC : M.cpt s w (w s) = 1 / 2 := by
      change pathWeight (noise s) (binarySignal H s w) (w s) = _
      rw [pathWeight_two, show noise s = 1 / 2 by simp [noise]]
      split_ifs <;> norm_num
    rw [Model.doJoint, ite_eq_left (fun _ _ => rfl), ← prod_erase_mul _ _ hsU, hsC]
    linarith [mul_le_mul_of_nonneg_right hcard hε.le]
  let x := binaryConfig H {s}
  let z := binaryConfig H ∅
  let w := Function.update x y 1
  have hxa : x a = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr hsa)
  have hxt : x t = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr hst)
  have hz (i : Fin n) : z i = 0 := (binaryConfig_zero _ _ _).mpr (by simp [activated])
  have hwa : w a = 1 := by simp [w, hya.symm, hxa]
  have hwt : w t = 1 := by simp [w, hyt.symm, hxt]
  have hwy : w y = 1 := by simp [w]
  have hmassx : 99 / 200 < M.joint x := by
    simpa only [bar_empty, M.doJoint_empty] using
      hprob ∅ {s} (by simp) (by simp)
  have hmassz : 99 / 200 < M.joint z := by
    simpa only [bar_empty, M.doJoint_empty] using
      hprob ∅ ∅ (by simp) (by simp)
  have hsum : ∑ v, M.joint v = 1 := by rw [← M.doJoint_empty w, M.sum_doJoint hH]
  have hAt : 9 / 10 < cond M.joint {a} {t} w := by
    have hden := margin_complement_bound M.joint hpos hsum t w z (by rw [hz, hwt]; decide)
    have hnum := binary_marg_mass M (S := {a} ∪ {t}) (x := w) (w := x)
      (by simp [hxa, hwa, hxt, hwt])
    have hp := M.marg_doJoint_pos ∅ {t} w
    rw [M.doJoint_empty] at hp
    apply (lt_div_iff₀ hp).mpr
    linarith
  have herr (v : Fin n → Fin 2) (hva : v a = 1) (hvy : v y ≠ 1) : M.joint v ≤ η := by
    suffices he : ∃ i, D i ∧ v i ≠ (if binarySignal H i v then 1 else 0) by
      obtain ⟨i, hd, he⟩ := he
      have his : i ≠ s := fun e => hsD (e ▸ hd)
      simpa [M, noise, his, hd] using joint_binaryCopy_le_of_error hnoise hnoise1 v i he
    by_contra! he
    have hp {i : Fin n} (hi : Reach J a i) : v i = 1 := by
      induction hi with
      | refl => exact hva
      | @tail j i haj hji ih =>
        have hji' : j ∈ G i := hsub i (sub_bar_graph H b i hji)
        have hia : i ≠ a := by
          intro e
          have h₁ := ancestor_rank_le hrank (reach_sub hsub (reach_sub (sub_bar_graph H b) haj))
          have h₂ := hrank i j hji'
          rw [e] at h₂
          omega
        have hiD : D i := ⟨hia, haj.tail hji⟩
        have hb := (binarySignal_spec H i v).mpr ⟨j, sub_bar_graph H b i hji, ih⟩
        simpa [hb] using he i hiD
    exact hvy (hp hay)
  have hout (v : Fin n → Fin 2) (hvy : v y = w y) (hva : v a = w a) :
      15 / 16 ≤ cond M.joint {y} {a, b} v := by
    let X : Finset (Fin n) := {a, b}
    let S : Finset (Fin n) := X.filter (fun i => v i = 1)
    let u := binaryConfig (bar H X) S
    have hu (i : Fin n) (hi : i ∈ X) : u i = v i := by
      have hroot : bar H X i = ∅ := by simp [bar, hi]
      have hact : activated (bar H X) S i ↔ v i = 1 := by
        constructor
        · rintro ⟨j, hj, hji⟩
          rw [reach_to_root_eq hroot hji] at hj
          exact (mem_filter.mp hj).2
        · exact fun he => ⟨i, mem_filter.mpr ⟨hi, he⟩, .refl⟩
      by_cases he : v i = 1
      · exact ((binaryConfig_one _ _ _).mpr (hact.mpr he)).trans he.symm
      · have hzero : v i = 0 := by
          rcases Fin.eq_zero_or_eq_succ (v i) with h | ⟨j, hj⟩
          · exact h
          · have hj' : j = 0 := Subsingleton.elim _ _
            exact (he (by simpa [hj'] using hj)).elim
        exact ((binaryConfig_zero _ _ _).mpr (fun h => he (hact.mp h))).trans hzero.symm
    have hfloor (i : Fin n) : ε ≤ M.cpt i u (u i) := by
      change ε ≤ pathWeight (noise i) (binarySignal H i u) (u i)
      rw [pathWeight_two]
      by_cases his : i = s
      · simp only [noise, his, ite_true]
        split_ifs <;> linarith
      by_cases hiD : D i
      · have hiX : i ∉ X := by
          simp only [X, mem_insert, mem_singleton, not_or]
          exact ⟨hiD.1, fun h => hbD (h ▸ hiD)⟩
        have hmatch := binaryConfig_signal H X S hiX
          (fun h => hiX (mem_filter.mp h).1)
        rw [ite_eq_left hmatch]
        simp only [noise, his, ite_false, hiD, ite_true]
        linarith
      · simp only [noise, his, ite_false, hiD]
        split_ifs <;> linarith
    have hden := marg_binaryCopy_lower hnoise hnoise1 ε hε.le X v u hu hfloor
    let W := univ.filter (fun p : Fin n → Fin 2 => ∀ i ∈ X, p i = v i)
    let V := univ.filter (fun p : Fin n → Fin 2 => ∀ i ∈ {y} ∪ X, p i = v i)
    have hsubVW : V ⊆ W := fun p hp => mem_filter.mpr ⟨mem_univ _,
      fun i hi => (mem_filter.mp hp).2 i (mem_union_right _ hi)⟩
    have he (p : Fin n → Fin 2) (hp : p ∈ W \ V) : M.joint p ≤ η := by
      have hw := (mem_filter.mp (mem_sdiff.mp hp).1).2
      apply herr p ((hw a (by simp [X])).trans (hva.trans hwa))
      intro hpY
      apply (mem_sdiff.mp hp).2
      apply mem_filter.mpr
      refine ⟨mem_univ _, fun i hi => ?_⟩
      rcases mem_union.mp hi with hi | hi
      · obtain rfl := mem_singleton.mp hi
        exact hpY.trans (hvy.trans hwy).symm
      · exact hw i hi
    have hbnd : ∑ p ∈ W \ V, M.joint p ≤ (1 / 16) * marg M.joint X v := calc
      _ ≤ ∑ _p ∈ W \ V, η := sum_le_sum he
      _ ≤ (2 : ℝ) ^ n * η := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (binary_config_count_bound _) hη.le
      _ ≤ _ := hscale.trans (mul_le_mul_of_nonneg_left hden (by norm_num))
    have hsplit : (∑ p ∈ W \ V, M.joint p) + marg M.joint ({y} ∪ X) v =
        marg M.joint X v := by
      simpa only [marg, W, V] using sum_sdiff (f := M.joint) hsubVW
    change 15 / 16 ≤ cond M.joint {y} X v
    unfold cond
    apply (le_div_iff₀ (lt_of_lt_of_le (by positivity) hden)).mpr
    linarith
  let d := binaryConfig (bar H {t}) {t}
  have hdt : d t = w t := ((binaryConfig_one _ _ _).mpr (activated_one.mpr .refl)).trans hwt.symm
  have hdy : d y ≠ w y := by
    rw [hwy]
    intro hd
    exact hnot_t hyt.symm (reach_sub (sub_bar_graph H t)
      (activated_one.mp ((binaryConfig_one _ _ _).mp hd)))
  have hmassd : 99 / 200 < M.doJoint {t} w d := by
    rw [doJoint_same_on_t M t hdt]
    exact hprob {t} {t} (by simpa using hst') (by simp)
  have heff := effect_le_of_outside_mass M hH t y w d hdy
  have hlower := formula_lower_with_high_outcome (r := r) hr M w (15 / 16) hout
  have hprod := mul_lt_mul_of_pos_right hAt (by norm_num : (0 : ℝ) < 15 / 16)
  linarith only [hvH (fun _ => 2) M w, hmassd, heff, hlower, hprod]

/-- Every valid binding with a directed treatment effect has an unconfounded
    treatment-to-mediator link, even if B is an ancestor of A. -/
theorem necessary_effect_treatment_mediator_separation {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) :
    Disjoint (ancestors (under G {r 0}) {r 2}) (ancestors (under G {r 0}) {r 0}) := by
  obtain ⟨hta, hay⟩ := treatment_effect_must_use_a G hG r hr hv hty
  have hpath : Reach (bar G {r 3}) (r 2) (r 1) := by
    rcases reach_bar_or_through G (r 3) hay with hp | ⟨hab, hby⟩
    · exact hp
    · exact (necessary_no_ordered_mediation_through_b G hG r hr hv
        ((reach_ana _).mp hta) ((reach_ana _).mp hab) ((reach_ana _).mp hby)).elim
  obtain ⟨rank, hrank⟩ := hG
  have htr : rank (r 0) < rank (r 2) := ancestor_rank_lt hrank hta (hr.ne (by decide))
  have walk {i : Fin n} (hp : Reach (bar G {r 3}) i (r 1)) (hi : rank (r 2) ≤ rank i) :
      Reach (bar (under G {r 0}) {r 3}) i (r 1) := by
    induction hp using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head u v huv _ ih =>
      have hn : v ≠ r 3 := by
        intro e
        simp [bar, e] at huv
      have huv' : u ∈ G v := sub_bar_graph G _ _ huv
      have hne : u ≠ r 0 := by
        intro e
        rw [e] at hi
        omega
      exact (ih (hi.trans (hrank v u huv').le)).head
        (by simpa [bar, hn, under, hne] using huv')
  apply disjoint_left.mpr
  intro s hsa hst
  exact shared_t_a_with_outcome_path_obstruction G ⟨rank, hrank⟩ r hr hv s
    (reachOfAncestor _ hst) (reachOfAncestor _ hsa) (walk hpath le_rfl)

/-- With a directed treatment effect, disjoint ancestry of the two ends
    of the A-to-Y link after cutting A's outgoing edges suffices for C. -/
theorem necessary_effect_with_disjoint_outcome_ancestry {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1})
    (hay : Disjoint (ancestors (under G {r 2}) {r 2})
      (ancestors (under G {r 2}) {r 1})) : C.Holds G r :=
  necessary_effect_with_disjoint_mediation_ancestry G hG r hr hv hty
    (necessary_effect_treatment_mediator_separation G hG r hr hv hty) hay

private theorem reach_without_b_of_source_nonancestor {n : ℕ} (G : Graph (Fin n))
    {b i v : Fin n} (hi : ¬ Reach G i b) (h : Reach G i v) :
    Reach (under (bar G {b}) {b}) i v := by
  rcases reach_bar_or_through G b h with h | ⟨hb, _⟩
  · exact reach_after_removing_root (by simp [bar]) (fun e => hi (e ▸ .refl)) h
  · exact (hi hb).elim

/-- B may reach Y when it has disjoint ancestry from A. In that case
    validity still implies C whenever T reaches Y. -/
theorem necessary_effect_with_disjoint_a_b_ancestry {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1})
    (hab : Disjoint (ancestors G {r 2}) (ancestors G {r 3})) : C.Holds G r := by
  let a := r 2
  let b := r 3
  let y := r 1
  let H := under (bar G {b}) {b}
  let J := under G {a}
  obtain ⟨hH, hvH, hb, hbd⟩ := bar_isolates_b_for_validity G r hG hv
  have hba : ¬ Reach G b a := fun p => no_ancestor_across_disjoint hab p .refl
  have hta := (treatment_effect_must_use_a G hG r hr hv hty).1
  have htaH : r 0 ∈ ancestors H {a} :=
    (reach_ana H).mp (reach_without_isolated_b G hba hta)
  have hsep := cut_a_obstruction H hH r hr hvH hb hbd htaH
  change Disjoint (ancestors (under H {a}) {a}) (ancestors (under H {a}) {y}) at hsep
  have hcomm : under H {a} = under (bar J {b}) {b} := by
    dsimp [H, J]
    rw [under_singletons_commute, under_bar_commute]
  rw [hcomm] at hsep
  apply necessary_effect_with_disjoint_outcome_ancestry G hG r hr hv hty
  apply disjoint_left.mpr
  intro i hia hiy
  have hiA : Reach J i a := reachOfAncestor J hia
  have hiY : Reach J i y := reachOfAncestor J hiy
  have hiB : ¬ Reach J i b := fun h => no_ancestor_across_disjoint hab
    (reach_sub (sub_under_graph G a) hiA) (reach_sub (sub_under_graph G a) h)
  exact no_ancestor_across_disjoint hsep
    (reach_without_b_of_source_nonancestor J hiB hiA)
    (reach_without_b_of_source_nonancestor J hiB hiY)

/-- In the absence of a directed treatment effect, a directed path from
    A to Y avoiding B forces unconditional separation of T and A. -/
theorem necessary_no_effect_treatment_mediator_separation {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∉ ancestors G {r 1})
    (hay : r 2 ∈ ancestors (bar G {r 3}) {r 1}) :
    Disjoint (ancestors G {r 2}) (ancestors G {r 0}) := by
  obtain ⟨rank, hrank⟩ := hG
  have pAY := reachOfAncestor _ hay
  have hta : ¬ Reach G (r 0) (r 2) := fun p => hty ((reach_ana _).mp
    (p.trans (reach_sub (sub_bar_graph G _) pAY)))
  have pAY' : Reach (under (bar G {r 3}) {r 0}) (r 2) (r 1) := by
    apply reach_after_removing_outgoing
      (fun i j hj => hrank i j (sub_bar_graph G _ i hj)) (Or.inr _) pAY
    exact fun p => hty ((reach_ana _).mp (reach_sub (sub_bar_graph G _) p))
  apply disjoint_left.mpr
  intro s hsa hst
  have hpA := reach_after_removing_outgoing hrank (Or.inr hta) (reachOfAncestor G hsa)
  have hpT := reach_after_removing_outgoing hrank
    (Or.inl rfl) (reachOfAncestor G hst)
  rw [under_bar_commute] at pAY'
  exact shared_t_a_with_outcome_path_obstruction G ⟨rank, hrank⟩ r hr hv s hpT hpA pAY'

/-- A directed A-to-Y path and disjoint A and B ancestry suffice to force C,
    with or without a directed treatment effect. -/
theorem necessary_with_directed_a_y_and_disjoint_a_b {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hay : r 2 ∈ ancestors G {r 1})
    (hab : Disjoint (ancestors G {r 2}) (ancestors G {r 3})) : C.Holds G r := by
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · exact necessary_effect_with_disjoint_a_b_ancestry G hG r hr hv hty hab
  · have haB : ¬ Reach G (r 2) (r 3) := fun h => no_ancestor_across_disjoint hab .refl h
    have pAY : Reach (bar G {r 3}) (r 2) (r 1) := by
      rcases reach_bar_or_through G (r 3) (reachOfAncestor G hay) with h | ⟨h, _⟩
      · exact h
      · exact (haB h).elim
    have hat := necessary_no_effect_treatment_mediator_separation G hG r hr hv hty
      ((reach_ana _).mp pAY)
    simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
      under_empty, LawfulSingleton.insert_empty_eq]
    exact Or.inr (Or.inr (Or.inl ⟨hty, dsep_of_disjoint_ancestors G _ _ hat,
      dsep_of_disjoint_ancestors G _ _ hab⟩))

/-- A directed T-to-A path avoiding B forces the mediator back-door
    separation by B whenever the formula is valid. -/
theorem necessary_outcome_separator_with_t_a_path_avoiding_b {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hta : r 0 ∈ ancestors (bar G {r 3}) {r 2}) :
    DSep (under G {r 2}) {r 1} {r 2} {r 3} := by
  let a := r 2
  let b := r 3
  let H := under G {a}
  obtain ⟨rank, hrank⟩ := hG
  have hG : Acyclic G := ⟨rank, hrank⟩
  have hsub := sub_under_graph G a
  have hH : Acyclic H := ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have hvH : ValidAll H (F.map r) (r 0) (r 1) := fun card => (hv card).anti hsub
  have hty := treatment_cannot_reach_outcome_after_under_a G hG r hr hv
  have hba := sub_bar_graph G b
  have pTA : Reach (under (bar G {b}) {a}) (r 0) a :=
    reach_after_removing_outgoing (fun i j hp => hrank i j (hba i hp))
      (Or.inl rfl) (reachOfAncestor _ hta)
  rw [under_bar_commute] at pTA
  have hpres : Reach (under (bar H {b}) {b}) (r 0) a :=
    reach_after_removing_root (by simp [bar]) (hr.ne (by decide)) pTA
  have pTA' : Reach (under H {b}) (r 0) a := by
    apply reach_sub _ hpres
    exact fun i j hj => mem_sdiff.mpr
      ⟨sub_bar_graph H b i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  exact no_effect_outcome_separator_given_b H hH r hr hvH
    (fun p => hty (reachOfAncestor H p))
    (fun h => no_ancestor_across_disjoint h pTA' .refl)

/-- When the treatment effect has a path to A avoiding B, validity and
    the mediator separation given T imply the full criterion. -/
theorem necessary_effect_with_mediator_separator_given_t {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1})
    (hta : r 0 ∈ ancestors (bar G {r 3}) {r 2})
    (hay : DSep (under (bar G {r 0}) {r 2}) {r 1} {r 2} {r 0}) : C.Holds G r := by
  by_cases hab : r 2 ∈ ancestors G {r 3}
  · have hs := necessary_effect_when_b_downstream_of_a G hG r hr hv hty hab
    simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
      under_empty, LawfulSingleton.insert_empty_eq]
    exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
  · have hat := necessary_effect_treatment_mediator_separation G hG r hr hv hty
    have hs := necessary_outcome_separator_with_t_a_path_avoiding_b G hG r hr hv hta
    simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
      under_empty, LawfulSingleton.insert_empty_eq]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨dsep_of_disjoint_ancestors _ _ _ hat, hay,
        necessary_mediation_separation G hG r hr hv, hab, hs⟩))))

/-- With a directed treatment effect, validity implies C if A and Y
    have disjoint ancestry after cutting into T and out of A. This
    reduction includes the case in which every T-to-A path uses B. -/
theorem necessary_effect_with_outcome_ancestry_after_bar_t {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1})
    (hay : Disjoint (ancestors (under (bar G {r 0}) {r 2}) {r 2})
      (ancestors (under (bar G {r 0}) {r 2}) {r 1})) : C.Holds G r := by
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  let H := under G {a}
  let J := under H {b}
  let K := under (bar G {t}) {a}
  have htK : K t = ∅ := by simp [K, bar, under]
  have hmar := dsep_of_disjoint_ancestors K a y hay
  have hcond : DSep K {y} {a} {t} :=
    ⟨dsepDir_condition_root K _ _ _ htK hmar.2,
      dsepDir_condition_root K _ _ _ htK hmar.1⟩
  by_cases hta : t ∈ ancestors (bar G {b}) {a}
  · exact necessary_effect_with_mediator_separator_given_t G hG r hr hv hty hta hcond
  · have hsubH : H.Sub G := sub_under_graph G a
    have hsubJ : J.Sub H := sub_under_graph H b
    have htAY : ¬ Reach H t y := treatment_cannot_reach_outcome_after_under_a G hG r hr hv
    have htBY : ¬ Reach J t y := fun h => htAY (reach_sub hsubJ h)
    have htBA : ¬ Reach J t a := by
      intro h
      exact hta ((reach_ana _).mp (reach_bar_of_reach_under G b (hr.ne (by decide))
        (reach_sub (fun i j hj => mem_sdiff.mpr
          ⟨hsubH i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩) h)))
    have hsubKt : (bar J {t}).Sub K := by
      have he : K = bar H {t} := under_bar_commute G a t
      rw [he]
      intro i j hj
      by_cases hi : i = t
      · simp [bar, hi] at hj
      · have hp : j ∈ J i := by simpa [bar, hi] using hj
        simpa [bar, hi] using hsubJ i hp
    have hdis : Disjoint (ancestors J {a}) (ancestors J {y}) := by
      apply disjoint_left.mpr
      intro p hpA hpY
      exact no_ancestor_across_disjoint hay
        (reach_sub hsubKt (reach_avoids_b_of_nonancestor J htBA (reachOfAncestor J hpA)))
        (reach_sub hsubKt (reach_avoids_b_of_nonancestor J htBY (reachOfAncestor J hpY)))
    obtain ⟨rank, hrank⟩ := hG
    have hG : Acyclic G := ⟨rank, hrank⟩
    have hH : Acyclic H := ⟨rank, fun i j hj => hrank i j (hsubH i hj)⟩
    have hJ : Acyclic J := ⟨rank, fun i j hj => hrank i j (hsubH i (hsubJ i hj))⟩
    have hvJ : ValidAll J (F.map r) t y := fun card =>
      (hv card).anti (fun i j hj => hsubH i (hsubJ i hj))
    have hsJ := separation_after_collider_source_obstruction J a b y hdis
      (necessary_no_shared_collider_sources J hJ r hr hvJ htBY hdis)
    have hs : DSep H {y} {a} {b} := dsep_given_cut_node H hH _ _ _ hsJ
    have hab : a ∉ ancestors G {b} := by
      intro hab
      have h := (treatment_effect_must_use_a G hG r hr hv hty).1
      have h' : ¬ Reach G b a := by
        intro p
        exact (not_lt_of_ge (ancestor_rank_le hrank p))
          (ancestor_rank_lt hrank (reachOfAncestor G hab) (hr.ne (by decide)))
      exact hta ((reach_ana _).mp (reach_avoids_b_of_nonancestor G h' h))
    have hat := necessary_effect_treatment_mediator_separation G hG r hr hv hty
    simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
      under_empty, LawfulSingleton.insert_empty_eq]
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨dsep_of_disjoint_ancestors _ _ _ hat, hcond,
        necessary_mediation_separation G hG r hr hv, hab, hs⟩))))

/-- If A reaches Y and the outgoing-edge cut at A separates Y's
    ancestry from both A's and B's, validity implies the criterion. -/
theorem necessary_with_a_y_path_and_separated_outcome_after_under_a {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hay : r 2 ∈ ancestors G {r 1})
    (ha : Disjoint (ancestors G {r 2}) (ancestors (under G {r 2}) {r 1}))
    (hb : Disjoint (ancestors (under G {r 2}) {r 3})
      (ancestors (under G {r 2}) {r 1})) : C.Holds G r := by
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · apply necessary_effect_with_disjoint_outcome_ancestry G hG r hr hv hty
    apply disjoint_left.mpr
    intro i hi hy
    exact no_ancestor_across_disjoint ha
      (reach_sub (sub_under_graph G _) (reachOfAncestor _ hi)) (reachOfAncestor _ hy)
  · obtain ⟨rank, hrank⟩ := hG
    have hG : Acyclic G := ⟨rank, hrank⟩
    have hyA : r 2 ∈ ancestors (bar G {r 3}) {r 1} := by
      rcases reach_bar_or_through G (r 3) (reachOfAncestor G hay) with h | ⟨hab, hby⟩
      · exact (reach_ana _).mp h
      · have walk {i : Fin n} (p : Reach G i (r 1)) (hi : rank (r 2) < rank i) :
            Reach (under G {r 2}) i (r 1) := by
          induction p using Relation.ReflTransGen.head_induction_on with
          | refl => exact .refl
          | @head u v huv _ ih =>
            have hne : u ≠ r 2 := fun e => (lt_irrefl _) (e ▸ hi)
            exact (ih (hi.trans (hrank v u huv))).head
              (mem_sdiff.mpr ⟨huv, fun he => hne (mem_singleton.mp he)⟩)
        exact (no_ancestor_across_disjoint hb .refl
          (walk hby (ancestor_rank_lt hrank hab (hr.ne (by decide))))).elim
    have hat := necessary_no_effect_treatment_mediator_separation G hG r hr hv hty hyA
    have hsep := dsep_condition_on_outgoing_cut G _ _ _ ha hb
    simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
      under_empty, LawfulSingleton.insert_empty_eq]
    exact Or.inr (Or.inl ⟨hty, dsep_of_disjoint_ancestors G _ _ hat, hsep⟩)

/-- An arbitrary DAG with a valid formula and a failed criterion must have
    one of these two configurations of directed ancestry. -/
theorem necessary_remaining_ancestry_conditions {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hc : ¬ C.Holds G r) :
    (r 0 ∈ ancestors G {r 1} ∧
      ¬ Disjoint (ancestors (under (bar G {r 0}) {r 2}) {r 2})
        (ancestors (under (bar G {r 0}) {r 2}) {r 1}) ∧
      ¬ Disjoint (ancestors G {r 2}) (ancestors G {r 3}) ∧
      (r 3 ∈ ancestors G {r 2} ∨ r 3 ∈ ancestors G {r 1}) ∧
      r 2 ∉ ancestors G {r 3})
    ∨ (r 0 ∉ ancestors G {r 1} ∧
      ¬ Disjoint (ancestors G {r 2}) (ancestors G {r 1}) ∧
      Disjoint (ancestors (under G {r 3}) {r 2}) (ancestors (under G {r 3}) {r 0}) ∧
      (r 2 ∈ ancestors G {r 1} → ¬ Disjoint (ancestors G {r 2}) (ancestors G {r 3}))) := by
  classical
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · left
    refine ⟨hty, fun h => hc (necessary_effect_with_outcome_ancestry_after_bar_t G hG r hr hv hty h),
      fun h => hc (necessary_effect_with_disjoint_a_b_ancestry G hG r hr hv hty h), ?_, ?_⟩
    · by_contra h
      push Not at h
      exact hc (necessary_effect_without_b_reaching_a_or_y G hG r hr hv hty h.1 h.2)
    · intro hab
      have hs := necessary_effect_when_b_downstream_of_a G hG r hr hv hty hab
      apply hc
      simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
        under_empty, LawfulSingleton.insert_empty_eq]
      exact Or.inr (Or.inr (Or.inr (Or.inl hs)))
  · right
    exact ⟨hty, fun h => hc (necessary_with_disjoint_a_y G hG r hr hv hty h),
      by_contradiction fun h => hc (necessary_no_effect_with_shared_t_a_ancestry G hG r hr hv hty h),
      fun h₁ h₂ => hc (necessary_with_directed_a_y_and_disjoint_a_b G hG r hr hv h₁ h₂)⟩

/-- Conditioning on A separates Y and B if the ancestry of B after
    cutting out of A is disjoint from the ancestry of A and Y. -/
private theorem dsep_of_disjoint_b_ancestry_after_under_a {n : ℕ}
    (G : Graph (Fin n)) (a b y : Fin n)
    (ha : Disjoint (ancestors (under G {a}) {b}) (ancestors G {a}))
    (hy : Disjoint (ancestors (under G {a}) {b}) (ancestors G {y})) :
    DSep G {y} {b} {a} := by
  let H := under G {a}
  apply DSep.symm
  apply dsep_of_parent_partition G b y {a} (fun i => Reach H i b) .refl
  · exact fun p => no_ancestor_across_disjoint hy p .refl
  · intro c hc p hp hpa
    have ep : p ∈ H c := mem_sdiff.mpr ⟨hp, hpa⟩
    refine ⟨fun h => h.head ep, fun hpB => ?_⟩
    obtain ⟨w, hw, hcw⟩ := reachOfAncestorSet G hc
    simp only [mem_union, mem_singleton] at hw
    rcases hw with (rfl | rfl) | rfl
    · rcases reach_under_or_via G a hcw with h | ⟨h, _⟩
      · exact h
      · exact (no_ancestor_across_disjoint ha hpB (h.head hp)).elim
    · exact (no_ancestor_across_disjoint hy hpB (hcw.head hp)).elim
    · exact (no_ancestor_across_disjoint ha hpB (hcw.head hp)).elim

/-- A directed path from A to Y gives the full criterion when B's
    ancestors outside the arrows from A are separate from A and Y. -/
theorem necessary_with_a_y_path_and_separate_b_ancestry {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hay : r 2 ∈ ancestors G {r 1})
    (ha : Disjoint (ancestors (under G {r 2}) {r 3}) (ancestors G {r 2}))
    (hy : Disjoint (ancestors (under G {r 2}) {r 3}) (ancestors G {r 1})) :
    C.Holds G r := by
  have hbA : r 3 ∉ ancestors G {r 2} :=
    fun h => no_ancestor_across_disjoint ha .refl (reachOfAncestor G h)
  have hbY : r 3 ∉ ancestors G {r 1} :=
    fun h => no_ancestor_across_disjoint hy .refl (reachOfAncestor G h)
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · exact necessary_effect_without_b_reaching_a_or_y G hG r hr hv hty hbA hbY
  · have pAY : Reach (bar G {r 3}) (r 2) (r 1) :=
      reach_avoids_b_of_nonancestor G (fun h => hbY ((reach_ana _).mp h)) (reachOfAncestor G hay)
    have hat := necessary_no_effect_treatment_mediator_separation G hG r hr hv hty
      ((reach_ana _).mp pAY)
    have hsep := dsep_of_disjoint_b_ancestry_after_under_a G _ _ _ ha hy
    simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
      under_empty, LawfulSingleton.insert_empty_eq]
    exact Or.inr (Or.inl ⟨hty, dsep_of_disjoint_ancestors G _ _ hat, hsep⟩)

private theorem reach_from_outgoing_cut {n : ℕ} (G : Graph (Fin n)) (s v : Fin n)
    (h : Reach (under G {s}) s v) : s = v := by
  rcases h.cases_head with he | ⟨i, hi, _⟩
  · exact he
  · exact ((mem_sdiff.mp hi).2 (mem_singleton_self _)).elim

private theorem reach_drop_incoming_of_acyclic {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hrank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (h : Reach G s v) : Reach (bar G {s}) s v := by
  induction h with
  | refl => exact .refl
  | @tail i j hsi hij ih =>
    have hj : j ≠ s := by
      intro he
      have h₁ := ancestor_rank_le hrank hsi
      have h₂ := hrank j i hij
      exact (not_lt_of_ge h₁) (he ▸ h₂)
    exact ih.tail (by simpa [bar, hj] using hij)

private theorem binary_config_at_root {n : ℕ} {G : Graph (Fin n)}
    {i : Fin n} {S : Finset (Fin n)} (hi : G i = ∅) :
    binaryConfig G S i = 1 ↔ i ∈ S := by
  rw [binaryConfig_one]
  constructor
  · rintro ⟨s, hs, h⟩
    exact (reach_to_root_eq hi h) ▸ hs
  · intro h
    exact ⟨i, h, .refl⟩

private theorem binary_config_at_root_zero {n : ℕ} {G : Graph (Fin n)}
    {i : Fin n} {S : Finset (Fin n)} (hi : G i = ∅) :
    binaryConfig G S i = 0 ↔ i ∉ S := by
  rw [← binary_config_at_root hi]
  generalize binaryConfig G S i = j
  exact (show ∀ j : Fin 2, j = 0 ↔ j ≠ 1 by decide) j

private theorem binary_mass_with_fair_sources {n : ℕ} {G : Graph (Fin n)}
    (M : Model G (fun _ => Fin 2)) (D X : Finset (Fin n)) (x w : Fin n → Fin 2)
    (hw : ∀ i ∈ X, w i = x i)
    (hfair : ∀ i ∈ D, M.cpt i w (w i) = 1 / 2)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hgood : ∀ i ∉ D, 1 - ε ≤ M.cpt i w (w i)) :
    (1 / 2 : ℝ) ^ (D \ X).card * (1 - (n : ℝ) * ε) ≤ M.doJoint X x w := by
  classical
  let U := (univ : Finset (Fin n)) \ X
  let V := D \ X
  have hsub : V ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩
  have hprod : (1 / 2 : ℝ) ^ V.card = ∏ i ∈ V, M.cpt i w (w i) := by
    rw [← prod_const]
    exact prod_congr rfl (fun i hi => (hfair i (mem_sdiff.mp hi).1).symm)
  have hcard : ((U \ V).card : ℝ) ≤ n := by
    exact_mod_cast (show (U \ V).card ≤ n by simpa using card_le_univ (U \ V))
  have hh := prod_lower (U \ V) (fun i => M.cpt i w (w i)) hε hε'
      (fun i hi => hgood i (fun hd => (mem_sdiff.mp hi).2
        (mem_sdiff.mpr ⟨hd, (mem_sdiff.mp (mem_sdiff.mp hi).1).2⟩)))
  have hh' : 1 - (n : ℝ) * ε ≤ ∏ i ∈ U \ V, M.cpt i w (w i) := by
    linarith only [hh, mul_le_mul_of_nonneg_right hcard hε]
  rw [Model.doJoint, ite_eq_left hw]
  change (1 / 2 : ℝ) ^ V.card * _ ≤ ∏ i ∈ U, M.cpt i w (w i)
  rw [← prod_sdiff hsub, ← hprod, mul_comm _ ((1 / 2 : ℝ) ^ V.card)]
  exact mul_le_mul_of_nonneg_left hh' (by positivity)

private theorem binary_cond_ge_joint_of_agree {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (M : Model G (fun _ => Fin 2)) (S X : Finset (Fin n))
    {x w : Fin n → Fin 2} (hw : ∀ i ∈ S ∪ X, w i = x i) :
    M.joint w ≤ cond M.joint S X x := by
  have hnorm := M.sum_doJoint hG ∅ x
  rw [M.doJoint_empty] at hnorm
  have hden : marg M.joint X x ≤ 1 := by
    unfold marg
    rw [← hnorm]
    apply sum_le_sum_of_subset_of_nonneg
    · intro z _
      exact mem_univ z
    · exact fun z _ _ => prod_nonneg fun i _ => (M.pos i z (z i)).le
  have hpos := M.marg_doJoint_pos ∅ X x
  rw [M.doJoint_empty] at hpos
  unfold cond
  apply (le_div_iff₀ hpos).mpr
  exact (mul_le_of_le_one_right (prod_nonneg fun i _ => (M.pos i w (w i)).le) hden).trans
    (binary_marg_mass M hw)

set_option maxHeartbeats 2500000 in
/-- With independent binary sources at T and q, both can activate A. Reversing
    A's outgoing signal distinguishes intervening on T from the formula. -/
private theorem inverted_mediator_countermodel {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (q : Fin n)
    (hqt : q ≠ r 0) (hqa : q ≠ r 2)
    (ht : G (r 0) = ∅) (hq : G q = ∅)
    (pTA : Reach (under G {r 2}) (r 0) (r 2))
    (pQA : Reach (under G {r 2}) q (r 2))
    (pAY : Reach G (r 2) (r 1))
    (pQY : Reach (under G {r 2}) q (r 1))
    (pTY : ¬ Reach (under G {r 2}) (r 0) (r 1)) : False := by
  classical
  let a := r 2
  let b := r 3
  let t := r 0
  let y := r 1
  let H := under G {a}
  let D : Finset (Fin n) := {t, q}
  have hat : a ≠ t := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hty : t ≠ y := hr.ne (by decide)
  have hta : t ≠ a := hat.symm
  have htH : H t = ∅ := by
    change G (r 0) \ {a} = ∅
    rw [ht, empty_sdiff]
  have hqH : H q = ∅ := by simp [H, under, hq]
  let ε : ℝ := 1 / (1024 * ((n : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hnε : (n : ℝ) * ε < 1 / 1024 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  have hε' : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  let noise (i : Fin n) : ℝ := if i ∈ D then 1 / 2 else ε
  have hp (i : Fin n) : 0 < noise i := by dsimp [noise]; split <;> linarith
  have hl (i : Fin n) : noise i < 1 := by dsimp [noise]; split <;> linarith
  let N := binaryCopyModel G noise hp hl
  let flip (w : Fin n → Fin 2) := Function.update w a (if w a = 1 then 0 else 1)
  let M : Model G (fun _ => Fin 2) :=
    { cpt := fun i w => N.cpt i (flip w)
      local_ := by
        intro i w z h
        apply N.local_
        intro j hj
        by_cases e : j = a
        · subst j
          simp [flip, h a hj]
        · simpa [flip, e] using h j hj
      pos := fun i w v => N.pos i (flip w) v
      norm := fun i w => N.norm i (flip w) }
  let o := Function.update (binaryConfig G {a}) a 0
  let u := binaryConfig H {q}
  let v := binaryConfig H {t}
  have hoA : o a = 0 := Function.update_self _ _ _
  have hoT : o t = 0 := by
    rw [show o t = binaryConfig G {a} t from Function.update_of_ne hta _ _]
    exact (binary_config_at_root_zero ht).mpr (by simpa)
  have hoY : o y = 1 := by
    rw [show o y = binaryConfig G {a} y from Function.update_of_ne hya _ _]
    exact (binaryConfig_one _ _ _).mpr (activated_one.mpr pAY)
  have huT : u t = 0 := (binary_config_at_root_zero htH).mpr (by simpa using hqt.symm)
  have huQ : u q = 1 := (binary_config_at_root hqH).mpr (mem_singleton_self _)
  have huA : u a = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr pQA)
  have huY : u y = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr pQY)
  have hvA : v a = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr pTA)
  have hvY : v y = 0 := (binaryConfig_zero _ _ _).mpr (fun h => pTY (activated_one.mp h))
  have hoQ : o q = 0 := by
    rw [show o q = binaryConfig G {a} q from Function.update_of_ne hqa _ _]
    exact (binary_config_at_root_zero hq).mpr (by simpa)
  have houv : o ≠ u := fun e => by
    have h := congrFun e q
    rw [hoQ, huQ] at h
    exact (by decide : (0 : Fin 2) ≠ 1) h
  have hsigO (i : Fin n) (hi : i ≠ a) :
      o i = (if binarySignal G i (flip o) then 1 else 0) := by
    have hf : flip o = binaryConfig G {a} := by
      funext j
      by_cases e : j = a
      · subst j
        have h := (binaryConfig_one G {a} a).mpr (activated_one.mpr .refl)
        simp [flip, hoA, h]
      · simp [flip, o, e]
    rw [hf]
    simpa [bar_empty, o, hi] using binaryConfig_signal G ∅ {a}
      (by simp : i ∉ (∅ : Finset (Fin n))) (by simpa using hi)
  have hsigA : binarySignal G a (flip o) = false := by
    apply (binarySignal_false _ _ _).mpr
    intro j hj hw
    have hj' : j ≠ a := by
      obtain ⟨rank, h⟩ := hG
      intro e
      subst j
      exact (lt_irrefl _) (h a a hj)
    have hj1 : binaryConfig G {a} j = 1 := by simpa [flip, o, hj'] using hw
    have hjr := activated_one.mp ((binaryConfig_one _ _ _).mp hj1)
    obtain ⟨rank, h⟩ := hG
    exact (not_lt_of_ge (ancestor_rank_le h hjr)) (h a j hj)
  have hsigOne (s : Fin n) (hA : binaryConfig H {s} a = 1)
      (i : Fin n) (hi : i ≠ s) :
      binaryConfig H {s} i = (if binarySignal G i (flip (binaryConfig H {s})) then 1 else 0) := by
    let w := binaryConfig H {s}
    change w a = 1 at hA
    change w i = _
    change w i = (if binarySignal G i (flip w) then 1 else 0)
    have he : binarySignal G i (flip w) = binarySignal H i w := by
      apply Bool.eq_iff_iff.mpr
      rw [binarySignal_spec, binarySignal_spec]
      constructor
      · rintro ⟨j, hj, hj1⟩
        have hja : j ≠ a := by
          intro e
          subst j
          simp [flip, hA] at hj1
        exact ⟨j, mem_sdiff.mpr ⟨hj, by simpa using hja⟩, by simpa [flip, hja] using hj1⟩
      · rintro ⟨j, hj, hj1⟩
        obtain ⟨hjG, hja⟩ := mem_sdiff.mp hj
        exact ⟨j, hjG, by simpa [flip, show j ≠ a by simpa using hja] using hj1⟩
    rw [he]
    simpa [bar_empty, w] using binaryConfig_signal H ∅ {s}
      (by simp : i ∉ (∅ : Finset (Fin n))) (by simpa using hi)
  have hfair (w : Fin n → Fin 2) (i : Fin n) (hi : i ∈ D) : M.cpt i w (w i) = 1 / 2 := by
    change pathWeight (noise i) (binarySignal G i (flip w)) (w i) = _
    rw [show noise i = 1 / 2 by simp [noise, hi], pathWeight_two]
    split <;> norm_num
  have hgood (w : Fin n → Fin 2)
      (hw : ∀ i ∉ D, w i = (if binarySignal G i (flip w) then 1 else 0)) :
      ∀ i ∉ D, 1 - ε ≤ M.cpt i w (w i) := by
    intro i hi
    change 1 - ε ≤ pathWeight (noise i) (binarySignal G i (flip w)) (w i)
    rw [show noise i = ε by simp [noise, hi], pathWeight_two, ite_eq_left (hw i hi)]
  have hgO := hgood o (fun i _ => by
    by_cases h : i = a
    · subst i
      simp [hoA, hsigA]
    · exact hsigO i h)
  have hgU := hgood u (fun i hi => hsigOne q huA i (fun e => hi (by simp [D, e])))
  have hgV := hgood v (fun i hi => hsigOne t hvA i (fun e => hi (by simp [D, e])))
  have hobs (w : Fin n → Fin 2) (hw : ∀ i ∉ D, 1 - ε ≤ M.cpt i w (w i)) :
      1 / 5 < M.joint w := by
    have h := binary_mass_with_fair_sources M D ∅ w w (by simp) (hfair w) hε.le hε'.le hw
    rw [M.doJoint_empty, sdiff_empty,
      show D.card = 2 from card_pair hqt.symm] at h
    norm_num at h
    linarith only [h, hnε]
  let x := Function.update v t 0
  have hxT : x t = 0 := Function.update_self _ _ _
  have hxY : x y = 0 := (Function.update_of_ne hty.symm _ _).trans hvY
  have hxA : x a = 1 := (Function.update_of_ne hat _ _).trans hvA
  have hxB : x b = v b := Function.update_of_ne (hr.ne (by decide)) _ _
  have hdo (w : Fin n → Fin 2) (hw : ∀ i ∉ D, 1 - ε ≤ M.cpt i w (w i))
      (hwt : w t = 0) : (1 / 2 : ℝ) * (1 - n * ε) ≤ M.doJoint {t} x w := by
    have h := binary_mass_with_fair_sources M D {t} x w
      (by simpa using hwt.trans hxT.symm) (hfair w) hε.le hε'.le hw
    have he : D \ {t} = {q} := by
      ext j
      simp only [D, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · tauto
      · rintro rfl
        exact ⟨Or.inr rfl, hqt⟩
    simpa only [he, card_singleton, pow_one] using h
  have hAt : 1 / 5 < cond M.joint {a} {t} x :=
    (hobs u hgU).trans_le (binary_cond_ge_joint_of_agree hG M _ _ (x := x)
      (by simp [huA, hxA, huT, hxT]))
  have hB : 1 / 5 < cond M.joint {b} ∅ x :=
    (hobs v hgV).trans_le (binary_cond_ge_joint_of_agree hG M _ _ (x := x)
      (by simp [hxB]))
  have hY : 1 / 5 < cond M.joint {y} {a, b} x :=
    (hobs v hgV).trans_le (binary_cond_ge_joint_of_agree hG M _ _ (x := x)
      (by simp [hvA, hxA, hvY, hxY, hxB]))
  have h1 : (1 / 5 : ℝ) * (1 / 5) ≤ cond M.joint {b} ∅ x * cond M.joint {y} {a, b} x :=
    mul_le_mul hB.le hY.le (by norm_num) (by linarith)
  have h2 : (1 / 5 : ℝ) * ((1 / 5) * (1 / 5)) ≤
      cond M.joint {a} {t} x * (cond M.joint {b} ∅ x * cond M.joint {y} {a, b} x) :=
    mul_le_mul hAt.le h1 (by norm_num) (by linarith)
  have hEval := h2.trans (eval_lower_of_configuration (r := r) M x x (by simp))
  have heff : M.effect t y x ≤ 1 - (M.doJoint {t} x o + M.doJoint {t} x u) := by
    unfold Model.effect
    simp only [marg, mem_singleton, forall_eq]
    apply sum_at_two_complement _ _ (M.doJoint_nonneg {t} x) (M.sum_doJoint hG {t} x) houv
    · simp [hoY, hxY]
    · simp [huY, hxY]
  have hh := hv (fun _ => 2) M x
  linarith only [hh, heff, hEval, hdo o hgO hoT, hdo u hgU huT, hnε]

private theorem reach_cut_incoming_of_no_prefix {n : ℕ} (G : Graph (Fin n))
    {r s v : Fin n} (h : Reach G s v) (hs : ¬ Reach G s r) :
    Reach (bar G {r}) s v := by
  rcases reach_bar_or_through G r h with h | ⟨h, _⟩
  · exact h
  · exact (hs h).elim

/-- If there is a directed treatment effect, validity forces A and Y
    to have disjoint ancestry after cutting into T and out of A. -/
theorem necessary_effect_outcome_ancestry {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∈ ancestors G {r 1}) :
    Disjoint (ancestors (under (bar G {r 0}) {r 2}) {r 2})
      (ancestors (under (bar G {r 0}) {r 2}) {r 1}) := by
  let t := r 0
  let y := r 1
  let a := r 2
  let J := bar G {t}
  let K := under J {a}
  have hAYcut := treatment_cannot_reach_outcome_after_under_a G hG r hr hv
  have hK : K.Sub (under G {a}) := by
    intro i j hj
    obtain ⟨hp, hs⟩ := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨sub_bar_graph G t i hp, hs⟩
  have hKG : K.Sub G := fun i j hj => sub_under_graph G a i (hK i hj)
  obtain ⟨pTA, pAY⟩ := treatment_effect_must_use_a G hG r hr hv hty
  obtain ⟨rank, hrank⟩ := hG
  have rankJ (i j : Fin n) (h : j ∈ J i) := hrank i j (sub_bar_graph G t i h)
  have rankK (i j : Fin n) (h : j ∈ K i) := hrank i j (hKG i h)
  apply disjoint_left.mpr
  intro q hqa hqy
  have pQA : Reach K q a := reachOfAncestor K hqa
  have pQY : Reach K q y := reachOfAncestor K hqy
  have hqA : q ≠ a := by
    intro he
    subst q
    exact hr.ne (by decide : (2 : Fin 4) ≠ 1) (reach_from_outgoing_cut J a y pQY)
  have hqT : q ≠ t := by
    intro he
    subst q
    exact hAYcut (reach_sub hK pQY)
  have hnTQ : ¬ Reach G t q := by
    intro p
    rcases reach_bar_or_through G a p with p | ⟨_, paq⟩
    · have p' := reach_bar_of_reach_under G a (hr.ne (by decide)) (reach_sub hK pQY)
      exact necessary_no_directed_bypass G ⟨rank, hrank⟩ r hr hv ((reach_ana _).mp (p.trans p'))
    · exact (not_lt_of_ge (ancestor_rank_le hrank (reach_sub hKG pQA)))
        (ancestor_rank_lt hrank paq hqA.symm)
  have hnAT : ¬ Reach G a t := by
    intro p
    exact (not_lt_of_ge (ancestor_rank_le hrank p)) (ancestor_rank_lt hrank pTA (hr.ne (by decide)))
  have hnAQ : ¬ Reach J a q := by
    intro p
    exact (not_lt_of_ge (ancestor_rank_le hrank (reach_sub (sub_bar_graph G t) p)))
      (ancestor_rank_lt hrank (reach_sub hKG pQA) hqA)
  let L := bar J {q}
  have hL : L.Sub G := fun i j hj => sub_bar_graph G t i (sub_bar_graph J q i hj)
  have rankL (i j : Fin n) (h : j ∈ L i) := hrank i j (hL i h)
  have hL' : (under L {a}).Sub (under G {a}) := by
    intro i j hj
    exact mem_sdiff.mpr ⟨hL i (mem_sdiff.mp hj).1, (mem_sdiff.mp hj).2⟩
  have haT : Reach L t a := reach_cut_incoming_of_no_prefix J
    (reach_drop_incoming_of_acyclic hrank pTA)
    (fun h => hnTQ (reach_sub (sub_bar_graph G t) h))
  have hAy : Reach L a y := reach_cut_incoming_of_no_prefix J
    (reach_cut_incoming_of_no_prefix G pAY hnAT) hnAQ
  have hp (v : Fin n) (h : Reach K q v) : Reach (under L {a}) q v := by
    change Reach (under (bar J {q}) {a}) q v
    rw [under_bar_commute]
    exact reach_drop_incoming_of_acyclic rankK h
  have htK : L t = ∅ := by
    have htJ : J t = ∅ := by simp [J, bar]
    exact subset_empty.mp (htJ ▸ sub_bar_graph J q t)
  exact inverted_mediator_countermodel L ⟨rank, rankL⟩ r hr (fun card => (hv card).anti hL)
    q hqT hqA htK (by simp [L, bar])
    (reach_after_removing_outgoing rankL (Or.inl rfl) haT) (hp a pQA) hAy (hp y pQY)
    (fun h => hAYcut (reach_sub hL' h))

/-- The criterion is necessary on every finite DAG with a directed
    path from T to Y. -/
theorem necessary_when_t_reaches_y {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∈ ancestors G {r 1}) :
    C.Holds G r :=
  necessary_effect_with_outcome_ancestry_after_bar_t G hG r hr hv hty
    (necessary_effect_outcome_ancestry G hG r hr hv hty)

/-- Disjoint A and B ancestry suffices for necessity whenever the treatment
    has no directed path to Y. Common ancestors of A with either T or Y
    retain both paths after B is isolated. -/
theorem necessary_no_t_y_path_with_disjoint_a_b_ancestry {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∉ ancestors G {r 1})
    (hab : Disjoint (ancestors G {r 2}) (ancestors G {r 3})) : C.Holds G r := by
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  let H := under (bar G {b}) {b}
  obtain ⟨hH, hvH, _, _⟩ := bar_isolates_b_for_validity G r hG hv
  have hsub : H.Sub G := fun i j hj => sub_bar_graph G b i ((mem_sdiff.mp hj).1)
  have hb {v : Fin n} (hn : b ≠ v) : b ∉ ancestors H {v} := by
    intro h
    exact hn (reach_from_outgoing_cut _ _ _ (reachOfAncestor H h))
  have htyH : t ∉ ancestors H {y} :=
    fun h => hty ((reach_ana _).mp (reach_sub hsub (reachOfAncestor H h)))
  have h := necessary_no_effect_of_b_outside_role_ancestry H hH r hr hvH
    (hb (hr.ne (by decide))) (hb (hr.ne (by decide))) (hb (hr.ne (by decide))) htyH
  have restore (v : Fin n) (hd : Disjoint (ancestors H {a}) (ancestors H {v})) :
      Disjoint (ancestors G {a}) (ancestors G {v}) := by
    apply disjoint_left.mpr
    intro q hqa hqv
    have hn : ¬ Reach G q b := fun p => no_ancestor_across_disjoint hab (reachOfAncestor G hqa) p
    exact no_ancestor_across_disjoint hd
      (reach_without_b_of_source_nonancestor G hn (reachOfAncestor G hqa))
      (reach_without_b_of_source_nonancestor G hn (reachOfAncestor G hqv))
  rcases h with h | h
  · simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
      under_empty, LawfulSingleton.insert_empty_eq]
    exact Or.inr (Or.inr (Or.inl ⟨hty, dsep_of_disjoint_ancestors G _ _ (restore t h),
      dsep_of_disjoint_ancestors G _ _ hab⟩))
  · exact necessary_with_disjoint_a_y G hG r hr hv hty (restore y h)

private theorem marg_eq_sum_off_complement {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (S : Finset (Fin n)) (x : ∀ i, Fin (card i)) :
    marg f S x = ∑ z ∈ off (univ \ S) x, f z := by
  unfold marg off
  congr 1
  ext z
  simp

private theorem insert_isolated_root_factor {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i))) (t : Fin n)
    (hin : G t = ∅) (hout : ∀ i, t ∉ G i) {S : Finset (Fin n)} (ht : t ∉ S)
    (x : ∀ i, Fin (card i)) :
    marg M.joint (insert t S) x = M.cpt t x (x t) * marg M.joint S x := by
  classical
  let W := (univ : Finset (Fin n)) \ insert t S
  let R (z : ∀ i, Fin (card i)) := ∏ i ∈ univ \ {t}, M.cpt i z (z i)
  have hJ (z : ∀ i, Fin (card i)) (u : Fin (card t)) :
      M.joint (Function.update z t u) = M.cpt t x u * R z := by
    unfold Model.joint
    rw [← prod_sdiff (subset_univ ({t} : Finset (Fin n))), prod_singleton, mul_comm]
    have hloc : M.cpt t (Function.update z t u) = M.cpt t x :=
      M.local_ t _ _ (by simp [hin])
    rw [hloc, Function.update_self]
    congr 1
    apply prod_congr rfl
    intro i hi
    have hi' : i ≠ t := by simpa using (mem_sdiff.mp hi).2
    have hloc' : M.cpt i (Function.update z t u) = M.cpt i z :=
      M.local_ i _ _ (fun j hj => Function.update_of_ne (show j ≠ t from fun e =>
        hout i (by simpa [e] using hj)) _ _)
    rw [hloc', Function.update_of_ne hi']
  have hcomp : (univ : Finset (Fin n)) \ S = insert t W := by
    ext i
    by_cases e : i = t <;> simp [W, e, ht]
  have htW : t ∉ W := by simp [W]
  have hsum : marg M.joint S x = ∑ z ∈ off W x, R z := by
    rw [marg_eq_sum_off_complement, hcomp, sum_off_insert htW]
    apply sum_congr rfl
    intro z _
    simp_rw [hJ, ← sum_mul, M.norm, one_mul]
  rw [hsum, marg_eq_sum_off_complement, mul_sum]
  apply sum_congr rfl
  intro z hz
  have hz' : z ∈ off W x := hz
  simp only [off, mem_filter, mem_univ, true_and] at hz'
  have hzt : z t = x t := hz' t htW
  have h := hJ z (x t)
  rwa [← hzt, Function.update_eq_self, hzt] at h

private theorem cond_of_isolated_treatment {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i))) (t v : Fin n)
    (hne : t ≠ v) (hin : G t = ∅) (hout : ∀ i, t ∉ G i)
    (x : ∀ i, Fin (card i)) :
    cond M.joint {v} {t} x = cond M.joint {v} ∅ x := by
  unfold cond
  rw [union_empty, show ({v} ∪ {t} : Finset (Fin n)) = insert t {v} by ext i; simp [or_comm]]
  rw [insert_isolated_root_factor M t hin hout (by simpa using hne)]
  have hd : marg M.joint {t} x = M.cpt t x (x t) * marg M.joint ∅ x := by
    exact insert_isolated_root_factor M t hin hout (notMem_empty _) x
  rw [hd, mul_div_mul_left _ _ (M.pos t x (x t)).ne']

private theorem validity_swap_a_b_with_isolated_t {n : ℕ} {G : Graph (Fin n)}
    {r r' : Fin 4 → Fin n}
    (ht : r' 0 = r 0) (hy : r' 1 = r 1) (ha : r' 2 = r 3) (hb : r' 3 = r 2)
    (hat : r 0 ≠ r 2) (hbt : r 0 ≠ r 3)
    (hin : G (r 0) = ∅) (hout : ∀ i, r 0 ∉ G i)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) : ValidAll G (F.map r') (r' 0) (r' 1) := by
  intro card M x
  rw [ht, hy, ← hv card M x]
  unfold Term.eval
  simp only [F, Term.map, image_insert, image_singleton, image_empty,
    List.map, List.prod_cons, List.prod_nil, mul_one, ht, hy, ha, hb]
  have hpair : ({r 3, r 2} : Finset (Fin n)) = {r 2, r 3} := by ext i; simp [or_comm]
  rw [hpair]
  apply sum_congr rfl
  intro z _
  rw [cond_of_isolated_treatment M _ _ hbt hin hout, cond_of_isolated_treatment M _ _ hat hin hout,
    mul_left_comm]

private theorem disjoint_a_b_or_a_y_with_isolated_t {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hin : G (r 0) = ∅) (hout : ∀ i, r 0 ∉ G i)
    (hby : Disjoint (ancestors G {r 3}) (ancestors G {r 1})) :
    Disjoint (ancestors G {r 2}) (ancestors G {r 3}) ∨
      Disjoint (ancestors G {r 2}) (ancestors G {r 1}) := by
  let p : Fin 4 → Fin 4 := fun i => if i = 2 then 3 else if i = 3 then 2 else i
  have hp : Function.Injective p := by decide
  let r' := r ∘ p
  have hr' : Function.Injective r' := hr.comp hp
  have ht : r' 0 = r 0 := rfl
  have hy : r' 1 = r 1 := rfl
  have ha : r' 2 = r 3 := rfl
  have hb : r' 3 = r 2 := rfl
  have hv' := validity_swap_a_b_with_isolated_t ht hy ha hb (hr.ne (by decide)) (hr.ne (by decide))
    hin hout hv
  have hty : ¬ Reach G (r 0) (r 1) := by
    intro h
    rcases h.cases_head with e | ⟨v, hv, _⟩
    · exact hr.ne (by decide : (0 : Fin 4) ≠ 1) e
    · exact hout v hv
  have hd := necessary_no_shared_collider_sources G hG r' hr' hv'
    (by simpa only [ht, hy] using hty) (by simpa only [ha, hy] using hby)
  simp only [ha, hy, hb] at hd
  exact hd.imp (fun h => h.symm) (fun h => h.symm)

/-- If T cannot reach any of the other roles, disjoint B and Y ancestry
    suffices for necessity. The swapped formula gives an obstruction after
    isolating T, and every common ancestor of A with B or Y survives the cut. -/
theorem necessary_with_t_outside_role_ancestry_and_disjoint_b_y {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∉ ancestors G {r 1}) (hta : r 0 ∉ ancestors G {r 2})
    (htb : r 0 ∉ ancestors G {r 3})
    (hby : Disjoint (ancestors G {r 3}) (ancestors G {r 1})) : C.Holds G r := by
  let t := r 0
  let H := under (bar G {t}) {t}
  have hsub : H.Sub G := fun i j hj => sub_bar_graph G t i (sub_under_graph (bar G {t}) t i hj)
  obtain ⟨rank, hrank⟩ := hG
  have hvH : ValidAll H (F.map r) (r 0) (r 1) := fun card => (hv card).anti hsub
  have hh := disjoint_a_b_or_a_y_with_isolated_t H ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
    r hr hvH (by simp [H, t, under, bar]) (fun i hi => (mem_sdiff.mp hi).2 (mem_singleton_self _))
    (disjoint_ancestors_of_sub hsub hby)
  have hta' : ¬ Reach G t (r 2) := fun h => hta ((reach_ana _).mp h)
  rcases hh with hh | hh
  · exact necessary_no_t_y_path_with_disjoint_a_b_ancestry G ⟨rank, hrank⟩ r hr hv hty
      (restore_disjoint_at_isolation G hta' (fun h => htb ((reach_ana _).mp h)) hh)
  · exact necessary_with_disjoint_a_y G ⟨rank, hrank⟩ r hr hv hty
      (restore_disjoint_at_isolation G hta' (fun h => hty ((reach_ana _).mp h)) hh)

/-- A directed path from A to Y and absence of a directed path from T to B
    force the criterion when B and Y have disjoint ancestry after cutting
    A's outgoing edges. -/
theorem necessary_with_a_y_path_and_disjoint_b_y_after_under_a {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hay : r 2 ∈ ancestors G {r 1}) (htb : r 0 ∉ ancestors G {r 3})
    (hby : Disjoint (ancestors (under G {r 2}) {r 3}) (ancestors (under G {r 2}) {r 1})) :
    C.Holds G r := by
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · exact necessary_when_t_reaches_y G hG r hr hv hty
  let t := r 0
  let a := r 2
  let H := under G {a}
  let K := under (bar H {t}) {t}
  have hsubH := sub_under_graph G a
  have hsubK : K.Sub H := fun i j hj => sub_bar_graph H t i (sub_under_graph (bar H {t}) t i hj)
  have htnA : ¬ Reach G t a := fun p => hty ((reach_ana _).mp (p.trans (reachOfAncestor G hay)))
  have htnY : ¬ Reach G t (r 1) := fun p => hty ((reach_ana _).mp p)
  have htnB : ¬ Reach G t (r 3) := fun p => htb ((reach_ana _).mp p)
  obtain ⟨rank, hrank⟩ := hG
  have hG : Acyclic G := ⟨rank, hrank⟩
  have hvK : ValidAll K (F.map r) (r 0) (r 1) := fun card =>
    ((hv card).anti hsubH).anti hsubK
  have hh := disjoint_a_b_or_a_y_with_isolated_t K
    ⟨rank, fun i j hj => hrank i j (hsubH i (hsubK i hj))⟩ r hr hvK
    (by simp [K, t, under, bar]) (fun i hi => (mem_sdiff.mp hi).2 (mem_singleton_self _))
    (disjoint_ancestors_of_sub hsubK hby)
  have htnAH : ¬ Reach H t a := fun p => htnA (reach_sub hsubH p)
  rcases hh with hh | hh
  · have hab := restore_disjoint_at_isolation H htnAH
      (fun p => htnB (reach_sub hsubH p)) hh
    by_cases hAB : r 2 ∈ ancestors G {r 3}
    · have hY : r 3 ∉ ancestors G {r 1} := by
        intro h
        have ph : Reach H (r 3) (r 1) := by
          rcases reach_under_or_via G a (reachOfAncestor G h) with p | ⟨p, _⟩
          · exact p
          · exact ((not_lt_of_ge (ancestor_rank_le hrank p))
              (ancestor_rank_lt hrank (reachOfAncestor G hAB) (hr.ne (by decide)))).elim
        exact no_ancestor_across_disjoint hby .refl ph
      have haY' : r 2 ∈ ancestors (bar G {r 3}) {r 1} :=
        (reach_ana _).mp (reach_avoids_b_of_nonancestor G (fun h => hY ((reach_ana _).mp h))
          (reachOfAncestor G hay))
      have hat := necessary_no_effect_treatment_mediator_separation G hG r hr hv hty haY'
      have hsep : DSep G {r 1} {r 3} {r 2} := by
        apply DSep.symm
        apply dsep_given_cut_node G hG
        exact dsep_given_third_of_disjoint_sides H _ _ _ hby hab.symm
      simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
        under_empty, LawfulSingleton.insert_empty_eq]
      exact Or.inr (Or.inl ⟨hty, dsep_of_disjoint_ancestors G _ _ hat, hsep⟩)
    · have habG := disjoint_ancestors_restore_outgoing hrank (Or.inl rfl)
        (Or.inr (fun p => hAB ((reach_ana _).mp p))) hab
      exact necessary_no_t_y_path_with_disjoint_a_b_ancestry G hG r hr hv hty habG
  · have hse := restore_disjoint_at_isolation H htnAH
      (fun p => htnY (reach_sub hsubH p)) hh
    have ha : Disjoint (ancestors G {a}) (ancestors H {r 1}) := by
      apply disjoint_left.mpr
      intro q hqa hqy
      exact no_ancestor_across_disjoint hse
        (reach_after_removing_outgoing hrank (Or.inl rfl) (reachOfAncestor G hqa))
        (reachOfAncestor H hqy)
    exact necessary_with_a_y_path_and_separated_outcome_after_under_a G hG r hr hv hay ha hby

/-- Any counterexample to the remaining necessity claim must have no
    directed T-to-Y path and the following overlapping ancestries. -/
theorem necessary_remaining_no_effect_configurations {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hc : ¬ C.Holds G r) :
    r 0 ∉ ancestors G {r 1} ∧
    ¬ Disjoint (ancestors G {r 2}) (ancestors G {r 1}) ∧
    ¬ Disjoint (ancestors G {r 2}) (ancestors G {r 3}) ∧
    Disjoint (ancestors (under G {r 3}) {r 2}) (ancestors (under G {r 3}) {r 0}) ∧
    (Disjoint (ancestors G {r 3}) (ancestors G {r 1}) →
      r 0 ∈ ancestors G {r 2} ∨ r 0 ∈ ancestors G {r 3}) ∧
    (r 2 ∈ ancestors G {r 1} → r 0 ∉ ancestors G {r 3} →
      ¬ Disjoint (ancestors (under G {r 2}) {r 3}) (ancestors (under G {r 2}) {r 1})) := by
  classical
  have hty : r 0 ∉ ancestors G {r 1} :=
    fun h => hc (necessary_when_t_reaches_y G hG r hr hv h)
  refine ⟨hty, fun h => hc (necessary_with_disjoint_a_y G hG r hr hv hty h),
    fun h => hc (necessary_no_t_y_path_with_disjoint_a_b_ancestry G hG r hr hv hty h), ?_, ?_, ?_⟩
  · by_contra h
    exact hc (necessary_no_effect_with_shared_t_a_ancestry G hG r hr hv hty h)
  · intro h
    by_contra hh
    push Not at hh
    exact hc (necessary_with_t_outside_role_ancestry_and_disjoint_b_y G hG r hr hv hty hh.1 hh.2 h)
  · exact fun h₁ h₂ h₃ =>
      hc (necessary_with_a_y_path_and_disjoint_b_y_after_under_a G hG r hr hv h₁ h₂ h₃)

/-- Disjoint B and Y ancestry suffices for the criterion. If T reaches B,
    each common ancestor of A and Y survives isolating T. A common ancestor
    of A and B also survives, unless a shared source of A and T already
    forces the outcome separation by B. -/
theorem necessary_with_disjoint_b_y_ancestry {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hby : Disjoint (ancestors G {r 3}) (ancestors G {r 1})) : C.Holds G r := by
  classical
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · exact necessary_when_t_reaches_y G hG r hr hv hty
  let t := r 0
  let b := r 3
  let a := r 2
  let y := r 1
  obtain ⟨rank, hrank⟩ := hG
  have hG : Acyclic G := ⟨rank, hrank⟩
  by_cases htb : t ∈ ancestors G {b}
  · by_contra hc
    have ptb := reachOfAncestor G htb
    let H := under (bar G {t}) {t}
    have hsub : H.Sub G := fun i j hj =>
      sub_bar_graph G t i (sub_under_graph (bar G {t}) t i hj)
    have hh := disjoint_a_b_or_a_y_with_isolated_t H ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
      r hr (fun card => (hv card).anti hsub) (by simp [H, t, under, bar])
      (fun i hi => (mem_sdiff.mp hi).2 (mem_singleton_self _))
      (disjoint_ancestors_of_sub hsub hby)
    rcases hh with hh | hh
    · by_cases hba : Reach G b a
      · have hbt : ¬ Reach G b t := fun p =>
          (not_lt_of_ge (ancestor_rank_le hrank p)) (ancestor_rank_lt hrank ptb (hr.ne (by decide)))
        exact no_ancestor_across_disjoint hh (reach_without_b_of_source_nonancestor G hbt hba) .refl
      · have hbt : ¬ Reach G b t := fun p =>
          (not_lt_of_ge (ancestor_rank_le hrank p)) (ancestor_rank_lt hrank ptb (hr.ne (by decide)))
        have hat : Disjoint (ancestors (under G {b}) {a}) (ancestors (under G {b}) {t}) := by
          by_contra h
          exact hc (necessary_no_effect_with_shared_t_a_ancestry G hG r hr hv hty h)
        have hat' := disjoint_ancestors_restore_outgoing hrank (Or.inr hba) (Or.inr hbt) hat
        have hab : Disjoint (ancestors G {a}) (ancestors G {b}) := by
          apply disjoint_left.mpr
          intro p hpa hpb
          have ha := reachOfAncestor G hpa
          have hb := reachOfAncestor G hpb
          have hpt : ¬ Reach G p t := fun p' => no_ancestor_across_disjoint hat' ha p'
          exact no_ancestor_across_disjoint hh (reach_without_b_of_source_nonancestor G hpt ha)
            (reach_without_b_of_source_nonancestor G hpt hb)
        exact hc (necessary_no_t_y_path_with_disjoint_a_b_ancestry G hG r hr hv hty hab)
    · have hay : Disjoint (ancestors G {a}) (ancestors G {y}) := by
        apply disjoint_left.mpr
        intro p hpa hpy
        have ha := reachOfAncestor G hpa
        have hy := reachOfAncestor G hpy
        have hpt : ¬ Reach G p t := fun p' => no_ancestor_across_disjoint hby (p'.trans ptb) hy
        exact no_ancestor_across_disjoint hh (reach_without_b_of_source_nonancestor G hpt ha)
          (reach_without_b_of_source_nonancestor G hpt hy)
      exact hc (necessary_with_disjoint_a_y G hG r hr hv hty hay)
  · by_cases hta : t ∈ ancestors G {a}
    · have pta := reachOfAncestor G hta
      have pta' : Reach (under G {b}) t a := by
        rcases reach_under_or_via G b pta with p | ⟨p, _⟩
        · exact p
        · exact (htb ((reach_ana _).mp p)).elim
      exact necessary_no_effect_with_shared_t_a_ancestry G hG r hr hv hty
        (fun h => no_ancestor_across_disjoint h pta' .refl)
    · exact necessary_with_t_outside_role_ancestry_and_disjoint_b_y G hG r hr hv hty hta htb hby

/-- A failing criterion on a valid binding requires a null causal effect
    and overlap of each of the three ancestry pairs among A, B, and Y. -/
theorem necessary_remaining_pairwise_ancestries {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hc : ¬ C.Holds G r) :
    r 0 ∉ ancestors G {r 1} ∧
    ¬ Disjoint (ancestors G {r 2}) (ancestors G {r 1}) ∧
    ¬ Disjoint (ancestors G {r 2}) (ancestors G {r 3}) ∧
    ¬ Disjoint (ancestors G {r 3}) (ancestors G {r 1}) := by
  have h := necessary_remaining_no_effect_configurations G hG r hr hv hc
  exact ⟨h.1, h.2.1, h.2.2.1, fun hby => hc (necessary_with_disjoint_b_y_ancestry G hG r hr hv hby)⟩

private theorem margin_restrict_of_margin_eq {n : ℕ} {card : Fin n → ℕ}
    (f g : (∀ i, Fin (card i)) → ℝ) (U : Finset (Fin n))
    (h : ∀ x, marg f U x = marg g U x) :
    ∀ S ⊆ U, ∀ x, marg f S x = marg g S x := by
  classical
  induction U using Finset.strongInduction with
  | H U ih =>
    intro S hS x
    by_cases e : U = S
    · exact e ▸ h x
    have hne : (U \ S).Nonempty := sdiff_nonempty.mpr (fun h' => e (Subset.antisymm h' hS))
    obtain ⟨j, hj⟩ := hne
    have hjU := (mem_sdiff.mp hj).1
    have hjS := (mem_sdiff.mp hj).2
    have he : ∀ z, marg f (U.erase j) z = marg g (U.erase j) z := by
      intro z
      rw [← sum_marg_insert f (notMem_erase j U), ← sum_marg_insert g (notMem_erase j U),
        insert_erase hjU]
      exact sum_congr rfl (fun _ _ => h _)
    exact ih (U.erase j) (erase_ssubset hjU) he S
      (fun i hi => mem_erase.mpr ⟨fun eq => hjS (eq ▸ hi), hS hi⟩) x

private theorem intervention_ancestral_margin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {G : Graph ι} (M : Model G V) (hG : Acyclic G)
    (X U : Finset ι) (hd : Disjoint X U) (hU : ∀ i ∈ U, G i ⊆ U)
    (x v : ∀ i, V i) :
    marg (M.doJoint X x) U v = ∏ i ∈ U, M.cpt i v (v i) := by
  let w (i : ι) := if i ∈ U then v i else x i
  have hx (z : ∀ i, V i) (hz : ∀ i ∈ U, z i = v i) :
      (∀ i ∈ X, z i = x i) ↔ ∀ i ∈ X ∪ U, z i = w i := by
    simp only [mem_union]
    constructor
    · intro h i hi
      rcases hi with hi | hi
      · simpa [w, (disjoint_left.mp hd hi : i ∉ U)] using h i hi
      · simpa [w, hi] using hz i hi
    · intro h i hi
      simpa [w, (disjoint_left.mp hd hi : i ∉ U)] using h i (Or.inl hi)
  have hs (z : ∀ i, V i) (hz : ∀ i ∈ U, z i = v i) :
      M.doJoint X x z = (∏ i ∈ U, M.cpt i v (v i)) * M.doJoint (X ∪ U) w z := by
    unfold Model.doJoint
    by_cases hmatch : ∀ i ∈ X, z i = x i
    · rw [if_pos hmatch, if_pos ((hx z hz).mp hmatch)]
      have hsub : U ⊆ univ \ X := fun i hi =>
        mem_sdiff.mpr ⟨mem_univ _, disjoint_right.mp hd hi⟩
      rw [← prod_sdiff hsub, sdiff_sdiff, mul_comm]
      congr 1
      exact prod_congr rfl (fun i hi => by rw
        [M.local_ i z v fun j hj => hz j (hU i hi hj), hz i hi])
    · rw [if_neg hmatch, if_neg (mt (hx z hz).mpr hmatch), mul_zero]
  have heq : marg (M.doJoint X x) U v =
      (∏ i ∈ U, M.cpt i v (v i)) * marg (M.doJoint (X ∪ U) w) U v := by
    unfold marg
    rw [mul_sum]
    exact sum_congr rfl (fun z hz => hs z (mem_filter.mp hz).2)
  rw [heq]
  unfold marg
  rw [sum_filter]
  have hz (z : ∀ i, V i) (h : ¬ ∀ i ∈ U, z i = v i) :
      M.doJoint (X ∪ U) w z = 0 := by
    apply if_neg
    exact fun h' => h (fun i hi => by simpa [w, hi] using h' i (mem_union_right _ hi))
  have he : (∑ z, if ∀ i ∈ U, z i = v i then M.doJoint (X ∪ U) w z else 0) =
      ∑ z, M.doJoint (X ∪ U) w z :=
    sum_congr rfl fun z _ => by
      by_cases h : ∀ i ∈ U, z i = v i
      · rw [if_pos h]
      · rw [if_neg h, hz z h]
  rw [he, M.sum_doJoint hG, mul_one]

private theorem effect_eq_margin_of_no_ancestor {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (M : Model G (fun i => Fin (card i))) (hG : Acyclic G)
    (t y : Fin n) (h : t ∉ ancestors G {y}) (x : ∀ i, Fin (card i)) :
    M.effect t y x = marg M.joint {y} x := by
  let U := ancestors G {y}
  unfold Model.effect
  refine margin_restrict_of_margin_eq _ _ U (fun v => ?_) {y}
    (fun i hi => ancestorOfReach G hi .refl) x
  have hU : ∀ i ∈ U, G i ⊆ U := by
    intro i hi j hj
    obtain ⟨k, hk, hik⟩ := reachOfAncestorSet G hi
    exact ancestorOfReach G hk (hik.head hj)
  have he := intervention_ancestral_margin M hG {t} U (by simpa using h) hU x v
  have he' := intervention_ancestral_margin M hG ∅ U (by simp) hU x v
  rw [M.doJoint_empty] at he'
  exact he.trans he'.symm

private def marginalShape : Term (Fin 4) :=
  {summed := {2, 3}, factors := [(2, ∅), (3, ∅), (1, {2, 3})]}

private theorem marginal_shape_of_null_effect {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∉ ancestors G {r 1})
    (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (marginalShape.map r).eval M.joint x = marg M.joint {r 1} x := by
  classical
  let t := r 0
  let a := r 2
  let b := r 3
  let y := r 1
  have hab : a ≠ b := hr.ne (by decide)
  have hta : t ≠ a := hr.ne (by decide)
  have htb : t ≠ b := hr.ne (by decide)
  have hyt : y ≠ t := hr.ne (by decide)
  have hsum : ∑ w, M.joint w = 1 := by rw [← M.doJoint_empty x, M.sum_doJoint hG]
  let E := fun z => (F.map r).eval M.joint z
  let P := M.joint
  have heval (z : ∀ i, Fin (card i)) :
      E z = ∑ w ∈ off {a, b} z, cond P {a} {t} w * (cond P {b} ∅ w * cond P {y} {a, b} w) := by
    simp [E, F, Term.eval, Term.map, off, P, a, b, t, y]
  have htS : t ∉ ({a, b} : Finset (Fin n)) := by simp [hta, htb]
  have hupdate (u : Fin (card t)) :
      E (Function.update x t u) =
        ∑ z ∈ off {a, b} x, cond P {a} {t} (Function.update z t u) *
          (cond P {b} ∅ z * cond P {y} {a, b} z) := by
    rw [heval]
    refine sum_bij (fun z _ => Function.update z t (x t)) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [off, mem_filter, mem_univ, true_and] at hz ⊢
      intro i hi
      by_cases e : i = t
      · subst i
        simp
      · rw [Function.update_of_ne e, hz i hi, Function.update_of_ne e]
    · intro z hz z' hz' h
      simp only [off, mem_filter, mem_univ, true_and] at hz hz'
      funext i
      by_cases e : i = t
      · subst i
        rw [hz t htS, hz' t htS]
      · simpa only [Function.update_of_ne e] using congrFun h i
    · intro z hz
      simp only [off, mem_filter, mem_univ, true_and] at hz ⊢
      refine ⟨Function.update z t u, fun i hi => ?_, ?_⟩
      · by_cases e : i = t
        · subst i
          simp
        · rw [Function.update_of_ne e, Function.update_of_ne e, hz i hi]
      · rw [Function.update_idem, ← hz t htS, Function.update_eq_self]
    · intro z hz
      simp only [off, mem_filter, mem_univ, true_and] at hz
      have ht' : z t = u := by rw [hz t htS, Function.update_self]
      rw [Function.update_idem, ← ht', Function.update_eq_self]
      congr 1
      congr 1
      · exact cond_congr _ _ _ (by simp [Function.update_of_ne htb.symm])
      · exact cond_congr _ _ _ (by simp [Function.update_of_ne hta.symm,
          Function.update_of_ne htb.symm, Function.update_of_ne hyt])
  have hmass (u : Fin (card t)) : 0 < marg P {t} (Function.update x t u) := by
    change 0 < marg M.joint {t} (Function.update x t u)
    rw [← M.doJoint_empty (Function.update x t u)]
    exact M.marg_doJoint_pos ∅ {t} _
  have hscaled (u : Fin (card t)) :
      marg P {t} (Function.update x t u) * E (Function.update x t u) =
        ∑ z ∈ off {a, b} x, marg P (insert t {a}) (Function.update z t u) *
          (cond P {b} ∅ z * cond P {y} {a, b} z) := by
    rw [hupdate, mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have he : marg P {t} (Function.update z t u) = marg P {t} (Function.update x t u) :=
      marg_congr _ _ (by simp)
    rw [← mul_assoc, cond, he, mul_div_cancel₀ _ (hmass u).ne']
    congr 2
    ext i
    simp [or_comm]
  have hE (u : Fin (card t)) : E (Function.update x t u) = marg P {y} x := by
    change (F.map r).eval M.joint (Function.update x t u) = marg M.joint {y} x
    rw [hv card M, effect_eq_margin_of_no_ancestor M hG t y hty]
    exact marg_congr _ _ (by simp [Function.update_of_ne hyt])
  have htotal : (∑ u : Fin (card t),
      marg P {t} (Function.update x t u) * E (Function.update x t u)) = marg P {y} x := by
    simp_rw [hE, ← sum_mul]
    rw [show ({t} : Finset (Fin n)) = insert t ∅ by simp,
      sum_marg_insert P (notMem_empty t), marg_empty, hsum, one_mul]
  simp_rw [hscaled] at htotal
  rw [sum_comm] at htotal
  simp_rw [← sum_mul, sum_marg_insert P (w := t) (S := {a}) (by simpa using hta)] at htotal
  have hu (i : Fin n) (z : ∀ j, Fin (card j)) : cond P {i} ∅ z = marg P {i} z := by
    rw [cond, union_empty, marg_empty, show ∑ w, P w = 1 from hsum, div_one]
  simp only [marginalShape, Term.map, Term.eval, image_insert, image_singleton, image_empty,
    List.map, List.prod_cons, List.prod_nil, mul_one]
  have ht' : (∑ z ∈ off {a, b} x, cond P {a} ∅ z * (cond P {b} ∅ z * cond P {y} {a, b} z)) =
      marg P {y} x := by simpa only [hu] using htotal
  convert ht' using 2
  ext z
  simp [off, a, b]

private theorem marginal_shape_swap {n : ℕ} {card : Fin n → ℕ}
    (r r' : Fin 4 → Fin n) (hy : r' 1 = r 1) (ha : r' 2 = r 3) (hb : r' 3 = r 2)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (marginalShape.map r').eval P x = (marginalShape.map r).eval P x := by
  simp only [marginalShape, Term.map, Term.eval, image_insert, image_singleton, image_empty,
    List.map, List.prod_cons, List.prod_nil, mul_one, hy, ha, hb]
  rw [show ({r 3, r 2} : Finset (Fin n)) = {r 2, r 3} by ext i; simp [or_comm]]
  exact sum_congr rfl fun z _ => mul_left_comm _ _ _

set_option maxHeartbeats 2000000 in
private theorem marginal_exclusive_sources_obstruction {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r)
    (hvalid : ∀ (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2),
      (marginalShape.map r).eval M.joint x = marg M.joint {r 1} x)
    (s q : Fin n) (pSA : Reach G s (r 2)) (pSB : Reach G s (r 3))
    (pQY : Reach G q (r 1)) (pQB : Reach G q (r 3))
    (nSY : ¬ Reach G s (r 1)) (nQA : ¬ Reach G q (r 2)) : False := by
  classical
  let a := r 2
  let b := r 3
  let y := r 1
  have hsq : s ≠ q := fun e => nSY (e ▸ pQY)
  have hba : b ≠ a := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  let D : Finset (Fin n) := {s, q}
  let ε : ℝ := 1 / (128 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := by positivity
  have hpε : 0 < ε := by dsimp [ε]; positivity
  have hltε : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hsε : (n : ℝ) * ε < 1 / 100 := by
    dsimp [ε]
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    linarith
  have hp (i : Fin n) : 0 < (if i ∈ D then (1 / 2 : ℝ) else ε) := by split <;> positivity
  have hlt (i : Fin n) : (if i ∈ D then (1 / 2 : ℝ) else ε) < 1 := by
    split
    · norm_num
    · exact hltε
  let M := binaryCopyModel G (fun i => if i ∈ D then 1 / 2 else ε) hp hlt
  let z := binaryConfig G ∅
  let u := binaryConfig G {s}
  let v := binaryConfig G {q}
  let w := binaryConfig G D
  have hz (i : Fin n) : z i = 0 := (binaryConfig_zero _ _ _).mpr (by simp [activated])
  have hua : u a = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr pSA)
  have hub : u b = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr pSB)
  have huy : u y = 0 := (binaryConfig_zero _ _ _).mpr (fun e => nSY (activated_one.mp e))
  have hva : v a = 0 := (binaryConfig_zero _ _ _).mpr (fun e => nQA (activated_one.mp e))
  have hvb : v b = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr pQB)
  have hvy : v y = 1 := (binaryConfig_one _ _ _).mpr (activated_one.mpr pQY)
  have hwa : w a = 1 := (binaryConfig_one _ _ _).mpr (activated_two.mpr (Or.inl pSA))
  have hwb : w b = 1 := (binaryConfig_one _ _ _).mpr (activated_two.mpr (Or.inl pSB))
  have hwy : w y = 1 := (binaryConfig_one _ _ _).mpr (activated_two.mpr (Or.inr pQY))
  have neq {x x' : Fin n → Fin 2} {i : Fin n} (h : x i ≠ x' i) : x ≠ x' :=
    fun e => h (congrFun e i)
  have hzu : z ≠ u := neq (by rw [hz a, hua]; decide)
  have hzv : z ≠ v := neq (by rw [hz b, hvb]; decide)
  have hzw : z ≠ w := neq (by rw [hz a, hwa]; decide)
  have huv : u ≠ v := neq (by rw [hua, hva]; decide)
  have huw : u ≠ w := neq (by rw [huy, hwy]; decide)
  have hvw : v ≠ w := neq (by rw [hva, hwa]; decide)
  have hm (S : Finset (Fin n)) (hS : S ⊆ D) : 99 / 400 < M.joint (binaryConfig G S) := by
    have hm' := binaryConfig_mass G D S ∅ hS ε hpε hltε hsε hp hlt
    change _ < M.doJoint ∅ (binaryConfig (bar G ∅) S) (binaryConfig (bar G ∅) S) at hm'
    rw [sdiff_empty, bar_empty, M.doJoint_empty, show D.card = 2 from card_pair hsq] at hm'
    norm_num at hm' ⊢
    exact hm'
  have mz : 99 / 400 < M.joint z := hm ∅ (empty_subset _)
  have mu : 99 / 400 < M.joint u := hm {s} (by simp [D])
  have mv : 99 / 400 < M.joint v := hm {q} (by simp [D])
  have mw : 99 / 400 < M.joint w := hm D Subset.rfl
  have non (x : Fin n → Fin 2) : 0 ≤ M.joint x := prod_nonneg fun i _ => (M.pos i x (x i)).le
  have tot : ∑ x, M.joint x = 1 := by rw [← M.doJoint_empty z, M.sum_doJoint hG]
  have uncond (i : Fin n) (x : Fin n → Fin 2) :
      cond M.joint {i} ∅ x = marg M.joint {i} x := by simp [cond, marg_empty, tot]
  let v' := Function.update v a 1
  have hA' : v' a = 1 := Function.update_self _ _ _
  have hB' : v' b = 1 := by simp [v', hba, hvb]
  have hY' : v' y = 1 := by simp [v', hya, hvy]
  have ha0 : 494 / 1000 < cond M.joint {a} ∅ v := by
    rw [uncond]
    have h := sum_at_two_le _ M.joint non hzv
      (by simp [hz, hva] : z ∈ univ.filter fun d => ∀ i ∈ ({a} : Finset _), d i = v i)
      (by simp : v ∈ univ.filter fun d => ∀ i ∈ ({a} : Finset _), d i = v i)
    simp only [marg, mem_singleton, forall_eq] at h ⊢
    linarith
  have ha1 : 494 / 1000 < cond M.joint {a} ∅ v' := by
    rw [uncond]
    have h := sum_at_two_le _ M.joint non huw
      (by simp [hua, hA'] : u ∈ univ.filter fun d => ∀ i ∈ ({a} : Finset _), d i = v' i)
      (by simp [hwa, hA'] : w ∈ univ.filter fun d => ∀ i ∈ ({a} : Finset _), d i = v' i)
    simp only [marg, mem_singleton, forall_eq] at h ⊢
    linarith
  have hb0 : 742 / 1000 < cond M.joint {b} ∅ v := by
    rw [uncond]
    have h := sum_at_three_le (univ.filter fun d => ∀ i ∈ ({b} : Finset _), d i = v i)
      M.joint non huv huw hvw (by simp [hub, hvb]) (by simp) (by simp [hwb, hvb])
    simp only [marg, mem_singleton, forall_eq] at h ⊢
    linarith
  have hb1 : 742 / 1000 < cond M.joint {b} ∅ v' := by
    rwa [cond_congr _ _ _ (show ∀ i ∈ ({b} ∪ ∅ : Finset _), v' i = v i by simp [hB', hvb])]
  have hy0 : 9 / 10 < cond M.joint {y} {a, b} v :=
    cond_lower_after_excluding_three _ non tot _ _
      (u := z) (v := u) (w := w) (x := v) (z := v) hzu hzw huw
      (by simp [hz, hvb]) (by simp [hua, hva]) (by simp [hwa, hva]) (by simp)
      (by linarith) (by linarith) (by linarith) (by linarith)
  have hy1 : 49 / 100 < cond M.joint {y} {a, b} v' := by
    unfold cond
    have hpos : 0 < marg M.joint {a, b} v' := marg_pos non _ (prod_pos fun i _ => M.pos i v' (v' i))
    apply (lt_div_iff₀ hpos).mpr
    have hden := sum_at_two_complement
      (univ.filter fun d => ∀ i ∈ ({a, b} : Finset _), d i = v' i)
      M.joint non tot hzv (by simp [hz, hA']) (by simp [hva, hA'])
    have hnum : M.joint w ≤ marg M.joint ({y} ∪ {a, b}) v' := by
      unfold marg
      exact single_le_sum (fun _ _ => non _) (by simp [hwy, hwa, hwb, hA', hB', hY'])
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, marg] at hden hnum ⊢
    linarith
  have hex : v ≠ v' := neq (by rw [hva, hA']; decide)
  have hv' : v' ∈ off {a, b} v := by
    simp only [off, mem_filter, mem_univ, true_and]
    exact fun i hi => Function.update_of_ne (fun e => hi (by simp [e])) _ _
  have hlow := sum_at_two_le (off {a, b} v)
    (fun d => cond M.joint {a} ∅ d * (cond M.joint {b} ∅ d * cond M.joint {y} {a, b} d))
    (fun d => mul_nonneg (cond_joint_nonneg M _ _ _) (mul_nonneg
      (cond_joint_nonneg M _ _ _) (cond_joint_nonneg M _ _ _)))
    hex (by simp [off]) hv'
  have he := hvalid M v
  simp only [marginalShape, Term.map, Term.eval, image_insert, image_singleton, image_empty,
    List.map, List.prod_cons, List.prod_nil, mul_one] at he
  have hhigh := sum_at_two_complement
    (univ.filter fun d => ∀ i ∈ ({y} : Finset _), d i = v i)
    M.joint non tot hzu (by simp [hz, hvy]) (by simp [huy, hvy])
  have bound (d : Fin n → Fin 2) (c : ℝ) (hc : 0 ≤ c)
      (ha : 494 / 1000 < cond M.joint {a} ∅ d) (hb : 742 / 1000 < cond M.joint {b} ∅ d)
      (hy : c < cond M.joint {y} {a, b} d) :
      (494 / 1000) * (742 / 1000 * c) ≤
        cond M.joint {a} ∅ d * (cond M.joint {b} ∅ d * cond M.joint {y} {a, b} d) := by
    exact mul_le_mul ha.le (mul_le_mul hb.le hy.le hc (by linarith))
      (by positivity) (by linarith)
  have he' : (∑ d ∈ off {a, b} v,
    cond M.joint {a} ∅ d * (cond M.joint {b} ∅ d * cond M.joint {y} {a, b} d)) =
      marg M.joint {y} v := by
    convert he using 2
    ext d
    simp [off, a, b]
  simp only [marg, mem_singleton, forall_eq] at he' hhigh
  linarith [bound v (9 / 10) (by norm_num) ha0 hb0 hy0,
    bound v' (49 / 100) (by norm_num) ha1 hb1 hy1]

private theorem marginal_collider_obstruction {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hvalid : ∀ (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2),
      (marginalShape.map r).eval M.joint x = marg M.joint {r 1} x)
    (hay : Disjoint (ancestors G {r 2}) (ancestors G {r 1})) :
    Disjoint (ancestors G {r 2}) (ancestors G {r 3}) ∨
      Disjoint (ancestors G {r 1}) (ancestors G {r 3}) := by
  classical
  by_contra h
  push Not at h
  obtain ⟨s, hsa, hsb⟩ := not_disjoint_iff.mp h.1
  obtain ⟨q, hqy, hqb⟩ := not_disjoint_iff.mp h.2
  have pSA := reachOfAncestor G hsa
  have pQY := reachOfAncestor G hqy
  exact marginal_exclusive_sources_obstruction G hG r hr hvalid s q
    pSA (reachOfAncestor G hsb) pQY (reachOfAncestor G hqb)
    (no_ancestor_across_disjoint hay pSA) (fun p => no_ancestor_across_disjoint hay p pQY)

/-- Under a null treatment effect, validity excludes two sources that
    each reach B and reach exactly one of A and Y, even on an edge-deleted
    subgraph. -/
theorem necessary_no_exclusive_collider_sources {n : ℕ} (G H : Graph (Fin n))
    (hG : Acyclic G) (hsub : H.Sub G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∉ ancestors G {r 1})
    (s q : Fin n) (pSA : Reach H s (r 2)) (pSB : Reach H s (r 3))
    (pQY : Reach H q (r 1)) (pQB : Reach H q (r 3))
    (nSY : ¬ Reach H s (r 1)) (nQA : ¬ Reach H q (r 2)) : False := by
  obtain ⟨rank, hrank⟩ := hG
  have hH : Acyclic H := ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have hvH : ValidAll H (F.map r) (r 0) (r 1) := fun card => (hv card).anti hsub
  have htyH : r 0 ∉ ancestors H {r 1} := fun h => hty ((reach_ana G).mp
    (reach_sub hsub (reachOfAncestor H h)))
  exact marginal_exclusive_sources_obstruction H hH r hr
    (marginal_shape_of_null_effect H hH r hr hvH htyH (fun _ => 2))
    s q pSA pSB pQY pQB nSY nQA

private theorem marginal_collider_obstruction_swapped {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∉ ancestors G {r 1})
    (hby : Disjoint (ancestors G {r 3}) (ancestors G {r 1})) :
    Disjoint (ancestors G {r 2}) (ancestors G {r 3}) ∨
      Disjoint (ancestors G {r 2}) (ancestors G {r 1}) := by
  let p : Fin 4 → Fin 4 := fun i => if i = 2 then 3 else if i = 3 then 2 else i
  have hp : Function.Injective p := by decide
  let r' := r ∘ p
  have hr' := hr.comp hp
  have hd := marginal_collider_obstruction G hG r' hr'
    (fun M x => (marginal_shape_swap r r' rfl rfl rfl M.joint x).trans
      (marginal_shape_of_null_effect G hG r hr hv hty (fun _ => 2) M x)) hby
  exact hd.imp (fun h => h.symm) (fun h => h.symm)

/-- Ancestral overlap created only by outgoing arrows from B suffices for
    the first disjunct when treatment cannot reach the outcome. -/
theorem necessary_of_disjoint_a_y_ancestry_after_under_b {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∉ ancestors G {r 1})
    (hay : Disjoint (ancestors (under G {r 3}) {r 2})
      (ancestors (under G {r 3}) {r 1})) : C.Holds G r := by
  let H := under G {r 3}
  obtain ⟨rank, hrank⟩ := hG
  have hsub := sub_under_graph G (r 3)
  have hH : Acyclic H := ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have hvH : ValidAll H (F.map r) (r 0) (r 1) := fun card => (hv card).anti hsub
  have htyH : ¬ Reach H (r 0) (r 1) := fun p => hty ((reach_ana G).mp (reach_sub hsub p))
  have hh := necessary_no_shared_collider_sources H hH r hr hvH htyH hay
  have hs := dsep_given_cut_node G ⟨rank, hrank⟩ _ _ _
    (separation_after_collider_source_obstruction H _ _ _ hay hh)
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty,
    LawfulSingleton.insert_empty_eq]
  exact Or.inl ⟨hty, hs⟩

/-- If A reaches Y and B and Y have separate ancestries after cutting
    arrows out of A, validity forces the criterion. -/
theorem necessary_with_a_y_path_and_disjoint_b_y_after_a_cut {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hay : r 2 ∈ ancestors G {r 1})
    (hby : Disjoint (ancestors (under G {r 2}) {r 3})
      (ancestors (under G {r 2}) {r 1})) : C.Holds G r := by
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · exact necessary_when_t_reaches_y G hG r hr hv hty
  let a := r 2
  let b := r 3
  let H := under G {a}
  obtain ⟨rank, hrank⟩ := hG
  have hG : Acyclic G := ⟨rank, hrank⟩
  have hsubH := sub_under_graph G a
  have hH : Acyclic H := ⟨rank, fun i j hj => hrank i j (hsubH i hj)⟩
  have hvH : ValidAll H (F.map r) (r 0) (r 1) := fun card => (hv card).anti hsubH
  have htyH : r 0 ∉ ancestors H {r 1} := fun h => hty ((reach_ana G).mp
    (reach_sub hsubH (reachOfAncestor H h)))
  rcases marginal_collider_obstruction_swapped H hH r hr hvH htyH hby with hab | hse
  · by_cases hAB : r 2 ∈ ancestors G {r 3}
    · have hY : r 3 ∉ ancestors G {r 1} := by
        intro h
        have ph : Reach H (r 3) (r 1) := by
          rcases reach_under_or_via G a (reachOfAncestor G h) with p | ⟨p, _⟩
          · exact p
          · exact ((not_lt_of_ge (ancestor_rank_le hrank p))
              (ancestor_rank_lt hrank (reachOfAncestor G hAB) (hr.ne (by decide)))).elim
        exact no_ancestor_across_disjoint hby .refl ph
      have haY' : r 2 ∈ ancestors (bar G {r 3}) {r 1} :=
        (reach_ana _).mp (reach_avoids_b_of_nonancestor G (fun h => hY ((reach_ana _).mp h))
          (reachOfAncestor G hay))
      have hat := necessary_no_effect_treatment_mediator_separation G hG r hr hv hty haY'
      have hsep : DSep G {r 1} {r 3} {r 2} :=
        (dsep_given_cut_node G hG _ _ _ (dsep_given_third_of_disjoint_sides H _ _ _ hby hab.symm)).symm
      simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
        under_empty, LawfulSingleton.insert_empty_eq]
      exact Or.inr (Or.inl ⟨hty, dsep_of_disjoint_ancestors G _ _ hat, hsep⟩)
    · have habG := disjoint_ancestors_restore_outgoing hrank (Or.inl rfl)
        (Or.inr (fun p => hAB ((reach_ana _).mp p))) hab
      exact necessary_no_t_y_path_with_disjoint_a_b_ancestry G hG r hr hv hty habG
  · have ha : Disjoint (ancestors G {a}) (ancestors H {r 1}) := by
      apply disjoint_left.mpr
      intro q hqa hqy
      exact no_ancestor_across_disjoint hse
        (reach_after_removing_outgoing hrank (Or.inl rfl) (reachOfAncestor G hqa))
        (reachOfAncestor H hqy)
    exact necessary_with_a_y_path_and_separated_outcome_after_under_a G hG r hr hv hay ha hby

/-- Remaining ancestry conditions after applying the null-effect
    marginal identity and the conditional separation by B. -/
theorem necessary_remaining_after_marginalization {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hc : ¬ C.Holds G r) :
    r 0 ∉ ancestors G {r 1} ∧
    ¬ Disjoint (ancestors (under G {r 3}) {r 2}) (ancestors (under G {r 3}) {r 1}) ∧
    Disjoint (ancestors (under G {r 3}) {r 2}) (ancestors (under G {r 3}) {r 0}) ∧
    (r 2 ∈ ancestors G {r 1} →
      ¬ Disjoint (ancestors (under G {r 2}) {r 3}) (ancestors (under G {r 2}) {r 1})) := by
  have h := necessary_remaining_no_effect_configurations G hG r hr hv hc
  exact ⟨h.1, fun hd => hc (necessary_of_disjoint_a_y_ancestry_after_under_b G hG r hr hv h.1 hd),
    h.2.2.2.1, fun hp hd => hc (necessary_with_a_y_path_and_disjoint_b_y_after_a_cut G hG r hr hv hp hd)⟩

/-- If B reaches A but cannot reach Y, validity forces the criterion. -/
theorem necessary_when_b_reaches_a_but_not_y {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hba : r 3 ∈ ancestors G {r 2}) (hby : r 3 ∉ ancestors G {r 1}) :
    C.Holds G r := by
  classical
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · exact necessary_when_t_reaches_y G hG r hr hv hty
  by_contra hc
  have hh := necessary_remaining_after_marginalization G hG r hr hv hc
  let b := r 3
  let K := under G {b}
  obtain ⟨q, hqa, hqy⟩ := not_disjoint_iff.mp hh.2.1
  have qa : Reach K q (r 2) := reachOfAncestor K hqa
  have qy : Reach K q (r 1) := reachOfAncestor K hqy
  have hqb : q ≠ b := by
    intro e
    subst q
    exact hr.ne (by decide : (3 : Fin 4) ≠ 2) (reach_from_outgoing_cut G b (r 2) qa)
  let H := bar G {b}
  have hsub := sub_bar_graph G b
  obtain ⟨rank, hrank⟩ := hG
  have hH : Acyclic H := ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have hvH : ValidAll H (F.map r) (r 0) (r 1) := fun card => (hv card).anti hsub
  have htyH : r 0 ∉ ancestors H {r 1} := fun h => hty ((reach_ana G).mp
    (reach_sub hsub (reachOfAncestor H h)))
  have pBA : Reach H b (r 2) := reach_drop_incoming_of_acyclic hrank (reachOfAncestor G hba)
  have pQA : Reach H q (r 2) := reach_bar_of_reach_under G b (hr.ne (by decide)) qa
  have pQY : Reach H q (r 1) := reach_bar_of_reach_under G b (hr.ne (by decide)) qy
  have nQB : ¬ Reach H q b := fun h => hqb (reach_to_root_eq (by simp [H, bar]) h)
  have nBY : ¬ Reach H b (r 1) := fun p => hby ((reach_ana G).mp (reach_sub hsub p))
  let p : Fin 4 → Fin 4 := fun i => if i = 2 then 3 else if i = 3 then 2 else i
  have hp : Function.Injective p := by decide
  let r' := r ∘ p
  exact marginal_exclusive_sources_obstruction H hH r' (hr.comp hp)
    (fun M x => (marginal_shape_swap r r' rfl rfl rfl M.joint x).trans
      (marginal_shape_of_null_effect H hH r hr hvH htyH (fun _ => 2) M x))
    b q .refl pBA pQY pQA nBY nQB

/-- A reaching B while neither reaches Y, with B outside T's ancestry,
    forces the criterion under validity. -/
theorem necessary_when_a_reaches_b_but_not_y {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hab : r 2 ∈ ancestors G {r 3}) (hay : r 2 ∉ ancestors G {r 1})
    (hbt : r 3 ∉ ancestors G {r 0}) : C.Holds G r := by
  classical
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · exact necessary_when_t_reaches_y G hG r hr hv hty
  by_contra hc
  have hh := necessary_remaining_pairwise_ancestries G hG r hr hv hc
  let a := r 2
  let b := r 3
  let K := under G {a}
  have pAB := reachOfAncestor G hab
  have hby : b ∉ ancestors G {r 1} :=
    fun h => hay ((reach_ana G).mp (pAB.trans (reachOfAncestor G h)))
  obtain ⟨rank, hrank⟩ := hG
  have hG : Acyclic G := ⟨rank, hrank⟩
  have hba : b ∉ ancestors G {a} := fun h =>
    (not_lt_of_ge (ancestor_rank_le hrank (reachOfAncestor G h)))
      (ancestor_rank_lt hrank pAB (hr.ne (by decide)))
  have hat := (necessary_no_effect_of_b_outside_role_ancestry G hG r hr hv
    hbt hba hby hty).resolve_right hh.2.1
  have hbyK : Disjoint (ancestors K {b}) (ancestors K {r 1}) := by
    by_contra h
    obtain ⟨q, hqb, hqy⟩ := not_disjoint_iff.mp h
    have qb : Reach K q b := reachOfAncestor K hqb
    have qy : Reach K q (r 1) := reachOfAncestor K hqy
    have hqa : q ≠ a := by
      intro e
      subst q
      exact hr.ne (by decide : (2 : Fin 4) ≠ 3) (reach_from_outgoing_cut G a b qb)
    let H := bar G {a}
    have hsub := sub_bar_graph G a
    exact necessary_no_exclusive_collider_sources G H hG hsub r hr hv hty a q .refl
      (reach_drop_incoming_of_acyclic hrank pAB)
      (reach_bar_of_reach_under G a (hr.ne (by decide)) qy)
      (reach_bar_of_reach_under G a (hr.ne (by decide)) qb)
      (fun p => hay ((reach_ana G).mp (reach_sub hsub p)))
      (fun p => hqa (reach_to_root_eq (by simp [H, bar]) p))
  have hk := sub_under_graph G a
  have hK : Acyclic K := ⟨rank, fun i j hj => hrank i j (hk i hj)⟩
  have hvK : ValidAll K (F.map r) (r 0) (r 1) := fun card => (hv card).anti hk
  have htK : r 0 ∉ ancestors K {r 1} := fun h => hty ((reach_ana G).mp
    (reach_sub hk (reachOfAncestor K h)))
  have habK := (marginal_collider_obstruction_swapped K hK r hr hvK htK hbyK).resolve_right
    (fun hd => hh.2.1 (disjoint_ancestors_restore_outgoing hrank (Or.inl rfl)
      (Or.inr (fun p => hay ((reach_ana G).mp p))) hd))
  have hsep : DSep G {r 1} {b} {a} := (dsep_given_cut_node G hG _ _ _
    (dsep_given_third_of_disjoint_sides K _ _ _ hbyK habK.symm)).symm
  apply hc
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  exact Or.inr (Or.inl ⟨hty, dsep_of_disjoint_ancestors G _ _ hat, hsep⟩)

/-- Disjoint B and Y ancestry after cutting arrows out of A forces the
    criterion if B is outside T's ancestry. -/
theorem necessary_of_disjoint_b_y_ancestry_after_under_a {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hbt : r 3 ∉ ancestors G {r 0})
    (hby : Disjoint (ancestors (under G {r 2}) {r 3})
      (ancestors (under G {r 2}) {r 1})) : C.Holds G r := by
  by_cases hay : r 2 ∈ ancestors G {r 1}
  · exact necessary_with_a_y_path_and_disjoint_b_y_after_a_cut G hG r hr hv hay hby
  by_cases hab : r 2 ∈ ancestors G {r 3}
  · exact necessary_when_a_reaches_b_but_not_y G hG r hr hv hab hay hbt
  · obtain ⟨rank, hrank⟩ := hG
    have hd := disjoint_ancestors_restore_outgoing hrank
      (Or.inr (fun p => hab ((reach_ana G).mp p)))
      (Or.inr (fun p => hay ((reach_ana G).mp p))) hby
    exact necessary_with_disjoint_b_y_ancestry G ⟨rank, hrank⟩ r hr hv hd

/-- In the remaining cases, a directed T-to-B path forces marginal
    separation of T and A already in the original graph. -/
theorem necessary_remaining_treatment_ancestry {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hc : ¬ C.Holds G r) (htb : r 0 ∈ ancestors G {r 3}) :
    Disjoint (ancestors G {r 2}) (ancestors G {r 0}) := by
  have hh := necessary_remaining_after_marginalization G hG r hr hv hc
  have pTB := reachOfAncestor G htb
  have hBY : r 3 ∉ ancestors G {r 1} := fun h => hh.1
    ((reach_ana G).mp (pTB.trans (reachOfAncestor G h)))
  have nBA : ¬ Reach G (r 3) (r 2) := fun h => hc
    (necessary_when_b_reaches_a_but_not_y G hG r hr hv ((reach_ana G).mp h) hBY)
  obtain ⟨rank, hrank⟩ := hG
  have nBT : ¬ Reach G (r 3) (r 0) := fun h =>
    (not_lt_of_ge (ancestor_rank_le hrank h)) (ancestor_rank_lt hrank pTB (hr.ne (by decide)))
  exact disjoint_ancestors_restore_outgoing hrank (Or.inr nBA) (Or.inr nBT) hh.2.2.1

private noncomputable def asymmetricCopyModel {n : ℕ} (G : Graph (Fin n))
    (q a b : Fin n) (ε : ℝ) (hp : 0 < ε) (h1 : ε < 1) :
    Model G (fun _ => Fin 2) where
  cpt i x v :=
    let s := binarySignal G i x
    pathWeight (if i = q ∨ ((i = a ∨ i = b) ∧ s = false) then 1 / 2 else ε) s v
  local_ i x x' h := by
    have hs : binarySignal G i x = binarySignal G i x' := by
      unfold binarySignal
      congr 1
      apply propext
      exact exists_congr fun p => and_congr_right fun hp' => by rw [h p hp']
    rw [hs]
  pos i x v := by
    simp only [pathWeight_two]
    split_ifs <;> linarith
  norm i x := pathWeight_norm (Or.inr rfl) _ _

private theorem asymmetric_config_mass {n : ℕ} (G : Graph (Fin n))
    (q a b : Fin n) (S D : Finset (Fin n)) (ε : ℝ) (hp : 0 < ε) (h1 : ε < 1)
    (hs : S ⊆ D)
    (hD : ∀ i, i ∈ D ↔ i = q ∨ ((i = a ∨ i = b) ∧
      binarySignal G i (binaryConfig G S) = false)) :
    (1 / 2 : ℝ) ^ D.card * (1 - (n : ℝ) * ε) ≤
      (asymmetricCopyModel G q a b ε hp h1).joint (binaryConfig G S) := by
  classical
  let M := asymmetricCopyModel G q a b ε hp h1
  let w := binaryConfig G S
  let W := univ \ D
  have hDprod : (∏ i ∈ D, M.cpt i w (w i)) = (1 / 2 : ℝ) ^ D.card := by
    rw [← prod_const]
    apply prod_congr rfl
    intro i hi
    change pathWeight (if i = q ∨ ((i = a ∨ i = b) ∧ binarySignal G i w = false)
      then 1 / 2 else ε) (binarySignal G i w) (w i) = _
    rw [if_pos ((hD i).mp hi), pathWeight_two]
    split <;> norm_num
  have hWprod : 1 - (n : ℝ) * ε ≤ ∏ i ∈ W, M.cpt i w (w i) := by
    have hgood (i : Fin n) (hi : i ∈ W) : 1 - ε ≤ M.cpt i w (w i) := by
      have hiD := (mem_sdiff.mp hi).2
      have hv := binaryConfig_signal G ∅ S (notMem_empty i) (fun h => hiD (hs h))
      rw [bar_empty] at hv
      change 1 - ε ≤ pathWeight (if i = q ∨ ((i = a ∨ i = b) ∧ binarySignal G i w = false)
        then 1 / 2 else ε) (binarySignal G i w) (w i)
      rw [if_neg (fun h => hiD ((hD i).mpr h)), pathWeight_two, if_pos hv]
    have hc : (W.card : ℝ) ≤ n := by exact_mod_cast (show W.card ≤ n by simpa using card_le_univ W)
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right hc hp.le])
      (prod_lower W (fun i => M.cpt i w (w i)) hp.le h1.le hgood)
  change _ ≤ ∏ i, M.cpt i w (w i)
  rw [← prod_sdiff (subset_univ D), hDprod, mul_comm]
  exact mul_le_mul_of_nonneg_right hWprod (by positivity)

private theorem finite_event_mass_bounds {α ι : Type*} [DecidableEq α] [Fintype α]
    [Fintype ι] (P : α → ℝ) (z : ι → α) (hz : Function.Injective z)
    (w : ι → ℝ) (hP : ∀ a, 0 ≤ P a) (ht : ∑ a, P a = 1) (hw : ∑ i, w i = 1)
    (k : ℝ) (hb : ∀ i, k * w i ≤ P (z i)) (E : Finset α) :
    k * (∑ i ∈ univ.filter (fun i => z i ∈ E), w i) ≤ ∑ a ∈ E, P a ∧
    ∑ a ∈ E, P a ≤ 1 - k * (1 - ∑ i ∈ univ.filter (fun i => z i ∈ E), w i) := by
  classical
  have lower (D : Finset α) :
      k * (∑ i ∈ univ.filter (fun i => z i ∈ D), w i) ≤ ∑ a ∈ D, P a := by
    rw [mul_sum]
    refine (sum_le_sum (fun i _ => hb i)).trans ?_
    rw [← sum_image (fun i _ j _ h => hz h)]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => hP a)
    intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hi).2
  refine ⟨lower E, ?_⟩
  have hex := lower (univ \ E)
  have h₁ := sum_filter_add_sum_filter_not (s := (univ : Finset ι)) (fun i => z i ∈ E) w
  have h₂ := sum_sdiff (f := P) (subset_univ E)
  simp only [mem_sdiff, mem_univ, true_and] at hex
  rw [hw] at h₁
  rw [ht] at h₂
  have eq : (∑ i ∈ (univ.filter fun i => z i ∉ E), w i) =
      1 - ∑ i ∈ (univ.filter fun i => z i ∈ E), w i := by linarith
  rw [eq] at hex
  linarith

private theorem marginalShape_binary_sum {n : ℕ} (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (P : (Fin n → Fin 2) → ℝ) (x : Fin n → Fin 2) :
    (marginalShape.map r).eval P x =
      ∑ v : Fin 2, ∑ u : Fin 2,
        let z := Function.update (Function.update x (r 3) v) (r 2) u
        cond P {r 2} ∅ z * (cond P {r 3} ∅ z * cond P {r 1} {r 2, r 3} z) := by
  simp only [marginalShape, Term.map, Term.eval, image_insert, image_singleton, image_empty,
    List.map, List.prod_cons, List.prod_nil, mul_one]
  calc
    _ = ∑ w ∈ off {r 2, r 3} x, cond P {r 2} ∅ w *
        (cond P {r 3} ∅ w * cond P {r 1} {r 2, r 3} w) := by
      refine sum_congr ?_ fun w _ => rfl
      ext w
      simp only [off, mem_filter]
    _ = _ := by
      have hmem : r 2 ∉ ({r 3} : Finset (Fin n)) := by simpa using hr.ne (by decide : (2 : Fin 4) ≠ 3)
      have hS : off {r 3} x = off (insert (r 3) ∅) x := by simp
      rw [sum_off_insert hmem, hS, sum_off_insert (notMem_empty (r 3)), off_empty, sum_singleton]

private theorem role_margin_bounds {n : ℕ} (P : (Fin n → Fin 2) → ℝ)
    (z : Fin 5 → Fin n → Fin 2) (hz : Function.Injective z)
    (w : Fin 5 → ℝ) (hP : ∀ a, 0 ≤ P a) (ht : ∑ a, P a = 1) (hw : ∑ i, w i = 1)
    (k : ℝ) (hb : ∀ i, k * w i ≤ P (z i)) (S : Finset (Fin n)) (x : Fin n → Fin 2) :
    let p := ∑ i, if ∀ j ∈ S, z i j = x j then w i else 0
    k * p ≤ marg P S x ∧ marg P S x ≤ 1 - k * (1 - p) := by
  classical
  simpa only [marg, mem_filter, mem_univ, true_and, sum_filter] using
    finite_event_mass_bounds P z hz w hP ht hw k hb
      (univ.filter fun u => ∀ j ∈ S, u j = x j)

set_option maxHeartbeats 1800000 in
private theorem marginal_common_source_obstruction {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r)
    (hvalid : ∀ (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2),
      (marginalShape.map r).eval M.joint x = marg M.joint {r 1} x)
    (q : Fin n) (hq : G q = ∅) (pQA : Reach G q (r 2))
    (pQB : Reach G q (r 3)) (pQY : Reach G q (r 1))
    (nAB : ¬ Reach G (r 2) (r 3)) (nBA : ¬ Reach G (r 3) (r 2))
    (high : Bool) (pAY : Reach G (r 2) (r 1) ↔ high = true)
    (pBY : Reach G (r 3) (r 1) ↔ high = true) : False := by
  classical
  let a := r 2
  let b := r 3
  let y := r 1
  have hab : a ≠ b := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  have hqa : q ≠ a := fun h => nAB (by simpa [h] using pQB)
  have hqb : q ≠ b := fun h => nBA (by simpa [h] using pQA)
  obtain ⟨rank, hRank⟩ := hG
  have hG : Acyclic G := ⟨rank, hRank⟩
  let S : Fin 5 → Finset (Fin n) := ![∅, {a}, {b}, {a, b}, {q}]
  let z : Fin 5 → Fin n → Fin 2 := fun i => binaryConfig G (S i)
  have split2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have split5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  let A : Fin 5 → Fin 2 := ![0, 1, 0, 1, 1]
  let B : Fin 5 → Fin 2 := ![0, 0, 1, 1, 1]
  let Y : Fin 5 → Fin 2 := ![0, (if high then 1 else 0), (if high then 1 else 0),
    (if high then 1 else 0), 1]
  have ha (i : Fin 5) : z i a = A i := by
    rcases split5 i with rfl | rfl | rfl | rfl | rfl <;>
      simp [z, S, A, binaryConfig, activated, Relation.ReflTransGen.refl] <;> first | exact nBA | exact pQA
  have hb (i : Fin 5) : z i b = B i := by
    rcases split5 i with rfl | rfl | rfl | rfl | rfl <;>
      simp [z, S, B, binaryConfig, activated, Relation.ReflTransGen.refl] <;> first | exact nAB | exact pQB
  have hy (i : Fin 5) : z i y = Y i := by
    have pay : Reach G a y ↔ high = true := pAY
    have pby : Reach G b y ↔ high = true := pBY
    have pqy : Reach G q y := pQY
    rcases split5 i with rfl | rfl | rfl | rfl | rfl <;>
      simp [z, S, Y, binaryConfig, activated, pay, pby, pqy]
  have hq' (i : Fin 5) : z i q = (if i = 4 then 1 else 0) := by
    have hAq : ¬ Reach G a q := fun p => hqa ((reach_to_root_eq hq p).symm)
    have hBq : ¬ Reach G b q := fun p => hqb ((reach_to_root_eq hq p).symm)
    rcases split5 i with rfl | rfl | rfl | rfl | rfl <;> simp [z, S, binaryConfig, activated, hAq, hBq, Relation.ReflTransGen.refl] <;> decide
  have hz : Function.Injective z := by
    intro i j e
    have eA := (ha i).symm.trans ((congrFun e a).trans (ha j))
    have eB := (hb i).symm.trans ((congrFun e b).trans (hb j))
    have eQ := (hq' i).symm.trans ((congrFun e q).trans (hq' j))
    have h : ∀ i j, A i = A j → B i = B j →
        (if i = 4 then (1 : Fin 2) else 0) = (if j = 4 then 1 else 0) → i = j := by decide
    exact h i j eA eB eQ
  let w : Fin 5 → ℝ := ![1/8, 1/8, 1/8, 1/8, 1/2]
  have hw : ∑ i, w i = 1 := by norm_num [w, Fin.sum_univ_succ]
  let ε : ℝ := 1 / (1024 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := by positivity
  have hp : 0 < ε := by dsimp [ε]; positivity
  have h1 : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have he : (999/1000 : ℝ) ≤ 1 - n * ε := by
    have h : (n : ℝ) * ε ≤ 1/1000 := by
      dsimp [ε]
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    linarith
  let M := asymmetricCopyModel G q a b ε hp h1
  let P := M.joint
  have hP (x : Fin n → Fin 2) : 0 ≤ P x := prod_nonneg fun i _ => (M.pos i x (x i)).le
  have ht : ∑ x, P x = 1 := by
    change ∑ x, M.joint x = 1
    rw [← M.doJoint_empty (z 0), M.sum_doJoint hG]
  have hsEarly (i : Fin 5) (hi : i ≠ 4) : S i ⊆ {a, b} := by
    rcases split5 i with rfl | rfl | rfl | rfl | rfl <;> simp_all [S]
  have hsLate : S 4 = {q} := rfl
  have predEarly (i : Fin 5) (hi : i ≠ 4) (d : Fin n) (hd : d = a ∨ d = b) :
      binarySignal G d (z i) = false := by
    apply (binarySignal_false G d (z i)).mpr
    intro j hj hj'
    obtain ⟨s, hs, path⟩ := (binaryConfig_one G _ j).mp hj'
    have hss : s = a ∨ s = b := by simpa using hsEarly i hi hs
    rcases hss with rfl | rfl <;> rcases hd with rfl | rfl
    · exact (not_lt_of_ge (ancestor_rank_le hRank path)) (hRank _ _ hj)
    · exact nAB (path.tail hj)
    · exact nBA (path.tail hj)
    · exact (not_lt_of_ge (ancestor_rank_le hRank path)) (hRank _ _ hj)
  have predLate (d : Fin n) (hd : d = a ∨ d = b) : binarySignal G d (z 4) = true := by
    have hqD : q ≠ d := by rcases hd with rfl | rfl <;> assumption
    have hreach : Reach G q d := by rcases hd with rfl | rfl <;> assumption
    cases hreach with
    | refl => exact (hqD rfl).elim
    | tail path hedge =>
      exact (binarySignal_spec G _ _).mpr
        ⟨_, hedge, (binaryConfig_one _ _ _).mpr ⟨q, by simp [hsLate], path⟩⟩
  have hmass (i : Fin 5) : (999/1000 : ℝ) * w i ≤ P (z i) := by
    by_cases hi : i = 4
    · subst i
      have hh := asymmetric_config_mass G q a b (S 4) {q} ε hp h1
        (by simp [hsLate]) (fun d => by
          simp only [mem_singleton]
          exact ⟨Or.inl, fun e => e.elim id fun h => by
            have hfalse := h.2
            change binarySignal G d (z 4) = false at hfalse
            rw [predLate d h.1] at hfalse
            exact Bool.noConfusion hfalse⟩)
      simp only [card_singleton, pow_one] at hh
      change (999/1000 : ℝ) * (1/2) ≤ _
      linarith
    · have hh := asymmetric_config_mass G q a b (S i) {q, a, b} ε hp h1
        ((hsEarly i hi).trans (subset_insert _ _)) (fun d => by
          simp only [mem_insert, mem_singleton]
          exact ⟨fun h => h.elim Or.inl (fun h => Or.inr ⟨h, predEarly i hi d h⟩),
            fun h => h.imp_right And.left⟩)
      have hc : ({q, a, b} : Finset (Fin n)).card = 3 := by simp [card_insert_of_notMem, hqa, hqb, hab]
      rw [hc] at hh
      have hwi : w i = 1/8 := by
        rcases split5 i with rfl | rfl | rfl | rfl | rfl
        all_goals first | rfl | exact (hi rfl).elim
      rw [hwi]
      change _ ≤ (asymmetricCopyModel G q a b ε hp h1).joint (binaryConfig G (S i))
      linarith
  have margin := role_margin_bounds P z hz w hP ht hw (999/1000) hmass
  let val : Fin 2 := if high then 0 else 1
  let d : Fin 2 := if high then 0 else 1
  let x := Function.update (z 0) y val
  let za (v u : Fin 2) := Function.update (Function.update x b v) a u
  have xY : x y = val := Function.update_self _ _ _
  have zaA (v u : Fin 2) : za v u a = u := by simp [za]
  have zaB (v u : Fin 2) : za v u b = v := by simp [za, Function.update_of_ne hab.symm]
  have zaY (v u : Fin 2) : za v u y = val := by simp [za, Function.update_of_ne hya, Function.update_of_ne hyb, xY]
  have hmY := margin {y} x
  simp only [mem_singleton, forall_eq, hy, xY] at hmY
  have hmA (v u : Fin 2) := margin {a} (za v u)
  have hmB (v u : Fin 2) := margin {b} (za v u)
  have hmAB (v u : Fin 2) := margin {a, b} (za v u)
  have hmYAB (v u : Fin 2) := margin ({y} ∪ {a, b}) (za v u)
  simp only [mem_singleton, forall_eq, ha, zaA] at hmA
  simp only [mem_singleton, forall_eq, hb, zaB] at hmB
  have eventAB (i : Fin 5) (v u : Fin 2) :
      (∀ j ∈ ({a, b} : Finset (Fin n)), z i j = za v u j) ↔ A i = u ∧ B i = v := by
    simp [ha, hb, zaA, zaB]
  have eventYAB (i : Fin 5) (v u : Fin 2) :
      (∀ j ∈ ({y} ∪ {a, b} : Finset (Fin n)), z i j = za v u j) ↔
        Y i = val ∧ A i = u ∧ B i = v := by
    simp [ha, hb, hy, zaA, zaB, zaY, and_left_comm]
  simp only [eventAB] at hmAB
  simp only [eventYAB] at hmYAB
  have hun (s : Fin n) (zz : Fin n → Fin 2) : cond P {s} ∅ zz = marg P {s} zz := by
    simp [cond, marg_empty, ht]
  have hnon (v u : Fin 2) : 0 ≤ cond P {a} ∅ (za v u) * cond P {b} ∅ (za v u) :=
    mul_nonneg (cond_joint_nonneg M _ _ _) (cond_joint_nonneg M _ _ _)
  have hprod (v u : Fin 2) : cond P {a} ∅ (za v u) * cond P {b} ∅ (za v u) ≤ 1 := by
    exact (mul_le_mul (cond_joint_le_one M _ _ _) (cond_joint_le_one M _ _ _)
      (cond_joint_nonneg M _ _ _) (by norm_num : (0 : ℝ) ≤ 1)).trans (by norm_num)
  have hoff (v u : Fin 2) (hne : u ≠ d ∨ v ≠ d) :
      cond P {a} ∅ (za v u) * (cond P {b} ∅ (za v u) * cond P {y} {a, b} (za v u)) ≤ 1/100 := by
    have hden : (999/8000 : ℝ) ≤ marg P {a, b} (za v u) := by
      have h := (hmAB v u).1
      rcases split2 v with rfl | rfl <;> rcases split2 u with rfl | rfl <;> norm_num [A, B, w, Fin.sum_univ_succ] at h ⊢ <;> linarith
    have hnum : marg P ({y} ∪ {a, b}) (za v u) ≤ 1/1000 := by
      have h := (hmYAB v u).2
      cases high <;> rcases split2 v with rfl | rfl <;> rcases split2 u with rfl | rfl <;>
        norm_num [d] at hne
      all_goals
        norm_num [A, B, Y, val, w, Fin.sum_univ_succ] at h ⊢ <;> linarith
    have hcond : cond P {y} {a, b} (za v u) ≤ 1/100 := by
      apply (div_le_iff₀ (show 0 < marg P {a, b} (za v u) by linarith)).mpr
      linarith
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left hcond (hnon v u)).trans (by linarith [hprod v u])
  have heq := hvalid M x
  rw [marginalShape_binary_sum r hr, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at heq
  change _ = marg P {y} x at heq
  cases high
  · have hY := hmY.1
    norm_num [Y, val, w, Fin.sum_univ_succ] at hY
    have hA := (hmA 1 1).2
    have hB := (hmB 1 1).2
    rw [← hun] at hA hB
    norm_num [A, B, w, Fin.sum_univ_succ] at hA hB
    have hden := (hmAB 1 1).1
    have hnum := (hmYAB 1 1).2
    norm_num [A, B, Y, val, w, Fin.sum_univ_succ] at hden hnum
    have hc : cond P {y} {a, b} (za 1 1) ≤ 81/100 := by
      apply (div_le_iff₀ (show 0 < marg P {a, b} (za 1 1) by linarith)).mpr
      have hset : ({y} ∪ {a, b} : Finset (Fin n)) = {a, y, b} := by
        ext j
        simp [or_left_comm]
      rw [hset]
      calc
        _ ≤ (1001 / 2000 : ℝ) := hnum
        _ ≤ (81 / 100 : ℝ) * (999 / 1600) := by norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by norm_num)
    have hterm := mul_le_mul (show cond P {a} ∅ (za 1 1) ≤ 751/1000 by linarith)
      (mul_le_mul (show cond P {b} ∅ (za 1 1) ≤ 751/1000 by linarith) hc
        (cond_joint_nonneg M _ _ _) (by norm_num))
      (mul_nonneg (cond_joint_nonneg M _ _ _) (cond_joint_nonneg M _ _ _)) (by norm_num)
    change (_ + _) + (_ + _) = _ at heq
    linarith [hoff 0 0 (by left; decide), hoff 0 1 (by right; decide), hoff 1 0 (by left; decide)]
  · have hY := hmY.1
    norm_num [Y, val, w, Fin.sum_univ_succ] at hY
    have hA := (hmA 0 0).2
    have hB := (hmB 0 0).2
    rw [← hun] at hA hB
    norm_num [A, B, w, Fin.sum_univ_succ] at hA hB
    have hterm := mul_le_mul (show cond P {a} ∅ (za 0 0) ≤ 251/1000 by linarith)
      (mul_le_mul (show cond P {b} ∅ (za 0 0) ≤ 251/1000 by linarith)
        (cond_joint_le_one M {a, b} {y} (za 0 0))
        (cond_joint_nonneg M _ _ _) (by norm_num))
      (mul_nonneg (cond_joint_nonneg M _ _ _) (cond_joint_nonneg M _ _ _)) (by norm_num)
    change (_ + _) + (_ + _) = _ at heq
    linarith [hoff 0 1 (by left; decide), hoff 1 0 (by right; decide), hoff 1 1 (by left; decide)]

private theorem common_source_obstruction_of_null_effect {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∉ ancestors G {r 1})
    (q : Fin n) (pQA : Reach G q (r 2)) (pQB : Reach G q (r 3)) (pQY : Reach G q (r 1))
    (nAB : ¬ Reach G (r 2) (r 3)) (nBA : ¬ Reach G (r 3) (r 2))
    (high : Bool) (pAY : Reach G (r 2) (r 1) ↔ high = true)
    (pBY : Reach G (r 3) (r 1) ↔ high = true) : False := by
  obtain ⟨rank, hRank⟩ := hG
  let H := bar G {q}
  have hs := sub_bar_graph G q
  have hH : Acyclic H := ⟨rank, fun i j h => hRank i j (hs i h)⟩
  have htH : r 0 ∉ ancestors H {r 1} := fun h => hty ((reach_ana G).mp
    (reach_sub hs (reachOfAncestor H h)))
  have hpaths {s v : Fin n} (hqs : Reach G q s) (hne : q ≠ s) (p : Reach G s v) :
      Reach H s v := by
    induction p with
    | refl => exact .refl
    | @tail i j ps hp ih =>
      have hj : j ≠ q := by
        intro e
        have p : Reach G s q := by simpa [e] using ps.tail hp
        exact (not_lt_of_ge (ancestor_rank_le hRank p)) (ancestor_rank_lt hRank hqs hne)
      exact ih.tail (by simpa [H, bar, hj] using hp)
  have qa : r 2 ≠ q := fun h => nAB (by simpa [h] using pQB)
  have qb : r 3 ≠ q := fun h => nBA (by simpa [h] using pQA)
  exact marginal_common_source_obstruction H hH r hr
    (marginal_shape_of_null_effect H hH r hr (fun c => (hv c).anti hs) htH (fun _ => 2))
    q (by simp [H, bar])
    (reach_drop_incoming_of_acyclic hRank pQA) (reach_drop_incoming_of_acyclic hRank pQB)
    (reach_drop_incoming_of_acyclic hRank pQY) (fun h => nAB (reach_sub hs h))
    (fun h => nBA (reach_sub hs h)) high
    ⟨fun h => pAY.mp (reach_sub hs h), fun h => hpaths pQA qa.symm (pAY.mpr h)⟩
    ⟨fun h => pBY.mp (reach_sub hs h), fun h => hpaths pQB qb.symm (pBY.mpr h)⟩

private theorem separated_outcome_when_a_and_b_are_sinks {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∉ ancestors G {r 1})
    (ha : ∀ j, r 2 ∉ G j) (hb : ∀ j, r 3 ∉ G j)
    (hab : ¬ Disjoint (ancestors G {r 2}) (ancestors G {r 3})) :
    Disjoint (ancestors G {r 2}) (ancestors G {r 1}) ∧
    Disjoint (ancestors G {r 3}) (ancestors G {r 1}) := by
  classical
  have ends {i j : Fin 4} (hij : i ≠ j) (hout : ∀ k, r i ∉ G k) :
      ¬ Reach G (r i) (r j) := by
    intro h
    rcases h.cases_head with e | ⟨v, hv', _⟩
    · exact hr.ne hij e
    · exact hout v hv'
  have noTriple (q : Fin n) (pQA : Reach G q (r 2)) (pQB : Reach G q (r 3))
      (pQY : Reach G q (r 1)) : False :=
    common_source_obstruction_of_null_effect G hG r hr hv hty q pQA pQB pQY
      (ends (by decide) ha) (ends (by decide) hb) false
      (iff_of_false (ends (by decide) ha) (by decide))
      (iff_of_false (ends (by decide) hb) (by decide))
  by_cases hay : Disjoint (ancestors G {r 2}) (ancestors G {r 1})
  · have hd := marginal_collider_obstruction G hG r hr
      (marginal_shape_of_null_effect G hG r hr hv hty (fun _ => 2)) hay
    exact ⟨hay, (hd.resolve_left hab).symm⟩
  · by_cases hby : Disjoint (ancestors G {r 3}) (ancestors G {r 1})
    · exact False.elim ((marginal_collider_obstruction_swapped G hG r hr hv hty hby).elim hab hay)
    · obtain ⟨s, hsa, hsb⟩ := not_disjoint_iff.mp hab
      obtain ⟨q, hqb, hqy⟩ := not_disjoint_iff.mp hby
      have sa := reachOfAncestor G hsa
      have sb := reachOfAncestor G hsb
      have qb := reachOfAncestor G hqb
      have qy := reachOfAncestor G hqy
      exact False.elim (marginal_exclusive_sources_obstruction G hG r hr
        (marginal_shape_of_null_effect G hG r hr hv hty (fun _ => 2)) s q sa sb qy qb
        (noTriple s sa sb) (fun qa => noTriple q qa qb qy))

/-- Shared A and B ancestry that survives both outgoing-edge cuts can occur
    in the remaining cases only when both roles reach Y. -/
theorem necessary_both_reach_y_of_shared_ancestry_after_cuts {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hc : ¬ C.Holds G r)
    (hab : ¬ Disjoint (ancestors (under (under G {r 3}) {r 2}) {r 2})
      (ancestors (under (under G {r 3}) {r 2}) {r 3})) :
    Reach G (r 2) (r 1) ∧ Reach G (r 3) (r 1) := by
  classical
  have hn := necessary_remaining_after_marginalization G hG r hr hv hc
  let a := r 2
  let b := r 3
  let y := r 1
  let H := under G {b}
  let K := under H {a}
  have hsH := sub_under_graph G b
  have hsK := sub_under_graph H a
  have hs : K.Sub G := fun i j h => hsH i (hsK i h)
  obtain ⟨rank, hRank⟩ := hG
  have hG : Acyclic G := ⟨rank, hRank⟩
  have hK : Acyclic K := ⟨rank, fun i j h => hRank i j (hs i h)⟩
  have htK : r 0 ∉ ancestors K {y} := fun h => hn.1 ((reach_ana G).mp
    (reach_sub hs (reachOfAncestor K h)))
  have hsep := separated_outcome_when_a_and_b_are_sinks K hK r hr (fun c => (hv c).anti hs) htK
    (fun j h => (mem_sdiff.mp h).2 (mem_singleton_self _))
    (fun j h => (mem_sdiff.mp (hsK j h)).2 (mem_singleton_self _))
    hab
  have pAY : Reach G a y := by
    by_contra hnAY
    have h := disjoint_ancestors_restore_outgoing
      (fun i j h => hRank i j (hsH i h)) (Or.inl rfl)
      (Or.inr (fun p => hnAY (reach_sub hsH p))) hsep.1
    exact hn.2.1 h
  have pBY : Reach G b y := by
    by_contra hnBY
    rw [show K = under (under G {a}) {b} from under_singletons_commute G b a] at hsep
    have h := disjoint_ancestors_restore_outgoing
      (fun i j h => hRank i j (sub_under_graph G a i h)) (Or.inl rfl)
      (Or.inr (fun p => hnBY (reach_sub (sub_under_graph G a) p))) hsep.2
    exact hn.2.2.2 ((reach_ana G).mp pAY) h
  exact ⟨pAY, pBY⟩

/-- With no directed path between A and B, validity forces the criterion. -/
theorem necessary_when_a_and_b_incomparable {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (nAB : ¬ Reach G (r 2) (r 3)) (nBA : ¬ Reach G (r 3) (r 2)) : C.Holds G r := by
  classical
  by_contra hc
  have hn := necessary_remaining_after_marginalization G hG r hr hv hc
  have hn' := necessary_remaining_pairwise_ancestries G hG r hr hv hc
  let a := r 2
  let b := r 3
  let H := under G {b}
  let K := under H {a}
  have hsH := sub_under_graph G b
  obtain ⟨rank, hRank⟩ := hG
  have hG : Acyclic G := ⟨rank, hRank⟩
  obtain ⟨q, hqa, hqb⟩ := not_disjoint_iff.mp hn'.2.2.1
  have qa := reachOfAncestor G hqa
  have qb := reachOfAncestor G hqb
  have qaK : Reach K q a := reach_after_removing_outgoing
    (fun i j h => hRank i j (hsH i h)) (Or.inl rfl)
    (reach_after_removing_outgoing hRank (Or.inr nBA) qa)
  have qbK : Reach K q b := reach_after_removing_outgoing
    (fun i j h => hRank i j (hsH i h)) (Or.inr (fun p => nAB (reach_sub hsH p)))
    (reach_after_removing_outgoing hRank (Or.inl rfl) qb)
  obtain ⟨pAY, pBY⟩ := necessary_both_reach_y_of_shared_ancestry_after_cuts G hG r hr hv hc
    (fun h => no_ancestor_across_disjoint h qaK qbK)
  exact common_source_obstruction_of_null_effect G hG r hr hv hn.1 q qa qb (qa.trans pAY)
    nAB nBA true (iff_of_true pAY rfl) (iff_of_true pBY rfl)

/-- Any case left after the incomparability result has a directed path
    between A and B. The direction restricts which roles can be reached
    from A and B. -/
theorem necessary_remaining_directed_paths {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hc : ¬ C.Holds G r) :
    r 0 ∉ ancestors G {r 1} ∧
    ((r 2 ∈ ancestors G {r 3} ∧ (r 2 ∈ ancestors G {r 1} ∨ r 3 ∈ ancestors G {r 0})) ∨
      (r 3 ∈ ancestors G {r 2} ∧ r 3 ∈ ancestors G {r 1})) := by
  classical
  have hh := necessary_remaining_after_marginalization G hG r hr hv hc
  refine ⟨hh.1, ?_⟩
  by_cases hab : r 2 ∈ ancestors G {r 3}
  · refine Or.inl ⟨hab, ?_⟩
    by_cases hay : r 2 ∈ ancestors G {r 1}
    · exact Or.inl hay
    · right
      by_contra hbt
      exact hc (necessary_when_a_reaches_b_but_not_y G hG r hr hv hab hay hbt)
  · right
    have hba : r 3 ∈ ancestors G {r 2} := by
      by_contra hba
      exact hc (necessary_when_a_and_b_incomparable G hG r hr hv
        (fun p => hab ((reach_ana G).mp p)) (fun p => hba ((reach_ana G).mp p)))
    exact ⟨hba, by
      by_contra hby
      exact hc (necessary_when_b_reaches_a_but_not_y G hG r hr hv hba hby)⟩

private theorem sub_bar_pair {n : ℕ} (G : Graph (Fin n)) (u v : Fin n) :
    (bar G {u, v}).Sub G := by
  intro i j hj
  by_cases hi : i ∈ ({u, v} : Finset _)
  · simp [bar, hi] at hj
  · simpa [bar, hi] using hj

private theorem reach_bar_pair_to_parent {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hrank : ∀ i j, j ∈ G i → rank j < rank i)
    {u v : Fin n} (huv : u ≠ v) (p : Reach G u v) :
    ∃ k ∈ G v, Reach (bar G {u, v}) u k := by
  rcases p.cases_tail with e | ⟨k, huk, hk⟩
  · exact (huv e.symm).elim
  refine ⟨k, hk, ?_⟩
  have hvk : ¬ Reach G v k := fun h =>
    (not_lt_of_ge (ancestor_rank_le hrank h)) (hrank v k hk)
  clear p hk
  induction huk with
  | refl => exact .refl
  | @tail i j ps hp ih =>
    have hju : j ≠ u := fun e =>
      (not_lt_of_ge (ancestor_rank_le hrank ps)) (by simpa [e] using hrank j i hp)
    have hjv : j ≠ v := by
      intro e
      subst j
      exact hvk .refl
    exact (ih (fun p => hvk (p.tail hp))).tail (by simpa [bar, hju, hjv] using hp)

private theorem copy_pair_mass {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (u v : Fin n) (huv : u ≠ v) (pUV : Reach G u v) :
    ∃ M : Model G (fun _ => Fin 2),
    ∃ z : (Fin 2 × Fin 2) → Fin n → Fin 2,
      z = (fun e => binaryConfig (bar G {u,v}) (univ.filter fun i =>
        (i = u ∧ e.1 = 1) ∨ (i = v ∧ e.2 = 1))) ∧
      (∀ e, z e u = e.1) ∧ (∀ e, z e v = e.2) ∧
      ∀ e, (999 / 1000 : ℝ) * (if e.1 = e.2 then 3 / 8 else 1 / 8) ≤ M.joint (z e) := by
  classical
  obtain ⟨rank, hrank⟩ := hG
  let K := bar G {u,v}
  let D : Finset (Fin n) := {u,v}
  let S (e : Fin 2 × Fin 2) : Finset (Fin n) :=
    univ.filter fun i => (i = u ∧ e.1 = 1) ∨ (i = v ∧ e.2 = 1)
  let z (e : Fin 2 × Fin 2) := binaryConfig K (S e)
  have hS (e : Fin 2 × Fin 2) : S e ⊆ D := by
    intro i hi
    simp [S, D] at hi ⊢
    tauto
  have hu (e : Fin 2 × Fin 2) : z e u = e.1 := by
    apply (show ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b by decide)
    rw [binary_config_at_root (by simp [K, bar])]
    simp [S, huv]
  have hv (e : Fin 2 × Fin 2) : z e v = e.2 := by
    apply (show ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b by decide)
    rw [binary_config_at_root (by simp [K, bar])]
    simp [S, huv.symm]
  have sig (e : Fin 2 × Fin 2) : binarySignal G v (z e) = true ↔ e.1 = 1 := by
    rw [binarySignal_spec]
    constructor
    · rintro ⟨p, hp, hz⟩
      obtain ⟨s, hs, hp'⟩ := (binaryConfig_one K (S e) p).mp hz
      simp only [S, mem_filter, mem_univ, true_and] at hs
      rcases hs with ⟨rfl, hs⟩ | ⟨hs, _⟩
      · exact hs
      · exact ((not_lt_of_ge (ancestor_rank_le hrank
          (reach_sub (sub_bar_pair G u v) (show Reach K v p from hs ▸ hp')))) (hrank v p hp)).elim
    · intro he
      obtain ⟨k, hk, hk'⟩ := reach_bar_pair_to_parent hrank huv pUV
      exact ⟨k, hk, (binaryConfig_one _ _ _).mpr ⟨u, by simp [S, he], hk'⟩⟩
  let ε : ℝ := 1 / (1024 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := by positivity
  have he : 0 < ε := by dsimp [ε]; positivity
  have he' : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hsmall : (n : ℝ) * ε ≤ 1 / 1000 := by
    dsimp [ε]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  let η (i : Fin n) : ℝ := if i = u then 1/2 else if i = v then 1/4 else ε
  have hη (i : Fin n) : 0 < η i := by dsimp [η]; split_ifs <;> positivity
  have hη' (i : Fin n) : η i < 1 := by dsimp [η]; split_ifs <;> norm_num [he']
  let M := binaryCopyModel G η hη hη'
  refine ⟨M, z, rfl, hu, hv, ?_⟩
  intro e
  have hprod : (999 / 1000 : ℝ) ≤ ∏ i ∈ (univ \ D), M.cpt i (z e) (z e i) := by
    have hgood (i : Fin n) (hi : i ∈ univ \ D) : 1 - ε ≤ M.cpt i (z e) (z e i) := by
      have hiD := (mem_sdiff.mp hi).2
      have h := binaryConfig_signal G D (S e) hiD (fun h => hiD (hS e h))
      have hi' : i ≠ u ∧ i ≠ v := by simpa [D] using hiD
      change 1 - ε ≤ pathWeight (η i) (binarySignal G i (z e)) (z e i)
      rw [show η i = ε by simp [η, hi'.1, hi'.2], pathWeight_two, if_pos h]
    have hc : (((univ \ D : Finset (Fin n)).card : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (show (univ \ D : Finset (Fin n)).card ≤ n by simp [D, card_sdiff])
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right hc he.le])
      (prod_lower _ _ he.le he'.le hgood)
  have hspecial : (∏ i ∈ D, M.cpt i (z e) (z e i)) =
      (if e.1 = e.2 then 3/8 else 1/8 : ℝ) := by
    have hh : ∀ i : Fin 2, (if i = 1 then (1 : Fin 2) else 0) = i := by decide
    have hsig : (if binarySignal G v (z e) then (1 : Fin 2) else 0) = e.1 := by
      by_cases he : e.1 = 1
      · simp [(sig e).mpr he, he]
      · have hs : binarySignal G v (z e) ≠ true := fun h => he ((sig e).mp h)
        simpa [hs, he] using hh e.1
    rw [show D = {u,v} from rfl, prod_insert (by simpa using huv), prod_singleton]
    change pathWeight (η u) (binarySignal G u (z e)) (z e u) *
      pathWeight (η v) (binarySignal G v (z e)) (z e v) = _
    rw [pathWeight_two, pathWeight_two, hu, hv, hsig]
    simp only [η, if_pos rfl, if_neg huv.symm]
    by_cases heq : e.1 = e.2
    · simp [heq]
      split <;> norm_num
    · have hne : e.2 ≠ e.1 := Ne.symm heq
      simp [heq, hne]
      split <;> norm_num
  rw [Model.joint, ← prod_sdiff (subset_univ D), hspecial]
  exact mul_le_mul_of_nonneg_right hprod (by split <;> positivity)

private theorem pair_margin_bounds {n : ℕ} (P : (Fin n → Fin 2) → ℝ)
    (z : (Fin 2 × Fin 2) → Fin n → Fin 2) (hz : Function.Injective z)
    (hP : ∀ a, 0 ≤ P a) (ht : ∑ a, P a = 1)
    (hb : ∀ i, (999 / 1000 : ℝ) * (if i.1 = i.2 then 3 / 8 else 1 / 8) ≤ P (z i))
    (S : Finset (Fin n)) (x : Fin n → Fin 2) :
    let p := ∑ i : Fin 2 × Fin 2, if ∀ j ∈ S, z i j = x j then
      (if i.1 = i.2 then 3 / 8 else 1 / 8 : ℝ) else 0
    (999 / 1000 : ℝ) * p ≤ marg P S x ∧ marg P S x ≤ 1 - (999 / 1000) * (1 - p) := by
  classical
  let w (i : Fin 2 × Fin 2) : ℝ := if i.1 = i.2 then 3/8 else 1/8
  have hw : ∑ i, w i = 1 := by norm_num [w, Fintype.sum_prod_type, Fin.sum_univ_two]
  simpa only [marg, mem_filter, mem_univ, true_and, sum_filter, w] using
    finite_event_mass_bounds P z hz w hP ht hw (999/1000) hb
      (univ.filter fun u => ∀ j ∈ S, u j = x j)

set_option maxHeartbeats 1000000 in
private theorem marginal_pair_or_impossible {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r)
    (hvalid : ∀ (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2),
      (marginalShape.map r).eval M.joint x = marg M.joint {r 1} x)
    (M : Model G (fun _ => Fin 2)) (z : (Fin 2 × Fin 2) → Fin n → Fin 2)
    (ha : ∀ e, z e (r 2) = e.1) (hb : ∀ e, z e (r 3) = e.2)
    (hy : ∀ e, z e (r 1) = 0 ↔ e.1 = 0 ∧ e.2 = 0)
    (hzMass : ∀ e, (999 / 1000 : ℝ) * (if e.1 = e.2 then 3/8 else 1/8) ≤ M.joint (z e)) :
    False := by
  classical
  let a := r 2
  let b := r 3
  let y := r 1
  have hab : a ≠ b := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  change ∀ e, z e a = e.1 at ha
  change ∀ e, z e b = e.2 at hb
  change ∀ e, z e y = 0 ↔ e.1 = 0 ∧ e.2 = 0 at hy
  have hz : Function.Injective z := fun _ _ h => Prod.ext
    ((ha _).symm.trans ((congrFun h a).trans (ha _)))
    ((hb _).symm.trans ((congrFun h b).trans (hb _)))
  let P := M.joint
  let x := z (0,0)
  let xx (v u : Fin 2) := Function.update (Function.update x b v) a u
  have hxa (v u : Fin 2) : xx v u a = u := by simp [xx]
  have hxb (v u : Fin 2) : xx v u b = v := by simp [xx, hab.symm]
  have hxy (v u : Fin 2) : xx v u y = 0 := by
    simpa [xx, hya, hyb, x] using (hy (0,0)).mpr ⟨rfl,rfl⟩
  have ht : ∑ s, P s = 1 := by
    change ∑ s, M.joint s = 1
    rw [← M.doJoint_empty x, M.sum_doJoint hG]
  have hPn (s : Fin n → Fin 2) : 0 ≤ P s := prod_nonneg fun i _ => (M.pos i s (s i)).le
  have bounds := pair_margin_bounds P z hz hPn ht hzMass
  have hyMarg : (37 / 100 : ℝ) ≤ marg P {y} x := by
    have h := (bounds {y} x).1
    simp only [mem_singleton, forall_eq, show x y = 0 from (hy (0,0)).mpr ⟨rfl,rfl⟩, hy] at h
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    linarith
  have hund (i : Fin n) (s : Fin n → Fin 2) : cond P {i} ∅ s = marg P {i} s := by
    simp [cond, marg_empty, ht]
  have haMarg : cond P {a} ∅ (xx 0 0) ≤ (51 / 100 : ℝ) := by
    rw [hund]
    have h := (bounds {a} (xx 0 0)).2
    simp only [mem_singleton, forall_eq, ha, hxa] at h
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    linarith
  have hbMarg : cond P {b} ∅ (xx 0 0) ≤ (51 / 100 : ℝ) := by
    rw [hund]
    have h := (bounds {b} (xx 0 0)).2
    simp only [mem_singleton, forall_eq, hb, hxb] at h
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    linarith
  have hoff (v u : Fin 2) (hne : u ≠ 0 ∨ v ≠ 0) :
      cond P {y} {a,b} (xx v u) ≤ 1 / 100 := by
    have hden := (bounds {a,b} (xx v u)).1
    have hnum := (bounds (insert y {a,b}) (xx v u)).2
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ha, hb, hxa, hxb, hxy, hy] at hden hnum
    have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have hden' : (1/10 : ℝ) ≤ marg P {a,b} (xx v u) := by
      rcases hcases v with rfl | rfl <;> rcases hcases u with rfl | rfl <;>
        norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] at hden <;> linarith
    have hnum' : marg P (insert y {a,b}) (xx v u) ≤ 1/1000 := by
      rcases hcases v with rfl | rfl <;> rcases hcases u with rfl | rfl <;>
        norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] at hnum hne <;> linarith
    apply (div_le_iff₀ (show 0 < marg P {a,b} (xx v u) by linarith)).mpr
    rw [show ({y} ∪ {a,b} : Finset _) = insert y {a,b} from rfl]
    linarith
  have hzero : cond P {a} ∅ (xx 0 0) *
      (cond P {b} ∅ (xx 0 0) * cond P {y} {a,b} (xx 0 0)) ≤ 27 / 100 := by
    calc
      _ ≤ (51 / 100) * ((51 / 100) * 1) :=
        mul_le_mul haMarg (mul_le_mul hbMarg (cond_joint_le_one M _ _ _)
          (cond_joint_nonneg M _ _ _) (by norm_num))
          (mul_nonneg (cond_joint_nonneg M _ _ _) (cond_joint_nonneg M _ _ _)) (by norm_num)
      _ ≤ _ := by norm_num
  have hrest (v u : Fin 2) (hne : u ≠ 0 ∨ v ≠ 0) :
      cond P {a} ∅ (xx v u) *
      (cond P {b} ∅ (xx v u) * cond P {y} {a,b} (xx v u)) ≤ 1 / 100 := by
    calc
      _ ≤ 1 * (1 * (1 / 100)) :=
        mul_le_mul (cond_joint_le_one M _ _ _) (mul_le_mul (cond_joint_le_one M _ _ _)
          (hoff v u hne) (cond_joint_nonneg M _ _ _) (by norm_num))
          (mul_nonneg (cond_joint_nonneg M _ _ _) (cond_joint_nonneg M _ _ _)) (by norm_num)
      _ = _ := by ring
  have hh := hvalid M x
  rw [marginalShape_binary_sum r hr, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hh
  change (_ * (_ * _) + _ * (_ * _)) + (_ * (_ * _) + _ * (_ * _)) = marg P {y} x at hh
  change (cond P {a} ∅ (xx 0 0) * (cond P {b} ∅ (xx 0 0) * cond P {y} {a,b} (xx 0 0)) +
      cond P {a} ∅ (xx 0 1) * (cond P {b} ∅ (xx 0 1) * cond P {y} {a,b} (xx 0 1))) +
      (cond P {a} ∅ (xx 1 0) * (cond P {b} ∅ (xx 1 0) * cond P {y} {a,b} (xx 1 0)) +
      cond P {a} ∅ (xx 1 1) * (cond P {b} ∅ (xx 1 1) * cond P {y} {a,b} (xx 1 1))) =
      marg P {y} x at hh
  linarith [hrest 0 1 (by left; decide), hrest 1 0 (by right; decide), hrest 1 1 (by left; decide)]

private theorem bar_pair_eq {n : ℕ} (G : Graph (Fin n)) (u v : Fin n) :
    bar G {u,v} = bar (bar G {v}) {u} := by
  funext i
  by_cases hu : i = u <;> by_cases hv : i = v <;> simp [bar, hu, hv]

private theorem reach_pair_cut_of_under {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hrank : ∀ i j, j ∈ G i → rank j < rank i)
    {q v i : Fin n} (hvi : v ≠ i) (p : Reach (under G {v}) q i) :
    Reach (bar G {q,v}) q i := by
  rw [bar_pair_eq]
  exact reach_drop_incoming_of_acyclic
    (fun i j h => hrank i j (sub_bar_graph G v i h))
    (reach_bar_of_reach_under G v hvi.symm p)

private theorem reach_downstream_pair_cut {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hrank : ∀ i j, j ∈ G i → rank j < rank i)
    {q v i : Fin n} (hqv : q ≠ v) (pQV : Reach G q v) (pVI : Reach G v i) :
    Reach (bar G {q,v}) v i := by
  rw [bar_pair_eq]
  exact reach_cut_incoming_of_no_prefix (bar G {v})
    (reach_drop_incoming_of_acyclic hrank pVI)
    (fun h => (not_lt_of_ge (ancestor_rank_le hrank (reach_sub (sub_bar_graph G v) h)))
      (ancestor_rank_lt hrank pQV hqv))

private theorem config_pair_zero {n : ℕ} {G : Graph (Fin n)} {q v i : Fin n}
    (e : Fin 2 × Fin 2) :
    binaryConfig G (univ.filter fun j => (j = q ∧ e.1 = 1) ∨ (j = v ∧ e.2 = 1)) i = 0 ↔
      (Reach G q i → e.1 = 0) ∧ (Reach G v i → e.2 = 0) := by
  classical
  have h : ∀ i : Fin 2, i ≠ 1 ↔ i = 0 := by decide
  rw [binaryConfig_zero]
  simp only [activated, mem_filter, mem_univ, true_and]
  constructor
  · intro h0
    exact ⟨fun p => (h _).mp (fun h1 => h0 ⟨q, Or.inl ⟨rfl,h1⟩, p⟩),
      fun p => (h _).mp (fun h1 => h0 ⟨v, Or.inr ⟨rfl,h1⟩, p⟩)⟩
  · rintro ⟨h1,h2⟩ ⟨s, (⟨rfl, hs⟩ | ⟨rfl, hs⟩), p⟩
    · exact ((h _).mpr (h1 p)) hs
    · exact ((h _).mpr (h2 p)) hs

private theorem marginal_comparable_ancestors_obstruction {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r)
    (hvalid : ∀ (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2),
      (marginalShape.map r).eval M.joint x = marg M.joint {r 1} x)
    (pAB : Reach G (r 2) (r 3)) (pBY : Reach G (r 3) (r 1))
    (q : Fin n) (pQA : Reach (under G {r 3}) q (r 2))
    (pQY : Reach (under G {r 3}) q (r 1)) : False := by
  classical
  let a := r 2
  let b := r 3
  let y := r 1
  have hba : b ≠ a := hr.ne (by decide)
  have hby : b ≠ y := hr.ne (by decide)
  obtain ⟨rank, hrank⟩ := hG
  have hqb : q ≠ b := by
    intro he
    have h : Reach (under G {b}) b a := by simpa only [he] using pQA
    exact hba (reach_from_outgoing_cut G b a h)
  have pQB : Reach G q b := (reach_sub (sub_under_graph G b) pQA).trans pAB
  let K := bar G {q,b}
  have aP : Reach K q a := reach_pair_cut_of_under (q := q) (v := b) hrank hba pQA
  have yP : Reach K q y := reach_pair_cut_of_under (q := q) (v := b) hrank hby pQY
  have yQ : Reach K b y := reach_downstream_pair_cut hrank hqb pQB pBY
  have aQ : ¬ Reach K b a := fun p =>
    (not_lt_of_ge (ancestor_rank_le hrank (reach_sub (sub_bar_pair G q b) p)))
      (ancestor_rank_lt hrank pAB hba.symm)
  obtain ⟨M,z,hz,_,hb,hm⟩ := copy_pair_mass G ⟨rank,hrank⟩ q b hqb pQB
  refine marginal_pair_or_impossible G ⟨rank,hrank⟩ r hr hvalid M z ?_ hb ?_ hm
  · intro e
    apply (show ∀ i j : Fin 2, (i = 0 ↔ j = 0) → i = j by decide)
    rw [hz, config_pair_zero]
    change ((Reach K q a → e.1 = 0) ∧ (Reach K b a → e.2 = 0)) ↔ _
    simp [aP, aQ]
  · intro e
    rw [hz, config_pair_zero]
    change ((Reach K q y → e.1 = 0) ∧ (Reach K b y → e.2 = 0)) ↔ _
    simp [yP, yQ]

/-- When treatment cannot reach the outcome, validity excludes an ordered pair
    of ancestors of the outcome with a common cause of the upstream role and
    the outcome surviving the downstream role's outgoing-edge cut. -/
theorem necessary_no_comparable_outcome_ancestors {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∉ ancestors G {r 1}) :
    (Reach G (r 2) (r 3) → Reach G (r 3) (r 1) →
      Disjoint (ancestors (under G {r 3}) {r 2}) (ancestors (under G {r 3}) {r 1})) ∧
    (Reach G (r 3) (r 2) → Reach G (r 2) (r 1) →
      Disjoint (ancestors (under G {r 2}) {r 3}) (ancestors (under G {r 2}) {r 1})) := by
  classical
  have hm := marginal_shape_of_null_effect G hG r hr hv hty (fun _ => 2)
  constructor
  · intro pAB pBY
    apply disjoint_left.mpr
    intro q hqa hqy
    exact marginal_comparable_ancestors_obstruction G hG r hr hm pAB pBY q
      (reachOfAncestor _ hqa) (reachOfAncestor _ hqy)
  · intro pBA pAY
    apply disjoint_left.mpr
    intro q hqb hqy
    let p : Fin 4 → Fin 4 := fun i => if i = 2 then 3 else if i = 3 then 2 else i
    have hp : Function.Injective p := by decide
    let r' := r ∘ p
    exact marginal_comparable_ancestors_obstruction G hG r' (hr.comp hp)
      (fun M x => (marginal_shape_swap r r' rfl rfl rfl M.joint x).trans (hm M x))
      pBA pAY q (reachOfAncestor _ hqb) (reachOfAncestor _ hqy)

/-- Validity implies the criterion if the outcome is a descendant of the
    downstream member of a comparable A and B pair. -/
theorem necessary_when_downstream_role_reaches_outcome {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hp : (Reach G (r 2) (r 3) ∧ Reach G (r 3) (r 1)) ∨
      (Reach G (r 3) (r 2) ∧ Reach G (r 2) (r 1))) : C.Holds G r := by
  by_contra hc
  have hn := necessary_remaining_after_marginalization G hG r hr hv hc
  obtain ⟨ha,hb⟩ := necessary_no_comparable_outcome_ancestors G hG r hr hv hn.1
  rcases hp with ⟨pAB,pBY⟩ | ⟨pBA,pAY⟩
  · exact hn.2.1 (ha pAB pBY)
  · exact hn.2.2.2 ((reach_ana G).mp pAY) (hb pBA pAY)

private theorem shape_binary_sum {n : ℕ} (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (P : (Fin n → Fin 2) → ℝ) (x : Fin n → Fin 2) :
    (F.map r).eval P x =
      ∑ v : Fin 2, ∑ u : Fin 2,
        let z := Function.update (Function.update x (r 3) v) (r 2) u
        cond P {r 2} {r 0} z * (cond P {r 3} ∅ z * cond P {r 1} {r 2, r 3} z) := by
  simp only [F, Term.map, Term.eval, image_insert, image_singleton, image_empty,
    List.map, List.prod_cons, List.prod_nil, mul_one]
  calc
    _ = ∑ w ∈ off {r 2, r 3} x, cond P {r 2} {r 0} w *
        (cond P {r 3} ∅ w * cond P {r 1} {r 2, r 3} w) := by
      refine sum_congr ?_ fun w _ => rfl
      ext w
      simp only [off, mem_filter]
    _ = _ := by
      have hmem : r 2 ∉ ({r 3} : Finset (Fin n)) := by simpa using hr.ne (by decide : (2 : Fin 4) ≠ 3)
      have hS : off {r 3} x = off (insert (r 3) ∅) x := by simp
      rw [sum_off_insert hmem, hS, sum_off_insert (notMem_empty (r 3)), off_empty, sum_singleton]

set_option maxHeartbeats 1000000 in
private theorem conditional_pair_copy_obstruction {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∉ ancestors G {r 1})
    (M : Model G (fun _ => Fin 2)) (z : (Fin 2 × Fin 2) → Fin n → Fin 2)
    (ha : ∀ e, z e (r 2) = e.1) (hb : ∀ e, z e (r 3) = e.2)
    (hy : ∀ e, z e (r 1) = e.1)
    (ht0 : z (0,0) (r 0) = 0) (ht1 : ∀ e, e.2 = 1 → z e (r 0) = 1)
    (hm : ∀ e, (999 / 1000 : ℝ) * (if e.1 = e.2 then 3/8 else 1/8) ≤ M.joint (z e)) :
    False := by
  classical
  let t := r 0
  let a := r 2
  let b := r 3
  let y := r 1
  change ∀ e, z e a = e.1 at ha
  change ∀ e, z e b = e.2 at hb
  change ∀ e, z e y = e.1 at hy
  change z (0,0) t = 0 at ht0
  change ∀ e, e.2 = 1 → z e t = 1 at ht1
  have hab : a ≠ b := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  have hta : t ≠ a := hr.ne (by decide)
  have htb : t ≠ b := hr.ne (by decide)
  have hty' : t ≠ y := hr.ne (by decide)
  have hz : Function.Injective z := fun _ _ h => Prod.ext
    ((ha _).symm.trans ((congrFun h a).trans (ha _)))
    ((hb _).symm.trans ((congrFun h b).trans (hb _)))
  let P := M.joint
  let x := Function.update (z (0,0)) y 1
  let xx (v u : Fin 2) := Function.update (Function.update x b v) a u
  have hxa (v u : Fin 2) : xx v u a = u := by simp [xx]
  have hxb (v u : Fin 2) : xx v u b = v := by simp [xx, hab.symm]
  have hxy (v u : Fin 2) : xx v u y = 1 := by simp [xx, x, hya, hyb]
  have hxt (v u : Fin 2) : xx v u t = 0 := by simp [xx, x, hta, htb, hty', ht0]
  have ht : ∑ s, P s = 1 := by
    change ∑ s, M.joint s = 1
    rw [← M.doJoint_empty x, M.sum_doJoint hG]
  have hPn (s : Fin n → Fin 2) : 0 ≤ P s := prod_nonneg fun i _ => (M.pos i s (s i)).le
  have bounds := pair_margin_bounds P z hz hPn ht hm
  have hyMarg : (49 / 100 : ℝ) ≤ marg P {y} x := by
    have h := (bounds {y} x).1
    simp only [mem_singleton, forall_eq, show x y = 1 by simp [x], hy] at h
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    linarith
  have hund (i : Fin n) (s : Fin n → Fin 2) : cond P {i} ∅ s = marg P {i} s := by
    simp [cond, marg_empty, ht]
  have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  have hbMarg (v u : Fin 2) : cond P {b} ∅ (xx v u) ≤ (51 / 100 : ℝ) := by
    rw [hund]
    have h := (bounds {b} (xx v u)).2
    simp only [mem_singleton, forall_eq, hb, hxb] at h
    rcases hcases v with rfl | rfl <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] at h <;> linarith
  have htMarg (v : Fin 2) : cond P {a} {t} (xx v 1) ≤ (35 / 100 : ℝ) := by
    have hden : 999 / 1000 * (3 / 8 : ℝ) ≤ marg P {t} (xx v 1) := by
      exact (by simpa using hm (0,0) :
        999 / 1000 * (3 / 8 : ℝ) ≤ M.joint (z (0,0))).trans
        (binary_marg_mass M (by simp [hxt, ht0]))
    have hnum := (bounds ({a} ∪ {t}) (xx v 1)).2
    simp only [singleton_union, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ha, hxa, hxt] at hnum
    have h01 : z (1,1) t = 1 := ht1 (1,1) rfl
    have hnum' : marg P ({a} ∪ {t}) (xx v 1) ≤ (126 / 1000 : ℝ) := by
      rw [singleton_union]
      rcases hcases (z (1,0) t) with h | h <;>
        norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, h01, h] at hnum <;> linarith
    exact (div_le_iff₀ (show 0 < marg P {t} (xx v 1) by linarith)).mpr (by linarith)
  have hyCond (v : Fin 2) : cond P {y} {a,b} (xx v 0) ≤ 1/100 := by
    have hden := (bounds {a,b} (xx v 0)).1
    have hnum := (bounds ({y} ∪ {a,b}) (xx v 0)).2
    simp only [singleton_union, mem_insert, mem_singleton, forall_eq_or_imp,
      forall_eq, ha, hb, hxa, hxb, hxy, hy] at hden hnum
    have hden' : (1 / 10 : ℝ) ≤ marg P {a,b} (xx v 0) := by
      rcases hcases v with rfl | rfl <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] at hden <;> linarith
    have hnum' : marg P ({y} ∪ {a,b}) (xx v 0) ≤ (1/1000 : ℝ) := by
      rw [singleton_union]
      rcases hcases v with rfl | rfl <;> norm_num [Fintype.sum_prod_type, Fin.sum_univ_two] at hnum <;> linarith
    exact (div_le_iff₀ (show 0 < marg P {a,b} (xx v 0) by linarith)).mpr (by linarith)
  have hR0 (v : Fin 2) : cond P {a} {t} (xx v 0) *
      (cond P {b} ∅ (xx v 0) * cond P {y} {a,b} (xx v 0)) ≤ 1 / 100 := by
    calc
      _ ≤ 1 * (1 * (1 / 100)) :=
        mul_le_mul (cond_joint_le_one M _ _ _) (mul_le_mul (cond_joint_le_one M _ _ _)
          (hyCond v) (cond_joint_nonneg M _ _ _) (by norm_num))
          (mul_nonneg (cond_joint_nonneg M _ _ _) (cond_joint_nonneg M _ _ _)) (by norm_num)
      _ = _ := by ring
  have hR1 (v : Fin 2) : cond P {a} {t} (xx v 1) *
      (cond P {b} ∅ (xx v 1) * cond P {y} {a,b} (xx v 1)) ≤ 18 / 100 := by
    calc
      _ ≤ (35 / 100) * ((51 / 100) * 1) :=
        mul_le_mul (htMarg v) (mul_le_mul (hbMarg v 1) (cond_joint_le_one M _ _ _)
          (cond_joint_nonneg M _ _ _) (by norm_num))
          (mul_nonneg (cond_joint_nonneg M _ _ _) (cond_joint_nonneg M _ _ _)) (by norm_num)
      _ ≤ _ := by norm_num
  have hh := hv (fun _ => 2) M x
  rw [effect_eq_margin_of_no_ancestor M hG _ _ hty, shape_binary_sum r hr,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hh
  change (cond P {a} {t} (xx 0 0) * (cond P {b} ∅ (xx 0 0) * cond P {y} {a,b} (xx 0 0)) +
      cond P {a} {t} (xx 0 1) * (cond P {b} ∅ (xx 0 1) * cond P {y} {a,b} (xx 0 1))) +
      (cond P {a} {t} (xx 1 0) * (cond P {b} ∅ (xx 1 0) * cond P {y} {a,b} (xx 1 0)) +
      cond P {a} {t} (xx 1 1) * (cond P {b} ∅ (xx 1 1) * cond P {y} {a,b} (xx 1 1))) =
      marg P {y} x at hh
  linarith [hR0 0, hR0 1, hR1 0, hR1 1]

/-- If A reaches B and B reaches T while A cannot reach Y, validity forces
    the criterion. -/
theorem necessary_when_t_is_downstream_of_b_and_a {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (pAB : Reach G (r 2) (r 3)) (pBT : Reach G (r 3) (r 0))
    (nAY : ¬ Reach G (r 2) (r 1)) : C.Holds G r := by
  classical
  by_contra hc
  have hn := necessary_remaining_after_marginalization G hG r hr hv hc
  let t := r 0
  let a := r 2
  let b := r 3
  let y := r 1
  have hba : b ≠ a := hr.ne (by decide)
  have hby : b ≠ y := hr.ne (by decide)
  obtain ⟨q,hqa,hqy⟩ := not_disjoint_iff.mp hn.2.1
  have pQA : Reach (under G {b}) q a := reachOfAncestor _ hqa
  have pQY : Reach (under G {b}) q y := reachOfAncestor _ hqy
  obtain ⟨rank,hrank⟩ := hG
  have hqb : q ≠ b := by
    intro he
    have h : Reach (under G {b}) b a := by simpa only [he] using pQA
    exact hba (reach_from_outgoing_cut G b a h)
  have pQB : Reach G q b := (reach_sub (sub_under_graph G b) pQA).trans pAB
  let K := bar G {q,b}
  have aP : Reach K q a := reach_pair_cut_of_under (q := q) (v := b) hrank hba pQA
  have yP : Reach K q y := reach_pair_cut_of_under (q := q) (v := b) hrank hby pQY
  have tQ : Reach K b t := reach_downstream_pair_cut hrank hqb pQB pBT
  have aQ : ¬ Reach K b a := fun p =>
    (not_lt_of_ge (ancestor_rank_le hrank (reach_sub (sub_bar_pair G q b) p)))
      (ancestor_rank_lt hrank pAB hba.symm)
  have yQ : ¬ Reach K b y := fun p => nAY (pAB.trans (reach_sub (sub_bar_pair G q b) p))
  obtain ⟨M,z,hz,_,hb,hm⟩ := copy_pair_mass G ⟨rank,hrank⟩ q b hqb pQB
  refine conditional_pair_copy_obstruction G ⟨rank,hrank⟩ r hr hv hn.1 M z ?_ hb ?_ ?_ ?_ hm
  · intro e
    apply (show ∀ i j : Fin 2, (i = 0 ↔ j = 0) → i = j by decide)
    rw [hz, config_pair_zero]
    change ((Reach K q a → e.1 = 0) ∧ (Reach K b a → e.2 = 0)) ↔ _
    simp [aP,aQ]
  · intro e
    apply (show ∀ i j : Fin 2, (i = 0 ↔ j = 0) → i = j by decide)
    rw [hz, config_pair_zero]
    change ((Reach K q y → e.1 = 0) ∧ (Reach K b y → e.2 = 0)) ↔ _
    simp [yP,yQ]
  · rw [hz, config_pair_zero]
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · intro e he
    apply (show ∀ a : Fin 2, a ≠ 0 → a = 1 by decide)
    intro he0
    rw [hz, config_pair_zero] at he0
    exact (by decide : (1 : Fin 2) ≠ 0) (he.symm.trans (he0.2 tQ))

private abbrev CopyTriple := Fin 2 × Fin 2 × Fin 2

private noncomputable def tripleWeights (c b : Bool) (e : CopyTriple) : ℝ :=
  (if e.2.1 = (if c then e.1 else 0) then 3 else 1) *
  (if e.2.1 = 1 ∨ (b = true ∧ e.1 = 1) then
    (if e.2.2 = 1 then 6 else 2) else (if e.2.2 = 1 then 1 else 7)) / 64

private noncomputable def tripleLow (p : ℝ) : ℝ := (9999/10000) * p

private noncomputable def tripleHigh (p : ℝ) : ℝ := 1 - tripleLow (1-p)

private noncomputable def tripleProb (c b : Bool) (P : CopyTriple → Prop)
    [DecidablePred P] : ℝ := ∑ e, if P e then tripleWeights c b e else 0

private theorem tripleMassSum (c b : Bool) : ∑ e, tripleWeights c b e = 1 := by
  cases c <;> cases b <;> norm_num [tripleWeights, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem tripleNumerical (c b a : Bool) (h : c = true ∨ (a = true ∧ b = true)) :
    ∑ v : Fin 2, ∑ u : Fin 2,
      tripleHigh (tripleProb c b (fun e => e.1 = u)) *
      (tripleHigh (tripleProb c b (fun e => e.2.2 = v)) *
        (tripleHigh (tripleProb c b (fun e => (e.2.1 = 0 ∧ (a = true → e.1 = 0)) ∧ e.1 = u ∧ e.2.2 = v)) /
        tripleLow (tripleProb c b (fun e => e.1 = u ∧ e.2.2 = v)))) <
      tripleLow (tripleProb c b (fun e => e.2.1 = 0 ∧ (a = true → e.1 = 0))) := by
  cases c <;> cases b <;> cases a <;> simp at h <;>
    norm_num [tripleHigh, tripleLow, tripleProb, tripleWeights, Fintype.sum_prod_type,
      Fin.sum_univ_two]

private theorem tripleCellPos (c b : Bool) (v u : Fin 2) :
    0 < tripleLow (tripleProb c b (fun e => e.1 = u ∧ e.2.2 = v)) := by
  have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  cases c <;> cases b <;> rcases hcases v with rfl | rfl <;> rcases hcases u with rfl | rfl <;>
    norm_num [tripleLow, tripleProb, tripleWeights, Fintype.sum_prod_type, Fin.sum_univ_two]

set_option maxHeartbeats 1300000 in
private theorem marginal_triple_impossible {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r)
    (hvalid : ∀ (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2),
      (marginalShape.map r).eval M.joint x = marg M.joint {r 1} x)
    (c b a : Bool) (h : c = true ∨ (a = true ∧ b = true))
    (M : Model G (fun _ => Fin 2)) (z : CopyTriple → Fin n → Fin 2)
    (hz : Function.Injective z) (ha : ∀ e, z e (r 2) = e.1)
    (hb : ∀ e, z e (r 3) = e.2.2)
    (hy : ∀ e, z e (r 1) = 0 ↔ e.2.1 = 0 ∧ (a = true → e.1 = 0))
    (hm : ∀ e, tripleLow (tripleWeights c b e) ≤ M.joint (z e)) : False := by
  classical
  let A := r 2
  let B := r 3
  let Y := r 1
  change ∀ e, z e A = e.1 at ha
  change ∀ e, z e B = e.2.2 at hb
  change ∀ e, z e Y = 0 ↔ _ at hy
  let P := M.joint
  let x := z (0,0,0)
  let xx (v u : Fin 2) := Function.update (Function.update x B v) A u
  have hab : A ≠ B := hr.ne (by decide)
  have hya : Y ≠ A := hr.ne (by decide)
  have hyb : Y ≠ B := hr.ne (by decide)
  have hxa (v u : Fin 2) : xx v u A = u := by simp [xx]
  have hxb (v u : Fin 2) : xx v u B = v := by simp [xx, hab.symm]
  have hy0 : x Y = 0 := (hy _).mpr ⟨rfl,fun _ => rfl⟩
  have hxy (v u : Fin 2) : xx v u Y = 0 := by simp [xx, hya, hyb, hy0]
  have ht : ∑ s, P s = 1 := by
    change ∑ s, M.joint s = 1
    rw [← M.doJoint_empty x, M.sum_doJoint hG]
  have hPn (s : Fin n → Fin 2) : 0 ≤ P s := prod_nonneg fun i _ => (M.pos i s (s i)).le
  have bounds (S : Finset (Fin n)) (x' : Fin n → Fin 2) :
      tripleLow (tripleProb c b (fun e => ∀ j ∈ S, z e j = x' j)) ≤ marg P S x' ∧
      marg P S x' ≤ tripleHigh (tripleProb c b (fun e => ∀ j ∈ S, z e j = x' j)) := by
    simpa only [marg, mem_filter, mem_univ, true_and, sum_filter, tripleLow, tripleHigh,
      tripleProb] using finite_event_mass_bounds P z hz (tripleWeights c b) hPn ht
        (tripleMassSum c b) (9999/10000) hm (univ.filter fun s => ∀ j ∈ S, s j = x' j)
  have hY : tripleLow (tripleProb c b (fun e => e.2.1 = 0 ∧ (a = true → e.1 = 0))) ≤ marg P {Y} x := by
    simpa only [mem_singleton, forall_eq, hy0, hy] using (bounds {Y} x).1
  have hund (i : Fin n) (s : Fin n → Fin 2) : cond P {i} ∅ s = marg P {i} s := by
    simp [cond, marg_empty, ht]
  have hA (v u : Fin 2) : cond P {A} ∅ (xx v u) ≤ tripleHigh (tripleProb c b (fun e => e.1 = u)) := by
    simpa only [hund, mem_singleton, forall_eq, ha, hxa] using (bounds {A} (xx v u)).2
  have hB (v u : Fin 2) : cond P {B} ∅ (xx v u) ≤ tripleHigh (tripleProb c b (fun e => e.2.2 = v)) := by
    simpa only [hund, mem_singleton, forall_eq, hb, hxb] using (bounds {B} (xx v u)).2
  have hC (v u : Fin 2) : cond P {Y} {A,B} (xx v u) ≤
      tripleHigh (tripleProb c b (fun e => (e.2.1 = 0 ∧ (a = true → e.1 = 0)) ∧ e.1 = u ∧ e.2.2 = v)) /
      tripleLow (tripleProb c b (fun e => e.1 = u ∧ e.2.2 = v)) := by
    have hd := tripleCellPos c b v u
    have hden : tripleLow (tripleProb c b (fun e => e.1 = u ∧ e.2.2 = v)) ≤ marg P {A,B} (xx v u) := by
      simpa only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ha, hb, hxa, hxb] using
        (bounds {A,B} (xx v u)).1
    have hnum : marg P ({Y} ∪ {A,B}) (xx v u) ≤
      tripleHigh (tripleProb c b (fun e => (e.2.1 = 0 ∧ (a = true → e.1 = 0)) ∧ e.1 = u ∧ e.2.2 = v)) := by
      change marg P (insert Y {A,B}) (xx v u) ≤ _
      simpa only [mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, ha, hb, hxa, hxb, hxy, hy] using
        (bounds (insert Y {A,B}) (xx v u)).2
    exact div_le_div₀ ((Finset.sum_nonneg fun s _ => hPn s).trans hnum) hnum hd hden
  have hform := hvalid M x
  rw [marginalShape_binary_sum r hr] at hform
  change (∑ v : Fin 2, ∑ u : Fin 2, cond P {A} ∅ (xx v u) *
    (cond P {B} ∅ (xx v u) * cond P {Y} {A,B} (xx v u))) = marg P {Y} x at hform
  rw [← hform] at hY
  have hle := sum_le_sum (s := (univ : Finset (Fin 2))) fun v _ =>
    sum_le_sum (s := (univ : Finset (Fin 2))) fun u _ =>
      mul_le_mul (hA v u) (mul_le_mul (hB v u) (hC v u)
        (cond_joint_nonneg M _ _ _) ((cond_joint_nonneg M _ _ _).trans (hB v u)))
        (mul_nonneg (cond_joint_nonneg M _ _ _) (cond_joint_nonneg M _ _ _))
        ((cond_joint_nonneg M _ _ _).trans (hA v u))
  exact (not_lt_of_ge (hY.trans hle)) (tripleNumerical c b a h)

private def signalRateModel {n : ℕ} (G : Graph (Fin n)) (η : Fin n → Bool → ℝ)
    (hp : ∀ i s, 0 < η i s) (h1 : ∀ i s, η i s < 1) : Model G (fun _ => Fin 2) where
  cpt i x v := pathWeight (η i (binarySignal G i x)) (binarySignal G i x) v
  local_ i x x' h := by
    have hs : binarySignal G i x = binarySignal G i x' := by
      unfold binarySignal
      congr 1
      apply propext
      exact exists_congr fun p => and_congr_right fun hp => by rw [h p hp]
    rw [hs]
  pos i x v := by
    rw [pathWeight_two]
    by_cases h : v = (if binarySignal G i x then 1 else 0)
    · rw [ite_eq_left h]
      exact sub_pos.mpr (h1 _ _)
    · rw [ite_eq_right h]
      exact hp _ _
  norm i x := pathWeight_norm (Or.inr rfl) _ _

set_option maxHeartbeats 2000000 in
private theorem marginal_comparable_fork_obstruction {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r)
    (hvalid : ∀ (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2),
      (marginalShape.map r).eval M.joint x = marg M.joint {r 1} x)
    (pUV : Reach G (r 2) (r 3)) (pUY : Reach G (r 2) (r 1))
    (nVY : ¬ Reach G (r 3) (r 1))
    (q : Fin n) (pQV : Reach (under G {r 2}) q (r 3))
    (pQY : Reach (under G {r 2}) q (r 1)) : False := by
  classical
  let u := r 2
  let v := r 3
  let y := r 1
  have huv : u ≠ v := hr.ne (by decide)
  have huy : u ≠ y := hr.ne (by decide)
  have hqv : q ≠ v := fun he => nVY (reach_sub (sub_under_graph G u) (show
    Reach (under G {u}) v y by simpa only [he] using pQY))
  have hqu : q ≠ u := by
    intro he
    exact huv (reach_from_outgoing_cut G u v (show Reach (under G {u}) u v by
      simpa only [he] using pQV))
  obtain ⟨rank, hrank⟩ := hG
  let D : Finset (Fin n) := {u,q,v}
  let K := bar G D
  have hs : K.Sub G := by
    intro i j hj
    by_cases hi : i ∈ D
    · simp [K, bar, hi] at hj
    · simpa [K, bar, hi] using hj
  have hCut (i j k : Fin n) (he : ({i,j,k} : Finset (Fin n)) = D) :
      bar (bar G {k}) {i,j} = K := by
    funext x
    change _ = bar G D x
    rw [← he]
    by_cases hx : x = i <;> by_cases hy : x = j <;> by_cases hz : x = k <;>
      simp [bar, hx, hy, hz]
  have eU : bar (bar G {u}) {q,v} = K :=
    hCut q v u (by ext i; simp only [D, mem_insert, mem_singleton]; tauto)
  have eQ : bar (bar G {q}) {u,v} = K :=
    hCut u v q (by ext i; simp only [D, mem_insert, mem_singleton]; tauto)
  have eV : bar (bar G {v}) {u,q} = K := hCut u q v rfl
  let R (i j : Fin n) : Prop := ∃ p ∈ G j, Reach K i p
  have hself (i : Fin n) : ¬ R i i := by
    rintro ⟨p,hp,hi⟩
    exact (not_lt_of_ge (ancestor_rank_le hrank (reach_sub hs hi))) (hrank i p hp)
  have hreach {i j : Fin n} (h : R i j) : Reach G i j := by
    obtain ⟨p,hp,hi⟩ := h
    exact (reach_sub hs hi).tail hp
  have pQV' := reach_sub (sub_under_graph G u) pQV
  have hvq : ¬ R v q := fun h =>
    (not_lt_of_ge (ancestor_rank_le hrank (hreach h))) (ancestor_rank_lt hrank pQV' hqv)
  have hvy : ¬ Reach K v y := fun h => nVY (reach_sub hs h)
  have qV : R q v := by
    obtain ⟨p,hp,h⟩ := reach_bar_pair_to_parent
      (fun i j h => hrank i j (sub_bar_graph G u i h)) hqv
      (reach_bar_of_reach_under G u huv.symm pQV)
    exact ⟨p, sub_bar_graph G u v hp, eU ▸ h⟩
  have qY : Reach K q y := by
    have hy := reach_bar_of_reach_under G u huy.symm pQY
    have hy' := reach_avoids_b_of_nonancestor (bar G {u})
      (b := v) (fun h => nVY (reach_sub (sub_bar_graph G u) h)) hy
    have pp := reach_drop_incoming_of_acyclic
      (fun i j h => hrank i j (sub_bar_graph G u i (sub_bar_graph (bar G {u}) v i h))) hy'
    rw [← bar_pair_eq] at pp
    exact eU ▸ pp
  have uQ (h : Reach G u q) : R u q := by
    have h' := reach_avoids_b_of_nonancestor G (b := v)
      (fun hh => (not_lt_of_ge (ancestor_rank_le hrank hh)) (ancestor_rank_lt hrank pQV' hqv)) h
    obtain ⟨p,hp,hp'⟩ := reach_bar_pair_to_parent
      (fun i j h => hrank i j (sub_bar_graph G v i h)) hqu.symm h'
    exact ⟨p, sub_bar_graph G v q hp, eV ▸ hp'⟩
  have uV (h : ¬ Reach G u q) : R u v := by
    obtain ⟨p,hp,hp'⟩ := reach_bar_pair_to_parent
      (fun i j h => hrank i j (sub_bar_graph G q i h)) huv
      (reach_cut_incoming_of_no_prefix G pUV h)
    exact ⟨p, sub_bar_graph G q v hp, eQ ▸ hp'⟩
  have uY (h : ¬ Reach G u q) : Reach K u y := by
    let H := bar G {q}
    have h1 : Reach H u y := reach_cut_incoming_of_no_prefix G pUY h
    have h2 := reach_avoids_b_of_nonancestor H (b := v)
      (fun h => nVY (reach_sub (sub_bar_graph G q) h)) h1
    have h3 := reach_drop_incoming_of_acyclic
      (fun i j h => hrank i j (sub_bar_graph G q i (sub_bar_graph H v i h))) h2
    rw [← bar_pair_eq] at h3
    exact eQ ▸ h3
  let c : Bool := decide (R u q)
  let b : Bool := decide (R u v)
  let a : Bool := decide (Reach K u y)
  have hc : c = true ↔ R u q := by simp [c]
  have hb : b = true ↔ R u v := by simp [b]
  have ha : a = true ↔ Reach K u y := by simp [a]
  have cases_ok : c = true ∨ (a = true ∧ b = true) := by
    by_cases h : Reach G u q
    · exact Or.inl (hc.mpr (uQ h))
    · exact Or.inr ⟨ha.mpr (uY h),hb.mpr (uV h)⟩
  let S (e : CopyTriple) : Finset (Fin n) := univ.filter fun i =>
    (i = u ∧ e.1 = 1) ∨ (i = q ∧ e.2.1 = 1) ∨ (i = v ∧ e.2.2 = 1)
  let z (e : CopyTriple) := binaryConfig K (S e)
  have hS (e : CopyTriple) : S e ⊆ D := by
    intro i hi
    simp only [S, mem_filter, mem_univ, true_and] at hi
    simp only [D, mem_insert, mem_singleton]
    exact hi.imp And.left (fun h => h.imp And.left And.left)
  have zu (e : CopyTriple) : z e u = e.1 := by
    apply (show ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b by decide)
    rw [binary_config_at_root (G := K) (i := u) (by simp [K, D, bar])]
    simp [S, huv, hqu.symm]
  have zq (e : CopyTriple) : z e q = e.2.1 := by
    apply (show ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b by decide)
    rw [binary_config_at_root (G := K) (i := q) (by simp [K, D, bar])]
    simp [S, hqv, hqu]
  have zv (e : CopyTriple) : z e v = e.2.2 := by
    apply (show ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b by decide)
    rw [binary_config_at_root (G := K) (i := v) (by simp [K, D, bar])]
    simp [S, huv.symm, hqv.symm]
  have zy (e : CopyTriple) : z e y = 0 ↔ e.2.1 = 0 ∧ (a = true → e.1 = 0) := by
    have h : ∀ i : Fin 2, ¬ i = 1 ↔ i = 0 := by decide
    rw [binaryConfig_zero]
    simp only [activated, S, mem_filter, mem_univ, true_and, ← h, ha]
    constructor
    · intro hh
      exact ⟨fun e1 => hh ⟨q, Or.inr (Or.inl ⟨rfl,e1⟩), qY⟩,
        fun p e1 => hh ⟨u, Or.inl ⟨rfl,e1⟩, p⟩⟩
    · rintro ⟨hq,hu⟩ ⟨i, (⟨rfl, hi⟩ | ⟨rfl, hi⟩ | ⟨rfl, _⟩), p⟩
      · exact hu p hi
      · exact hq hi
      · exact hvy p
  have sig (e : CopyTriple) (i : Fin n) : binarySignal G i (z e) = true ↔
      (e.1 = 1 ∧ R u i) ∨ (e.2.1 = 1 ∧ R q i) ∨ (e.2.2 = 1 ∧ R v i) := by
    rw [binarySignal_spec]
    constructor
    · rintro ⟨p,hp,hz⟩
      obtain ⟨s,hs',h⟩ := (binaryConfig_one K (S e) p).mp hz
      simp only [S, mem_filter, mem_univ, true_and] at hs'
      rcases hs' with ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
      · exact Or.inl ⟨he,p,hp,h⟩
      · exact Or.inr (Or.inl ⟨he,p,hp,h⟩)
      · exact Or.inr (Or.inr ⟨he,p,hp,h⟩)
    · rintro (⟨he,p,hp,h⟩ | ⟨he,p,hp,h⟩ | ⟨he,p,hp,h⟩)
      · exact ⟨p,hp,(binaryConfig_one K (S e) p).mpr ⟨u,by simp [S,he],h⟩⟩
      · exact ⟨p,hp,(binaryConfig_one K (S e) p).mpr ⟨q,by simp [S,he],h⟩⟩
      · exact ⟨p,hp,(binaryConfig_one K (S e) p).mpr ⟨v,by simp [S,he],h⟩⟩
  have sigQ (e : CopyTriple) : binarySignal G q (z e) = true ↔ c = true ∧ e.1 = 1 := by
    rw [sig, hc]
    simp [hself q, hvq, and_comm]
  have sigV (e : CopyTriple) : binarySignal G v (z e) = true ↔ e.2.1 = 1 ∨ (b = true ∧ e.1 = 1) := by
    rw [sig, hb]
    simp [hself v, qV, and_comm, or_comm]
  let ε : ℝ := 1 / (10240 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := by positivity
  have he : 0 < ε := by dsimp [ε]; positivity
  have he' : ε < 1 := by
    dsimp [ε]
    rw [div_lt_iff₀ (by positivity)]
    linarith
  have hsmall : (n : ℝ) * ε ≤ 1/10000 := by
    dsimp [ε]
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    linarith
  let η (i : Fin n) (s : Bool) : ℝ :=
    if i = u then 1/2 else if i = q then 1/4 else if i = v then
      (if s then 1/4 else 1/8) else ε
  have hη (i : Fin n) (s : Bool) : 0 < η i s := by dsimp [η]; split_ifs <;> positivity
  have hη' (i : Fin n) (s : Bool) : η i s < 1 := by dsimp [η]; split_ifs <;> norm_num [he']
  let M := signalRateModel G η hη hη'
  have hz : Function.Injective z := by
    intro e f h
    exact Prod.ext ((zu e).symm.trans ((congrFun h u).trans (zu f))) (Prod.ext
      ((zq e).symm.trans ((congrFun h q).trans (zq f)))
      ((zv e).symm.trans ((congrFun h v).trans (zv f))))
  refine marginal_triple_impossible G ⟨rank,hrank⟩ r hr hvalid c b a cases_ok M z hz zu zv zy ?_
  intro e
  have hrest : (9999 / 10000 : ℝ) ≤ ∏ i ∈ (univ \ D), M.cpt i (z e) (z e i) := by
    have good (i : Fin n) (hi : i ∈ univ \ D) : 1 - ε ≤ M.cpt i (z e) (z e i) := by
      have hiD := (mem_sdiff.mp hi).2
      have hw := binaryConfig_signal G D (S e) hiD (fun h => hiD (hS e h))
      have hi' : i ≠ u ∧ i ≠ q ∧ i ≠ v := by simpa [D] using hiD
      change 1 - ε ≤ pathWeight (η i _) (binarySignal G i (z e)) (z e i)
      rw [show η i (binarySignal G i (z e)) = ε by simp [η, hi'.1, hi'.2.1, hi'.2.2],
        pathWeight_two, if_pos hw]
    have hcard : (((univ \ D : Finset (Fin n)).card : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (show (univ \ D : Finset (Fin n)).card ≤ n by simp [D, card_sdiff])
    exact le_trans (by linarith [mul_le_mul_of_nonneg_right hcard he.le])
      (prod_lower _ _ he.le he'.le good)
  have hspecial : (∏ i ∈ D, M.cpt i (z e) (z e i)) = tripleWeights c b e := by
    rw [show D = {u,q,v} from rfl, prod_insert (by simp [hqu.symm, huv]),
      prod_insert (by simp [hqv]), prod_singleton]
    change pathWeight (η u _) (binarySignal G u (z e)) (z e u) *
      (pathWeight (η q _) (binarySignal G q (z e)) (z e q) *
      pathWeight (η v _) (binarySignal G v (z e)) (z e v)) = _
    simp only [η, if_pos rfl, if_neg hqu, if_neg huv.symm, if_neg hqv.symm, ite_true]
    have wu : pathWeight (1/2) (binarySignal G u (z e)) (z e u) = 1/2 := by
      rw [pathWeight_two]
      split <;> norm_num
    have sq : (if binarySignal G q (z e) then (1 : Fin 2) else 0) = (if c then e.1 else 0) := by
      by_cases hc' : c = true
      · by_cases he' : e.1 = 1
        · simp [(sigQ e).mpr ⟨hc',he'⟩, hc', he']
        · have hs' : binarySignal G q (z e) ≠ true := fun h => he' ((sigQ e).mp h).2
          have h0 := (show ∀ i : Fin 2, i ≠ 1 → i = 0 by decide) e.1 he'
          simp [hs', hc', h0]
      · have hs' : binarySignal G q (z e) ≠ true := fun h => hc' ((sigQ e).mp h).1
        simp [hs', hc']
    have wq : pathWeight (1/4) (binarySignal G q (z e)) (z e q) =
        (if e.2.1 = (if c then e.1 else 0) then 3 else 1) / 4 := by
      rw [pathWeight_two, zq, sq]
      by_cases h : e.2.1 = (if c then e.1 else 0) <;> norm_num [h]
    have wv : pathWeight (if binarySignal G v (z e) then 1/4 else 1/8)
        (binarySignal G v (z e)) (z e v) =
      (if e.2.1 = 1 ∨ (b = true ∧ e.1 = 1) then
        (if e.2.2 = 1 then 6 else 2) else (if e.2.2 = 1 then 1 else 7)) / 8 := by
      have char : ∀ i : Fin 2, (¬ i = 0) ↔ i = 1 := by decide
      rw [pathWeight_two, zv]
      cases h : binarySignal G v (z e)
      · have hp : ¬ (e.2.1 = 1 ∨ (b = true ∧ e.1 = 1)) := fun h' =>
          Bool.false_ne_true (h.symm.trans ((sigV e).mpr h'))
        simp only [h, Bool.false_eq_true, if_false, hp]
        by_cases he' : e.2.2 = 0
        · norm_num [he']
        · norm_num [he', (char _).mp he']
      · have hp := (sigV e).mp h
        simp only [h, if_pos rfl, hp, ite_true]
        split <;> norm_num
    rw [wu, wq, wv, tripleWeights]
    ring
  rw [tripleLow, Model.joint, ← prod_sdiff (subset_univ D), hspecial]
  have hw : 0 ≤ tripleWeights c b e := by unfold tripleWeights; split_ifs <;> positivity
  exact mul_le_mul_of_nonneg_right hrest hw

theorem necessary : Necessary F C := by
  intro n G hG r hr hv
  classical
  by_contra hc
  have hn := necessary_remaining_after_marginalization G hG r hr hv hc
  have hp := (necessary_remaining_directed_paths G hG r hr hv hc).2
  have hm := marginal_shape_of_null_effect G hG r hr hv hn.1 (fun _ => 2)
  rcases hp with ⟨hAB, hAY | hBT⟩ | ⟨hBA,hBY⟩
  · have pAB := reachOfAncestor G hAB
    have pAY := reachOfAncestor G hAY
    by_cases pBY : Reach G (r 3) (r 1)
    · exact hc (necessary_when_downstream_role_reaches_outcome G hG r hr hv (Or.inl ⟨pAB,pBY⟩))
    · obtain ⟨q,hqb,hqy⟩ := not_disjoint_iff.mp (hn.2.2.2 hAY)
      exact marginal_comparable_fork_obstruction G hG r hr hm pAB pAY pBY q
        (reachOfAncestor _ hqb) (reachOfAncestor _ hqy)
  · have pAB := reachOfAncestor G hAB
    by_cases hAY : r 2 ∈ ancestors G {r 1}
    · by_cases pBY : Reach G (r 3) (r 1)
      · exact hc (necessary_when_downstream_role_reaches_outcome G hG r hr hv (Or.inl ⟨pAB,pBY⟩))
      · obtain ⟨q,hqb,hqy⟩ := not_disjoint_iff.mp (hn.2.2.2 hAY)
        exact marginal_comparable_fork_obstruction G hG r hr hm pAB (reachOfAncestor G hAY) pBY q
          (reachOfAncestor _ hqb) (reachOfAncestor _ hqy)
    · exact hc (necessary_when_t_is_downstream_of_b_and_a G hG r hr hv pAB
        (reachOfAncestor G hBT) (fun h => hAY ((reach_ana G).mp h)))
  · have pBA := reachOfAncestor G hBA
    by_cases pAY : Reach G (r 2) (r 1)
    · exact hc (necessary_when_downstream_role_reaches_outcome G hG r hr hv (Or.inr ⟨pBA,pAY⟩))
    · obtain ⟨q,hqa,hqy⟩ := not_disjoint_iff.mp hn.2.1
      let p : Fin 4 → Fin 4 := fun i => if i = 2 then 3 else if i = 3 then 2 else i
      have hp' : Function.Injective p := by decide
      let r' := r ∘ p
      exact marginal_comparable_fork_obstruction G hG r' (hr.comp hp')
        (fun M x => (marginal_shape_swap r r' rfl rfl rfl M.joint x).trans (hm M x))
        pBA (reachOfAncestor G hBY) pAY q (reachOfAncestor _ hqa) (reachOfAncestor _ hqy)


end IdTheory.Discovered.Shape11

example : IdTheory.Necessary IdTheory.Discovered.Shape11.F IdTheory.Discovered.Shape11.C :=
  IdTheory.Discovered.Shape11.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape11.F IdTheory.Discovered.Shape11.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape11.necessary

#print axioms IdTheory.Discovered.Shape11.necessary
