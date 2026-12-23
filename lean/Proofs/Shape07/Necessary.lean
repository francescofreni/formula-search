import IdTheory

namespace IdTheory.Discovered.Shape07

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b, t) P(b) P(y | a, b). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0, 3}), (3, ∅), (1, {2, 3})] }

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))
private theorem shape_eval {n : ℕ} (r : Fin 4 → Fin n) {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    (F.map r).eval f x =
      ∑ z ∈ off {r 2, r 3} x,
        cond f {r 2} {r 0, r 3} z * cond f {r 3} ∅ z *
          cond f {r 1} {r 2, r 3} z := by
  simp [F, Term.map, Term.eval, off, mul_assoc]

private theorem marg_insert_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : (∀ i, V i) → ℝ) (a : ι) (ha : Subsingleton (V a))
    (S : Finset ι) (x : ∀ i, V i) :
    marg f (insert a S) x = marg f S x := by
  have h (w : ∀ i, V i) : w a = x a := Subsingleton.elim _ _
  simp [marg, h]

private theorem shape_eval_subsingleton_A {n : ℕ} (r : Fin 4 → Fin n)
    (hr : Function.Injective r) {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (ha : Subsingleton (V (r 2))) (f : (∀ i, V i) → ℝ)
    (hf : ∀ x, 0 < f x) (x : ∀ i, V i) :
    (F.map r).eval f x = cond f {r 1} ∅ x := by
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hp (S : Finset (Fin n)) (z : ∀ i, V i) : 0 < marg f S z :=
    marg_pos (fun w => (hf w).le) S (hf z)
  have e₁ (z : ∀ i, V i) : cond f {r 2} {r 0, r 3} z = 1 := by
    simp only [cond, ← Finset.insert_eq,
      marg_insert_subsingleton f (r 2) ha, div_self (hp _ _).ne']
  have e₂ (z : ∀ i, V i) : cond f {r 1} {r 2, r 3} z = cond f {r 1} {r 3} z := by
    simp only [cond, ← Finset.insert_eq]
    rw [insert_comm (r 1) (r 2), marg_insert_subsingleton f (r 2) ha,
      marg_insert_subsingleton f (r 2) ha]
  have eo : off {r 2, r 3} x = off {r 3} x := by
    ext z
    simp only [off, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      not_or, and_imp]
    refine ⟨fun h i hi => ?_, fun h i _ hi => h i hi⟩
    by_cases hia : i = r 2
    · subst i
      exact Subsingleton.elim _ _
    · exact h i hia hi
  rw [shape_eval, eo]
  simp only [e₁, e₂, one_mul]
  have htot := cond_total f (v := r 1) (w := r 3) (D := ∅) (by simp) hyb x
    (fun u => hp _ _)
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _), off_empty, sum_singleton]
  exact htot.symm

private theorem sum_copy {e : ℝ} (k : ℕ) (hk : k < 2) :
    ∑ u : Fin 2, (if u.val = k then 1 - e else e) = 1 := by
  have h : k = 0 ∨ k = 1 := by omega
  rcases h with rfl | rfl <;> rw [Fin.sum_univ_two] <;> simp

private theorem prod_lower {ι : Type*} [DecidableEq ι]
    (S : Finset ι) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) (f : ι → ℝ)
    (hb : ∀ i ∈ S, 1 - e ≤ f i) :
    1 - (S.card : ℝ) * e ≤ ∏ i ∈ S, f i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hS : ∀ j ∈ S, 1 - e ≤ f j := fun j hj => hb j (mem_insert_of_mem hj)
    have hprod : 0 ≤ ∏ j ∈ S, f j :=
      prod_nonneg fun j hj => (sub_nonneg.mpr he').trans (hS j hj)
    rw [prod_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    calc
      1 - ((S.card : ℝ) + 1) * e ≤ (1 - e) * (1 - (S.card : ℝ) * e) := by
        have h : 0 ≤ (S.card : ℝ) * e * e := by positivity
        nlinarith only [h]
      _ ≤ (1 - e) * ∏ j ∈ S, f j :=
        mul_le_mul_of_nonneg_left (ih hS) (sub_nonneg.mpr he')
      _ ≤ f i * ∏ j ∈ S, f j :=
        mul_le_mul_of_nonneg_right (hb i (mem_insert_self i S)) hprod

private theorem marg_add_atom_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : (∀ i, V i) → ℝ) (hf : ∀ z, 0 ≤ f z) (hn : ∑ z, f z = 1)
    (y : ι) {z w : ∀ i, V i} (h : w y ≠ z y) :
    f w + marg f {y} z ≤ 1 := by
  classical
  unfold marg
  rw [← sum_insert]
  · rw [← hn]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun u _ _ => hf u)
  · simpa using h

private theorem atom_le_marg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : (∀ i, V i) → ℝ) (hf : ∀ z, 0 ≤ f z) (S : Finset ι)
    (z : ∀ i, V i) : f z ≤ marg f S z := by
  unfold marg
  exact single_le_sum (fun w _ => hf w) (by simp)

section CopyModel

variable {n : ℕ} (G : Graph (Fin n)) (S : Finset (Fin n)) (t : Fin n)
variable (par : ∀ i, i ∈ S → i ≠ t → Fin n)

private def copyCard (i : Fin n) : ℕ := if i ∈ S then 2 else 1

private noncomputable def copyModel (hpar : ∀ i hi hne, par i hi hne ∈ G i)
    (hS : ∀ i hi hne, par i hi hne ∈ S) (e : ℝ) (he : 0 < e) (he' : e < 1) :
    Model G (fun i => Fin (copyCard S i)) where
  cpt i x u :=
    if h : i ∈ S then
      if ht : i ≠ t then
        if u.val = (x (par i h ht)).val then 1 - e else e
      else 1 / 2
    else 1
  local_ i x x' h := by
    funext u
    split
    next hi =>
      split
      next hne => rw [h _ (hpar i hi hne)]
      next => rfl
    next => rfl
  pos i x u := by
    split
    next hi =>
      split
      next hne => split <;> linarith
      next => norm_num
    next => norm_num
  norm i x := by
    by_cases hi : i ∈ S
    · by_cases hne : i ≠ t
      · simp only [dite_eq_left hi, dite_eq_left hne]
        have hk := (x (par i hi hne)).isLt
        simp [copyCard, hS i hi hne] at hk
        generalize (x (par i hi hne)).val = k at hk ⊢
        have hc : copyCard S i = 2 := ite_eq_left hi
        revert hc
        generalize copyCard S i = d
        rintro rfl
        exact sum_copy k (by omega)
      · simp only [dite_eq_left hi, dite_eq_right hne, sum_const, nsmul_eq_mul]
        change (Fintype.card (Fin (copyCard S i)) : ℝ) * (1 / 2) = 1
        rw [Fintype.card_fin]
        norm_num [copyCard, hi]
    · simp only [dite_eq_right hi, sum_const, nsmul_eq_mul, mul_one]
      change (Fintype.card (Fin (copyCard S i)) : ℝ) = 1
      rw [Fintype.card_fin]
      simp [copyCard, hi]

private def copyAssignment (b : Fin 2) (i : Fin n) : Fin (copyCard S i) :=
  ⟨if i ∈ S then b.val else 0, by
    by_cases hi : i ∈ S
    · have hb := b.isLt
      simp only [copyCard, hi, ite_true]
      omega
    · simp [copyCard, hi]⟩

private theorem copyAssignment_ne {i : Fin n} (hi : i ∈ S) :
    copyAssignment S 1 i ≠ copyAssignment S 0 i := by
  intro h
  have hval := congrArg Fin.val h
  simp [copyAssignment, hi] at hval

private noncomputable def copyWitness (hpar : ∀ i hi hne, par i hi hne ∈ G i)
    (hS : ∀ i hi hne, par i hi hne ∈ S) : Model G (fun i => Fin (copyCard S i)) :=
  copyModel G S t par hpar hS (1 / (16 * (n + 1))) (by positivity) (by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact (div_lt_one (by positivity)).mpr (by linarith))

private theorem copy_mass_lower (hpar : ∀ i hi hne, par i hi hne ∈ G i)
    (hS : ∀ i hi hne, par i hi hne ∈ S) (b : Fin 2) :
    let M := copyWitness G S t par hpar hS
    let x := copyAssignment S b
    15 / 16 < M.doJoint {t} x x := by
  dsimp only
  let e : ℝ := 1 / (16 * (n + 1))
  change 15 / 16 < (copyModel G S t par hpar hS e _ _).doJoint {t}
    (copyAssignment S b) (copyAssignment S b)
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he' : e ≤ 1 := by
    dsimp [e]
    have _hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact (div_le_one (by positivity)).mpr (by linarith)
  rw [Model.doJoint, ite_eq_left (fun _ _ => rfl)]
  refine lt_of_lt_of_le ?_ (prod_lower _ he he' _ ?_)
  · have hc : ((univ \ {t} : Finset (Fin n)).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show (univ \ {t} : Finset (Fin n)).card ≤ n by
        simpa using card_le_univ (univ \ {t} : Finset (Fin n)))
    have hne : (n : ℝ) * e < 1 / 16 := by
      dsimp [e]
      rw [mul_one_div]
      apply (div_lt_iff₀ (by positivity)).mpr
      linarith
    linarith [mul_le_mul_of_nonneg_right hc he]
  · intro i hi
    have hne : i ≠ t := by simpa using hi
    by_cases h : i ∈ S
    · simp [copyModel, copyAssignment, h, hne, hS i h hne]
    · simpa [copyModel, h] using he

end CopyModel

private theorem copy_invalid {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (S : Finset (Fin n)) (hy : r 1 ∈ S)
    (par : ∀ i, i ∈ S → i ≠ r 0 → Fin n)
    (hpG : ∀ i hi hne, par i hi hne ∈ G i)
    (hpS : ∀ i hi hne, par i hi hne ∈ S)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hcollapse : let M := copyWitness G S (r 0) par hpG hpS
      ∀ x, (F.map r).eval M.joint x = cond M.joint {r 1} ∅ x) : False := by
  classical
  let M := copyWitness G S (r 0) par hpG hpS
  let x₀ := copyAssignment S 0
  let x₁ := copyAssignment S 1
  let w := Function.update x₀ (r 0) (x₁ (r 0))
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hwy : w (r 1) = x₀ (r 1) := Function.update_of_ne hyt _ _
  have hdo : M.doJoint {r 0} w = M.doJoint {r 0} x₁ :=
    M.doJoint_congr _ (by simp [w])
  have hv₀ := (hcollapse x₀).symm.trans (hv (copyCard S) M x₀)
  have hv₁ := (hcollapse w).symm.trans (hv (copyCard S) M w)
  have heq : M.effect (r 0) (r 1) w = M.effect (r 0) (r 1) x₀ :=
    hv₁.symm.trans ((cond_congr _ _ _ (by simpa using hwy)).trans hv₀)
  have h₀ : 1 / 2 < M.doJoint {r 0} x₀ x₀ := (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans
      (copy_mass_lower G S (r 0) par hpG hpS 0)
  have h₁ : 1 / 2 < M.doJoint {r 0} x₁ x₁ := (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans
      (copy_mass_lower G S (r 0) par hpG hpS 1)
  have hm₀ : M.doJoint {r 0} x₀ x₀ ≤ M.effect (r 0) (r 1) x₀ :=
    atom_le_marg _ (M.doJoint_nonneg _ _) _ _
  have hne : x₁ (r 1) ≠ w (r 1) := hwy ▸ copyAssignment_ne S hy
  have hm₁ := marg_add_atom_le_one _ (M.doJoint_nonneg {r 0} x₁)
    (M.sum_doJoint hG {r 0} x₁) (r 1) hne
  have hre : marg (M.doJoint {r 0} x₁) {r 1} w = M.effect (r 0) (r 1) w := by
    rw [Model.effect, hdo]
  rw [hre, heq] at hm₁
  linarith

/-- For a valid formula, no directed path from T to Y can avoid A. -/
theorem no_directed_path_avoiding_A {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (S : Finset (Fin n)) (hy : r 1 ∈ S) (ha : r 2 ∉ S)
    (hpred : ∀ i ∈ S, i ≠ r 0 → ∃ j ∈ S, j ∈ G i) : False := by
  classical
  let par (i : Fin n) (hi : i ∈ S) (hne : i ≠ r 0) :=
    Classical.choose (hpred i hi hne)
  have hpG i hi hne : par i hi hne ∈ G i := (Classical.choose_spec (hpred i hi hne)).2
  have hpS i hi hne : par i hi hne ∈ S := (Classical.choose_spec (hpred i hi hne)).1
  apply copy_invalid hG r hr S hy par hpG hpS hv
  dsimp only
  let M := copyWitness G S (r 0) par hpG hpS
  have hA : Subsingleton (Fin (copyCard S (r 2))) := by
    simpa [copyCard, ha] using (inferInstance : Subsingleton (Fin 1))
  exact shape_eval_subsingleton_A r hr hA M.joint
    (fun v => prod_pos fun i _ => M.pos i v (v i))

private theorem eval_marginal_of_cond {n : ℕ} (r : Fin 4 → Fin n)
    (hr : Function.Injective r) {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : (∀ i, V i) → ℝ) (hf : ∀ x, 0 < f x)
    (h : (∀ z, cond f {r 2} {r 0, r 3} z = cond f {r 2} {r 3} z) ∨
         (∀ z, cond f {r 1} {r 2, r 3} z = cond f {r 1} {r 3} z))
    (x : ∀ i, V i) : (F.map r).eval f x = cond f {r 1} ∅ x := by
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have hat : r 2 ≠ r 0 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hp (D : Finset (Fin n)) (z : ∀ i, V i) : 0 < marg f D z :=
    marg_pos (fun w => (hf w).le) D (hf z)
  have hB (z : ∀ i, V i) (u : V (r 2)) :
      cond f {r 3} ∅ (Function.update z (r 2) u) = cond f {r 3} ∅ z := by
    apply cond_congr
    simpa using Function.update_of_ne hab.symm (v := u) (f := z)
  have hY (z : ∀ i, V i) (u : V (r 2)) :
      cond f {r 1} {r 3} (Function.update z (r 2) u) = cond f {r 1} {r 3} z := by
    apply cond_congr
    intro i hi
    simp only [mem_union, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Function.update_of_ne hya _ _
    · exact Function.update_of_ne hab.symm _ _
  have hsum (z : ∀ i, V i) :
      (∑ u : V (r 2), cond f {r 2} {r 0, r 3} (Function.update z (r 2) u) *
        cond f {r 3} ∅ (Function.update z (r 2) u) *
        cond f {r 1} {r 2, r 3} (Function.update z (r 2) u)) =
        cond f {r 3} ∅ z * cond f {r 1} {r 3} z := by
    calc
      _ = cond f {r 3} ∅ z * (∑ u : V (r 2),
        cond f {r 2} {r 0, r 3} (Function.update z (r 2) u) *
        cond f {r 1} {r 2, r 3} (Function.update z (r 2) u)) := by
          rw [Finset.mul_sum]
          refine sum_congr rfl fun u _ => ?_
          rw [hB, mul_comm (cond f {r 2} {r 0, r 3} _), mul_assoc]
      _ = _ := by
        congr 1
        rcases h with h | h
        · simp_rw [h]
          exact (cond_total f (D := {r 3}) (by simpa using hab) hya z
            (fun u => hp _ _)).symm
        · simp_rw [h, hY, ← Finset.sum_mul]
          rw [sum_cond_one f (by simp [hab, hat]) z (hp _ _), one_mul]
  rw [shape_eval, sum_off_insert (by simpa using hab)]
  simp_rw [hsum]
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _), off_empty, sum_singleton]
  exact (cond_total f (D := ∅) (by simp) hyb x (fun u => hp _ _)).symm

section Cut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private def merge (L : Finset ι) (x w : ∀ i, V i) : ∀ i, V i :=
  fun i => if i ∈ L then x i else w i

omit [Fintype ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private theorem merge_swap (L : Finset ι) (x w : ∀ i, V i) :
    merge L (merge L x w) (merge L w x) = x := by
  funext i
  by_cases hi : i ∈ L <;> simp [merge, hi]

omit [∀ i, DecidableEq (V i)] in
private theorem joint_pair_swap {G : Graph ι} (M : Model G V) (L : Finset ι) (b : ι)
    (hin : ∀ i ∈ L, G i ⊆ L)
    (hout : ∀ i ∉ L, ∀ j ∈ G i, j ∉ L ∨ j = b)
    (x w : ∀ i, V i) (hb : x b = w b) :
    M.joint x * M.joint w = M.joint (merge L x w) * M.joint (merge L w x) := by
  unfold Model.joint
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ L
  · have hlocal (p q : ∀ i, V i) : M.cpt i (merge L p q) = M.cpt i p :=
      M.local_ i _ _ fun j hj => ite_eq_left (hin i hi hj)
    simp [merge, hi, hlocal]
  · have hlocal (p q : ∀ i, V i) (e : p b = q b) :
        M.cpt i (merge L p q) = M.cpt i q := by
      apply M.local_
      intro j hj
      rcases hout i hi j hj with h | rfl
      · simp [merge, h]
      · simp [merge, e]
    simp only [merge, hi, ite_false]
    change _ = M.cpt i (merge L x w) (w i) * M.cpt i (merge L w x) (x i)
    rw [hlocal x w hb, hlocal w x hb.symm, mul_comm]

private theorem marg_cut_product (f : (∀ i, V i) → ℝ)
    (L : Finset ι) {u v b : ι} (hu : u ∈ L) (hv : v ∉ L) (hb : b ∈ L)
    (h : ∀ x w, x b = w b → f x * f w = f (merge L x w) * f (merge L w x))
    (z : ∀ i, V i) :
    marg f {u, b} z * marg f {v, b} z = marg f {v, u, b} z * marg f {b} z := by
  classical
  have hs (s t : Finset (∀ i, V i)) :
      (∑ w ∈ s, f w) * (∑ w ∈ t, f w) = ∑ p ∈ s ×ˢ t, f p.1 * f p.2 := by
    rw [sum_product, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp only [marg, hs]
  let swap (p : (∀ i, V i) × (∀ i, V i)) := (merge L p.1 p.2, merge L p.2 p.1)
  have hinv (p : (∀ i, V i) × (∀ i, V i)) : swap (swap p) = p :=
    Prod.ext (merge_swap L _ _) (merge_swap L _ _)
  refine sum_nbij' swap swap ?_ ?_ (fun p _ => hinv p) (fun p _ => hinv p) ?_
  · intro p hp
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      forall_eq_or_imp] at hp ⊢
    rcases hp with ⟨⟨h₁u, h₁b⟩, ⟨h₂v, h₂b⟩⟩
    simp [swap, merge, hu, hv, hb, h₁u, h₁b, h₂v, h₂b]
  · intro p hp
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      forall_eq_or_imp] at hp ⊢
    rcases hp with ⟨⟨h₁v, h₁u, h₁b⟩, h₂b⟩
    simp [swap, merge, hu, hv, hb, h₁v, h₁u, h₁b, h₂b]
  · intro p hp
    simp only [mem_product, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      forall_eq_or_imp] at hp
    exact h _ _ ((hp.1.2 b rfl).trans (hp.2.2 b rfl).symm)

private theorem cond_of_cut {G : Graph ι} (M : Model G V)
    (L : Finset ι) {u v b : ι} (hu : u ∈ L) (hv : v ∉ L) (hb : b ∈ L)
    (hin : ∀ i ∈ L, G i ⊆ L)
    (hout : ∀ i ∉ L, ∀ j ∈ G i, j ∉ L ∨ j = b)
    (z : ∀ i, V i) :
    cond M.joint {v} {u, b} z = cond M.joint {v} {b} z := by
  have hp (D : Finset ι) : 0 < marg M.joint D z :=
    marg_pos (fun w => (prod_pos fun i _ => M.pos i w (w i)).le) D
      (prod_pos fun i _ => M.pos i z (z i))
  simp only [cond, ← Finset.insert_eq]
  apply (div_eq_div_iff (hp _).ne' (hp _).ne').mpr
  rw [mul_comm (marg M.joint {v, b} z)]
  exact (marg_cut_product M.joint L hu hv hb (joint_pair_swap M L b hin hout) z).symm

end Cut

private theorem no_directed_path_cut_at_B {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (S L : Finset (Fin n)) (ht : r 0 ∈ L) (hy : r 1 ∈ S) (hyL : r 1 ∉ L)
    (hb : r 3 ∈ L)
    (hpred : ∀ i ∈ S, i ≠ r 0 → ∃ j ∈ S, j ∈ G i ∧
      (i ∈ L → j ∈ L) ∧ (i ∉ L → j ∉ L ∨ j = r 3)) : False := by
  classical
  let par (i : Fin n) (hi : i ∈ S) (hne : i ≠ r 0) :=
    Classical.choose (hpred i hi hne)
  have hpar (i : Fin n) (hi : i ∈ S) (hne : i ≠ r 0) :
      par i hi hne ∈ S ∧ par i hi hne ∈ G i ∧
        (i ∈ L → par i hi hne ∈ L) ∧ (i ∉ L → par i hi hne ∉ L ∨ par i hi hne = r 3) :=
    Classical.choose_spec (hpred i hi hne)
  let H : Graph (Fin n) := fun i =>
    if hi : i ∈ S then if hne : i ≠ r 0 then {par i hi hne} else ∅ else ∅
  have hs (i : Fin n) (hi : i ∈ S) (hne : i ≠ r 0) : H i = {par i hi hne} := by
    simp [H, hi, hne]
  have guard {i j : Fin n} (hj : j ∈ H i) :
      ∃ (hi : i ∈ S) (hne : i ≠ r 0), j = par i hi hne := by
    by_cases hi : i ∈ S
    · by_cases hne : i ≠ r 0
      · exact ⟨hi, hne, by simpa [hs i hi hne] using hj⟩
      · simp only [H, dite_eq_left hi, dite_eq_right hne, notMem_empty] at hj
    · simp [H, hi] at hj
  have hsub : H.Sub G := by
    intro i j hj
    obtain ⟨hi, hne, rfl⟩ := guard hj
    exact (hpar i hi hne).2.1
  have hH : Acyclic H := by
    obtain ⟨rank, hRank⟩ := hG
    exact ⟨rank, fun i j hj => hRank i j (hsub i hj)⟩
  have hvH : ValidAll H (F.map r) (r 0) (r 1) :=
    fun card => Valid.anti hsub (hv card)
  have hpH i hi hne : par i hi hne ∈ H i := by simp [hs i hi hne]
  have hpS i hi hne : par i hi hne ∈ S := (hpar i hi hne).1
  apply copy_invalid hH r hr S hy par hpH hpS hvH
  dsimp only
  let M := copyWitness H S (r 0) par hpH hpS
  have hin : ∀ i ∈ L, H i ⊆ L := by
    intro i hi j hj
    obtain ⟨hiS, hne, rfl⟩ := guard hj
    exact (hpar i hiS hne).2.2.1 hi
  have hout : ∀ i ∉ L, ∀ j ∈ H i, j ∉ L ∨ j = r 3 := by
    intro i hi j hj
    obtain ⟨hiS, hne, rfl⟩ := guard hj
    exact (hpar i hiS hne).2.2.2 hi
  apply eval_marginal_of_cond r hr M.joint (fun z => prod_pos fun i _ => M.pos i z (z i))
  by_cases ha : r 2 ∈ L
  · exact Or.inr (cond_of_cut M L ha hyL hb hin hout)
  · exact Or.inl (cond_of_cut M L ht ha hb hin hout)

private theorem ancestor_support_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (U : Finset ι) (y : ι) (hy : y ∈ U)
    (hclosed : ∀ i ∈ U, G i ⊆ U) (m : ℕ) (t : ι)
    (ht : t ∈ (addParents G)^[m] {y}) :
    ∃ S : Finset ι, S ⊆ U ∧ t ∈ S ∧ y ∈ S ∧
      ∀ i ∈ S, i ≠ t → ∃ j ∈ S, j ∈ G i := by
  induction m generalizing t with
  | zero =>
    simp only [Function.iterate_zero_apply, mem_singleton] at ht
    subst t
    exact ⟨{y}, by simpa using hy, by simp, by simp, by simp⟩
  | succ m ih =>
    simp only [Function.iterate_succ_apply', addParents, mem_union, mem_filter,
      mem_univ, true_and] at ht
    rcases ht with ht | ⟨v, hv, ht⟩
    · exact ih t ht
    obtain ⟨S, hSU, hvS, hyS, hpred⟩ := ih v hv
    have htU : t ∈ U := hclosed v (hSU hvS) ht
    refine ⟨insert t S, insert_subset htU hSU, mem_insert_self _ _,
      mem_insert_of_mem hyS, ?_⟩
    intro i hi hne
    have hiS : i ∈ S := (mem_insert.mp hi).resolve_left hne
    by_cases hiV : i = v
    · exact ⟨t, mem_insert_self _ _, hiV ▸ ht⟩
    · obtain ⟨j, hj, hjG⟩ := hpred i hiS hiV
      exact ⟨j, mem_insert_of_mem hj, hjG⟩

private theorem ancestor_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (U : Finset ι) (y : ι) (hy : y ∈ U)
    (hclosed : ∀ i ∈ U, G i ⊆ U) (t : ι) (ht : t ∈ ancestors G {y}) :
    ∃ S : Finset ι, S ⊆ U ∧ t ∈ S ∧ y ∈ S ∧
      ∀ i ∈ S, i ≠ t → ∃ j ∈ S, j ∈ G i :=
  ancestor_support_aux G U y hy hclosed _ t ht

private theorem support_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} (rank : ι → ℕ)
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    (S : Finset ι) (t : ι) (ht : t ∈ S)
    (hpred : ∀ i ∈ S, i ≠ t → ∃ j ∈ S, j ∈ G i) :
    ∀ i ∈ S, rank t ≤ rank i ∧ (i ≠ t → rank t < rank i) := by
  obtain ⟨p, hp, hmin⟩ := S.exists_min_image rank ⟨t, ht⟩
  have hpt : p = t := by
    by_contra h
    obtain ⟨j, hj, hjG⟩ := hpred p hp h
    exact (not_lt_of_ge (hmin j hj)) (hRank p j hjG)
  subst p
  intro i hi
  refine ⟨hmin i hi, fun hne => ?_⟩
  obtain ⟨j, hj, hjG⟩ := hpred i hi hne
  exact (hmin j hj).trans_lt (hRank i j hjG)

/-- A valid formula requires A to lie on every directed path from T to Y. -/
theorem valid_requires_A_on_directed_paths {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    r 0 ∉ ancestors (under G {r 2}) {r 1} := by
  intro h
  let U := univ.erase (r 2)
  have hY : r 1 ∈ U := by simp [U, hr.ne (show (1 : Fin 4) ≠ 2 by decide)]
  have hU : ∀ i ∈ U, under G {r 2} i ⊆ U := by
    intro i _ j hj
    simpa [U, under] using (mem_sdiff.mp hj).2
  obtain ⟨S, hSU, _, hy, hpred⟩ := ancestor_support (under G {r 2}) U
    (r 1) hY hU (r 0) h
  apply no_directed_path_avoiding_A hG r hr hv S hy (fun ha => by simpa [U] using hSU ha)
  intro i hi hne
  obtain ⟨j, hj, hjG⟩ := hpred i hi hne
  exact ⟨j, hj, (mem_sdiff.mp hjG).1⟩

/-- A valid formula rules out a directed path from T to Y passing through B. -/
theorem valid_requires_B_off_directed_paths {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (htb : r 0 ∈ ancestors G {r 3}) :
    r 3 ∉ ancestors G {r 1} := by
  intro hby
  obtain ⟨rank, hRank⟩ := hG
  obtain ⟨P, _, ht, hb, hP⟩ := ancestor_support G univ (r 3) (mem_univ _)
    (fun _ _ => subset_univ _) (r 0) htb
  obtain ⟨Q, _, hbQ, hy, hQ⟩ := ancestor_support G univ (r 1) (mem_univ _)
    (fun _ _ => subset_univ _) (r 3) hby
  have hrP := support_rank rank hRank P (r 0) ht hP
  have hrQ := support_rank rank hRank Q (r 3) hbQ hQ
  let L := univ.filter (fun j => rank j ≤ rank (r 3))
  let S := (P ∩ L) ∪ Q
  have hL (i : Fin n) : i ∈ L ↔ rank i ≤ rank (r 3) := by simp [L]
  have htL : r 0 ∈ L := (hL _).mpr (hrP _ hb).1
  have hbL : r 3 ∈ L := (hL _).mpr le_rfl
  have hyL : r 1 ∉ L := fun h =>
    (not_lt_of_ge ((hL _).mp h)) ((hrQ _ hy).2 (hr.ne (by decide)))
  have hS (i : Fin n) : i ∈ S ↔ (i ∈ P ∧ i ∈ L) ∨ i ∈ Q := by simp [S]
  apply no_directed_path_cut_at_B ⟨rank, hRank⟩ r hr hv S L htL
    ((hS _).mpr (Or.inr hy)) hyL hbL
  intro i hi hne
  by_cases hiL : i ∈ L
  · have hiP : i ∈ P := by
      rcases (hS _).mp hi with h | h
      · exact h.1
      · by_cases hib : i = r 3
        · exact hib ▸ hb
        · exact False.elim ((not_lt_of_ge ((hL _).mp hiL)) ((hrQ _ h).2 hib))
    obtain ⟨j, hjP, hjG⟩ := hP i hiP hne
    have hjL : j ∈ L := (hL _).mpr ((hRank i j hjG).le.trans ((hL _).mp hiL))
    exact ⟨j, (hS _).mpr (Or.inl ⟨hjP, hjL⟩), hjG, fun _ => hjL,
      fun h => False.elim (h hiL)⟩
  · have hiQ : i ∈ Q := ((hS _).mp hi).resolve_left (fun h => hiL h.2)
    have hib : i ≠ r 3 := fun h => hiL (h ▸ hbL)
    obtain ⟨j, hjQ, hjG⟩ := hQ i hiQ hib
    refine ⟨j, (hS _).mpr (Or.inr hjQ), hjG, fun h => False.elim (hiL h), fun _ => ?_⟩
    by_cases hjb : j = r 3
    · exact Or.inr hjb
    · exact Or.inl (fun h => (not_lt_of_ge ((hL _).mp h)) ((hrQ _ hjQ).2 hjb))

section AncestralClosure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem addParents_increasing (G : Graph ι) (S : Finset ι) :
    S ⊆ addParents G S := by
  intro i hi
  exact mem_union_left _ hi

private theorem mem_ancestors_self (G : Graph ι) {S : Finset ι} {i : ι} (hi : i ∈ S) :
    i ∈ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact hi
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact addParents_increasing G _ ih

private theorem ancestors_closed (G : Graph ι) (S : Finset ι) :
    ∀ i ∈ ancestors G S, G i ⊆ ancestors G S := by
  let f := addParents G
  have hsub (m : ℕ) : f^[m] S ⊆ f^[m + 1] S := by
    rw [Function.iterate_succ_apply']
    exact addParents_increasing G _
  have hcard (m : ℕ) (h : f^[m] S ≠ f^[m + 1] S) : m < (f^[m + 1] S).card := by
    induction m with
    | zero =>
      exact (card_lt_card (ssubset_of_subset_of_ne (hsub 0) h)).pos
    | succ m ih =>
      have hn : f^[m] S ≠ f^[m + 1] S := fun e => h (by
        calc
          f^[m + 1] S = f (f^[m] S) := Function.iterate_succ_apply' _ _ _
          _ = f (f^[m + 1] S) := congrArg f e
          _ = f^[m + 1 + 1] S := (Function.iterate_succ_apply' _ _ _).symm)
      have h₁ := ih hn
      have h₂ := card_lt_card (ssubset_of_subset_of_ne (hsub (m + 1)) h)
      omega
  have hfix : addParents G (ancestors G S) = ancestors G S := by
    by_contra hne
    have hne' : f^[Fintype.card ι] S ≠ f^[Fintype.card ι + 1] S := by
      rw [Function.iterate_succ_apply']
      exact Ne.symm hne
    exact (not_lt_of_ge (card_le_univ _)) (hcard _ hne')
  intro i hi j hj
  rw [← hfix]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem ancestors_singleton_subset (G : Graph ι) {S : Finset ι} {a : ι}
    (ha : a ∈ ancestors G S) : ancestors G {a} ⊆ ancestors G S := by
  have h (m : ℕ) : (addParents G)^[m] {a} ⊆ ancestors G S := by
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      intro i hi
      simp only [Function.iterate_succ_apply', addParents, mem_union,
        mem_filter, mem_univ, true_and] at hi
      rcases hi with hi | ⟨j, hj, hji⟩
      · exact ih hi
      · exact ancestors_closed G S j (ih hj) hji
  exact h _

private theorem ancestor_under_of_not_ancestor (G : Graph ι) (a y : ι)
    {t : ι} (ht : t ∈ ancestors G {y}) (hna : t ∉ ancestors G {a}) :
    t ∈ ancestors (under G {a}) {y} := by
  unfold ancestors at ht ⊢
  generalize Fintype.card ι = m at ht ⊢
  induction m generalizing t with
  | zero => exact ht
  | succ m ih =>
    simp only [Function.iterate_succ_apply', addParents, mem_union, mem_filter,
      mem_univ, true_and] at ht ⊢
    rcases ht with ht | ⟨j, hj, hG⟩
    · exact Or.inl (ih hna ht)
    · have hj' : j ∉ ancestors G {a} := fun h => hna (ancestors_closed G {a} j h hG)
      have ht' : t ∉ ({a} : Finset ι) := fun h => hna (mem_ancestors_self G h)
      exact Or.inr ⟨j, ih hj' hj, mem_sdiff.mpr ⟨hG, ht'⟩⟩

end AncestralClosure

/-- If treatment has a directed path to outcome, A is a descendant of T and
an ancestor of Y. If B is a descendant of T, B is an ancestor of neither
A nor Y. -/
theorem valid_ancestor_constraints {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∈ ancestors G {r 1}) :
    r 0 ∈ ancestors G {r 2} ∧ r 2 ∈ ancestors G {r 1} ∧
      (r 0 ∈ ancestors G {r 3} →
        r 3 ∉ ancestors G {r 2} ∧ r 3 ∉ ancestors G {r 1}) := by
  have hta : r 0 ∈ ancestors G {r 2} := by
    by_contra h
    exact valid_requires_A_on_directed_paths hG r hr hv
      (ancestor_under_of_not_ancestor G (r 2) (r 1) hty h)
  have hay : r 2 ∈ ancestors G {r 1} := by
    by_contra h
    let U := ancestors G {r 1}
    obtain ⟨S, hSU, _, hy, hpred⟩ := ancestor_support G U (r 1)
      (mem_ancestors_self G (mem_singleton_self _)) (ancestors_closed G {r 1}) (r 0) hty
    exact no_directed_path_avoiding_A hG r hr hv S hy (fun ha => h (hSU ha)) hpred
  refine ⟨hta, hay, fun htb => ?_⟩
  have hby := valid_requires_B_off_directed_paths hG r hr hv htb
  exact ⟨fun hba => hby (ancestors_singleton_subset G hay hba), hby⟩

section NoChildren

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem effect_of_no_children {G : Graph ι} (M : Model G V)
    {t y : ι} (hty : t ≠ y) (h : ∀ i, t ∉ G i) (x : ∀ i, V i) :
    M.effect t y x = marg M.joint {y} x := by
  classical
  let U := (univ \ ({y} : Finset ι)).erase t
  have htU : t ∉ U := notMem_erase _ _
  have hun (i : ι) : i ∉ U ↔ i = t ∨ i = y := by
    by_cases e : i = t <;> simp [U, mem_sdiff, e]
  have ho : off (insert t U) x = univ.filter (fun z : ∀ i, V i => z y = x y) := by
    ext z
    simp only [off, mem_filter, mem_univ, true_and, mem_insert, not_or, and_imp, hun]
    constructor
    · exact fun hz => hz y hty.symm (Or.inr rfl)
    · intro hz i hit hi
      exact (hi.resolve_left hit).symm ▸ hz
  have hne (i j : ι) (hj : j ∈ G i) : j ≠ t := by
    intro e
    subst j
    exact h i hj
  have hpro (z : ∀ i, V i) (u : V t) :
      (∏ i ∈ univ \ {t}, M.cpt i (Function.update z t u) (Function.update z t u i)) =
        ∏ i ∈ univ \ {t}, M.cpt i z (z i) := by
    refine prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (by simpa using hi)]
    exact congrFun (M.local_ i _ _ fun j hj =>
      Function.update_of_ne (hne i j hj) _ _) _
  have hprod (z : ∀ i, V i) (u : V t) :
      M.joint (Function.update z t u) =
        M.cpt t z u * ∏ i ∈ univ \ {t}, M.cpt i z (z i) := by
    rw [Model.joint, prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ t),
      Function.update_self, hpro]
    rw [M.local_ t _ _ (fun j hj => Function.update_of_ne (hne t j hj) _ _)]
  have hdop (z : ∀ i, V i) (u : V t) :
      M.doJoint {t} x (Function.update z t u) =
        if u = x t then ∏ i ∈ univ \ {t}, M.cpt i z (z i) else 0 := by
    simp [Model.doJoint, hpro]
  unfold Model.effect marg
  simp only [mem_singleton, forall_eq]
  rw [← ho, sum_off_insert htU, sum_off_insert htU]
  refine sum_congr rfl fun z _ => ?_
  simp only [hdop, hprod, ← Finset.sum_mul, M.norm, one_mul, sum_ite_eq', mem_univ,
    ite_true]

private theorem marg_eq_one {G : Graph ι} (hG : Acyclic G) (M : Model G V)
    (x : ∀ i, V i) : marg M.joint ∅ x = 1 := by
  rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hG]

end NoChildren

private theorem joint_copy_lower {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {u : Fin n} (hu : u ∈ S) (par : ∀ i, i ∈ S → i ≠ u → Fin n)
    (hpG : ∀ i hi hne, par i hi hne ∈ G i) (hpS : ∀ i hi hne, par i hi hne ∈ S)
    (b : Fin 2) :
    let M := copyWitness G S u par hpG hpS
    let x := copyAssignment S b
    15 / 32 < M.joint x := by
  dsimp only
  let M := copyWitness G S u par hpG hpS
  let x := copyAssignment S b
  change 15 / 32 < M.joint x
  have hm : (15 / 16 : ℝ) < M.doJoint {u} x x := copy_mass_lower G S u par hpG hpS b
  rw [Model.doJoint, ite_eq_left (fun _ _ => rfl)] at hm
  have hc : M.cpt u x (x u) = 1 / 2 := by simp [M, copyWitness, copyModel, hu]
  rw [Model.joint, prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ u), hc]
  linarith

private theorem cond_lower_of_atoms {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : (∀ i, V i) → ℝ) (hf : ∀ z, 0 < f z) (h1 : ∑ z, f z = 1)
    {x w : ∀ i, V i} (hx : 15 / 32 < f x) (hw : 15 / 32 < f w)
    (d : ι) (D E : Finset ι) (hd : d ∈ D) (hne : w d ≠ x d) :
    3 / 4 < cond f E D x := by
  have hp : 0 < marg f D x := marg_pos (fun z => (hf z).le) D (hf x)
  have hle : f x ≤ marg f (E ∪ D) x := atom_le_marg f (fun z => (hf z).le) _ _
  have hfilter : (univ.filter (fun z : ∀ i, V i => ∀ i ∈ D, z i = x i)) ⊆
      (univ.filter (fun z : ∀ i, V i => ∀ i ∈ ({d} : Finset ι), z i = x i)) := by
    intro v hv
    have h := ((mem_filter.mp hv).2 d hd)
    simpa using h
  have hbound : marg f D x ≤ marg f {d} x :=
    sum_le_sum_of_subset_of_nonneg hfilter (fun z _ _ => (hf z).le)
  have hupper := marg_add_atom_le_one f (fun z => (hf z).le) h1 d hne
  unfold cond
  apply (lt_div_iff₀ hp).mpr
  linarith

/-- A copy model with a common source for T, A, and Y is a counterexample
when B is constant and intervention leaves the marginal of Y unchanged. -/
private theorem common_source_invalid {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (S : Finset (Fin n)) (u : Fin n) (hu : u ∈ S)
    (ht : r 0 ∈ S) (ha : r 2 ∈ S) (hy : r 1 ∈ S) (hb : r 3 ∉ S)
    (hpred : ∀ i ∈ S, i ≠ u → ∃ j ∈ S, j ∈ G i)
    (heffect : ∀ (M : Model G (fun i => Fin (copyCard S i))) x,
      M.effect (r 0) (r 1) x = marg M.joint {r 1} x) : False := by
  classical
  let par (i : Fin n) (hi : i ∈ S) (hne : i ≠ u) := Classical.choose (hpred i hi hne)
  have hpG i hi hne : par i hi hne ∈ G i := (Classical.choose_spec (hpred i hi hne)).2
  have hpS i hi hne : par i hi hne ∈ S := (Classical.choose_spec (hpred i hi hne)).1
  let M := copyWitness G S u par hpG hpS
  let x := copyAssignment S 0
  let w := copyAssignment S 1
  have hpos (z : ∀ i, Fin (copyCard S i)) : 0 < M.joint z :=
    prod_pos fun i _ => M.pos i z (z i)
  have hm : marg M.joint ∅ x = 1 := marg_eq_one hG M _
  have hm' : ∑ z, M.joint z = 1 := by rwa [marg_empty] at hm
  have hx : 15 / 32 < M.joint x := joint_copy_lower S hu par hpG hpS 0
  have hw : 15 / 32 < M.joint w := joint_copy_lower S hu par hpG hpS 1
  have ht' := copyAssignment_ne S ht
  have ha' := copyAssignment_ne S ha
  have hy' := copyAssignment_ne S hy
  have hB : Subsingleton (Fin (copyCard S (r 3))) := by
    simpa [copyCard, hb] using (inferInstance : Subsingleton (Fin 1))
  have hbd : cond M.joint {r 3} ∅ x = 1 := by
    simp only [cond, ← insert_eq, marg_insert_subsingleton M.joint (r 3) hB, hm, div_one]
  have hTA := cond_lower_of_atoms M.joint hpos hm' hx hw (r 0) {r 0, r 3} {r 2}
    (by simp) ht'
  have hAY := cond_lower_of_atoms M.joint hpos hm' hx hw (r 2) {r 2, r 3} {r 1}
    (by simp) ha'
  have hLo : 9 / 16 < cond M.joint {r 2} {r 0, r 3} x * cond M.joint {r 3} ∅ x *
      cond M.joint {r 1} {r 2, r 3} x := by
    rw [hbd, mul_one]
    have h := mul_lt_mul_of_pos_right hTA (show 0 < cond M.joint {r 1} {r 2, r 3} x by
      linarith)
    have h' := mul_lt_mul_of_pos_left hAY (by norm_num : (0 : ℝ) < 3 / 4)
    linarith
  have hEq := hv (copyCard S) M x
  rw [shape_eval, heffect M] at hEq
  have hsum : cond M.joint {r 2} {r 0, r 3} x * cond M.joint {r 3} ∅ x *
      cond M.joint {r 1} {r 2, r 3} x ≤ marg M.joint {r 1} x := by
    rw [← hEq]
    refine single_le_sum (a := x) (s := off {r 2, r 3} x)
      (f := fun z => cond M.joint {r 2} {r 0, r 3} z * cond M.joint {r 3} ∅ z *
        cond M.joint {r 1} {r 2, r 3} z) ?_ (by simp [off])
    intro z _
    have hc (D E : Finset (Fin n)) : 0 ≤ cond M.joint D E z :=
      div_nonneg (marg_pos (fun w => (hpos w).le) _ (hpos z)).le
        (marg_pos (fun w => (hpos w).le) _ (hpos z)).le
    exact mul_nonneg (mul_nonneg (hc _ _) (hc _ _)) (hc _ _)
  have hup := marg_add_atom_le_one M.joint (fun z => (hpos z).le) hm' (r 1) hy'
  linarith

section Separation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem ancestors_mono_graph {G H : Graph ι} (h : G.Sub H) (S : Finset ι) :
    ancestors G S ⊆ ancestors H S := by
  have hi (m : ℕ) : (addParents G)^[m] S ⊆ (addParents H)^[m] S := by
    induction m with
    | zero => exact Subset.rfl
    | succ m ih =>
      intro i hi
      simp only [Function.iterate_succ_apply', addParents, mem_union, mem_filter, mem_univ,
        true_and] at hi ⊢
      rcases hi with hi | ⟨j, hj, hji⟩
      · exact Or.inl (ih hi)
      · exact Or.inr ⟨j, ih hj, h j hji⟩
  exact hi _

private theorem ancestors_union (G : Graph ι) (P Q : Finset ι) :
    ancestors G (P ∪ Q) = ancestors G P ∪ ancestors G Q := by
  have hstep (A B : Finset ι) : addParents G (A ∪ B) = addParents G A ∪ addParents G B := by
    ext j
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    aesop
  have h (m : ℕ) : (addParents G)^[m] (P ∪ Q) =
      (addParents G)^[m] P ∪ (addParents G)^[m] Q := by
    induction m with
    | zero => rfl
    | succ m ih => simp only [Function.iterate_succ_apply', ih, hstep]
  exact h _

private theorem dsepDir_no_shared_ancestor (G : Graph ι) (t a : ι)
    (h : Disjoint (ancestors G {t}) (ancestors G {a})) :
    DSepDir G {t} {a} ∅ := by
  let L := ancestors G {t}
  let R := ancestors G {a}
  have hd : ∀ i ∈ L, i ∉ R := fun i hi hir => disjoint_left.mp h hi hir
  have hL : ∀ i ∈ L, G i ⊆ L := ancestors_closed G {t}
  have hR : ∀ i ∈ R, G i ⊆ R := ancestors_closed G {a}
  have hstay {i j : ι} (hi : i ∈ L) (hadj : moralAdj G (L ∪ R) i j) : j ∈ L := by
    rcases hadj with ⟨_, hj, hedge | hedge | ⟨c, hc, hic, hjc⟩⟩
    · exact hL i hi hedge
    · rcases mem_union.mp hj with hj | hj
      · exact hj
      · exact False.elim (hd i hi (hR j hj hedge))
    · rcases mem_union.mp hc with hc | hc
      · exact hL c hc hjc
      · exact False.elim (hd i hi (hR c hc hic))
  have hreach (m : ℕ) : (addNeighbours G (L ∪ R) ∅)^[m] {t} ⊆ L := by
    induction m with
    | zero => simpa only [Function.iterate_zero_apply, singleton_subset_iff] using
        mem_ancestors_self G (mem_singleton_self t)
    | succ m ih =>
      intro j hj
      simp only [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter,
        mem_univ, notMem_empty, true_and] at hj
      rcases hj with hj | ⟨_, i, hi, h⟩
      · exact ih hj
      · exact hstay (ih hi) h
  unfold DSepDir
  simp only [union_empty, sdiff_empty, ancestors_union]
  apply disjoint_left.mpr
  intro i hi hia
  exact hd i (hreach _ hi) (mem_ancestors_self G hia)

private theorem rank_lt_of_ancestor {G : Graph ι} (rank : ι → ℕ)
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {x y : ι} (ha : x ∈ ancestors G {y}) (hne : y ≠ x) :
    rank x < rank y := by
  obtain ⟨S, _, hx, hy, hpred⟩ := ancestor_support G univ y (mem_univ _)
    (fun _ _ => subset_univ _) x ha
  exact (support_rank rank hRank S x hx hpred y hy).2 hne

end Separation

/-- When B is outside the ancestors of T, A and Y, validity forces T and A
to be d-separated after cutting the outgoing edges from T. -/
private theorem valid_disjoint_backdoor_ta_ancestors {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (hbt : r 3 ∉ ancestors G {r 0})
    (hba : r 3 ∉ ancestors G {r 2}) (hby : r 3 ∉ ancestors G {r 1}) :
    Disjoint (ancestors (under G {r 0}) {r 0}) (ancestors (under G {r 0}) {r 2}) := by
  classical
  apply disjoint_left.mpr
  intro u hut hua
  obtain ⟨hta, hay, _⟩ := valid_ancestor_constraints hG r hr hv hty
  obtain ⟨rank, hRank⟩ := hG
  have hab : r 2 ≠ r 0 := hr.ne (by decide)
  have hat : r 2 ∉ ancestors G {r 0} := by
    intro h
    have h₁ := rank_lt_of_ancestor rank hRank hta hab
    have h₂ := rank_lt_of_ancestor rank hRank h hab.symm
    omega
  let H := under G {r 0}
  have hsub : H.Sub G := fun _ _ hj => (mem_sdiff.mp hj).1
  have hH : Acyclic H := ⟨rank, fun i j hj => hRank i j (hsub i hj)⟩
  have hvalid : ValidAll H (F.map r) (r 0) (r 1) :=
    fun card => Valid.anti hsub (hv card)
  have hcut (i : Fin n) : r 0 ∉ H i := fun h =>
    (mem_sdiff.mp h).2 (mem_singleton_self _)
  have hay' : r 2 ∈ ancestors H {r 1} := ancestor_under_of_not_ancestor G _ _ hay hat
  have huy := ancestors_singleton_subset H hay' hua
  let U := ancestors H {r 0} ∪ ancestors H {r 2} ∪ ancestors H {r 1}
  have hclosed : ∀ i ∈ U, H i ⊆ U := by
    intro i hi j hj
    simp only [U, mem_union] at hi ⊢
    rcases hi with (hi | hi) | hi
    · exact Or.inl (Or.inl (ancestors_closed H _ i hi hj))
    · exact Or.inl (Or.inr (ancestors_closed H _ i hi hj))
    · exact Or.inr (ancestors_closed H _ i hi hj)
  have hBU : r 3 ∉ U := by
    simp only [U, mem_union, not_or]
    exact ⟨⟨fun h => hbt (ancestors_mono_graph hsub _ h),
      fun h => hba (ancestors_mono_graph hsub _ h)⟩,
      fun h => hby (ancestors_mono_graph hsub _ h)⟩
  have htU : r 0 ∈ U := mem_union_left _ (mem_union_left _ (mem_ancestors_self H (by simp)))
  have haU : r 2 ∈ U := mem_union_left _ (mem_union_right _ (mem_ancestors_self H (by simp)))
  have hyU : r 1 ∈ U := mem_union_right _ (mem_ancestors_self H (by simp))
  obtain ⟨P, hPU, huP, ht, hp⟩ := ancestor_support H U (r 0) htU hclosed u hut
  obtain ⟨Q, hQU, huQ, ha, hq⟩ := ancestor_support H U (r 2) haU hclosed u hua
  obtain ⟨R, hRU, huR, hy, hr'⟩ := ancestor_support H U (r 1) hyU hclosed u huy
  let S := P ∪ Q ∪ R
  have hSU : S ⊆ U := union_subset (union_subset hPU hQU) hRU
  apply common_source_invalid hH r hvalid S u (mem_union_right _ huR)
    (mem_union_left _ (mem_union_left _ ht)) (mem_union_left _ (mem_union_right _ ha))
    (mem_union_right _ hy) (fun h => hBU (hSU h))
    (heffect := fun M x => effect_of_no_children M (hr.ne (by decide)) hcut x)
  intro i hi hne
  simp only [S, mem_union] at hi ⊢
  rcases hi with (hi | hi) | hi
  · obtain ⟨j, hj, h⟩ := hp i hi hne
    exact ⟨j, Or.inl (Or.inl hj), h⟩
  · obtain ⟨j, hj, h⟩ := hq i hi hne
    exact ⟨j, Or.inl (Or.inr hj), h⟩
  · obtain ⟨j, hj, h⟩ := hr' i hi hne
    exact ⟨j, Or.inr hj, h⟩

private theorem valid_requires_ta_separation_without_B {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (hbt : r 3 ∉ ancestors G {r 0})
    (hba : r 3 ∉ ancestors G {r 2}) (hby : r 3 ∉ ancestors G {r 1}) :
    DSep (under G {r 0}) {r 0} {r 2} ∅ := by
  have h := valid_disjoint_backdoor_ta_ancestors hG r hr hv hty hbt hba hby
  exact ⟨dsepDir_no_shared_ancestor _ _ _ h, dsepDir_no_shared_ancestor _ _ _ h.symm⟩

private theorem B_not_ancestor_of_T {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (htb : r 0 ∈ ancestors G {r 3}) : r 3 ∉ ancestors G {r 0} := by
  intro h
  obtain ⟨rank, hRank⟩ := hG
  have h₁ := rank_lt_of_ancestor rank hRank htb (hr.ne (by decide : (3 : Fin 4) ≠ 0))
  have h₂ := rank_lt_of_ancestor rank hRank h (hr.ne (by decide : (0 : Fin 4) ≠ 3))
  omega

/-- In the fourth case of the criterion, validity forces T and A to be
d-separated after cutting the outgoing edges from T. -/
theorem valid_requires_fourth_ta_separation {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∈ ancestors G {r 3}) :
    DSep (under G {r 0}) {r 0} {r 2} ∅ := by
  obtain ⟨_, _, hB⟩ := valid_ancestor_constraints hG r hr hv hty
  exact valid_requires_ta_separation_without_B hG r hr hv hty (B_not_ancestor_of_T hG r hr htb)
    (hB htb).1 (hB htb).2

section ClosedMarginal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem sum_product_remove_closed {G : Graph ι} (hG : Acyclic G)
    (p : ∀ i, (∀ j, V j) → V i → ℝ)
    (hloc : ∀ i z w, (∀ j ∈ G i, z j = w j) → p i z = p i w)
    (hnorm : ∀ i z, ∑ u, p i z u = 1)
    (L D U : Finset ι) (hL : ∀ i ∈ L, G i ⊆ L) (hD : D ⊆ L)
    (hu : Disjoint L U) (x : ∀ i, V i) :
    (∑ z ∈ off (U ∪ D) x, ∏ i ∈ U ∪ L, p i z (z i)) =
      ∑ z ∈ off D x, ∏ i ∈ L, p i z (z i) := by
  obtain ⟨rank, hRank⟩ := hG
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨m, hm, hmax⟩ := U.exists_max_image rank hne
    have hmL : m ∉ L := fun h => disjoint_left.mp hu h hm
    have hmD : m ∉ D := fun h => hmL (hD h)
    have hmU : m ∉ U.erase m := notMem_erase _ _
    have hchild (i : ι) (hi : i ∈ U.erase m ∪ L) : m ∉ G i := by
      intro hmi
      rcases mem_union.mp hi with hi | hi
      · exact (not_lt_of_ge (hmax i (mem_of_mem_erase hi))) (hRank i m hmi)
      · exact hmL (hL i hi hmi)
    have hm_self : m ∉ G m := fun h => (lt_irrefl _) (hRank m m h)
    calc
      _ = ∑ z ∈ off (insert m (U.erase m ∪ D)) x,
          ∏ i ∈ insert m (U.erase m ∪ L), p i z (z i) := by
        simp only [← insert_union, insert_erase hm]
      _ = ∑ z ∈ off (U.erase m ∪ D) x,
          ∏ i ∈ U.erase m ∪ L, p i z (z i) := by
        rw [sum_off_insert (by simp [hmU, hmD])]
        refine sum_congr rfl fun z _ => ?_
        calc
          _ = (∑ u : V m, p m z u) * ∏ i ∈ U.erase m ∪ L, p i z (z i) := by
            rw [Finset.sum_mul]
            refine sum_congr rfl fun u _ => ?_
            rw [prod_insert (by simp [hmU, hmL]), Function.update_self]
            congr 1
            · exact congrFun (hloc m _ _ fun j hj =>
                Function.update_of_ne (by rintro rfl; exact hm_self hj) _ _) u
            · refine prod_congr rfl fun i hi => ?_
              have hi' : i ≠ m := fun e => by subst i; simp [hmU, hmL] at hi
              rw [Function.update_of_ne hi']
              exact congrFun (hloc i _ _ fun j hj =>
                Function.update_of_ne (by rintro rfl; exact hchild i hi hj) _ _) (z i)
          _ = _ := by rw [hnorm, one_mul]
      _ = _ := ih _ (erase_ssubset hm) (hu.mono_right (erase_subset _ _))

private theorem effect_of_closed {G : Graph ι} (hG : Acyclic G) (M : Model G V)
    (L : Finset ι) {t y : ι} (ht : t ∉ L) (hy : y ∈ L)
    (hL : ∀ i ∈ L, G i ⊆ L) (x : ∀ i, V i) :
    M.effect t y x = marg M.joint {y} x := by
  let p (i : ι) (z : ∀ j, V j) (v : V i) : ℝ :=
    if i = t then (if v = x i then 1 else 0) else M.cpt i z v
  have ploc (i : ι) (z w : ∀ j, V j) (h : ∀ j ∈ G i, z j = w j) :
      p i z = p i w := by
    by_cases e : i = t <;> simp [p, e, M.local_ i z w h]
  have pnorm (i : ι) (z : ∀ j, V j) : ∑ u, p i z u = 1 := by
    by_cases e : i = t <;> simp [p, e, M.norm]
  have pjoint (z : ∀ j, V j) :
      M.doJoint {t} x z = ∏ i, p i z (z i) := by
    unfold Model.doJoint
    rw [prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ t)]
    have eqprod : (∏ i ∈ univ \ {t}, p i z (z i)) =
        ∏ i ∈ univ \ {t}, M.cpt i z (z i) := by
      refine prod_congr rfl fun i hi => ?_
      have hne : i ≠ t := by simpa using hi
      simp [p, hne]
    rw [eqprod]
    by_cases h : z t = x t <;> simp [p, h]
  have hu : Disjoint L (univ \ L) := disjoint_sdiff
  have hU : (univ \ L) ∪ L = univ := sdiff_union_of_subset (subset_univ L)
  have hD : (univ \ L) ∪ L.erase y = univ \ {y} := by
    ext i
    by_cases e : i = y
    · subst i
      simp [hy]
    · by_cases hi : i ∈ L <;> simp [e, hi]
  have hfilter :
      (univ.filter (fun z : ∀ i, V i => ∀ i ∈ ({y} : Finset ι), z i = x i)) =
        off (univ \ {y}) x := by
    simp [off, mem_sdiff]
  unfold Model.effect marg Model.joint
  rw [hfilter]
  simp only [pjoint]
  rw [← hD]
  conv_lhs => arg 2; intro z; rw [← hU]
  conv_rhs => arg 2; intro z; rw [← hU]
  rw [sum_product_remove_closed hG p ploc pnorm L _ _ hL (erase_subset _ _) hu,
    sum_product_remove_closed hG M.cpt M.local_ M.norm L _ _ hL (erase_subset _ _) hu]
  refine sum_congr rfl fun z _ => prod_congr rfl fun i hi => ?_
  have hne : i ≠ t := fun e => ht (e ▸ hi)
  simp [p, hne]

end ClosedMarginal

private theorem not_ancestor_if_no_children {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) {t y : ι} (hty : t ≠ y) (h : ∀ i, t ∉ G i) :
    t ∉ ancestors G {y} := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => simpa using hty
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and, not_or]
    exact ⟨ih, fun ⟨j, _, hj⟩ => h j hj⟩

/-- When B is outside the ancestors of T, A and Y, a shared ancestor of T
and Y in the graph with T's outgoing arrows cut refutes validity. -/
private theorem valid_disjoint_backdoor_ty_ancestors {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hta : r 0 ∈ ancestors G {r 2}) (hbt : r 3 ∉ ancestors G {r 0})
    (hba : r 3 ∉ ancestors G {r 2}) (hby : r 3 ∉ ancestors G {r 1}) :
    Disjoint (ancestors (under G {r 0}) {r 0}) (ancestors (under G {r 0}) {r 1}) := by
  classical
  apply disjoint_left.mpr
  intro u hut huy
  let H := under G {r 0}
  have hsub : H.Sub G := fun _ _ hj => (mem_sdiff.mp hj).1
  have hcut (i : Fin n) : r 0 ∉ H i := fun h =>
    (mem_sdiff.mp h).2 (mem_singleton_self _)
  let LT := ancestors H {r 0}
  let LY := ancestors H {r 1}
  let LA := ancestors G {r 2}
  obtain ⟨P, hPL, _, ht, hp⟩ := ancestor_support H LT (r 0)
    (mem_ancestors_self H (mem_singleton_self _)) (ancestors_closed H _) u hut
  obtain ⟨Q, hQL, huQ, hy, hq⟩ := ancestor_support H LY (r 1)
    (mem_ancestors_self H (mem_singleton_self _)) (ancestors_closed H _) u huy
  obtain ⟨R, hRL, _, ha, hpR⟩ := ancestor_support G LA (r 2)
    (mem_ancestors_self G (mem_singleton_self _)) (ancestors_closed G _) (r 0) hta
  have htQ : r 0 ∉ Q := fun h =>
    not_ancestor_if_no_children H (hr.ne (by decide)) hcut (hQL h)
  let S := P ∪ Q ∪ R
  have hBS : r 3 ∉ S := by
    simp only [S, mem_union, not_or]
    exact ⟨⟨fun h => hbt (ancestors_mono_graph hsub _ (hPL h)),
      fun h => hby (ancestors_mono_graph hsub _ (hQL h))⟩, fun h => hba (hRL h)⟩
  have hpred (i : Fin n) (hi : i ∈ S) (hne : i ≠ u) :
      ∃ j ∈ S, j ∈ G i ∧ (i ∈ Q → j ∈ Q) := by
    by_cases hiQ : i ∈ Q
    · obtain ⟨j, hj, hji⟩ := hq i hiQ hne
      exact ⟨j, mem_union_left _ (mem_union_right _ hj), hsub i hji, fun _ => hj⟩
    by_cases hiP : i ∈ P
    · obtain ⟨j, hj, hji⟩ := hp i hiP hne
      exact ⟨j, mem_union_left _ (mem_union_left _ hj), hsub i hji,
        fun h => (hiQ h).elim⟩
    have hiR : i ∈ R := by simpa [S, hiP, hiQ] using hi
    have hit : i ≠ r 0 := fun e => hiP (e ▸ ht)
    obtain ⟨j, hj, hji⟩ := hpR i hiR hit
    exact ⟨j, mem_union_right _ hj, hji, fun h => (hiQ h).elim⟩
  let par (i : Fin n) (hi : i ∈ S) (hne : i ≠ u) :=
    Classical.choose (hpred i hi hne)
  have hs i hi hne := Classical.choose_spec (hpred i hi hne)
  let K : Graph (Fin n) := fun i =>
    if hi : i ∈ S then if hne : i ≠ u then {par i hi hne} else ∅ else ∅
  have hK_cases (i j : Fin n) (hj : j ∈ K i) :
      ∃ (hi : i ∈ S) (hne : i ≠ u), j = par i hi hne := by
    by_cases hi : i ∈ S <;> by_cases hne : i ≠ u <;> simp_all [K]
  have hKG : K.Sub G := by
    intro i j hj
    obtain ⟨hi, hne, rfl⟩ := hK_cases i j hj
    exact (hs i hi hne).2.1
  have hKQ (i : Fin n) (hiQ : i ∈ Q) : K i ⊆ Q := by
    intro j hj
    obtain ⟨hi, hne, rfl⟩ := hK_cases i j hj
    exact (hs i hi hne).2.2 hiQ
  have hK : Acyclic K := by
    obtain ⟨rank, hRank⟩ := hG
    exact ⟨rank, fun i j hj => hRank i j (hKG i hj)⟩
  have hvK : ValidAll K (F.map r) (r 0) (r 1) := fun card => Valid.anti hKG (hv card)
  apply common_source_invalid hK r hvK S u (mem_union_left _ (mem_union_right _ huQ))
    (mem_union_left _ (mem_union_left _ ht)) (mem_union_right _ ha)
    (mem_union_left _ (mem_union_right _ hy)) hBS
    (heffect := fun M x => effect_of_closed hK M Q htQ hy hKQ x)
  intro i hi hne
  exact ⟨par i hi hne, (hs i hi hne).1, by simp [K, hi, hne]⟩

section AncestorPaths

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem ancestors_minimal (G : Graph ι) (S L : Finset ι) (hS : S ⊆ L)
    (hL : ∀ i ∈ L, G i ⊆ L) : ancestors G S ⊆ L := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact hS
  | succ m ih =>
    intro i hi
    simp only [Function.iterate_succ_apply', addParents, mem_union, mem_filter,
      mem_univ, true_and] at hi
    rcases hi with hi | ⟨j, hj, hji⟩
    · exact ih hi
    · exact hL j (ih hj) hji

private theorem ancestor_cases (G : Graph ι) (s i : ι) :
    s ∈ ancestors G {i} ↔ s = i ∨ ∃ j ∈ G i, s ∈ ancestors G {j} := by
  constructor
  · unfold ancestors at *
    intro hs
    suffices ∀ m v, v ∈ (addParents G)^[m] {i} →
        v = i ∨ ∃ j ∈ G i, v ∈ ancestors G {j} by
      simpa only [ancestors] using this _ s hs
    intro m
    induction m with
    | zero => intro v hv; exact Or.inl (by simpa using hv)
    | succ m ih =>
      intro v hv
      simp only [Function.iterate_succ_apply', addParents, mem_union, mem_filter,
        mem_univ, true_and] at hv
      rcases hv with hv | ⟨w, hw, hvw⟩
      · exact ih v hv
      · rcases ih w hw with rfl | ⟨j, hj, hw⟩
        · exact Or.inr ⟨v, hvw, mem_ancestors_self G (mem_singleton_self _)⟩
        · exact Or.inr ⟨j, hj, ancestors_closed G _ w hw hvw⟩
  · rintro (rfl | ⟨j, hj, hs⟩)
    · exact mem_ancestors_self G (mem_singleton_self _)
    · exact ancestors_singleton_subset G
        (ancestors_closed G _ i (mem_ancestors_self G (mem_singleton_self i)) hj) hs

private theorem support_ancestor {G : Graph ι} (hG : Acyclic G)
    (S : Finset ι) (u : ι)
    (hpred : ∀ i ∈ S, i ≠ u → ∃ j ∈ S, j ∈ G i) :
    ∀ i ∈ S, u ∈ ancestors G {i} := by
  obtain ⟨rank, hRank⟩ := hG
  intro i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    intro hi
    rw [ancestor_cases]
    by_cases e : i = u
    · exact Or.inl e.symm
    · obtain ⟨j, hj, hji⟩ := hpred i hi e
      exact Or.inr ⟨j, hji, ih j (hRank i j hji) hj⟩

private theorem no_ancestor_if_no_parents (G : Graph ι) {u t : ι}
    (hut : u ≠ t) (ht : G t = ∅) : u ∉ ancestors G {t} := by
  simp [ancestor_cases G u t, ht, hut]

end AncestorPaths

section TwoSource

variable {n : ℕ}
variable (G : Graph (Fin n)) (S : Finset (Fin n)) (t u : Fin n)

private noncomputable def orModel (e : ℝ) (he : 0 < e) (he' : e < 1) :
    Model G (fun i => Fin (copyCard S i)) where
  cpt i x v :=
    if i ∈ S then
      if i = t ∨ i = u then 1 / 2
      else if v.val = (if ∃ j ∈ G i, (x j).val = 1 then 1 else 0)
        then 1 - e else e
    else 1
  local_ i x w h := by
    have h' : (∃ j ∈ G i, (x j).val = 1) ↔ ∃ j ∈ G i, (w j).val = 1 := by
      apply exists_congr
      intro j
      by_cases hj : j ∈ G i
      · simp [hj, h j hj]
      · simp [hj]
    funext v
    simp only [h']
  pos i x v := by split_ifs <;> linarith
  norm i x := by
    by_cases hi : i ∈ S
    · by_cases hroot : i = t ∨ i = u
      · simp only [ite_eq_left hi, ite_eq_left hroot, sum_const, nsmul_eq_mul]
        change (Fintype.card (Fin (copyCard S i)) : ℝ) * (1 / 2) = 1
        rw [Fintype.card_fin]
        norm_num [copyCard, hi]
      · simp only [hi, hroot, ite_true, ite_false]
        let k := if ∃ j ∈ G i, (x j).val = 1 then 1 else 0
        change (∑ v : Fin (copyCard S i), if v.val = k then 1 - e else e) = 1
        have hk : k < 2 := by dsimp [k]; split <;> decide
        have hcard : copyCard S i = 2 := by simp [copyCard, hi]
        revert hcard
        generalize copyCard S i = d
        rintro rfl
        exact sum_copy k (by omega)
    · simp only [ite_eq_right hi, sum_const, nsmul_eq_mul, mul_one]
      change (Fintype.card (Fin (copyCard S i)) : ℝ) = 1
      rw [Fintype.card_fin]
      simp [copyCard, hi]

private def orActive (p q : Bool) (i : Fin n) : Prop :=
  (p = true ∧ t ∈ ancestors G {i}) ∨ (q = true ∧ u ∈ ancestors G {i})

private noncomputable def orAssignment (p q : Bool) (i : Fin n) : Fin (copyCard S i) := by
  classical
  exact ⟨if i ∈ S ∧ orActive G t u p q i then 1 else 0, by
    by_cases hi : i ∈ S
    · simp only [copyCard, hi, ite_true, true_and]
      split <;> decide
    · simp [copyCard, hi]⟩

private theorem orAssignment_bit (p q : Bool) (i : Fin n) :
    (orAssignment G S t u p q i).val = 1 ↔ i ∈ S ∧ orActive G t u p q i := by
  classical
  by_cases h : i ∈ S ∧ orActive G t u p q i <;> simp [orAssignment, h]

private theorem orAssignment_value (p q : Bool) (i : Fin n) :
    (orAssignment G S t u p q i).val ≤ 1 := by
  classical
  unfold orAssignment
  split
  · exact Nat.le_refl 1
  · exact Nat.zero_le 1

private noncomputable def orWitness : Model G (fun i => Fin (copyCard S i)) :=
  orModel G S t u (1 / (32 * (n + 1))) (by positivity) (by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact (div_lt_one (by positivity)).mpr (by linarith))

private theorem orWitness_atom_lower (htu : t ≠ u)
    (hpar : ∀ i, G i ⊆ S) (ht : t ∈ S) (hu : u ∈ S) (p q : Bool) :
    6 / 25 < (orWitness G S t u).joint (orAssignment G S t u p q) := by
  classical
  let z := orAssignment G S t u p q
  let e : ℝ := 1 / (32 * (n + 1))
  let M := orWitness G S t u
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he' : e ≤ 1 := by
    dsimp [e]
    have _hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hroot (i : Fin n) (hi : i ∈ S) (h : i = t ∨ i = u) :
      M.cpt i z (z i) = 1 / 2 := by simp [M, orWitness, orModel, hi, h]
  have hnonroot (i : Fin n) (hi : i ≠ t ∧ i ≠ u) : 1 - e ≤ M.cpt i z (z i) := by
    by_cases hiS : i ∈ S
    · have hrec : (z i).val = 1 ↔ ∃ j ∈ G i, (z j).val = 1 := by
        simp only [z, orAssignment_bit, orActive, hiS, true_and, ancestor_cases G t i,
          ancestor_cases G u i, Ne.symm hi.1, Ne.symm hi.2, false_or]
        constructor
        · rintro (⟨hp, j, hj, h⟩ | ⟨hq, j, hj, h⟩)
          · exact ⟨j, hj, hpar i hj, Or.inl ⟨hp, h⟩⟩
          · exact ⟨j, hj, hpar i hj, Or.inr ⟨hq, h⟩⟩
        · rintro ⟨j, hj, _, (h | h)⟩
          · exact Or.inl ⟨h.1, j, hj, h.2⟩
          · exact Or.inr ⟨h.1, j, hj, h.2⟩
      have heq : (z i).val = (if ∃ j ∈ G i, (z j).val = 1 then 1 else 0) := by
        split_ifs with h
        · exact hrec.mpr h
        · have hv : (z i).val ≤ 1 := orAssignment_value G S t u p q i
          have hn : (z i).val ≠ 1 := fun h' => h (hrec.mp h')
          omega
      change 1 - e ≤ M.cpt i z (z i)
      simp [M, orWitness, orModel, hiS, hi.1, hi.2, heq, e]
    · simpa [M, orWitness, orModel, hiS] using he
  let D := (univ.erase t : Finset (Fin n)).erase u
  have hprod : M.joint z = (1 / 2) * ((1 / 2) * ∏ i ∈ D, M.cpt i z (z i)) := by
    unfold Model.joint
    rw [← prod_erase_mul _ _ (mem_univ t),
      ← prod_erase_mul _ _ (show u ∈ univ.erase t by simp [htu.symm]),
      hroot t ht (Or.inl rfl), hroot u hu (Or.inr rfl)]
    simp only [D]
    ring
  have hC : (D.card : ℝ) ≤ n := by
    exact_mod_cast (show D.card ≤ n from by simpa using card_le_univ D)
  have hE : (n : ℝ) * e < 1 / 32 := by
    dsimp [e]
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have hlow := prod_lower D he he' (fun i => M.cpt i z (z i)) (by
    intro i hi
    exact hnonroot i ⟨ne_of_mem_erase (mem_of_mem_erase hi), ne_of_mem_erase hi⟩)
  change 6 / 25 < M.joint z
  rw [hprod]
  linarith [mul_le_mul_of_nonneg_right hC he]

end TwoSource

section FourAtoms

variable {n : ℕ} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem two_atoms_lower_marg (f : (∀ i, V i) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (D : Finset (Fin n)) (x p q : ∀ i, V i) (hne : p ≠ q)
    (hp : ∀ i ∈ D, p i = x i) (hq : ∀ i ∈ D, q i = x i) :
    f p + f q ≤ marg f D x := by
  classical
  let L := univ.filter fun z : ∀ i, V i => ∀ j ∈ D, z j = x j
  have hL : marg f D x = ∑ z ∈ L, f z := by
    unfold marg
    congr 1
    ext z
    simp [L]
  rw [hL]
  have hpq (i) (hi : i ∈ ({p, q} : Finset (∀ i, V i))) : i ∈ L := by
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact mem_filter.mpr ⟨mem_univ _, hp⟩
    · exact mem_filter.mpr ⟨mem_univ _, hq⟩
  simpa [sum_insert, hne] using sum_le_sum_of_subset_of_nonneg hpq (fun z _ _ => hf z)

private theorem two_atoms_upper_marg (f : (∀ i, V i) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (h1 : ∑ z, f z = 1) (i : Fin n) (x p q : ∀ j, V j) (hne : p ≠ q)
    (hp : p i ≠ x i) (hq : q i ≠ x i) :
    f p + f q + marg f {i} x ≤ 1 := by
  classical
  let L := univ.filter fun z : ∀ j, V j => z i = x i
  have hL : marg f {i} x = ∑ z ∈ L, f z := by
    unfold marg
    congr 1
    ext z
    simp [L]
  have hq' : q ∉ L := by simpa [L] using hq
  have hp' : p ∉ insert q L := by simp [L, hne, hp]
  rw [hL, add_assoc, ← sum_insert hq', ← sum_insert hp', ← h1]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => hf z)

private theorem or_pattern_invalid {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (M : Model G V) (haB : Subsingleton (V (r 3)))
    (z00 z01 z10 z11 : ∀ i, V i)
    (hm00 : 6 / 25 < M.joint z00) (hm01 : 6 / 25 < M.joint z01)
    (hm10 : 6 / 25 < M.joint z10) (hm11 : 6 / 25 < M.joint z11)
    (ht00 : z00 (r 0) ≠ z11 (r 0)) (ht01 : z01 (r 0) ≠ z11 (r 0))
    (ht10 : z10 (r 0) = z11 (r 0))
    (ha00 : z00 (r 2) ≠ z11 (r 2)) (ha01 : z01 (r 2) = z11 (r 2))
    (ha10 : z10 (r 2) = z11 (r 2))
    (hy00 : z00 (r 1) ≠ z11 (r 1)) (hy10 : z10 (r 1) ≠ z11 (r 1))
    (hy01 : z01 (r 1) = z11 (r 1))
    (heff : M.effect (r 0) (r 1) z11 = marg M.joint {r 1} z11) :
    (F.map r).eval M.joint z11 ≠ M.effect (r 0) (r 1) z11 := by
  let f := M.joint
  have hf (z : ∀ i, V i) : 0 < f z := prod_pos fun i _ => M.pos i z (z i)
  have hp (D : Finset (Fin n)) (z : ∀ i, V i) : 0 < marg f D z :=
    marg_pos (fun w => (hf w).le) D (hf z)
  have h1 : ∑ z, f z = 1 := by
    have hh := marg_eq_one hG M z11
    rwa [marg_empty] at hh
  have hba (z : ∀ i, V i) : cond f {r 3} ∅ z = 1 := by
    simp only [cond, ← insert_eq, marg_insert_subsingleton f (r 3) haB, div_self (hp _ _).ne']
  have hta : 9 / 10 < cond f {r 2} {r 0, r 3} z11 := by
    have hset : ({r 2, r 0, r 3} : Finset (Fin n)) = {r 3, r 0, r 2} := by
      ext i
      simp only [mem_insert, mem_singleton]
      tauto
    unfold cond
    rw [← insert_eq, hset, marg_insert_subsingleton f (r 3) haB,
      show ({r 0, r 3} : Finset (Fin n)) = {r 3, r 0} by ext i; simp [or_comm],
      marg_insert_subsingleton f (r 3) haB]
    have hmt := two_atoms_upper_marg f (fun z => (hf z).le) h1 (r 0) z11 z00 z01
      (fun e => ha00 ((congrFun e _).trans ha01)) ht00 ht01
    have hmat := two_atoms_lower_marg f (fun z => (hf z).le) {r 0, r 2} z11 z10 z11
      (fun e => hy10 (congrFun e _)) (by simp [ht10, ha10]) (by simp)
    exact (lt_div_iff₀ (hp _ _)).mpr (by linarith)
  have hay : 3 / 5 < cond f {r 1} {r 2, r 3} z11 := by
    have hset : ({r 1, r 2, r 3} : Finset (Fin n)) = {r 3, r 2, r 1} := by
      ext i
      simp only [mem_insert, mem_singleton]
      tauto
    unfold cond
    rw [← insert_eq, hset, marg_insert_subsingleton f (r 3) haB,
      show ({r 2, r 3} : Finset (Fin n)) = {r 3, r 2} by ext i; simp [or_comm],
      marg_insert_subsingleton f (r 3) haB]
    have hma := marg_add_atom_le_one f (fun z => (hf z).le) h1 (r 2) ha00
    have hmay := two_atoms_lower_marg f (fun z => (hf z).le) {r 2, r 1} z11 z01 z11
      (fun e => ht01 (congrFun e _)) (by simp [ha01, hy01]) (by simp)
    exact (lt_div_iff₀ (hp _ _)).mpr (by linarith)
  have hcy : marg f {r 1} z11 < 13 / 25 := by
    have hmy := two_atoms_upper_marg f (fun z => (hf z).le) h1 (r 1) z11 z00 z10
      (fun e => ht00 ((congrFun e _).trans ht10)) hy00 hy10
    linarith
  have hlo : 27 / 50 < cond f {r 2} {r 0, r 3} z11 *
      cond f {r 3} ∅ z11 * cond f {r 1} {r 2, r 3} z11 := by
    rw [hba, mul_one]
    exact (by norm_num : (27 / 50 : ℝ) = 9 / 10 * (3 / 5)) ▸
      mul_lt_mul'' hta hay (by norm_num) (by norm_num)
  have hsingle : cond f {r 2} {r 0, r 3} z11 * cond f {r 3} ∅ z11 *
      cond f {r 1} {r 2, r 3} z11 ≤ (F.map r).eval f z11 := by
    rw [shape_eval]
    refine single_le_sum (a := z11) (s := off {r 2, r 3} z11)
      (f := fun z => cond f {r 2} {r 0, r 3} z *
        cond f {r 3} ∅ z * cond f {r 1} {r 2, r 3} z) ?_ (by simp [off])
    intro z _
    have hc (D E : Finset (Fin n)) : 0 ≤ cond f D E z :=
      div_nonneg (hp _ _).le (hp _ _).le
    exact mul_nonneg (mul_nonneg (hc _ _) (hc _ _)) (hc _ _)
  change (F.map r).eval f z11 ≠ M.effect (r 0) (r 1) z11
  rw [heff]
  exact ne_of_gt (by linarith)

end FourAtoms


private theorem or_network_invalid {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hvalid : ValidAll G (F.map r) (r 0) (r 1))
    (S : Finset (Fin n)) (v u : Fin n) (hvu : v ≠ u) (hpar : ∀ i, G i ⊆ S)
    (hvS : v ∈ S) (huS : u ∈ S) (htS : r 0 ∈ S) (haS : r 2 ∈ S) (hyS : r 1 ∈ S)
    (hBS : r 3 ∉ S)
    (hvT : v ∈ ancestors G {r 0}) (huT : u ∉ ancestors G {r 0})
    (hvA : v ∈ ancestors G {r 2}) (huA : u ∈ ancestors G {r 2})
    (hvY : v ∉ ancestors G {r 1}) (huY : u ∈ ancestors G {r 1})
    (hTY : r 0 ∉ ancestors G {r 1}) : False := by
  let M := orWitness G S v u
  let z := orAssignment G S v u
  have htbit (p q : Bool) : (z p q (r 0)).val = 1 ↔ p = true := by
    simp [z, orAssignment_bit, htS, orActive, hvT, huT]
  have habit (p q : Bool) : (z p q (r 2)).val = 1 ↔ p = true ∨ q = true := by
    simp [z, orAssignment_bit, haS, orActive, hvA, huA]
  have hybit (p q : Bool) : (z p q (r 1)).val = 1 ↔ q = true := by
    simp [z, orAssignment_bit, hyS, orActive, hvY, huY]
  have heq (p q p' q' : Bool) (i : Fin n) (h : (z p q i).val = 1)
      (h' : (z p' q' i).val = 1) : z p q i = z p' q' i := Fin.ext (h.trans h'.symm)
  have hne (p q p' q' : Bool) (i : Fin n) (h : (z p q i).val ≠ 1)
      (h' : (z p' q' i).val = 1) : z p q i ≠ z p' q' i :=
    fun e => h ((congrArg Fin.val e).trans h')
  have hm (p q : Bool) : 6 / 25 < M.joint (z p q) :=
    orWitness_atom_lower G S v u hvu hpar hvS huS p q
  have hB : Subsingleton (Fin (copyCard S (r 3))) := by
    simpa [copyCard, hBS] using (inferInstance : Subsingleton (Fin 1))
  have ht11 : (z true true (r 0)).val = 1 := (htbit true true).mpr rfl
  have ha11 : (z true true (r 2)).val = 1 := (habit true true).mpr (Or.inl rfl)
  have hy11 : (z true true (r 1)).val = 1 := (hybit true true).mpr rfl
  have hbad := or_pattern_invalid hG r M hB (z false false) (z false true) (z true false)
    (z true true) (hm false false) (hm false true) (hm true false) (hm true true)
    (hne false false true true _ (by simp [htbit]) ht11)
    (hne false true true true _ (by simp [htbit]) ht11)
    (heq true false true true _ ((htbit true false).mpr rfl) ht11)
    (hne false false true true _ (by simp [habit]) ha11)
    (heq false true true true _ ((habit false true).mpr (Or.inr rfl)) ha11)
    (heq true false true true _ ((habit true false).mpr (Or.inl rfl)) ha11)
    (hne false false true true _ (by simp [hybit]) hy11)
    (hne true false true true _ (by simp [hybit]) hy11)
    (heq false true true true _ ((hybit false true).mpr rfl) hy11)
    (effect_of_closed hG M _ hTY (mem_ancestors_self G (mem_singleton_self _))
      (ancestors_closed G _) _)
  exact hbad (hvalid (copyCard S) M _)

/-- Independent binary signals from T and a common ancestor of A and Y
give a counterexample when they meet at A but only the latter reaches Y. -/
private theorem valid_excludes_other_ay_source {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hta : r 0 ∈ ancestors G {r 2})
    (hba : r 3 ∉ ancestors G {r 2}) (hby : r 3 ∉ ancestors G {r 1}) :
    Disjoint (ancestors (under (under G {r 0}) {r 2}) {r 2})
      (ancestors (under (under G {r 0}) {r 2}) {r 1}) := by
  classical
  let H := under (under G {r 0}) {r 2}
  have hsub : H.Sub G := fun _ _ hj => (mem_sdiff.mp (mem_sdiff.mp hj).1).1
  have hsubA : H.Sub (under G {r 2}) := fun _ _ hj =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).1, (mem_sdiff.mp hj).2⟩
  have hcut (i : Fin n) : r 0 ∉ H i := fun h =>
    (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_singleton_self _)
  apply disjoint_left.mpr
  intro u hua huy
  let LA := ancestors H {r 2}
  let LY := ancestors H {r 1}
  let DA := ancestors G {r 2}
  obtain ⟨P, hPL, huP, haP, hp⟩ := ancestor_support H LA (r 2)
    (mem_ancestors_self H (mem_singleton_self _)) (ancestors_closed H _) u hua
  obtain ⟨Q, hQL, huQ, hy, hq⟩ := ancestor_support H LY (r 1)
    (mem_ancestors_self H (mem_singleton_self _)) (ancestors_closed H _) u huy
  obtain ⟨R, hRL, ht, haR, hpR⟩ := ancestor_support G DA (r 2)
    (mem_ancestors_self G (mem_singleton_self _)) (ancestors_closed G _) (r 0) hta
  have htP : r 0 ∉ P := fun h =>
    not_ancestor_if_no_children H (hr.ne (by decide)) hcut (hPL h)
  have htQ : r 0 ∉ Q := fun h =>
    not_ancestor_if_no_children H (hr.ne (by decide)) hcut (hQL h)
  have htu : r 0 ≠ u := fun e => htQ (e ▸ huQ)
  have hnoBypass := valid_requires_A_on_directed_paths hG r hr hv
  obtain ⟨rank, hRank⟩ := hG
  have hcutA (i : Fin n) (hi : i ∈ R) : r 2 ∉ G i := by
    intro h
    have h₁ := hRank i (r 2) h
    by_cases e : i = r 2
    · subst i
      exact (lt_irrefl _) h₁
    · have h₂ := rank_lt_of_ancestor rank hRank (hRL hi) (Ne.symm e)
      omega
  have hRanc (i : Fin n) (hi : i ∈ R) : r 0 ∈ ancestors (under G {r 2}) {i} := by
    apply support_ancestor
      (hG := ⟨rank, fun i j hj => hRank i j (mem_sdiff.mp hj).1⟩) R (r 0) ?_ i hi
    intro k hk hne
    obtain ⟨j, hj, hjk⟩ := hpR k hk hne
    exact ⟨j, hj, mem_sdiff.mpr ⟨hjk, by
      simpa using (show j ≠ r 2 from fun e => hcutA k hk (e ▸ hjk))⟩⟩
  have hRQ (i : Fin n) (hi : i ∈ R) : i ∉ Q := by
    intro hiQ
    exact hnoBypass (ancestors_singleton_subset _ (ancestors_mono_graph hsubA _ (hQL hiQ))
      (hRanc i hi))
  let S := P ∪ Q ∪ R
  have hBS : r 3 ∉ S := by
    simp only [S, mem_union, not_or]
    exact ⟨⟨fun h => hba (ancestors_mono_graph hsub _ (hPL h)),
      fun h => hby (ancestors_mono_graph hsub _ (hQL h))⟩, fun h => hba (hRL h)⟩
  let K : Graph (Fin n) := fun i =>
    if i = r 0 ∨ i = u then ∅ else if i ∈ Q then G i ∩ Q else G i ∩ S
  have hQS : Q ⊆ S := fun _ h => mem_union_left _ (mem_union_right _ h)
  have hKsplit (i : Fin n) (hi : i ≠ r 0) (hiu : i ≠ u) :
      K i = if i ∈ Q then G i ∩ Q else G i ∩ S := by simp [K, hi, hiu]
  have hKG : K.Sub G := by
    intro i j hj
    by_cases e : i = r 0 ∨ i = u
    · simp [K, e] at hj
    · by_cases h : i ∈ Q <;> simp [K, e, h] at hj <;> exact hj.1
  have hKS (i : Fin n) : K i ⊆ S := by
    intro j hj
    by_cases e : i = r 0 ∨ i = u
    · simp [K, e] at hj
    · by_cases h : i ∈ Q <;> simp [K, e, h] at hj
      · exact hQS hj.2
      · exact hj.2
  have hKQ (i : Fin n) (hi : i ∈ Q) : K i ⊆ Q := by
    intro j hj
    by_cases e : i = r 0 ∨ i = u <;> simp [K, e, hi] at hj
    exact hj.2
  have hK : Acyclic K := ⟨rank, fun i j hj => hRank i j (hKG i hj)⟩
  have htKa : r 0 ∈ ancestors K {r 2} := by
    apply support_ancestor hK R (r 0) ?_ (r 2) haR
    intro i hi hne
    have hiQ := hRQ i hi
    have hiu : i ≠ u := fun e => hiQ (e ▸ huQ)
    obtain ⟨j, hj, hji⟩ := hpR i hi hne
    exact ⟨j, hj, by simp [hKsplit i hne hiu, hiQ, hji, S, hj]⟩
  have hpK (i : Fin n) (hi : i ∈ P ∪ Q) (hiu : i ≠ u) : ∃ j ∈ P ∪ Q, j ∈ K i := by
    by_cases hiQ : i ∈ Q
    · obtain ⟨j, hj, hji⟩ := hq i hiQ hiu
      have hit : i ≠ r 0 := fun e => htQ (e ▸ hiQ)
      exact ⟨j, mem_union_right _ hj, by simp [hKsplit i hit hiu, hiQ, hsub i hji, hj]⟩
    · have hiP := (mem_union.mp hi).resolve_right hiQ
      have hit : i ≠ r 0 := fun e => htP (e ▸ hiP)
      obtain ⟨j, hj, hji⟩ := hp i hiP hiu
      exact ⟨j, mem_union_left _ hj, by simp [hKsplit i hit hiu, hiQ, hsub i hji, S, hj]⟩
  have huKa := support_ancestor hK (P ∪ Q) u hpK (r 2) (mem_union_left _ haP)
  have huKy := support_ancestor hK (P ∪ Q) u hpK (r 1) (mem_union_right _ hy)
  have htKy : r 0 ∉ ancestors K {r 1} := fun h =>
    htQ (ancestors_minimal K _ Q (singleton_subset_iff.mpr hy) hKQ h)
  have huKt : u ∉ ancestors K {r 0} :=
    no_ancestor_if_no_parents K htu.symm (by simp [K])
  have htS : r 0 ∈ S := mem_union_right _ ht
  have haS : r 2 ∈ S := mem_union_right _ haR
  have hyS : r 1 ∈ S := hQS hy
  exact or_network_invalid hK r (fun card => Valid.anti hKG (hv card))
    S (r 0) u htu hKS htS (hQS huQ) htS haS hyS hBS
    (mem_ancestors_self K (mem_singleton_self _)) huKt htKa huKa htKy huKy htKy

section MoralCut

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
private theorem moralAdj_symm {G : Graph ι} {S : Finset ι} {i j : ι} :
    moralAdj G S i j → moralAdj G S j i := by
  rintro ⟨hi, hj, h | h | ⟨c, hc, hic, hjc⟩⟩
  · exact ⟨hj, hi, Or.inr (Or.inl h)⟩
  · exact ⟨hj, hi, Or.inl h⟩
  · exact ⟨hj, hi, Or.inr (Or.inr ⟨c, hc, hjc, hic⟩)⟩

private theorem dsepDir_of_closed_moral_side (G : Graph ι) (X Y Z L : Finset ι)
    (hX : X \ Z ⊆ L) (hY : Disjoint L (Y \ Z))
    (hclosed : ∀ i ∈ L, i ∉ Z → ∀ j ∉ Z,
      moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → j ∈ L) :
    DSepDir G X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  have hreach (m : ℕ) : (addNeighbours G A Z)^[m] (X \ Z) ⊆ L \ Z := by
    induction m with
    | zero => exact fun _ hi => mem_sdiff.mpr ⟨hX hi, (mem_sdiff.mp hi).2⟩
    | succ m ih =>
      intro j hj
      simp only [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter,
        mem_univ, true_and] at hj
      rcases hj with hj | ⟨hj, i, hi, h⟩
      · exact ih hj
      · obtain ⟨hiL, hiZ⟩ := mem_sdiff.mp (ih hi)
        exact mem_sdiff.mpr ⟨hclosed i hiL hiZ j hj h, hj⟩
  exact disjoint_left.mpr fun _ hi hy => disjoint_left.mp hY (mem_sdiff.mp (hreach _ hi)).1 hy

private theorem dsep_of_closed_moral_side (G : Graph ι) (X Y Z L : Finset ι)
    (hX : X \ Z ⊆ L) (hY : Disjoint L (Y \ Z))
    (hclosed : ∀ i ∈ L, i ∉ Z → ∀ j ∉ Z,
      moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → j ∈ L) :
    DSep G X Y Z := by
  refine ⟨dsepDir_of_closed_moral_side G X Y Z L hX hY hclosed,
    dsepDir_of_closed_moral_side G Y X Z (univ \ L) ?_ ?_ ?_⟩
  · intro j hj
    simp only [mem_sdiff, mem_univ, true_and]
    exact fun h => disjoint_left.mp hY h hj
  · exact disjoint_left.mpr fun j hj hx => (mem_sdiff.mp hj).2 (hX hx)
  · intro i hi hiZ j hjZ h
    simp only [mem_sdiff, mem_univ, true_and] at hi ⊢
    intro hj
    have h' := moralAdj_symm h
    rw [union_comm Y X] at h'
    exact hi (hclosed j hj hjZ i hiZ h')

end MoralCut

private theorem dsep_of_parent_cut {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (X Y Z L R : Finset ι) (hLR : Disjoint L R) (hX : X ⊆ L)
    (hY : Y ⊆ R) (hZ : Z ⊆ L) (hL : ∀ i ∈ L, G i ⊆ L)
    (hR : ∀ i ∈ R, G i ⊆ R ∪ Z) : DSep G X Y Z := by
  have hAnc : ancestors G (X ∪ Y ∪ Z) ⊆ L ∪ R := by
    apply ancestors_minimal G _ _
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · rcases mem_union.mp hi with hi | hi
        · exact mem_union_left _ (hX hi)
        · exact mem_union_right _ (hY hi)
      · exact mem_union_left _ (hZ hi)
    · intro i hi j hj
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (hL i hi hj)
      · rcases mem_union.mp (hR i hi hj) with hj | hj
        · exact mem_union_right _ hj
        · exact mem_union_left _ (hZ hj)
  refine dsep_of_closed_moral_side G X Y Z L (fun _ h => hX (mem_sdiff.mp h).1) ?_ ?_
  · exact disjoint_left.mpr fun i hi hj => disjoint_left.mp hLR hi (hY (mem_sdiff.mp hj).1)
  · intro i hi hiZ j hjZ h
    rcases h with ⟨_, hj, h | h | ⟨c, hc, hic, hjc⟩⟩
    · exact hL i hi h
    · rcases mem_union.mp (hAnc hj) with hj | hj
      · exact hj
      · rcases mem_union.mp (hR j hj h) with hh | hh
        · exact (disjoint_left.mp hLR hi hh).elim
        · exact (hiZ hh).elim
    · rcases mem_union.mp (hAnc hc) with hc | hc
      · exact hL c hc hjc
      · rcases mem_union.mp (hR c hc hic) with hh | hh
        · exact (disjoint_left.mp hLR hi hh).elim
        · exact (hiZ hh).elim

/-- If treatment is an ancestor of outcome and B is outside the
ancestors of T, A and Y, validity forces T and Y to be separated by A. -/
private theorem valid_requires_ty_separation_without_B {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (hbt : r 3 ∉ ancestors G {r 0})
    (hba : r 3 ∉ ancestors G {r 2}) (hby : r 3 ∉ ancestors G {r 1}) :
    DSep G {r 0} {r 1} {r 2} := by
  classical
  obtain ⟨hta, _, _⟩ := valid_ancestor_constraints hG r hr hv hty
  let H := under G {r 0}
  let K := under H {r 2}
  let W := ancestors H {r 0}
  let U := ancestors K {r 2}
  let V := ancestors K {r 1}
  have htW : r 0 ∈ W := mem_ancestors_self H (mem_singleton_self _)
  have haU : r 2 ∈ U := mem_ancestors_self K (mem_singleton_self _)
  have hWV : Disjoint W V :=
    (valid_disjoint_backdoor_ty_ancestors hG r hr hv hta hbt hba hby).mono_right
      (ancestors_mono_graph (fun _ _ hj => (mem_sdiff.mp hj).1) _)
  have hUV : Disjoint U V := valid_excludes_other_ay_source hG r hr hv hta hba hby
  have hsubA : K.Sub (under G {r 2}) := fun _ _ hj =>
    mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).1, (mem_sdiff.mp hj).2⟩
  apply dsep_of_parent_cut G {r 0} {r 1} {r 2} (W ∪ U) V
    (disjoint_union_left.mpr ⟨hWV, hUV⟩)
    (singleton_subset_iff.mpr (mem_union_left _ htW))
    (singleton_subset_iff.mpr (mem_ancestors_self K (mem_singleton_self _)))
    (singleton_subset_iff.mpr (mem_union_right _ haU))
  · intro i hi j hj
    by_cases ht : j = r 0
    · exact mem_union_left _ (ht ▸ htW)
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (ancestors_closed H _ i hi (mem_sdiff.mpr ⟨hj, by simpa⟩))
    · by_cases ha : j = r 2
      · exact mem_union_right _ (ha ▸ haU)
      · exact mem_union_right _ (ancestors_closed K _ i hi
          (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj, by simpa⟩, by simpa⟩))
  · intro i hi j hj
    by_cases ha : j = r 2
    · exact mem_union_right _ (mem_singleton.mpr ha)
    by_cases ht : j = r 0
    · subst j
      have h₁ : r 0 ∈ ancestors (under G {r 2}) {i} := (ancestor_cases _ _ _).mpr
        (Or.inr ⟨r 0, mem_sdiff.mpr ⟨hj, by simpa using hr.ne (by decide : (0 : Fin 4) ≠ 2)⟩,
          mem_ancestors_self _ (mem_singleton_self _)⟩)
      have h₂ : i ∈ ancestors (under G {r 2}) {r 1} := ancestors_mono_graph hsubA _ hi
      exact (valid_requires_A_on_directed_paths hG r hr hv
        (ancestors_singleton_subset _ h₂ h₁)).elim
    · exact mem_union_left _ (ancestors_closed K _ i hi
        (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hj, by simpa⟩, by simpa⟩))

/-- If treatment is an ancestor of outcome and B, validity forces
T and Y to be d-separated given A in the original graph. -/
theorem valid_requires_fourth_ty_separation {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∈ ancestors G {r 3}) :
    DSep G {r 0} {r 1} {r 2} := by
  obtain ⟨_, _, hB⟩ := valid_ancestor_constraints hG r hr hv hty
  exact valid_requires_ty_separation_without_B hG r hr hv hty (B_not_ancestor_of_T hG r hr htb)
    (hB htb).1 (hB htb).2

section ConditioningAtB

variable {n : ℕ} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem atoms_lower_marg (f : (∀ i, V i) → ℝ) (hf : ∀ z, 0 ≤ f z)
    (D : Finset (Fin n)) (x : ∀ i, V i) (W : Finset (∀ i, V i))
    (hW : ∀ z ∈ W, ∀ i ∈ D, z i = x i) : (∑ z ∈ W, f z) ≤ marg f D x := by
  classical
  let L := univ.filter fun z : ∀ i, V i => ∀ j ∈ D, z j = x j
  have hL : marg f D x = ∑ z ∈ L, f z := by
    unfold marg
    congr 1
    ext z
    simp [L]
  rw [hL]
  exact sum_le_sum_of_subset_of_nonneg
    (fun z hz => mem_filter.mpr ⟨mem_univ z, hW z hz⟩) (fun z _ _ => hf z)

end ConditioningAtB

section BinarySignal

variable {n : ℕ}

private def signalCard (S : Finset (Fin n)) (u i : Fin n) : ℕ :=
  if i ∈ S then if i = u then 4 else 2 else 1

/-- Treatment supplies one bit. Node u stores its own noise bit together
with the OR of that bit and its parents' signals. The other nodes only
store the signal. Every signal is flipped with probability e. -/
private noncomputable def signalModel (G : Graph (Fin n)) (S : Finset (Fin n)) (t u : Fin n)
    (htu : t ≠ u) (e : ℝ) (he : 0 < e) (he' : e < 1) :
    Model G (fun i => Fin (signalCard S u i)) where
  cpt i z v := if i ∈ S then
    if i = t then 1 / 2 else
      (if i = u then 1 / 2 else 1) *
        (if v.val % 2 = (if (i = u ∧ v.val / 2 = 1) ∨ ∃ j ∈ G i, (z j).val % 2 = 1
          then 1 else 0) then 1 - e else e)
    else 1
  local_ i x w h := by
    have h' : (∃ j ∈ G i, (x j).val % 2 = 1) ↔ ∃ j ∈ G i, (w j).val % 2 = 1 := by
      apply exists_congr
      intro j
      by_cases hj : j ∈ G i
      · simp [hj, h j hj]
      · simp [hj]
    funext v
    simp only [h']
  pos i x v := by
    have hp := sub_pos.mpr he'
    split_ifs <;> positivity
  norm i x := by
    by_cases hi : i ∈ S
    · by_cases ht : i = t
      · simp only [ite_eq_left hi, ite_eq_left ht, sum_const, nsmul_eq_mul]
        change (Fintype.card (Fin (signalCard S u i)) : ℝ) * (1 / 2) = 1
        rw [Fintype.card_fin]
        subst i
        norm_num [signalCard, hi, htu]
      · by_cases hu : i = u
        · have hd : signalCard S u i = 4 := by rw [signalCard, ite_eq_left hi, ite_eq_left hu]
          by_cases hP : ∃ j ∈ G i, (x j).val % 2 = 1
          · simp only [ite_eq_left hi, ite_eq_right ht, ite_eq_left hu, hP, or_true]
            revert hd
            generalize signalCard S u i = d
            rintro rfl
            norm_num [Fin.sum_univ_succ]
            ring
          · simp only [ite_eq_left hi, ite_eq_right ht, ite_eq_left hu, hP, or_false]
            simp only [hu, true_and]
            revert hd
            generalize signalCard S u i = d
            rintro rfl
            norm_num [Fin.sum_univ_succ]
            ring
        · have hd : signalCard S u i = 2 := by rw [signalCard, ite_eq_left hi, ite_eq_right hu]
          by_cases hP : ∃ j ∈ G i, (x j).val % 2 = 1
          · simp only [ite_eq_left hi, ite_eq_right ht, ite_eq_right hu, hP, or_true, one_mul]
            revert hd
            generalize signalCard S u i = d
            rintro rfl
            norm_num [Fin.sum_univ_succ]
          · simp only [ite_eq_left hi, ite_eq_right ht, hP, or_false, one_mul,
              hu, false_and, ite_false]
            revert hd
            generalize signalCard S u i = d
            rintro rfl
            norm_num [Fin.sum_univ_succ]
    · simp only [ite_eq_right hi, sum_const, nsmul_eq_mul, mul_one]
      change (Fintype.card (Fin (signalCard S u i)) : ℝ) = 1
      rw [Fintype.card_fin]
      simp [signalCard, hi]

private noncomputable def signalAssignment (G : Graph (Fin n)) (S : Finset (Fin n))
    (t u : Fin n) (p q : Bool) (i : Fin n) : Fin (signalCard S u i) := by
  classical
  refine ⟨if i ∈ S then (if i = u ∧ q = true then 2 else 0) +
    (if orActive G t u p q i then 1 else 0) else 0, ?_⟩
  unfold signalCard
  split_ifs <;> omega

private theorem signalAssignment_bit (G : Graph (Fin n)) (S : Finset (Fin n))
    (t u : Fin n) (p q : Bool) (i : Fin n) :
    (signalAssignment G S t u p q i).val % 2 = 1 ↔ i ∈ S ∧ orActive G t u p q i := by
  classical
  by_cases hi : i ∈ S
  · simp only [signalAssignment, hi, ite_true, true_and]
    by_cases hn : i = u ∧ q = true
    · rw [ite_eq_left hn]
      by_cases ha : orActive G t u p q i <;> simp only [ha, ite_true, ite_false] <;> decide
    · rw [ite_eq_right hn]
      by_cases ha : orActive G t u p q i <;> simp only [ha, ite_true, ite_false] <;> decide
  · simp only [signalAssignment, hi, ite_false, false_and]
    decide

private theorem signalAssignment_mark (G : Graph (Fin n)) (S : Finset (Fin n))
    (t u : Fin n) (p q : Bool) (i : Fin n) :
    (signalAssignment G S t u p q i).val / 2 = 1 ↔ i ∈ S ∧ i = u ∧ q = true := by
  classical
  by_cases hi : i ∈ S
  · simp only [signalAssignment, hi, ite_true, true_and]
    by_cases hn : i = u ∧ q = true
    · rw [ite_eq_left hn, iff_true_intro hn]
      by_cases ha : orActive G t u p q i <;> simp only [ha, ite_true, ite_false] <;> decide
    · rw [ite_eq_right hn, iff_false_intro hn]
      by_cases ha : orActive G t u p q i <;> simp only [ha, ite_true, ite_false] <;> decide
  · simp only [signalAssignment, hi, ite_false, false_and]
    decide

private theorem signalAssignment_eq {G : Graph (Fin n)} {S : Finset (Fin n)}
    {t u : Fin n} {p p' q q' : Bool} {i : Fin n}
    (hm : i ≠ u ∨ q = q') (ha : orActive G t u p q i ↔ orActive G t u p' q' i) :
    signalAssignment G S t u p q i = signalAssignment G S t u p' q' i := by
  classical
  apply Fin.ext
  rcases hm with hm | rfl
  · simp [signalAssignment, ha, hm]
  · simp [signalAssignment, ha]

private noncomputable def signalWitness (G : Graph (Fin n)) (S : Finset (Fin n)) (t u : Fin n)
    (htu : t ≠ u) : Model G (fun i => Fin (signalCard S u i)) :=
  signalModel G S t u htu (1 / (32 * (n + 1))) (by positivity) (by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact (div_lt_one (by positivity)).mpr (by linarith))

private theorem signalWitness_do_atom_lower (G : Graph (Fin n)) (S : Finset (Fin n)) (t u : Fin n)
    (htu : t ≠ u) (hpar : ∀ i, G i ⊆ S) (hu : u ∈ S) (p q : Bool) :
    let M := signalWitness G S t u htu
    let z := signalAssignment G S t u p q
    12 / 25 < M.doJoint {t} z z := by
  classical
  let z := signalAssignment G S t u p q
  let e : ℝ := 1 / (32 * (n + 1))
  let M := signalWitness G S t u htu
  have he : 0 ≤ e := by dsimp [e]; positivity
  have he' : e ≤ 1 := by
    dsimp [e]
    have _hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hc (i : Fin n) (hi : i ≠ t) (hiS : i ∈ S) :
      M.cpt i z (z i) = (if i = u then 1 / 2 else 1) * (1 - e) := by
    have hrec : (z i).val % 2 = 1 ↔
        (i = u ∧ (z i).val / 2 = 1) ∨ ∃ j ∈ G i, (z j).val % 2 = 1 := by
      simp only [z, signalAssignment_bit, signalAssignment_mark, orActive, hiS, true_and]
      conv_lhs =>
        rw [ancestor_cases G t i, ancestor_cases G u i]
      simp only [Ne.symm hi, false_or]
      constructor
      · rintro (⟨hp, j, hj, h⟩ | ⟨hq, rfl | ⟨j, hj, h⟩⟩)
        · exact Or.inr ⟨j, hj, hpar i hj, Or.inl ⟨hp, h⟩⟩
        · exact Or.inl ⟨rfl, rfl, hq⟩
        · exact Or.inr ⟨j, hj, hpar i hj, Or.inr ⟨hq, h⟩⟩
      · rintro (⟨rfl, _, hq⟩ | ⟨j, hj, _, (h | h)⟩)
        · exact Or.inr ⟨hq, Or.inl rfl⟩
        · exact Or.inl ⟨h.1, j, hj, h.2⟩
        · exact Or.inr ⟨h.1, Or.inr ⟨j, hj, h.2⟩⟩
    have heq : (z i).val % 2 = (if (i = u ∧ (z i).val / 2 = 1) ∨
        ∃ j ∈ G i, (z j).val % 2 = 1 then 1 else 0) := by
      split_ifs with h
      · exact hrec.mpr h
      · have hn : (z i).val % 2 ≠ 1 := fun h' => h (hrec.mp h')
        omega
    simp [M, signalWitness, signalModel, hiS, hi, heq, e]
  let D := (univ.erase t : Finset (Fin n)).erase u
  have hprod : M.doJoint {t} z z = ((1 / 2) * (1 - e)) *
      ∏ i ∈ D, M.cpt i z (z i) := by
    rw [Model.doJoint, ite_eq_left (fun _ _ => rfl), ← erase_eq]
    rw [← prod_erase_mul _ _ (show u ∈ univ.erase t by simp [htu.symm]),
      hc u htu.symm hu]
    simp only [D, ite_true]
    ring
  have hD : u ∉ D := notMem_erase _ _
  have hC : ((insert u D).card : ℝ) ≤ n := by
    exact_mod_cast (show (insert u D).card ≤ n from by simpa using card_le_univ (insert u D))
  have hE : (n : ℝ) * e < 1 / 32 := by
    dsimp [e]
    rw [mul_one_div]
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  let f (i : Fin n) : ℝ := if i = u then 1 - e else M.cpt i z (z i)
  have hlow := prod_lower (insert u D) he he' f (by
    intro i hi
    by_cases hiu : i = u
    · simp [f, hiu]
    · have hiD := (mem_insert.mp hi).resolve_left hiu
      have hit : i ≠ t := ne_of_mem_erase (mem_of_mem_erase hiD)
      by_cases hiS : i ∈ S
      · simp [f, hiu, hc i hit hiS]
      · simpa [f, hiu, M, signalWitness, signalModel, hiS] using he)
  have hprodD : (∏ i ∈ D, f i) = ∏ i ∈ D, M.cpt i z (z i) := by
    refine prod_congr rfl fun i hi => ?_
    simp [f, ne_of_mem_erase hi]
  rw [prod_insert hD, hprodD] at hlow
  simp only [f, ite_true] at hlow
  change 12 / 25 < M.doJoint {t} z z
  rw [hprod, mul_assoc]
  linarith [mul_le_mul_of_nonneg_right hC he]

private theorem signalWitness_atom_lower (G : Graph (Fin n)) (S : Finset (Fin n)) (t u : Fin n)
    (htu : t ≠ u) (hpar : ∀ i, G i ⊆ S) (ht : t ∈ S) (hu : u ∈ S) (p q : Bool) :
    let M := signalWitness G S t u htu
    let z := signalAssignment G S t u p q
    6 / 25 < M.joint z := by
  let M := signalWitness G S t u htu
  let z := signalAssignment G S t u p q
  have hh := signalWitness_do_atom_lower G S t u htu hpar hu p q
  change 12 / 25 < M.doJoint {t} z z at hh
  rw [Model.doJoint, ite_eq_left (fun _ _ => rfl)] at hh
  have ht' : M.cpt t z (z t) = 1 / 2 := by simp [M, signalWitness, signalModel, ht]
  change 6 / 25 < M.joint z
  rw [Model.joint, prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ t), ht']
  linarith

end BinarySignal

section SignalEstimates

variable {n : ℕ} {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem cond_lower_of_concentration (f : (∀ i, V i) → ℝ) (hf : ∀ z, 0 < f z)
    (h1 : ∑ z, f z = 1) (D C : Finset (Fin n)) (x : ∀ i, V i) (W : Finset (∀ i, V i))
    (hx : 6 / 25 < f x) (hW : 24 / 25 < ∑ z ∈ W, f z)
    (hW' : ∀ z ∈ W, (∀ i ∈ C, z i = x i) → ∀ i ∈ D, z i = x i) :
    6 / 7 < cond f D C x := by
  classical
  let L (I : Finset (Fin n)) := univ.filter fun z : ∀ i, V i => ∀ i ∈ I, z i = x i
  have hL (I : Finset (Fin n)) : marg f I x = ∑ z ∈ L I, f z := by
    unfold marg
    congr 1
    ext z
    simp [L]
  have hsub : L (D ∪ C) ⊆ L C := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_filter.mp hz).2 i (mem_union_right _ hi)⟩
  have hd : Disjoint (L C \ L (D ∪ C)) W := by
    apply disjoint_left.mpr
    intro z hz hzW
    obtain ⟨hz₁, hz₂⟩ := mem_sdiff.mp hz
    apply hz₂
    have hh := (mem_filter.mp hz₁).2
    exact mem_filter.mpr ⟨mem_univ _, fun i hi =>
      (mem_union.mp hi).elim (hW' z hzW hh i) (hh i)⟩
  have hmass : (∑ z ∈ L C \ L (D ∪ C), f z) + (∑ z ∈ W, f z) ≤ 1 := by
    rw [← sum_union hd, ← h1]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun z _ _ => (hf z).le)
  have hdecomp : (∑ z ∈ L C \ L (D ∪ C), f z) + marg f (D ∪ C) x = marg f C x := by
    rw [hL, hL, sum_sdiff hsub]
  have hm := atom_le_marg f (fun z => (hf z).le) (D ∪ C) x
  exact (lt_div_iff₀ (marg_pos (fun z => (hf z).le) _ (hf x))).mpr (by linarith)

private theorem signal_pattern_invalid {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (M : Model G V) (z00 x z10 z11 : ∀ i, V i)
    (hm00 : 6 / 25 < M.joint z00) (hm01 : 6 / 25 < M.joint x)
    (hm10 : 6 / 25 < M.joint z10) (hm11 : 6 / 25 < M.joint z11)
    (ht10 : z10 (r 0) ≠ x (r 0)) (ht11 : z11 (r 0) ≠ x (r 0))
    (hb00 : z00 (r 3) ≠ x (r 3)) (hb10 : z10 (r 3) = x (r 3))
    (hb11 : z11 (r 3) = x (r 3)) (hne : z10 ≠ z11)
    (hy11 : z11 (r 1) = x (r 1)) (hy10 : z10 (r 2) = x (r 2) → z10 (r 1) = x (r 1))
    (heff : M.effect (r 0) (r 1) x < 13 / 25) :
    (F.map r).eval M.joint x ≠ M.effect (r 0) (r 1) x := by
  classical
  let f := M.joint
  have hf (z : ∀ i, V i) : 0 < f z := prod_pos fun i _ => M.pos i z (z i)
  have hp (D : Finset (Fin n)) (z : ∀ i, V i) : 0 < marg f D z :=
    marg_pos (fun w => (hf w).le) D (hf z)
  have h1 : ∑ z, f z = 1 := by
    have hh := marg_eq_one hG M x
    rwa [marg_empty] at hh
  have h0010 : z00 ≠ z10 := fun e => hb00 ((congrFun e _).trans hb10)
  have h0011 : z00 ≠ z11 := fun e => hb00 ((congrFun e _).trans hb11)
  let W₁ : Finset (∀ i, V i) := {x, z10, z11}
  have hs₁ : ∑ z ∈ W₁, f z = f x + (f z10 + f z11) := by
    have h10x : z10 ≠ x := fun e => ht10 (congrFun e _)
    have h11x : z11 ≠ x := fun e => ht11 (congrFun e _)
    simp [W₁, sum_insert, h10x.symm, h11x.symm, hne]
  let W : Finset (∀ i, V i) := insert z00 W₁
  have h00x : z00 ≠ x := fun e => hb00 (congrFun e _)
  have hs : 24 / 25 < ∑ z ∈ W, f z := by
    rw [sum_insert (show z00 ∉ W₁ by simp [W₁, h0010, h0011, h00x]), hs₁]
    linarith
  have hb : 18 / 25 < cond f {r 3} ∅ x := by
    have h := atoms_lower_marg f (fun z => (hf z).le) {r 3} x W₁ (by
      intro z hz
      simp only [W₁, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · simp
      · simpa using hb10
      · simpa using hb11)
    rw [hs₁] at h
    rw [cond, union_empty, marg_eq_one hG M, div_one]
    linarith
  have hta : 6 / 7 < cond f {r 2} {r 0, r 3} x := by
    apply cond_lower_of_concentration f hf h1 _ _ x W hm01 hs
    intro z hz h
    simp only [W, W₁, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (hb00 (h _ (by simp))).elim
    · simp
    · exact (ht10 (h _ (by simp))).elim
    · exact (ht11 (h _ (by simp))).elim
  have hay : 6 / 7 < cond f {r 1} {r 2, r 3} x := by
    apply cond_lower_of_concentration f hf h1 _ _ x W hm01 hs
    intro z hz h
    simp only [W, W₁, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (hb00 (h _ (by simp))).elim
    · simp
    · simpa using hy10 (h _ (by simp))
    · simpa using hy11
  have hlo : 13 / 25 < cond f {r 2} {r 0, r 3} x *
      cond f {r 3} ∅ x * cond f {r 1} {r 2, r 3} x := by
    apply lt_trans (show (13 / 25 : ℝ) < (6 / 7) * (18 / 25) * (6 / 7) by norm_num)
    exact mul_lt_mul'' (mul_lt_mul'' hta hb (by norm_num) (by norm_num)) hay
      (by norm_num) (by norm_num)
  have hsingle : cond f {r 2} {r 0, r 3} x * cond f {r 3} ∅ x *
      cond f {r 1} {r 2, r 3} x ≤ (F.map r).eval f x := by
    rw [shape_eval]
    refine single_le_sum (a := x) (s := off {r 2, r 3} x)
      (f := fun z => cond f {r 2} {r 0, r 3} z *
        cond f {r 3} ∅ z * cond f {r 1} {r 2, r 3} z) ?_ (by simp [off])
    intro z _
    have hc (D E : Finset (Fin n)) : 0 ≤ cond f D E z :=
      div_nonneg (hp _ _).le (hp _ _).le
    exact mul_nonneg (mul_nonneg (hc _ _) (hc _ _)) (hc _ _)
  exact ne_of_gt (by change M.effect (r 0) (r 1) x < (F.map r).eval f x; linarith)

end SignalEstimates

private theorem ancestor_bar_of_not_ancestor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) {b u y : ι} (hu : u ∈ ancestors G {y}) (hub : u ∉ ancestors G {b}) :
    u ∈ ancestors (bar G {b}) {y} := by
  unfold ancestors at hu ⊢
  generalize Fintype.card ι = m at hu ⊢
  induction m generalizing u with
  | zero => exact hu
  | succ m ih =>
    simp only [Function.iterate_succ_apply', addParents, mem_union, mem_filter,
      mem_univ, true_and] at hu ⊢
    rcases hu with hu | ⟨j, hj, huj⟩
    · exact Or.inl (ih hub hu)
    · have hjb : j ∉ ancestors G {b} := fun h => hub (ancestors_closed G _ j h huj)
      have hjb' : j ∉ ({b} : Finset ι) := fun h => hjb (mem_ancestors_self G h)
      exact Or.inr ⟨j, ih hjb hj, by simpa [bar, hjb'] using huj⟩

private theorem ancestor_bar_at_source {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} (hG : Acyclic G) {t y : ι} (ht : t ∈ ancestors G {y}) :
    t ∈ ancestors (bar G {t}) {y} := by
  classical
  obtain ⟨S, _, _, hy, hp⟩ := ancestor_support G univ y (mem_univ _) (fun _ _ => subset_univ _) t ht
  obtain ⟨rank, hr⟩ := hG
  have hs : (bar G {t}).Sub G := fun i => by
    by_cases h : i = t <;> simp [bar, h]
  apply support_ancestor (hG := ⟨rank, fun i j hj => hr i j (hs i hj)⟩) S t ?_ y hy
  intro i hi hne
  obtain ⟨j, hj, hji⟩ := hp i hi hne
  exact ⟨j, hj, by simpa [bar, hne] using hji⟩

private theorem shared_B_signal_invalid {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (u : Fin n)
    (hut : u ∉ ancestors G {r 0}) (hub : u ∈ ancestors G {r 3}) (huy : u ∈ ancestors G {r 1})
    (hub' : u ≠ r 3) (htb : r 0 ∈ ancestors G {r 3}) (hta : r 0 ∈ ancestors G {r 2})
    (hay : r 2 ∈ ancestors G {r 1}) (hat : r 2 ∉ ancestors G {r 0}) : False := by
  classical
  let K := bar G {r 0}
  have hKG : K.Sub G := fun i => by by_cases h : i = r 0 <;> simp [K, bar, h]
  have hK : Acyclic K := by
    obtain ⟨rank, hRank⟩ := hG
    exact ⟨rank, fun i j hj => hRank i j (hKG i hj)⟩
  have htu : r 0 ≠ u := fun e => hut (e ▸ mem_ancestors_self G (mem_singleton_self (r 0)))
  have huKt : u ∉ ancestors K {r 0} := fun h => hut (ancestors_mono_graph hKG _ h)
  have htKt : r 0 ∈ ancestors K {r 0} := mem_ancestors_self K (mem_singleton_self _)
  have huKb : u ∈ ancestors K {r 3} := ancestor_bar_of_not_ancestor G hub hut
  have htKb : r 0 ∈ ancestors K {r 3} := ancestor_bar_at_source hG htb
  have htKa : r 0 ∈ ancestors K {r 2} := ancestor_bar_at_source hG hta
  have haKy : r 2 ∈ ancestors K {r 1} := ancestor_bar_of_not_ancestor G hay hat
  have huKy : u ∈ ancestors K {r 1} := ancestor_bar_of_not_ancestor G huy hut
  let M := signalWitness K univ (r 0) u htu
  let z := signalAssignment K univ (r 0) u
  have hm (p q : Bool) : 6 / 25 < M.joint (z p q) :=
    signalWitness_atom_lower K univ (r 0) u htu (fun _ => subset_univ _) (mem_univ _) (mem_univ _) p q
  have hbit (p q : Bool) (i : Fin n) : (z p q i).val % 2 = 1 ↔ orActive K (r 0) u p q i := by
    simp [z, signalAssignment_bit]
  have hne (p q p' q' : Bool) (i : Fin n) (h : ¬ orActive K (r 0) u p q i)
      (h' : orActive K (r 0) u p' q' i) : z p q i ≠ z p' q' i := by
    intro e
    exact h ((hbit p q i).mp (e ▸ (hbit p' q' i).mpr h'))
  have heq (p q p' q' : Bool) (i : Fin n) (hc : i ≠ u ∨ q = q')
      (h : orActive K (r 0) u p q i ↔ orActive K (r 0) u p' q' i) :
      z p q i = z p' q' i := signalAssignment_eq hc h
  have hb0 : (z false false (r 3)) ≠ z false true (r 3) :=
    hne false false false true _ (by simp [orActive]) (by simp [orActive, huKb])
  have ht0 : z false false (r 0) = z false true (r 0) :=
    heq false false false true _ (Or.inl htu) (by simp [orActive, huKt])
  have hy0 : z false false (r 1) ≠ z false true (r 1) :=
    hne false false false true _ (by simp [orActive]) (by simp [orActive, huKy])
  have hY : z true false (r 2) = z false true (r 2) →
      z true false (r 1) = z false true (r 1) := by
    intro he
    by_cases hua : u ∈ ancestors G {r 2}
    · have huKa : u ∈ ancestors K {r 2} := ancestor_bar_of_not_ancestor G hua hut
      have htKy := ancestors_singleton_subset K haKy htKa
      have huy' : r 1 ≠ u := by
        intro e
        obtain ⟨rank, hRank⟩ := hG
        have hh : r 2 ≠ r 1 := hr.ne (by decide)
        have h₁ := rank_lt_of_ancestor rank hRank hay hh.symm
        have h₂ := rank_lt_of_ancestor rank hRank (show r 1 ∈ ancestors G {r 2} by simpa [e] using hua) hh
        omega
      exact heq true false false true _ (Or.inl huy') (by simp [orActive, htKy, huKy])
    · have huKa : u ∉ ancestors K {r 2} := fun h => hua (ancestors_mono_graph hKG _ h)
      exact (hne false true true false _ (by simp [orActive, huKa])
        (by simp [orActive, htKa]) he.symm).elim
  have hd : z true false ≠ z true true := by
    intro e
    have h0 : ¬ (z true false u).val / 2 = 1 := by simp [z, signalAssignment_mark]
    have h1 : (z true true u).val / 2 = 1 := by simp [z, signalAssignment_mark]
    exact h0 (congrFun e u ▸ h1)
  have hE := signalWitness_do_atom_lower K univ (r 0) u htu (fun _ => subset_univ _) (mem_univ _) false false
  have hdo : M.doJoint {r 0} (z false false) = M.doJoint {r 0} (z false true) :=
    M.doJoint_congr _ (by simpa using ht0)
  have hbound := marg_add_atom_le_one _ (M.doJoint_nonneg {r 0} (z false false))
    (M.sum_doJoint hK {r 0} (z false false)) (r 1) hy0
  rw [hdo] at hbound
  have hEff : M.effect (r 0) (r 1) (z false true) < 13 / 25 := by
    have h' : 12 / 25 < M.doJoint {r 0} (z false true) (z false false) := by
      rw [← hdo]
      exact hE
    unfold Model.effect
    linarith
  have hbad := signal_pattern_invalid hK r M (z false false) (z false true) (z true false)
    (z true true) (hm false false) (hm false true) (hm true false) (hm true true)
    (hne false true true false _ (by simp [orActive, huKt]) (by simp [orActive, htKt])).symm
    (hne false true true true _ (by simp [orActive, huKt]) (by simp [orActive, htKt])).symm
    hb0
    (heq true false false true _ (Or.inl hub'.symm) (by simp [orActive, htKb, huKb]))
    (heq true true false true _ (Or.inr rfl) (by simp [orActive, htKb, huKb])) hd
    (heq true true false true _ (Or.inr rfl) (by simp [orActive, huKy])) hY hEff
  exact hbad (Valid.anti hKG (hv (signalCard univ u)) M _)

/-- If T is an ancestor of both Y and B, validity forces B to be
d-separated from A and Y given T. -/
theorem valid_requires_fourth_B_separation {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∈ ancestors G {r 3}) :
    DSep G {r 3} {r 2, r 1} {r 0} := by
  classical
  obtain ⟨hta, hay, hB⟩ := valid_ancestor_constraints hG r hr hv hty
  obtain ⟨hba, hby⟩ := hB htb
  have hbt := B_not_ancestor_of_T hG r hr htb
  let H := under G {r 0}
  have hsub : H.Sub G := fun _ _ hj => (mem_sdiff.mp hj).1
  let W := ancestors H {r 0}
  let A := ancestors H {r 2}
  let Y := ancestors H {r 1}
  let B := ancestors H {r 3}
  have htW : r 0 ∈ W := mem_ancestors_self H (mem_singleton_self _)
  have hW (i : Fin n) (hi : i ∈ W) : G i ⊆ W := by
    intro j hj
    by_cases e : j = r 0
    · exact e ▸ htW
    · exact ancestors_closed H _ i hi (mem_sdiff.mpr ⟨hj, by simpa⟩)
  have haA : r 2 ∈ A := mem_ancestors_self H (mem_singleton_self _)
  have hyY : r 1 ∈ Y := mem_ancestors_self H (mem_singleton_self _)
  have hbB : r 3 ∈ B := mem_ancestors_self H (mem_singleton_self _)
  have hWA : Disjoint W A := valid_disjoint_backdoor_ta_ancestors hG r hr hv hty hbt hba hby
  have hWY : Disjoint W Y := valid_disjoint_backdoor_ty_ancestors hG r hr hv hta hbt hba hby
  have hat : r 2 ∉ ancestors G {r 0} := by
    intro h
    obtain ⟨rank, hRank⟩ := hG
    have h₁ := rank_lt_of_ancestor rank hRank hta (hr.ne (by decide : (2 : Fin 4) ≠ 0))
    have h₂ := rank_lt_of_ancestor rank hRank h (hr.ne (by decide : (0 : Fin 4) ≠ 2))
    omega
  have hayH : r 2 ∈ Y := ancestor_under_of_not_ancestor G _ _ hay hat
  have hBY : Disjoint B Y := by
    apply disjoint_left.mpr
    intro u hub huy
    have huW : u ∉ W := fun h => disjoint_left.mp hWY h huy
    have hut : u ∉ ancestors G {r 0} := fun h =>
      huW (ancestors_minimal G _ W (singleton_subset_iff.mpr htW) hW h)
    have huyG := ancestors_mono_graph hsub _ huy
    have hub' : u ≠ r 3 := fun e => hby (e ▸ huyG)
    exact shared_B_signal_invalid hG r hr hv u hut (ancestors_mono_graph hsub _ hub)
      huyG hub' htb hta hay hat
  have hBA : Disjoint B A := hBY.mono_right (ancestors_singleton_subset H hayH)
  apply dsep_of_parent_cut G {r 3} {r 2, r 1} {r 0} (W ∪ B) (A ∪ Y)
    (disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hWA, hWY⟩,
      disjoint_union_right.mpr ⟨hBA, hBY⟩⟩)
    (singleton_subset_iff.mpr (mem_union_right _ hbB))
    (insert_subset (mem_union_left _ haA) (singleton_subset_iff.mpr (mem_union_right _ hyY)))
    (singleton_subset_iff.mpr (mem_union_left _ htW))
  · intro i hi j hj
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (hW i hi hj)
    · by_cases e : j = r 0
      · exact mem_union_left _ (e ▸ htW)
      · exact mem_union_right _ (ancestors_closed H _ i hi (mem_sdiff.mpr ⟨hj, by simpa⟩))
  · intro i hi j hj
    by_cases e : j = r 0
    · exact mem_union_right _ (mem_singleton.mpr e)
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (mem_union_left _
        (ancestors_closed H _ i hi (mem_sdiff.mpr ⟨hj, by simpa⟩)))
    · exact mem_union_left _ (mem_union_right _
        (ancestors_closed H _ i hi (mem_sdiff.mpr ⟨hj, by simpa⟩)))

/-- On every DAG where T is an ancestor of both Y and B, validity implies
the fourth disjunct of the criterion. -/
theorem necessary_effectful_with_descendant_B {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∈ ancestors G {r 3}) :
    C.Holds G r := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty,
    LawfulSingleton.insert_empty_eq]
  exact Or.inr (Or.inr (Or.inr ⟨hty, htb,
    valid_requires_fourth_ta_separation hG r hr hv hty htb,
    valid_requires_fourth_ty_separation hG r hr hv hty htb,
    valid_requires_fourth_B_separation hG r hr hv hty htb⟩))

section ConditionedGraph

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem sub_under (G : Graph ι) (S : Finset ι) :
    (under G S).Sub G := fun _ _ h => (mem_sdiff.mp h).1

private theorem acyclic_sub {G H : Graph ι} (h : G.Sub H) (hh : Acyclic H) :
    Acyclic G := by
  obtain ⟨rank, hr⟩ := hh
  exact ⟨rank, fun i j hij => hr i j (h i hij)⟩

private theorem ancestors_mono_set (G : Graph ι) {S U : Finset ι} (h : S ⊆ U) :
    ancestors G S ⊆ ancestors G U :=
  ancestors_minimal G S _ (fun _ hi => mem_ancestors_self G (h hi)) (ancestors_closed G U)

private theorem ancestors_under_conditioned (G : Graph ι) {S Z : Finset ι} (h : Z ⊆ S) :
    ancestors (under G Z) S = ancestors G S := by
  apply Subset.antisymm (ancestors_mono_graph (sub_under G Z) S)
  apply ancestors_minimal G S _ (fun _ hi => mem_ancestors_self _ hi)
  intro i hi j hj
  by_cases hz : j ∈ Z
  · exact mem_ancestors_self _ (h hz)
  · exact ancestors_closed (under G Z) S i hi (mem_sdiff.mpr ⟨hj, hz⟩)

private theorem dsep_under_conditioned (G : Graph ι) (X Y Z W : Finset ι) (h : W ⊆ Z) :
    DSep (under G W) X Y Z ↔ DSep G X Y Z := by
  have aux (U V : Finset ι) : DSepDir (under G W) U V Z ↔ DSepDir G U V Z := by
    have hAnc := ancestors_under_conditioned G
      (show W ⊆ U ∪ V ∪ Z from fun _ hi => mem_union_right _ (h hi))
    unfold DSepDir
    rw [hAnc]
    let A := ancestors G (U ∪ V ∪ Z)
    have hEq (m : ℕ) :
        (addNeighbours (under G W) A Z)^[m] (U \ Z) =
          (addNeighbours G A Z)^[m] (U \ Z) := by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
        let L := (addNeighbours G A Z)^[m] (U \ Z)
        have havoid (p : ℕ) (j : ι)
            (hj : j ∈ (addNeighbours G A Z)^[p] (U \ Z)) : j ∉ Z := by
          induction p with
          | zero => exact (mem_sdiff.mp hj).2
          | succ p ihp =>
            rw [Function.iterate_succ_apply'] at hj
            rcases mem_union.mp hj with hj | hj
            · exact ihp hj
            · exact (mem_filter.mp hj).2.1
        change addNeighbours (under G W) A Z L = addNeighbours G A Z L
        ext j
        simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and]
        apply or_congr_right
        apply and_congr_right
        intro hj
        apply exists_congr
        intro i
        apply and_congr_right
        intro hi
        have hiW : i ∉ W := fun hiW => havoid m i hi (h hiW)
        have hjW : j ∉ W := fun hjW => hj (h hjW)
        simp [moralAdj, under, hiW, hjW]
    change Disjoint ((addNeighbours (under G W) A Z)^[Fintype.card ι] (U \ Z)) _ ↔
      Disjoint ((addNeighbours G A Z)^[Fintype.card ι] (U \ Z)) _
    rw [hEq]
  exact and_congr (aux X Y) (aux Y X)

private theorem under_comm (G : Graph ι) (X Y : Finset ι) :
    under (under G X) Y = under (under G Y) X := by
  funext i
  ext j
  simp only [under, mem_sdiff]
  tauto

private theorem closed_moral_region (G : Graph ι) (A Z U : Finset ι) :
    ∀ i ∈ (addNeighbours G A Z)^[Fintype.card ι] U, ∀ j ∉ Z,
      moralAdj G A i j → j ∈ (addNeighbours G A Z)^[Fintype.card ι] U := by
  let f := addNeighbours G A Z
  have hsub (m : ℕ) : f^[m] U ⊆ f^[m + 1] U := by
    rw [Function.iterate_succ_apply']
    exact subset_union_left
  have hcard (m : ℕ) (h : f^[m] U ≠ f^[m + 1] U) :
      m < (f^[m + 1] U).card := by
    induction m with
    | zero => exact (card_lt_card (ssubset_of_subset_of_ne (hsub 0) h)).pos
    | succ m ih =>
      have hn : f^[m] U ≠ f^[m + 1] U := fun e => h (calc
        f^[m + 1] U = f (f^[m] U) := Function.iterate_succ_apply' _ _ _
        _ = f (f^[m + 1] U) := congrArg f e
        _ = f^[m + 1 + 1] U := (Function.iterate_succ_apply' _ _ _).symm)
      have h₁ := ih hn
      have h₂ := card_lt_card (ssubset_of_subset_of_ne (hsub (m + 1)) h)
      omega
  have hfix : f^[Fintype.card ι] U = f (f^[Fintype.card ι] U) := by
    by_contra hne
    exact (not_lt_of_ge (card_le_univ _)) (hcard _ (by
      rw [Function.iterate_succ_apply']; exact hne))
  intro i hi j hj hadj
  rw [hfix]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, hadj⟩)

private theorem subset_moral_region (G : Graph ι) (A Z U : Finset ι) (m : ℕ) :
    U ⊆ (addNeighbours G A Z)^[m] U := by
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left

private theorem ancestor_in_same_moral_side (G : Graph ι) (A Z L : Finset ι)
    (hA : ∀ i ∈ A, G i ⊆ A)
    (hclosed : ∀ i ∈ L, i ∉ Z → ∀ j ∉ Z, moralAdj G A i j → j ∈ L)
    {u v : ι} (hv : v ∈ A) (huv : u ∈ ancestors G {v}) (huZ : u ∉ ancestors G Z) :
    u ∈ L ↔ v ∈ L := by
  have aux (m : ℕ) (i : ι) (hi : i ∈ (addParents G)^[m] {v}) :
      i ∈ A ∧ (i ∉ ancestors G Z → (i ∈ L ↔ v ∈ L)) := by
    induction m generalizing i with
    | zero =>
      have e : i = v := mem_singleton.mp hi
      subst i
      exact ⟨hv, fun _ => Iff.rfl⟩
    | succ m ih =>
      simp only [Function.iterate_succ_apply', addParents, mem_union, mem_filter,
        mem_univ, true_and] at hi
      rcases hi with hi | ⟨j, hj, hij⟩
      · exact ih i hi
      · obtain ⟨hjA, hjL⟩ := ih j hj
        have hiA := hA j hjA hij
        refine ⟨hiA, fun hiZ => ?_⟩
        have hjZ : j ∉ ancestors G Z := fun h => hiZ (ancestors_closed G Z j h hij)
        have e₁ : i ∉ Z := fun h => hiZ (mem_ancestors_self G h)
        have e₂ : j ∉ Z := fun h => hjZ (mem_ancestors_self G h)
        have he : moralAdj G A i j := ⟨hiA, hjA, Or.inr (Or.inl hij)⟩
        exact (show i ∈ L ↔ j ∈ L from
          ⟨fun h => hclosed i h e₁ j e₂ he,
            fun h => hclosed j h e₂ i e₁ (moralAdj_symm he)⟩).trans (hjL hjZ)
  exact (aux _ _ huv).2 huZ

private theorem not_dsep_of_ancestor_avoiding (G : Graph ι) {u v : ι} {Z : Finset ι}
    (huv : u ∈ ancestors G {v}) (huZ : u ∉ ancestors G Z) :
    ¬ DSep G {u} {v} Z := by
  intro h
  let A := ancestors G ({v} ∪ {u} ∪ Z)
  let L := (addNeighbours G A Z)^[Fintype.card ι] ({v} \ Z)
  have hvZ : v ∉ Z := fun hv =>
    huZ (ancestors_singleton_subset G (mem_ancestors_self G hv) huv)
  have hv : v ∈ L :=
    subset_moral_region G A Z _ _ (mem_sdiff.mpr ⟨mem_singleton_self _, hvZ⟩)
  have hu : u ∈ L := (ancestor_in_same_moral_side G A Z L (ancestors_closed G _)
    (fun i hi _ j hj => closed_moral_region G A Z _ i hi j hj)
    (mem_ancestors_self G (by simp)) huv huZ).mpr hv
  exact disjoint_left.mp h.2 hu (mem_sdiff.mpr ⟨mem_singleton_self _,
    fun hZ => huZ (mem_ancestors_self G hZ)⟩)

private theorem separate_ancestor_given_more (G : Graph ι) {t a y b : ι}
    (hta : t ∈ ancestors G {a}) (htb : t ∉ ancestors G {b}) (hyb : y ≠ b)
    (hd : DSep G {y} {a} {b}) :
    DSep G {t} {y} {a, b} := by
  classical
  let A := ancestors G ({y} ∪ {a} ∪ {b})
  let L := (addNeighbours G A {b})^[Fintype.card ι] ({y} \ {b})
  have hA : ancestors G ({y} ∪ {t} ∪ {a, b}) = A := by
    apply Subset.antisymm
    · apply ancestors_minimal
      · intro i hi
        simp only [mem_union, mem_singleton, mem_insert] at hi
        rcases hi with (rfl | rfl) | rfl | rfl
        · exact mem_ancestors_self G (by simp)
        · exact ancestors_singleton_subset G (mem_ancestors_self G (by simp : a ∈ {y} ∪ {a} ∪ {b})) hta
        · exact mem_ancestors_self G (by simp)
        · exact mem_ancestors_self G (by simp)
      · exact ancestors_closed G _
    · exact ancestors_mono_set G (by intro i; simp only [mem_union, mem_insert, mem_singleton]; tauto)
  have hab : a ≠ b := fun e => htb (e ▸ hta)
  have hatL : a ∉ L := fun h => disjoint_left.mp hd.1 h (by simp [hab])
  have htL : t ∉ L := fun h => hatL
    ((ancestor_in_same_moral_side G A {b} L (ancestors_closed G _)
      (fun i hi _ j hj => closed_moral_region G A {b} _ i hi j hj)
      (mem_ancestors_self G (by simp)) hta htb).mp h)
  apply DSep.symm
  apply dsep_of_closed_moral_side G {y} {t} {a, b} L
  · intro i hi
    apply subset_moral_region G A {b} _ _
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp hi).1, fun hb => (mem_sdiff.mp hi).2 (by simp_all)⟩
  · exact disjoint_left.mpr (fun i hiL hi =>
      htL ((mem_singleton.mp (mem_sdiff.mp hi).1) ▸ hiL))
  · intro i hi _ j hj haj
    rw [hA] at haj
    exact closed_moral_region G A {b} _ i hi j (fun hb => hj (by simp_all)) haj

end ConditionedGraph

private theorem necessary_third_from_no_effect
    (no_effect : ∀ {n : ℕ} {G : Graph (Fin n)}, Acyclic G →
      ∀ r : Fin 4 → Fin n, Function.Injective r →
      ValidAll G (F.map r) (r 0) (r 1) → r 0 ∉ ancestors G {r 1} →
      DSep G {r 0} {r 2} {r 3} ∨ DSep G {r 1} {r 2} {r 3})
    {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∉ ancestors G {r 3}) :
    DSep (under G {r 0}) {r 0} {r 2} {r 3} ∧ DSep G {r 0} {r 1} {r 2, r 3} := by
  classical
  let H := under G {r 3}
  have hH : Acyclic H := acyclic_sub (sub_under _ _) hG
  have hvH : ValidAll H (F.map r) (r 0) (r 1) := fun k => (hv k).anti (sub_under _ _)
  have htyH : r 0 ∈ ancestors H {r 1} := ancestor_under_of_not_ancestor G _ _ hty htb
  obtain ⟨hta, hay, _⟩ := valid_ancestor_constraints hH r hr hvH htyH
  obtain ⟨rank, hRank⟩ := hH
  have hat : r 2 ∉ ancestors H {r 0} := by
    intro h
    have h₁ := rank_lt_of_ancestor rank hRank hta (hr.ne (by decide))
    have h₂ := rank_lt_of_ancestor rank hRank h (hr.ne (by decide))
    omega
  have htaB : r 2 ∉ ancestors H {r 3} := fun ha =>
    htb (ancestors_mono_graph (sub_under _ _) _ (ancestors_singleton_subset H ha hta))
  have htbH : r 0 ∉ ancestors H {r 3} := fun h => htb (ancestors_mono_graph (sub_under _ _) _ h)
  have hsubT := sub_under H {r 0}
  have hsubA := sub_under H {r 2}
  have ht_cut (i : Fin n) : r 0 ∉ under H {r 0} i := fun h =>
    (mem_sdiff.mp h).2 (mem_singleton_self _)
  have hT := no_effect (acyclic_sub hsubT ⟨rank, hRank⟩) r hr (fun k => (hvH k).anti hsubT)
    (not_ancestor_if_no_children _ (hr.ne (by decide)) ht_cut)
  have hYA := not_dsep_of_ancestor_avoiding (under H {r 0})
    (ancestor_under_of_not_ancestor H _ _ hay hat)
    (fun h => htaB (ancestors_mono_graph hsubT _ h))
  have hTA := hT.resolve_right (fun h => hYA h.symm)
  have hA := no_effect (acyclic_sub hsubA ⟨rank, hRank⟩) r hr (fun k => (hvH k).anti hsubA)
    (valid_requires_A_on_directed_paths ⟨rank, hRank⟩ r hr hvH)
  have htaA : r 0 ∈ ancestors (under H {r 2}) {r 2} := by
    simpa [ancestors_under_conditioned H (S := {r 2}) (Z := {r 2}) Subset.rfl] using hta
  have hTy := separate_ancestor_given_more _ htaA
    (fun h => htbH (ancestors_mono_graph hsubA _ h)) (hr.ne (by decide))
    (hA.resolve_left (not_dsep_of_ancestor_avoiding _ htaA
      (fun h => htbH (ancestors_mono_graph hsubA _ h))))
  constructor
  · rw [under_comm G {r 3} {r 0}] at hTA
    exact (dsep_under_conditioned (under G {r 0}) _ _ _ _ Subset.rfl).mp hTA
  · have h := (dsep_under_conditioned H _ _ _ {r 2} (by simp)).mp hTy
    exact (dsep_under_conditioned G _ _ _ {r 3} (by simp)).mp h

section SignalTables

/- The incidence of a source records which of the four roles it can reach.
The tables below sum only over source bits and the noisy measurement at B. -/

private def bitOr {k : ℕ} (v : Fin k → Fin 2) (active : Fin k → Prop)
    [DecidablePred active] : Fin 2 :=
  if ∃ j, active j ∧ v j = 1 then 1 else 0

private def tableBit (ms : List (Finset (Fin 4))) (z : Fin ms.length → Fin 2)
    (i : Fin 4) : Fin 2 := bitOr z (fun j => i ∈ ms.get j)

private def tableVal (ms : List (Finset (Fin 4))) (z : Fin ms.length → Fin 2)
    (b : Fin 2) (i : Fin 4) : Fin 2 := if i = 3 then b else tableBit ms z i

private def tableWeight (ms : List (Finset (Fin 4))) (z : Fin ms.length → Fin 2)
    (b : Fin 2) : ℚ :=
  (1 / 2) ^ ms.length * (if b = tableBit ms z 3 then 3 / 4 else 1 / 4)

private def tableMatches (z : Fin 4 → Fin 2) (D : List (Fin 4 × Fin 2)) : Bool :=
  D.all (fun p => z p.1 == p.2)

private theorem matches_iff (z : Fin 4 → Fin 2) (D : List (Fin 4 × Fin 2)) :
    tableMatches z D = true ↔ ∀ p ∈ D, z p.1 = p.2 := by
  simp [tableMatches]

private def bitSum : (k : ℕ) → ((Fin k → Fin 2) → ℚ) → ℚ
  | 0, f => f (fun i => Fin.elim0 i)
  | k + 1, f => bitSum k (fun z => f (Fin.cons 0 z)) + bitSum k (fun z => f (Fin.cons 1 z))

private theorem bitSum_eq (k : ℕ) (f : (Fin k → Fin 2) → ℚ) :
    bitSum k f = ∑ z, f z := by
  induction k with
  | zero =>
    letI : Unique (Fin 0 → Fin 2) := ⟨⟨fun i => Fin.elim0 i⟩,
      fun _ => funext fun i => Fin.elim0 i⟩
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    let e : (Fin (k + 1) → Fin 2) ≃ Fin 2 × (Fin k → Fin 2) :=
      ⟨fun z => (z 0, Fin.tail z), fun p => Fin.cons p.1 p.2,
        Fin.cons_self_tail, fun p => by simp⟩
    calc
      _ = ∑ b : Fin 2, ∑ z : Fin k → Fin 2, f (Fin.cons b z) := by
        simp only [bitSum, ih, Fin.sum_univ_two]
      _ = ∑ p : Fin 2 × (Fin k → Fin 2), f (e.symm p) := by
        rw [Fintype.sum_prod_type]
        rfl
      _ = _ := e.symm.sum_comp f

private def tableMarg (ms : List (Finset (Fin 4))) (D : List (Fin 4 × Fin 2)) : ℚ :=
  bitSum ms.length (fun z =>
    (if tableMatches (tableVal ms z 0) D then tableWeight ms z 0 else 0) +
    (if tableMatches (tableVal ms z 1) D then tableWeight ms z 1 else 0))

private theorem tableMarg_eq (ms : List (Finset (Fin 4))) (D : List (Fin 4 × Fin 2)) :
    tableMarg ms D = ∑ z : Fin ms.length → Fin 2, ∑ b : Fin 2,
      if tableMatches (tableVal ms z b) D then tableWeight ms z b else 0 := by
  simp [tableMarg, bitSum_eq, Fin.sum_univ_two]

private def tableTerm (ms : List (Finset (Fin 4))) (t a b : Fin 2) : ℚ :=
  tableMarg ms [(2, a), (0, t), (3, b)] / tableMarg ms [(0, t), (3, b)] *
  tableMarg ms [(3, b)] *
  (tableMarg ms [(1, 1), (2, a), (3, b)] / tableMarg ms [(2, a), (3, b)])

private def tableDiff (ms : List (Finset (Fin 4))) (t : Fin 2) : ℚ :=
  tableTerm ms t 0 0 + tableTerm ms t 0 1 +
    (tableTerm ms t 1 0 + tableTerm ms t 1 1) - tableMarg ms [(1, 1)]

private def tableGood (ms : List (Finset (Fin 4))) (t : Fin 2) : Prop :=
  (∀ b : Fin 2, tableMarg ms [(0, t), (3, b)] ≠ 0) ∧
  (∀ a b : Fin 2, tableMarg ms [(2, a), (3, b)] ≠ 0) ∧ tableDiff ms t ≠ 0

private instance (ms : List (Finset (Fin 4))) (t : Fin 2) :
    Decidable (tableGood ms t) := by unfold tableGood; infer_instance

end SignalTables

section SelectedSignals

variable {n : ℕ}

private def parentBit (G : Graph (Fin n)) (z : Fin n → Fin 2) (i : Fin n) : Fin 2 :=
  if ∃ j ∈ G i, z j = 1 then 1 else 0

private def graphBit (G : Graph (Fin n)) {k : ℕ} (src : Fin k → Fin n)
    (z : Fin k → Fin 2) (i : Fin n) : Fin 2 :=
  bitOr z (fun j => src j ∈ ancestors G {i})

private def graphAtom (G : Graph (Fin n)) {k : ℕ} (src : Fin k → Fin n) (b : Fin n)
    (p : (Fin k → Fin 2) × Fin 2) (i : Fin n) : Fin 2 :=
  if i = b then p.2 else graphBit G src p.1 i

private theorem finTwo_ext {x y : Fin 2} (h : x = 1 ↔ y = 1) : x = y := by
  have hx := x.isLt
  have hy := y.isLt
  have hn (z : Fin 2) : z = 1 ↔ z.val = 1 :=
    ⟨fun e => congrArg Fin.val e, fun e => Fin.ext e⟩
  simp only [hn] at h
  apply Fin.ext
  omega

private theorem bit_if_eq_one (p : Prop) [Decidable p] :
    ((if p then 1 else 0) : Fin 2) = 1 ↔ p := by
  by_cases h : p <;> simp [h, show (0 : Fin 2) ≠ 1 by decide]

private theorem graphBit_root (G : Graph (Fin n)) {k : ℕ} (src : Fin k → Fin n)
    (hsrc : ∀ j l, src j ∈ ancestors G {src l} → j = l) (z : Fin k → Fin 2) (l : Fin k) :
    graphBit G src z (src l) = z l := by
  apply finTwo_ext
  simp only [graphBit, bitOr, bit_if_eq_one]
  constructor
  · rintro ⟨j, hj, h⟩
    rwa [hsrc j l hj] at h
  · exact fun h => ⟨l, mem_ancestors_self G (mem_singleton_self _), h⟩

private theorem graphAtom_injective (G : Graph (Fin n)) {k : ℕ} (src : Fin k → Fin n)
    (b : Fin n) (hsrc : ∀ j l, src j ∈ ancestors G {src l} → j = l)
    (hb : ∀ j, src j ≠ b) : Function.Injective (graphAtom G src b) := by
  intro p q h
  apply Prod.ext
  · funext l
    have hh := congrFun h (src l)
    simpa [graphAtom, hb l, graphBit_root G src hsrc] using hh
  · simpa [graphAtom] using congrFun h b

private theorem graphBit_parent (G : Graph (Fin n)) {k : ℕ} (src : Fin k → Fin n)
    (b : Fin n) (hb : ∀ i, b ∉ G i) (p : (Fin k → Fin 2) × Fin 2) (i : Fin n)
    (hi : i ∉ univ.image src) :
    parentBit G (graphAtom G src b p) i = graphBit G src p.1 i := by
  apply finTwo_ext
  simp only [parentBit, graphBit, bitOr, bit_if_eq_one]
  constructor
  · rintro ⟨j, hj, hjv⟩
    have hjb : j ≠ b := fun h => hb i (h ▸ hj)
    simp only [graphAtom, hjb, ite_false, graphBit, bitOr, bit_if_eq_one] at hjv
    obtain ⟨l, hlj, hv⟩ := hjv
    exact ⟨l, (ancestor_cases G _ _).mpr (Or.inr ⟨j, hj, hlj⟩), hv⟩
  · rintro ⟨l, hl, hv⟩
    have hli : src l ≠ i := fun e => hi (mem_image.mpr ⟨l, mem_univ _, e⟩)
    obtain ⟨j, hj, hlj⟩ := ((ancestor_cases G _ _).mp hl).resolve_left hli
    have hjb : j ≠ b := fun h => hb i (h ▸ hj)
    exact ⟨j, hj, by
      simp only [graphAtom, hjb, ite_false, graphBit, bitOr, bit_if_eq_one]
      exact ⟨l, hlj, hv⟩⟩

private noncomputable def signalCpt (G : Graph (Fin n)) (S : Finset (Fin n)) (b : Fin n)
    (e : ℝ) (i : Fin n) (z : Fin n → Fin 2) (v : Fin 2) : ℝ :=
  if i ∈ S then 1 / 2 else
    if i = b then (if v = parentBit G z i then 3 / 4 else 1 / 4)
    else if v = parentBit G z i then 1 - e else e

private theorem signalCpt_local (G : Graph (Fin n)) (S : Finset (Fin n)) (b : Fin n)
    (e : ℝ) (i : Fin n) (z w : Fin n → Fin 2)
    (h : ∀ j ∈ G i, z j = w j) :
    signalCpt G S b e i z = signalCpt G S b e i w := by
  have hb : parentBit G z i = parentBit G w i := by
    have hP : (∃ j ∈ G i, z j = 1) ↔ (∃ j ∈ G i, w j = 1) :=
      exists_congr (fun j => and_congr_right (fun hj => by rw [h j hj]))
    simp only [parentBit, hP]
  funext v
  simp only [signalCpt, hb]

private theorem signalCpt_norm (G : Graph (Fin n)) (S : Finset (Fin n)) (b : Fin n)
    (e : ℝ) (i : Fin n) (z : Fin n → Fin 2) :
    ∑ v, signalCpt G S b e i z v = 1 := by
  have h : parentBit G z i = 0 ∨ parentBit G z i = 1 := by
    unfold parentBit
    split <;> simp
  rw [Fin.sum_univ_two]
  by_cases hb : i = b
  · subst i
    rcases h with h | h <;> by_cases hi : b ∈ S <;> norm_num [signalCpt, h, hi]
  · rcases h with h | h <;> by_cases hi : i ∈ S <;> norm_num [signalCpt, h, hi, hb]

private noncomputable def selectionModel (G : Graph (Fin n)) (S : Finset (Fin n)) (b : Fin n)
    (e : ℝ) (he : 0 < e) (he' : e < 1) : Model G (fun _ => Fin 2) where
  cpt := signalCpt G S b e
  local_ := signalCpt_local G S b e
  pos i z v := by unfold signalCpt; split_ifs <;> linarith
  norm := signalCpt_norm G S b e

private noncomputable def signalJoint (G : Graph (Fin n)) (S : Finset (Fin n)) (b : Fin n)
    (e : ℝ) (z : Fin n → Fin 2) : ℝ := ∏ i, signalCpt G S b e i z (z i)

private theorem signalJoint_zero_sum (G : Graph (Fin n)) (hG : Acyclic G)
    (S : Finset (Fin n)) (b : Fin n) :
    ∑ z, signalJoint G S b 0 z = 1 := by
  have h := sum_product_remove_closed hG (signalCpt G S b 0) (signalCpt_local G S b 0)
    (signalCpt_norm G S b 0) ∅ ∅ univ (by simp) (by simp) (by simp)
    (fun _ => (0 : Fin 2))
  simp only [union_empty, off_empty, sum_singleton, prod_empty] at h
  simpa [signalJoint, off] using h

private theorem signalJoint_nonneg (G : Graph (Fin n)) (S : Finset (Fin n)) (b : Fin n)
    (z : Fin n → Fin 2) : 0 ≤ signalJoint G S b 0 z := by
  apply prod_nonneg
  intro i _
  unfold signalCpt
  split_ifs <;> norm_num

private theorem graphAtom_matches_table (G : Graph (Fin n)) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (ms : List (Finset (Fin 4))) (src : Fin ms.length → Fin n)
    (hmask : ∀ j i, i ∈ ms.get j ↔ src j ∈ ancestors G {r i})
    (p : (Fin ms.length → Fin 2) × Fin 2) (i : Fin 4) :
    graphAtom G src (r 3) p (r i) = tableVal ms p.1 p.2 i := by
  by_cases hi : i = 3
  · simp [hi, graphAtom, tableVal]
  · have e : ∀ j, src j ∈ ancestors G {r i} ↔ i ∈ ms.get j := fun j => (hmask j i).symm
    simp only [hi, hr.ne hi, graphAtom, tableVal, tableBit, graphBit, bitOr, ite_false, e]

private theorem cast_rat_pow (x : ℚ) (k : ℕ) :
    ((x ^ k : ℚ) : ℝ) = (x : ℝ) ^ k := map_pow (Rat.castHom ℝ) x k

private theorem signalJoint_on_atom (G : Graph (Fin n)) (r : Fin 4 → Fin n)
    (ms : List (Finset (Fin 4))) (src : Fin ms.length → Fin n)
    (hsrc : Function.Injective src) (hb : ∀ j, src j ≠ r 3) (hbcut : ∀ i, r 3 ∉ G i)
    (hmask : ∀ j i, i ∈ ms.get j ↔ src j ∈ ancestors G {r i})
    (p : (Fin ms.length → Fin 2) × Fin 2) :
    signalJoint G (univ.image src) (r 3) 0 (graphAtom G src (r 3) p) =
      (tableWeight ms p.1 p.2 : ℝ) := by
  let S := univ.image src
  let b := r 3
  let z := graphAtom G src b p
  have hbS : b ∉ S := by simp [S, b, hb]
  have hsub : S ⊆ univ.erase b := by
    intro i hi
    exact mem_erase.mpr ⟨fun e => hbS (e ▸ hi), mem_univ _⟩
  have hU : univ.erase b = (univ.erase b \ S) ∪ S := (sdiff_union_of_subset hsub).symm
  let f := fun i => signalCpt G S b 0 i z (z i)
  have hB : f b = (if p.2 = tableBit ms p.1 3 then 3 / 4 else 1 / 4) := by
    have hbprop : graphBit G src p.1 b = tableBit ms p.1 3 := by
      have e : ∀ j, src j ∈ ancestors G {b} ↔ (3 : Fin 4) ∈ ms.get j :=
        fun j => (hmask j 3).symm
      simp only [graphBit, tableBit, bitOr, e]
    rw [show f b = signalCpt G S b 0 b z (z b) from rfl, signalCpt,
      ite_eq_right hbS, ite_eq_left rfl, graphBit_parent G src b hbcut p b hbS, hbprop]
    simp [z, graphAtom]
  have hrest : (∏ i ∈ univ.erase b \ S, f i) = 1 := by
    apply prod_eq_one
    intro i hi
    have hiS := (mem_sdiff.mp hi).2
    have hib := ne_of_mem_erase (mem_sdiff.mp hi).1
    change signalCpt G S b 0 i z (z i) = 1
    rw [signalCpt, ite_eq_right hiS, ite_eq_right hib, graphBit_parent G src b hbcut p i hiS]
    simp [z, graphAtom, hib]
  have hroots : (∏ i ∈ S, f i) = (1 / 2) ^ ms.length := by
    calc
      _ = ∏ _ ∈ S, (1 / 2 : ℝ) := by
        apply prod_congr rfl
        intro i hi
        simp [f, signalCpt, hi]
      _ = _ := by simp [S, card_image_of_injective _ hsrc]
  change (∏ i, f i) = _
  rw [← prod_erase_mul _ _ (mem_univ b), hU, prod_union (disjoint_sdiff : Disjoint S (univ.erase b \ S)).symm, hrest, hroots, hB]
  simp only [one_mul, tableWeight, Rat.cast_mul, cast_rat_pow]
  congr 1
  · norm_num [Rat.cast_div]
  · split <;> norm_num

private theorem tableWeight_sum (ms : List (Finset (Fin 4))) :
    ∑ p : (Fin ms.length → Fin 2) × Fin 2, (tableWeight ms p.1 p.2 : ℝ) = 1 := by
  rw [Fintype.sum_prod_type]
  have hb (z : Fin ms.length → Fin 2) :
      (∑ b : Fin 2, (tableWeight ms z b : ℝ)) = (1 / 2 : ℝ) ^ ms.length := by
    rw [Fin.sum_univ_two]
    have hx := (tableBit ms z 3).isLt
    have h : tableBit ms z 3 = 0 ∨ tableBit ms z 3 = 1 := by
      rcases (show (tableBit ms z 3).val = 0 ∨ (tableBit ms z 3).val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases h with h | h <;> norm_num [tableWeight, h, cast_rat_pow] <;> ring
  simp only [hb, sum_const, nsmul_eq_mul, card_univ, Fintype.card_pi, Fintype.card_fin]
  simp only [prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_pow]
  norm_num

private theorem signalJoint_zero_outside (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (ms : List (Finset (Fin 4))) (src : Fin ms.length → Fin n)
    (hsrc : ∀ j l, src j ∈ ancestors G {src l} → j = l)
    (hb : ∀ j, src j ≠ r 3) (hbcut : ∀ i, r 3 ∉ G i)
    (hmask : ∀ j i, i ∈ ms.get j ↔ src j ∈ ancestors G {r i})
    (w : Fin n → Fin 2) (hw : w ∉ univ.image (graphAtom G src (r 3))) :
    signalJoint G (univ.image src) (r 3) 0 w = 0 := by
  let J := signalJoint G (univ.image src) (r 3) 0
  let W := univ.image (graphAtom G src (r 3))
  have hinj : Function.Injective src := fun j l e =>
    hsrc j l (e ▸ mem_ancestors_self G (mem_singleton_self (src j)))
  have hW : ∑ x ∈ W, J x = 1 := by
    rw [sum_image (graphAtom_injective G src (r 3) hsrc hb).injOn, ← tableWeight_sum ms]
    exact sum_congr rfl fun p _ => signalJoint_on_atom G r ms src hinj hb hbcut hmask p
  have h := sum_le_sum_of_subset_of_nonneg (subset_univ (insert w W))
    (f := J) (fun z _ _ => signalJoint_nonneg G _ _ z)
  rw [sum_insert hw, hW, signalJoint_zero_sum G hG] at h
  exact le_antisymm (by linarith) (signalJoint_nonneg G _ _ w)

private theorem signalJoint_marg (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r) (ms : List (Finset (Fin 4)))
    (src : Fin ms.length → Fin n)
    (hsrc : ∀ j l, src j ∈ ancestors G {src l} → j = l)
    (hb : ∀ j, src j ≠ r 3) (hbcut : ∀ i, r 3 ∉ G i)
    (hmask : ∀ j i, i ∈ ms.get j ↔ src j ∈ ancestors G {r i})
    (D : List (Fin 4)) (x : Fin n → Fin 2) :
    marg (signalJoint G (univ.image src) (r 3) 0) (roleSet r D) x =
      (tableMarg ms (D.map fun i => (i, x (r i))) : ℝ) := by
  classical
  let J := signalJoint G (univ.image src) (r 3) 0
  let atom := graphAtom G src (r 3)
  let W := univ.image atom
  let Q := fun w : Fin n → Fin 2 => ∀ i ∈ roleSet r D, w i = x i
  have hinj : Function.Injective src := fun j l e =>
    hsrc j l (e ▸ mem_ancestors_self G (mem_singleton_self (src j)))
  have hh : marg J (roleSet r D) x = ∑ w ∈ univ.filter Q, J w := by
    unfold marg
    congr 1
    ext w
    simp [Q]
  change marg J (roleSet r D) x = _
  rw [hh, sum_filter, ← sum_subset (subset_univ W) (f := fun w => if Q w then J w else 0)
    (fun w _ hw => by
      have hzero : J w = 0 := signalJoint_zero_outside G hG r ms src hsrc hb hbcut hmask w hw
      simp [hzero]),
    sum_image (graphAtom_injective G src (r 3) hsrc hb).injOn, Fintype.sum_prod_type,
    tableMarg_eq, Rat.cast_sum]
  apply sum_congr rfl
  intro p _
  rw [Rat.cast_sum]
  apply sum_congr rfl
  intro b _
  have hQ : Q (atom (p, b)) ↔
      tableMatches (tableVal ms p b) (D.map fun i => (i, x (r i))) = true := by
    rw [matches_iff]
    simp [Q, roleSet, atom, graphAtom_matches_table G r hr ms src hmask]
  change (if Q (atom (p, b)) then J (atom (p, b)) else 0) = _
  simp only [hQ, J, atom, signalJoint_on_atom G r ms src hinj hb hbcut hmask]
  split <;> simp_all

end SelectedSignals

section LimitOfSignals

variable {n : ℕ}

private def testAssignment (r : Fin 4 → Fin n) (t : Fin 2) (i : Fin n) : Fin 2 :=
  if i = r 0 then t else if i = r 1 then 1 else 0

private def filledAssignment (r : Fin 4 → Fin n) (t a b : Fin 2) : Fin n → Fin 2 :=
  Function.update (Function.update (testAssignment r t) (r 3) b) (r 2) a

private theorem filledAssignment_roles (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (t a b : Fin 2) :
    filledAssignment r t a b (r 0) = t ∧ filledAssignment r t a b (r 1) = 1 ∧
      filledAssignment r t a b (r 2) = a ∧ filledAssignment r t a b (r 3) = b := by
  have h01 : r 0 ≠ r 1 := hr.ne (by decide)
  have h02 : r 0 ≠ r 2 := hr.ne (by decide)
  have h03 : r 0 ≠ r 3 := hr.ne (by decide)
  have h12 : r 1 ≠ r 2 := hr.ne (by decide)
  have h13 : r 1 ≠ r 3 := hr.ne (by decide)
  have h32 : r 3 ≠ r 2 := hr.ne (by decide)
  simp [filledAssignment, testAssignment, h01.symm, h02, h03, h12, h13, h32]

private theorem shape_eval_two_sums (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (f : (Fin n → Fin 2) → ℝ) (t : Fin 2) :
    (F.map r).eval f (testAssignment r t) =
      ∑ a : Fin 2, ∑ b : Fin 2,
        let z := filledAssignment r t a b
        cond f {r 2} {r 0, r 3} z * cond f {r 3} ∅ z * cond f {r 1} {r 2, r 3} z := by
  rw [shape_eval, sum_off_insert (o := r 2) (S := {r 3})
    (by simp [hr.ne (by decide : (2 : Fin 4) ≠ 3)]),
    ← insert_empty_eq, sum_off_insert (notMem_empty _), off_empty, sum_singleton]
  exact sum_comm


/-- The value at zero is the limit along positive arguments. -/
private def RightLimit (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ → |f s - f 0| < ε

private theorem RightLimit.const (c : ℝ) : RightLimit (fun _ => c) := by
  intro ε hε
  exact ⟨1, by norm_num, fun _ _ _ => by simpa⟩

private theorem RightLimit.id : RightLimit (fun s => s) := by
  intro ε hε
  exact ⟨ε, hε, fun s hs h => by simpa [abs_of_pos hs] using h⟩

private theorem RightLimit.add {f g : ℝ → ℝ} (hf : RightLimit f) (hg : RightLimit g) :
    RightLimit (fun s => f s + g s) := by
  intro ε hε
  obtain ⟨a, ha, hfa⟩ := hf (ε / 2) (by linarith)
  obtain ⟨b, hb, hgb⟩ := hg (ε / 2) (by linarith)
  refine ⟨min a b, lt_min ha hb, fun s hs h => ?_⟩
  have h₁ := hfa s hs (h.trans_le (min_le_left _ _))
  have h₂ := hgb s hs (h.trans_le (min_le_right _ _))
  change |f s + g s - (f 0 + g 0)| < ε
  rw [show f s + g s - (f 0 + g 0) = (f s - f 0) + (g s - g 0) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

private theorem RightLimit.neg {f : ℝ → ℝ} (hf : RightLimit f) :
    RightLimit (fun s => -f s) := by
  intro ε hε
  obtain ⟨a, ha, hfa⟩ := hf ε hε
  refine ⟨a, ha, fun s hs h => ?_⟩
  change |-f s - -f 0| < ε
  rw [show -f s - -f 0 = -(f s - f 0) by ring, abs_neg]
  exact hfa s hs h

private theorem RightLimit.sub {f g : ℝ → ℝ} (hf : RightLimit f) (hg : RightLimit g) :
    RightLimit (fun s => f s - g s) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem RightLimit.mul {f g : ℝ → ℝ} (hf : RightLimit f) (hg : RightLimit g) :
    RightLimit (fun s => f s * g s) := by
  intro ε hε
  let K := |f 0| + |g 0| + 2
  have hK : 0 < K := by dsimp [K]; positivity
  let η := ε / (2 * K)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηK : η * K = ε / 2 := by
    dsimp [η]
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    rw [mul_assoc, mul_comm K 2, div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hK.ne')]
  obtain ⟨a, ha, hfa⟩ := hf η hη
  obtain ⟨b, hb, hgb⟩ := hg (min 1 η) (lt_min (by norm_num) hη)
  refine ⟨min a b, lt_min ha hb, fun s hs h => ?_⟩
  have h₁ := hfa s hs (h.trans_le (min_le_left _ _))
  have h₂ := hgb s hs (h.trans_le (min_le_right _ _))
  have hgK : |g s| ≤ K := by
    have htr := abs_add_le (g s - g 0) (g 0)
    rw [sub_add_cancel] at htr
    have hone := h₂.trans_le (min_le_left _ _)
    dsimp [K]
    linarith [abs_nonneg (f 0)]
  have hfK : |f 0| ≤ K := by dsimp [K]; linarith [abs_nonneg (g 0)]
  have hleft : |f s - f 0| * |g s| < ε / 2 := by
    rw [← hηK]
    exact (mul_le_mul_of_nonneg_left hgK (abs_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right h₁ hK)
  have hright : |f 0| * |g s - g 0| < ε / 2 := by
    rw [← hηK]
    exact (mul_le_mul_of_nonneg_right hfK (abs_nonneg _)).trans_lt
      (by
        rw [mul_comm K]
        exact mul_lt_mul_of_pos_right (h₂.trans_le (min_le_right _ _)) hK)
  change |f s * g s - f 0 * g 0| < ε
  rw [show f s * g s - f 0 * g 0 = (f s - f 0) * g s + f 0 * (g s - g 0) by ring]
  exact (abs_add_le _ _).trans_lt (by rw [abs_mul, abs_mul]; linarith)

private theorem RightLimit.inv {f : ℝ → ℝ} (hf : RightLimit f) (h0 : f 0 ≠ 0) :
    RightLimit (fun s => (f s)⁻¹) := by
  intro ε hε
  let q := |f 0|
  have hq : 0 < q := abs_pos.mpr h0
  obtain ⟨a, ha, hfa⟩ := hf (min (q / 2) (ε * ((q / 2) * q)))
    (lt_min (by linarith) (by positivity))
  refine ⟨a, ha, fun s hs h => ?_⟩
  have h₁ := (hfa s hs h).trans_le (min_le_left _ _)
  have h₂ := (hfa s hs h).trans_le (min_le_right _ _)
  have htr := abs_add_le (f 0 - f s) (f s)
  rw [sub_add_cancel, abs_sub_comm (f 0)] at htr
  have hhalf : q / 2 < |f s| := by change q ≤ _ at htr; linarith
  have hfs : 0 < |f s| := by linarith
  have hfs₀ : f s ≠ 0 := abs_pos.mp hfs
  have hdiv : (f s)⁻¹ - (f 0)⁻¹ = (f 0 - f s) / (f s * f 0) := by
    apply (eq_div_iff (mul_ne_zero hfs₀ h0)).mpr
    rw [sub_mul, ← mul_assoc, inv_mul_cancel₀ hfs₀, one_mul,
      mul_comm (f s) (f 0), ← mul_assoc, inv_mul_cancel₀ h0, one_mul]
  change |(f s)⁻¹ - (f 0)⁻¹| < ε
  rw [hdiv, abs_div, abs_mul, abs_sub_comm]
  apply (div_lt_iff₀ (mul_pos hfs hq)).mpr
  exact h₂.trans_le
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf.le hq.le) hε.le)

private theorem RightLimit.div {f g : ℝ → ℝ} (hf : RightLimit f) (hg : RightLimit g)
    (h0 : g 0 ≠ 0) : RightLimit (fun s => f s / g s) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv h0)

private theorem signal_limit_agreement {f g : ℝ → ℝ} (hf : RightLimit f)
    (hg : RightLimit g) (h : ∀ e : ℝ, 0 < e → e < 1 → f e = g e) :
    f 0 = g 0 := by
  by_contra hne
  let ε := |f 0 - g 0| / 2
  have hε : 0 < ε := by dsimp [ε]; exact half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨a, ha, hfa⟩ := hf ε hε
  obtain ⟨b, hb, hgb⟩ := hg ε hε
  let c := min (min a b) 1
  have hc : 0 < c := lt_min (lt_min ha hb) (by norm_num)
  let e := c / 2
  have he : 0 < e := half_pos hc
  have hec : e < c := by dsimp [e]; linarith
  have hea : e < a := hec.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have heb : e < b := hec.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have he₁ : e < 1 := hec.trans_le (min_le_right _ _)
  have h₁ := hfa e he hea
  have h₂ := hgb e he heb
  have htr := abs_add_le (f 0 - f e) (g e - g 0)
  rw [show f 0 - f e + (g e - g 0) = f 0 - g 0 by rw [h e he he₁]; ring,
    abs_sub_comm (f 0) (f e)] at htr
  dsimp [ε] at h₁ h₂
  linarith

private theorem rightLimit_finite_sum {α : Type*} (S : Finset α) (f : α → ℝ → ℝ)
    (h : ∀ i ∈ S, RightLimit (f i)) : RightLimit (fun e => ∑ i ∈ S, f i e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (RightLimit.const (0 : ℝ))
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem rightLimit_finite_prod {α : Type*} (S : Finset α) (f : α → ℝ → ℝ)
    (h : ∀ i ∈ S, RightLimit (f i)) : RightLimit (fun e => ∏ i ∈ S, f i e) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (RightLimit.const (1 : ℝ))
  | insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem rightLimit_signalMarg (G : Graph (Fin n)) (S : Finset (Fin n)) (b : Fin n)
    (D : Finset (Fin n)) (x : Fin n → Fin 2) :
    RightLimit (fun e : ℝ => marg (signalJoint G S b e) D x) := by
  unfold marg signalJoint
  apply rightLimit_finite_sum
  intro w _
  apply rightLimit_finite_prod
  intro i _
  unfold signalCpt
  split_ifs <;>
    first | exact RightLimit.const _ | exact RightLimit.id |
      exact (RightLimit.const 1).sub RightLimit.id

private theorem rightLimit_signalCond (G : Graph (Fin n)) (S : Finset (Fin n)) (b : Fin n)
    (D E : Finset (Fin n)) (x : Fin n → Fin 2)
    (hE : marg (signalJoint G S b 0) E x ≠ 0) :
    RightLimit (fun e : ℝ => cond (signalJoint G S b e) D E x) :=
  (rightLimit_signalMarg G S b (D ∪ E) x).div (rightLimit_signalMarg G S b E x) hE

private theorem selected_signals_invalid (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∉ ancestors G {r 1})
    (ms : List (Finset (Fin 4))) (src : Fin ms.length → Fin n) (t : Fin 2)
    (hsrc : ∀ j l, src j ∈ ancestors G {src l} → j = l)
    (hb : ∀ j, src j ≠ r 3) (hbcut : ∀ i, r 3 ∉ G i)
    (hmask : ∀ j i, i ∈ ms.get j ↔ src j ∈ ancestors G {r i})
    (hGood : tableGood ms t) : False := by
  classical
  let S := univ.image src
  let J := signalJoint G S (r 3)
  let x := testAssignment r t
  let z := filledAssignment r t
  have hMarg (D : List (Fin 4)) (w : Fin n → Fin 2) :=
    signalJoint_marg G hG r hr ms src hsrc hb hbcut hmask D w
  have hR (a b : Fin 2) := filledAssignment_roles r hr t a b
  have hmt (a b : Fin 2) :
      marg (J 0) {r 0, r 3} (z a b) = (tableMarg ms [(0, t), (3, b)] : ℝ) := by
    simpa [J, S, z, roleSet, (hR a b).1, (hR a b).2.2.2] using hMarg [0, 3] (z a b)
  have hma (a b : Fin 2) :
      marg (J 0) {r 2, r 3} (z a b) = (tableMarg ms [(2, a), (3, b)] : ℝ) := by
    simpa [J, S, z, roleSet, (hR a b).2.2.1, (hR a b).2.2.2] using hMarg [2, 3] (z a b)
  have hmb (a b : Fin 2) :
      marg (J 0) {r 3} (z a b) = (tableMarg ms [(3, b)] : ℝ) := by
    simpa [J, S, z, roleSet, (hR a b).2.2.2] using hMarg [3] (z a b)
  have hmat (a b : Fin 2) :
      marg (J 0) ({r 2} ∪ {r 0, r 3}) (z a b) =
        (tableMarg ms [(2, a), (0, t), (3, b)] : ℝ) := by
    simpa [J, S, z, roleSet, ← insert_eq, insert_comm, (hR a b).1, (hR a b).2.2.1, (hR a b).2.2.2]
      using hMarg [2, 0, 3] (z a b)
  have hmya (a b : Fin 2) :
      marg (J 0) ({r 1} ∪ {r 2, r 3}) (z a b) =
        (tableMarg ms [(1, 1), (2, a), (3, b)] : ℝ) := by
    simpa [J, S, z, roleSet, ← insert_eq, insert_comm, (hR a b).2.1, (hR a b).2.2.1, (hR a b).2.2.2]
      using hMarg [1, 2, 3] (z a b)
  have hmy : marg (J 0) {r 1} x = (tableMarg ms [(1, 1)] : ℝ) := by
    have h10 := hr.ne (by decide : (1 : Fin 4) ≠ 0)
    simpa [J, S, x, roleSet, testAssignment, h10] using hMarg [1] x
  have hm0 (w : Fin n → Fin 2) : marg (J 0) ∅ w = 1 := by
    rw [marg_empty]
    exact signalJoint_zero_sum G hG S (r 3)
  have hmT (a b : Fin 2) : marg (J 0) {r 0, r 3} (z a b) ≠ 0 := by
    rw [hmt]
    exact_mod_cast hGood.1 b
  have hmA (a b : Fin 2) : marg (J 0) {r 2, r 3} (z a b) ≠ 0 := by
    rw [hma]
    exact_mod_cast hGood.2.1 a b
  have hf : RightLimit (fun e => (F.map r).eval (J e) x) := by
    simp only [x, shape_eval_two_sums r hr]
    apply rightLimit_finite_sum
    intro a _
    apply rightLimit_finite_sum
    intro b _
    have hE : marg (J 0) ∅ (z a b) ≠ 0 := by rw [hm0]; norm_num
    exact ((rightLimit_signalCond G S (r 3) _ _ _ (hmT a b)).mul
      (rightLimit_signalCond G S (r 3) _ _ _ hE)).mul
      (rightLimit_signalCond G S (r 3) _ _ _ (hmA a b))
  have heq : (F.map r).eval (J 0) x = marg (J 0) {r 1} x := by
    apply signal_limit_agreement hf (rightLimit_signalMarg G S (r 3) {r 1} x)
    intro e he he'
    let M := selectionModel G S (r 3) e he he'
    have h := hv (fun _ => 2) M x
    rw [effect_of_closed hG M _ hty (mem_ancestors_self G (mem_singleton_self _))
      (ancestors_closed G _) x] at h
    exact h
  have hterm (a b : Fin 2) :
      cond (J 0) {r 2} {r 0, r 3} (z a b) * cond (J 0) {r 3} ∅ (z a b) *
          cond (J 0) {r 1} {r 2, r 3} (z a b) = (tableTerm ms t a b : ℝ) := by
    simp only [cond, hmat, hmt, union_empty, hmb, hm0, div_one, hmya, hma, tableTerm,
      Rat.cast_mul, Rat.cast_div]
  simp only [x, shape_eval_two_sums r hr] at heq
  change (∑ a : Fin 2, ∑ b : Fin 2,
    cond (J 0) {r 2} {r 0, r 3} (z a b) * cond (J 0) {r 3} ∅ (z a b) *
      cond (J 0) {r 1} {r 2, r 3} (z a b)) = marg (J 0) {r 1} x at heq
  simp only [hterm, hmy] at heq
  have hd : (tableDiff ms t : ℝ) = 0 := by
    simp only [tableDiff, Rat.cast_sub, Rat.cast_add]
    simp only [Fin.sum_univ_two] at heq
    linarith
  exact hGood.2.2 (by exact_mod_cast hd)

end LimitOfSignals

section ChooseSignals

private def hasPair (M : Finset (Finset (Fin 4))) (i j : Fin 4) : Prop :=
  ∃ m ∈ M, i ∈ m ∧ j ∈ m

private theorem fin_role (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  have hi := i.isLt
  rcases (show i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 by omega) with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private theorem pair_options_02 (M : Finset (Finset (Fin 4))) (h : hasPair M 0 2) :
    {0, 1, 2, 3} ∈ M ∨ {0, 1, 2} ∈ M ∨ {0, 2, 3} ∈ M ∨ {0, 2} ∈ M := by
  obtain ⟨m, hm, hi, hj⟩ := h
  by_cases hu : (1 : Fin 4) ∈ m <;> by_cases hv : (3 : Fin 4) ∈ m
  · have e : m = {0, 1, 2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inl (e ▸ hm)
  · have e : m = {0, 1, 2} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inl (e ▸ hm))
  · have e : m = {0, 2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inr (Or.inl (e ▸ hm)))
  · have e : m = {0, 2} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inr (Or.inr (e ▸ hm)))

private theorem pair_options_12 (M : Finset (Finset (Fin 4))) (h : hasPair M 1 2) :
    {0, 1, 2, 3} ∈ M ∨ {0, 1, 2} ∈ M ∨ {1, 2, 3} ∈ M ∨ {1, 2} ∈ M := by
  obtain ⟨m, hm, hi, hj⟩ := h
  by_cases hu : (0 : Fin 4) ∈ m <;> by_cases hv : (3 : Fin 4) ∈ m
  · have e : m = {0, 1, 2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inl (e ▸ hm)
  · have e : m = {0, 1, 2} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inl (e ▸ hm))
  · have e : m = {1, 2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inr (Or.inl (e ▸ hm)))
  · have e : m = {1, 2} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inr (Or.inr (e ▸ hm)))

private theorem pair_options_03 (M : Finset (Finset (Fin 4))) (h : hasPair M 0 3) :
    {0, 1, 2, 3} ∈ M ∨ {0, 1, 3} ∈ M ∨ {0, 2, 3} ∈ M ∨ {0, 3} ∈ M := by
  obtain ⟨m, hm, hi, hj⟩ := h
  by_cases hu : (1 : Fin 4) ∈ m <;> by_cases hv : (2 : Fin 4) ∈ m
  · have e : m = {0, 1, 2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inl (e ▸ hm)
  · have e : m = {0, 1, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inl (e ▸ hm))
  · have e : m = {0, 2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inr (Or.inl (e ▸ hm)))
  · have e : m = {0, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inr (Or.inr (e ▸ hm)))

private theorem pair_options_13 (M : Finset (Finset (Fin 4))) (h : hasPair M 1 3) :
    {0, 1, 2, 3} ∈ M ∨ {0, 1, 3} ∈ M ∨ {1, 2, 3} ∈ M ∨ {1, 3} ∈ M := by
  obtain ⟨m, hm, hi, hj⟩ := h
  by_cases hu : (0 : Fin 4) ∈ m <;> by_cases hv : (2 : Fin 4) ∈ m
  · have e : m = {0, 1, 2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inl (e ▸ hm)
  · have e : m = {0, 1, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inl (e ▸ hm))
  · have e : m = {1, 2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inr (Or.inl (e ▸ hm)))
  · have e : m = {1, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inr (Or.inr (e ▸ hm)))

private theorem pair_options_23 (M : Finset (Finset (Fin 4))) (h : hasPair M 2 3) :
    {0, 1, 2, 3} ∈ M ∨ {0, 2, 3} ∈ M ∨ {1, 2, 3} ∈ M ∨ {2, 3} ∈ M := by
  obtain ⟨m, hm, hi, hj⟩ := h
  by_cases hu : (0 : Fin 4) ∈ m <;> by_cases hv : (1 : Fin 4) ∈ m
  · have e : m = {0, 1, 2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inl (e ▸ hm)
  · have e : m = {0, 2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inl (e ▸ hm))
  · have e : m = {1, 2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inr (Or.inl (e ▸ hm)))
  · have e : m = {2, 3} := by
      ext x
      rcases fin_role x with rfl | rfl | rfl | rfl <;> simp [hi, hj, hu, hv]
    exact Or.inr (Or.inr (Or.inr (e ▸ hm)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tay : tableGood [{0, 1, 2}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tayb : tableGood [{0, 1, 2, 3}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_ta_ya : tableGood [{0, 2}, {1, 2}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tab_ya : tableGood [{0, 2, 3}, {1, 2}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_ta_yab : tableGood [{0, 2}, {1, 2, 3}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tab_yab : tableGood [{0, 2, 3}, {1, 2, 3}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tab_yb : tableGood [{0, 2, 3}, {1, 3}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tab_tyb : tableGood [{0, 2, 3}, {0, 1, 3}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_ta_ab_yb : tableGood [{0, 2}, {2, 3}, {1, 3}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_ta_ab_tyb : tableGood [{0, 2}, {2, 3}, {0, 1, 3}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tb_yab : tableGood [{0, 3}, {1, 2, 3}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tyb_yab : tableGood [{0, 1, 3}, {1, 2, 3}] 1 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tb_ab_ya : tableGood [{0, 3}, {2, 3}, {1, 2}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tyb_ab_ya : tableGood [{0, 1, 3}, {2, 3}, {1, 2}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tyb_ab : tableGood [{0, 1, 3}, {2, 3}] 0 := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem table_good_tb_ab_yb : tableGood [{0, 3}, {2, 3}, {1, 3}] 0 := by decide +kernel

/-- The shared-ancestor alternatives supply one of the finite signal tables.
Membership in M records an available source incidence. -/
private theorem choose_signal_tables (M : Finset (Finset (Fin 4)))
    (hT : hasPair M 0 2 ∨ (hasPair M 0 3 ∧ hasPair M 2 3))
    (hY : hasPair M 1 2 ∨ (hasPair M 1 3 ∧ hasPair M 2 3)) :
    ∃ (ms : List (Finset (Fin 4))) (t : Fin 2),
      ms.Nodup ∧ (∀ m ∈ ms, m ∈ M) ∧ tableGood ms t := by
  classical
  by_cases hFour : ({0, 1, 2, 3} : Finset (Fin 4)) ∈ M
  · exact ⟨[{0, 1, 2, 3}], 0, by decide, by simp [hFour], table_good_tayb⟩
  by_cases hThree : ({0, 1, 2} : Finset (Fin 4)) ∈ M
  · exact ⟨[{0, 1, 2}], 0, by decide, by simp [hThree], table_good_tay⟩
  have tA (h : hasPair M 0 2) : {0, 2, 3} ∈ M ∨ {0, 2} ∈ M :=
    ((pair_options_02 M h).resolve_left hFour).resolve_left hThree
  have yA (h : hasPair M 1 2) : {1, 2, 3} ∈ M ∨ {1, 2} ∈ M :=
    ((pair_options_12 M h).resolve_left hFour).resolve_left hThree
  have notTAB (h : ¬ hasPair M 0 2) : {0, 2, 3} ∉ M := fun hm =>
    h ⟨{0, 2, 3}, hm, by decide, by decide⟩
  have notYAB (h : ¬ hasPair M 1 2) : {1, 2, 3} ∉ M := fun hm =>
    h ⟨{1, 2, 3}, hm, by decide, by decide⟩
  have tB (h : hasPair M 0 3) (hn : {0, 2, 3} ∉ M) :
      {0, 1, 3} ∈ M ∨ {0, 3} ∈ M := by
    rcases (pair_options_03 M h).resolve_left hFour with ht | ht | ht
    · exact Or.inl ht
    · exact (hn ht).elim
    · exact Or.inr ht
  have yB (h : hasPair M 1 3) (hn : {1, 2, 3} ∉ M) :
      {0, 1, 3} ∈ M ∨ {1, 3} ∈ M := by
    rcases (pair_options_13 M h).resolve_left hFour with ht | ht | ht
    · exact Or.inl ht
    · exact (hn ht).elim
    · exact Or.inr ht
  have aB (h : hasPair M 2 3) (hn₁ : {0, 2, 3} ∉ M) (hn₂ : {1, 2, 3} ∉ M) :
      {2, 3} ∈ M :=
    (((pair_options_23 M h).resolve_left hFour).resolve_left hn₁).resolve_left hn₂
  by_cases hta : hasPair M 0 2
  · by_cases hya : hasPair M 1 2
    · rcases tA hta with ht | ht <;> rcases yA hya with hy | hy
      · exact ⟨[{0, 2, 3}, {1, 2, 3}], 0, by decide, by simp [ht, hy], table_good_tab_yab⟩
      · exact ⟨[{0, 2, 3}, {1, 2}], 0, by decide, by simp [ht, hy], table_good_tab_ya⟩
      · exact ⟨[{0, 2}, {1, 2, 3}], 0, by decide, by simp [ht, hy], table_good_ta_yab⟩
      · exact ⟨[{0, 2}, {1, 2}], 0, by decide, by simp [ht, hy], table_good_ta_ya⟩
    · obtain ⟨hyb, hab⟩ := hY.resolve_left hya
      by_cases ht : ({0, 2, 3} : Finset (Fin 4)) ∈ M
      · rcases yB hyb (notYAB hya) with hy | hy
        · exact ⟨[{0, 2, 3}, {0, 1, 3}], 0, by decide, by simp [ht, hy], table_good_tab_tyb⟩
        · exact ⟨[{0, 2, 3}, {1, 3}], 0, by decide, by simp [ht, hy], table_good_tab_yb⟩
      · have ht' := (tA hta).resolve_left ht
        have ha := aB hab ht (notYAB hya)
        rcases yB hyb (notYAB hya) with hy | hy
        · exact ⟨[{0, 2}, {2, 3}, {0, 1, 3}], 0, by decide, by simp [ht', ha, hy],
            table_good_ta_ab_tyb⟩
        · exact ⟨[{0, 2}, {2, 3}, {1, 3}], 0, by decide, by simp [ht', ha, hy],
            table_good_ta_ab_yb⟩
  · obtain ⟨htb, hab⟩ := hT.resolve_left hta
    by_cases hya : hasPair M 1 2
    · by_cases hy : ({1, 2, 3} : Finset (Fin 4)) ∈ M
      · rcases tB htb (notTAB hta) with ht | ht
        · exact ⟨[{0, 1, 3}, {1, 2, 3}], 1, by decide, by simp [ht, hy], table_good_tyb_yab⟩
        · exact ⟨[{0, 3}, {1, 2, 3}], 0, by decide, by simp [ht, hy], table_good_tb_yab⟩
      · have hy' := (yA hya).resolve_left hy
        have ha := aB hab (notTAB hta) hy
        rcases tB htb (notTAB hta) with ht | ht
        · exact ⟨[{0, 1, 3}, {2, 3}, {1, 2}], 0, by decide, by simp [ht, ha, hy'],
            table_good_tyb_ab_ya⟩
        · exact ⟨[{0, 3}, {2, 3}, {1, 2}], 0, by decide, by simp [ht, ha, hy'],
            table_good_tb_ab_ya⟩
    · have ha := aB hab (notTAB hta) (notYAB hya)
      rcases tB htb (notTAB hta) with ht | ht
      · exact ⟨[{0, 1, 3}, {2, 3}], 0, by decide, by simp [ht, ha], table_good_tyb_ab⟩
      · rcases yB (hY.resolve_left hya).1 (notYAB hya) with hy | hy
        · exact ⟨[{0, 1, 3}, {2, 3}], 0, by decide, by simp [hy, ha], table_good_tyb_ab⟩
        · exact ⟨[{0, 3}, {2, 3}, {1, 3}], 0, by decide, by simp [ht, ha, hy],
            table_good_tb_ab_yb⟩

end ChooseSignals

section SharedAncestors

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def shareAncestor (G : Graph ι) (x y : ι) : Prop :=
  ∃ u, u ∈ ancestors G {x} ∧ u ∈ ancestors G {y}

private theorem shareAncestor_symm {G : Graph ι} {x y : ι} (h : shareAncestor G x y) :
    shareAncestor G y x := by
  obtain ⟨u, hx, hy⟩ := h
  exact ⟨u, hy, hx⟩

private theorem dsep_single_of_no_shared (G : Graph ι) (x y b : ι)
    (hxy : ¬ shareAncestor G x y) (hxb : ¬ shareAncestor G x b) :
    DSep G {x} {y} {b} := by
  let L := ancestors G {y} ∪ ancestors G {b}
  let R := ancestors G {x}
  have hd : Disjoint L R := by
    apply disjoint_left.mpr
    intro i hi hx
    exact (mem_union.mp hi).elim (fun hy => hxy ⟨i, hx, hy⟩) (fun hb => hxb ⟨i, hx, hb⟩)
  apply DSep.symm
  apply dsep_of_parent_cut G {y} {x} {b} L R hd
  · exact singleton_subset_iff.mpr (mem_union_left _ (mem_ancestors_self G (by simp)))
  · exact singleton_subset_iff.mpr (mem_ancestors_self G (by simp))
  · exact singleton_subset_iff.mpr (mem_union_right _ (mem_ancestors_self G (by simp)))
  · intro i hi j hj
    exact (mem_union.mp hi).elim (fun h => mem_union_left _ (ancestors_closed G _ i h hj))
      (fun h => mem_union_right _ (ancestors_closed G _ i h hj))
  · exact fun i hi j hj => mem_union_left _ (ancestors_closed G _ i hi hj)

private theorem shared_of_not_dsep (G : Graph ι) (x y b : ι) (h : ¬ DSep G {x} {y} {b}) :
    shareAncestor G x y ∨ (shareAncestor G x b ∧ shareAncestor G y b) := by
  classical
  by_cases hxy : shareAncestor G x y
  · exact Or.inl hxy
  · refine Or.inr ⟨?_, ?_⟩
    · by_contra hxb
      exact h (dsep_single_of_no_shared G x y b hxy hxb)
    · by_contra hyb
      exact h (dsep_single_of_no_shared G y x b (fun hyx => hxy (shareAncestor_symm hyx)) hyb).symm

end SharedAncestors

section MasksFromGraph

variable {n : ℕ} (G : Graph (Fin n)) (r : Fin 4 → Fin n)

private def roleMask (u : Fin n) : Finset (Fin 4) :=
  univ.filter fun i => u ∈ ancestors G {r i}

private theorem mem_roleMask (u : Fin n) (i : Fin 4) :
    i ∈ roleMask G r u ↔ u ∈ ancestors G {r i} := by simp [roleMask]

private def allMasks : Finset (Finset (Fin 4)) :=
  (univ.erase (r 3)).image (roleMask G r)

private noncomputable def maximalMasks : Finset (Finset (Fin 4)) := by
  classical
  exact (allMasks G r).filter fun m => ∀ m' ∈ allMasks G r, m ⊆ m' → m = m'

private theorem maximalMasks_property {m : Finset (Fin 4)} (hm : m ∈ maximalMasks G r) :
    m ∈ allMasks G r ∧ ∀ m' ∈ allMasks G r, m ⊆ m' → m = m' :=
  (mem_filter.mp hm)

private theorem extend_to_maximal_mask {m : Finset (Fin 4)} (hm : m ∈ allMasks G r) :
    ∃ m' ∈ maximalMasks G r, m ⊆ m' := by
  classical
  let K := (allMasks G r).filter fun m' => m ⊆ m'
  obtain ⟨u, hu, hmax⟩ := K.exists_max_image card
    ⟨m, mem_filter.mpr ⟨hm, Subset.rfl⟩⟩
  obtain ⟨huAll, hmu⟩ := mem_filter.mp hu
  refine ⟨u, mem_filter.mpr ⟨huAll, ?_⟩, hmu⟩
  intro v hv huv
  exact eq_of_subset_of_card_le huv (hmax v (mem_filter.mpr ⟨hv, hmu.trans huv⟩))

private theorem pair_of_shared (hr : Function.Injective r) (hb : ∀ i, r 3 ∉ G i)
    {i j : Fin 4} (hi : i ≠ 3) (h : shareAncestor G (r i) (r j)) :
    hasPair (maximalMasks G r) i j := by
  obtain ⟨u, hui, huj⟩ := h
  have hu : u ≠ r 3 := fun e => not_ancestor_if_no_children G (hr.ne hi).symm hb (e ▸ hui)
  have hM : roleMask G r u ∈ allMasks G r := mem_image.mpr ⟨u, by simp [hu], rfl⟩
  obtain ⟨m, hm, hum⟩ := extend_to_maximal_mask G r hM
  exact ⟨m, hm, hum ((mem_roleMask G r u i).mpr hui), hum ((mem_roleMask G r u j).mpr huj)⟩

private theorem roots_from_masks (ms : List (Finset (Fin 4))) (hd : ms.Nodup)
    (hm : ∀ m ∈ ms, m ∈ maximalMasks G r) :
    ∃ src : Fin ms.length → Fin n, (∀ j, src j ≠ r 3) ∧
      (∀ j i, i ∈ ms.get j ↔ src j ∈ ancestors G {r i}) ∧
      (∀ j l, src j ∈ ancestors G {src l} → j = l) := by
  classical
  have hAll (j : Fin ms.length) := (maximalMasks_property G r (hm _ (List.get_mem ms j))).1
  have hEx (j : Fin ms.length) : ∃ u, u ∈ univ.erase (r 3) ∧ roleMask G r u = ms.get j :=
    mem_image.mp (hAll j)
  choose src hs hrole using hEx
  refine ⟨src, fun j => ne_of_mem_erase (hs j), ?_, ?_⟩
  · intro j i
    rw [← hrole j, mem_roleMask]
  · intro j l hjl
    apply (List.nodup_iff_injective_get.mp hd)
    symm
    apply (maximalMasks_property G r (hm _ (List.get_mem ms l))).2 _ (hAll j)
    intro i hi
    rw [← hrole l, mem_roleMask] at hi
    rw [← hrole j, mem_roleMask]
    exact ancestors_singleton_subset G hi hjl

end MasksFromGraph

/-- If treatment cannot reach the outcome, validity forces one of the two
conditional separations in the first two disjuncts. -/
theorem valid_no_effect_separations {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (hty : r 0 ∉ ancestors G {r 1}) :
    DSep G {r 0} {r 2} {r 3} ∨ DSep G {r 1} {r 2} {r 3} := by
  classical
  let H := under G {r 3}
  have hsub : H.Sub G := sub_under _ _
  have hH : Acyclic H := acyclic_sub hsub hG
  have hvH : ValidAll H (F.map r) (r 0) (r 1) := fun k => (hv k).anti hsub
  have hb (i : Fin n) : r 3 ∉ H i := fun h => (mem_sdiff.mp h).2 (mem_singleton_self _)
  by_contra h
  have hT : ¬ DSep H {r 0} {r 2} {r 3} := fun hT =>
    h (Or.inl ((dsep_under_conditioned G _ _ _ _ Subset.rfl).mp hT))
  have hY : ¬ DSep H {r 1} {r 2} {r 3} := fun hY =>
    h (Or.inr ((dsep_under_conditioned G _ _ _ _ Subset.rfl).mp hY))
  let M := maximalMasks H r
  have hpair (i j : Fin 4) (hi : i ≠ 3) (hs : shareAncestor H (r i) (r j)) : hasPair M i j :=
    pair_of_shared H r hr hb hi hs
  have hT' := (shared_of_not_dsep H _ _ _ hT).imp (hpair 0 2 (by decide))
    (fun hs => And.intro (hpair 0 3 (by decide) hs.1) (hpair 2 3 (by decide) hs.2))
  have hY' := (shared_of_not_dsep H _ _ _ hY).imp (hpair 1 2 (by decide))
    (fun hs => And.intro (hpair 1 3 (by decide) hs.1) (hpair 2 3 (by decide) hs.2))
  obtain ⟨ms, t, hd, hm, hGood⟩ := choose_signal_tables M hT' hY'
  obtain ⟨src, hs, hmask, hsrc⟩ := roots_from_masks H r ms hd hm
  exact selected_signals_invalid H hH r hr hvH (fun hy => hty (ancestors_mono_graph hsub _ hy))
    ms src t hsrc hs hb hmask hGood

theorem necessary : Necessary F C := by
  intro n G hG r hr hv
  by_cases hty : r 0 ∈ ancestors G {r 1}
  · by_cases htb : r 0 ∈ ancestors G {r 3}
    · exact necessary_effectful_with_descendant_B hG r hr hv hty htb
    · obtain ⟨hTA, hTY⟩ := necessary_third_from_no_effect (@valid_no_effect_separations)
        hG r hr hv hty htb
      simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty,
        LawfulSingleton.insert_empty_eq]
      exact Or.inr (Or.inr (Or.inl ⟨hty, htb, hTA, hTY⟩))
  · have hs := valid_no_effect_separations hG r hr hv hty
    simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty,
      LawfulSingleton.insert_empty_eq]
    exact hs.elim (fun h => Or.inl ⟨hty, h⟩) (fun h => Or.inr (Or.inl ⟨hty, h⟩))

end IdTheory.Discovered.Shape07

example : IdTheory.Necessary IdTheory.Discovered.Shape07.F IdTheory.Discovered.Shape07.C :=
  IdTheory.Discovered.Shape07.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape07.F IdTheory.Discovered.Shape07.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape07.necessary

#print axioms IdTheory.Discovered.Shape07.necessary
