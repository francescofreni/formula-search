import IdTheory
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Monoid

namespace IdTheory.Discovered.Shape05

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b, t) P(b | t) P(y | a, b). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0, 3}), (3, {0}), (1, {2, 3})] }

/-- The criterion: (((T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A, B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {} in G) ∧ ({T} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G))). -/
def C : Crit 4 := (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2, 3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [3] []) (.dsep ⟨[], []⟩ [0] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [2] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [2] []) (.dsep ⟨[], []⟩ [0] [3] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [3] [2])))))))))
noncomputable section
open Function

section Average

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem average_formula (p : (∀ i, V i) → ℝ) (hp : ∀ z, 0 < p z)
    (t y a b : ι) (hta : t ≠ a) (htb : t ≠ b) (hya : y ≠ a)
    (hyb : y ≠ b) (hab : a ≠ b) (hty : t ≠ y) (x : ∀ i, V i) :
    (∑ u : V t, marg p {t} (update x t u) *
      (⟨{a, b}, [(a, {t, b}), (b, {t}), (y, {a, b})]⟩ : Term ι).eval
        p (update x t u)) = marg p {y} x := by
  have hpos (s : Finset ι) (z : ∀ i, V i) :
      0 < marg p s z := marg_pos (fun w => (hp w).le) s (hp z)
  have heval (z : ∀ i, V i) :
      (⟨{a, b}, [(a, {t, b}), (b, {t}), (y, {a, b})]⟩ : Term ι).eval p z =
        ∑ v : V b, ∑ w : V a,
          let q := update (update z b v) a w
          cond p {a} {t, b} q * cond p {b} {t} q * cond p {y} {a, b} q := by
    change (∑ q ∈ off {a,b} z, _) = _
    rw [sum_off_insert (by simpa using hab)]
    rw [show ({b} : Finset ι) = insert b ∅ from (LawfulSingleton.insert_empty_eq b).symm,
      sum_off_insert (notMem_empty b)]
    simp [off_empty, mul_assoc]
  have hterm (u : V t) (v : V b) (w : V a) :
      let q := update (update (update x t u) b v) a w
      marg p {t} (update x t u) *
          (cond p {a} {t, b} q * cond p {b} {t} q * cond p {y} {a, b} q) =
        marg p (insert t {a, b}) q * cond p {y} {a, b} q := by
    dsimp only
    let q := update (update (update x t u) b v) a w
    change marg p {t} (update x t u) *
        (cond p {a} {t, b} q * cond p {b} {t} q * cond p {y} {a, b} q) = _
    have ht : marg p {t} (update x t u) = marg p {t} q := by
      apply marg_congr
      simp [q, hta, htb]
    rw [ht, mul_comm (cond p {a} {t, b} q), show ({t,b} : Finset ι) = insert b {t} from insert_comm t b ∅,
      cond_mul_cond _ b a {t} _ (hpos _ _).ne']
    have e : insert a (insert b {t}) = insert t ({a,b} : Finset ι) := by
      ext i
      simp only [mem_insert, mem_singleton]
      tauto
    rw [e, ← mul_assoc, mul_div_cancel₀]
    exact (hpos _ _).ne'
  simp only [heval, mul_sum, hterm]
  rw [Finset.sum_comm (γ := V t) (α := V b)]
  simp_rw [Finset.sum_comm (γ := V t) (α := V a)]
  have hcollapse (v : V b) (w : V a) :
      (∑ u : V t, marg p (insert t {a, b}) (update (update (update x t u) b v) a w) *
        cond p {y} {a, b} (update (update (update x t u) b v) a w)) =
        marg p (insert a (insert b {y})) (update (update x b v) a w) := by
    let z := update (update x b v) a w
    have ez (u : V t) : update (update (update x t u) b v) a w = update z t u := by
      dsimp [z]
      rw [update_comm htb, update_comm hta]
    have hc (u : V t) : cond p {y} {a,b} (update z t u) = cond p {y} {a,b} z := by
      apply cond_congr
      intro i hi
      apply update_of_ne
      intro e
      subst i
      simp [hty, hta, htb] at hi
    simp_rw [ez, hc]
    rw [← sum_mul, sum_marg_insert p (by simp [hta, htb])]
    have e : ({y} : Finset ι) ∪ {a, b} = insert a (insert b {y}) := by
      ext i
      simp only [mem_union, mem_insert, mem_singleton]
      tauto
    rw [cond, e, mul_div_cancel₀]
    exact (hpos _ _).ne'
  simp_rw [hcollapse]
  calc
    _ = ∑ v : V b, marg p (insert b {y}) (update x b v) :=
      sum_congr rfl fun v _ => sum_marg_insert p (by simp [hab, hya.symm]) _
    _ = _ := sum_marg_insert p (by simp [hyb.symm]) _

end Average

section Graphs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Reaches (G : Graph ι) (i j : ι) :=
  Relation.ReflTransGen (fun a b => a ∈ G b) i j

private theorem iterate_parents_reaches (G : Graph ι) (S : Finset ι) (k : ℕ)
    {i : ι} (hi : i ∈ (addParents G)^[k] S) : ∃ j ∈ S, Reaches G i j := by
  induction k generalizing i with
  | zero => exact ⟨i, hi, .refl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hi
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi
    rcases hi with hi | ⟨p, hp, he⟩
    · exact ih hi
    · obtain ⟨j, hj, h⟩ := ih hp
      exact ⟨j, hj, Relation.ReflTransGen.head he h⟩

private theorem ancestor_reaches {G : Graph ι} {i j : ι}
    (h : i ∈ ancestors G {j}) : Reaches G i j := by
  obtain ⟨v, hv, h⟩ := iterate_parents_reaches G {j} _ h
  rwa [mem_singleton.mp hv] at h

private theorem marginal_dsep_of_no_common {G : Graph ι} {x y : ι}
    (hn : ∀ w, Reaches G w x → Reaches G w y → False) :
    DSep G {x} {y} ∅ := by
  have oneDirection (x y : ι)
      (hn : ∀ w, Reaches G w x → Reaches G w y → False) : DSepDir G {x} {y} ∅ := by
    let S : Finset ι := {x} ∪ {y} ∪ ∅
    let A := ancestors G S
    have endpoint {i : ι} (hi : i ∈ A) : Reaches G i x ∨ Reaches G i y := by
      obtain ⟨j, hj, h⟩ := iterate_parents_reaches G S _ hi
      simp only [S, union_empty, mem_union, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    have step {i j : ι} (hx : Reaches G i x) (h : moralAdj G A i j) :
        Reaches G j x := by
      rcases h with ⟨hi, hj, h | h | ⟨c, hc, hic, hjc⟩⟩
      · exact Relation.ReflTransGen.head h hx
      · rcases endpoint hj with h' | h'
        · exact h'
        · exact (hn i hx (Relation.ReflTransGen.head h h')).elim
      · rcases endpoint hc with h' | h'
        · exact Relation.ReflTransGen.head hjc h'
        · exact (hn i hx (Relation.ReflTransGen.head hic h')).elim
    have reach (k : ℕ) {i : ι} (hi : i ∈ (addNeighbours G A ∅)^[k] {x}) :
        Reaches G i x := by
      induction k generalizing i with
      | zero =>
        have e : i = x := mem_singleton.mp hi
        subst i
        exact .refl
      | succ k ih =>
        rw [Function.iterate_succ_apply'] at hi
        simp [addNeighbours] at hi
        rcases hi with hi | ⟨j, hj, he⟩
        · exact ih hi
        · exact step (ih hj) he
    unfold DSepDir
    simp only [sdiff_empty, Finset.disjoint_left, mem_singleton]
    intro i hi e
    subst i
    exact hn y (reach _ hi) .refl
  exact ⟨oneDirection x y hn, oneDirection y x (fun w hy hx => hn w hx hy)⟩

private theorem common_of_not_marginal_dsep {G : Graph ι} {x y : ι}
    (h : ¬ DSep G {x} {y} ∅) : ∃ w, Reaches G w x ∧ Reaches G w y := by
  by_contra hn
  apply h
  exact marginal_dsep_of_no_common fun w hx hy => hn ⟨w, hx, hy⟩

private theorem reaches_ancestor {G : Graph ι} {i j : ι}
    (h : Reaches G i j) : i ∈ ancestors G {j} := by
  let f := addParents G
  let S (k : ℕ) := f^[k] ({j} : Finset ι)
  have hstep (k) : S (k+1) = f (S k) := Function.iterate_succ_apply' _ _ _
  have hsub (k) : S k ⊆ S (k+1) := by
    rw [hstep]
    exact subset_union_left
  have strict (k) (h : S (k+1) ≠ S k) : (S k).card < (S (k+1)).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub k, Ne.symm h⟩)
  have size (k) (h : S (k+1) ≠ S k) : k ≤ (S k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h' : S (k+1) ≠ S k := by
        intro e
        apply h
        rw [hstep (k+1), e, ← hstep k]
        exact e
      exact Nat.lt_of_le_of_lt (ih h') (strict k h')
  let k := Fintype.card ι
  have fixed : f (S k) = S k := by
    by_contra hn
    have hn' : S (k+1) ≠ S k := by rwa [hstep]
    exact (not_lt_of_ge (card_le_univ _)) (Nat.lt_of_le_of_lt (size k hn') (strict k hn'))
  have hj : j ∈ S k := by
    have base : ∀ l, j ∈ S l := by
      intro l
      induction l with
      | zero => exact mem_singleton_self j
      | succ l ih => exact hsub l ih
    exact base k
  change i ∈ S k
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hj
  | head he _ ih =>
    rw [← fixed]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, _, ih, he⟩)

end Graphs

section Tables
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Table (ι : Type*) (m : ℕ := 4) := ι → (ι → Fin m) → Fin m → ℝ

private theorem agrees_on_marginal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)]
    {S : Finset ι} {x z : ∀ i, V i} {D : Finset (∀ i, V i)}
    (h : z ∈ D.filter (fun w => ∀ i ∈ S, w i = x i)) : ∀ i ∈ S, z i = x i :=
  (mem_filter.mp h).2

private theorem marginal_support_subset {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, DecidableEq (V i)]
    (S : Finset ι) (x : ∀ i, V i) (D : Finset (∀ i, V i)) :
    (D.filter (fun w => ∀ i ∈ S, w i = x i)) ⊆ D :=
  filter_subset _ _

private def tableJoint (c : Table ι m) (z : ι → Fin m) : ℝ :=
  ∏ i, c i z (z i)

private def tableDo (c : Table ι m) (t : ι) (x z : ι → Fin m) : ℝ :=
  if z t = x t then ∏ i ∈ (univ : Finset ι) \ {t}, c i z (z i) else 0

private def mix (c : Table ι m) (e : ℝ) : Table ι m :=
  fun i z v => (1-e) * c i z v + e/m

omit [Fintype ι] [DecidableEq ι] in
@[simp] private theorem mix_zero (c : Table ι m) : mix c 0 = c := by
  funext i z v
  simp [mix]

private def mixModel {G : Graph ι} (c : Table ι m) (hm : 0 < m)
    (hl : ∀ i z z', (∀ j ∈ G i, z j = z' j) → c i z = c i z')
    (hn : ∀ i z v, 0 ≤ c i z v) (hs : ∀ i z, ∑ v, c i z v = 1)
    {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) : Model G (fun _ => Fin m) where
  cpt := mix c e
  local_ := by
    intro i z z' h
    funext v
    dsimp [mix]
    rw [hl i z z' h]
  pos := fun i z v => add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr he.2.le) (hn i z v)) (div_pos he.1 (by exact_mod_cast hm))
  norm := by
    intro i z
    dsimp [mix]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hs]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    field_simp
    ring

private theorem tableDo_model {G : Graph ι} (M : Model G (fun _ => Fin m))
    (t : ι) (z : ι → Fin m) : tableDo M.cpt t z = M.doJoint {t} z := by
  funext w
  simp [tableDo, Model.doJoint]

omit [Fintype ι] [DecidableEq ι] in
private theorem continuous_mix (c : Table ι m) (i z v) :
    Continuous (fun e : ℝ => mix c e i z v) :=
  ((continuous_const.sub continuous_id).mul continuous_const).add (continuous_id.div_const (m : ℝ))

private theorem continuous_marginal (p : ℝ → (ι → Fin m) → ℝ)
    (hp : ∀ z, Continuous (fun e => p e z))
    (S : Finset ι) (z : ι → Fin m) : Continuous (fun e => marg (p e) S z) :=
  continuous_finsetSum _ fun z' _ => hp z'

private theorem continuous_observational (c : Table ι m) (S : Finset ι) (x : ι → Fin m) :
    Continuous (fun e : ℝ => marg (tableJoint (mix c e)) S x) :=
  continuous_marginal _ (fun z => continuous_finsetProd _ fun i _ => continuous_mix c i z (z i)) S x

private theorem continuous_interventional (c : Table ι m) (t : ι) (S : Finset ι)
    (x : ι → Fin m) : Continuous (fun e : ℝ => marg (tableDo (mix c e) t x) S x) := by
  apply continuous_marginal
  intro z
  unfold tableDo
  split_ifs
  · exact continuous_finsetProd _ fun i _ => continuous_mix c i z (z i)
  · exact continuous_const

private theorem zero_in_closure : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
  rw [closure_Ioo (by norm_num)]
  simp

private theorem average_table {n : ℕ} {G : Graph (Fin n)}
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G
      (⟨{r 2, r 3}, [(r 2, {r 0, r 3}), (r 3, {r 0}), (r 1, {r 2, r 3})]⟩ :
        Term (Fin n)) (r 0) (r 1))
    (c : Table (Fin n) m)
    (hl : ∀ i z z', (∀ j ∈ G i, z j = z' j) → c i z = c i z')
    (hn : ∀ i z v, 0 ≤ c i z v) (hs : ∀ i z, ∑ v, c i z v = 1)
    (x : Fin n → Fin m) :
    (∑ u : Fin m, let z := update x (r 0) u
      marg (tableJoint c) {r 0} z * marg (tableDo c (r 0) z) {r 1} z) =
      marg (tableJoint c) {r 1} x := by
  let L (e : ℝ) := ∑ u : Fin m, let z := update x (r 0) u
      marg (tableJoint (mix c e)) {r 0} z *
        marg (tableDo (mix c e) (r 0) z) {r 1} z
  let R (e : ℝ) := marg (tableJoint (mix c e)) {r 1} x
  have hL : Continuous L := continuous_finsetSum _ fun u _ =>
    (continuous_observational c _ _).mul (continuous_interventional c _ _ _)
  have hR : Continuous R := continuous_observational c _ _
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {e | L e = R e} := by
    intro e he
    let M := mixModel c (Nat.zero_lt_of_lt (x (r 0)).isLt) hl hn hs he
    have eqJ : tableJoint (mix c e) = M.joint := rfl
    have eqD (z) : tableDo (mix c e) (r 0) z = M.doJoint {r 0} z := tableDo_model M _ _
    have hvalid := hv (fun _ => m) M
    change L e = R e
    simp only [L, R, eqJ, eqD]
    simp only [Model.effect] at hvalid
    simp_rw [← hvalid]
    exact average_formula M.joint (fun z => Finset.prod_pos fun i _ => M.pos i z (z i))
      _ _ _ _ (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide))
      (hr.ne (by decide)) (hr.ne (by decide)) (hr.ne (by decide)) x
  have hh : L 0 = R 0 := closure_minimal hsub (isClosed_eq hL hR) zero_in_closure
  simpa only [L, R, mix_zero] using hh

private theorem single_cell_of_valid {n : ℕ} {G : Graph (Fin n)}
    (r : Fin 4 → Fin n)
    (hv : ValidAll G
      (⟨{r 2, r 3}, [(r 2, {r 0, r 3}), (r 3, {r 0}), (r 1, {r 2, r 3})]⟩ :
        Term (Fin n)) (r 0) (r 1))
    (c : Table (Fin n) m)
    (hl : ∀ i z z', (∀ j ∈ G i, z j = z' j) → c i z = c i z')
    (hn : ∀ i z v, 0 ≤ c i z v) (hs : ∀ i z, ∑ v, c i z v = 1)
    (x : Fin n → Fin m) :
    marg (tableJoint c) {r 2, r 3, r 0} x * marg (tableJoint c) {r 1, r 2, r 3} x ≤
      (marg (tableJoint c) {r 0} x * marg (tableJoint c) {r 2, r 3} x) *
        marg (tableDo c (r 0) x) {r 1} x := by
  let L (e : ℝ) := marg (tableJoint (mix c e)) {r 2, r 3, r 0} x *
    marg (tableJoint (mix c e)) {r 1, r 2, r 3} x
  let R (e : ℝ) := (marg (tableJoint (mix c e)) {r 0} x *
    marg (tableJoint (mix c e)) {r 2, r 3} x) * marg (tableDo (mix c e) (r 0) x) {r 1} x
  have hL : Continuous L := (continuous_observational c _ _).mul (continuous_observational c _ _)
  have hR : Continuous R := ((continuous_observational c _ _).mul
    (continuous_observational c _ _)).mul (continuous_interventional c _ _ _)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {e | L e ≤ R e} := by
    intro e he
    let M := mixModel c (Nat.zero_lt_of_lt (x (r 0)).isLt) hl hn hs he
    let t := r 0
    let y := r 1
    let a := r 2
    let b := r 3
    let p := M.joint
    have hp (z : Fin n → Fin m) : 0 < p z := prod_pos fun i _ => M.pos i z (z i)
    have hm (S : Finset (Fin n)) (z : Fin n → Fin m) : 0 < marg p S z :=
      marg_pos (fun w => (hp w).le) S (hp z)
    have hc (S U : Finset (Fin n)) (z : Fin n → Fin m) : 0 ≤ cond p S U z :=
      div_nonneg (hm _ _).le (hm _ _).le
    have hterm : cond p {a} {t,b} x * cond p {b} {t} x * cond p {y} {a,b} x ≤
        M.effect t y x := by
      rw [← hv (fun _ => m) M x]
      change _ ≤ ∑ z ∈ off {a,b} x,
        (cond p {a} {t,b} z * (cond p {b} {t} z * (cond p {y} {a,b} z * 1)))
      simp only [mul_one, ← mul_assoc]
      exact single_le_sum (fun _ _ => mul_nonneg (mul_nonneg (hc _ _ _) (hc _ _ _))
        (hc _ _ _)) (by simp [off])
    have hprod : cond p {b} {t} x * cond p {a} {t,b} x =
        marg p {a,b,t} x / marg p {t} x := by
      rw [show ({t,b} : Finset (Fin n)) = insert b {t} from insert_comm t b ∅]
      exact cond_mul_cond _ _ _ _ _ (hm _ _).ne'
    rw [mul_comm (cond p {a} {t,b} x), hprod,
      show cond p {y} {a,b} x = marg p {y,a,b} x / marg p {a,b} x from rfl,
      div_mul_div_comm] at hterm
    change L e ≤ R e
    have hd : tableDo (mix c e) t x = M.doJoint {t} x := tableDo_model M _ _
    change marg p {a,b,t} x * marg p {y,a,b} x ≤
      (marg p {t} x * marg p {a,b} x) * marg (tableDo (mix c e) t x) {y} x
    rw [hd]
    change _ ≤ (marg p {t} x * marg p {a,b} x) * M.effect t y x
    rw [mul_comm (marg p {t} x * marg p {a,b} x)]
    exact (div_le_iff₀ (mul_pos (hm {t} x) (hm {a,b} x))).mp hterm
  have hh := closure_minimal hsub (isClosed_le hL hR) zero_in_closure
  change L 0 ≤ R 0 at hh
  simpa only [L, R, mix_zero] using hh

private theorem sum_tableDo {G : Graph ι} (hG : Acyclic G) (c : Table ι m)
    (hl : ∀ i z z', (∀ j ∈ G i, z j = z' j) → c i z = c i z')
    (hn : ∀ i z v, 0 ≤ c i z v) (hs : ∀ i z, ∑ v, c i z v = 1)
    (t : ι) (x : ι → Fin m) :
    ∑ z, tableDo c t x z = 1 := by
  let L (e : ℝ) := marg (tableDo (mix c e) t x) ∅ x
  have hL : Continuous L := continuous_interventional c t ∅ x
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {e | L e = 1} := by
    intro e he
    let M := mixModel c (Nat.zero_lt_of_lt (x t).isLt) hl hn hs he
    change marg (tableDo M.cpt t x) ∅ x = 1
    rw [tableDo_model M, marg_empty]
    exact M.sum_doJoint hG _ _
  have hh := closure_minimal hsub (isClosed_eq hL continuous_const) zero_in_closure
  change marg (tableDo (mix c 0) t x) ∅ x = 1 at hh
  simpa only [mix_zero, marg_empty] using hh

end Tables

private def pack (a b : Bool) : Fin 4 := if a then (if b then 3 else 2) else (if b then 1 else 0)
private def first (v : Fin 4) : Bool := decide (2 ≤ v.val)
private def second (v : Fin 4) : Bool := decide (v.val % 2 = 1)

@[simp] private theorem first_pack (a b : Bool) : first (pack a b) = a := by
  cases a <;> cases b <;> decide

@[simp] private theorem second_pack (a b : Bool) : second (pack a b) = b := by
  cases a <;> cases b <;> decide

private theorem reaches_step {n : ℕ} {G : Graph (Fin n)} {w i : Fin n}
    (h : Reaches G w i ∧ i ≠ w) : ∃ p, Reaches G w p ∧ p ∈ G i := by
  rcases h.1.cases_tail with he | he
  · exact (h.2 he).elim
  · exact he

private theorem ancestor_under_of_valid {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G
      (⟨{r 2, r 3}, [(r 2, {r 0, r 3}), (r 3, {r 0}), (r 1, {r 2, r 3})]⟩ :
        Term (Fin n)) (r 0) (r 1))
    (ht : r 0 ∈ ancestors G {r 1}) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  classical
  let t := r 0
  let y := r 1
  let H := under G {t}
  change DSep H {t} {y} ∅
  have hty : t ≠ y := hr.ne (by decide)
  have hreach : Reaches G t y := ancestor_reaches ht
  by_contra hsep
  obtain ⟨w, hwT, hwY⟩ := common_of_not_marginal_dsep hsep
  have hH {i j : Fin n} (h : j ∈ H i) : j ∈ G i :=
    (Finset.mem_sdiff.mp h).1
  have htH {i j : Fin n} (h : j ∈ H i) : j ≠ t := by
    exact fun e => (Finset.mem_sdiff.mp h).2 (mem_singleton.mpr e)
  have hwt : w ≠ t := by
    intro e
    subst w
    rcases hwY.cases_head with e | ⟨i, hi, _⟩
    · exact hty e
    · exact htH hi rfl
  obtain ⟨rank, hRank⟩ := hG
  let p (i : Fin n) := if h : Reaches H w i ∧ i ≠ w then
    (reaches_step h).choose else i
  let q (i : Fin n) := if h : Reaches G t i ∧ i ≠ t then
    (reaches_step h).choose else i
  have hp {i} (h : Reaches H w i ∧ i ≠ w) :
      Reaches H w (p i) ∧ p i ∈ H i := by
    simpa only [p, dite_eq_left h] using (reaches_step h).choose_spec
  have hq {i} (h : Reaches G t i ∧ i ≠ t) :
      Reaches G t (q i) ∧ q i ∈ G i := by
    simpa only [q, dite_eq_left h] using (reaches_step h).choose_spec
  let av (i : Fin n) (z : Fin n → Fin 4) :=
    if Reaches H w i ∧ i ≠ w then first (z (p i)) else false
  let bv (i : Fin n) (z : Fin n → Fin 4) :=
    if Reaches G t i ∧ i ≠ t then
      if q i = t then first (z t) else second (z (q i))
    else false
  let atom (atv v : Fin 4) (d : ℝ) := if v = atv then d else 0
  let c : Table (Fin n) := fun i z v =>
    if i = w then
      atom (pack false (bv i z)) v (1/2) + atom (pack true (bv i z)) v (1/2)
    else atom (pack (av i z) (bv i z)) v 1
  have localC (i z z') (e : ∀ j ∈ G i, z j = z' j) : c i z = c i z' := by
    have ea : av i z = av i z' := by
      by_cases hi : Reaches H w i ∧ i ≠ w
      · simp [av, hi, e _ (hH (hp hi).2)]
      · simp only [av, ite_eq_right hi]
    have eb : bv i z = bv i z' := by
      by_cases hi : Reaches G t i ∧ i ≠ t
      · have eq := e _ (hq hi).2
        by_cases he : q i = t
        · simpa [bv, hi, he] using congrArg first (he ▸ eq)
        · simp [bv, hi, he, eq]
      · simp only [bv, ite_eq_right hi]
    simp only [c, ea, eb]
  have atom_nonneg (i v : Fin 4) {d : ℝ} (h : 0 ≤ d) : 0 ≤ atom i v d := by
    by_cases e : v = i <;> simp [atom, e, h]
  have c_nonneg (i z v) : 0 ≤ c i z v := by
    by_cases hi : i = w
    · simp only [c, hi, ite_true]
      exact add_nonneg (atom_nonneg _ _ (by norm_num)) (atom_nonneg _ _ (by norm_num))
    · simp only [c, hi, ite_false]
      exact atom_nonneg _ _ zero_le_one
  have c_norm (i z) : ∑ v, c i z v = 1 := by
    by_cases hi : i = w <;>
      norm_num [c, hi, atom, Finset.sum_add_distrib, Finset.sum_ite_eq']
  have deterministic (z : Fin n → Fin 4) (i) (hi : i ≠ w)
      (hn : c i z (z i) ≠ 0) : z i = pack (av i z) (bv i z) := by
    by_contra e
    exact hn (by simp [c, hi, atom, e])
  have supported (z : Fin n → Fin 4) (hn : tableJoint c z ≠ 0) :
      first (z y) = second (z y) := by
    have nn (i) : c i z (z i) ≠ 0 := Finset.prod_ne_zero_iff.mp hn i (mem_univ i)
    have fcopy : ∀ k (i : Fin n), rank i = k → Reaches H w i →
        first (z i) = first (z w) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro i hi hw
        by_cases e : i = w
        · simp [e]
        · have h := hp ⟨hw, e⟩
          have lt : rank (p i) < k := hi ▸ hRank i _ (hH h.2)
          have eq := congrArg first (deterministic z i e (nn i))
          rw [first_pack, show av i z = first (z (p i)) by simp [av, hw, e]] at eq
          exact eq.trans (ih _ lt _ rfl h.1)
    have bcopy : ∀ k (i : Fin n), rank i = k → Reaches G t i → i ≠ t →
        second (z i) = first (z t) := by
      intro k
      induction k using Nat.strongRecOn with
      | ind k ih =>
        intro i hi ht hne
        have h := hq ⟨ht, hne⟩
        have eb : second (z i) = bv i z := by
          by_cases e : i = w
          · by_contra bad
            have hz₀ : z i ≠ pack false (bv i z) := by
              intro eq
              exact bad (by rw [eq, second_pack])
            have hz₁ : z i ≠ pack true (bv i z) := by
              intro eq
              exact bad (by rw [eq, second_pack])
            exact nn i (by simp only [c, ite_eq_left e, atom, ite_eq_right hz₀, ite_eq_right hz₁, add_zero])
          · simpa only [second_pack] using congrArg second (deterministic z i e (nn i))
        rw [eb]
        by_cases e : q i = t
        · simp [bv, ht, hne, e]
        · have lt : rank (q i) < k := hi ▸ hRank i _ h.2
          simpa [bv, ht, hne, e] using ih _ lt _ rfl h.1 e
    exact (fcopy _ _ rfl hwY).trans ((bcopy _ _ rfl hreach hty.symm).trans
      (fcopy _ _ rfl hwT)).symm
  let zmake (s d : Bool) (i : Fin n) :=
    pack (if i = t then d else if Reaches H w i then s else false)
      (if Reaches G t i ∧ i ≠ t then d else false)
  have good (s d : Bool) (i : Fin n) (hi : i ≠ t ∨ d = s) :
      0 < c i (zmake s d) (zmake s d i) := by
    have eb : bv i (zmake s d) = if Reaches G t i ∧ i ≠ t then d else false := by
      by_cases h : Reaches G t i ∧ i ≠ t
      · have hq' := hq h
        by_cases e : q i = t
        · simp [bv, h, e, zmake]
        · simp [bv, h, e, zmake, hq'.1]
      · simp [bv, h]
    by_cases e : i = w
    · have he : zmake s d i = pack s (bv i (zmake s d)) := by
        rw [eb]
        simp only [zmake, ite_eq_right (e.trans_ne hwt), ite_eq_left (show Reaches H w i from e ▸ .refl)]
      rw [show c i (zmake s d) (zmake s d i) =
        atom (pack false (bv i (zmake s d))) (zmake s d i) (1/2) +
        atom (pack true (bv i (zmake s d))) (zmake s d i) (1/2) by simp only [c, ite_eq_left e]]
      rw [he]
      cases s
      · exact add_pos_of_pos_of_nonneg (by norm_num [atom]) (atom_nonneg _ _ (by norm_num))
      · exact add_pos_of_nonneg_of_pos (atom_nonneg _ _ (by norm_num)) (by norm_num [atom])
    · have ea : av i (zmake s d) = if i = t then d else if Reaches H w i then s else false := by
        by_cases h : Reaches H w i
        · have pp := hp ⟨h, e⟩
          have ep := htH pp.2
          have aa : av i (zmake s d) = s := by
            simp [av, h, e, zmake, ep, pp.1]
          rw [aa]
          rcases hi with ht' | hd
          · simp [ht', h]
          · simp [hd, h]
        · have nt : i ≠ t := fun eq => h (eq.symm ▸ hwT)
          simp [av, h, nt]
      have he : zmake s d i = pack (av i (zmake s d)) (bv i (zmake s d)) := by
        rw [ea, eb]
      norm_num [c, e, atom, he]
  let x : Fin n → Fin 4 := fun _ => pack false true
  have zero_marg : marg (tableJoint c) {y} x = 0 := by
    apply sum_eq_zero
    intro z hz
    have hzy : z y = pack false true := by
      exact agrees_on_marginal hz y (mem_singleton_self y)
    by_contra h
    have hh := supported z h
    simp [hzy] at hh
  have jnonneg (z : Fin n → Fin 4) : 0 ≤ tableJoint c z :=
    prod_nonneg fun i _ => c_nonneg i z (z i)
  have dnonneg (x' z : Fin n → Fin 4) : 0 ≤ tableDo c t x' z := by
    unfold tableDo
    split_ifs
    · exact prod_nonneg fun i _ => c_nonneg i z (z i)
    · exact le_rfl
  have posT : 0 < marg (tableJoint c) {t} (update x t (pack true false)) := by
    apply sum_pos' (fun z _ => jnonneg z)
    refine ⟨zmake true true, ?_, ?_⟩
    · simp [zmake]
    · exact prod_pos fun i _ => good true true i (Or.inr rfl)
  have posY : 0 < marg (tableDo c t (update x t (pack true false))) {y}
      (update x t (pack true false)) := by
    apply sum_pos' (fun z _ => dnonneg _ z)
    refine ⟨zmake false true, ?_, ?_⟩
    · simp [zmake, hty.symm, hreach, x]
    · unfold tableDo
      rw [ite_eq_left (by simp [zmake])]
      exact prod_pos fun i hi => good false true i (Or.inl (fun e => (mem_sdiff.mp hi).2 (mem_singleton.mpr e)))
  have posMix : 0 < ∑ u : Fin 4, let z := update x t u
      marg (tableJoint c) {t} z * marg (tableDo c t z) {y} z := by
    apply sum_pos'
    · intro u _
      exact mul_nonneg (sum_nonneg (fun z _ => jnonneg z))
        (sum_nonneg fun z _ => dnonneg _ z)
    · exact ⟨pack true false, mem_univ _, mul_pos posT posY⟩
  have eq := average_table r hr hv c localC c_nonneg c_norm x
  change (∑ u : Fin 4, let z := update x t u
    marg (tableJoint c) {t} z * marg (tableDo c t z) {y} z) =
      marg (tableJoint c) {y} x at eq
  rw [eq, zero_marg] at posMix
  exact (lt_irrefl _ posMix)

section Copy
open Classical

private def copyParent {n : ℕ} (G : Graph (Fin n)) (w i : Fin n) : Fin n :=
  if h : Reaches G w i ∧ i ≠ w then (reaches_step h).choose else i

private theorem copyParent_spec {n : ℕ} {G : Graph (Fin n)} {w i : Fin n}
    (h : Reaches G w i ∧ i ≠ w) :
    Reaches G w (copyParent G w i) ∧ copyParent G w i ∈ G i := by
  simpa only [copyParent, dite_eq_left h] using (reaches_step h).choose_spec

private def copyTable {n : ℕ} (G : Graph (Fin n)) (w : Fin n) : Table (Fin n) :=
  fun i z v =>
    if i = w then (if v = 0 then 1/2 else 0) + (if v = 1 then 1/2 else 0)
    else if v = (if Reaches G w i ∧ i ≠ w then z (copyParent G w i) else 0) then 1 else 0

private def copyAssignment {n : ℕ} (G : Graph (Fin n)) (w : Fin n) (b : Fin 4)
    (i : Fin n) := if Reaches G w i then b else 0

private theorem copyTable_local {n : ℕ} {G : Graph (Fin n)} (w i : Fin n)
    (z z' : Fin n → Fin 4) (he : ∀ j ∈ G i, z j = z' j) :
    copyTable G w i z = copyTable G w i z' := by
  funext v
  by_cases h : Reaches G w i ∧ i ≠ w
  · simp only [copyTable, ite_eq_left h, he _ (copyParent_spec h).2]
  · simp only [copyTable, ite_eq_right h]

private theorem copyTable_nonneg {n : ℕ} {G : Graph (Fin n)} (w i : Fin n)
    (z : Fin n → Fin 4) (v : Fin 4) : 0 ≤ copyTable G w i z v := by
  dsimp only [copyTable]
  split_ifs <;> norm_num

private theorem copyTable_norm {n : ℕ} {G : Graph (Fin n)} (w i : Fin n)
    (z : Fin n → Fin 4) : ∑ v, copyTable G w i z v = 1 := by
  by_cases hi : i = w <;>
    norm_num [copyTable, hi, Finset.sum_add_distrib, Finset.sum_ite_eq']

private theorem copyTable_pos {n : ℕ} {G : Graph (Fin n)} (w : Fin n)
    (b : Fin 4) (hb : b = 0 ∨ b = 1) :
    0 < tableJoint (copyTable G w) (copyAssignment G w b) := by
  refine prod_pos fun i _ => ?_
  by_cases hi : i = w
  · subst i
    have hw : Reaches G w w := .refl
    rcases hb with rfl | rfl <;> norm_num [copyTable, copyAssignment, hw]
  · by_cases h : Reaches G w i
    · have h' := (copyParent_spec ⟨h, hi⟩).1
      simp [copyTable, hi, h, copyAssignment, h']
    · simp [copyTable, hi, h, copyAssignment]

private theorem copyTable_supported {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (w : Fin n) (z : Fin n → Fin 4)
    (fact : ∀ i, i ≠ w → copyTable G w i z (z i) ≠ 0) :
    z = copyAssignment G w (z w) := by
  obtain ⟨rank, hrank⟩ := hG
  have key : ∀ k (i : Fin n), rank i = k → z i = copyAssignment G w (z w) i := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro i hi
      by_cases e : i = w
      · subst i
        simp [copyAssignment, show Reaches G w w from .refl]
      · have ez : z i = if Reaches G w i ∧ i ≠ w then z (copyParent G w i) else 0 := by
          by_contra he
          exact fact i e (by simp only [copyTable, ite_eq_right e, ite_eq_right he])
        by_cases h : Reaches G w i
        · have ap : Reaches G w i ∧ i ≠ w := ⟨h, e⟩
          have pp := copyParent_spec ap
          have hlt : rank (copyParent G w i) < k := hi ▸ hrank _ _ pp.2
          rw [ite_eq_left ap, ih _ hlt _ rfl] at ez
          simpa only [copyAssignment, ite_eq_left h, ite_eq_left pp.1] using ez
        · have ha : ¬ (Reaches G w i ∧ i ≠ w) := fun ha => h ha.1
          simpa only [copyAssignment, ite_eq_right h, ite_eq_right ha] using ez
  exact funext fun i => key _ i rfl

end Copy

private theorem no_common_with_summed_of_valid {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G
      (⟨{r 2, r 3}, [(r 2, {r 0, r 3}), (r 3, {r 0}), (r 1, {r 2, r 3})]⟩ :
        Term (Fin n)) (r 0) (r 1))
    (hNull : ¬ Reaches G (r 0) (r 1))
    (w : Fin n) (hwt : Reaches G w (r 0)) (hwy : Reaches G w (r 1))
    (hsum : Reaches G w (r 2) ∨ Reaches G w (r 3)) : False := by
  classical
  let t := r 0
  let y := r 1
  change Reaches G w t at hwt
  change Reaches G w y at hwy
  have hne : w ≠ t := fun e => hNull (show Reaches G t y from e ▸ hwy)
  have hty : t ≠ y := hr.ne (by decide)
  let active (i : Fin n) := Reaches G w i ∧ i ≠ w
  let p := copyParent G w
  have hp {i} (h : active i) : Reaches G w (p i) ∧ p i ∈ G i := copyParent_spec h
  let c := copyTable G w
  let obs := copyAssignment G w
  let x := obs 1
  have masspos : 0 < tableJoint c x := copyTable_pos w 1 (Or.inr rfl)
  have supported (z : Fin n → Fin 4) (hz : tableJoint c z ≠ 0) : z = obs (z w) :=
    copyTable_supported hG w z fun i _ => prod_ne_zero_iff.mp hz i (mem_univ i)
  have mass (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (hwi : Reaches G w i) :
      marg (tableJoint c) S x = tableJoint c x := by
    unfold marg
    apply sum_eq_single x
    · intro z hz hne
      by_contra hn
      have e := supported z hn
      have hzi := agrees_on_marginal hz i hi
      have hw1 : z w = 1 := by
        calc
          z w = obs (z w) i := by simp [obs, copyAssignment, hwi]
          _ = z i := congrFun e.symm i
          _ = x i := hzi
          _ = 1 := by simp [x, obs, copyAssignment, hwi]
      exact hne (e.trans (by rw [hw1]))
    · intro h
      exfalso
      apply h
      simp
  let Q : Graph (Fin n) := fun i => if active i then {p i} else ∅
  have subQ : Q.Sub G := by
    intro i j hj
    by_cases h : active i
    · have e : j = p i := by simpa [Q, h] using hj
      exact e.symm ▸ (hp h).2
    · simp [Q, h] at hj
  have carrier {i : Fin n} (hi : i ≠ t) :
      Reaches Q t i ↔ active i ∧ Reaches Q t (p i) := by
    constructor
    · intro h
      rcases h.cases_tail with e | ⟨j, hj, hji⟩
      · exact (hi e).elim
      · by_cases ha : active i
        · have e : j = p i := by simpa [Q, ha] using hji
          exact ⟨ha, e ▸ hj⟩
        · simp [Q, ha] at hji
    · rintro ⟨ha, h⟩
      exact h.tail (by simp [Q, ha])
  let u (i : Fin n) : Fin 4 := if Reaches Q t i then 1 else 0
  have uw : u w = 0 := by
    have h : ¬ Reaches Q t w := by
      rw [carrier hne]
      exact fun hh => hh.1.2 rfl
    simp [u, h]
  have upos (i : Fin n) (hi : i ≠ t) : 0 < c i u (u i) := by
    by_cases e : i = w
    · subst i
      norm_num [c, copyTable, uw]
    · by_cases h : active i
      · have eq : u i = u (p i) := by simp [u, carrier hi, h]
        change u i = u (copyParent G w i) at eq
        simp only [c, copyTable, ite_eq_right e, ite_eq_left (show Reaches G w i ∧ i ≠ w from h), ite_eq_left eq]
        norm_num
      · have hn : ¬ Reaches Q t i := fun hh => h ((carrier hi).mp hh).1
        simp only [c, copyTable, ite_eq_right e, ite_eq_right (show ¬ (Reaches G w i ∧ i ≠ w) from h), u, ite_eq_right hn]
        norm_num
  have hut : u t = x t := by simp [u, show Reaches Q t t from .refl, x, obs, copyAssignment, hwt]
  have huy : u y ≠ x y := by
    have hq : ¬ Reaches Q t y := fun h => hNull (@Relation.ReflTransGen.mono (Fin n) (fun a b => a ∈ Q b) (fun a b => a ∈ G b) (fun _ _ hj => subQ _ hj) t y h)
    simp [u, hq, x, obs, copyAssignment, hwy]
  have positive_do : 0 < tableDo c t x u := by
    rw [tableDo, ite_eq_left hut]
    exact prod_pos fun i hi => upos i (fun e => (mem_sdiff.mp hi).2 (mem_singleton.mpr e))
  have small : marg (tableDo c t x) {y} x < 1 := by
    rw [← sum_tableDo hG c (copyTable_local w) (copyTable_nonneg w) (copyTable_norm w) t x]
    unfold marg
    refine sum_lt_sum_of_subset (marginal_support_subset {y} x univ) (mem_univ u) ?_ positive_do ?_
    · exact fun h => huy (agrees_on_marginal h y (mem_singleton_self y))
    · intro z _ _
      unfold tableDo
      split_ifs
      · exact prod_nonneg fun i _ => copyTable_nonneg w i z (z i)
      · exact le_rfl
  have massAB : marg (tableJoint c) {r 2, r 3} x = tableJoint c x := by
    rcases hsum with h | h
    · exact mass _ _ (by simp) h
    · exact mass _ _ (by simp) h
  have H := single_cell_of_valid r hv c (copyTable_local w) (copyTable_nonneg w) (copyTable_norm w) x
  change marg (tableJoint c) {r 2,r 3,t} x * marg (tableJoint c) {y,r 2,r 3} x ≤
    marg (tableJoint c) {t} x * marg (tableJoint c) {r 2,r 3} x *
      marg (tableDo c t x) {y} x at H
  rw [mass _ t (by simp) hwt, mass _ y (by simp) hwy, mass _ t (by simp) hwt, massAB] at H
  have L := mul_lt_mul_of_pos_left small (mul_pos masspos masspos)
  rw [mul_one] at L
  exact (not_lt_of_ge H) L

private theorem no_directed_bypass_of_valid {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G
      (⟨{r 2, r 3}, [(r 2, {r 0, r 3}), (r 3, {r 0}), (r 1, {r 2, r 3})]⟩ :
        Term (Fin n)) (r 0) (r 1)) :
    ¬ Reaches (bar G {r 2, r 3}) (r 0) (r 1) := by
  classical
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  let H := bar G {a, b}
  have hsub : H.Sub G := by
    intro i j hj
    by_cases hi : i ∈ ({a, b} : Finset (Fin n))
    · simp [H, bar, hi] at hj
    · simpa [H, bar, hi] using hj
  have hH : Acyclic H := by
    obtain ⟨rank, hh⟩ := hG
    exact ⟨rank, fun i j h => hh i j (hsub i h)⟩
  have hyt : y ≠ t := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  have away (i) (hi : i ∈ ({a,b} : Finset (Fin n))) (hit : i ≠ t) :
      ¬ Reaches H t i := by
    intro h
    rcases h.cases_tail with eq | ⟨j, _, hj⟩
    · exact hit eq
    · simp [H, bar, hi] at hj
  have ha : ¬ Reaches H t a := away a (by simp) (hr.ne (by decide))
  have hb : ¬ Reaches H t b := away b (by simp) (hr.ne (by decide))
  intro hy
  change Reaches H t y at hy
  let c := copyTable H t
  let obs := copyAssignment H t
  let x := update (obs 0) y 1
  have cL (i z z') (e : ∀ j ∈ G i, z j = z' j) : c i z = c i z' :=
    copyTable_local t i z z' fun j hj => e j (hsub i hj)
  have jn (z) : 0 ≤ tableJoint c z := prod_nonneg fun i _ => copyTable_nonneg t i z (z i)
  have hmT : marg (tableJoint c) {a,b,t} x > 0 := by
    have e : marg (tableJoint c) {a,b,t} x = marg (tableJoint c) {a,b,t} (obs 0) := by
      apply marg_congr
      intro i hi
      apply update_of_ne
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact hya.symm
      · exact hyb.symm
      · exact hyt.symm
    rw [e]
    exact marg_pos jn _ (copyTable_pos t 0 (Or.inl rfl))
  have hmY : marg (tableJoint c) {y,a,b} x > 0 := by
    have e : marg (tableJoint c) {y,a,b} x = marg (tableJoint c) {y,a,b} (obs 1) := by
      apply marg_congr
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · simp [x, obs, copyAssignment, hy]
      · simp [x, obs, copyAssignment, hya.symm, ha]
      · simp [x, obs, copyAssignment, hyb.symm, hb]
    rw [e]
    exact marg_pos jn _ (copyTable_pos t 1 (Or.inr rfl))
  have hz : marg (tableDo c t x) {y} x = 0 := by
    apply sum_eq_zero
    intro z hz
    by_contra hn
    have hzy := agrees_on_marginal hz y (mem_singleton_self y)
    have hzt : z t = x t := by
      by_contra ht
      exact hn (by simp [tableDo, ht])
    have hprod : (∏ i ∈ univ \ {t}, c i z (z i)) ≠ 0 := by
      simpa only [tableDo, ite_eq_left hzt] using hn
    have ho := copyTable_supported hH t z fun i hi => prod_ne_zero_iff.mp hprod i (by simp [hi])
    have ht0 : z t = 0 := by
      rw [hzt]
      simp [x, obs, copyAssignment, hyt.symm]
    have hy0 : z y = 0 := by
      rw [congrFun ho y, ht0]
      simp [copyAssignment]
    simp [x, hy0] at hzy
  have le := single_cell_of_valid r hv c cL (copyTable_nonneg t) (copyTable_norm t) x
  change marg (tableJoint c) {a,b,t} x * marg (tableJoint c) {y,a,b} x ≤
    marg (tableJoint c) {t} x * marg (tableJoint c) {a,b} x *
      marg (tableDo c t x) {y} x at le
  rw [hz, mul_zero] at le
  exact (not_lt_of_ge le) (mul_pos hmT hmY)

end

/-- Three necessary conditions for the shape on arbitrary finite DAGs. -/
theorem necessary_partial (n : ℕ) (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    (r 0 ∈ ancestors G {r 1} → DSep (under G {r 0}) {r 0} {r 1} ∅) ∧
    r 0 ∉ ancestors (bar G {r 2, r 3}) {r 1} ∧
    (r 0 ∉ ancestors G {r 1} → ∀ w : Fin n,
      w ∈ ancestors G {r 0} → w ∈ ancestors G {r 1} →
      ¬ (w ∈ ancestors G {r 2} ∨ w ∈ ancestors G {r 3})) := by
  have hv' : ValidAll G
      (⟨{r 2, r 3}, [(r 2, {r 0, r 3}), (r 3, {r 0}), (r 1, {r 2, r 3})]⟩ :
        Term (Fin n)) (r 0) (r 1) := by
    simpa only [F, Term.map, image_insert, image_singleton, List.map] using hv
  refine ⟨ancestor_under_of_valid hG r hr hv', ?_, ?_⟩
  · exact fun h => no_directed_bypass_of_valid hG r hr hv' (ancestor_reaches h)
  · intro ht w hwt hwy hs
    exact no_common_with_summed_of_valid hG r hr hv' (fun h => ht (reaches_ancestor h))
      w (ancestor_reaches hwt) (ancestor_reaches hwy)
      (hs.imp ancestor_reaches ancestor_reaches)

section MoreGraphs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem reaches_mono {G H : Graph ι} (h : G.Sub H) {a b : ι}
    (p : Reaches G a b) : Reaches H a b :=
  @Relation.ReflTransGen.mono ι (fun a b => a ∈ G b) (fun a b => a ∈ H b)
    (fun _ _ e => h _ e) a b p

private theorem reaches_rank {G : Graph ι} {a b : ι} (p : Reaches G a b)
    {rank : ι → ℕ} (hr : ∀ i j, j ∈ G i → rank j < rank i) :
    rank a ≤ rank b := by
  induction p with
  | refl => rfl
  | tail _ e ih => exact ih.trans (hr _ _ e).le

private theorem reaches_rank_lt {G : Graph ι} {a b : ι} (p : Reaches G a b)
    (hne : a ≠ b) {rank : ι → ℕ} (hr : ∀ i j, j ∈ G i → rank j < rank i) :
    rank a < rank b := by
  rcases p.cases_tail with e | ⟨j, h, e⟩
  · exact (hne e.symm).elim
  · exact (reaches_rank h hr).trans_lt (hr _ _ e)

private def isolate (G : Graph ι) (s : ι) : Graph ι := under (bar G {s}) {s}

private theorem isolate_sub (G : Graph ι) (s : ι) : (isolate G s).Sub G := by
  intro i j hj
  have h := (mem_sdiff.mp hj).1
  by_cases e : i = s <;> simpa [bar, e] using h

private theorem reaches_isolate {G : Graph ι} {s a b : ι} (p : Reaches G a b)
    (hn : ¬ Reaches G s b) : Reaches (isolate G s) a b := by
  induction p with
  | refl => exact .refl
  | @tail j i h e ih =>
    have hi : i ≠ s := fun eq => hn (eq ▸ .refl)
    have hj : ¬ Reaches G s j := fun hh => hn (hh.tail e)
    have hj' : j ≠ s := fun eq => hj (eq ▸ .refl)
    exact (ih hj).tail (by simpa [isolate, under, bar, hi, hj'] using e)

private theorem reaches_under_single {G : Graph ι} {s a b : ι} (p : Reaches G a b)
    (hn : ¬ Reaches G s b) : Reaches (under G {s}) a b := by
  induction p with
  | refl => exact .refl
  | @tail j i h e ih =>
    have hj : ¬ Reaches G s j := fun hh => hn (hh.tail e)
    have ne : j ≠ s := fun eq => hj (eq ▸ .refl)
    exact (ih hj).tail (by simpa [under, ne] using e)

private theorem reaches_under_self {G : Graph ι} (hG : Acyclic G) {s a : ι}
    (p : Reaches G a s) : Reaches (under G {s}) a s := by
  rcases p.cases_tail with e | ⟨j, q, he⟩
  · exact e ▸ .refl
  obtain ⟨rank, hr⟩ := hG
  have hn : ¬ Reaches G s j := fun h => (not_lt_of_ge (reaches_rank h hr)) (hr _ _ he)
  have ne : j ≠ s := fun eq => hn (eq ▸ .refl)
  exact (reaches_under_single q hn).tail (by simpa [under, ne] using he)

private theorem no_edges_into_isolate (G : Graph ι) (s : ι) : isolate G s s = ∅ := by
  simp [isolate, under, bar]

private theorem iterate_stabilizes (f : Finset ι → Finset ι) (S : Finset ι)
    (he : ∀ T, T ⊆ f T) : f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S := by
  let T (k : ℕ) := f^[k] S
  have step (k : ℕ) : T (k+1) = f (T k) := Function.iterate_succ_apply' _ _ _
  have strict (k) (h : T (k+1) ≠ T k) : (T k).card < (T (k+1)).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨by rw [step]; exact he _, h.symm⟩)
  have length (k) (h : T (k+1) ≠ T k) : k ≤ (T k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have ne : T (k+1) ≠ T k := by
        intro e
        apply h
        rw [step (k+1),e,← step k]
        exact e
      exact Nat.lt_of_le_of_lt (ih ne) (strict k ne)
  by_contra h
  let k := Fintype.card ι
  have hn : T (k+1) ≠ T k := by rwa [step]
  exact (not_lt_of_ge (card_le_univ _)) ((length k hn).trans_lt (strict k hn))

private theorem ancestors_mono_local (G : Graph ι) {S T : Finset ι} (h : S ⊆ T) :
    ancestors G S ⊆ ancestors G T := by
  have hm : Monotone (addParents G) := by
    intro l m h i hi
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (h hi)
    · obtain ⟨_,j,hj,e⟩ := mem_filter.mp hi
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,j,h hj,e⟩)
  exact (hm.iterate _) h

private theorem no_moral_walk_local {G : Graph ι} {a b : ι}
    (hs : DSepDir G {a} {b} ∅) :
    ¬ Relation.ReflTransGen (moralAdj G (ancestors G ({a} ∪ {b} ∪ ∅))) a b := by
  let A := ancestors G ({a} ∪ {b} ∪ ∅)
  let f := addNeighbours G A ∅
  let R := f^[Fintype.card ι] {a}
  have hR : f R = R := iterate_stabilizes f {a} (fun _ => subset_union_left)
  have ha : a ∈ R := by
    have base (k : ℕ) : a ∈ f^[k] ({a} : Finset ι) := by
      induction k with
      | zero => exact mem_singleton_self a
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact mem_union_left _ ih
    exact base _
  have reach (i : ι) (h : Relation.ReflTransGen (moralAdj G A) a i) : i ∈ R := by
    induction h with
    | refl => exact ha
    | @tail i j _ e ih =>
      rw [← hR]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by simp, i, ih, e⟩)
  intro h
  have hb : b ∈ f^[Fintype.card ι] ({a} \ ∅) := by
    simpa only [sdiff_empty] using reach b h
  exact Finset.disjoint_left.mp hs hb (by simp)

private theorem marginal_dsep_pair_of_no_common {G : Graph ι} {x a b : ι}
    (hn : ∀ w, Reaches G w x → (Reaches G w a ∨ Reaches G w b) → False) :
    DSep G {x} {a,b} ∅ := by
  let A := ancestors G ({x} ∪ {a,b} ∪ ∅)
  have endpoint {i : ι} (hi : i ∈ A) : Reaches G i x ∨ Reaches G i a ∨ Reaches G i b := by
    obtain ⟨j, hj, p⟩ := iterate_parents_reaches G _ _ hi
    simp only [union_empty, mem_union, mem_insert, mem_singleton] at hj
    rcases hj with (rfl | rfl | rfl)
    · exact Or.inl p
    · exact Or.inr (Or.inl p)
    · exact Or.inr (Or.inr p)
  have propagate {i j : ι} (hx : Reaches G i x) (h : moralAdj G A i j) :
      Reaches G j x := by
    rcases h with ⟨_, hj, e | e | ⟨c,hc,he,he'⟩⟩
    · exact Relation.ReflTransGen.head e hx
    · rcases endpoint hj with h | h | h
      · exact h
      · exact (hn i hx (Or.inl (Relation.ReflTransGen.head e h))).elim
      · exact (hn i hx (Or.inr (Relation.ReflTransGen.head e h))).elim
    · rcases endpoint hc with h | h | h
      · exact Relation.ReflTransGen.head he' h
      · exact (hn i hx (Or.inl (Relation.ReflTransGen.head he h))).elim
      · exact (hn i hx (Or.inr (Relation.ReflTransGen.head he h))).elim
  have stay (S : Finset ι) (p : ι → Prop)
      (start : ∀ i ∈ S, p i) (step : ∀ {i j}, p i → moralAdj G A i j → p j) :
      ∀ k i, i ∈ (addNeighbours G A ∅)^[k] S → p i := by
    intro k
    induction k with
    | zero => exact start
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi
      simp [addNeighbours] at hi
      rcases hi with hi | ⟨j, hj, he⟩
      · exact ih i hi
      · exact step (ih j hj) he
  have symm {i j} (h : moralAdj G A i j) : moralAdj G A j i := by
    obtain ⟨hi,hj, h | h | ⟨c,hc,hi',hj'⟩⟩ := h
    · exact ⟨hj,hi,Or.inr (Or.inl h)⟩
    · exact ⟨hj,hi,Or.inl h⟩
    · exact ⟨hj,hi,Or.inr (Or.inr ⟨c,hc,hj',hi'⟩)⟩
  constructor
  · simp only [DSepDir, sdiff_empty, disjoint_left]
    intro i hi hj
    have h := stay {x} (fun i => Reaches G i x) (by simp [Relation.ReflTransGen.refl])
      propagate _ i hi
    rcases mem_insert.mp hj with (rfl | hj)
    · exact hn _ h (Or.inl .refl)
    · obtain rfl := mem_singleton.mp hj
      exact hn _ h (Or.inr .refl)
  · simp only [DSepDir, sdiff_empty, disjoint_left, mem_singleton]
    intro i hi e
    subst i
    have hA : ancestors G ({a,b} ∪ {x} ∪ ∅) = A := by
      rw [union_comm ({a,b} : Finset ι) {x}]
    rw [hA] at hi
    exact (stay {a,b} (fun i => ¬ Reaches G i x)
      (fun j hj hx => hn j hx (by
        rcases mem_insert.mp hj with rfl | hj
        · exact Or.inl .refl
        · obtain rfl := mem_singleton.mp hj
          exact Or.inr .refl))
      (fun hp h hj => hp (propagate hj (symm h))) _ x hi) .refl

end MoreGraphs

section ConditionalGraphs

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem reaches_isolate_of_no_to {G : Graph ι} {s a b : ι}
    (p : Reaches G a b) (hn : ¬ Reaches G a s) : Reaches (isolate G s) a b := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head i j e p ih =>
    have hi : i ≠ s := fun eq => hn (eq ▸ .refl)
    have hj : ¬ Reaches G j s := fun h => hn (Relation.ReflTransGen.head e h)
    have hj' : j ≠ s := fun eq => hj (eq ▸ .refl)
    exact Relation.ReflTransGen.head (by simpa [isolate, under, bar, hi, hj'] using e) (ih hj)

private theorem moral_symm {G : Graph ι} {A : Finset ι} {i j : ι}
    (h : moralAdj G A i j) : moralAdj G A j i := by
  rcases h with ⟨hi,hj,he | he | ⟨c,hc,hi',hj'⟩⟩
  · exact ⟨hj,hi,Or.inr (Or.inl he)⟩
  · exact ⟨hj,hi,Or.inl he⟩
  · exact ⟨hj,hi,Or.inr (Or.inr ⟨c,hc,hj',hi'⟩)⟩

private theorem common_blocks {H : Graph ι} {a b w : ι} (ha : Reaches H w a)
    (hb : Reaches H w b) : ¬ DSep H {a} {b} ∅ := by
  intro hs
  let A := ancestors H ({a} ∪ {b} ∪ ∅)
  have inAn (x) (hx : Reaches H x a ∨ Reaches H x b) : x ∈ A := by
    rcases hx with hx | hx
    · exact ancestors_mono_local H (by simp) (reaches_ancestor hx)
    · exact ancestors_mono_local H (by simp) (reaches_ancestor hx)
  have one (x z) (path : Reaches H x z) (hz : z = a ∨ z = b) :
      Relation.ReflTransGen (moralAdj H A) x z := by
    induction path using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head i j edge tail ih =>
      have jA : j ∈ A := inAn j (by rcases hz with rfl | rfl <;> simp [tail])
      have iA : i ∈ A := inAn i (by
        have p := Relation.ReflTransGen.head edge tail
        rcases hz with rfl | rfl <;> simp [p])
      exact Relation.ReflTransGen.head ⟨iA,jA,Or.inr (Or.inl edge)⟩ ih
  have ha' := one w a ha (Or.inl rfl)
  have hb' := one w b hb (Or.inr rfl)
  have rev {i j} (h : Relation.ReflTransGen (moralAdj H A) i j) :
      Relation.ReflTransGen (moralAdj H A) j i := by
    induction h with
    | refl => exact .refl
    | tail _ he ih =>
      obtain ⟨hi,hj,he | he | ⟨c,hc,hi',hj'⟩⟩ := he
      · exact Relation.ReflTransGen.head ⟨hj,hi,Or.inr (Or.inl he)⟩ ih
      · exact Relation.ReflTransGen.head ⟨hj,hi,Or.inl he⟩ ih
      · exact Relation.ReflTransGen.head ⟨hj,hi,Or.inr (Or.inr ⟨c,hc,hj',hi'⟩)⟩ ih
  exact no_moral_walk_local hs.1 ((rev ha').trans hb')

private theorem dsep_one_condition_of_disjoint {G : Graph ι} {x y s : ι}
    (hx : x ≠ s) (hy : y ≠ s)
    (cut : ∀ w, Reaches (isolate G s) w x → Reaches (isolate G s) w y → False)
    (bridge : ∀ w, Reaches (isolate G s) w x → Reaches G w s → False) :
    DSep G {x} {y} {s} := by
  classical
  let K := isolate G s
  let A := ancestors G ({x} ∪ {y} ∪ {s})
  let P (i : ι) := Reaches K i x
  have edge {i j : ι} (hi : i ≠ s) (hj : j ≠ s) (h : i ∈ G j) : i ∈ K j := by
    simpa [K, isolate, under, bar, hi, hj] using h
  have endpoint {i : ι} (hi : i ∈ A) :
      P i ∨ Reaches K i y ∨ Reaches G i s := by
    by_cases h : Reaches G i s
    · exact Or.inr (Or.inr h)
    obtain ⟨j,hj,p⟩ := iterate_parents_reaches G _ _ hi
    simp only [mem_union, mem_singleton] at hj
    rcases hj with (rfl | rfl) | rfl
    · exact Or.inl (reaches_isolate_of_no_to p h)
    · exact Or.inr (Or.inl (reaches_isolate_of_no_to p h))
    · exact (h p).elim
  have prop {i j : ι} (hi : i ≠ s) (hj : j ≠ s) (pi : P i) (e : moralAdj G A i j) :
      P j := by
    rcases e with ⟨_,hjA,e | e | ⟨c,hc,ei,ej⟩⟩
    · exact Relation.ReflTransGen.head (edge hj hi e) pi
    · rcases endpoint hjA with h | h | h
      · exact h
      · exact (cut i pi (Relation.ReflTransGen.head (edge hi hj e) h)).elim
      · exact (bridge i pi (Relation.ReflTransGen.head e h)).elim
    · have hns : c ≠ s := fun h => bridge i pi (Relation.ReflTransGen.single (h ▸ ei))
      rcases endpoint hc with h | h | h
      · exact Relation.ReflTransGen.head (edge hj hns ej) h
      · exact (cut i pi (Relation.ReflTransGen.head (edge hi hns ei) h)).elim
      · exact (bridge i pi (Relation.ReflTransGen.head ei h)).elim
  have stay (S : Finset ι) (Q : ι → Prop)
      (start : ∀ i ∈ S, i ≠ s ∧ Q i)
      (step : ∀ {i j}, i ≠ s → j ≠ s → Q i → moralAdj G A i j → Q j) :
      ∀ k i, i ∈ (addNeighbours G A {s})^[k] S → i ≠ s ∧ Q i := by
    intro k
    induction k with
    | zero => exact start
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi
      rcases mem_union.mp hi with hi | hi
      · exact ih i hi
      · obtain ⟨_,hn,j,hj,he⟩ := mem_filter.mp hi
        have hn' : i ≠ s := fun e => hn (mem_singleton.mpr e)
        obtain ⟨hj',qj⟩ := ih j hj
        exact ⟨hn',step hj' hn' qj he⟩
  have py : ¬ P y := fun h => cut y h .refl
  constructor
  · simp only [DSepDir, disjoint_left]
    intro i hi hj
    have e : i = y := mem_singleton.mp (mem_sdiff.mp hj).1
    subst i
    exact py (stay _ P (fun j hj => by
      obtain rfl := mem_singleton.mp (mem_sdiff.mp hj).1
      exact ⟨hx,.refl⟩) prop _ _ hi).2
  · simp only [DSepDir, disjoint_left]
    intro i hi hj
    have e : i = x := mem_singleton.mp (mem_sdiff.mp hj).1
    subst i
    rw [union_comm ({y} : Finset ι) {x}] at hi
    exact (stay _ (fun i => ¬ P i) (fun j hj => by
      obtain rfl := mem_singleton.mp (mem_sdiff.mp hj).1
      exact ⟨hy,py⟩)
      (fun hi hj hn e hp => hn (prop hj hi hp (moral_symm e))) _ _ hi).2 .refl

private theorem bridge_of_dconnected {G : Graph ι} {x y s : ι} (hx : x ≠ s) (hy : y ≠ s)
    (h : ¬ DSep G {x} {y} {s})
    (cut : ∀ w, Reaches (isolate G s) w x → Reaches (isolate G s) w y → False) :
    (∃ u, Reaches (isolate G s) u x ∧ Reaches G u s) ∧
      (∃ v, Reaches (isolate G s) v y ∧ Reaches G v s) := by
  constructor
  · by_contra he
    exact h (dsep_one_condition_of_disjoint hx hy cut (fun w p q => he ⟨w,p,q⟩))
  · by_contra he
    exact h (dsep_one_condition_of_disjoint hy hx (fun w p q => cut w q p)
      (fun w p q => he ⟨w,p,q⟩)).symm

end ConditionalGraphs

section TwoSignals
open Classical

private def pointMass (x z : Fin 4) (p : ℝ) : ℝ := if z = x then p else 0

private theorem pointMass_nonneg (x z : Fin 4) {p : ℝ} (h : 0 ≤ p) :
    0 ≤ pointMass x z p := by
  by_cases e : z = x <;> simp [pointMass, e, h]

@[simp] private theorem sum_pointMass (x : Fin 4) (p : ℝ) :
    ∑ z, pointMass x z p = p := by
  simp [pointMass, Finset.sum_ite_eq']

private theorem pack_eq_iff {a b c d : Bool} :
    pack a b = pack c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa only [first_pack] using congrArg first h,
      by simpa only [second_pack] using congrArg second h⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem sum_tableJoint {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (c : Table (Fin n))
    (hl : ∀ i z z', (∀ j ∈ G i, z j = z' j) → c i z = c i z')
    (hn : ∀ i z v, 0 ≤ c i z v) (hs : ∀ i z, ∑ v, c i z v = 1) :
    ∑ z, tableJoint c z = 1 := by
  let x : Fin n → Fin 4 := fun _ => 0
  let L (e : ℝ) := marg (tableJoint (mix c e)) ∅ x
  have hL : Continuous L := continuous_observational c ∅ x
  have heq : Set.Ioo (0 : ℝ) 1 ⊆ {e | L e = 1} := by
    intro e he
    let M := mixModel c (by decide) hl hn hs he
    change marg M.joint ∅ x = 1
    rw [marg_empty, ← M.doJoint_empty x]
    exact M.sum_doJoint hG ∅ x
  have h := closure_minimal heq (isClosed_eq hL continuous_const) zero_in_closure
  change L 0 = 1 at h
  simpa only [L, mix_zero, marg_empty] using h

private theorem merge_countermodel {n : ℕ} {G H : Graph (Fin n)}
    (hG : Acyclic G) (hHG : H.Sub G)
    (t y d o u v : Fin n)
    (hty : t ≠ y) (htd : t ≠ d) (hyd : y ≠ d) (hdo : d ≠ o)
    (hut : Reaches H u t) (hud : Reaches H u d)
    (hvy : Reaches H v y) (hvd : Reaches H v d)
    (huy : ¬ Reaches H u y) (hvt : ¬ Reaches H v t)
    (huo : ¬ Reaches H u o) (hvo : ¬ Reaches H v o)
    (hd : ∀ i, d ∉ H i) :
    ∃ (c : Table (Fin n)) (x : Fin n → Fin 4),
      (∀ i z z', (∀ j ∈ G i, z j = z' j) → c i z = c i z') ∧
      (∀ i z v, 0 ≤ c i z v) ∧ (∀ i z, ∑ v, c i z v = 1) ∧
      marg (tableJoint c) {d,o,t} x = 1/2 ∧
      marg (tableJoint c) {y,d,o} x = 1/2 ∧
      marg (tableJoint c) {t} x = 1/2 ∧
      marg (tableJoint c) {d,o} x = 3/4 ∧
      marg (tableDo c t x) {y} x ≤ 1/2 := by
  have huv : u ≠ v := fun e => huy (e ▸ hvy)
  have hdu : d ≠ u := by
    intro eq
    rcases hut.cases_head with e | ⟨j, hj, _⟩
    · exact htd (e.symm.trans eq.symm)
    · exact hd j (eq ▸ hj)
  have hdv : d ≠ v := by
    intro eq
    rcases hvy.cases_head with e | ⟨j, hj, _⟩
    · exact hyd (e.symm.trans eq.symm)
    · exact hd j (eq ▸ hj)
  have hvu : ¬ Reaches H v u := fun h => hvt (h.trans hut)
  have huv' : ¬ Reaches H u v := fun h => huy (h.trans hvy)
  have htv : t ≠ v := fun h => hvt (h.symm ▸ Relation.ReflTransGen.refl)
  let read (w : Fin n) (f : Fin 4 → Bool) (i : Fin n) (z : Fin n → Fin 4) :=
    if Reaches H w i ∧ i ≠ w then f (z (copyParent H w i)) else false
  let out (i : Fin n) (p q : Bool) := if i = d then pack (p || q) false else pack p q
  let c (β : Bool → ℝ) : Table (Fin n) := fun i z k =>
    if i = u then pointMass (pack false false) k (1/2) + pointMass (pack true false) k (1/2)
    else if i = v then pointMass (pack false false) k (β false) + pointMass (pack false true) k (β true)
    else pointMass (out i (read u first i z) (read v second i z)) k 1
  have hcL (β) (i z z') (e : ∀ j ∈ G i, z j = z' j) : c β i z = c β i z' := by
    have rr (w f) : read w f i z = read w f i z' := by
      by_cases h : Reaches H w i ∧ i ≠ w
      · simp [read, h, e _ (hHG _ (copyParent_spec h).2)]
      · simp only [read, ite_eq_right h]
    simp only [c, rr]
  have hcN (β) (hβ : ∀ q, 0 ≤ β q) (i z k) : 0 ≤ c β i z k := by
    unfold c
    split_ifs
    · exact add_nonneg (pointMass_nonneg _ _ (by norm_num)) (pointMass_nonneg _ _ (by norm_num))
    · exact add_nonneg (pointMass_nonneg _ _ (hβ false)) (pointMass_nonneg _ _ (hβ true))
    · exact pointMass_nonneg _ _ zero_le_one
  have hcS (β) (hβ : β false + β true = 1) (i z) : ∑ k, c β i z k = 1 := by
    by_cases hu : i = u <;> by_cases hv : i = v <;>
      norm_num [c, hu, hv, Finset.sum_add_distrib, hβ]
  let emit (p q : Bool) (i : Fin n) :=
    out i (if Reaches H u i then p else false) (if Reaches H v i then q else false)
  have eu (p q) : emit p q u = pack p false := by
    simp [emit, out, hdu.symm, hvu, show Reaches H u u from .refl]
  have ev (p q) : emit p q v = pack false q := by
    simp [emit, out, hdv.symm, huv', show Reaches H v v from .refl]
  have et (p q) : emit p q t = pack p false := by simp [emit, out, htd, hut, hvt]
  have ey (p q) : emit p q y = pack false q := by simp [emit, out, hyd, huy, hvy]
  have ed (p q) : emit p q d = pack (p || q) false := by simp [emit, out, hud, hvd]
  have eo (p q) : emit p q o = pack false false := by simp [emit, out, hdo.symm, huo, hvo]
  have er (w : Fin n) (s : Bool) (f : Fin 4 → Bool) (i : Fin n) (p q : Bool)
      (hi : i ≠ w) (hw : ∀ j, j ≠ d → Reaches H w j → f (emit p q j) = s) :
      read w f i (emit p q) = if Reaches H w i then s else false := by
    by_cases e : Reaches H w i
    · obtain ⟨h1,h2⟩ := copyParent_spec ⟨e,hi⟩
      have ne : copyParent H w i ≠ d := fun h => hd i (h ▸ h2)
      simp [read, e, hi, hw _ ne h1]
    · simp [read, e]
  let fair : Bool → ℝ := fun _ => 1/2
  let J := tableJoint (c fair)
  have jN (z) : 0 ≤ J z := prod_nonneg fun i _ => hcN fair (fun _ => by norm_num [fair]) i z (z i)
  have jS : ∑ z, J z = 1 := sum_tableJoint hG _ (hcL fair)
    (hcN fair (fun _ => by norm_num [fair])) (hcS fair (by norm_num [fair]))
  have mass (p q) : J (emit p q) = 1/4 := by
    have hP : ∀ i, c fair i (emit p q) (emit p q i) =
        if i = u ∨ i = v then 1/2 else 1 := by
      intro i
      by_cases hu : i = u
      · subst i
        cases p <;> norm_num [c, eu, fair, pointMass, pack]
      by_cases hv : i = v
      · subst i
        cases q <;> norm_num [c, huv.symm, ev, fair, pointMass, pack]
      have e1 := er u p first i p q hu (by
        intro j hj hj'
        simp [emit, out, hj, hj'])
      have e2 := er v q second i p q hv (by
        intro j hj hj'
        simp [emit, out, hj, hj'])
      have ehe : emit p q i = out i (read u first i (emit p q)) (read v second i (emit p q)) := by
        rw [e1,e2]
      simp only [c, ite_eq_right hu, ite_eq_right hv, pointMass, ite_eq_left ehe,
        ite_eq_right (not_or.mpr ⟨hu,hv⟩)]
    change (∏ i, c fair i (emit p q) (emit p q i)) = _
    rw [show (∏ i, c fair i (emit p q) (emit p q i)) =
        ∏ i : Fin n, if i ∈ ({u,v} : Finset (Fin n)) then (1/2 : ℝ) else 1 by
      apply prod_congr rfl
      intro i _
      simpa only [mem_insert, mem_singleton] using hP i]
    rw [← prod_filter]
    rw [show univ.filter (fun i : Fin n => i ∈ ({u,v} : Finset (Fin n))) = {u,v}
      from by ext i; simp, prod_insert (by simp [huv]), prod_singleton]
    norm_num
  let emitPair (pq : Bool × Bool) := emit pq.1 pq.2
  have inj : Function.Injective emitPair := by
    rintro ⟨p,q⟩ ⟨p',q'⟩ e
    have e1 := congrFun e t
    have e2 := congrFun e y
    change emit p q t = emit p' q' t at e1
    change emit p q y = emit p' q' y at e2
    simpa only [Prod.mk.injEq] using And.intro
      ((pack_eq_iff.mp (by simpa only [et] using e1)).1)
      ((pack_eq_iff.mp (by simpa only [ey] using e2)).2)
  let D := univ.image emitPair
  have massD : ∑ z ∈ D, J z = 1 := by
    rw [Finset.sum_image (fun _ _ _ _ h => inj h)]
    simp only [emitPair, mass]
    norm_num [Fintype.card_prod]
  have zeroD (z) (hz : z ∉ D) : J z = 0 := by
    have h := sum_le_sum_of_subset_of_nonneg (s := insert z D) (t := univ)
      (f := J) (subset_univ _) (fun i _ _ => jN i)
    rw [sum_insert hz, massD, jS] at h
    linarith [jN z]
  let x := emit true true
  have obs (S : Finset (Fin n)) :
      marg J S x = ∑ pq : Bool × Bool,
        if ∀ i ∈ S, emitPair pq i = x i then (1/4 : ℝ) else 0 := by
    unfold marg
    rw [sum_filter]
    rw [← sum_subset (subset_univ D) (fun z _ hz => by simp [zeroD z hz])]
    rw [Finset.sum_image (fun _ _ _ _ h => inj h)]
    simp only [emitPair, mass]
  have m1 : marg J {d,o,t} x = 1/2 := by
    rw [obs, Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, emitPair, x, ed, eo, et, pack_eq_iff]
  have m2 : marg J {y,d,o} x = 1/2 := by
    rw [obs, Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, emitPair, x, ed, eo, ey, pack_eq_iff]
  have m3 : marg J {t} x = 1/2 := by
    rw [obs, Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, emitPair, x, et, pack_eq_iff]
  have m4 : marg J {d,o} x = 3/4 := by
    rw [obs, Fintype.sum_prod_type]
    norm_num [Fintype.sum_bool, emitPair, x, ed, eo, pack_eq_iff]
  let force : Bool → ℝ := fun q => if q then 1 else 0
  have dN (z) : 0 ≤ tableDo (c force) t x z := by
    unfold tableDo
    split_ifs
    · exact prod_nonneg fun i _ => hcN force (by intro q; cases q <;> norm_num [force]) i z (z i)
    · exact le_rfl
  have dS : ∑ z, tableDo (c force) t x z = 1 :=
    sum_tableDo hG _ (hcL force) (hcN force (by intro q; cases q <;> norm_num [force]))
      (hcS force (by norm_num [force])) t x
  have compare (z) (hyz : z y = x y) :
      tableDo (c fair) t x z = (1/2) * tableDo (c force) t x z := by
    by_cases ht : z t = x t
    · simp only [tableDo, if_pos ht]
      have hvU : v ∈ (univ : Finset (Fin n)) \ {t} := by simp [htv.symm]
      rw [← insert_erase hvU, prod_insert (notMem_erase _ _), prod_insert (notMem_erase _ _)]
      have eqr : (∏ i ∈ (univ \ {t}).erase v, c fair i z (z i)) =
          ∏ i ∈ (univ \ {t}).erase v, c force i z (z i) := by
        apply prod_congr rfl
        intro i hi
        simp [c, ne_of_mem_erase hi]
      rw [← eqr, ← mul_assoc]
      by_cases hz : ∏ i ∈ (univ \ {t}).erase v, c fair i z (z i) = 0
      · rw [hz, mul_zero, mul_zero]
      have nz (i) (hit : i ≠ t) (hiv : i ≠ v) : c fair i z (z i) ≠ 0 :=
        prod_ne_zero_iff.mp hz i (by simp [hit, hiv])
      obtain ⟨rank, hr⟩ := hG
      have trace : ∀ k i, rank i = k → i ≠ d → Reaches H v i →
          second (z i) = second (z v) := by
        intro k
        induction k using Nat.strongRecOn with
        | ind k ih =>
          intro i hki hid hvi
          by_cases hiv : i = v
          · rw [hiv]
          have hiu : i ≠ u := fun e => hvu (e ▸ hvi)
          have hit : i ≠ t := fun e => hvt (e ▸ hvi)
          obtain ⟨hp1,hp2⟩ := copyParent_spec ⟨hvi,hiv⟩
          have ho : z i = out i (read u first i z) (read v second i z) := by
            by_contra e
            exact nz i hit hiv (by simp [c, hiu, hiv, pointMass, e])
          rw [ho]
          simp only [out, ite_eq_right hid, second_pack, read, if_pos (And.intro hvi hiv)]
          exact ih _ (hki ▸ hr _ _ (hHG _ hp2)) _ rfl
            (fun e => hd i (e ▸ hp2)) hp1
      have hvbit := trace _ y rfl hyd hvy
      rw [hyz, show x y = pack false true from ey _ _, second_pack] at hvbit
      have hzero : z v ≠ pack false false := by
        intro e
        simp [e] at hvbit
      have eV : c fair v z (z v) = (1/2) * c force v z (z v) := by
        have hp : pack false true ≠ pack false false := by
          rw [ne_eq, pack_eq_iff]
          decide
        by_cases htrue : z v = pack false true <;>
          norm_num only [c, ite_eq_right huv.symm, ite_true, pointMass, ite_eq_right hzero, ite_eq_right hp,
            htrue, ite_true, ite_false, fair, force, Bool.false_eq_true, zero_add,
            mul_one, mul_zero]
      rw [eV]
    · simp [tableDo, ht]
  have dm : marg (tableDo (c fair) t x) {y} x ≤ 1/2 := by
    calc
      _ = (1/2) * marg (tableDo (c force) t x) {y} x := by
        rw [marg, marg, mul_sum]
        refine sum_congr rfl fun z hz => compare z (agrees_on_marginal hz y (mem_singleton_self y))
      _ ≤ (1/2) * ∑ z, tableDo (c force) t x z := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact sum_le_sum_of_subset_of_nonneg (fun i _ => mem_univ i) fun i _ _ => dN i
      _ = 1/2 := by rw [dS, mul_one]
  exact ⟨c fair, x, hcL fair, hcN fair (fun _ => by norm_num [fair]),
    hcS fair (by norm_num [fair]), m1,m2,m3,m4,dm⟩

end TwoSignals

section NullEffect

private theorem isolate_in {n : ℕ} (G : Graph (Fin n)) {o i : Fin n}
    (h : Reaches (isolate G o) i o) : i = o := by
  rcases h.cases_tail with e | ⟨j, _, he⟩
  · exact e.symm
  · simp only [no_edges_into_isolate, Finset.notMem_empty] at he

private theorem isolate_out {n : ℕ} (G : Graph (Fin n)) {o i : Fin n}
    (h : Reaches (isolate G o) o i) : o = i := by
  rcases h.cases_head with e | ⟨j, he, _⟩
  · exact e
  · exact False.elim ((mem_sdiff.mp he).2 (mem_singleton_self o))

private theorem one_role_cut_of_valid {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hNull : ¬ Reaches G (r 0) (r 1)) (d o : Fin n)
    (hrole : (d = r 2 ∧ o = r 3) ∨ (d = r 3 ∧ o = r 2)) :
    DSep (isolate G o) {r 0} {d} ∅ ∨ DSep (isolate G o) {r 1} {d} ∅ := by
  classical
  have hv' : ValidAll G
      (⟨{r 2, r 3}, [(r 2, {r 0, r 3}), (r 3, {r 0}), (r 1, {r 2, r 3})]⟩ :
        Term (Fin n)) (r 0) (r 1) := by
    simpa only [F, Term.map, image_insert, image_singleton, List.map] using hv
  let t := r 0
  let y := r 1
  let K := isolate G o
  let H := under K {d}
  change DSep K {t} {d} ∅ ∨ DSep K {y} {d} ∅
  have subK : K.Sub G := isolate_sub G o
  have subHK : H.Sub K := fun _ _ h => (mem_sdiff.mp h).1
  have subH : H.Sub G := fun i _ h => subK i (subHK i h)
  have hK : Acyclic K := by
    obtain ⟨rank, h⟩ := hG
    exact ⟨rank, fun i j e => h i j (subK i e)⟩
  have hty : t ≠ y := hr.ne (by decide)
  have htd : t ≠ d := by rcases hrole with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact hr.ne (by decide)
  have hyd : y ≠ d := by rcases hrole with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact hr.ne (by decide)
  have hdo : d ≠ o := by rcases hrole with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact hr.ne (by decide)
  have two : ({r 2, r 3} : Finset (Fin n)) = {d,o} := by
    rcases hrole with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact insert_comm (r 2) (r 3) (∅ : Finset (Fin n))
  have noTriple (w) (wt : Reaches G w t) (wy : Reaches G w y) (wd : Reaches G w d) : False := by
    apply no_common_with_summed_of_valid hG r hr hv' hNull w wt wy
    rcases hrole with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact Or.inl wd
    · exact Or.inr wd
  by_contra h
  obtain ⟨u,ut,ud⟩ := common_of_not_marginal_dsep (fun e => h (Or.inl e))
  obtain ⟨v,vy,vd⟩ := common_of_not_marginal_dsep (fun e => h (Or.inr e))
  have noDT : ¬ Reaches K d t := fun e =>
    noTriple v (reaches_mono subK (vd.trans e)) (reaches_mono subK vy) (reaches_mono subK vd)
  have noDY : ¬ Reaches K d y := fun e =>
    noTriple u (reaches_mono subK ut) (reaches_mono subK (ud.trans e)) (reaches_mono subK ud)
  have noUY : ¬ Reaches H u y := fun e =>
    noTriple u (reaches_mono subK ut) (reaches_mono subH e) (reaches_mono subK ud)
  have noVT : ¬ Reaches H v t := fun e =>
    noTriple v (reaches_mono subH e) (reaches_mono subK vy) (reaches_mono subK vd)
  have noO (w) (wd : Reaches K w d) : ¬ Reaches H w o := by
    intro e
    have wo : w = o := isolate_in G (reaches_mono subHK e)
    have h' : Reaches K o d := wo ▸ wd
    exact hdo (isolate_out G h').symm
  obtain ⟨c,x,cL,cN,cS,m1,m2,m3,m4,dm⟩ := merge_countermodel hG subH
    t y d o u v hty htd hyd hdo (reaches_under_single ut noDT)
    (reaches_under_self hK ud) (reaches_under_single vy noDY) (reaches_under_self hK vd)
    noUY noVT (noO u ud) (noO v vd) (fun i e => (mem_sdiff.mp e).2 (mem_singleton_self d))
  have hcell := single_cell_of_valid r hv' c cL cN cS x
  have e1 : ({r 2,r 3,t} : Finset (Fin n)) = {d,o,t} := by
    have eq : ({r 2,r 3,t} : Finset (Fin n)) = {r 2,r 3} ∪ {t} := by ext i; simp [or_assoc]
    rw [eq,two]
    ext i
    simp [or_assoc]
  change marg (tableJoint c) {r 2,r 3,t} x * marg (tableJoint c) {y,r 2,r 3} x ≤
    marg (tableJoint c) {t} x * marg (tableJoint c) {r 2,r 3} x *
      marg (tableDo c t x) {y} x at hcell
  rw [e1, show ({y,r 2,r 3} : Finset (Fin n)) = {y,d,o} from congrArg (insert y) two,
    two,m1,m2,m3,m4] at hcell
  linarith

private theorem null_marginal_separation_of_valid {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hNull : r 0 ∉ ancestors G {r 1}) :
    DSep G {r 0} {r 2} ∅ ∨ DSep G {r 0} {r 3} ∅ ∨
      DSep G {r 1} {r 2} ∅ ∨ DSep G {r 1} {r 3} ∅ := by
  have hN : ¬ Reaches G (r 0) (r 1) := fun h => hNull (reaches_ancestor h)
  have triple := (necessary_partial n G hG r hr hv).2.2 hNull
  have noTriple (w o) (ho : o = r 2 ∨ o = r 3)
      (wt : Reaches G w (r 0)) (wy : Reaches G w (r 1)) (wo : Reaches G w o) : False := by
    apply triple w (reaches_ancestor wt) (reaches_ancestor wy)
    rcases ho with rfl | rfl
    · exact Or.inl (reaches_ancestor wo)
    · exact Or.inr (reaches_ancestor wo)
  obtain ⟨rank,hRank⟩ := hG
  have excluded (d o) (hrole : (d = r 2 ∧ o = r 3) ∨ (d = r 3 ∧ o = r 2))
      (hord : rank d ≤ rank o) (hdt : ¬ DSep G {r 0} {d} ∅)
      (hdy : ¬ DSep G {r 1} {d} ∅) (hot : ¬ DSep G {r 0} {o} ∅)
      (hoy : ¬ DSep G {r 1} {o} ∅) : False := by
    have ho : o = r 2 ∨ o = r 3 := by
      rcases hrole with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    have hod : o ≠ d := by
      rcases hrole with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact hr.ne (by decide)
    have noOD : ¬ Reaches G o d := fun p => (not_lt_of_ge hord) (reaches_rank_lt p hod hRank)
    obtain ⟨u,ut,ud⟩ := common_of_not_marginal_dsep hdt
    obtain ⟨v,vy,vd⟩ := common_of_not_marginal_dsep hdy
    obtain ⟨i,it,io⟩ := common_of_not_marginal_dsep hot
    obtain ⟨j,jy,jo⟩ := common_of_not_marginal_dsep hoy
    have noOT : ¬ Reaches G o (r 0) := fun p => noTriple j o ho (jo.trans p) jy jo
    have noOY : ¬ Reaches G o (r 1) := fun p => noTriple i o ho it (io.trans p) io
    have htCut := reaches_isolate ut noOT
    have hdCut := reaches_isolate ud noOD
    have hyCut := reaches_isolate vy noOY
    have hdCut' := reaches_isolate vd noOD
    rcases one_role_cut_of_valid ⟨rank,hRank⟩ r hr hv hN d o hrole with h | h
    · exact common_blocks htCut hdCut h
    · exact common_blocks hyCut hdCut' h
  by_contra hfalse
  have ha : ¬ DSep G {r 0} {r 2} ∅ := fun h => hfalse (Or.inl h)
  have hb : ¬ DSep G {r 0} {r 3} ∅ := fun h => hfalse (Or.inr (Or.inl h))
  have hc : ¬ DSep G {r 1} {r 2} ∅ := fun h => hfalse (Or.inr (Or.inr (Or.inl h)))
  have hd : ¬ DSep G {r 1} {r 3} ∅ := fun h => hfalse (Or.inr (Or.inr (Or.inr h)))
  rcases le_total (rank (r 2)) (rank (r 3)) with h | h
  · exact excluded (r 2) (r 3) (Or.inl ⟨rfl,rfl⟩) h ha hc hb hd
  · exact excluded (r 3) (r 2) (Or.inr ⟨rfl,rfl⟩) h hb hd ha hc

end NullEffect

/-- A remaining null-effect obstruction with one separated marginal pair. -/
def NullBridge {n : ℕ} (G : Graph (Fin n)) (x z d o : Fin n) : Prop :=
  DSep G {z} {o} ∅ ∧
  (∃ w, Reaches (isolate G o) w z ∧ Reaches (isolate G o) w d) ∧
  (∃ u, Reaches (isolate G o) u x ∧ Reaches G u o) ∧
  (∃ v, Reaches (isolate G o) v d ∧ Reaches G v o)

private theorem reduce_null_pair {n : ℕ} {G : Graph (Fin n)} {x z d o : Fin n}
    (hx : x ≠ o) (hd : d ≠ o)
    (hz : DSep G {z} {o} ∅)
    (hcut : DSep (isolate G o) {x} {d} ∅ ∨ DSep (isolate G o) {z} {d} ∅) :
    DSep G {z} {d,o} ∅ ∨ DSep G {x} {d} {o} ∨ NullBridge G x z d o := by
  have noBridge (w) (wz : Reaches G w z) (wo : Reaches G w o) : False :=
    common_blocks wz wo hz
  by_cases h : ∃ w, Reaches G w z ∧ Reaches G w d
  · obtain ⟨w,wz,wd⟩ := h
    have ne : ¬ Reaches G w o := noBridge w wz
    have wz' := reaches_isolate_of_no_to wz ne
    have wd' := reaches_isolate_of_no_to wd ne
    have cut := hcut.resolve_right (common_blocks wz' wd')
    by_cases h' : DSep G {x} {d} {o}
    · exact Or.inr (Or.inl h')
    · have ⟨a,b⟩ := bridge_of_dconnected hx hd h' (fun _ p q => common_blocks p q cut)
      exact Or.inr (Or.inr ⟨hz,⟨w,wz',wd'⟩,a,b⟩)
  · exact Or.inl (marginal_dsep_pair_of_no_common fun w p q =>
      q.elim (fun hw => h ⟨w,p,hw⟩) (noBridge w p))

/-- For a null effect, validity implies the criterion or one of four
    single-condition obstructions, obtained by permuting the two pairs of roles. -/
theorem necessary_null_reduction (n : ℕ) (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hNull : r 0 ∉ ancestors G {r 1}) :
    C.Holds G r ∨
      NullBridge G (r 0) (r 1) (r 2) (r 3) ∨
      NullBridge G (r 0) (r 1) (r 3) (r 2) ∨
      NullBridge G (r 1) (r 0) (r 2) (r 3) ∨
      NullBridge G (r 1) (r 0) (r 3) (r 2) := by
  have hN : ¬ Reaches G (r 0) (r 1) := fun h => hNull (reaches_ancestor h)
  have ca := one_role_cut_of_valid hG r hr hv hN (r 2) (r 3) (Or.inl ⟨rfl,rfl⟩)
  have cb := one_role_cut_of_valid hG r hr hv hN (r 3) (r 2) (Or.inr ⟨rfl,rfl⟩)
  have eSet : ({r 3,r 2} : Finset (Fin n)) = {r 2,r 3} := insert_comm _ _ (∅ : Finset (Fin n))
  have hcrit : C.Holds G r ↔
      DSep G {r 0} {r 2,r 3} ∅ ∨ DSep G {r 1} {r 2,r 3} ∅ ∨
      (DSep G {r 1} {r 3} ∅ ∧ DSep G {r 0} {r 2} {r 3}) ∨
      (DSep G {r 0} {r 3} ∅ ∧ DSep G {r 1} {r 2} {r 3}) ∨
      (DSep G {r 1} {r 2} ∅ ∧ DSep G {r 0} {r 3} {r 2}) ∨
      (DSep G {r 0} {r 2} ∅ ∧ DSep G {r 1} {r 3} {r 2}) := by
    simp [C,Crit.Holds,Mut.graph,hNull]
  have h02 : r 0 ≠ r 2 := hr.ne (by decide)
  have h03 : r 0 ≠ r 3 := hr.ne (by decide)
  have h12 : r 1 ≠ r 2 := hr.ne (by decide)
  have h13 : r 1 ≠ r 3 := hr.ne (by decide)
  have h23 : r 2 ≠ r 3 := hr.ne (by decide)
  rcases null_marginal_separation_of_valid hG r hr hv hNull with h | h | h | h
  · rcases reduce_null_pair h12 h23.symm h (cb.elim Or.inr Or.inl) with hj | hd | hb
    · exact Or.inl (hcrit.mpr (Or.inl (eSet ▸ hj)))
    · exact Or.inl (hcrit.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h,hd⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hb)))
  · rcases reduce_null_pair h13 h23 h (ca.elim Or.inr Or.inl) with hj | hd | hb
    · exact Or.inl (hcrit.mpr (Or.inl hj))
    · exact Or.inl (hcrit.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,hd⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hb)))
  · rcases reduce_null_pair h02 h23.symm h cb with hj | hd | hb
    · exact Or.inl (hcrit.mpr (Or.inr (Or.inl (eSet ▸ hj))))
    · exact Or.inl (hcrit.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h,hd⟩))))))
    · exact Or.inr (Or.inr (Or.inl hb))
  · rcases reduce_null_pair h03 h23 h ca with hj | hd | hb
    · exact Or.inl (hcrit.mpr (Or.inr (Or.inl hj)))
    · exact Or.inl (hcrit.mpr (Or.inr (Or.inr (Or.inl ⟨h,hd⟩))))
    · exact Or.inr (Or.inl hb)

/-- Validity forces the criterion or one of the remaining configurations. -/
theorem necessary_cases (n : ℕ) (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    C.Holds G r ∨
    (r 0 ∈ ancestors G {r 1} ∧ DSep (under G {r 0}) {r 0} {r 1} ∅ ∧
      r 0 ∉ ancestors (bar G {r 2, r 3}) {r 1} ∧ ¬ DSep G {r 0} {r 1} {r 2, r 3}) ∨
    (r 0 ∉ ancestors G {r 1} ∧
      (NullBridge G (r 0) (r 1) (r 2) (r 3) ∨ NullBridge G (r 0) (r 1) (r 3) (r 2) ∨
       NullBridge G (r 1) (r 0) (r 2) (r 3) ∨ NullBridge G (r 1) (r 0) (r 3) (r 2))) := by
  by_cases h : r 0 ∈ ancestors G {r 1}
  · obtain ⟨hunder,hbypass,_⟩ := necessary_partial n G hG r hr hv
    by_cases hsep : DSep G {r 0} {r 1} {r 2,r 3}
    · exact Or.inl (by simp [C,Crit.Holds,Mut.graph,h,hunder h,hsep])
    · exact Or.inr (Or.inl ⟨h,hunder h,hbypass,hsep⟩)
  · rcases necessary_null_reduction n G hG r hr hv h with hc | hb
    · exact Or.inl hc
    · exact Or.inr (Or.inr ⟨h,hb⟩)

private theorem acyclic_sub {n : ℕ} {G H : Graph (Fin n)}
    (hG : Acyclic G) (h : H.Sub G) : Acyclic H := by
  obtain ⟨rank,hr⟩ := hG
  exact ⟨rank,fun i j e => hr i j (h i e)⟩

section ThreeSignals
open Classical

private abbrev Bits := Fin 3 → Bool
private abbrev Signal := Fin (Fintype.card Bits)
private noncomputable def encode : Bits ≃ Signal := Fintype.equivFin Bits

private theorem sum_bits (f : Bits → ℝ) :
    ∑ s, f s = ∑ p : Bool, ∑ q : Bool, ∑ b : Bool, f ![p,q,b] := by
  let e : Bool × Bool × Bool ≃ Bits :=
    ⟨fun s => ![s.1,s.2.1,s.2.2], fun s => (s 0,s 1,s 2), by intro s; cases s; rfl,
      by intro s; funext i; fin_cases i <;> rfl⟩
  calc
    _ = ∑ s : Bool × Bool × Bool, f (e s) :=
      Fintype.sum_equiv e.symm _ _ fun s => by simp
    _ = _ := by simp [Fintype.sum_prod_type, e]

private theorem bridge_countermodel {n : ℕ} {G H : Graph (Fin n)}
    (hG : Acyclic G) (sub : H.Sub G)
    (l r d o : Fin n) (src : Fin 3 → Fin n)
    (hinj : Function.Injective src) (hd : ∀ i, d ∉ H i) (ho : ∀ i, o ∉ H i)
    (hSrcD : ∀ k, src k ≠ d) (hSrcO : ∀ k, src k ≠ o)
    (hld : l ≠ d) (hlo : l ≠ o) (hrd : r ≠ d) (hro : r ≠ o) (hod : o ≠ d)
    (hL : ∀ k, Reaches H (src k) l ↔ k = 0)
    (hR : ∀ k, Reaches H (src k) r ↔ k = 1)
    (hD : ∀ k, Reaches H (src k) d ↔ k ≠ 0)
    (hO : ∀ k, Reaches H (src k) o ↔ k ≠ 1) :
    ∃ (c : Table (Fin n) (Fintype.card Bits)) (x : Fin n → Signal),
      (∀ i z z', (∀ j ∈ G i, z j = z' j) → c i z = c i z') ∧
      (∀ i z v, 0 ≤ c i z v) ∧ (∀ i z, ∑ v, c i z v = 1) ∧
      marg (tableJoint c) {d,o,l} x = 3/8 ∧
      marg (tableJoint c) {d,o,r} x = 3/8 ∧
      marg (tableJoint c) {l} x = 1/2 ∧
      marg (tableJoint c) {r} x = 1/2 ∧
      marg (tableJoint c) {d,o} x = 1/2 ∧
      marg (tableDo c l x) {r} x ≤ 1/2 ∧
      marg (tableDo c r x) {l} x ≤ 1/2 := by
  let out (i : Fin n) (s : Bits) : Signal := encode
    (if i = d then fun _ => s 1 || s 2
      else if i = o then fun _ => s 0 || !s 2
      else s)
  let feed (i : Fin n) (z : Fin n → Signal) (p : Bool) (k : Fin 3) : Bool :=
    if i = src k then p
    else if Reaches H (src k) i then encode.symm (z (copyParent H (src k) i)) k
    else false
  let atom (v w : Signal) (p : ℝ) : ℝ := if v = w then p else 0
  let c (β : Fin n → Bool → ℝ) : Table (Fin n) (Fintype.card Bits) :=
    fun i z v => atom v (out i (feed i z false)) (β i false) +
      atom v (out i (feed i z true)) (β i true)
  have localC (β) (i z z') (h : ∀ j ∈ G i, z j = z' j) : c β i z = c β i z' := by
    have hf (p) : feed i z p = feed i z' p := by
      funext k
      by_cases h₁ : i = src k
      · simp [feed,h₁]
      by_cases h₂ : Reaches H (src k) i
      · have e := (copyParent_spec ⟨h₂,h₁⟩).2
        simp [feed,h₁,h₂,h _ (sub _ e)]
      · simp [feed,h₁,h₂]
    simp only [c,hf]
  have nonnegC (β) (h : ∀ i p, 0 ≤ β i p) (i z v) : 0 ≤ c β i z v := by
    exact add_nonneg (by simp [atom,apply_ite,h]) (by simp [atom,apply_ite,h])
  have normC (β) (h : ∀ i, β i false + β i true = 1) (i z) : ∑ v, c β i z v = 1 := by
    simpa [c,atom,sum_add_distrib] using h i
  let fair (i : Fin n) (p : Bool) : ℝ := 1/2
  have fairN := nonnegC fair (by intro i p; norm_num [fair])
  have fairS := normC fair (by intro i; norm_num [fair])
  let emit (s : Bits) (i : Fin n) := out i (fun k => if Reaches H (src k) i then s k else false)
  let X := emit (fun _ => true)
  have readEmit (s : Bits) (k : Fin 3) (i : Fin n) (hi : i ≠ d) (hi' : i ≠ o) :
      encode.symm (emit s i) k = if Reaches H (src k) i then s k else false := by
    simp [emit,out,hi,hi']
  have feedEmit (s : Bits) (i : Fin n) (p : Bool) (k : Fin 3) :
      feed i (emit s) p k =
        if i = src k then p else if Reaches H (src k) i then s k else false := by
    by_cases h₁ : i = src k
    · simp [feed,h₁]
    by_cases h₂ : Reaches H (src k) i
    · have ⟨hp,he⟩ := copyParent_spec ⟨h₂,h₁⟩
      have nd : copyParent H (src k) i ≠ d := fun eq => hd i (eq ▸ he)
      have no : copyParent H (src k) i ≠ o := fun eq => ho i (eq ▸ he)
      simp [feed,h₁,h₂,readEmit s k _ nd no,hp]
    · simp [feed,h₁,h₂]
  let sourceSet := univ.image src
  have emitEq (s : Bits) (i : Fin n) (p : Bool) :
      emit s i = out i (feed i (emit s) p) ↔ ∀ k, i = src k → p = s k := by
    by_cases h : ∃ k, i = src k
    · obtain ⟨k,rfl⟩ := h
      rw [show emit s (src k) = encode (fun j => if Reaches H (src j) (src k) then s j else false) by
        simp only [emit,out,hSrcD,hSrcO,ite_false],
        show out (src k) (feed (src k) (emit s) p) = encode (feed (src k) (emit s) p) by
          simp only [out,hSrcD,hSrcO,ite_false], encode.injective.eq_iff]
      constructor
      · intro e j hj
        have e' := congrFun e j
        have reach : Reaches H (src j) (src k) := hj ▸ Relation.ReflTransGen.refl
        rw [feedEmit,if_pos hj,if_pos reach] at e'
        exact e'.symm
      · intro hp
        funext j
        rw [feedEmit]
        by_cases hj : src k = src j
        · have reach : Reaches H (src j) (src k) := hj ▸ Relation.ReflTransGen.refl
          rw [if_pos reach, if_pos hj, hp j hj]
        · rw [if_neg hj]
    · push_neg at h
      have eq : feed i (emit s) p = fun k => if Reaches H (src k) i then s k else false := by
        funext k
        rw [feedEmit,if_neg (h k)]
      simp only [eq,h,false_implies,implies_true,iff_true] <;> rfl
  have mass (s : Bits) : tableJoint (c fair) (emit s) = 1/8 := by
    have each (i : Fin n) : c fair i (emit s) (emit s i) = if i ∈ sourceSet then 1/2 else 1 := by
      by_cases h : i ∈ sourceSet
      · obtain ⟨k,_,rfl⟩ := mem_image.mp h
        have iff' (p : Bool) : (∀ j, src k = src j → p = s j) ↔ p = s k :=
          ⟨fun h => h k rfl, fun e j hj => by rwa [← hinj hj]⟩
        simp only [c,atom,fair,emitEq,iff',if_pos h]
        cases s k <;> norm_num
      · have hh (k : Fin 3) : i ≠ src k := fun e => h (mem_image.mpr ⟨k,mem_univ _,e.symm⟩)
        norm_num [c,atom,fair,emitEq,hh,h]
    unfold tableJoint
    simp_rw [each]
    rw [← prod_filter]
    have e : univ.filter (fun i => i ∈ sourceSet) = sourceSet := by ext i; simp
    rw [e,prod_const,show sourceSet.card = 3 by
      simp [sourceSet,card_image_of_injective _ hinj]]
    norm_num
  have emitInj : Function.Injective emit := by
    intro s s' h
    funext k
    have eq := congrArg (fun z : Fin n → Signal => encode.symm (z (src k)) k) h
    simpa [readEmit, hSrcD, hSrcO, show Reaches H (src k) (src k) from .refl] using eq
  let j := tableJoint (c fair)
  have jN (z) : 0 ≤ j z := prod_nonneg fun i _ => fairN i z (z i)
  have jS : ∑ z, j z = 1 := by
    let I (e : ℝ) := marg (tableJoint (mix (c fair) e)) ∅ X
    have hI' : Set.Ioo (0 : ℝ) 1 ⊆ {e | I e = 1} := by
      intro e he
      let M := mixModel (c fair) (Nat.zero_lt_of_lt (X l).isLt) (localC _) fairN fairS he
      change marg M.joint ∅ X = 1
      rw [marg_empty, ← M.doJoint_empty X]
      exact M.sum_doJoint hG ∅ X
    have eq := closure_minimal hI' (isClosed_eq (continuous_observational _ _ _) continuous_const) zero_in_closure
    change I 0 = 1 at eq
    simpa [I,marg_empty,j] using eq
  let D := univ.image emit
  have dMass : ∑ z ∈ D, j z = 1 := by
    rw [sum_image (fun _ _ _ _ h => emitInj h)]
    simp only [j,mass]
    rw [sum_bits]
    norm_num [Fintype.sum_bool]
  have zeroOff (z) (hz : z ∉ D) : j z = 0 := by
    have h := sum_le_sum_of_subset_of_nonneg (s := insert z D) (t := univ)
      (f := j) (subset_univ _) (fun i _ _ => jN i)
    rw [sum_insert hz,dMass,jS] at h
    linarith [jN z]
  have obs (S : Finset (Fin n)) :
      marg j S X = ∑ s : Bits, if ∀ i ∈ S, emit s i = X i then (1/8 : ℝ) else 0 := by
    unfold marg
    rw [sum_filter]
    rw [← sum_subset (subset_univ D) (fun z _ hz => by simp [zeroOff z hz])]
    rw [sum_image (fun _ _ _ _ h => emitInj h)]
    simp only [j,mass]
  have el (s : Bits) : emit s l = X l ↔ s 0 = true := by
    simp only [X,emit,out,hld,hlo,ite_false,encode.injective.eq_iff,hL]
    constructor
    · intro e
      simpa using congrFun e 0
    · intro e
      funext k
      by_cases h : k = 0 <;> simp [h,e]
  have er (s : Bits) : emit s r = X r ↔ s 1 = true := by
    simp only [X,emit,out,hrd,hro,ite_false,encode.injective.eq_iff,hR]
    constructor
    · intro e
      simpa using congrFun e 1
    · intro e
      funext k
      by_cases h : k = 1 <;> simp [h,e]
  have ed (s : Bits) : emit s d = X d ↔ (s 1 || s 2) = true := by
    simpa [X,emit,out,hD] using
      (show ((fun _ : Fin 3 => s 1 || s 2) = (fun _ => true)) ↔ (s 1 || s 2) = true from
        ⟨fun e => congrFun e 0, fun e => congrArg (fun b _ => b) e⟩)
  have eo (s : Bits) : emit s o = X o ↔ (s 0 || !s 2) = true := by
    simpa [X,emit,out,hO,hod] using
      (show ((fun _ : Fin 3 => s 0 || !s 2) = (fun _ => true)) ↔ (s 0 || !s 2) = true from
        ⟨fun e => congrFun e 0, fun e => congrArg (fun b _ => b) e⟩)
  have m₁ : marg j {d,o,l} X = 3/8 := by
    rw [obs,sum_bits]
    norm_num [Fintype.sum_bool,ed,eo,el]
  have m₂ : marg j {d,o,r} X = 3/8 := by
    rw [obs,sum_bits]
    norm_num [Fintype.sum_bool,ed,eo,er]
  have m₃ : marg j {l} X = 1/2 := by
    rw [obs,sum_bits]
    norm_num [Fintype.sum_bool,el]
  have m₄ : marg j {r} X = 1/2 := by
    rw [obs,sum_bits]
    norm_num [Fintype.sum_bool,er]
  have m₅ : marg j {d,o} X = 1/2 := by
    rw [obs,sum_bits]
    norm_num [Fintype.sum_bool,ed,eo]
  have doBound (t y : Fin n) (k : Fin 3) (az : Reaches H (src k) y)
      (at' : ¬ Reaches H (src k) t) (yd : y ≠ d) (yo : y ≠ o) :
      marg (tableDo (c fair) t X) {y} X ≤ 1/2 := by
    let β (i : Fin n) (p : Bool) : ℝ := if i = src k then if p then 1 else 0 else 1/2
    have βN := nonnegC β (by intro i p; cases p <;> by_cases e : i = src k <;> norm_num [β,e])
    have βS := normC β (by intro i; by_cases e : i = src k <;> norm_num [β,e])
    have srcT : src k ≠ t := fun e => at' (e ▸ Relation.ReflTransGen.refl)
    have cmp (z : Fin n → Signal) (hy : z y = X y) :
        tableDo (c fair) t X z = (1/2) * tableDo (c β) t X z := by
      by_cases ht : z t = X t
      · simp only [tableDo,if_pos ht]
        have vm : src k ∈ (univ : Finset (Fin n)) \ {t} := by simp [srcT]
        rw [← insert_erase vm,prod_insert (notMem_erase _ _),prod_insert (notMem_erase _ _)]
        have e : (∏ i ∈ (univ \ {t}).erase (src k), c β i z (z i)) =
            ∏ i ∈ (univ \ {t}).erase (src k), c fair i z (z i) := by
          apply prod_congr rfl
          intro i hi
          simp [c,β,fair,ne_of_mem_erase hi]
        rw [e,← mul_assoc]
        by_cases hz : (∏ i ∈ (univ \ {t}).erase (src k), c fair i z (z i)) = 0
        · rw [hz,mul_zero,mul_zero]
        have nz (i) (hit : i ≠ t) (his : i ≠ src k) : c fair i z (z i) ≠ 0 :=
          prod_ne_zero_iff.mp hz i (by simp [hit,his])
        have good (i) (hit : i ≠ t) (his : i ≠ src k) :
            z i = out i (feed i z false) ∨ z i = out i (feed i z true) := by
          by_contra! e
          exact nz i hit his (by simp [c,atom,e.1,e.2])
        obtain ⟨rank,hrank⟩ := hG
        have trace : ∀ u i, rank i = u → i ≠ d → i ≠ o → Reaches H (src k) i →
            encode.symm (z i) k = encode.symm (z (src k)) k := by
          intro u
          induction u using Nat.strongRecOn with
          | ind u IH =>
            intro i hu hid hio hi
            by_cases he : i = src k
            · rw [he]
            have hit : i ≠ t := fun e => at' (e ▸ hi)
            obtain ⟨hp,he'⟩ := copyParent_spec ⟨hi,he⟩
            have nd : copyParent H (src k) i ≠ d := fun e => hd i (e ▸ he')
            have no : copyParent H (src k) i ≠ o := fun e => ho i (e ▸ he')
            have e := IH _ (hu ▸ hrank _ _ (sub _ he')) _ rfl nd no hp
            have hread (p) : encode.symm (out i (feed i z p)) k =
                encode.symm (z (src k)) k := by simpa [out,hid,hio,feed,he,hi] using e
            rcases good i hit he with h | h
            · rw [h,hread]
            · rw [h,hread]
        have q := trace _ y rfl yd yo az
        rw [hy,show encode.symm (X y) k = true by simp [X,readEmit,yd,yo,az]] at q
        have bad : z (src k) ≠ out (src k) (feed (src k) z false) := by
          intro h
          have h' := congrArg (fun w => encode.symm w k) h
          simp [out,hSrcD,hSrcO,feed,← q] at h'
        simp [c,β,fair,atom,bad]
      · simp [tableDo,ht]
    calc
      _ = (1/2) * marg (tableDo (c β) t X) {y} X := by
        rw [marg,marg,mul_sum]
        refine sum_congr rfl fun z hz => cmp z (agrees_on_marginal hz y (mem_singleton_self y))
      _ ≤ (1/2) * ∑ z, tableDo (c β) t X z := by
        gcongr
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        intro z _ _
        by_cases h : z t = X t
        · simp only [tableDo,if_pos h]
          exact prod_nonneg fun i _ => βN i z (z i)
        · simp [tableDo,h]
      _ = 1/2 := by rw [sum_tableDo hG _ (localC _) βN βS,mul_one]
  exact ⟨c fair,X,localC _,fairN,fairS,m₁,m₂,m₃,m₄,m₅,
    doBound l r 1 ((hR 1).2 rfl) (by simp [hL]) hrd hro,
    doBound r l 0 ((hL 0).2 rfl) (by simp [hR]) hld hlo⟩

end ThreeSignals

private theorem reaches_sink {ι : Type*} [DecidableEq ι] {H : Graph ι} {s z : ι}
    (hs : ∀ i, s ∉ H i) (p : Reaches H s z) : s = z := by
  rcases p.cases_head with e | ⟨j,e,_⟩
  · exact e
  · exact (hs j e).elim

private theorem under_sub_local {ι : Type*} [DecidableEq ι] (G : Graph ι) (S : Finset ι) :
    (under G S).Sub G := fun _ _ e => (mem_sdiff.mp e).1

private theorem sink_of_under {ι : Type*} [DecidableEq ι] (G : Graph ι) (S : Finset ι)
    {s : ι} (h : s ∈ S) (i : ι) : s ∉ under G S i := fun e => (mem_sdiff.mp e).2 h

set_option maxHeartbeats 2000000 in
private theorem no_bridge_of_valid {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (ρ : Fin 4 → Fin n) (hρ : Function.Injective ρ)
    (hv : ValidAll G (F.map ρ) (ρ 0) (ρ 1))
    (hNull : ¬ Reaches G (ρ 0) (ρ 1))
    (l r d o : Fin n)
    (ends : (l = ρ 0 ∧ r = ρ 1) ∨ (l = ρ 1 ∧ r = ρ 0))
    (sums : (d = ρ 2 ∧ o = ρ 3) ∨ (d = ρ 3 ∧ o = ρ 2)) :
    ¬ NullBridge G l r d o := by
  intro bridge
  obtain ⟨sep,⟨w,wr,wd⟩,⟨u,ul,uo⟩,⟨v,vd,vo⟩⟩ := bridge
  let K := isolate G o
  let J := under G {o}
  let H := under J {d}
  have subKJ : K.Sub J := by
    intro i j e
    by_cases hi : i = o <;> simpa [K,J,isolate,under,bar,hi] using e
  have subJG : J.Sub G := under_sub_local _ _
  have subHJ : H.Sub J := under_sub_local _ _
  have subHG : H.Sub G := fun i _ e => subJG i (subHJ i e)
  have subKH (a b : Fin n) (p : Reaches K a b) (h : ¬ Reaches J d b) :
      Reaches H a b := reaches_under_single (reaches_mono subKJ p) h
  have hJ := acyclic_sub hG subJG
  have jsink : ∀ i, o ∉ J i := sink_of_under G {o} (mem_singleton_self o)
  have hsinkD : ∀ i, d ∉ H i := sink_of_under J {d} (mem_singleton_self d)
  have hsinkO (i) : o ∉ H i := fun e => jsink i (subHJ i e)
  have hld : l ≠ d := by
    rcases ends with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      rcases sums with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact hρ.ne (by decide)
  have hrd : r ≠ d := by
    rcases ends with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      rcases sums with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact hρ.ne (by decide)
  have hlo : l ≠ o := by
    rcases ends with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
      rcases sums with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact hρ.ne (by decide)
  have hro : r ≠ o := by
    rcases ends with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;>
      rcases sums with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact hρ.ne (by decide)
  have hod : o ≠ d := by
    rcases sums with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> exact hρ.ne (by decide)
  have noc (a) (ar : Reaches G a r) (ao : Reaches G a o) : False :=
    common_blocks ar ao sep
  have subKG : K.Sub G := isolate_sub _ _
  have ndO : ¬ Reaches G d o := fun p =>
    noc w (reaches_mono subKG wr) ((reaches_mono subKG wd).trans p)
  have ndR : ¬ Reaches G d r := fun p =>
    noc v ((reaches_mono subKG vd).trans p) vo
  have sepK : DSep K {l} {d} ∅ := by
    have cut := one_role_cut_of_valid hG ρ hρ hv hNull d o sums
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact cut.resolve_right (common_blocks wr wd)
    · exact cut.resolve_left (common_blocks wr wd)
  have iso : isolate J o = K := by
    funext i
    ext j
    by_cases hi : i = o <;> simp [J,K,isolate,under,bar,hi]
  have toK {a b} (p : Reaches J a b) (hb : b ≠ o) : Reaches K a b := by
    rw [← iso]
    exact reaches_isolate p (fun e => hb (reaches_sink jsink e).symm)
  have ndL : ¬ Reaches J d l := fun p => common_blocks ((vd.trans (toK p hlo))) vd sepK
  have huL := subKH u l ul ndL
  have hwR := subKH w r wr (fun p => ndR (reaches_mono subJG p))
  have hwD : Reaches H w d := reaches_under_self hJ (reaches_mono subKJ wd)
  have hvD : Reaches H v d := reaches_under_self hJ (reaches_mono subKJ vd)
  have huO : Reaches H u o := reaches_under_single (reaches_under_self hG uo)
    (fun p => ndO (reaches_mono subJG p))
  have hvO : Reaches H v o := reaches_under_single (reaches_under_self hG vo)
    (fun p => ndO (reaches_mono subJG p))
  have nuR : ¬ Reaches H u r := fun p => noc u (reaches_mono subHG p) uo
  have nvR : ¬ Reaches H v r := fun p => noc v (reaches_mono subHG p) vo
  have nwO : ¬ Reaches H w o := fun p => noc w (reaches_mono subHG hwR) (reaches_mono subHG p)
  have nuD : ¬ Reaches H u d := fun p => common_blocks ul (toK (reaches_mono subHJ p) hod.symm) sepK
  have nwL : ¬ Reaches H w l := fun p => common_blocks (toK (reaches_mono subHJ p) hlo) wd sepK
  have nvL : ¬ Reaches H v l := fun p => common_blocks (toK (reaches_mono subHJ p) hlo) vd sepK
  let src : Fin 3 → Fin n := ![u,w,v]
  have uw : u ≠ w := fun e => nuR (e ▸ hwR)
  have uv : u ≠ v := fun e => nuD (e ▸ hvD)
  have wv : w ≠ v := fun e => nwO (e ▸ hvO)
  have srcInj : Function.Injective src := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [src,ne_comm]
  have sd : ∀ k, src k ≠ d := by
    intro k
    fin_cases k
    · exact fun e => nuD (e ▸ Relation.ReflTransGen.refl)
    · exact fun e => hrd (reaches_sink hsinkD (e ▸ hwR)).symm
    · exact fun e => hod (reaches_sink hsinkD (e ▸ hvO)).symm
  have so : ∀ k, src k ≠ o := by
    intro k
    fin_cases k
    · exact fun e => hlo (reaches_sink hsinkO (e ▸ huL)).symm
    · exact fun e => hro (reaches_sink hsinkO (e ▸ hwR)).symm
    · exact fun e => hod (reaches_sink hsinkO (e ▸ hvD))
  have sl : ∀ k, Reaches H (src k) l ↔ k = 0 := by
    intro k
    fin_cases k <;> simp [src,huL,nwL,nvL]
  have sr : ∀ k, Reaches H (src k) r ↔ k = 1 := by
    intro k
    fin_cases k <;> simp [src,nuR,hwR,nvR]
  have sD : ∀ k, Reaches H (src k) d ↔ k ≠ 0 := by
    intro k
    fin_cases k <;> simp [src,nuD,hwD,hvD]
  have sO : ∀ k, Reaches H (src k) o ↔ k ≠ 1 := by
    intro k
    fin_cases k <;> simp [src,huO,nwO,hvO]
  obtain ⟨c,x,cl,cn,cs,ml,mr,pl,pr,mp,dl,dr⟩ :=
    bridge_countermodel hG subHG l r d o src srcInj hsinkD hsinkO sd so hld hlo hrd hro hod sl sr sD sO
  have hv' : ValidAll G
      (⟨{ρ 2, ρ 3}, [(ρ 2, {ρ 0, ρ 3}), (ρ 3, {ρ 0}), (ρ 1, {ρ 2, ρ 3})]⟩ :
        Term (Fin n)) (ρ 0) (ρ 1) := by
    simpa only [F,Term.map,image_insert,image_singleton,List.map] using hv
  have hc := single_cell_of_valid ρ hv' c cl cn cs x
  have es : ({ρ 2,ρ 3} : Finset (Fin n)) = {d,o} := by
    rcases sums with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact insert_comm (ρ 2) (ρ 3) (∅ : Finset (Fin n))
  have rot (a : Fin n) : ({ρ 2,ρ 3,a} : Finset (Fin n)) = insert a {d,o} := by
    rw [← es]
    ext i
    simp [or_left_comm,or_comm,or_assoc]
  have rot' (a : Fin n) : (insert a {d,o} : Finset (Fin n)) = {d,o,a} := by
    ext i
    simp [or_left_comm,or_comm,or_assoc]
  rw [(rot (ρ 0)).trans (rot' _),show ({ρ 1,ρ 2,ρ 3} : Finset (Fin n)) = {d,o,ρ 1} from
    (congrArg (insert (ρ 1)) es).trans (rot' _),es,mp] at hc
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [ml,mr,pl] at hc
    linarith only [hc,dl,dr]
  · rw [mr,ml,pr] at hc
    linarith only [hc,dl,dr]

section CutSummed
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem reaches_some_under {G : Graph ι} {Z L : Finset ι}
    (sub : Z ⊆ L) {i j : ι} (p : Reaches G i j) (hj : j ∈ L) :
    ∃ k ∈ L, Reaches (under G Z) i k := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨_,hj,.refl⟩
  | @head a b e _ ih =>
    by_cases ha : a ∈ Z
    · exact ⟨a,sub ha,.refl⟩
    · obtain ⟨k,hk,h⟩ := ih
      exact ⟨k,hk,Relation.ReflTransGen.head (mem_sdiff.mpr ⟨e,ha⟩) h⟩

private theorem separator_of_partition {G : Graph ι} {t y : ι} {Z P Q : Finset ι}
    (e : {t} ∪ {y} ∪ Z = P ∪ Q) (ht : t ∈ P) (hy : y ∈ Q)
    (dis : ∀ w a b, a ∈ P → b ∈ Q → Reaches (under G Z) w a →
      Reaches (under G Z) w b → False) : DSep G {t} {y} Z := by
  let A := ancestors G ({t} ∪ {y} ∪ Z)
  let K := under G Z
  let L (P : Finset ι) (w : ι) := ∃ a ∈ P, Reaches K w a
  have group {w} (hw : w ∈ A) : L P w ∨ L Q w := by
    obtain ⟨j,hj,p⟩ := iterate_parents_reaches G _ _ hw
    obtain ⟨i,hi,q⟩ := reaches_some_under (by exact subset_union_right) p hj
    rw [e] at hi
    exact (mem_union.mp hi).imp (fun h => ⟨i,h,q⟩) (fun h => ⟨i,h,q⟩)
  have excl {w} (hp : L P w) (hq : L Q w) : False := by
    obtain ⟨a,ha,p⟩ := hp
    obtain ⟨b,hb,q⟩ := hq
    exact dis w a b ha hb p q
  have pushBack {R : Finset ι} {i j} (hi : i ∉ Z) (h : i ∈ G j) (hj : L R j) : L R i := by
    obtain ⟨a,ha,p⟩ := hj
    exact ⟨a,ha,Relation.ReflTransGen.head (mem_sdiff.mpr ⟨h,hi⟩) p⟩
  have prop {i j} (hi : i ∉ Z) (hj : j ∉ Z) (hp : L P i) (m : moralAdj G A i j) : L P j := by
    rcases m with ⟨_,hjA,h | h | ⟨c,hc,e₁,e₂⟩⟩
    · exact pushBack hj h hp
    · exact (group hjA).resolve_right (fun hq => excl hp (pushBack hi h hq))
    · rcases group hc with h | h
      · exact pushBack hj e₂ h
      · exact (excl hp (pushBack hi e₁ h)).elim
  have walk (S : Finset ι) (R : ι → Prop) (start : ∀ i ∈ S, i ∉ Z ∧ R i)
      (step : ∀ {i j}, i ∉ Z → j ∉ Z → R i → moralAdj G A i j → R j) :
      ∀ k i, i ∈ (addNeighbours G A Z)^[k] S → i ∉ Z ∧ R i := by
    intro k
    induction k with
    | zero => exact start
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi
      rcases mem_union.mp hi with hi|hi
      · exact ih i hi
      · obtain ⟨_,hn,j,hj,he⟩ := mem_filter.mp hi
        obtain ⟨hj',rj⟩ := ih j hj
        exact ⟨hn,step hj' hn rj he⟩
  have ly : ¬ L P y := fun p => excl p ⟨y,hy,.refl⟩
  constructor
  · simp only [DSepDir,disjoint_left]
    intro i hi hj
    have ei := mem_singleton.mp (mem_sdiff.mp hj).1
    subst i
    exact ly (walk _ _ (fun j hj => by
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      have ej := mem_singleton.mp hj
      subst j
      exact ⟨hn,t,ht,.refl⟩) prop _ _ hi).2
  · simp only [DSepDir,disjoint_left]
    intro i hi hj
    have ei := mem_singleton.mp (mem_sdiff.mp hj).1
    subst i
    rw [union_comm ({y} : Finset ι) {t}] at hi
    exact (walk _ (fun j => ¬ L P j) (fun j hj => by
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      have ej := mem_singleton.mp hj
      subst j
      exact ⟨hn,ly⟩)
      (fun hi hj hn e hp => hn (prop hj hi hp (moral_symm e))) _ _ hi).2 ⟨t,ht,.refl⟩

private theorem reaches_bar_of_sink {G : Graph ι} {Z : Finset ι}
    {i j : ι} (p : Reaches (under G Z) i j) (hj : j ∉ Z) : Reaches (bar G Z) i j := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a b edge tail ih =>
    have hb : b ∉ Z := fun h => hj (reaches_sink (sink_of_under G Z h) tail ▸ h)
    exact Relation.ReflTransGen.head (by simpa [bar,hb] using (mem_sdiff.mp edge).1) ih

end CutSummed

set_option maxHeartbeats 2000000 in
private theorem conditional_of_causal_valid {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (ρ : Fin 4 → Fin n) (hρ : Function.Injective ρ)
    (hv : ValidAll G (F.map ρ) (ρ 0) (ρ 1))
    (hty : ρ 0 ∈ ancestors G {ρ 1}) : DSep G {ρ 0} {ρ 1} {ρ 2,ρ 3} := by
  let t := ρ 0
  let y := ρ 1
  let a := ρ 2
  let b := ρ 3
  let Z : Finset (Fin n) := {a,b}
  let H := under G Z
  have subH : H.Sub G := under_sub_local _ _
  have hH := acyclic_sub hG subH
  have hvH : ValidAll H (F.map ρ) t y := fun card => Valid.anti subH (hv card)
  have ⟨hunder,hbypass,_⟩ := necessary_partial n G hG ρ hρ hv
  have yt : y ∉ Z := by simp [Z,show y ≠ a from hρ.ne (by decide),show y ≠ b from hρ.ne (by decide)]
  have noTY : ¬ Reaches H t y := fun p => hbypass (reaches_ancestor (reaches_bar_of_sink p yt))
  let link (p q : Fin n) := ∃ w, Reaches H w p ∧ Reaches H w q
  have noLink : ¬ link t y := by
    rintro ⟨w,p,q⟩
    have sub : (under H {t}).Sub (under G {t}) :=
      fun i _ e => mem_sdiff.mpr ⟨subH i (mem_sdiff.mp e).1,(mem_sdiff.mp e).2⟩
    exact common_blocks (reaches_mono sub (reaches_under_self hH p))
      (reaches_mono sub (reaches_under_single q noTY)) (hunder hty)
  have toIso {s p q : Fin n} (hs : s ∈ Z) (hq : q ≠ s) (path : Reaches H p q) :
      Reaches (isolate H s) p q :=
    reaches_isolate path (fun e => hq (reaches_sink (sink_of_under G Z hs) e).symm)
  let sumRoles (d o : Fin n) := (d = a ∧ o = b) ∨ (d = b ∧ o = a)
  have roleNe {d o} (pick : sumRoles d o) :
      t ≠ d ∧ y ≠ d ∧ d ≠ o ∧ t ≠ o ∧ y ≠ o ∧ d ∈ Z ∧ o ∈ Z := by
    rcases pick with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      exact ⟨hρ.ne (by decide),hρ.ne (by decide),hρ.ne (by decide),
        hρ.ne (by decide),hρ.ne (by decide),by simp [Z],by simp [Z]⟩
  have anyCut {d o} (pick : sumRoles d o) : ¬ (link t d ∧ link y d) := by
    obtain ⟨htd,hyd,hdo,hto,hyo,hd,ho⟩ := roleNe pick
    rintro ⟨⟨u,ut,ud⟩,⟨v,vy,vd⟩⟩
    rcases one_role_cut_of_valid hH ρ hρ hvH noTY d o pick with e | e
    · exact common_blocks (toIso ho hto ut) (toIso ho hdo ud) e
    · exact common_blocks (toIso ho hyo vy) (toIso ho hdo vd) e
  have pair (d o : Fin n) (pick : sumRoles d o) (td : link t d) (yo : link y o) :
      DSep G {t} {y} Z := by
    have swap : sumRoles o d := by
      rcases pick with ⟨hd,ho⟩ | ⟨hd,ho⟩
      · exact Or.inr ⟨ho,hd⟩
      · exact Or.inl ⟨ho,hd⟩
    obtain ⟨htd,hyd,hdo,hto,hyo,hd,ho⟩ := roleNe pick
    have noYd : ¬ link y d := fun e => anyCut pick ⟨td,e⟩
    have noTo : ¬ link t o := fun e => anyCut swap ⟨e,yo⟩
    have noDO : ¬ link d o := by
      rintro ⟨v,vd,vo⟩
      obtain ⟨w,wy,wo⟩ := yo
      obtain ⟨u,ut,ud⟩ := td
      apply no_bridge_of_valid hH ρ hρ hvH noTY t y o d (Or.inl ⟨rfl,rfl⟩) swap
      exact ⟨marginal_dsep_of_no_common (fun w p q => noYd ⟨w,p,q⟩),
        ⟨w,toIso hd hyd wy,toIso hd hdo.symm wo⟩,
        ⟨u,toIso hd htd ut,ud⟩,⟨v,toIso hd hdo.symm vo,vd⟩⟩
    apply separator_of_partition (t := t) (y := y) (Z := Z) (P := {t,d}) (Q := {y,o})
    · rcases pick with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> ext i <;> simp [Z,or_comm,or_left_comm,or_assoc]
    · simp
    · simp
    · simp only [mem_insert,mem_singleton]
      rintro w p q (rfl | rfl) (rfl | rfl) wp wq
      · exact noLink ⟨w,wp,wq⟩
      · exact noTo ⟨w,wp,wq⟩
      · exact noYd ⟨w,wq,wp⟩
      · exact noDO ⟨w,wp,wq⟩
  by_cases ht : link t a ∨ link t b
  · by_cases hy : link y a ∨ link y b
    · rcases ht with ht | ht <;> rcases hy with hy | hy
      · exact (anyCut (d := a) (o := b) (Or.inl ⟨rfl,rfl⟩) ⟨ht,hy⟩).elim
      · exact pair a b (Or.inl ⟨rfl,rfl⟩) ht hy
      · exact pair b a (Or.inr ⟨rfl,rfl⟩) ht hy
      · exact (anyCut (d := b) (o := a) (Or.inr ⟨rfl,rfl⟩) ⟨ht,hy⟩).elim
    · apply separator_of_partition (t := t) (y := y) (Z := Z) (P := {t,a,b}) (Q := {y})
      · ext i
        simp [Z,or_comm,or_left_comm,or_assoc]
      · simp
      · simp
      · simp only [mem_insert,mem_singleton]
        rintro w p q (rfl | rfl | rfl) rfl wp wq
        · exact noLink ⟨w,wp,wq⟩
        · exact hy (Or.inl ⟨w,wq,wp⟩)
        · exact hy (Or.inr ⟨w,wq,wp⟩)
  · apply separator_of_partition (t := t) (y := y) (Z := Z) (P := {t}) (Q := {y,a,b})
    · ext i
      simp [Z,or_comm,or_left_comm,or_assoc]
    · simp
    · simp
    · simp only [mem_insert,mem_singleton]
      rintro w p q rfl (rfl | rfl | rfl) wp wq
      · exact noLink ⟨w,wp,wq⟩
      · exact ht (Or.inl ⟨w,wp,wq⟩)
      · exact ht (Or.inr ⟨w,wp,wq⟩)

theorem necessary : Necessary F C := by
  intro n G hG r hr hv
  by_cases h : r 0 ∈ ancestors G {r 1}
  · have sep := (necessary_partial n G hG r hr hv).1 h
    have sep' := conditional_of_causal_valid hG r hr hv h
    simp [C,Crit.Holds,Mut.graph,h,sep,sep']
  · have nty : ¬ Reaches G (r 0) (r 1) := fun p => h (reaches_ancestor p)
    rcases necessary_null_reduction n G hG r hr hv h with hc | hb | hb | hb | hb
    · exact hc
    · exact (no_bridge_of_valid hG r hr hv nty _ _ _ _
        (Or.inl ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) hb).elim
    · exact (no_bridge_of_valid hG r hr hv nty _ _ _ _
        (Or.inl ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) hb).elim
    · exact (no_bridge_of_valid hG r hr hv nty _ _ _ _
        (Or.inr ⟨rfl,rfl⟩) (Or.inl ⟨rfl,rfl⟩) hb).elim
    · exact (no_bridge_of_valid hG r hr hv nty _ _ _ _
        (Or.inr ⟨rfl,rfl⟩) (Or.inr ⟨rfl,rfl⟩) hb).elim

end IdTheory.Discovered.Shape05

example : IdTheory.Necessary IdTheory.Discovered.Shape05.F IdTheory.Discovered.Shape05.C :=
  IdTheory.Discovered.Shape05.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape05.F IdTheory.Discovered.Shape05.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape05.necessary

#print axioms IdTheory.Discovered.Shape05.necessary
