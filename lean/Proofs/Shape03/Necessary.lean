import IdTheory
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.FunProp
import Mathlib.Algebra.Polynomial.Roots

namespace IdTheory.Discovered.Shape03

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b) P(b | t) P(y | a, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {3}), (3, {0}), (1, {0, 2})] }

/-- The criterion: ((({Y} ⊥ {A} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({A} ⊥ {T} | {B} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {T} | {A} in G[under T]) ∧ ({A} ⊥ {T} | {} in G[bar T]) ∧ ({B} ⊥ {T} | {} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2]) (.and (.dsep ⟨[0], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [3] [0] []))))))
private theorem holds_iff {n : ℕ} (G : Graph (Fin n)) (r : Fin 4 → Fin n) :
    C.Holds G r ↔
      (DSep G {r 1} {r 2} {r 0} ∧ DSep (under G {r 0}) {r 1} {r 0} ∅) ∨
      (DSep G {r 2} {r 0} {r 3} ∧ DSep (under G {r 0}) {r 1} {r 0} ∅) ∨
      (DSep (under G {r 0}) {r 1} {r 0} {r 2} ∧
        DSep (bar G {r 0}) {r 2} {r 0} ∅ ∧ DSep G {r 2} {r 3} ∅) ∨
      (DSep (under G {r 0}) {r 1} {r 0} {r 2} ∧
        DSep (bar G {r 0}) {r 2} {r 0} ∅ ∧ DSep G {r 3} {r 0} ∅) := by
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]

private theorem continuous_table_joint {n : ℕ} {V : Fin n → Type*}
    (q : ℝ → ∀ i, (∀ j, V j) → V i → ℝ)
    (hq : ∀ i x v, Continuous (fun e => q e i x v))
    (S : Finset (Fin n)) (x : ∀ j, V j) :
    Continuous (fun e => ∏ i ∈ S, q e i x (x i)) := by
  induction S using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hq i x (x i)).mul ih

private theorem continuous_table_marg {n : ℕ} {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (f : ℝ → (∀ j, V j) → ℝ) (hf : ∀ x, Continuous (fun e => f e x))
    (S : Finset (Fin n)) (z : ∀ i, V i) :
    Continuous (fun e => marg (f e) S z) := by
  unfold marg
  suffices key : ∀ U : Finset (∀ j, V j), Continuous (fun e => ∑ x ∈ U, f e x) by
    exact key _
  intro U
  induction U using Finset.induction_on with
  | empty => simpa using (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  | @insert x U hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x).add ih

private abbrev DirectedPath {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun u v => u ∈ G v) i j

private theorem ancestor_has_path {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ ancestors G S) :
    ∃ j ∈ S, DirectedPath G i j := by
  have aux (k : ℕ) : ∀ u ∈ (addParents G)^[k] S, ∃ j ∈ S, DirectedPath G u j := by
    induction k with
    | zero =>
      intro u hu
      exact ⟨u, hu, .refl⟩
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply'] at hu
      simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hu
      rcases hu with hu | ⟨v, hv, huv⟩
      · exact ih u hu
      · obtain ⟨j, hj, hvj⟩ := ih v hv
        exact ⟨j, hj, hvj.head huv⟩
  exact aux _ i hi

private theorem sep_of_no_common_ancestor {n : ℕ} (G : Graph (Fin n)) (x y : Fin n)
    (h : ∀ v, DirectedPath G v x → DirectedPath G v y → False) :
    DSep G {x} {y} ∅ := by
  suffices key : ∀ u v : Fin n, (∀ w, DirectedPath G w u → DirectedPath G w v → False) →
      DSepDir G {u} {v} ∅ from
    ⟨key x y h, key y x fun w hwy hwx => h w hwx hwy⟩
  intro u v hdis
  let A := ancestors G ({u} ∪ {v} ∪ ∅)
  have fromA : ∀ w ∈ A, DirectedPath G w u ∨ DirectedPath G w v := by
    intro w hw
    obtain ⟨j, hj, hpath⟩ := ancestor_has_path G _ w hw
    simp only [union_empty, mem_union, mem_singleton] at hj
    rcases hj with rfl | rfl
    · exact Or.inl hpath
    · exact Or.inr hpath
  have step : ∀ i j, moralAdj G A i j → DirectedPath G i u → DirectedPath G j u := by
    intro i j hadj hi
    obtain ⟨_, hj, hij | hji | ⟨c, hc, hic, hjc⟩⟩ := hadj
    · exact hi.head hij
    · rcases fromA j hj with hs | hs
      · exact hs
      · exact (hdis i hi (hs.head hji)).elim
    · rcases fromA c hc with hs | hs
      · exact hs.head hjc
      · exact (hdis i hi (hs.head hic)).elim
  have reached (k : ℕ) : ∀ i ∈ (addNeighbours G A ∅)^[k] ({u} : Finset (Fin n)),
      DirectedPath G i u := by
    induction k with
    | zero =>
      intro i hi
      rw [Function.iterate_zero_apply, mem_singleton] at hi
      subst i
      exact .refl
    | succ k ih =>
      intro j hj
      rw [Function.iterate_succ_apply'] at hj
      simp only [addNeighbours, mem_union, mem_filter, mem_univ,
        Finset.notMem_empty, not_false_eq_true, true_and] at hj
      rcases hj with hj | ⟨i, hi, hij⟩
      · exact ih j hj
      · exact step i j hij (ih i hi)
  unfold DSepDir
  simp only [sdiff_empty, disjoint_left, mem_singleton]
  intro w hw hwv
  subst w
  exact hdis v (reached _ v hw) .refl

open Filter Topology in
private theorem invalid_of_observational_composition_support {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hr : Function.Injective r) {m : ℕ} (hm : 0 < m)
    (q : Fin n → (Fin n → Fin m) → Fin m → ℝ)
    (qlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → q i x = q i x')
    (qnonneg : ∀ i x v, 0 ≤ q i x v) (qnorm : ∀ i x, ∑ v, q i x v = 1)
    (o z : Fin n → Fin m) (ht : o (r 0) = z (r 0))
    (ho : 0 < ∏ i, q i o (o i))
    (hz : 0 < ∏ i ∈ univ.erase (r 0), q i z (z i))
    (hcovers : ∀ w : Fin n → Fin m,
      (∃ x, 0 < ∏ i, q i x (x i) ∧ x (r 2) = w (r 2) ∧ x (r 0) = z (r 0)) ∨
      (∀ x, x (r 3) = w (r 3) → x (r 0) = z (r 0) → ∏ i, q i x (x i) = 0) ∨
      ((∃ x, 0 < ∏ i, q i x (x i) ∧ x (r 3) = w (r 3)) ∧
        (∀ x, x (r 2) = w (r 2) → x (r 3) = w (r 3) → ∏ i, q i x (x i) = 0)))
    (hsupp : ∀ x, (∏ i, q i x (x i)) ≠ 0 → x (r 0) = z (r 0) → x (r 1) ≠ z (r 1)) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  intro hv
  let Q (e : ℝ) (i : Fin n) (x : Fin n → Fin m) (v : Fin m) :=
    (1 - e) * q i x v + e / (m : ℝ)
  have hQ (i : Fin n) (x : Fin n → Fin m) (v : Fin m) :
      Continuous (fun e => Q e i x v) := by unfold Q; fun_prop
  let obs (e : ℝ) (x : Fin n → Fin m) := ∏ i, Q e i x (x i)
  let intv (e : ℝ) (x : Fin n → Fin m) :=
    if x (r 0) = z (r 0) then ∏ i ∈ univ.erase (r 0), Q e i x (x i) else 0
  have hobs x : Continuous (fun e => obs e x) := continuous_table_joint Q hQ univ x
  have hint x : Continuous (fun e => intv e x) := by
    by_cases hx : x (r 0) = z (r 0)
    · simpa [intv, hx] using continuous_table_joint Q hQ (univ.erase (r 0)) x
    · simp [intv, hx, continuous_const]
  have hn x : 0 ≤ obs 0 x := by
    exact prod_nonneg fun i _ => by simpa [Q] using qnonneg i x (x i)
  have hpos : 0 < obs 0 o := by simpa [obs, Q] using ho
  have mz (S : Finset (Fin n)) (w : Fin n → Fin m)
      (h : ∀ x, (∀ i ∈ S, x i = w i) → obs 0 x ≠ 0 → False) :
      marg (obs 0) S w = 0 := by
    unfold marg
    apply Finset.sum_eq_zero
    intro x hx
    by_contra hne
    simp only [mem_filter, mem_univ, true_and] at hx
    exact h x hx hne
  have mp (S : Finset (Fin n)) (w : Fin n → Fin m)
      (hwa : ∀ i ∈ S, o i = w i) : 0 < marg (obs 0) S w := by
    rw [← marg_congr (obs 0) S hwa]
    exact marg_pos hn _ hpos
  let L : Filter ℝ := 𝓝[Set.Ioo (0 : ℝ) 1] 0
  have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩)
  have hL : L ≤ 𝓝 (0 : ℝ) := nhdsWithin_le_nhds
  have hmem : ∀ᶠ e in L, e ∈ Set.Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  have lc (S D : Finset (Fin n)) (w : Fin n → Fin m)
      (h0 : marg (obs 0) (S ∪ D) w = 0) (hd : marg (obs 0) D w ≠ 0) :
      Tendsto (fun e => cond (obs e) S D w) L (𝓝 0) := by
    have k₁ := ((continuous_table_marg obs hobs (S ∪ D) w).continuousAt.tendsto).mono_left hL
    have k₂ := ((continuous_table_marg obs hobs D w).continuousAt.tendsto).mono_left hL
    simpa [cond, h0, Pi.div_def] using k₁.div k₂ hd
  have posQ {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) i x v :
      0 < Q e i x v :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr he.2.le) (qnonneg i x v))
      (div_pos he.1 (by exact_mod_cast hm))
  have hbnd {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1)
      (S D : Finset (Fin n)) (w : Fin n → Fin m) :
      0 ≤ cond (obs e) S D w ∧ cond (obs e) S D w ≤ 1 := by
    have hpp x : 0 < obs e x := prod_pos fun i _ => posQ he i x (x i)
    have hden := marg_pos (fun x => (hpp x).le) D (z := w) (hpp w)
    refine ⟨div_nonneg (marg_pos (fun x => (hpp x).le) (S ∪ D) (hpp w)).le hden.le,
      (div_le_one hden).mpr ?_⟩
    unfold marg
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact fun i hi => hx i (mem_union_right _ hi)
    · exact fun x _ _ => (hpp x).le
  let W := off ({r 2, r 3} : Finset (Fin n)) z
  let k (e : ℝ) (w : Fin n → Fin m) :=
    cond (obs e) {r 2} {r 3} w * cond (obs e) {r 3} {r 0} w *
      cond (obs e) {r 1} {r 0, r 2} w
  have kt (w : Fin n → Fin m) (hw : w ∈ W) :
      Tendsto (fun e => k e w) L (𝓝 0) := by
    simp only [W, off, mem_filter, mem_univ, true_and] at hw
    have hwt : o (r 0) = w (r 0) := ht.trans
      (hw _ (by simp [hr.ne (by decide : (0 : Fin 4) ≠ 2),
        hr.ne (by decide : (0 : Fin 4) ≠ 3)])).symm
    have hwy : w (r 1) = z (r 1) := hw _ (by simp [hr.ne (by decide : (1 : Fin 4) ≠ 2),
      hr.ne (by decide : (1 : Fin 4) ≠ 3)])
    have bound {e : ℝ} (he : e ∈ Set.Ioo (0 : ℝ) 1) :
        let a := cond (obs e) {r 2} {r 3} w
        let b := cond (obs e) {r 3} {r 0} w
        let c := cond (obs e) {r 1} {r 0, r 2} w
        0 ≤ k e w ∧ k e w ≤ a ∧ k e w ≤ b ∧ k e w ≤ c := by
      dsimp only [k]
      obtain ⟨ha, ha'⟩ := hbnd he {r 2} {r 3} w
      obtain ⟨hb, hb'⟩ := hbnd he {r 3} {r 0} w
      obtain ⟨hc, hc'⟩ := hbnd he {r 1} {r 0, r 2} w
      have h₁ := mul_le_of_le_one_right (mul_nonneg ha hb) hc'
      exact ⟨mul_nonneg (mul_nonneg ha hb) hc,
        h₁.trans (mul_le_of_le_one_right ha hb'),
        h₁.trans (mul_le_of_le_one_left hb ha'),
        mul_le_of_le_one_left hc ((mul_le_of_le_one_right ha hb').trans ha')⟩
    have klo : ∀ᶠ e in L, (0 : ℝ) ≤ k e w := hmem.mono fun _ he => (bound he).1
    rcases hcovers w with ⟨x, hxpos, hxa, hxt⟩ | hmiss | ⟨⟨x, hxpos, hxb⟩, hmiss⟩
    · have hxe : ∀ i ∈ ({r 0, r 2} : Finset (Fin n)), x i = w i := by
        simpa using ⟨hxt.trans (ht.symm.trans hwt), hxa⟩
      have hp : 0 < obs 0 x := by simpa [obs, Q] using hxpos
      have den : 0 < marg (obs 0) {r 0, r 2} w := by
        rw [← marg_congr (obs 0) _ hxe]
        exact marg_pos hn _ hp
      have zero := mz ({r 1} ∪ {r 0, r 2}) w fun u hu hnu =>
        hsupp u (by simpa [obs, Q] using hnu)
          ((hu _ (by simp)).trans (hwt.symm.trans ht)) ((hu _ (by simp)).trans hwy)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (lc {r 1} {r 0, r 2} w zero den.ne') klo (hmem.mono fun _ he => (bound he).2.2.2)
    · have den := mp ({r 0} : Finset (Fin n)) w (by simpa using hwt)
      have zero := mz ({r 3} ∪ {r 0}) w fun x hx hn => by
        apply hn
        have hxt := (hx (r 0) (by simp)).trans (hwt.symm.trans ht)
        simpa [obs, Q] using hmiss x (hx (r 3) (by simp)) hxt
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (lc {r 3} {r 0} w zero den.ne') klo (hmem.mono fun _ he => (bound he).2.2.1)
    · have hp : 0 < obs 0 x := by simpa [obs, Q] using hxpos
      have den : 0 < marg (obs 0) {r 3} w := by
        rw [← marg_congr (obs 0) _ (show ∀ i ∈ {r 3}, x i = w i by simpa using hxb)]
        exact marg_pos hn _ hp
      have zero := mz ({r 2} ∪ {r 3}) w fun u hu hnu =>
        hnu (by simpa [obs, Q] using hmiss u (hu _ (by simp)) (hu _ (by simp)))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (lc {r 2} {r 3} w zero den.ne') klo (hmem.mono fun _ he => (bound he).2.1)
  have hf : Tendsto (fun e => (F.map r).eval (obs e) z) L (𝓝 0) := by
    have htend (U : Finset (Fin n → Fin m))
        (hU : ∀ w ∈ U, Tendsto (fun e => k e w) L (𝓝 0)) :
        Tendsto (fun e => ∑ w ∈ U, k e w) L (𝓝 0) := by
      induction U using Finset.induction_on with
      | empty => simp
      | @insert w S hw ih =>
        simp only [sum_insert hw]
        have h₁ := hU w (mem_insert_self _ _)
        have h₂ := ih (fun v hv => hU v (mem_insert_of_mem hv))
        simpa only [zero_add] using h₁.add h₂
    simpa [Term.eval, F, Term.map, W, off, k, mul_assoc] using htend W kt
  have hi : Tendsto (fun e => marg (intv e) {r 1} z) L (𝓝 (marg (intv 0) {r 1} z)) :=
    ((continuous_table_marg intv hint {r 1} z).continuousAt.tendsto).mono_left hL
  have hex : (fun e => (F.map r).eval (obs e) z) =ᶠ[L] (fun e => marg (intv e) {r 1} z) := by
    filter_upwards [hmem] with e he
    let M : Model G (fun _ => Fin m) := {
      cpt := Q e
      local_ i x x' h := by
        funext v
        simp only [Q, qlocal i x x' h]
      pos := posQ he
      norm i x := by
        simp only [Q, Finset.sum_add_distrib, ← Finset.mul_sum, qnorm, mul_one,
          sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring }
    have heq := hv (fun _ => m) M z
    have ht : intv e = M.doJoint {r 0} z := by
      funext x
      simp only [intv, Model.doJoint, mem_singleton, forall_eq, sdiff_singleton_eq_erase]
      rfl
    rw [ht]
    exact heq
  have hip : 0 < marg (intv 0) {r 1} z := by
    apply marg_pos
    · intro x
      by_cases hx : x (r 0) = z (r 0)
      · simpa [intv, hx, Q] using prod_nonneg (s := univ.erase (r 0)) (fun i _ => qnonneg i x (x i))
      · simp [intv, hx]
    · simpa [intv, Q] using hz
  exact hip.ne' (tendsto_nhds_unique hi (hf.congr' hex))

private theorem invalid_of_observational_support {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hr : Function.Injective r) {m : ℕ} (hm : 0 < m)
    (q : Fin n → (Fin n → Fin m) → Fin m → ℝ)
    (qlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → q i x = q i x')
    (qnonneg : ∀ i x v, 0 ≤ q i x v) (qnorm : ∀ i x, ∑ v, q i x v = 1)
    (o z : Fin n → Fin m) (ht : o (r 0) = z (r 0))
    (ho : 0 < ∏ i, q i o (o i))
    (hz : 0 < ∏ i ∈ univ.erase (r 0), q i z (z i))
    (hcovers : ∀ w : Fin n → Fin m,
      (∀ x, x (r 2) = w (r 2) → ∏ i, q i x (x i) = 0) ∨
      (∃ x, 0 < ∏ i, q i x (x i) ∧ x (r 2) = w (r 2) ∧ x (r 0) = z (r 0)))
    (hsupp : ∀ x, (∏ i, q i x (x i)) ≠ 0 → x (r 0) = z (r 0) → x (r 1) ≠ z (r 1)) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  refine invalid_of_observational_composition_support hr hm q qlocal qnonneg qnorm
    o z ht ho hz (fun w => ?_) hsupp
  rcases hcovers w with h | h
  · by_cases hb : ∃ x, 0 < ∏ i, q i x (x i) ∧ x (r 3) = w (r 3)
    · exact Or.inr (Or.inr ⟨hb, fun x hx _ => h x hx⟩)
    · right
      left
      intro x hx _
      exact le_antisymm (le_of_not_gt fun hp => hb ⟨x, hp, hx⟩)
        (prod_nonneg fun i _ => qnonneg i x (x i))
  · exact Or.inl h

private theorem invalid_of_three_assignments {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hG : Acyclic G) (hr : Function.Injective r)
    (root : Fin n) (o p z : Fin n → Fin 3)
    (ht : o (r 0) = z (r 0)) (hy : o (r 1) ≠ z (r 1))
    (hab : p (r 2) = o (r 2) ∨ p (r 3) ≠ o (r 3)) (hoy : p (r 0) = z (r 0) → p (r 1) = o (r 1))
    (hroot : z root = o root ∨ z root = p root)
    (hop : ∀ i, i ≠ root → (∀ j ∈ G i, p j = o j) → p i = o i)
    (hoz : ∀ i, i ≠ root → i ≠ r 0 → (∀ j ∈ G i, z j = o j) → z i = o i)
    (hpz : ∀ i, i ≠ root → i ≠ r 0 → (∀ j ∈ G i, z j = p j) → z i = p i) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  obtain ⟨rank, hrank⟩ := hG
  let agrees (i : Fin n) (x s : Fin n → Fin 3) := ∀ j ∈ G i, x j = s j
  let target (i : Fin n) (x : Fin n → Fin 3) :=
    if i ≠ r 0 ∧ agrees i x z then z i else if agrees i x p then p i else o i
  let q (i : Fin n) (x : Fin n → Fin 3) (v : Fin 3) : ℝ :=
    if i = root then ((if v = o i then 1 else 0) + (if v = p i then 1 else 0)) / 2
    else if v = target i x then 1 else 0
  have localq i x x' (h : ∀ j ∈ G i, x j = x' j) : q i x = q i x' := by
    have eq s : agrees i x s ↔ agrees i x' s := forall₂_congr (fun j hj => by rw [h j hj])
    funext v
    simp only [q, target, eq]
  have nonneg i x v : 0 ≤ q i x v := by
    unfold q
    split_ifs <;> norm_num
  have norm i x : ∑ v, q i x v = 1 := by
    by_cases h : i = root
    · simp [q, h, ← Finset.sum_div, Finset.sum_add_distrib]
    · simp [q, h]
  have to_o i (hi : i ≠ root) : target i o = o i := by
    unfold target
    split_ifs with hz hp
    · exact hoz i hi hz.1 (fun j hj => (hz.2 j hj).symm)
    · exact hop i hi (fun j hj => (hp j hj).symm)
    · rfl
  have to_p i (hi : i ≠ root) : target i p = p i := by
    unfold target
    split_ifs with hz hp
    · exact hpz i hi hz.1 (fun j hj => (hz.2 j hj).symm)
    · rfl
    · exact (hp fun _ _ => rfl).elim
  have to_z i (hi : i ≠ r 0) : target i z = z i := by
    simp [target, hi, agrees]
  have oq i : 0 < q i o (o i) := by
    by_cases hi : i = root
    · simp only [q, hi, ite_true]
      split_ifs <;> norm_num
    · simp [q, hi, to_o i hi]
  have zq i (hit : i ≠ r 0) : 0 < q i z (z i) := by
    by_cases hi : i = root
    · subst i
      rcases hroot with h | h
      · simp only [q, ite_true, h]
        split_ifs <;> norm_num
      · simp only [q, ite_true, h]
        split_ifs <;> norm_num
    · simp [q, hi, to_z i hit]
  have support (x : Fin n → Fin 3) (hx : (∏ i, q i x (x i)) ≠ 0) : x = o ∨ x = p := by
    have hxq i : q i x (x i) ≠ 0 := fun h => hx (prod_eq_zero (mem_univ i) h)
    have hrootx : x root = o root ∨ x root = p root := by
      by_contra! h
      exact hxq root (by simp [q, h.1, h.2])
    have unique (s : Fin n → Fin 3) (hs : x root = s root)
        (htarget : ∀ i, i ≠ root → target i s = s i) : x = s := by
      have key (k : ℕ) : ∀ i, rank i = k → x i = s i := by
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro i hi
          by_cases hir : i = root
          · simpa [hir] using hs
          have hparents (j : Fin n) (hj : j ∈ G i) : x j = s j :=
            ih (rank j) (hi ▸ hrank i j hj) j rfl
          have hloc := congrFun (localq i x s hparents) (x i)
          by_contra hne
          exact hxq i (hloc.trans (by simp [q, hir, htarget i hir, hne]))
      exact funext fun i => key (rank i) i rfl
    exact hrootx.imp (fun h => unique o h to_o) (fun h => unique p h to_p)

  have pq i : 0 < q i p (p i) := by
    by_cases hi : i = root
    · simp only [q, hi, ite_true]
      split_ifs <;> norm_num
    · simp [q, hi, to_p i hi]
  have pop : 0 < ∏ i, q i p (p i) := prod_pos fun i _ => pq i
  have oop : 0 < ∏ i, q i o (o i) := prod_pos fun i _ => oq i
  refine invalid_of_observational_composition_support hr (by decide) q localq nonneg norm o z ht
    oop (prod_pos fun i hi => zq i (ne_of_mem_erase hi)) ?_ ?_
  · intro w
    by_cases h : o (r 2) = w (r 2)
    · exact Or.inl ⟨o, oop, h, ht⟩
    by_cases h' : p (r 2) = w (r 2) ∧ p (r 0) = z (r 0)
    · exact Or.inl ⟨p, pop, h'.1, h'.2⟩
    by_cases hb : o (r 3) = w (r 3)
    · refine Or.inr (Or.inr ⟨⟨o, oop, hb⟩, fun x hxa hxb => ?_⟩)
      by_contra hn
      rcases support x hn with rfl | rfl
      · exact h hxa
      · rcases hab with ha | hab
        · exact h (ha.symm.trans hxa)
        · exact hab (hxb.trans hb.symm)
    · by_cases hb' : p (r 3) = w (r 3) ∧ p (r 0) = z (r 0)
      · refine Or.inr (Or.inr ⟨⟨p, pop, hb'.1⟩, fun x hxa hxb => ?_⟩)
        by_contra hn
        rcases support x hn with rfl | rfl
        · exact hb hxb
        · exact h' ⟨hxa, hb'.2⟩
      · refine Or.inr (Or.inl (fun x hxb hxt => ?_))
        by_contra hn
        rcases support x hn with rfl | rfl
        · exact hb hxb
        · exact hb' ⟨hxb, hxt⟩
  · intro x hx hxt
    rcases support x hx with rfl | rfl
    · exact hy
    · rw [hoy hxt]
      exact hy

private theorem invalid_of_copy_tree {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hG : Acyclic G) (hr : Function.Injective r)
    (R : Finset (Fin n)) (root : Fin n) (parent : Fin n → Fin n)
    (ht : r 0 ∈ R) (hy : r 1 ∈ R) (hab : r 2 ∉ R ∨ r 3 ∈ R)
    (hp : ∀ i ∈ R, i ≠ root → parent i ∈ R ∧ parent i ∈ G i ∧ parent i ≠ r 0) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  let o : Fin n → Fin 3 := fun _ => 0
  let p : Fin n → Fin 3 := fun i => if i ∈ R then 1 else 0
  let z : Fin n → Fin 3 := fun i => if i = r 0 then 0 else p i
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  refine invalid_of_three_assignments hG hr root o p z
    (by simp [o, z]) (by simp [o, z, p, hyt, hy])
    (hab.imp (fun ha => by simp [p, ha, o]) (fun hb => by simp [p, hb, o]))
    (fun h => by simp [z, p, ht] at h) ?_ ?_ ?_ ?_
  · by_cases h : root = r 0 <;> simp [z, h, o]
  · intro i hi h
    by_cases him : i ∈ R
    · obtain ⟨hmem, hedge, _⟩ := hp i him hi
      exact (by simpa [p, o, hmem] using h (parent i) hedge)
    · simp [o, p, him]
  · intro i hi hit h
    by_cases him : i ∈ R
    · obtain ⟨hmem, hedge, hnot⟩ := hp i him hi
      exact (by simpa [p, o, z, hmem, hnot] using h (parent i) hedge)
    · simp [o, p, z, him, hit]
  · intro i _ hit _
    simp [z, hit]

private theorem valid_no_common_after_isolating_A {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hG : Acyclic G) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    ∀ root, DirectedPath (under (bar G {r 2}) {r 0, r 2}) root (r 1) →
      DirectedPath (under (bar G {r 2}) {r 0, r 2}) root (r 0) → False := by
  classical
  let H := under (bar G {r 2}) {r 0, r 2}
  have hparent {i j : Fin n} (h : j ∈ H i) :
      j ∈ G i ∧ j ≠ r 0 ∧ j ≠ r 2 ∧ i ≠ r 2 := by
    by_cases hi : i = r 2
    · simp [H, under, bar, hi] at h
    · simp [H, under, bar, hi] at h
      exact ⟨h.1, h.2.1, h.2.2, hi⟩
  intro root hy ht
  have hroot : root ≠ r 2 := by
    rcases hy.cases_head with e | ⟨j, hj, _⟩
    · rw [e]
      exact hr.ne (by decide)
    · exact (hparent hj).2.2.1
  let R := univ.filter (DirectedPath H root)
  have hR {i : Fin n} : i ∈ R ↔ DirectedPath H root i := by simp [R]
  have ha : r 2 ∉ R := by
    intro hi
    rcases (hR.mp hi).cases_tail with e | ⟨j, _, hj⟩
    · exact hroot e.symm
    · exact (hparent hj).2.2.2 rfl
  have hpred (i : Fin n) (hi : i ∈ R ∧ i ≠ root) :
      ∃ j, j ∈ R ∧ j ∈ G i ∧ j ≠ r 0 := by
    rcases (hR.mp hi.1).cases_tail with e | ⟨j, hj, hji⟩
    · exact (hi.2 e).elim
    · exact ⟨j, hR.mpr hj, (hparent hji).1, (hparent hji).2.1⟩
  let pred (i : Fin n) := if hi : i ∈ R ∧ i ≠ root then (hpred i hi).choose else root
  apply invalid_of_copy_tree hG hr R root pred (hR.mpr ht) (hR.mpr hy) (Or.inl ha) _ hv
  intro i hi hir
  simpa [pred, hi, hir] using (hpred i ⟨hi, hir⟩).choose_spec

private theorem path_sub {n : ℕ} {G H : Graph (Fin n)} (hs : G.Sub H) {i j : Fin n}
    (h : DirectedPath G i j) : DirectedPath H i j := by
  induction h with
  | refl => exact .refl
  | tail _ hij ih => exact ih.tail (hs _ hij)

private theorem path_rank {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i j, j ∈ G i → rank j < rank i) {i j : Fin n}
    (h : DirectedPath G i j) : rank i ≤ rank j := by
  induction h with
  | refl => exact le_rfl
  | tail _ hij ih => exact ih.trans (hRank _ _ hij).le

private theorem path_rank_strict {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i j, j ∈ G i → rank j < rank i) {i j : Fin n} (hne : i ≠ j)
    (h : DirectedPath G i j) : rank i < rank j := by
  rcases h.cases_tail with h | ⟨u, hu, huj⟩
  · exact (hne h.symm).elim
  · exact (path_rank hRank hu).trans_lt (hRank j u huj)

private theorem path_in_under_or_through {n : ℕ} (G : Graph (Fin n)) (t a : Fin n)
    {i j : Fin n} (h : DirectedPath (under G {t}) i j) :
    DirectedPath (under (bar G {a}) {t, a}) i j ∨
      (DirectedPath (under G {t}) i a ∧ DirectedPath (under G {t}) a j) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail u v huv hv ih =>
    rcases ih with ih | ⟨hia, hau⟩
    · by_cases hu : u = a
      · subst u
        exact Or.inr ⟨huv, .single hv⟩
      · by_cases he : v = a
        · subst v
          exact Or.inr ⟨huv.tail hv, .refl⟩
        · simp only [under, mem_sdiff, mem_singleton] at hv
          exact Or.inl (ih.tail (by simp [under, bar, he, hu, hv.1, hv.2]))
    · exact Or.inr ⟨hia, hau.tail hv⟩

private theorem path_from_bar {n : ℕ} {G : Graph (Fin n)} {t a : Fin n}
    (h : ¬ DSep (bar G {t}) {a} {t} ∅) : DirectedPath G t a := by
  apply Classical.byContradiction
  intro hpath
  apply h
  apply sep_of_no_common_ancestor
  intro root ha ht
  rcases ht.cases_tail with he | ⟨u, _, hut⟩
  · subst root
    apply hpath
    exact path_sub (fun v u hu => by
      by_cases hh : v = t
      · simp [bar, hh] at hu
      · simpa [bar, hh] using hu) ha
  · simp [bar] at hut

private theorem invalid_of_intersecting_paths {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hG : Acyclic G) (hr : Function.Injective r) (root : Fin n)
    (hrt : DirectedPath (under G {r 0}) root (r 0))
    (hra : DirectedPath (under G {r 0}) root (r 2))
    (hay : DirectedPath (under G {r 0}) (r 2) (r 1))
    (hta : DirectedPath G (r 0) (r 2)) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  obtain ⟨rank, hRank⟩ := hG
  let t := r 0
  let a := r 2
  let y := r 1
  let H := under G {t}
  have subHG : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have toHG {i j : Fin n} (h : DirectedPath H i j) : DirectedPath G i j := path_sub subHG h
  have nTA : t ≠ a := hr.ne (by decide)
  have nYA : y ≠ a := hr.ne (by decide)
  have ltTA := path_rank_strict hRank nTA hta
  have leRT := path_rank hRank (toHG hrt)
  have ltRA : rank root < rank a := leRT.trans_lt ltTA
  have leAY := path_rank hRank (toHG hay)
  have nRT : root ≠ t := by
    intro eq
    subst root
    rcases hra.cases_head with h | ⟨j, hj, _⟩
    · exact nTA h
    · exact (mem_sdiff.mp hj).2 (mem_singleton_self _)
  have nRA : root ≠ a := fun e => (ne_of_lt ltRA) (congrArg rank e)
  let R (i : Fin n) :=
    i ≠ t ∧ DirectedPath H root i ∧ (DirectedPath H i t ∨ DirectedPath H i a) ∧ rank i < rank a
  let D (i : Fin n) := DirectedPath G t i ∧ DirectedPath G i a ∧ rank i < rank a
  let S (i : Fin n) := DirectedPath G a i
  have hDR : ¬ D root := fun h => (path_rank_strict hRank nRT.symm h.1).not_ge leRT
  have hRR : R root := ⟨nRT, .refl, Or.inl hrt, ltRA⟩
  have hDT : D t := ⟨.refl, hta, ltTA⟩
  have hRT : ¬ R t := fun h => h.1 rfl
  have hST : ¬ S t := fun h => ltTA.not_ge (path_rank hRank h)
  have hRS {i : Fin n} (h : R i) : ¬ S i := fun hs => h.2.2.2.not_ge (path_rank hRank hs)
  have hDS {i : Fin n} (h : D i) : ¬ S i := fun hs => h.2.2.not_ge (path_rank hRank hs)
  have hSR {i : Fin n} (h : S i) : ¬ R i := fun hs => hRS hs h
  have hSD {i : Fin n} (h : S i) : ¬ D i := fun hs => hDS hs h
  have hSA : S a := .refl
  have hSY : S y := toHG hay
  have predR {i : Fin n} (hi : R i) (hn : i ≠ root) : ∃ j ∈ G i, R j := by
    rcases hi.2.1.cases_tail with he | ⟨j, hj, hji⟩
    · exact (hn he).elim
    · refine ⟨j, subHG i hji, ?_⟩
      exact ⟨fun e => (mem_sdiff.mp hji).2 (mem_singleton.mpr e), hj,
        hi.2.2.1.imp (fun h => h.head hji) (fun h => h.head hji),
        (hRank _ _ (subHG i hji)).trans hi.2.2.2⟩
  have predD {i : Fin n} (hi : D i) (hn : i ≠ t) : ∃ j ∈ G i, D j := by
    rcases hi.1.cases_tail with he | ⟨j, hj, hji⟩
    · exact (hn he).elim
    · exact ⟨j, hji, hj, hi.2.1.head hji, (hRank _ _ hji).trans hi.2.2⟩
  have predS {i : Fin n} (hi : S i) (hn : i ≠ a) : ∃ j ∈ G i, S j := by
    rcases hi.cases_tail with he | ⟨j, hj, hji⟩
    · exact (hn he).elim
    · exact ⟨j, hji, hj⟩
  have predT : ∃ j ∈ G t, R j := by
    rcases hrt.cases_tail with he | ⟨j, hj, hji⟩
    · exact (nRT he.symm).elim
    · exact ⟨j, subHG t hji, fun e => (mem_sdiff.mp hji).2 (mem_singleton.mpr e), hj,
        Or.inl (.single hji), (hRank _ _ (subHG t hji)).trans ltTA⟩
  have predAR : ∃ j ∈ G a, R j := by
    rcases hra.cases_tail with he | ⟨j, hj, hji⟩
    · exact (nRA he.symm).elim
    · exact ⟨j, subHG a hji, fun e => (mem_sdiff.mp hji).2 (mem_singleton.mpr e), hj,
        Or.inr (.single hji), hRank _ _ (subHG a hji)⟩
  have predAD : ∃ j ∈ G a, D j := by
    rcases hta.cases_tail with he | ⟨j, hj, hji⟩
    · exact (nTA he.symm).elim
    · exact ⟨j, hji, hj, .single hji, hRank _ _ hji⟩
  let o : Fin n → Fin 3 := fun _ => 0
  let p : Fin n → Fin 3 := fun i => if R i ∨ D i then 1 else 0
  let z : Fin n → Fin 3 := fun i => if S i then 1 else if R i then (if D i then 2 else 1) else 0
  have pR {i : Fin n} (hi : R i) : p i ≠ o i := by simp [p, o, hi]
  have pD {i : Fin n} (hi : D i) : p i ≠ o i := by simp [p, o, hi]
  have zR {i : Fin n} (hi : R i) : z i ≠ o i := by
    by_cases hd : D i <;> simp [z, o, hRS hi, hi, hd]
  have zD {i : Fin n} (hi : D i) : z i ≠ p i := by
    by_cases hri : R i <;> simp [z, p, hDS hi, hi, hri]
  have zS₁ {i : Fin n} (hi : S i) : z i ≠ o i := by simp [z, o, hi]
  have zS₂ {i : Fin n} (hi : S i) : z i ≠ p i := by simp [z, p, hi, hSR hi, hSD hi]
  refine invalid_of_three_assignments ⟨rank, hRank⟩ hr root o p z
    (by change o t = z t; simp [o, z, hST, hRT])
    (by change o y ≠ z y; exact (zS₁ hSY).symm)
    (Or.inl (by change p a = o a; simp [p, o, hSR hSA, hSD hSA]))
    (fun _ => by change p y = o y; simp [p, o, hSR hSY, hSD hSY])
    (Or.inr (by simp [p, z, hRR, hDR, hRS hRR])) ?_ ?_ ?_
  · intro i hnr hparents
    by_cases hri : R i
    · obtain ⟨j, hj, hjR⟩ := predR hri hnr
      exact (pR hjR (hparents j hj)).elim
    · by_cases hdi : D i
      · by_cases hit : i = t
        · subst i
          obtain ⟨j, hj, hjR⟩ := predT
          exact (pR hjR (hparents j hj)).elim
        · obtain ⟨j, hj, hjD⟩ := predD hdi hit
          exact (pD hjD (hparents j hj)).elim
      · simp [p, o, hri, hdi]
  · intro i hnr _ hparents
    by_cases hsi : S i
    · by_cases hia : i = a
      · subst i
        obtain ⟨j, hj, hjR⟩ := predAR
        exact (zR hjR (hparents j hj)).elim
      · obtain ⟨j, hj, hjS⟩ := predS hsi hia
        exact (zS₁ hjS (hparents j hj)).elim
    · by_cases hri : R i
      · obtain ⟨j, hj, hjR⟩ := predR hri hnr
        exact (zR hjR (hparents j hj)).elim
      · simp [z, o, hsi, hri]
  · intro i _ hit hparents
    by_cases hsi : S i
    · by_cases hia : i = a
      · subst i
        obtain ⟨j, hj, hjD⟩ := predAD
        exact (zD hjD (hparents j hj)).elim
      · obtain ⟨j, hj, hjS⟩ := predS hsi hia
        exact (zS₂ hjS (hparents j hj)).elim
    · by_cases hdi : D i
      · obtain ⟨j, hj, hjD⟩ := predD hdi hit
        exact (zD hjD (hparents j hj)).elim
      · by_cases hri : R i <;> simp [z, p, hsi, hdi, hri]

/-- If there is marginal back-door dependence, validity excludes directed paths from T to A. -/
theorem valid_separates_bar_of_backdoor_dependence {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hG : Acyclic G) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hyt : ¬ DSep (under G {r 0}) {r 1} {r 0} ∅) :
    DSep (bar G {r 0}) {r 2} {r 0} ∅ := by
  classical
  by_contra hbar
  have hta := path_from_bar hbar
  obtain ⟨rank, hRank⟩ := hG
  have htA := path_rank_strict hRank (hr.ne (by decide : (0 : Fin 4) ≠ 2)) hta
  have paths : ∃ root, DirectedPath (under G {r 0}) root (r 1) ∧
      DirectedPath (under G {r 0}) root (r 0) := by
    by_contra! h
    exact hyt (sep_of_no_common_ancestor _ _ _ h)
  obtain ⟨root, hy, ht⟩ := paths
  have hsub : (under G {r 0}).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  rcases path_in_under_or_through G (r 0) (r 2) ht with ht' | ⟨_, hat⟩
  · rcases path_in_under_or_through G (r 0) (r 2) hy with hy' | ⟨hra, hay⟩
    · exact valid_no_common_after_isolating_A ⟨rank, hRank⟩ hr hv root hy' ht'
    · exact invalid_of_intersecting_paths ⟨rank, hRank⟩ hr root ht hra hay hta hv
  · exact htA.not_ge (path_rank hRank (path_sub hsub hat))

private theorem dsep_singletons_of_closed {n : ℕ} (G : Graph (Fin n))
    (x y a : Fin n) (P : Fin n → Prop) (hx : P x) (hy : ¬ P y)
    (hclosed : ∀ i j, i ≠ a → j ≠ a → moralAdj G (ancestors G ({x} ∪ {y} ∪ {a})) i j →
      P i → P j) : DSep G {x} {y} {a} := by
  let A := ancestors G ({x} ∪ {y} ∪ {a})
  have key (u v : Fin n) (Q : Fin n → Prop) (hu : Q u) (hv : ¬ Q v)
      (hQ : ∀ i j, i ≠ a → j ≠ a → moralAdj G A i j → Q i → Q j) :
      Disjoint ((addNeighbours G A {a})^[Fintype.card (Fin n)] ({u} \ {a})) ({v} \ {a}) := by
    have inv (k : ℕ) : ∀ i ∈ (addNeighbours G A {a})^[k] ({u} \ {a}), i ≠ a ∧ Q i := by
      induction k with
      | zero =>
        intro i hi
        simp only [Function.iterate_zero_apply, mem_sdiff, mem_singleton] at hi
        rw [hi.1] at *
        exact ⟨hi.2, hu⟩
      | succ k ih =>
        intro j hj
        rw [Function.iterate_succ_apply'] at hj
        simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and, mem_singleton] at hj
        rcases hj with hj | ⟨hja, i, hi, hij⟩
        · exact ih j hj
        · exact ⟨hja, hQ i j (ih i hi).1 hja hij (ih i hi).2⟩
    refine disjoint_left.mpr fun i hi hiv => hv ?_
    rw [← mem_singleton.mp (mem_sdiff.mp hiv).1]
    exact (inv _ i hi).2
  have hxy : ({y} : Finset (Fin n)) ∪ {x} ∪ {a} = {x} ∪ {y} ∪ {a} := by
    rw [union_comm {y} {x}]
  refine ⟨key x y P hx hy hclosed, ?_⟩
  unfold DSepDir
  rw [hxy]
  refine key y x (fun i => ¬ P i) hy (not_not_intro hx) ?_
  intro i j hia hja hadj hni hpj
  apply hni
  obtain ⟨hai, haj, h⟩ := hadj
  exact hclosed j i hja hia ⟨haj, hai, by
    rcases h with h | h | ⟨c, hc, hic, hjc⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨c, hc, hjc, hic⟩)⟩ hpj

private theorem sep_under_of_no_ancestor_bridge {n : ℕ} (G : Graph (Fin n))
    (t x y a : Fin n) (hxa : x ≠ a)
    (hxy : ∀ root, DirectedPath (under (bar G {a}) {t, a}) root x →
      DirectedPath (under (bar G {a}) {t, a}) root y → False)
    (hax : ∀ root, DirectedPath (under (bar G {a}) {t, a}) root x →
      DirectedPath (under G {t}) root a → False) :
    DSep (under G {t}) {x} {y} {a} := by
  let H := under G {t}
  let J := under (bar G {a}) {t, a}
  let P (i : Fin n) := DirectedPath J i x
  let A := ancestors H ({x} ∪ {y} ∪ {a})
  have he {i j : Fin n} (hi : i ≠ a) (hj : j ≠ a) (hij : i ∈ H j) : i ∈ J j := by
    simp only [H, under, mem_sdiff, mem_singleton] at hij
    simp [J, under, bar, hi, hj, hij.1, hij.2]
  have labels {i : Fin n} (hi : i ∈ A) :
      DirectedPath J i x ∨ DirectedPath J i y ∨ DirectedPath H i a := by
    obtain ⟨j, hj, hij⟩ := ancestor_has_path H _ i hi
    simp only [mem_union, mem_singleton] at hj
    rcases hj with (rfl | rfl) | rfl
    · rcases path_in_under_or_through G t a hij with h | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    · rcases path_in_under_or_through G t a hij with h | ⟨h, _⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inr hij)
  apply dsep_singletons_of_closed H x y a P .refl (fun h => hxy y h .refl)
  intro i j hia hja hadj hix
  obtain ⟨_, hj, hji | hij | ⟨c, hc, hic, hjc⟩⟩ := hadj
  · exact hix.head (he hja hia hji)
  · rcases labels hj with h | h | h
    · exact h
    · exact (hxy i hix (h.head (he hia hja hij))).elim
    · exact (hax i hix (h.head hij)).elim
  · by_cases hca : c = a
    · subst c
      exact (hax i hix (.single hic)).elim
    · rcases labels hc with h | h | h
      · exact h.head (he hja hca hjc)
      · exact (hxy i hix (h.head (he hia hca hic))).elim
      · exact (hax i hix (h.head hic)).elim

/-- For a valid shape, residual conditional dependence requires paths from
separate ancestors of T and Y into A in the graph with T's outgoing edges cut. -/
theorem ancestor_bridges_of_valid_and_conditional_dependence {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hG : Acyclic G) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (h : ¬ DSep (under G {r 0}) {r 1} {r 0} {r 2}) :
    ∃ u v : Fin n, u ≠ v ∧
      DirectedPath (under (bar G {r 2}) {r 0, r 2}) u (r 0) ∧
      DirectedPath (under (bar G {r 2}) {r 0, r 2}) v (r 1) ∧
      DirectedPath (under G {r 0}) u (r 2) ∧ DirectedPath (under G {r 0}) v (r 2) := by
  have hdis := valid_no_common_after_isolating_A hG hr hv
  have hexY : ∃ v, DirectedPath (under (bar G {r 2}) {r 0, r 2}) v (r 1) ∧
      DirectedPath (under G {r 0}) v (r 2) := by
    by_contra! he
    exact h (sep_under_of_no_ancestor_bridge G _ _ _ _ (hr.ne (by decide)) hdis he)
  have hexT : ∃ u, DirectedPath (under (bar G {r 2}) {r 0, r 2}) u (r 0) ∧
      DirectedPath (under G {r 0}) u (r 2) := by
    by_contra! he
    exact h (sep_under_of_no_ancestor_bridge G _ _ _ _ (hr.ne (by decide))
      (fun i ht hy => hdis i hy ht) he).symm
  obtain ⟨u, ht, hua⟩ := hexT
  obtain ⟨v, hy, hva⟩ := hexY
  exact ⟨u, v, fun e => hdis v hy (e ▸ ht), ht, hy, hua, hva⟩

private theorem invalid_of_two_bit_support {n m : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hr : Function.Injective r) (hm : 0 < m) (hG : Acyclic G)
    (hcut : ∀ i, r 0 ∉ G i) (u v : Fin n) (huv : u ≠ v)
    (w : Bool → Bool → Fin n → Fin m) (s k₁ k₂ : Bool → Fin m)
    (hinj : Function.Injective s) (ht : ∀ b c, w b c (r 0) = s b)
    (hy : ∀ b c, w b c (r 1) = s b)
    (ha : ∀ b c, w b c (r 2) = w false (xor b c) (r 2))
    (hu : ∀ b c, w b c u = k₁ b) (hv : ∀ b c, w b c v = k₂ c)
    (hlocal : ∀ i, i ≠ u → i ≠ v → ∀ b c b' c',
      (∀ j ∈ G i, w b c j = w b' c' j) → w b c i = w b' c' i) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  obtain ⟨rank, hRank⟩ := hG
  let agrees (i : Fin n) (x : Fin n → Fin m) (bc : Bool × Bool) :=
    ∀ j ∈ G i, x j = w bc.1 bc.2 j
  let target (i : Fin n) (x : Fin n → Fin m) :=
    if h : ∃ bc, agrees i x bc then w h.choose.1 h.choose.2 i else w false false i
  let q (i : Fin n) (x : Fin n → Fin m) (a : Fin m) : ℝ :=
    if i = u then ((if a = k₁ false then 1 else 0) + (if a = k₁ true then 1 else 0)) / 2
    else if i = v then ((if a = k₂ false then 1 else 0) + (if a = k₂ true then 1 else 0)) / 2
    else if a = target i x then 1 else 0
  have qlocal i x x' (e : ∀ j ∈ G i, x j = x' j) : q i x = q i x' := by
    have hm : agrees i x = agrees i x' := by
      funext bc
      apply propext
      exact forall₂_congr fun j hj => by rw [e j hj]
    funext a
    simp only [q, target, hm]
  have qnonneg i x a : 0 ≤ q i x a := by unfold q; split_ifs <;> norm_num
  have qnorm i x : ∑ a, q i x a = 1 := by
    by_cases e : i = u
    · simp [q, e, ← Finset.sum_div, Finset.sum_add_distrib]
    · by_cases f : i = v
      · simp [q, f, ← Finset.sum_div, Finset.sum_add_distrib]
      · simp [q, e, f]
  have own i (hi : i ≠ u) (hj : i ≠ v) b c : target i (w b c) = w b c i := by
    unfold target
    split_ifs with h
    · exact hlocal i hi hj _ _ _ _ fun j hj => (h.choose_spec j hj).symm
    · exact (h ⟨(b, c), fun _ _ => rfl⟩).elim
  have qpos (b c : Bool) i : 0 < q i (w b c) (w b c i) := by
    by_cases hi : i = u
    · subst i
      cases b <;> simp only [q, ite_true, hu] <;> split_ifs <;> norm_num
    · by_cases hj : i = v
      · subst i
        cases c <;> simp only [q, ite_eq_right hi, ite_true, hv] <;> split_ifs <;> norm_num
      · simp [q, hi, hj, own i hi hj]
  have supp (x : Fin n → Fin m) (hne : (∏ i, q i x (x i)) ≠ 0) :
      ∃ b c, x = w b c := by
    have hq i : q i x (x i) ≠ 0 := fun h => hne (prod_eq_zero (mem_univ i) h)
    have hux : ∃ b, x u = k₁ b := by
      by_contra! h
      exact hq u (by simp [q, h])
    have hvx : ∃ c, x v = k₂ c := by
      by_contra! h
      exact hq v (by simp [q, huv.symm, h])
    obtain ⟨b, hb⟩ := hux
    obtain ⟨c, hc⟩ := hvx
    refine ⟨b, c, funext ?_⟩
    have key (k : ℕ) : ∀ i, rank i = k → x i = w b c i := by
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        intro i hi
        by_cases h : i = u
        · subst i
          exact hb.trans (hu b c).symm
        by_cases h' : i = v
        · subst i
          exact hc.trans (hv b c).symm
        have hpar j (hj : j ∈ G i) := ih (rank j) (hi ▸ hRank i j hj) j rfl
        have hl := congrFun (qlocal i x (w b c) hpar) (x i)
        by_contra hne
        exact hq i (hl.trans (by simp [q, h, h', own i h h', hne]))
    exact fun i => key _ i rfl
  let z := Function.update (w true false) (r 0) (s false)
  have zt : z (r 0) = s false := by simp [z]
  have zy : z (r 1) = s true := by
    have e : r 1 ≠ r 0 := hr.ne (by decide)
    change Function.update (w true false) (r 0) (s false) (r 1) = s true
    rw [Function.update_of_ne e, hy]
  refine invalid_of_observational_support hr hm q qlocal qnonneg qnorm (w false false) z
    ((ht _ _).trans zt.symm) (prod_pos fun i _ => qpos _ _ i) ?_ ?_ ?_
  · apply prod_pos
    intro i hi
    have hloc := qlocal i z (w true false) fun j hj =>
      have e : j ≠ r 0 := fun e => hcut i (e ▸ hj)
      Function.update_of_ne e _ _
    have hzi : z i = w true false i := Function.update_of_ne (ne_of_mem_erase hi) _ _
    rw [hloc, hzi]
    exact qpos _ _ _
  · intro x
    by_cases h : ∃ b c, w b c (r 2) = x (r 2)
    · obtain ⟨b, c, he⟩ := h
      exact Or.inr ⟨w false (xor b c), prod_pos (fun i _ => qpos _ _ i), (ha _ _).symm.trans he,
        (ht _ _).trans zt.symm⟩
    · left
      intro a he
      by_contra hn
      obtain ⟨b, c, rfl⟩ := supp a hn
      exact h ⟨b, c, he⟩
  · intro x hobs ht'
    obtain ⟨b, c, rfl⟩ := supp x hobs
    rw [ht, zt] at ht'
    have hb := hinj ht'
    subst b
    rw [hy, zy]
    exact hinj.ne (by decide)

private def bitCode (p : Bool × Bool × Bool) : Fin 8 :=
  ⟨p.1.toNat + 2 * p.2.1.toNat + 4 * p.2.2.toNat, by
    rcases p with ⟨a, b, c⟩
    cases a <;> cases b <;> cases c <;> decide⟩

private theorem bitCode_injective : Function.Injective bitCode := by decide

private theorem invalid_of_xor_paths {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hr : Function.Injective r) (hG : Acyclic G)
    (x y u v : Fin n)
    (hroles : (x = r 0 ∧ y = r 1) ∨ (x = r 1 ∧ y = r 0))
    (hux : DirectedPath (under (bar G {r 2}) {r 0, r 2}) u x)
    (hvy : DirectedPath (under (bar G {r 2}) {r 0, r 2}) v y)
    (hua : DirectedPath (under G {r 0}) u (r 2))
    (hva : DirectedPath (under G {r 0}) v (r 2))
    (hay : DirectedPath (under G {r 0}) (r 2) y)
    (hdis : ∀ i, DirectedPath (under (bar G {r 2}) {r 0, r 2}) i x →
      DirectedPath (under (bar G {r 2}) {r 0, r 2}) i y → False) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  obtain ⟨rank, hRank⟩ := hG
  let a := r 2
  let t := r 0
  let H := under G {t}
  let J := under (bar G {a}) {t, a}
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hjsub : J.Sub H := by
    intro i j h
    by_cases hi : i = a
    · simp [J, under, bar, hi] at h
    · simp [J, under, bar, hi] at h
      simp [H, under, h.1, h.2.1]
  have rankH i j (h : j ∈ H i) := hRank i j (hsub i h)
  have rankJ i j (h : j ∈ J i) := rankH i j (hjsub i h)
  have hxa : x ≠ a := by
    rcases hroles with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hr.ne (by decide)
    · exact hr.ne (by decide)
  have hya : y ≠ a := by
    rcases hroles with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hr.ne (by decide)
    · exact hr.ne (by decide)
  have haY := path_rank_strict rankH hya.symm hay
  have no_a {i : Fin n} (hi : i ≠ a) (h : DirectedPath J a i) : False := by
    rcases h.cases_head with he | ⟨j, hj, _⟩
    · exact hi he.symm
    · by_cases e : j = a <;> simp [J, under, bar, e] at hj
  have ua : u ≠ a := fun e => no_a hxa (e ▸ hux)
  have va : v ≠ a := fun e => no_a hya (e ▸ hvy)
  have uv : u ≠ v := fun e => hdis v (e ▸ hux) hvy
  have uy : u ≠ y := fun e => hdis u hux (e ▸ .refl)
  have vy : v ≠ y := fun e => haY.not_ge (path_rank rankH (e ▸ hva))
  have xy : x ≠ y := fun e => hdis x .refl (e ▸ .refl)
  let R (i : Fin n) := DirectedPath J u i ∧ (DirectedPath J i x ∨ DirectedPath H i a)
  let S (i : Fin n) := DirectedPath J v i ∧ (DirectedPath J i y ∨ DirectedPath H i a)
  let Q (i : Fin n) := i ≠ a ∧ DirectedPath H a i ∧ DirectedPath H i y
  have Ra : ¬ R a := by
    intro h
    rcases h.1.cases_tail with he | ⟨j, _, hj⟩
    · exact ua he.symm
    · simp [J, under, bar] at hj
  have Sa : ¬ S a := by
    intro h
    rcases h.1.cases_tail with he | ⟨j, _, hj⟩
    · exact va he.symm
    · simp [J, under, bar] at hj
  have Ru : R u := ⟨.refl, Or.inr hua⟩
  have Sv : S v := ⟨.refl, Or.inr hva⟩
  have Rx : R x := ⟨hux, Or.inl .refl⟩
  have Sy : S y := ⟨hvy, Or.inl .refl⟩
  have Qy : Q y := ⟨hya, hay, .refl⟩
  have Su : ¬ S u := fun h => hdis v (h.1.trans hux) hvy
  have Rv : ¬ R v := fun h => hdis u hux (h.1.trans hvy)
  have Sx : ¬ S x := fun h => hdis v h.1 hvy
  have Ry : ¬ R y := fun h => hdis u hux h.1
  have notQ {i : Fin n} (hne : i ≠ a) (hia : DirectedPath H i a) : ¬ Q i :=
    fun h => (path_rank_strict rankH hne hia).not_ge (path_rank rankH h.2.1)
  have Qu := notQ ua hua
  have Qv := notQ va hva
  have Qx : ¬ Q x := by
    intro h
    rcases path_in_under_or_through G t a h.2.2 with hj | ⟨hxa', _⟩
    · exact hdis u hux (hux.trans hj)
    · exact notQ hxa hxa' h
  have rpred {i : Fin n} (hi : R i) (hn : i ≠ u) : ∃ j ∈ H i, R j := by
    rcases hi.1.cases_tail with he | ⟨j, h, hj⟩
    · exact (hn he).elim
    · exact ⟨j, hjsub i hj, h, hi.2.imp (fun h => h.head hj) (fun h => h.head (hjsub i hj))⟩
  have sle {i : Fin n} (hi : S i) : rank i ≤ rank y :=
    hi.2.elim (path_rank rankJ) (fun h => (path_rank rankH h).trans haY.le)
  have spred {i : Fin n} (hi : S i) (hn : i ≠ v) : ∃ j ∈ H i, S j ∧ j ≠ y := by
    rcases hi.1.cases_tail with he | ⟨j, h, hj⟩
    · exact (hn he).elim
    · exact ⟨j, hjsub i hj, ⟨h, hi.2.imp (fun h => h.head hj) (fun h => h.head (hjsub i hj))⟩,
        fun e => ((rankJ i j hj).trans_le (sle hi)).ne (congrArg rank e)⟩
  have qpred {i : Fin n} (hi : Q i) : ∃ j ∈ H i, (j = a ∨ Q j) ∧ j ≠ y := by
    rcases hi.2.1.cases_tail with he | ⟨j, h, hj⟩
    · exact (hi.1 he).elim
    · exact ⟨j, hj, or_iff_not_imp_left.mpr (fun hn => ⟨hn, h, hi.2.2.head hj⟩),
        fun e => ((rankH i j hj).trans_le (path_rank rankH hi.2.2)).ne (congrArg rank e)⟩
  have gatePred (v : Fin n) (hne : v ≠ a) (hv : DirectedPath H v a) :
      ∃ j ∈ H a, DirectedPath J v j ∧ DirectedPath H j a ∧ j ≠ y := by
    rcases hv.cases_tail with he | ⟨j, h, hj⟩
    · exact (hne he.symm).elim
    · have hlt := rankH a j hj
      rcases path_in_under_or_through G t a h with hJ | ⟨_, haj⟩
      · exact ⟨j, hj, hJ, .single hj, fun e => (hlt.trans haY).ne (congrArg rank e)⟩
      · exact (hlt.not_ge (path_rank rankH haj)).elim
  let s (b : Bool) := bitCode (b, false, false)
  let k (c : Bool) := bitCode (false, c, false)
  let w (b c : Bool) (i : Fin n) :=
    if i = a then s (xor b c) else if i = y then s b else
    bitCode (if R i then b else false, if S i then c else false, if Q i then xor b c else false)
  have sig : Function.Injective s := fun _ _ h => congrArg Prod.fst (bitCode_injective h)
  have wx b c : w b c x = s b := by simp [w, s, hxa, xy, Rx, Sx, Qx]
  have wy b c : w b c y = s b := by simp [w, hya]
  have wa b c : w b c a = s (xor b c) := by simp [w]
  have wu b c : w b c u = s b := by simp [w, s, ua, uy, Ru, Su, Qu]
  have wv b c : w b c v = k c := by simp [w, k, va, vy, Rv, Sv, Qv]
  have br {b c b' c' : Bool} {j : Fin n} (hj : R j) (he : w b c j = w b' c' j) : b = b' := by
    have hja : j ≠ a := fun e => Ra (e ▸ hj)
    have hjy : j ≠ y := fun e => Ry (e ▸ hj)
    simp only [w, ite_eq_right hja, ite_eq_right hjy, ite_eq_left hj] at he
    exact congrArg Prod.fst (bitCode_injective he)
  have bs {b c b' c' : Bool} {j : Fin n} (hj : S j) (hjy : j ≠ y)
      (he : w b c j = w b' c' j) : c = c' := by
    have hja : j ≠ a := fun e => Sa (e ▸ hj)
    simp only [w, ite_eq_right hja, ite_eq_right hjy, ite_eq_left hj] at he
    exact congrArg (fun p => p.2.1) (bitCode_injective he)
  have bq {b c b' c' : Bool} {j : Fin n} (hj : j = a ∨ Q j) (hjy : j ≠ y)
      (he : w b c j = w b' c' j) : xor b c = xor b' c' := by
    rcases hj with rfl | hj
    · exact sig ((wa b c).symm.trans (he.trans (wa b' c')))
    · simp only [w, ite_eq_right hj.1, ite_eq_right hjy, ite_eq_left hj] at he
      exact congrArg (fun p => p.2.2) (bitCode_injective he)
  intro hv
  refine invalid_of_two_bit_support (G := H) hr (by decide) ⟨rank, rankH⟩
    (fun i h => (mem_sdiff.mp h).2 (mem_singleton_self _)) u v uv w s s k sig
    ?_ ?_ ?_ wu wv ?_ (fun card => (hv card).anti hsub)
  · intro b c
    rcases hroles with ⟨e, _⟩ | ⟨_, e⟩
    · exact e ▸ wx b c
    · exact e ▸ wy b c
  · intro b c
    rcases hroles with ⟨_, e⟩ | ⟨e, _⟩
    · exact e ▸ wy b c
    · exact e ▸ wx b c
  · intro b c
    rw [wa, wa]
    cases b <;> cases c <;> rfl
  · intro i niu niv b c b' c' hp
    by_cases hia : i = a
    · subst i
      obtain ⟨j, hj, hju, hja, _⟩ := gatePred u ua hua
      obtain ⟨l, hl, hlv, hla, hly⟩ := gatePred v va hva
      rw [br ⟨hju, Or.inr hja⟩ (hp j hj), bs ⟨hlv, Or.inr hla⟩ hly (hp l hl)]
    by_cases hiy : i = y
    · subst i
      obtain ⟨j, hj, hjs, hjy⟩ := spred Sy niv
      obtain ⟨l, hl, hlq, hly⟩ := qpred Qy
      have hc := bs hjs hjy (hp j hj)
      have hxor := bq hlq hly (hp l hl)
      have hb : b = b' := by rw [hc] at hxor; cases c' <;> simpa using hxor
      rw [wy, wy, hb]
    simp only [w, ite_eq_right hia, ite_eq_right hiy]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · by_cases h : R i
      · obtain ⟨j, hj, hjr⟩ := rpred h niu
        simp [h, br hjr (hp j hj)]
      · simp [h]
    · by_cases h : S i
      · obtain ⟨j, hj, hjs, hjy⟩ := spred h niv
        simp [h, bs hjs hjy (hp j hj)]
      · simp [h]
    · by_cases h : Q i
      · obtain ⟨j, hj, hjq, hjy⟩ := qpred h
        simp [h, bq hjq hjy (hp j hj)]
      · simp [h]

/-- When marginal back-door dependence is present, validity requires
conditional back-door separation given A. -/
theorem valid_separates_under_conditioned_of_backdoor_dependence {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hG : Acyclic G) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hyt : ¬ DSep (under G {r 0}) {r 1} {r 0} ∅) :
    DSep (under G {r 0}) {r 1} {r 0} {r 2} := by
  classical
  by_contra h
  obtain ⟨u, v, _, hut, hvy, hua, hva⟩ :=
    ancestor_bridges_of_valid_and_conditional_dependence hG hr hv h
  have hdis := valid_no_common_after_isolating_A hG hr hv
  have hex : ∃ i, DirectedPath (under G {r 0}) i (r 1) ∧
      DirectedPath (under G {r 0}) i (r 0) := by
    by_contra! hn
    exact hyt (sep_of_no_common_ancestor _ _ _ hn)
  obtain ⟨i, hiy, hit⟩ := hex
  rcases path_in_under_or_through G (r 0) (r 2) hiy with hjy | ⟨_, hay⟩
  · rcases path_in_under_or_through G (r 0) (r 2) hit with hjt | ⟨_, hat⟩
    · exact hdis i hjy hjt
    · exact invalid_of_xor_paths hr hG (r 1) (r 0) v u (Or.inr ⟨rfl, rfl⟩)
        hvy hut hva hua hat hdis hv
  · exact invalid_of_xor_paths hr hG (r 0) (r 1) u v (Or.inl ⟨rfl, rfl⟩)
      hut hvy hua hva hay (fun i ht hy => hdis i hy ht) hv

theorem holds_of_valid_of_backdoor_dependence_of_B_separation {n : ℕ}
    {G : Graph (Fin n)} {r : Fin 4 → Fin n} (hG : Acyclic G)
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hyt : ¬ DSep (under G {r 0}) {r 1} {r 0} ∅)
    (hB : DSep G {r 2} {r 3} ∅ ∨ DSep G {r 3} {r 0} ∅) : C.Holds G r := by
  have hA := valid_separates_bar_of_backdoor_dependence hG hr hv hyt
  have hY := valid_separates_under_conditioned_of_backdoor_dependence hG hr hv hyt
  rw [holds_iff]
  rcases hB with hab | hbt
  · exact Or.inr (Or.inr (Or.inl ⟨hY, hA, hab⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hY, hA, hbt⟩))

theorem necessary_of_two_obstructions
    (h₁ : ∀ (n : ℕ) (G : Graph (Fin n)) (r : Fin 4 → Fin n),
      Acyclic G → Function.Injective r → DSep (under G {r 0}) {r 1} {r 0} ∅ →
      ¬ DSep G {r 1} {r 2} {r 0} → ¬ DSep G {r 2} {r 0} {r 3} →
      ¬ ValidAll G (F.map r) (r 0) (r 1))
    (h₂ : ∀ (n : ℕ) (G : Graph (Fin n)) (r : Fin 4 → Fin n),
      Acyclic G → Function.Injective r → ¬ DSep (under G {r 0}) {r 1} {r 0} ∅ →
      ¬ DSep G {r 2} {r 3} ∅ → ¬ DSep G {r 3} {r 0} ∅ →
      ¬ ValidAll G (F.map r) (r 0) (r 1)) : Necessary F C := by
  intro n G hG r hr hv
  by_cases hYT : DSep (under G {r 0}) {r 1} {r 0} ∅
  · rw [holds_iff]
    by_cases hYA : DSep G {r 1} {r 2} {r 0}
    · exact Or.inl ⟨hYA, hYT⟩
    · by_cases hAT : DSep G {r 2} {r 0} {r 3}
      · exact Or.inr (Or.inl ⟨hAT, hYT⟩)
      · exact (h₁ n G r hG hr hYT hYA hAT hv).elim
  · apply holds_of_valid_of_backdoor_dependence_of_B_separation hG hr hv hYT
    by_contra! hB
    exact h₂ n G r hG hr hYT hB.1 hB.2 hv

/-- A single source that reaches T and Y without using an edge out of T,
and also reaches B, supplies an invalidating copy model. -/
private theorem invalid_of_common_root_reaching_B {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hG : Acyclic G) (hr : Function.Injective r) (root : Fin n)
    (hrt : DirectedPath (under G {r 0}) root (r 0))
    (hry : DirectedPath (under G {r 0}) root (r 1))
    (hrb : DirectedPath G root (r 3)) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  let R (i : Fin n) := DirectedPath (under G {r 0}) root i
  let S (i : Fin n) := DirectedPath G root i
  have sub : (under G {r 0}).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have rs {i : Fin n} (hi : R i) : S i := path_sub sub hi
  have hyne : r 1 ≠ r 0 := hr.ne (by decide)
  let o : Fin n → Fin 3 := fun _ => 0
  let p : Fin n → Fin 3 := fun i => if S i then 1 else 0
  let z : Fin n → Fin 3 := fun i => if i ≠ r 0 ∧ R i then 1 else 0
  have rootz : z root = o root ∨ z root = p root := by
    by_cases e : root = r 0
    · left
      simp [z, o, e]
    · right
      simp [z, p, e, show R root from .refl, show S root from .refl]
  refine invalid_of_three_assignments hG hr root o p z (by simp [o, z])
    (by simp [o, z, hyne, show R (r 1) from hry])
    (Or.inr (by simp [p, o, show S (r 3) from hrb]))
    (fun e => by simp [p, z, show S (r 0) from rs hrt] at e) rootz ?_ ?_ ?_
  · intro i hi h
    by_cases hs : S i
    · rcases hs.cases_tail with he | ⟨j, hj, hji⟩
      · exact (hi he).elim
      · have contra := h j hji
        simp [p, o, show S j from hj] at contra
    · simp [p, o, hs]
  · intro i hi hit h
    by_cases hri : R i
    · rcases hri.cases_tail with he | ⟨j, hj, hji⟩
      · exact (hi he).elim
      · have hjt : j ≠ r 0 := fun e => (mem_sdiff.mp hji).2 (mem_singleton.mpr e)
        have contra := h j (sub i hji)
        simp [z, o, hjt, show R j from hj] at contra
    · simp [z, o, hri]
  · intro i hi hit h
    by_cases hri : R i
    · simp [z, p, hri, rs hri, hit]
    · by_cases hsi : S i
      · rcases hsi.cases_tail with he | ⟨j, hj, hji⟩
        · exact (hi he).elim
        · have hjnot : ¬ (j ≠ r 0 ∧ R j) := by
            intro hjgood
            exact hri (hjgood.2.tail (mem_sdiff.mpr ⟨hji, by simpa using hjgood.1⟩))
          have contra := h j hji
          simp [z, p, hjnot, show S j from hj] at contra
      · simp [z, p, hri, hsi]

theorem valid_no_backdoor_source_reaches_B {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hG : Acyclic G) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (root : Fin n)
    (ht : DirectedPath (under G {r 0}) root (r 0))
    (hy : DirectedPath (under G {r 0}) root (r 1)) :
    ¬ DirectedPath G root (r 3) :=
  fun hb => invalid_of_common_root_reaching_B hG hr root ht hy hb hv

theorem valid_separates_backdoor_of_treatment_ancestor_B {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hG : Acyclic G) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hb : DirectedPath G (r 0) (r 3)) :
    DSep (under G {r 0}) {r 1} {r 0} ∅ := by
  apply sep_of_no_common_ancestor
  intro root hy ht
  have sub : (under G {r 0}).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  exact valid_no_backdoor_source_reaches_B hG hr hv root ht hy ((path_sub sub ht).trans hb)

private noncomputable def transportedA {n m : ℕ} (r : Fin 4 → Fin n)
    (p : (Fin n → Fin m) → ℝ) (z : Fin n → Fin m) (a : Fin m) : ℝ :=
  ∑ b : Fin m, cond p {r 2} {r 3} (Function.update (Function.update z (r 2) a) (r 3) b) *
    cond p {r 3} {r 0} (Function.update z (r 3) b)

private theorem eval_as_transportedA {n m : ℕ} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (p : (Fin n → Fin m) → ℝ) (z : Fin n → Fin m) :
    (F.map r).eval p z =
      ∑ a : Fin m, transportedA r p z a *
        cond p {r 1} {r 0, r 2} (Function.update z (r 2) a) := by
  classical
  have h23 : r 2 ≠ r 3 := hr.ne (by decide)
  have h13 : r 1 ≠ r 3 := hr.ne (by decide)
  have h03 : r 0 ≠ r 3 := hr.ne (by decide)
  have h02 : r 0 ≠ r 2 := hr.ne (by decide)
  let f (w : Fin n → Fin m) := cond p {r 2} {r 3} w * cond p {r 3} {r 0} w *
    cond p {r 1} {r 0, r 2} w
  have ev : (F.map r).eval p z = ∑ w ∈ off {r 2, r 3} z, f w := by
    simp [Term.eval, off, f, F, Term.map, mul_assoc]
  rw [ev, Finset.pair_comm (r 2) (r 3), sum_off_insert (by simpa using h23.symm)]
  rw [show ({r 2} : Finset (Fin n)) = insert (r 2) ∅ by simp,
    sum_off_insert (notMem_empty _) z, off_empty, sum_singleton]
  apply sum_congr rfl
  intro a _
  unfold transportedA
  rw [Finset.sum_mul]
  apply sum_congr rfl
  intro b _
  have ht : cond p {r 3} {r 0} (Function.update (Function.update z (r 2) a) (r 3) b) =
      cond p {r 3} {r 0} (Function.update z (r 3) b) := by
    apply cond_congr
    intro i hi
    simp only [mem_union, mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [h03, h02]
  have hy : cond p {r 1} {r 0, r 2} (Function.update (Function.update z (r 2) a) (r 3) b) =
      cond p {r 1} {r 0, r 2} (Function.update z (r 2) a) := by
    apply cond_congr
    intro i hi
    simp only [mem_union, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl <;> simp [h13, h03, h23]
  simp only [f, ht, hy]
  rfl

private theorem sum_transportedA {n m : ℕ} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (p : (Fin n → Fin m) → ℝ) (z : Fin n → Fin m)
    (hp : ∀ w, 0 < p w) :
    ∑ a : Fin m, transportedA r p z a = 1 := by
  classical
  have h23 : r 2 ≠ r 3 := hr.ne (by decide)
  have h30 : r 3 ≠ r 0 := hr.ne (by decide)
  have hpos (S : Finset (Fin n)) (w : Fin n → Fin m) : 0 < marg p S w :=
    marg_pos (fun _ => (hp _).le) S (hp w)
  unfold transportedA
  rw [sum_comm]
  calc
    _ = ∑ b : Fin m, (∑ a : Fin m, cond p {r 2} {r 3}
          (Function.update (Function.update z (r 3) b) (r 2) a)) *
          cond p {r 3} {r 0} (Function.update z (r 3) b) := by
      apply sum_congr rfl
      intro b _
      rw [Finset.sum_mul]
      apply sum_congr rfl
      intro a _
      rw [Function.update_comm h23]
    _ = 1 := by
      simp only [sum_cond_one p (show r 2 ∉ ({r 3} : Finset (Fin n)) by simpa using h23)
        _ (hpos _ _), one_mul]
      exact sum_cond_one p (by simpa using h30) _ (hpos _ _)

/-- For binary A the discrepancy from the observational conditional factors
into an outcome contrast and a contrast in the weight assigned to A. -/
private theorem binary_eval_gap {n : ℕ} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (p : (Fin n → Fin 2) → ℝ) (z : Fin n → Fin 2)
    (hp : ∀ w, 0 < p w) :
    (F.map r).eval p z - cond p {r 1} {r 0} z =
      (cond p {r 1} {r 0, r 2} (Function.update z (r 2) 0) -
        cond p {r 1} {r 0, r 2} (Function.update z (r 2) 1)) *
      (transportedA r p z 0 - cond p {r 2} {r 0} (Function.update z (r 2) 0)) := by
  classical
  have h20 : r 2 ≠ r 0 := hr.ne (by decide)
  have h12 : r 1 ≠ r 2 := hr.ne (by decide)
  have hpos (S : Finset (Fin n)) (w : Fin n → Fin 2) : 0 < marg p S w :=
    marg_pos (fun _ => (hp _).le) S (hp w)
  have hA := sum_transportedA hr p z hp
  have hT := sum_cond_one p (show r 2 ∉ ({r 0} : Finset (Fin n)) by simpa using h20)
    z (hpos _ _)
  have hY := cond_total p (show r 2 ∉ ({r 0} : Finset (Fin n)) by simpa using h20)
    h12 z (fun _ => hpos _ _)
  rw [Finset.pair_comm (r 2) (r 0)] at hY
  rw [eval_as_transportedA hr p z, hY]
  simp only [Fin.sum_univ_two] at hA hT ⊢
  have eA : transportedA r p z 1 = 1 - transportedA r p z 0 := by linarith
  have eT : cond p {r 2} {r 0} (Function.update z (r 2) 1) =
      1 - cond p {r 2} {r 0} (Function.update z (r 2) 0) := by linarith
  rw [eA, eT]
  ring

private theorem finite_closure_fixed {n : ℕ} (f : Finset (Fin n) → Finset (Fin n))
    (inc : ∀ X, X ⊆ f X) (S : Finset (Fin n)) :
    f (f^[n] S) = f^[n] S := by
  by_contra h
  have strict (k : ℕ) (hk : k ≤ n) : (f^[k] S).card < (f^[k+1] S).card := by
    rw [Function.iterate_succ_apply']
    have hne : f (f^[k] S) ≠ f^[k] S := by
      intro e
      have hf := Function.iterate_fixed e (n - k)
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk] at hf
      apply h
      rw [hf]
      exact e
    exact card_lt_card (ssubset_of_subset_of_ne (inc _) (Ne.symm hne))
  have bound (k : ℕ) (hk : k ≤ n + 1) : k ≤ (f^[k] S).card := by
    induction k with
    | zero => omega
    | succ k ih =>
      have hkn : k ≤ n := by omega
      exact (ih (by omega)).trans_lt (strict k hkn) |>.succ_le
  have hmax : (f^[n+1] S).card ≤ n := by simpa using card_le_univ (f^[n+1] S)
  exact (Nat.not_succ_le_self n) ((bound _ le_rfl).trans hmax)

private theorem mem_ancestors_of_directed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {u v : Fin n} (hv : v ∈ S) (huv : DirectedPath G u v) :
    u ∈ ancestors G S := by
  have inc (X : Finset (Fin n)) : X ⊆ addParents G X := fun _ hi => mem_union_left _ hi
  have hin (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (inc _)
  have hfix : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using finite_closure_fixed (addParents G) inc S
  have hind (i j : Fin n) (hij : i ∈ G j) (hj : j ∈ ancestors G S) : i ∈ ancestors G S := by
    rw [← hfix]
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨j, hj, hij⟩
  have hv' : v ∈ ancestors G S := hin _ hv
  clear hv
  induction huv with
  | refl => exact hv'
  | @tail i j _ hij ih => exact ih (hind i j hij hv')

private theorem no_common_ancestor_of_sep {n : ℕ} {G : Graph (Fin n)} {x y : Fin n}
    (h : DSep G {x} {y} ∅) (u : Fin n) (hx : DirectedPath G u x)
    (hy : DirectedPath G u y) : False := by
  let A := ancestors G ({x} ∪ {y} ∪ ∅)
  let f := addNeighbours G A ∅
  let R := f^[n] ({x} : Finset (Fin n))
  have inc (S : Finset (Fin n)) : S ⊆ f S := fun _ hi => mem_union_left _ hi
  have hfix : f R = R := finite_closure_fixed f inc _
  have step {i j : Fin n} (hi : i ∈ R) (hij : moralAdj G A i j) : j ∈ R := by
    rw [← hfix]
    change j ∈ addNeighbours G A ∅ R
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and]
    exact Or.inr ⟨notMem_empty _, i, hi, hij⟩
  have dx (i : Fin n) (hi : DirectedPath G i x) : i ∈ A :=
    mem_ancestors_of_directed G _ (by simp) hi
  have dy (i : Fin n) (hi : DirectedPath G i y) : i ∈ A :=
    mem_ancestors_of_directed G _ (by simp) hi
  have xin (k : ℕ) : x ∈ f^[k] ({x} : Finset (Fin n)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact inc _ ih
  have downX (i j : Fin n) (hp : DirectedPath G i j) (hj : DirectedPath G j x)
      (hrj : j ∈ R) : i ∈ R := by
    induction hp with
    | refl => exact hrj
    | @tail v w hv hvw ih =>
      have hvx := hj.head hvw
      exact ih hvx (step hrj ⟨dx w hj, dx v hvx, Or.inl hvw⟩)
  have upY (i j : Fin n) (hp : DirectedPath G i j) (hj : DirectedPath G j y)
      (hri : i ∈ R) : j ∈ R := by
    induction hp with
    | refl => exact hri
    | @tail v w hv hvw ih =>
      have hvy := hj.head hvw
      exact step (ih hvy) ⟨dy v hvy, dy w hj, Or.inr (Or.inl hvw)⟩
  have hyr : y ∈ R := upY u y hy .refl (downX u x hx .refl (xin n))
  have hd := h.1
  unfold DSepDir at hd
  simp only [sdiff_empty, Fintype.card_fin] at hd
  exact disjoint_left.mp hd hyr (mem_singleton_self y)

private theorem sep_conditioned_cut {n : ℕ} (G : Graph (Fin n)) (x y t : Fin n) :
    DSep (under G {t}) {x} {y} {t} ↔ DSep G {x} {y} {t} := by
  classical
  let H := under G {t}
  have hP (S : Finset (Fin n)) (ht : t ∈ S) : addParents H S = addParents G S := by
    ext i
    by_cases e : i = t
    · subst i
      simp [addParents, ht]
    · simp [addParents, H, under, e]
  have hAnc (S : Finset (Fin n)) (ht : t ∈ S) : ancestors H S = ancestors G S := by
    have inv (k : ℕ) : (addParents H)^[k] S = (addParents G)^[k] S ∧
        t ∈ (addParents H)^[k] S := by
      induction k with
      | zero => exact ⟨rfl, ht⟩
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        exact ⟨(hP _ ih.2).trans (congrArg (addParents G) ih.1),
          mem_union_left _ ih.2⟩
    exact (inv _).1
  have key (u v : Fin n) : DSepDir H {u} {v} {t} ↔ DSepDir G {u} {v} {t} := by
    unfold DSepDir
    rw [hAnc _ (by simp)]
    let A := ancestors G ({u} ∪ {v} ∪ {t})
    let S : Finset (Fin n) := {u} \ {t}
    have eqAdj (R : Finset (Fin n)) (ht : t ∉ R) :
        addNeighbours H A {t} R = addNeighbours G A {t} R := by
      ext j
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and, mem_singleton]
      by_cases hj : j = t
      · simp [hj]
      have hex : (∃ i ∈ R, moralAdj H A i j) ↔ (∃ i ∈ R, moralAdj G A i j) := by
        apply exists_congr
        intro i
        by_cases hi : i ∈ R
        · have hne : i ≠ t := fun h => ht (h ▸ hi)
          simp [H, moralAdj, under, hne, hj, hi]
        · simp [hi]
      rw [hex]
    have inv (k : ℕ) : (addNeighbours H A {t})^[k] S = (addNeighbours G A {t})^[k] S ∧
        t ∉ (addNeighbours H A {t})^[k] S := by
      induction k with
      | zero => simp [S]
      | succ k ih =>
        simp only [Function.iterate_succ_apply']
        refine ⟨(eqAdj _ ih.2).trans (congrArg (addNeighbours G A {t}) ih.1), ?_⟩
        simp [addNeighbours, ih.2]
    change Disjoint ((addNeighbours H A {t})^[Fintype.card (Fin n)] S) ({v} \ {t}) ↔
      Disjoint ((addNeighbours G A {t})^[Fintype.card (Fin n)] S) ({v} \ {t})
    rw [(inv _).1]
  exact and_congr (key x y) (key y x)

private theorem isolate_already_cut {n : ℕ} (G : Graph (Fin n)) (t i j : Fin n)
    (hj : j ≠ t) (h : DirectedPath (under G {t}) i j) :
    DirectedPath (under (bar G {t}) {t, t}) i j := by
  induction h with
  | refl => exact .refl
  | @tail a b ha hab ih =>
    have hne : a ≠ t := fun he => (mem_sdiff.mp hab).2 (mem_singleton.mpr he)
    exact (ih hne).tail (by
      have hh := (mem_sdiff.mp hab).1
      simp [under, bar, hj, hne, hh])

/-- With marginal back-door separation, a conditional Y-A connection gives
a source reaching both variables in the graph with the treatment edges cut. -/
theorem source_of_outcome_dependence_with_backdoor_separation {n : ℕ}
    {G : Graph (Fin n)} {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (hyt : DSep (under G {r 0}) {r 1} {r 0} ∅)
    (hya : ¬ DSep G {r 1} {r 2} {r 0}) :
    ∃ u, DirectedPath (under G {r 0}) u (r 1) ∧
      DirectedPath (under G {r 0}) u (r 2) := by
  classical
  by_contra! h
  apply hya
  apply (sep_conditioned_cut G _ _ _).mp
  apply sep_under_of_no_ancestor_bridge G (r 0) (r 1) (r 2) (r 0) (hr.ne (by decide))
  · intro root hy ha
    have sub : (under (bar G {r 0}) {r 0, r 0}).Sub (under G {r 0}) := by
      intro i j hij
      by_cases he : i = r 0
      · simp [under, bar, he] at hij
      · simpa [under, bar, he] using hij
    exact h root (path_sub sub hy) (path_sub sub ha)
  · intro root hy ht
    have sub : (under (bar G {r 0}) {r 0, r 0}).Sub (under G {r 0}) := by
      intro i j hij
      by_cases he : i = r 0
      · simp [under, bar, he] at hij
      · simpa [under, bar, he] using hij
    exact no_common_ancestor_of_sep hyt root (path_sub sub hy) ht

private def OnUnitIntervalQuotient (f : ℝ → ℝ) : Prop :=
  ∃ N D : Polynomial ℝ, ∀ e ∈ Set.Icc (0 : ℝ) 1, D.eval e ≠ 0 ∧ f e = N.eval e / D.eval e

private theorem interval_quotient_mul {f g : ℝ → ℝ}
    (hf : OnUnitIntervalQuotient f) (hg : OnUnitIntervalQuotient g) :
    OnUnitIntervalQuotient (fun e => f e * g e) := by
  obtain ⟨N, D, h⟩ := hf
  obtain ⟨N', D', h'⟩ := hg
  refine ⟨N * N', D * D', fun e he => ?_⟩
  simp only [Polynomial.eval_mul]
  refine ⟨mul_ne_zero (h e he).1 (h' e he).1, ?_⟩
  rw [(h e he).2, (h' e he).2, div_mul_div_comm]

private theorem interval_quotient_add {f g : ℝ → ℝ}
    (hf : OnUnitIntervalQuotient f) (hg : OnUnitIntervalQuotient g) :
    OnUnitIntervalQuotient (fun e => f e + g e) := by
  obtain ⟨N, D, h⟩ := hf
  obtain ⟨N', D', h'⟩ := hg
  refine ⟨N * D' + N' * D, D * D', fun e he => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add]
  refine ⟨mul_ne_zero (h e he).1 (h' e he).1, ?_⟩
  rw [(h e he).2, (h' e he).2, div_add_div _ _ (h e he).1 (h' e he).1, mul_comm (D.eval e) (N'.eval e)]

private theorem interval_quotient_sub {f g : ℝ → ℝ}
    (hf : OnUnitIntervalQuotient f) (hg : OnUnitIntervalQuotient g) :
    OnUnitIntervalQuotient (fun e => f e - g e) := by
  obtain ⟨N, D, h⟩ := hf
  obtain ⟨N', D', h'⟩ := hg
  refine ⟨N * D' - N' * D, D * D', fun e he => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_sub]
  refine ⟨mul_ne_zero (h e he).1 (h' e he).1, ?_⟩
  rw [(h e he).2, (h' e he).2, div_sub_div _ _ (h e he).1 (h' e he).1, mul_comm (D.eval e) (N'.eval e)]

private theorem interval_quotient_nonzero_together {f g : ℝ → ℝ}
    (hf : OnUnitIntervalQuotient f) (hg : OnUnitIntervalQuotient g)
    (hf0 : f 0 ≠ 0) (hg1 : g 1 ≠ 0) :
    ∃ e ∈ Set.Icc (0 : ℝ) 1, f e ≠ 0 ∧ g e ≠ 0 := by
  obtain ⟨N, D, h⟩ := hf
  obtain ⟨N', D', h'⟩ := hg
  have hN : N ≠ 0 := by
    intro he
    exact hf0 (by rw [(h 0 ⟨le_rfl, zero_le_one⟩).2, he]; simp)
  have hN' : N' ≠ 0 := by
    intro he
    exact hg1 (by rw [(h' 1 ⟨zero_le_one, le_rfl⟩).2, he]; simp)
  let j (k : ℕ) : ℝ := ((k : ℝ) + 1)⁻¹
  have hj : Function.Injective j := by
    intro a b h
    have h' : (a : ℝ) + 1 = (b : ℝ) + 1 := inv_injective h
    exact_mod_cast (add_right_cancel h' : (a : ℝ) = (b : ℝ))
  have hinf : (Set.Icc (0 : ℝ) 1).Infinite := by
    apply Set.infinite_of_injective_forall_mem hj
    intro k
    have hkn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    change 0 ≤ ((k : ℝ) + 1)⁻¹ ∧ ((k : ℝ) + 1)⁻¹ ≤ 1
    exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  obtain ⟨e, he, hn⟩ := hinf.exists_notMem_finite
    (Polynomial.finite_setOfPred_isRoot (mul_ne_zero hN hN'))
  change (N * N').eval e ≠ 0 at hn
  rw [Polynomial.eval_mul, mul_ne_zero_iff] at hn
  exact ⟨e, he, (h e he).2.symm ▸ div_ne_zero hn.1 (h e he).1,
    (h' e he).2.symm ▸ div_ne_zero hn.2 (h' e he).1⟩

private noncomputable def mixTables {n m : ℕ} {G : Graph (Fin n)}
    (M N : Model G (fun _ => Fin m)) (e : ℝ) (he : e ∈ Set.Icc (0 : ℝ) 1) :
    Model G (fun _ => Fin m) where
  cpt i x v := (1 - e) * M.cpt i x v + e * N.cpt i x v
  local_ i x x' h := by
    funext v
    rw [M.local_ i x x' h, N.local_ i x x' h]
  pos i x v := by
    rcases he.1.eq_or_lt with h | h
    · simp [← h, M.pos]
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr he.2) (M.pos _ _ _).le) (mul_pos h (N.pos _ _ _))
  norm i x := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, M.norm, N.norm]

private noncomputable def mixedJoint {n m : ℕ} {G : Graph (Fin n)}
    (M N : Model G (fun _ => Fin m)) (e : ℝ) (x : Fin n → Fin m) : ℝ :=
  ∏ i, ((1 - e) * M.cpt i x (x i) + e * N.cpt i x (x i))

private theorem cond_mixed_is_quotient {n m : ℕ} {G : Graph (Fin n)}
    (M N : Model G (fun _ => Fin m)) (S D : Finset (Fin n)) (z : Fin n → Fin m) :
    OnUnitIntervalQuotient (fun e => cond (mixedJoint M N e) S D z) := by
  classical
  let q (x : Fin n → Fin m) : Polynomial ℝ :=
    ∏ i, ((1 - Polynomial.X) * Polynomial.C (M.cpt i x (x i)) +
      Polynomial.X * Polynomial.C (N.cpt i x (x i)))
  let mp (U : Finset (Fin n)) : Polynomial ℝ :=
    ∑ x ∈ univ.filter (fun x : Fin n → Fin m => ∀ i ∈ U, x i = z i), q x
  have ev (e : ℝ) (U : Finset (Fin n)) :
      (mp U).eval e = marg (mixedJoint M N e) U z := by
    simp only [mp, marg, Polynomial.eval_finsetSum]
    apply sum_congr rfl
    intro x _
    simp [q, mixedJoint, Polynomial.eval_prod, mul_comm e]
  refine ⟨mp (S ∪ D), mp D, fun e he => ?_⟩
  have hpos (x : Fin n → Fin m) : 0 < mixedJoint M N e x :=
    prod_pos fun i _ => (mixTables M N e he).pos i x (x i)
  rw [ev, ev]
  exact ⟨(marg_pos (fun x => (hpos x).le) D (hpos z)).ne', rfl⟩

/-- Two binary witnesses can be combined even when each is constructed
using a different model. -/
private theorem binary_two_contrasts {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (z : Fin n → Fin 2)
    (hobs : ∀ M : Model G (fun _ => Fin 2), M.effect (r 0) (r 1) z = cond M.joint {r 1} {r 0} z)
    (M N : Model G (fun _ => Fin 2))
    (hM : cond M.joint {r 1} {r 0, r 2} (Function.update z (r 2) 0) ≠
      cond M.joint {r 1} {r 0, r 2} (Function.update z (r 2) 1))
    (hN : transportedA r N.joint z 0 ≠ cond N.joint {r 2} {r 0} (Function.update z (r 2) 0)) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  let p := mixedJoint M N
  let f := fun e => cond (p e) {r 1} {r 0, r 2} (Function.update z (r 2) 0) -
    cond (p e) {r 1} {r 0, r 2} (Function.update z (r 2) 1)
  let g := fun e => transportedA r (p e) z 0 -
    cond (p e) {r 2} {r 0} (Function.update z (r 2) 0)
  have hf : OnUnitIntervalQuotient f :=
    interval_quotient_sub (cond_mixed_is_quotient M N _ _ _) (cond_mixed_is_quotient M N _ _ _)
  have hg : OnUnitIntervalQuotient g := by
    dsimp [g, transportedA]
    simp only [Fin.sum_univ_two]
    apply interval_quotient_sub _ (cond_mixed_is_quotient M N _ _ _)
    exact interval_quotient_add
      (interval_quotient_mul (cond_mixed_is_quotient M N _ _ _) (cond_mixed_is_quotient M N _ _ _))
      (interval_quotient_mul (cond_mixed_is_quotient M N _ _ _) (cond_mixed_is_quotient M N _ _ _))
  have h0 : p 0 = M.joint := by funext x; simp [p, mixedJoint, Model.joint]
  have h1 : p 1 = N.joint := by funext x; simp [p, mixedJoint, Model.joint]
  have hf0 : f 0 ≠ 0 := by simpa [f, h0] using sub_ne_zero.mpr hM
  have hg1 : g 1 ≠ 0 := by simpa [g, h1] using sub_ne_zero.mpr hN
  obtain ⟨e, he, he₁, he₂⟩ := interval_quotient_nonzero_together hf hg hf0 hg1
  let K := mixTables M N e he
  have heq : p e = K.joint := rfl
  intro hv
  have h := hv (fun _ => 2) K z
  rw [hobs K, ← heq] at h
  have hp (w : Fin n → Fin 2) : 0 < p e w := by
    rw [heq, Model.joint]
    exact prod_pos fun i _ => K.pos i w (w i)
  have hg := binary_eval_gap hr (p e) z hp
  rw [h, sub_self] at hg
  exact (mul_ne_zero he₁ he₂) hg.symm

private def retainOn {n m : ℕ} (S : Finset (Fin n)) (x w : Fin n → Fin m) :
    Fin n → Fin m := fun i => if i ∈ S then w i else x i

private theorem marg_sum_restricted {n m : ℕ} (p : (Fin n → Fin m) → ℝ)
    (x : Fin n → Fin m) {D S : Finset (Fin n)} (hDS : D ⊆ S) :
    marg p D x =
      ∑ w ∈ (off S x).filter (fun w => ∀ i ∈ D, w i = x i), marg p S w := by
  classical
  let f := retainOn S x
  let U := univ.filter (fun w : Fin n → Fin m => ∀ i ∈ D, w i = x i)
  let W := (off S x).filter (fun w => ∀ i ∈ D, w i = x i)
  have maps (w : Fin n → Fin m) (hw : w ∈ U) : f w ∈ W := by
    simp only [U, mem_filter, mem_univ, true_and] at hw
    simp only [W, off, mem_filter, mem_univ, true_and]
    exact ⟨fun i hi => ite_eq_right hi, fun i hi => (ite_eq_left (hDS hi)).trans (hw i hi)⟩
  have hU : marg p D x = ∑ w ∈ U, p w := by
    unfold marg U
    apply sum_congr _ (fun _ _ => rfl)
    ext a
    simp only [mem_filter, mem_univ, true_and]
  rw [hU, ← sum_fiberwise_of_maps_to maps p]
  apply sum_congr rfl
  intro w hw
  unfold marg
  simp only [W, off, mem_filter, mem_univ, true_and] at hw
  congr 1
  ext u
  simp only [U, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, e⟩ i hi
    have h := congrFun e i
    simpa [f, retainOn, hi] using h
  · intro e
    refine ⟨fun i hi => (e i (hDS hi)).trans (hw.2 i hi), funext ?_⟩
    intro i
    by_cases hi : i ∈ S
    · simpa [f, retainOn, hi] using e i hi
    · simp [f, retainOn, hi, hw.1 i hi]

private theorem marg_do_closed {n m : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (M : Model G (fun _ => Fin m)) {X S : Finset (Fin n)} (hXS : Disjoint X S)
    (hS : ∀ i ∈ S, G i ⊆ S) (x w : Fin n → Fin m) :
    marg (M.doJoint X x) S w = ∏ i ∈ S, M.cpt i w (w i) := by
  classical
  let u := retainOn S x w
  have hmatch (a : Fin n → Fin m) :
      (∀ i ∈ S, a i = w i) ∧ (∀ i ∈ X, a i = x i) ↔ ∀ i ∈ X ∪ S, a i = u i := by
    constructor
    · rintro ⟨hs, hx⟩ i hi
      rcases mem_union.mp hi with hi | hi
      · have hni : i ∉ S := fun h => disjoint_left.mp hXS hi h
        simpa [u, retainOn, hni] using hx i hi
      · simpa [u, retainOn, hi] using hs i hi
    · intro h
      refine ⟨fun i hi => ?_, fun i hi => ?_⟩
      · have hh := h i (mem_union_right _ hi)
        simpa [u, retainOn, hi] using hh
      · have hni : i ∉ S := fun hj => disjoint_left.mp hXS hi hj
        have hh := h i (mem_union_left _ hi)
        simpa [u, retainOn, hni] using hh
  have hprod (a : Fin n → Fin m) (ha : ∀ i ∈ S, a i = w i) :
      (∏ i ∈ univ \ X, M.cpt i a (a i)) =
        (∏ i ∈ S, M.cpt i w (w i)) *
        (∏ i ∈ univ \ (X ∪ S), M.cpt i a (a i)) := by
    have hd : Disjoint S (univ \ (X ∪ S)) :=
      disjoint_left.mpr fun i hi h => (mem_sdiff.mp h).2 (mem_union_right _ hi)
    have he : univ \ X = S ∪ (univ \ (X ∪ S)) := by
      ext i
      simp only [mem_sdiff, mem_univ, true_and, mem_union, not_or]
      have hh : i ∈ S → i ∉ X := fun hi hx => disjoint_left.mp hXS hx hi
      tauto
    rw [he, prod_union hd]
    congr 1
    apply prod_congr rfl
    intro i hi
    rw [M.local_ i a w (fun j hj => ha j (hS i hi hj)), ha i hi]
  have ht := M.sum_doJoint hG (X ∪ S) u
  rw [← mul_one (∏ i ∈ S, M.cpt i w (w i)), ← ht, mul_sum]
  unfold marg
  rw [sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : ∀ i ∈ S, a i = w i
  · by_cases hx : ∀ i ∈ X, a i = x i
    · have he := (hmatch a).mp ⟨ha, hx⟩
      simp only [Model.doJoint, ite_eq_left ha, ite_eq_left hx, ite_eq_left he, hprod a ha]
    · have he : ¬ ∀ i ∈ X ∪ S, a i = u i := fun h => hx ((hmatch a).mpr h).2
      simp only [Model.doJoint, ite_eq_left ha, ite_eq_right hx, ite_eq_right he, mul_zero]
  · have he : ¬ ∀ i ∈ X ∪ S, a i = u i := fun h => ha ((hmatch a).mpr h).1
    simp only [Model.doJoint, ite_eq_right ha, ite_eq_right he, mul_zero]

private theorem marg_obs_closed {n m : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (M : Model G (fun _ => Fin m)) {S : Finset (Fin n)}
    (hS : ∀ i ∈ S, G i ⊆ S) (x : Fin n → Fin m) :
    marg M.joint S x = ∏ i ∈ S, M.cpt i x (x i) := by
  have h := marg_do_closed hG M (X := ∅) (disjoint_empty_left S) hS x x
  simpa only [Model.doJoint_empty] using h

private theorem margins_of_disjoint_closed {n m : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) (M : Model G (fun _ => Fin m)) {S R D E : Finset (Fin n)}
    (dis : Disjoint S R) (hS : ∀ i ∈ S, G i ⊆ S) (hR : ∀ i ∈ R, G i ⊆ R)
    (hD : D ⊆ S) (hE : E ⊆ R) (x : Fin n → Fin m) :
    marg M.joint (D ∪ E) x = marg M.joint D x * marg M.joint E x := by
  classical
  have hU : ∀ i ∈ S ∪ R, G i ⊆ S ∪ R := by
    intro i hi j hj
    rcases mem_union.mp hi with hi | hi
    · exact mem_union_left _ (hS i hi hj)
    · exact mem_union_right _ (hR i hi hj)
  rw [marg_sum_restricted M.joint x (union_subset_union hD hE),
    marg_sum_restricted M.joint x hD, marg_sum_restricted M.joint x hE]
  simp only [marg_obs_closed hG M hU, marg_obs_closed hG M hS, marg_obs_closed hG M hR]
  rw [sum_mul_sum, ← sum_product']
  let W (U V : Finset (Fin n)) :=
    (off U x).filter fun w => ∀ i ∈ V, w i = x i
  change ∑ w ∈ W (S ∪ R) (D ∪ E), (∏ i ∈ S ∪ R, M.cpt i w (w i)) =
    ∑ uv ∈ W S D ×ˢ W R E, (∏ i ∈ S, M.cpt i uv.1 (uv.1 i)) *
      (∏ i ∈ R, M.cpt i uv.2 (uv.2 i))
  have hw {U V : Finset (Fin n)} {w : Fin n → Fin m} :
      w ∈ W U V ↔ (∀ i ∉ U, w i = x i) ∧ (∀ i ∈ V, w i = x i) := by
    simp [W, off]
  refine sum_nbij' (fun w => (retainOn S x w, retainOn R x w))
    (fun uv => retainOn S uv.2 uv.1) ?_ ?_ ?_ ?_ ?_
  · intro w hm
    have h := hw.mp hm
    apply mem_product.mpr
    refine ⟨hw.mpr ⟨fun _ hi => ite_eq_right hi, fun i hi => ?_⟩,
      hw.mpr ⟨fun _ hi => ite_eq_right hi, fun i hi => ?_⟩⟩
    · exact (ite_eq_left (hD hi)).trans (h.2 i (mem_union_left _ hi))
    · exact (ite_eq_left (hE hi)).trans (h.2 i (mem_union_right _ hi))
  · intro uv hu
    obtain ⟨ha, hb⟩ := mem_product.mp hu
    refine hw.mpr ⟨fun i hi => ?_, fun i hi => ?_⟩
    · rw [show retainOn S uv.2 uv.1 i = uv.2 i from ite_eq_right (fun h => hi (mem_union_left _ h))]
      exact (hw.mp hb).1 i (fun h => hi (mem_union_right _ h))
    · rcases mem_union.mp hi with hi | hi
      · exact (ite_eq_left (hD hi)).trans ((hw.mp ha).2 i hi)
      · exact (ite_eq_right (fun h => disjoint_left.mp dis h (hE hi))).trans ((hw.mp hb).2 i hi)
  · intro w hm
    funext i
    by_cases hi : i ∈ S
    · simp [retainOn, hi]
    · by_cases hj : i ∈ R
      · simp [retainOn, hi, hj]
      · simp [retainOn, hi, hj, (hw.mp hm).1 i (by simp [hi, hj])]
  · intro uv huv
    obtain ⟨hu, hv⟩ := mem_product.mp huv
    apply Prod.ext <;> funext i
    · by_cases hi : i ∈ S <;> simp [retainOn, hi, (hw.mp hu).1]
    · by_cases hi : i ∈ R
      · have hn : i ∉ S := fun h => disjoint_left.mp dis h hi
        simp [retainOn, hi, hn]
      · simp [retainOn, hi, (hw.mp hv).1]
  · intro w _
    rw [prod_union dis]
    congr 1 <;> apply prod_congr rfl
    · intro i hi
      rw [M.local_ i w (retainOn S x w) (fun j hj => (ite_eq_left (hS i hi hj)).symm)]
      simp [retainOn, hi]
    · intro i hi
      rw [M.local_ i w (retainOn R x w) (fun j hj => (ite_eq_left (hR i hi hj)).symm)]
      simp [retainOn, hi]

private theorem effect_eq_observed_on_cut {n m : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {t y : Fin n} (hsep : DSep (under G {t}) {y} {t} ∅)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m) :
    M.effect t y x = cond M.joint {y} {t} x := by
  classical
  let H := under G {t}
  let N : Model H (fun _ => Fin m) := {
    cpt i w v := M.cpt i (Function.update w t (x t)) v
    local_ i a b h := M.local_ i _ _ fun j hj => by
      by_cases he : j = t
      · subst j
        simp
      · simp only [Function.update_of_ne he]
        exact h j (mem_sdiff.mpr ⟨hj, by simpa using he⟩)
    pos i w v := M.pos i _ v
    norm i w := M.norm i _ }
  have hH : Acyclic H := by
    obtain ⟨rank, h⟩ := hG
    exact ⟨rank, fun i j hj => h i j (mem_sdiff.mp hj).1⟩
  let S := univ.filter (fun i => DirectedPath H i y)
  let R := univ.filter (fun i => DirectedPath H i t)
  have hy : y ∈ S := by simp [S, show DirectedPath H y y from .refl]
  have ht : t ∈ R := by simp [R, show DirectedPath H t t from .refl]
  have hS : ∀ i ∈ S, H i ⊆ S := by
    intro i hi j hj
    have p : DirectedPath H i y := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, p.head hj⟩
  have hR : ∀ i ∈ R, H i ⊆ R := by
    intro i hi j hj
    have p : DirectedPath H i t := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, p.head hj⟩
  have dis : Disjoint S R :=
    disjoint_left.mpr fun i hiy hit =>
      no_common_ancestor_of_sep hsep i (mem_filter.mp hiy).2 (mem_filter.mp hit).2
  have dT : Disjoint {t} S :=
    disjoint_left.mpr fun i hi hs => disjoint_left.mp dis hs ((mem_singleton.mp hi).symm ▸ ht)
  have hobs (D : Finset (Fin n)) (hDt : t ∈ D) : marg N.joint D x = marg M.joint D x := by
    unfold marg
    apply sum_congr rfl
    intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    have hwx : w t = x t := hw t hDt
    have hu : Function.update w t (x t) = w := by rw [← hwx]; simp
    simp [Model.joint, N, hu]
  have heff : M.effect t y x = N.effect t y x := by
    unfold Model.effect
    congr 1
    funext w
    by_cases hw : w t = x t
    · have hu : Function.update w t (x t) = w := by rw [← hw]; simp
      simp [Model.doJoint, hw, N, hu]
    · simp [Model.doJoint, hw]
  have hv : N.effect t y x = marg N.joint {y} x := by
    unfold Model.effect
    rw [marg_sum_restricted _ x (singleton_subset_iff.mpr hy),
      marg_sum_restricted N.joint x (singleton_subset_iff.mpr hy)]
    apply sum_congr rfl
    intro w _
    rw [marg_do_closed hH N dT hS, marg_obs_closed hH N hS]
  rw [heff, hv, cond, ← hobs _ (by simp), ← hobs _ (by simp)]
  rw [margins_of_disjoint_closed hH N dis hS hR (singleton_subset_iff.mpr hy)
    (singleton_subset_iff.mpr ht)]
  have hp (w : Fin n → Fin m) : 0 < N.joint w :=
    prod_pos fun i _ => N.pos i w (w i)
  exact (mul_div_cancel_right₀ _ (marg_pos (fun w => (hp w).le) _ (hp x)).ne').symm

/-- Each designated source supplies an independent fair bit. A node outputs one
if its own bit or any of its parent values is one. -/
private def bitOr {n : ℕ} (G : Graph (Fin n)) (i : Fin n) (x : Fin n → Fin 2)
    (b : Fin 2) : Fin 2 :=
  if b = 1 ∨ ∃ j ∈ G i, x j = 1 then 1 else 0

private def bitPoint (x y : Fin 2) : ℝ := if x = y then 1 else 0

private noncomputable def orTable {n k : ℕ} (G : Graph (Fin n)) (e : Fin k ↪ Fin n)
    (i : Fin n) (x : Fin n → Fin 2) (v : Fin 2) : ℝ :=
  if i ∈ Set.range e then ∑ b : Fin 2, (1 / 2 : ℝ) * bitPoint (bitOr G i x b) v
  else bitPoint (bitOr G i x 0) v

private noncomputable def orValue {n k : ℕ} (G : Graph (Fin n)) (e : Fin k ↪ Fin n)
    (b : Fin k → Fin 2) (i : Fin n) : Fin 2 := by
  classical
  exact if ∃ j, DirectedPath G (e j) i ∧ b j = 1 then 1 else 0

private theorem bitOr_local {n : ℕ} (G : Graph (Fin n)) (i : Fin n)
    (x x' : Fin n → Fin 2) (h : ∀ j ∈ G i, x j = x' j) (b : Fin 2) :
    bitOr G i x b = bitOr G i x' b := by
  unfold bitOr
  congr 1
  apply propext
  exact or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj => by rw [h j hj])

private theorem orTable_local {n k : ℕ} (G : Graph (Fin n)) (e : Fin k ↪ Fin n)
    (i : Fin n) (x x' : Fin n → Fin 2) (h : ∀ j ∈ G i, x j = x' j) :
    orTable G e i x = orTable G e i x' := by
  funext v
  simp only [orTable, bitOr_local G i x x' h]

private theorem orTable_nonneg {n k : ℕ} (G : Graph (Fin n)) (e : Fin k ↪ Fin n)
    (i : Fin n) (x : Fin n → Fin 2) (v : Fin 2) : 0 ≤ orTable G e i x v := by
  have hp (a b : Fin 2) : 0 ≤ bitPoint a b := by unfold bitPoint; split_ifs <;> norm_num
  unfold orTable
  split_ifs
  · exact sum_nonneg fun b _ => mul_nonneg (by norm_num) (hp _ _)
  · exact hp _ _

private theorem orTable_norm {n k : ℕ} (G : Graph (Fin n)) (e : Fin k ↪ Fin n)
    (i : Fin n) (x : Fin n → Fin 2) : ∑ v, orTable G e i x v = 1 := by
  classical
  have hs (b : Fin 2) : ∑ v, bitPoint (bitOr G i x b) v = 1 := by
    simp [bitPoint]
  by_cases h : i ∈ Set.range e
  · simp only [orTable, h, ite_true]
    rw [sum_comm]
    simp [← mul_sum, hs]
  · simpa only [orTable, h, ite_false] using hs 0

private noncomputable def orSeed {n k : ℕ} (e : Fin k ↪ Fin n) (b : Fin k → Fin 2)
    (i : Fin n) : Fin 2 :=
  if h : i ∈ Set.range e then b h.choose else 0

private theorem orSeed_at {n k : ℕ} (e : Fin k ↪ Fin n) (b : Fin k → Fin 2)
    (j : Fin k) : orSeed e b (e j) = b j := by
  classical
  have h : e j ∈ Set.range e := ⟨j, rfl⟩
  rw [orSeed, dite_eq_left h]
  rw [e.injective h.choose_spec]

private theorem orValue_local {n k : ℕ} (G : Graph (Fin n)) (e : Fin k ↪ Fin n)
    (b : Fin k → Fin 2) (i : Fin n) :
    bitOr G i (orValue G e b) (orSeed e b i) = orValue G e b i := by
  classical
  unfold bitOr
  conv_rhs => unfold orValue
  apply if_congr _ rfl rfl
  constructor
  · rintro (h | ⟨j, hj, hv⟩)
    · unfold orSeed at h
      split_ifs at h with he
      · exact ⟨he.choose, Eq.mp (congrArg (fun v => DirectedPath G (e he.choose) v) he.choose_spec) .refl, h⟩
      · contradiction
    · simp only [orValue, ite_eq_left_iff, zero_ne_one, imp_false, not_not] at hv
      obtain ⟨l, hl, hb⟩ := hv
      exact ⟨l, hl.tail hj, hb⟩
  · rintro ⟨l, hl, hb⟩
    rcases hl.cases_tail with he | ⟨j, hj, hji⟩
    · subst i
      exact Or.inl ((orSeed_at e b l).trans hb)
    · exact Or.inr ⟨j, hji, by simp [orValue, show ∃ s, DirectedPath G (e s) j ∧ b s = 1 from ⟨l, hj, hb⟩]⟩

private theorem orValue_unique {n k : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (e : Fin k ↪ Fin n) (b : Fin k → Fin 2) (x : Fin n → Fin 2)
    (hx : ∀ i, bitOr G i x (orSeed e b i) = x i) : x = orValue G e b := by
  obtain ⟨rank, hRank⟩ := hG
  have key (m : ℕ) : ∀ i, rank i = m → x i = orValue G e b i := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hi
      rw [← hx i, ← orValue_local G e b i]
      exact bitOr_local G i x _ (fun j hj => ih _ (hi ▸ hRank i j hj) j rfl) _
  exact funext fun i => key _ i rfl

/-- The product of the conditional tables is the law obtained by propagating
the independent source bits along directed paths. -/
private theorem orTable_joint {n k : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (e : Fin k ↪ Fin n) (x : Fin n → Fin 2) :
    (∏ i, orTable G e i x (x i)) =
      ∑ b : Fin k → Fin 2, if x = orValue G e b then (1 / 2 : ℝ)^k else 0 := by
  classical
  let S : Finset (Fin n) := univ.map e
  have hS (i : Fin n) : i ∈ S ↔ i ∈ Set.range e := by simp [S, Set.mem_range]
  let f (i : Fin n) (b : Fin 2) := bitPoint (bitOr G i x b) (x i)
  let p : ℝ := 1 / 2
  have part : (univ \ S) ∪ S = (univ : Finset (Fin n)) := sdiff_union_of_subset (subset_univ _)
  have dis : Disjoint (univ \ S) S := disjoint_sdiff_self_left
  rw [← part, prod_union dis]
  have leftEq : (∏ i ∈ univ \ S, orTable G e i x (x i)) = ∏ i ∈ univ \ S, f i 0 := by
    apply prod_congr rfl
    intro i hi
    have hn : i ∉ Set.range e := fun h => (mem_sdiff.mp hi).2 ((hS i).mpr h)
    simp [orTable, hn, f]
  have rightEq : (∏ i ∈ S, orTable G e i x (x i)) =
      ∏ j : Fin k, ∑ a : Fin 2, p * f (e j) a := by
    rw [show S = univ.map e from rfl, prod_map]
    apply prod_congr rfl
    intro i _
    simp [orTable, f, p]
  rw [leftEq, rightEq, Fintype.prod_sum, mul_sum]
  apply sum_congr rfl
  intro b _
  by_cases hx : x = orValue G e b
  · have ha (i : Fin n) : bitOr G i x (orSeed e b i) = x i := by
      rw [hx, orValue_local]
    have hf (i : Fin n) (hi : i ∈ univ \ S) : f i 0 = 1 := by
      have hn : i ∉ Set.range e := fun h => (mem_sdiff.mp hi).2 ((hS i).mpr h)
      simpa [orSeed, hn, f, bitPoint] using congrArg (fun a => bitPoint a (x i)) (ha i)
    have hg (j : Fin k) : f (e j) (b j) = 1 := by
      simpa [orSeed_at, f, bitPoint] using congrArg (fun a => bitPoint a (x (e j))) (ha (e j))
    simp [prod_eq_one (fun i hi => hf i hi), hg, hx, p]
  · simp only [ite_eq_right hx]
    have hn : ∃ i, bitOr G i x (orSeed e b i) ≠ x i := by
      by_contra! h
      exact hx (orValue_unique hG e b x h)
    obtain ⟨i, hi⟩ := hn
    by_cases h : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := h
      have he : p * f (e j) (b j) = 0 := by
        rw [orSeed_at] at hi
        simp [f, bitPoint, hi]
      rw [prod_eq_zero (mem_univ j) he, mul_zero]
    · have hi₀ : bitOr G i x 0 ≠ x i := by simpa [orSeed, h] using hi
      have he : f i 0 = 0 := by simp [f, bitPoint, hi₀]
      have his : i ∈ univ \ S :=
        mem_sdiff.mpr ⟨mem_univ _, fun a => h ((hS i).mp a)⟩
      rw [prod_eq_zero his he, zero_mul]

private theorem orTable_marg {n k : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (e : Fin k ↪ Fin n) (S : Finset (Fin n)) (z : Fin n → Fin 2) :
    marg (fun x => ∏ i, orTable G e i x (x i)) S z =
      ∑ b : Fin k → Fin 2, if ∀ i ∈ S, orValue G e b i = z i then (1 / 2 : ℝ)^k else 0 := by
  classical
  simp only [marg, orTable_joint hG]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_ite_eq']
  simp

private noncomputable def maskValue {k : ℕ} (L : Fin 4 → Finset (Fin k))
    (b : Fin k → Fin 2) (i : Fin 4) : Fin 2 :=
  if ∃ j ∈ L i, b j = 1 then 1 else 0

private noncomputable def seedMargin {k : ℕ} (L : Fin 4 → Finset (Fin k))
    (S : Finset (Fin 4)) (z : Fin 4 → Fin 2) : ℝ :=
  ∑ b : Fin k → Fin 2, if ∀ i ∈ S, maskValue L b i = z i then (1 / 2 : ℝ)^k else 0

private theorem seedMargin_eq {n k : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (e : Fin k ↪ Fin n) (r : Fin 4 → Fin n) (L : Fin 4 → Finset (Fin k))
    (hL : ∀ i j, DirectedPath G (e j) (r i) ↔ j ∈ L i)
    (S : Finset (Fin 4)) (z : Fin n → Fin 2) :
    marg (fun x => ∏ i, orTable G e i x (x i)) (S.image r) z =
      seedMargin L S (z ∘ r) := by
  classical
  rw [orTable_marg hG]
  unfold seedMargin
  apply sum_congr rfl
  intro b _
  simp only [Finset.forall_mem_image]
  simp [orValue, maskValue, hL]

private theorem sum_fin_cons {R : Type*} [AddCommMonoid R] {k : ℕ}
    (f : (Fin (k + 1) → Fin 2) → R) :
    (∑ b, f b) = (∑ b : Fin k → Fin 2, f (Fin.cons 0 b)) +
      ∑ b : Fin k → Fin 2, f (Fin.cons 1 b) := by
  classical
  calc
    _ = ∑ b : Fin 2 × (Fin k → Fin 2), f (Fin.cons b.1 b.2) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ => Fin 2)).symm _ _ (fun b => by
        change f b = f (Fin.cons (b 0) (Fin.tail b))
        rw [Fin.cons_self_tail])
    _ = _ := by rw [Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem sum_fin_zero {R : Type*} [AddCommMonoid R] (f : (Fin 0 → Fin 2) → R) :
    (∑ b, f b) = f Fin.elim0 := Fintype.sum_unique f

private theorem update_comp_ones {n : ℕ} {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (i : Fin 4) (v : Fin 2) :
    Function.update (fun _ : Fin n => (1 : Fin 2)) (r i) v ∘ r =
      Function.update (fun _ : Fin 4 => (1 : Fin 2)) i v :=
  Function.update_comp_eq_of_injective _ hr _ _

private noncomputable def orJoint {n k : ℕ} (G : Graph (Fin n)) (e : Fin k ↪ Fin n) :
    (Fin n → Fin 2) → ℝ := fun x => ∏ i, orTable G e i x (x i)

private def atRoles (a b : Fin 2) : Fin 4 → Fin 2 := ![1, 1, a, b]

private theorem atRoles_update (a b : Fin 2) :
    Function.update (Function.update (fun _ : Fin 4 => (1 : Fin 2)) 2 a) 3 b =
      atRoles a b := by
  funext i
  fin_cases i <;> simp [atRoles]

private noncomputable def roleMargins {n : ℕ} (r : Fin 4 → Fin n)
    (p : (Fin n → Fin 2) → ℝ) (S : Finset (Fin 4)) (w : Fin 4 → Fin 2) : ℝ :=
  marg p (S.image r) (Function.extend r w (fun _ => 1))

private theorem roleMargins_orJoint {n k : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (e : Fin k ↪ Fin n) (L : Fin 4 → Finset (Fin k))
    (hL : ∀ i j, DirectedPath G (e j) (r i) ↔ j ∈ L i) :
    roleMargins r (orJoint G e) = seedMargin L := by
  funext S w
  unfold roleMargins orJoint
  rw [seedMargin_eq hG e r L hL, Function.extend_comp hr]

private noncomputable def atCond (m : Finset (Fin 4) → (Fin 4 → Fin 2) → ℝ)
    (S D : Finset (Fin 4)) (a b : Fin 2) : ℝ :=
  m (S ∪ D) (atRoles a b) / m D (atRoles a b)

private theorem atCond_eq {n : ℕ} {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (p : (Fin n → Fin 2) → ℝ) (S D : Finset (Fin 4)) (a b : Fin 2) :
    atCond (roleMargins r p) S D a b =
      cond p (S.image r) (D.image r)
        (Function.update (Function.update (fun _ => 1) (r 2) a) (r 3) b) := by
  let x := Function.update (Function.update (fun _ : Fin n => (1 : Fin 2)) (r 2) a) (r 3) b
  have hx : x ∘ r = atRoles a b := by
    rw [show x = _ from rfl, Function.update_comp_eq_of_injective _ hr, update_comp_ones hr,
      atRoles_update]
  have eq (U : Finset (Fin 4)) :
      roleMargins r p U (atRoles a b) = marg p (U.image r) x := by
    unfold roleMargins
    apply marg_congr
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_image.mp hi
    rw [Function.Injective.extend_apply hr, ← hx]
    rfl
  rw [atCond, eq, eq, image_union]
  rfl

private noncomputable def outcomeContrast
    (m : Finset (Fin 4) → (Fin 4 → Fin 2) → ℝ) : ℝ :=
  atCond m {1} {0, 2} 0 1 - atCond m {1} {0, 2} 1 1

private noncomputable def weightContrast
    (m : Finset (Fin 4) → (Fin 4 → Fin 2) → ℝ) : ℝ :=
  (∑ b : Fin 2, atCond m {2} {3} 0 b * atCond m {3} {0} 1 b) -
    atCond m {2} {0} 0 1

private noncomputable def effectContrast
    (m : Finset (Fin 4) → (Fin 4 → Fin 2) → ℝ) : ℝ :=
  (∑ a : Fin 2, (∑ b : Fin 2, atCond m {2} {3} a b * atCond m {3} {0} 1 b) *
    atCond m {1} {0, 2} a 1) - m {1} (atRoles 1 1)

private theorem outcomeContrast_eq {n : ℕ} {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (p : (Fin n → Fin 2) → ℝ) :
    outcomeContrast (roleMargins r p) =
      cond p {r 1} {r 0, r 2} (Function.update (fun _ => 1) (r 2) 0) -
      cond p {r 1} {r 0, r 2} (Function.update (fun _ => 1) (r 2) 1) := by
  have he (a : Fin 2) :
      atCond (roleMargins r p) {1} {0, 2} a 1 =
      cond p {r 1} {r 0, r 2} (Function.update (fun _ => 1) (r 2) a) := by
    rw [atCond_eq hr]
    simp only [image_insert, image_singleton]
    apply cond_congr
    intro i hi
    apply Function.update_of_ne
    simp only [mem_union, mem_insert, mem_singleton] at hi
    rcases hi with (rfl | rfl | rfl) <;> exact hr.ne (by decide)
  simp [outcomeContrast, he]

private theorem bConditional_eq {n : ℕ} {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (p : (Fin n → Fin 2) → ℝ) (b : Fin 2) :
    atCond (roleMargins r p) {3} {0} 1 b =
      cond p {r 3} {r 0} (Function.update (fun _ => 1) (r 3) b) := by
  simp [atCond_eq hr, Function.update_eq_self]

private theorem weightContrast_eq {n : ℕ} {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (p : (Fin n → Fin 2) → ℝ) :
    weightContrast (roleMargins r p) =
      transportedA r p (fun _ => 1) 0 -
        cond p {r 2} {r 0} (Function.update (fun _ => 1) (r 2) 0) := by
  have he : atCond (roleMargins r p) {2} {0} 0 1 =
      cond p {r 2} {r 0} (Function.update (fun _ => 1) (r 2) 0) := by
    rw [atCond_eq hr]
    simp only [image_singleton]
    apply cond_congr
    intro i hi
    apply Function.update_of_ne
    simp only [mem_union, mem_singleton] at hi
    rcases hi with rfl | rfl <;> exact hr.ne (by decide)
  simp [weightContrast, transportedA, he, bConditional_eq hr, atCond_eq hr]

private theorem effectContrast_eq {n : ℕ} {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (p : (Fin n → Fin 2) → ℝ) :
    effectContrast (roleMargins r p) =
      (F.map r).eval p (fun _ => 1) - marg p {r 1} (fun _ => 1) := by
  have he (a : Fin 2) :
      atCond (roleMargins r p) {1} {0, 2} a 1 =
      cond p {r 1} {r 0, r 2} (Function.update (fun _ => 1) (r 2) a) := by
    rw [atCond_eq hr]
    simp only [image_insert, image_singleton]
    apply cond_congr
    intro i hi
    apply Function.update_of_ne
    simp only [mem_union, mem_insert, mem_singleton] at hi
    rcases hi with (rfl | rfl | rfl) <;> exact hr.ne (by decide)
  have hm : roleMargins r p {1} (atRoles 1 1) = marg p {r 1} (fun _ => 1) := by
    unfold roleMargins
    rw [image_singleton]
    apply marg_congr
    intro i hi
    rw [mem_singleton.mp hi, Function.Injective.extend_apply hr]
    rfl
  rw [eval_as_transportedA hr]
  simp [effectContrast, he, hm, bConditional_eq hr, transportedA, atCond_eq hr]

open Filter Topology in
/-- Mixing each table with a uniform table preserves any nonzero continuous
contrast for some strictly positive mixing parameter. -/
private theorem or_table_witness {n k : ℕ} {G : Graph (Fin n)} (e : Fin k ↪ Fin n)
    (f : ((Fin n → Fin 2) → ℝ) → ℝ)
    (hc : ContinuousAt f (orJoint G e)) (hne : f (orJoint G e) ≠ 0) :
    ∃ M : Model G (fun _ => Fin 2), f M.joint ≠ 0 := by
  classical
  let q (s : ℝ) (i : Fin n) (x : Fin n → Fin 2) (v : Fin 2) :=
    (1 - s) * orTable G e i x v + s / 2
  let p (s : ℝ) (x : Fin n → Fin 2) := ∏ i, q s i x (x i)
  have hp : Continuous p := continuous_pi fun w =>
    continuous_table_joint q (fun i x v => by unfold q; fun_prop) univ w
  have h0 : p 0 = orJoint G e := by funext x; simp [p, q, orJoint]
  have hf : ContinuousAt (f ∘ p) (0 : ℝ) := hc.comp_of_eq hp.continuousAt h0
  let L : Filter ℝ := 𝓝[Set.Ioo (0 : ℝ) 1] 0
  have : L.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact ⟨le_rfl, zero_le_one⟩)
  have he : ∀ᶠ s in L, f (p s) ≠ 0 := by
    have ht : Tendsto (f ∘ p) L (𝓝 ((f ∘ p) 0)) :=
      hf.tendsto.mono_left nhdsWithin_le_nhds
    have ho : {v : ℝ | v ≠ 0} ∈ 𝓝 ((f ∘ p) 0) := by
      apply IsOpen.mem_nhds isOpen_ne
      simpa [Function.comp_def, h0] using hne
    exact ht.eventually ho
  have hm : ∀ᶠ s in L, s ∈ Set.Ioo (0 : ℝ) 1 := self_mem_nhdsWithin
  obtain ⟨s, hs, hfs⟩ := (hm.and he).exists
  let M : Model G (fun _ => Fin 2) := {
    cpt := q s
    local_ i x x' h := by simp [q, orTable_local G e i x x' h]
    pos i x v := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hs.2.le) (orTable_nonneg G e i x v))
      (div_pos hs.1 (by norm_num))
    norm i x := by
      rw [show (∑ v, q s i x v) = (1 - s) * (∑ v, orTable G e i x v) + s by
        simp only [q, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin]
        ring, orTable_norm]
      ring }
  exact ⟨M, hfs⟩

private theorem roleMargins_continuous {n : ℕ} (r : Fin 4 → Fin n)
    (S : Finset (Fin 4)) (w : Fin 4 → Fin 2) :
    Continuous (fun p => roleMargins r p S w) := by
  unfold roleMargins
  unfold marg
  exact continuous_finsetSum _ fun x _ => continuous_apply x

private theorem atCond_continuousAt {n : ℕ} (r : Fin 4 → Fin n)
    (p : (Fin n → Fin 2) → ℝ) (S D : Finset (Fin 4)) (a b : Fin 2)
    (hd : roleMargins r p D (atRoles a b) ≠ 0) :
    ContinuousAt (fun q => atCond (roleMargins r q) S D a b) p :=
  (roleMargins_continuous r _ _).continuousAt.div
    (roleMargins_continuous r _ _).continuousAt hd

private theorem outcomeContrast_continuousAt {n : ℕ} (r : Fin 4 → Fin n)
    (p : (Fin n → Fin 2) → ℝ) (hy : ∀ a, roleMargins r p {0, 2} (atRoles a 1) ≠ 0) :
    ContinuousAt (fun q => outcomeContrast (roleMargins r q)) p :=
  (atCond_continuousAt r p _ _ _ _ (hy 0)).sub (atCond_continuousAt r p _ _ _ _ (hy 1))

private theorem weightContrast_continuousAt {n : ℕ} {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (p : (Fin n → Fin 2) → ℝ) (hb : ∀ b, roleMargins r p {3} (atRoles 0 b) ≠ 0)
    (ht : roleMargins r p {0} (atRoles 0 1) ≠ 0) :
    ContinuousAt (fun q => weightContrast (roleMargins r q)) p := by
  have hsame (b : Fin 2) : roleMargins r p {0} (atRoles 1 b) =
      roleMargins r p {0} (atRoles 0 1) := by
    unfold roleMargins
    apply marg_congr
    intro i hi
    rw [image_singleton, mem_singleton] at hi
    rw [hi]
    rw [Function.Injective.extend_apply hr, Function.Injective.extend_apply hr]
    rfl
  unfold weightContrast
  apply ContinuousAt.sub _ (atCond_continuousAt r p _ _ _ _ ht)
  simp only [Fin.sum_univ_two]
  have hc (b : Fin 2) := (atCond_continuousAt r p {2} {3} 0 b (hb b)).mul
    (atCond_continuousAt r p {3} {0} 1 b ((hsame b).trans_ne ht))
  exact (hc 0).add (hc 1)

private theorem roleMargins_same {n : ℕ} {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (p : (Fin n → Fin 2) → ℝ) (S : Finset (Fin 4)) (w w' : Fin 4 → Fin 2)
    (h : ∀ i ∈ S, w i = w' i) : roleMargins r p S w = roleMargins r p S w' := by
  unfold roleMargins
  apply marg_congr
  intro i hi
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
  rw [Function.Injective.extend_apply hr, Function.Injective.extend_apply hr]
  exact h j hj

private theorem effectContrast_continuousAt {n : ℕ} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (p : (Fin n → Fin 2) → ℝ)
    (hy : ∀ a, roleMargins r p {0, 2} (atRoles a 1) ≠ 0)
    (hb : ∀ b, roleMargins r p {3} (atRoles 0 b) ≠ 0)
    (ht : roleMargins r p {0} (atRoles 0 1) ≠ 0) :
    ContinuousAt (fun q => effectContrast (roleMargins r q)) p := by
  have hc (a b : Fin 2) :
      ContinuousAt (fun q => atCond (roleMargins r q) {2} {3} a b *
        atCond (roleMargins r q) {3} {0} 1 b) p := by
    apply ContinuousAt.mul
    · apply atCond_continuousAt
      rw [roleMargins_same hr p {3} (atRoles a b) (atRoles 0 b) (by simp [atRoles])]
      exact hb b
    · apply atCond_continuousAt
      rw [roleMargins_same hr p {0} (atRoles 1 b) (atRoles 0 1) (by simp [atRoles])]
      exact ht
  have ha (a : Fin 2) := ((hc a 0).add (hc a 1)).mul
    (atCond_continuousAt r p {1} {0, 2} a 1 (hy a))
  simp only [effectContrast, Fin.sum_univ_two]
  exact ((ha 0).add (ha 1)).sub (roleMargins_continuous r _ _).continuousAt

private theorem effect_eq_marginal_no_outgoing {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {t y : Fin n} (hy : y ≠ t) (ht : ∀ i, t ∉ G i)
    (M : Model G (fun _ => Fin 2)) (x : Fin n → Fin 2) :
    M.effect t y x = marg M.joint {y} x := by
  classical
  let S := univ.erase t
  have hS : ∀ i ∈ S, G i ⊆ S := by
    intro i _ j hj
    exact mem_erase.mpr ⟨fun e => ht i (e ▸ hj), mem_univ j⟩
  have hys : {y} ⊆ S := by simp [S, hy]
  have dis : Disjoint {t} S := by simp [S]
  unfold Model.effect
  rw [marg_sum_restricted _ x hys, marg_sum_restricted M.joint x hys]
  apply sum_congr rfl
  intro w _
  rw [marg_do_closed hG M dis hS, marg_obs_closed hG M hS]

private theorem acyclic_sub {n : ℕ} {G H : Graph (Fin n)} (hs : G.Sub H)
    (hH : Acyclic H) : Acyclic G := by
  obtain ⟨rank, h⟩ := hH
  exact ⟨rank, fun i j hj => h i j (hs i hj)⟩

private theorem under_subgraph {n : ℕ} (G : Graph (Fin n)) (t : Fin n) :
    (under G {t}).Sub G := fun _ _ h => (mem_sdiff.mp h).1

private theorem isolate_subgraph {n : ℕ} (G : Graph (Fin n)) (t : Fin n) :
    (under (bar G {t}) {t, t}).Sub (under G {t}) := by
  intro i j hj
  by_cases h : i = t
  · simp [under, bar, h] at hj
  · simpa [under, bar, h] using hj

private theorem under_no_outgoing {n : ℕ} (G : Graph (Fin n)) (t i : Fin n) :
    t ∉ under G {t} i := by simp [under]

private theorem path_no_outgoing {n : ℕ} {G : Graph (Fin n)} {t i : Fin n}
    (hcut : ∀ v, t ∉ G v) (hi : t ≠ i) : ¬ DirectedPath G t i := by
  intro h
  rcases h.cases_head with he | ⟨j, hj, _⟩
  · exact hi he
  · exact hcut j hj

private theorem path_in_under {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G) (t : Fin n)
    {i j : Fin n} (hp : DirectedPath G i j) :
    DirectedPath (under G {t}) i j ∨ (t ≠ j ∧ DirectedPath G t j) := by
  obtain ⟨rank, hRank⟩ := hG
  induction hp with
  | refl => exact Or.inl .refl
  | @tail u v hu huv ih =>
    by_cases e : u = t
    · subst u
      exact Or.inr ⟨(hRank _ _ huv).ne ∘ congrArg rank, .single huv⟩
    · rcases ih with hu' | ⟨_, ht⟩
      · exact Or.inl (hu'.tail (mem_sdiff.mpr ⟨huv, by simpa using e⟩))
      · exact Or.inr ⟨((path_rank hRank ht).trans_lt (hRank _ _ huv)).ne ∘ congrArg rank,
          ht.tail huv⟩

private def pairSeeds {n : ℕ} (u v : Fin n) (h : u ≠ v) : Fin 2 ↪ Fin n :=
  ⟨![u, v], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private def tripleSeeds {n : ℕ} (u v w : Fin n) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    Fin 3 ↪ Fin n :=
  ⟨![u, v, w], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private theorem pairSeeds_zero {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    pairSeeds u v h 0 = u := rfl

private theorem pairSeeds_one {n : ℕ} (u v : Fin n) (h : u ≠ v) :
    pairSeeds u v h 1 = v := rfl

private theorem tripleSeeds_zero {n : ℕ} (u v w : Fin n) (h : u ≠ v) (h' : u ≠ w) (h'' : v ≠ w) :
    tripleSeeds u v w h h' h'' 0 = u := rfl

private theorem tripleSeeds_one {n : ℕ} (u v w : Fin n) (h : u ≠ v) (h' : u ≠ w) (h'' : v ≠ w) :
    tripleSeeds u v w h h' h'' 1 = v := rfl

private theorem tripleSeeds_two {n : ℕ} (u v w : Fin n) (h : u ≠ v) (h' : u ≠ w) (h'' : v ≠ w) :
    tripleSeeds u v w h h' h'' 2 = w := rfl

private theorem cons_at_two (a : Fin 2) (p : Fin 2 → Fin 2) :
    Fin.cons (α := fun _ : Fin 3 => Fin 2) a p 2 = p 1 := rfl

private theorem outcomes_numeric (D : Finset (Fin 2)) :
    let L : Fin 4 → Finset (Fin 2) := ![{1}, {0}, {0}, D]
    (∀ a, seedMargin L {0, 2} (atRoles a 1) ≠ 0) ∧
      outcomeContrast (seedMargin L) ≠ 0 := by
  dsimp only
  constructor
  · intro a
    fin_cases a <;>
      norm_num [seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two, Finset.mem_singleton]
  · norm_num [outcomeContrast, atCond, seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero,
      Finset.mem_singleton, Finset.union_insert]

private theorem weights_copy_numeric (D : Finset (Fin 2)) :
    let L : Fin 4 → Finset (Fin 2) := ![{0}, D, {0}, {1}]
    (∀ b, seedMargin L {3} (atRoles 0 b) ≠ 0) ∧
      seedMargin L {0} (atRoles 0 1) ≠ 0 ∧ weightContrast (seedMargin L) ≠ 0 := by
  dsimp only
  refine ⟨fun b => ?_, ?_, ?_⟩
  · fin_cases b <;>
      norm_num [seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two, Finset.mem_singleton]
  · norm_num [seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two, Finset.mem_singleton]
  · norm_num [weightContrast, atCond, seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two,
      Fin.sum_univ_two, Finset.mem_singleton, Finset.union_insert]

private theorem weights_collider_numeric (D : Finset (Fin 2)) :
    let L : Fin 4 → Finset (Fin 2) := ![{1}, D, {0}, {0, 1}]
    (∀ b, seedMargin L {3} (atRoles 0 b) ≠ 0) ∧
      seedMargin L {0} (atRoles 0 1) ≠ 0 ∧ weightContrast (seedMargin L) ≠ 0 := by
  dsimp only
  refine ⟨fun b => ?_, ?_, ?_⟩
  · fin_cases b <;>
      norm_num [seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two, Finset.mem_singleton]
  · norm_num [seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two, Finset.mem_singleton]
  · norm_num [weightContrast, atCond, seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two,
      Fin.sum_univ_two, Finset.mem_singleton, Finset.union_insert]

private theorem effects_A_to_T_numeric :
    let L : Fin 4 → Finset (Fin 3) := ![{0, 1, 2}, {0}, {0, 1}, {1}]
    (∀ a, seedMargin L {0, 2} (atRoles a 1) ≠ 0) ∧
      (∀ b, seedMargin L {3} (atRoles 0 b) ≠ 0) ∧
        seedMargin L {0} (atRoles 0 1) ≠ 0 ∧ effectContrast (seedMargin L) ≠ 0 := by
  dsimp only
  refine ⟨fun a => ?_, fun b => ?_, ?_, ?_⟩
  · fin_cases a <;>
      norm_num [seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two, Finset.mem_singleton]
  · fin_cases b <;>
      norm_num [seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two, Finset.mem_singleton]
  · norm_num [seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two, Finset.mem_singleton]
  · norm_num [effectContrast, atCond, seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two,
      Fin.sum_univ_two, Finset.mem_singleton, Finset.union_insert]

private theorem effects_A_to_Y_numeric :
    let L : Fin 4 → Finset (Fin 3) := ![{0, 2}, {0, 1}, {0, 1}, {1, 2}]
    (∀ a, seedMargin L {0, 2} (atRoles a 1) ≠ 0) ∧
      (∀ b, seedMargin L {3} (atRoles 0 b) ≠ 0) ∧
        seedMargin L {0} (atRoles 0 1) ≠ 0 ∧ effectContrast (seedMargin L) ≠ 0 := by
  dsimp only
  refine ⟨fun a => ?_, fun b => ?_, ?_, ?_⟩
  · fin_cases a <;>
      norm_num [seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two, Finset.mem_singleton]
  · fin_cases b <;>
      norm_num [seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two, Finset.mem_singleton]
  · norm_num [seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two, Finset.mem_singleton]
  · norm_num [effectContrast, atCond, seedMargin, maskValue, atRoles, sum_fin_cons, sum_fin_zero, cons_at_two,
      Fin.sum_univ_two, Finset.mem_singleton, Finset.union_insert]

private theorem outcome_witness {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hG : Acyclic G) (hr : Function.Injective r)
    (hyt : DSep (under G {r 0}) {r 1} {r 0} ∅)
    (hya : ¬ DSep G {r 1} {r 2} {r 0}) :
    ∃ M : Model G (fun _ => Fin 2), outcomeContrast (roleMargins r M.joint) ≠ 0 := by
  classical
  let H := under G {r 0}
  have hs : H.Sub G := under_subgraph G (r 0)
  obtain ⟨u, huy, hua⟩ := source_of_outcome_dependence_with_backdoor_separation hr hyt hya
  change DirectedPath H u (r 1) at huy
  change DirectedPath H u (r 2) at hua
  have hut : ¬ DirectedPath H u (r 0) := no_common_ancestor_of_sep hyt u huy
  have hty : ¬ DirectedPath H (r 0) (r 1) :=
    path_no_outgoing (under_no_outgoing G _) (hr.ne (by decide))
  have hta : ¬ DirectedPath H (r 0) (r 2) :=
    path_no_outgoing (under_no_outgoing G _) (hr.ne (by decide))
  let e := pairSeeds u (r 0) (fun he => hut (he ▸ .refl))
  let D := (univ : Finset (Fin 2)).filter (fun j => DirectedPath H (e j) (r 3))
  let L : Fin 4 → Finset (Fin 2) := ![{1}, {0}, {0}, D]
  have hL (i j) : DirectedPath H (e j) (r i) ↔ j ∈ L i := by
    fin_cases i
    · fin_cases j <;> simp [e, pairSeeds_zero, pairSeeds_one, L, hut, show DirectedPath H (r 0) (r 0) from .refl]
    · fin_cases j <;> simp [e, pairSeeds_zero, pairSeeds_one, L, huy, hty]
    · fin_cases j <;> simp [e, pairSeeds_zero, pairSeeds_one, L, hua, hta]
    · simp [L, D]
  have hm := roleMargins_orJoint (acyclic_sub hs hG) hr e L hL
  obtain ⟨hy, hbad⟩ := outcomes_numeric D
  obtain ⟨M, hM⟩ := or_table_witness e (fun p => outcomeContrast (roleMargins r p))
    (outcomeContrast_continuousAt r _ (by rw [hm]; exact hy)) (by rwa [hm])
  exact ⟨M.lift hs, hM⟩

private theorem weight_witness_from_mask {n k : ℕ} {G H : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hs : H.Sub G) (hG : Acyclic G) (hr : Function.Injective r)
    (e : Fin k ↪ Fin n) (L : Fin 4 → Finset (Fin k))
    (hL : ∀ i j, DirectedPath H (e j) (r i) ↔ j ∈ L i)
    (hb : ∀ b, seedMargin L {3} (atRoles 0 b) ≠ 0)
    (ht : seedMargin L {0} (atRoles 0 1) ≠ 0)
    (hbad : weightContrast (seedMargin L) ≠ 0) :
    ∃ M : Model G (fun _ => Fin 2), weightContrast (roleMargins r M.joint) ≠ 0 := by
  have hm := roleMargins_orJoint (acyclic_sub hs hG) hr e L hL
  obtain ⟨M, hM⟩ := or_table_witness e (fun p => weightContrast (roleMargins r p))
    (weightContrast_continuousAt hr _ (by rwa [hm]) (by rwa [hm])) (by rwa [hm])
  exact ⟨M.lift hs, hM⟩

private theorem weight_witness {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hG : Acyclic G) (hr : Function.Injective r)
    (hat : ¬ DSep G {r 2} {r 0} {r 3}) :
    ∃ M : Model G (fun _ => Fin 2), weightContrast (roleMargins r M.joint) ≠ 0 := by
  classical
  let b := r 3
  let H := under G {b}
  let J := under (bar G {b}) {b, b}
  have hs : H.Sub G := under_subgraph G b
  have hjs : J.Sub H := isolate_subgraph G b
  by_cases h : ∃ u, DirectedPath J u (r 2) ∧ DirectedPath J u (r 0)
  · obtain ⟨u, hua, hut⟩ := h
    have hn (i : Fin n) : b ∉ J i := fun hi => under_no_outgoing G b i (hjs i hi)
    have hba : ¬ DirectedPath J b (r 2) := path_no_outgoing hn (hr.ne (by decide))
    have hbt : ¬ DirectedPath J b (r 0) := path_no_outgoing hn (hr.ne (by decide))
    have hub : ¬ DirectedPath J u b := by
      intro p
      rcases p.cases_tail with he | ⟨j, _, hj⟩
      · exact hba (he ▸ hua)
      · simp [J, bar, under] at hj
    let e := pairSeeds u b (fun he => hub (he ▸ .refl))
    let D := (univ : Finset (Fin 2)).filter (fun j => DirectedPath J (e j) (r 1))
    let L : Fin 4 → Finset (Fin 2) := ![{0}, D, {0}, {1}]
    have hL (i j) : DirectedPath J (e j) (r i) ↔ j ∈ L i := by
      fin_cases i
      · fin_cases j <;> simp [e, pairSeeds_zero, pairSeeds_one, L, hut, hbt]
      · simp [L, D]
      · fin_cases j <;> simp [e, pairSeeds_zero, pairSeeds_one, L, hua, hba]
      · fin_cases j <;> simp [e, pairSeeds_zero, pairSeeds_one, L, show ¬ DirectedPath J u (r 3) from hub,
          show DirectedPath J b (r 3) from .refl]
    obtain ⟨hb, ht, hbad⟩ := weights_copy_numeric D
    exact weight_witness_from_mask (fun i _ hj => hs i (hjs i hj)) hG hr e L hL hb ht hbad
  · push Not at h
    have hsep : ¬ DSep H {r 2} {r 0} {b} := fun he => hat ((sep_conditioned_cut G _ _ _).mp he)
    have ea : ∃ u, DirectedPath J u (r 2) ∧ DirectedPath H u b := by
      by_contra! he
      exact hsep (sep_under_of_no_ancestor_bridge G b (r 2) (r 0) b (hr.ne (by decide)) h he)
    have et : ∃ v, DirectedPath J v (r 0) ∧ DirectedPath H v b := by
      by_contra! he
      exact hsep (sep_under_of_no_ancestor_bridge G b (r 0) (r 2) b (hr.ne (by decide))
        (fun i ht ha => h i ha ht) he).symm
    obtain ⟨u, hua, hub⟩ := ea
    obtain ⟨v, hvt, hvb⟩ := et
    have hut : ¬ DirectedPath H u (r 0) :=
      fun hp => h u hua (isolate_already_cut G b u _ (hr.ne (by decide)) hp)
    have hva : ¬ DirectedPath H v (r 2) :=
      fun hp => h v (isolate_already_cut G b v _ (hr.ne (by decide)) hp) hvt
    let e := pairSeeds u v (fun he => h v (he ▸ hua) hvt)
    let D := (univ : Finset (Fin 2)).filter (fun j => DirectedPath H (e j) (r 1))
    let L : Fin 4 → Finset (Fin 2) := ![{1}, D, {0}, {0, 1}]
    have hL (i j) : DirectedPath H (e j) (r i) ↔ j ∈ L i := by
      fin_cases i
      · fin_cases j <;> simp [e, pairSeeds_zero, pairSeeds_one, L, hut, path_sub hjs hvt]
      · simp [L, D]
      · fin_cases j <;> simp [e, pairSeeds_zero, pairSeeds_one, L, path_sub hjs hua, hva]
      · fin_cases j <;> simp [e, pairSeeds_zero, pairSeeds_one, L, show DirectedPath H u (r 3) from hub,
          show DirectedPath H v (r 3) from hvb]
    obtain ⟨hb, ht, hbad⟩ := weights_collider_numeric D
    exact weight_witness_from_mask hs hG hr e L hL hb ht hbad

/-- When the marginal back-door separation holds, the two failed conditional
separations give nonzero outcome and weight contrasts. Table interpolation
makes them nonzero in a single positive binary model. -/
private theorem first_obstruction {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hG : Acyclic G) (hr : Function.Injective r)
    (hyt : DSep (under G {r 0}) {r 1} {r 0} ∅)
    (hya : ¬ DSep G {r 1} {r 2} {r 0}) (hat : ¬ DSep G {r 2} {r 0} {r 3}) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  intro hv
  obtain ⟨M, hM⟩ := outcome_witness hG hr hyt hya
  obtain ⟨N, hN⟩ := weight_witness hG hr hat
  rw [outcomeContrast_eq hr, sub_ne_zero] at hM
  rw [weightContrast_eq hr, sub_ne_zero] at hN
  exact binary_two_contrasts hr (fun _ => 1)
    (fun K => effect_eq_observed_on_cut hG hyt K _) M N hM hN hv

private theorem invalid_from_effect_mask {n k : ℕ} {H G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hs : H.Sub G) (hG : Acyclic G) (hr : Function.Injective r) (hcut : ∀ i, r 0 ∉ H i)
    (e : Fin k ↪ Fin n) (L : Fin 4 → Finset (Fin k))
    (hL : ∀ i j, DirectedPath H (e j) (r i) ↔ j ∈ L i)
    (hy : ∀ a, seedMargin L {0, 2} (atRoles a 1) ≠ 0)
    (hb : ∀ b, seedMargin L {3} (atRoles 0 b) ≠ 0)
    (ht : seedMargin L {0} (atRoles 0 1) ≠ 0)
    (hbad : effectContrast (seedMargin L) ≠ 0) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  intro hv
  have hH := acyclic_sub hs hG
  have hm := roleMargins_orJoint hH hr e L hL
  obtain ⟨M, hM⟩ := or_table_witness e (fun p => effectContrast (roleMargins r p))
    (effectContrast_continuousAt hr _ (by rwa [hm]) (by rwa [hm]) (by rwa [hm]))
    (by rwa [hm])
  rw [effectContrast_eq hr, ← effect_eq_marginal_no_outgoing hH (hr.ne (by decide)) hcut,
    (hv (fun _ => 2)).anti hs M _, sub_self] at hM
  exact hM rfl

/-- When both marginal B connections hold, propagate independent bits from
the common ancestors. The countermodel depends on whether A reaches T or Y. -/
private theorem second_obstruction {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hG : Acyclic G) (hr : Function.Injective r)
    (hyt : ¬ DSep (under G {r 0}) {r 1} {r 0} ∅)
    (hab : ¬ DSep G {r 2} {r 3} ∅) (hbt : ¬ DSep G {r 3} {r 0} ∅) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  intro hv
  let H := under G {r 0}
  let J := under (bar G {r 2}) {r 0, r 2}
  have hs : H.Sub G := under_subgraph G (r 0)
  have cut := under_no_outgoing G (r 0)
  have htb : ¬ DirectedPath G (r 0) (r 3) :=
    fun hp => hyt (valid_separates_backdoor_of_treatment_ancestor_B hG hr hv hp)
  have htaG : ¬ DirectedPath G (r 0) (r 2) := by
    intro hp
    have hbar := valid_separates_bar_of_backdoor_dependence hG hr hv hyt
    have hpath : DirectedPath (bar G {r 0}) (r 0) (r 2) := by
      obtain ⟨rank, hRank⟩ := hG
      revert hp
      suffices ∀ i, DirectedPath G (r 0) i → DirectedPath (bar G {r 0}) (r 0) i from this _
      intro i p
      induction p with
      | refl => exact .refl
      | @tail u v hu huv ih =>
        have he : v ≠ r 0 :=
          Ne.symm (((path_rank hRank hu).trans_lt (hRank _ _ huv)).ne ∘ congrArg rank)
        exact ih.tail (by simpa [bar, he] using huv)
    exact no_common_ancestor_of_sep hbar (r 0) hpath .refl
  have hpathA {i : Fin n} (p : DirectedPath G i (r 2)) : DirectedPath H i (r 2) :=
    (path_in_under hG _ p).resolve_right fun hp => htaG hp.2
  have hpathB {i : Fin n} (p : DirectedPath G i (r 3)) : DirectedPath H i (r 3) :=
    (path_in_under hG _ p).resolve_right fun hp => htb hp.2
  have hpathT {i : Fin n} (p : DirectedPath G i (r 0)) : DirectedPath H i (r 0) :=
    (path_in_under hG _ p).resolve_right fun hp => hp.1 rfl
  have eYT : ∃ v, DirectedPath H v (r 1) ∧ DirectedPath H v (r 0) := by
    by_contra! hn
    exact hyt (sep_of_no_common_ancestor H _ _ hn)
  have eAB : ∃ u, DirectedPath H u (r 2) ∧ DirectedPath H u (r 3) := by
    by_contra! hn
    exact hab (sep_of_no_common_ancestor G _ _ fun i ha hb => hn i (hpathA ha) (hpathB hb))
  have eBT : ∃ w, DirectedPath H w (r 3) ∧ DirectedPath H w (r 0) := by
    by_contra! hn
    exact hbt (sep_of_no_common_ancestor G _ _ fun i hb ht => hn i (hpathB hb) (hpathT ht))
  obtain ⟨v, hvy, hvt⟩ := eYT
  obtain ⟨u, hua, hub⟩ := eAB
  have hvb : ¬ DirectedPath H v (r 3) :=
    fun hp => valid_no_backdoor_source_reaches_B hG hr hv v hvt hvy (path_sub hs hp)
  have hvu : v ≠ u := fun he => hvb (he.symm ▸ hub)
  have noB (i : Fin n) (ht : DirectedPath H i (r 0)) (hy : DirectedPath H i (r 1))
      (hb : DirectedPath H i (r 3)) : False :=
    valid_no_backdoor_source_reaches_B hG hr hv i ht hy (path_sub hs hb)
  have orientations : (DirectedPath H v (r 2) ∧ DirectedPath H (r 2) (r 0)) ∨
      (DirectedPath H v (r 2) ∧ DirectedPath H (r 2) (r 1)) := by
    rcases path_in_under_or_through G (r 0) (r 2) hvt with ht | ht
    · rcases path_in_under_or_through G (r 0) (r 2) hvy with hy | hy
      · exact (valid_no_common_after_isolating_A hG hr hv v hy ht).elim
      · exact Or.inr hy
    · exact Or.inl ht
  rcases orientations with ⟨hva, hat⟩ | ⟨hva, hay⟩
  · have hut := hua.trans hat
    have huy : ¬ DirectedPath H u (r 1) := fun hy => noB u hut hy hub
    have hty : ¬ DirectedPath H (r 0) (r 1) := path_no_outgoing cut (hr.ne (by decide))
    have hta : ¬ DirectedPath H (r 0) (r 2) := path_no_outgoing cut (hr.ne (by decide))
    have htb' : ¬ DirectedPath H (r 0) (r 3) := path_no_outgoing cut (hr.ne (by decide))
    let e := tripleSeeds v u (r 0) hvu (fun he => hty (he ▸ hvy)) (fun he => htb' (he ▸ hub))
    let L : Fin 4 → Finset (Fin 3) := ![{0, 1, 2}, {0}, {0, 1}, {1}]
    have hL (i j) : DirectedPath H (e j) (r i) ↔ j ∈ L i := by
      fin_cases i
      · fin_cases j <;> simp [e, tripleSeeds_zero, tripleSeeds_one, tripleSeeds_two, L, hvt, hut, show DirectedPath H (r 0) (r 0) from .refl]
      · fin_cases j <;> simp [e, tripleSeeds_zero, tripleSeeds_one, tripleSeeds_two, L, hvy, huy, hty]
      · fin_cases j <;> simp [e, tripleSeeds_zero, tripleSeeds_one, tripleSeeds_two, L, hva, hua, hta]
      · fin_cases j <;> simp [e, tripleSeeds_zero, tripleSeeds_one, tripleSeeds_two, L, hvb, hub, htb']
    obtain ⟨hy, hb, ht, hbad⟩ := effects_A_to_T_numeric
    exact invalid_from_effect_mask hs hG hr cut e L hL hy hb ht hbad hv
  · obtain ⟨w, hwb, hwt⟩ := eBT
    have huy := hua.trans hay
    have hut : ¬ DirectedPath H u (r 0) := fun ht => noB u ht huy hub
    have hwy : ¬ DirectedPath H w (r 1) := fun hy => noB w hwt hy hwb
    have hwa : ¬ DirectedPath H w (r 2) := fun ha => hwy (ha.trans hay)
    let e := tripleSeeds v u w hvu (fun he => hvb (he.symm ▸ hwb)) (fun he => hut (he.symm ▸ hwt))
    let L : Fin 4 → Finset (Fin 3) := ![{0, 2}, {0, 1}, {0, 1}, {1, 2}]
    have hL (i j) : DirectedPath H (e j) (r i) ↔ j ∈ L i := by
      fin_cases i
      · fin_cases j <;> simp [e, tripleSeeds_zero, tripleSeeds_one, tripleSeeds_two, L, hvt, hut, hwt]
      · fin_cases j <;> simp [e, tripleSeeds_zero, tripleSeeds_one, tripleSeeds_two, L, hvy, huy, hwy]
      · fin_cases j <;> simp [e, tripleSeeds_zero, tripleSeeds_one, tripleSeeds_two, L, hva, hua, hwa]
      · fin_cases j <;> simp [e, tripleSeeds_zero, tripleSeeds_one, tripleSeeds_two, L, hvb, hub, hwb]
    obtain ⟨hy, hb, ht, hbad⟩ := effects_A_to_Y_numeric
    exact invalid_from_effect_mask hs hG hr cut e L hL hy hb ht hbad hv


theorem necessary : Necessary F C := by
  apply necessary_of_two_obstructions
  · intro n G r
    exact first_obstruction
  · intro n G r
    exact second_obstruction


end IdTheory.Discovered.Shape03

example : IdTheory.Necessary IdTheory.Discovered.Shape03.F IdTheory.Discovered.Shape03.C :=
  IdTheory.Discovered.Shape03.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape03.F IdTheory.Discovered.Shape03.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape03.necessary

#print axioms IdTheory.Discovered.Shape03.necessary
