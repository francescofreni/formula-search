import IdTheory
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FunProp
import Mathlib.Data.ZMod.Basic

namespace IdTheory.Discovered.Shape10

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | t) P(b | t) P(y | a, b, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0}), (3, {0}), (1, {0, 2, 3})] }

/-- The criterion: (({Y} ⊥ {T} | {} in G[under T]) ∧ (({A} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {A} | {B, T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G))). -/
def C : Crit 4 := (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.or (.dsep ⟨[], []⟩ [1] [2] [3, 0]) (.dsep ⟨[], []⟩ [1] [3] [2, 0]))))
private def Via {n : ℕ} (G : Graph (Fin n)) :=
  Relation.ReflTransGen (fun i j => i ∈ G j)

private theorem iterate_mem_closed {α : Type*} [DecidableEq α]
    (f : Finset α → Finset α) (P : α → Prop)
    (hstep : ∀ S, (∀ i ∈ S, P i) → ∀ i ∈ f S, P i)
    (k : ℕ) (S : Finset α) (hS : ∀ i ∈ S, P i) :
    ∀ i ∈ f^[k] S, P i := by
  induction k with
  | zero => exact hS
  | succ k hk =>
    rw [Function.iterate_succ_apply']
    exact hstep _ hk

/-- A moral path between two marginally connected vertices implies a
common directed ancestor. -/
private theorem marginal_sep_of_no_fork {n : ℕ} (G : Graph (Fin n)) (x y : Fin n)
    (hne : ¬ ∃ i, Via G i x ∧ Via G i y) : DSep G {x} {y} ∅ := by
  have one (u v : Fin n) (h : ¬ ∃ i, Via G i u ∧ Via G i v) :
      DSepDir G {u} {v} ∅ := by
    let S : Finset (Fin n) := ancestors G ({u} ∪ {v} ∪ ∅)
    have hS : ∀ i ∈ S, Via G i u ∨ Via G i v := by
      apply iterate_mem_closed
      · intro U hU i hi
        simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi
        rcases hi with hi | hi
        · exact hU _ hi
        · obtain ⟨j, hj, hij⟩ := hi
          exact (hU j hj).imp (fun hju => hju.head hij) (fun hjv => hjv.head hij)
      · intro i hi
        rcases (show i = u ∨ i = v by simpa using hi) with rfl | rfl
        · exact Or.inl Relation.ReflTransGen.refl
        · exact Or.inr Relation.ReflTransGen.refl
    have hstep : ∀ U : Finset (Fin n), (∀ i ∈ U, Via G i u) →
        ∀ i ∈ addNeighbours G S ∅ U, Via G i u := by
      intro U hU j hj
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | hj
      · exact hU _ hj
      · obtain ⟨_, i, hi, hiS, hjS, hadj⟩ := hj
        have hiu := hU i hi
        have promote (c : Fin n) (hc : c ∈ S) (hic : i ∈ G c) : Via G c u :=
          (hS c hc).resolve_right (fun hcv => h ⟨i, hiu, hcv.head hic⟩)
        rcases hadj with hji | hij | ⟨c, hc, hic, hjc⟩
        · exact hiu.head hji
        · exact promote j hjS hij
        · exact (promote c hc hic).head hjc
    unfold DSepDir
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have hiv : i = v := by simpa using hj
    subst i
    apply h
    refine ⟨v, ?_, Relation.ReflTransGen.refl⟩
    exact iterate_mem_closed _ _ hstep _ _
      (fun j hj => by have : j = u := by simpa using hj
                      subst j; exact Relation.ReflTransGen.refl) _ hi
  exact ⟨one x y hne, one y x (fun ⟨i, hiy, hix⟩ => hne ⟨i, hix, hiy⟩)⟩


private theorem binary_copy_norm (m : ℕ) (hm : m = 2) (u : Fin m) (e : ℝ) :
    (∑ v : Fin m, if v.val = u.val then 1 - e else e) = 1 := by
  subst m
  rw [Fin.sum_univ_two]
  have hu : u = 0 ∨ u = 1 := by omega
  rcases hu with rfl | rfl <;> norm_num

private theorem forced_zero_cond {n : ℕ} {d : Fin n → ℕ}
    (P : (∀ i, Fin (d i)) → ℝ) (x : ∀ i, Fin (d i)) (L E : ℝ) (t : Fin n)
    (hL : 0 < L) (hE0 : 0 ≤ E) (hPx : L ≤ P x) (hP : ∀ z, 0 ≤ P z)
    (hE : (Fintype.card (∀ i, Fin (d i)) : ℝ) * E ≤ L / 8)
    (hsmall : ∀ u z, z t = x t → z u ≠ x u → P z ≤ E)
    (u : Fin n) (D : Finset (Fin n)) (ht : t ∈ D) :
    7 / 8 ≤ cond P {u} D x := by
  classical
  let K := fun z : ∀ i, Fin (d i) => ∀ i ∈ D, z i = x i
  let W : Finset (∀ i, Fin (d i)) := univ.filter K
  let R : ℝ := ∑ z ∈ W.filter (fun z => z u ≠ x u), P z
  have hdecomp : marg P ({u} ∪ D) x + R = marg P D x := by
    calc
      marg P ({u} ∪ D) x + R = (∑ z ∈ W.filter (fun z => z u = x u), P z) + R := by
        congr 1
        unfold marg
        apply sum_congr _ (fun _ _ => rfl)
        ext z
        simp [W, K, and_comm]
      _ = ∑ z ∈ W, P z := by
        simpa only [R] using (sum_filter_add_sum_filter_not W (fun z => z u = x u) P)
      _ = marg P D x := by
        unfold marg
        apply sum_congr _ (fun _ _ => rfl)
        ext z
        simp [W, K]
  have hden : L ≤ marg P D x := hPx.trans (single_le_sum (fun z _ => hP z) (by simp))
  have hR : R ≤ L / 8 := by
    let Q := W.filter (fun z => z u ≠ x u)
    have hs : ∑ z ∈ Q, P z ≤ ∑ z ∈ Q, E := by
      apply sum_le_sum
      intro z hz
      obtain ⟨hzD, hzu⟩ := mem_filter.mp hz
      exact hsmall u z ((mem_filter.mp hzD).2 t ht) hzu
    have hc : (Q.card : ℝ) ≤ (Fintype.card (∀ i, Fin (d i)) : ℝ) := by
      exact_mod_cast (Finset.card_le_univ Q)
    exact hs.trans (by simpa using (mul_le_mul_of_nonneg_right hc hE0).trans hE)
  rw [cond, le_div_iff₀ (hL.trans_le hden)]
  linarith

private theorem effect_half_by_flip {n : ℕ} {d : Fin n → ℕ}
    {G : Graph (Fin n)} (M : Model G fun i => Fin (d i)) (hG : Acyclic G)
    (t y : Fin n) (x : ∀ i, Fin (d i))
    (hy : d y = 2) (hxy : (x y).val = 0)
    (flip : (∀ i, Fin (d i)) → (∀ i, Fin (d i)))
    (hinv : Function.Involutive flip)
    (hyflip : ∀ z, (flip z) y = (z y).rev)
    (hpres : ∀ z, M.doJoint {t} x (flip z) = M.doJoint {t} x z) :
    M.effect t y x = 1 / 2 := by
  classical
  let P := M.doJoint {t} x
  let p := fun z : ∀ i, Fin (d i) => z y = x y
  have hswap : ∀ z, p z ↔ ¬ p (flip z) := by
    intro z
    have hval : ((flip z) y).val = 2 - ((z y).val + 1) := by
      rw [hyflip, Fin.val_rev]
      omega
    have hlt := (z y).isLt
    simp only [p, Fin.ext_iff, hxy, hval]
    omega
  have heq : ∑ z ∈ univ.filter p, P z = ∑ z ∈ univ.filter (fun z => ¬ p z), P z := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Fintype.sum_equiv (hinv.toPerm flip) _ _ (fun z => ?_)
    change (if p z then P z else 0) = if ¬ p (flip z) then P (flip z) else 0
    rw [show P (flip z) = P z from hpres z]
    simp only [← hswap]
  have htotal := sum_filter_add_sum_filter_not (univ : Finset (∀ i, Fin (d i))) p P
  rw [← heq, M.sum_doJoint hG] at htotal
  calc
    M.effect t y x = ∑ z ∈ univ.filter p, P z := by
      unfold Model.effect marg
      apply sum_congr _ (fun _ _ => rfl)
      ext z
      simp [p]
    _ = 1 / 2 := by linarith

/-- On the descendants of the common ancestor, use noisy binary copies
along a selected parent at each node. Every other node has one value. -/
private theorem not_valid_of_fork {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (fork : ∃ s, Via (under G {r 0}) s (r 0) ∧ Via (under G {r 0}) s (r 1)) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  obtain ⟨s, hsT, hsY⟩ := fork
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  have hty : t ≠ y := hr.ne (by decide)
  let H := under G {t}
  have no_t (i : Fin n) : t ∉ H i := by simp [H, under]
  obtain ⟨rk, hrk⟩ := hG
  have hsub : H.Sub G := fun _ _ hi => (mem_sdiff.mp hi).1
  have hH : Acyclic H := ⟨rk, fun i j hj => hrk i j (hsub i hj)⟩
  let S := fun i => Via H s i
  let active := fun i => S i ∧ i ≠ s
  have hp_exists : ∀ i, active i → ∃ j, S j ∧ j ∈ H i := by
    intro i hi
    exact hi.1.cases_tail.resolve_left hi.2
  let p := fun i => if h : active i then (hp_exists i h).choose else s
  have hp (i : Fin n) (hi : active i) : S (p i) ∧ p i ∈ H i := by
    simpa [p, hi] using (hp_exists i hi).choose_spec
  let d := fun i => if S i then 2 else 1
  have dpos (i : Fin n) : 0 < d i := by simp only [d]; split <;> decide
  have d2 (i : Fin n) (hi : S i) : d i = 2 := ite_eq_left hi
  let x : ∀ i, Fin (d i) := fun i => ⟨0, dpos i⟩
  let L : ℝ := (1 / 2) ^ n
  have hL : 0 < L := pow_pos (by norm_num) _
  have hL1 : L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  let N : ℝ := Fintype.card (∀ i, Fin (d i))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  let e : ℝ := L / (8 * (N + 1))
  have hNd : 0 < 8 * (N + 1) := by linarith
  have he0 : 0 < e := div_pos hL hNd
  have he2 : e ≤ 1 / 2 := by
    apply (div_le_iff₀ hNd).mpr
    linarith
  let table := fun (i : Fin n) (z : ∀ i, Fin (d i)) (v : Fin (d i)) =>
    if active i then (if v.val = (z (p i)).val then 1 - e else e) else (d i : ℝ)⁻¹
  let M : Model H (fun i => Fin (d i)) := {
    cpt := table
    local_ i z z' h := by
      funext v
      by_cases hi : active i
      · simp [table, hi, h (p i) (hp i hi).2]
      · simp [table, hi]
    pos i z v := by
      unfold table
      split_ifs
      · linarith
      · exact he0
      · exact inv_pos.mpr (Nat.cast_pos.mpr (dpos i))
    norm i z := by
      by_cases hi : active i
      · simp only [table, hi, ite_true]
        exact binary_copy_norm (d i) (d2 i hi.1)
          ⟨(z (p i)).val, by
            have hj := (z (p i)).isLt
            have h₁ := d2 (p i) (hp i hi).1
            have h₂ := d2 i hi.1
            omega⟩ e
      · simp only [table, hi, ite_false, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (dpos i)))
    }
  have htab_le (i : Fin n) (z : ∀ i, Fin (d i)) : M.cpt i z (z i) ≤ 1 := by
    change table i z (z i) ≤ 1
    unfold table
    split_ifs
    · linarith
    · linarith
    · exact inv_le_one_of_one_le₀ (by exact_mod_cast dpos i)
  have hPx : L ≤ M.joint x := by
    unfold Model.joint L
    have hprod : (∏ _i : Fin n, (1 / 2 : ℝ)) = (1 / 2) ^ n := by simp
    rw [← hprod]
    apply prod_le_prod₀ (fun _ _ => by norm_num)
    intro i _
    change 1 / 2 ≤ table i x (x i)
    by_cases hi : active i
    · simp only [table, hi, ite_true, x]
      linarith
    · simp only [table, hi, ite_false]
      unfold d
      split <;> norm_num
  have hsmall : ∀ u z, z t = x t → z u ≠ x u → M.joint z ≤ e := by
    intro u z hzt hzu
    have huS : S u := by
      by_contra hu
      have hlt := (z u).isLt
      have hd : d u = 1 := ite_eq_right hu
      apply hzu
      apply Fin.ext
      change (z u).val = 0
      omega
    have hbad : ∃ i, active i ∧ (z i).val ≠ (z (p i)).val := by
      by_contra! heq
      have hall : ∀ k i, rk i = k → S i → (z i).val = (z s).val := by
        intro k
        induction k using Nat.strong_induction_on with
        | ind k ih =>
          intro i hik hi
          by_cases his : i = s
          · exact congrArg (fun j => (z j).val) his
          · let ha : active i := ⟨hi, his⟩
            have hpk : rk (p i) < k := by
              have := hrk i (p i) (hsub i (hp i ha).2)
              omega
            exact (heq i ha).trans (ih _ hpk _ rfl (hp i ha).1)
      have hv := (hall _ _ rfl huS).trans (hall _ _ rfl hsT).symm
      apply hzu
      apply Fin.ext
      rw [hv, hzt]
    obtain ⟨i, hi, hzi⟩ := hbad
    have hti : M.cpt i z (z i) = e := by
      change table i z (z i) = e
      simp [table, hi, hzi]
    unfold Model.joint
    rw [← prod_erase_mul _ _ (mem_univ i), hti]
    exact mul_le_of_le_one_left he0.le
      (prod_le_one₀ (fun j _ => (M.pos j z (z j)).le) (fun j _ => htab_le j z))
  have hNE : N * e ≤ L / 8 := by
    change N * (L / (8 * (N + 1))) ≤ L / 8
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hNd).mpr
    linarith
  have hcond (i : Fin n) (D : Finset (Fin n)) (ht : t ∈ D) :
      7 / 8 ≤ cond M.joint {i} D x :=
    forced_zero_cond _ _ _ _ _ hL he0.le hPx
      (fun z => prod_nonneg (fun j _ => (M.pos j z (z j)).le)) hNE hsmall _ _ ht
  let flip := fun (z : ∀ i, Fin (d i)) i => if i = t then z i else (z i).rev
  have hflip : Function.Involutive flip := by
    intro z
    funext i
    by_cases hi : i = t <;> simp [flip, hi]
  have hpres (z : ∀ i, Fin (d i)) :
      M.doJoint {t} x (flip z) = M.doJoint {t} x z := by
    unfold Model.doJoint
    simp only [mem_singleton, forall_eq, flip, ite_true]
    split_ifs <;> try rfl
    apply prod_congr rfl
    intro i hi
    have hit : i ≠ t := by simpa using hi
    change table i (flip z) (flip z i) = table i z (z i)
    by_cases ha : active i
    · have hpt : p i ≠ t := fun h => no_t i (by simpa [h] using (hp i ha).2)
      have hcard := d2 i ha.1
      have hcardp := d2 (p i) (hp i ha).1
      have hval (j : Fin n) (hj : j ≠ t) (hj2 : d j = 2) :
          (flip z j).val = 2 - ((z j).val + 1) := by
        simp only [flip, hj, ite_false, Fin.val_rev]
        omega
      have heq : ((flip z i).val = (flip z (p i)).val) ↔ (z i).val = (z (p i)).val := by
        rw [hval i hit hcard, hval (p i) hpt hcardp]
        have hlti := (z i).isLt
        have hltp := (z (p i)).isLt
        omega
      simp [table, ha, heq]
    · simp [table, ha]
  have heffect : M.effect t y x = 1 / 2 :=
    effect_half_by_flip M hH t y x (d2 y hsY) rfl flip hflip
      (fun _ => ite_eq_right hty.symm) hpres
  intro hv
  have hvx := hv d (M.lift hsub) x
  change (F.map r).eval M.joint x = M.effect t y x at hvx
  have hcond_nonneg (i : Fin n) (D : Finset (Fin n)) (z : ∀ i, Fin (d i)) :
      0 ≤ cond M.joint {i} D z := by
    unfold cond marg Model.joint
    exact div_nonneg (sum_nonneg fun w _ => prod_nonneg fun j _ => (M.pos j w (w j)).le)
      (sum_nonneg fun w _ => prod_nonneg fun j _ => (M.pos j w (w j)).le)
  have hlower : (7 / 8 : ℝ) ^ 3 ≤ (F.map r).eval M.joint x := by
    calc
      (7 / 8 : ℝ) ^ 3 ≤ cond M.joint {a} {t} x * cond M.joint {b} {t} x *
          cond M.joint {y} {t, a, b} x := by
        rw [pow_succ, pow_two]
        exact mul_le_mul
          (mul_le_mul (hcond a _ (by simp)) (hcond b _ (by simp))
            (by norm_num) (hcond_nonneg a _ x))
          (hcond y _ (by simp)) (by norm_num) (mul_nonneg (hcond_nonneg a _ x) (hcond_nonneg b _ x))
      _ ≤ (F.map r).eval M.joint x := by
        simp only [F, Term.map, Term.eval, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, image_insert, image_singleton, mul_one, ← mul_assoc]
        apply single_le_sum (fun z _ => mul_nonneg
          (mul_nonneg (hcond_nonneg _ _ _) (hcond_nonneg _ _ _)) (hcond_nonneg _ _ _))
        simp
  rw [hvx, heffect] at hlower
  norm_num at hlower

/-- The first conjunct of the graphical criterion is necessary. -/
theorem necessary_marginal :
    ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ r : Fin 4 → Fin n, Function.Injective r →
        ValidAll G (F.map r) (r 0) (r 1) → DSep (under G {r 0}) {r 1} {r 0} ∅ := by
  intro n G hG r hr hv
  apply marginal_sep_of_no_fork
  exact fun ⟨s, hsY, hsT⟩ => not_valid_of_fork G hG r hr ⟨s, hsT, hsY⟩ hv


private theorem sum_off_mul_disjoint {n : ℕ} {d : Fin n → ℕ}
    (U W : Finset (Fin n)) (hUW : Disjoint U W) (x : ∀ i, Fin (d i))
    (f g : (∀ i, Fin (d i)) → ℝ)
    (hf : ∀ z z', (∀ i ∉ W, z i = z' i) → f z = f z')
    (hg : ∀ z z', (∀ i ∉ U, z i = z' i) → g z = g z') :
    (∑ z ∈ off (U ∪ W) x, f z * g z) =
      (∑ z ∈ off U x, f z) * (∑ z ∈ off W x, g z) := by
  classical
  let restrict := fun (S : Finset (Fin n)) (z : ∀ i, Fin (d i)) i =>
    if i ∈ S then z i else x i
  let merge := fun (p : (∀ i, Fin (d i)) × (∀ i, Fin (d i))) i =>
    if i ∈ U then p.1 i else p.2 i
  rw [sum_mul_sum, ← sum_product']
  refine sum_nbij' (fun z => (restrict U z, restrict W z)) merge ?_ ?_ ?_ ?_ ?_
  · intro z _
    simp only [mem_product, off, mem_filter, mem_univ, true_and]
    exact ⟨fun i hi => ite_eq_right hi, fun i hi => ite_eq_right hi⟩
  · intro p hp
    simp only [mem_product, off, mem_filter, mem_univ, true_and] at hp ⊢
    intro i hi
    have hu : i ∉ U := fun hh => hi (mem_union_left _ hh)
    exact (ite_eq_right hu).trans (hp.2 i (fun hh => hi (mem_union_right _ hh)))
  · intro z hz
    simp only [off, mem_filter, mem_univ, true_and] at hz
    funext i
    by_cases hi : i ∈ U
    · simp [merge, restrict, hi]
    · by_cases hw : i ∈ W
      · simp [merge, restrict, hi, hw]
      · simp [merge, restrict, hi, hw, hz i (by simp [hi, hw])]
  · intro p hp
    simp only [mem_product, off, mem_filter, mem_univ, true_and] at hp
    apply Prod.ext <;> funext i
    · by_cases hi : i ∈ U
      · simp [restrict, merge, hi]
      · simp [restrict, merge, hi, hp.1 i hi]
    · by_cases hw : i ∈ W
      · have hu : i ∉ U := fun hi => disjoint_left.mp hUW hi hw
        simp [restrict, merge, hu, hw]
      · simp [restrict, merge, hw, hp.2 i hw]
  · intro z hz
    simp only [off, mem_filter, mem_univ, true_and] at hz
    congr 1
    · apply hf
      intro i hi
      by_cases hu : i ∈ U
      · simp [restrict, hu]
      · simp [restrict, hu, hz i (by simp [hu, hi])]
    · apply hg
      intro i hi
      by_cases hw : i ∈ W
      · simp [restrict, hw]
      · simp [restrict, hw, hz i (by simp [hw, hi])]

/-- Marginalization can eliminate all tables outside a parent-closed set
of the free variables, while keeping an integrand that depends on the
retained and fixed variables. -/
private theorem sum_off_eliminate {n : ℕ} {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {G : Graph (Fin n)} (M : Model G V) (hG : Acyclic G)
    (x : ∀ i, V i) (U : Finset (Fin n))
    (f : (∀ i, V i) → ℝ)
    (R : Finset (Fin n)) (hRU : R ⊆ U)
    (hf : ∀ z z', (∀ i ∉ U \ R, z i = z' i) → f z = f z')
    (hR : ∀ i ∈ R, ∀ j ∈ G i, j ∈ U → j ∈ R) :
    (∑ z ∈ off U x, f z * ∏ i ∈ U, M.cpt i z (z i)) =
      ∑ z ∈ off R x, f z * ∏ i ∈ R, M.cpt i z (z i) := by
  classical
  obtain ⟨rk, hrk⟩ := hG
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases heq : U = R
    · subst U
      rfl
    have hex : (U \ R).Nonempty := by
      apply ne_empty_iff_nonempty.mp
      exact fun h => heq (Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hRU)
    obtain ⟨m, hm, hmax⟩ := (U \ R).exists_max_image rk hex
    have hmU : m ∈ U := (mem_sdiff.mp hm).1
    have hmR : m ∉ R := (mem_sdiff.mp hm).2
    have hchild : ∀ i ∈ U.erase m, m ∉ G i := by
      intro i hi hmi
      by_cases hiR : i ∈ R
      · exact hmR (hR i hiR m hmi hmU)
      · have hi' : i ∈ U \ R := mem_sdiff.mpr ⟨mem_of_mem_erase hi, hiR⟩
        exact (not_lt_of_ge (hmax i hi')) (hrk i m hmi)
    have hsum : (∑ z ∈ off U x, f z * ∏ i ∈ U, M.cpt i z (z i)) =
        ∑ z ∈ off (U.erase m) x, f z * ∏ i ∈ U.erase m, M.cpt i z (z i) := by
      conv_lhs => rw [← insert_erase hmU, sum_off_insert (notMem_erase m U)]
      apply sum_congr rfl
      intro z _
      calc
        (∑ v : V m, f (Function.update z m v) *
            ∏ i ∈ insert m (U.erase m),
              M.cpt i (Function.update z m v) (Function.update z m v i)) =
          (∑ v : V m, M.cpt m z v) * (f z * ∏ i ∈ U.erase m, M.cpt i z (z i)) := by
          rw [sum_mul]
          apply sum_congr rfl
          intro v _
          have hfv : f (Function.update z m v) = f z := hf _ _ fun i hi =>
            Function.update_of_ne (by rintro rfl; exact hi hm) .. 
          have hvm : M.cpt m (Function.update z m v) = M.cpt m z :=
            M.local_ m _ _ fun j hj =>
              Function.update_of_ne (fun h : j = m => lt_irrefl _ (hrk m m (h ▸ hj))) ..
          have hvi : ∀ i ∈ U.erase m,
              M.cpt i (Function.update z m v) (Function.update z m v i) =
                M.cpt i z (z i) := by
            intro i hi
            rw [Function.update_of_ne (ne_of_mem_erase hi)]
            exact congrFun (M.local_ i (Function.update z m v) z fun j hj =>
              Function.update_of_ne (fun h : j = m => hchild i hi (h ▸ hj)) ..) (z i)
          rw [hfv, prod_insert (notMem_erase m U), hvm, Function.update_self,
            prod_congr rfl hvi]
          ac_rfl
        _ = f z * ∏ i ∈ U.erase m, M.cpt i z (z i) := by rw [M.norm, one_mul]
    rw [hsum]
    exact ih _ (erase_ssubset hmU)
      (fun i hi => mem_erase.mpr ⟨fun he => hmR (he ▸ hi), hRU hi⟩)
      (fun z z' h => hf z z' fun i hi => h i (fun hi' =>
        hi (mem_sdiff.mpr ⟨mem_of_mem_erase (mem_sdiff.mp hi').1, (mem_sdiff.mp hi').2⟩)))
      (fun i hi j hj hjU => hR i hi j hj (mem_of_mem_erase hjU))


/-- The parent-closed groups relevant to the treatment likelihood and
outcome separate once the treatment coordinate is fixed. -/
private theorem cond_eq_effect_of_no_fork {n : ℕ} {d : Fin n → ℕ}
    {G : Graph (Fin n)} (M : Model G fun i => Fin (d i)) (hG : Acyclic G)
    (t y : Fin n) (x : ∀ i, Fin (d i))
    (hno : ¬ ∃ i, Via (under G {t}) i t ∧ Via (under G {t}) i y) :
    cond M.joint {y} {t} x = M.effect t y x := by
  classical
  let H := under G {t}
  let U : Finset (Fin n) := univ \ {t}
  let P := U.filter (fun i => Via H i t)
  let Q := U.filter (fun i => Via H i y)
  have hyt : y ≠ t := fun h => hno ⟨y, h ▸ Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  have hyQ : y ∈ Q := mem_filter.mpr ⟨by simpa [U], Relation.ReflTransGen.refl⟩
  have hPQ : Disjoint P Q := disjoint_left.mpr fun i hp hq =>
    hno ⟨i, (mem_filter.mp hp).2, (mem_filter.mp hq).2⟩
  have hPU : P ⊆ U := filter_subset _ _
  have hQU : Q ⊆ U := filter_subset _ _
  have hclosed (w : Fin n) (i : Fin n) (hi : i ∈ U.filter (fun j => Via H j w))
      (j : Fin n) (hj : j ∈ G i) (hjU : j ∈ U) : j ∈ U.filter (fun j => Via H j w) := by
    apply mem_filter.mpr
    refine ⟨hjU, (mem_filter.mp hi).2.head ?_⟩
    exact mem_sdiff.mpr ⟨hj, (mem_sdiff.mp hjU).2⟩
  let f := fun z : ∀ i, Fin (d i) => M.cpt t z (x t)
  let g := fun z : ∀ i, Fin (d i) => if z y = x y then (1 : ℝ) else 0
  let one := fun _ : ∀ i, Fin (d i) => (1 : ℝ)
  let pr := fun (K : Finset (Fin n)) (z : ∀ i, Fin (d i)) => ∏ i ∈ K, M.cpt i z (z i)
  let S := fun (K : Finset (Fin n)) (p : (∀ i, Fin (d i)) → ℝ) =>
    ∑ z ∈ off K x, p z * pr K z
  have hsplit (f' g' : (∀ i, Fin (d i)) → ℝ)
      (hf' : ∀ z z', (∀ i ∈ insert t P, z i = z' i) → f' z = f' z')
      (hg' : ∀ z z', (∀ i ∈ insert t Q, z i = z' i) → g' z = g' z') :
      S U (fun z => f' z * g' z) = S P f' * S Q g' := by
    have hR : ∀ i ∈ P ∪ Q, ∀ j ∈ G i, j ∈ U → j ∈ P ∪ Q := by
      intro i hi j hj hjU
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (hclosed t i hi j hj hjU)
      · exact mem_union_right _ (hclosed y i hi j hj hjU)
    have hp0 : ∀ i ∈ insert t P, i ∉ U \ (P ∪ Q) := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp [U]
      · exact fun hx => (mem_sdiff.mp hx).2 (mem_union_left _ hi)
    have hq0 : ∀ i ∈ insert t Q, i ∉ U \ (P ∪ Q) := by
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simp [U]
      · exact fun hx => (mem_sdiff.mp hx).2 (mem_union_right _ hi)
    have hlocal : ∀ z z' : ∀ i, Fin (d i),
        (∀ i ∉ U \ (P ∪ Q), z i = z' i) → f' z * g' z = f' z' * g' z' :=
      fun z z' h => by rw [hf' z z' fun i hi => h i (hp0 i hi),
        hg' z z' fun i hi => h i (hq0 i hi)]
    have hclosedP : ∀ i ∈ P, ∀ j ∈ G i, j ∈ insert t P := by
      intro i hi j hj
      by_cases hjt : j = t
      · exact mem_insert.mpr (Or.inl hjt)
      · exact mem_insert_of_mem (hclosed t i hi j hj (by simp [U, hjt]))
    have hclosedQ : ∀ i ∈ Q, ∀ j ∈ G i, j ∈ insert t Q := by
      intro i hi j hj
      by_cases hjt : j = t
      · exact mem_insert.mpr (Or.inl hjt)
      · exact mem_insert_of_mem (hclosed y i hi j hj (by simp [U, hjt]))
    have hread (R W : Finset (Fin n)) (hRW : Disjoint (insert t R) W)
        (hcl : ∀ i ∈ R, ∀ j ∈ G i, j ∈ insert t R)
        (k : (∀ i, Fin (d i)) → ℝ)
        (hk : ∀ z z', (∀ i ∈ insert t R, z i = z' i) → k z = k z')
        (z z' : ∀ i, Fin (d i)) (hz : ∀ i ∉ W, z i = z' i) :
        k z * pr R z = k z' * pr R z' := by
      have hzR : ∀ i ∈ insert t R, z i = z' i :=
        fun i hi => hz i (fun hw => disjoint_left.mp hRW hi hw)
      rw [hk _ _ hzR]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [M.local_ i z z' (fun j hj => hzR j (hcl i hi j hj)), hzR i (mem_insert_of_mem hi)]
    have hpq' : Disjoint (insert t P) Q := by
      rw [disjoint_insert_left]
      exact ⟨fun hi => by simpa [U] using hQU hi, hPQ⟩
    have hqp' : Disjoint (insert t Q) P := by
      rw [disjoint_insert_left]
      exact ⟨fun hi => by simpa [U] using hPU hi, hPQ.symm⟩
    calc
      _ = S (P ∪ Q) (fun z => f' z * g' z) :=
        sum_off_eliminate M hG x U _ (P ∪ Q) (union_subset hPU hQU) hlocal hR
      _ = ∑ z ∈ off (P ∪ Q) x, (f' z * pr P z) * (g' z * pr Q z) := by
        apply sum_congr rfl
        intro z _
        dsimp [pr]
        rw [prod_union hPQ]
        ac_rfl
      _ = _ := sum_off_mul_disjoint P Q hPQ x _ _ (hread P Q hpq' hclosedP _ hf')
        (hread Q P hqp' hclosedQ _ hg')
  have hf : ∀ z z', (∀ i ∈ insert t P, z i = z' i) → f z = f z' := by
    intro z z' heq
    have hp : ∀ j ∈ G t, j ∈ insert t P := by
      intro j hj
      by_cases hjt : j = t
      · exact mem_insert.mpr (Or.inl hjt)
      · apply mem_insert_of_mem
        exact mem_filter.mpr ⟨by simp [U, hjt], Relation.ReflTransGen.single
          (mem_sdiff.mpr ⟨hj, by simpa⟩)⟩
    exact congrFun (M.local_ t z z' fun j hj => heq j (hp j hj)) (x t)
  have hg : ∀ z z', (∀ i ∈ insert t Q, z i = z' i) → g z = g z' := by
    intro z z' hz
    unfold g
    rw [hz y (mem_insert_of_mem hyQ)]
  have hoff : ∀ z : ∀ i, Fin (d i), z ∈ off U x ↔ z t = x t := by
    intro z
    simp [off, U]
  have herase : univ.erase t = U := by ext i; simp [U]
  have obs : marg M.joint {t} x = S U (fun z => f z * one z) := by
    unfold marg S
    apply sum_congr
    · ext z
      simpa using (hoff z).symm
    · intro z hz
      have ht := (hoff z).mp hz
      simp only [Model.joint, f, one, mul_one, pr]
      have hprod := prod_erase_mul univ (fun i => M.cpt i z (z i)) (mem_univ t)
      rw [ht] at hprod
      rw [← hprod, herase, mul_comm]
  have obsY : marg M.joint ({y} ∪ {t}) x = S U (fun z => f z * g z) := by
    unfold marg S
    refine Eq.trans (b := ∑ z ∈ (off U x).filter (fun z => z y = x y), M.joint z)
      (sum_congr ?_ (fun _ _ => rfl)) ?_
    · ext z
      simp [hoff, and_comm]
    · rw [Finset.sum_filter]
      apply sum_congr rfl
      intro z hz
      have ht := (hoff z).mp hz
      by_cases hzy : z y = x y
      · simp only [hzy, ite_true, g, mul_one, f, pr, Model.joint]
        have hprod := prod_erase_mul univ (fun i => M.cpt i z (z i)) (mem_univ t)
        rw [ht] at hprod
        rw [← hprod, herase, mul_comm]
      · simp [g, hzy]
  have doY : M.effect t y x = S U (fun z => one z * g z) := by
    unfold Model.effect marg S
    rw [Finset.sum_filter]
    rw [show off U x = univ.filter (fun z => z t = x t) by ext z; simp [hoff]]
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases ht : z t = x t <;> by_cases hy : z y = x y <;>
      simp [Model.doJoint, pr, U, g, one, ht, hy]
  have doTotal : (1 : ℝ) = S U (fun z => one z * one z) := by
    rw [← M.sum_doJoint hG {t} x]
    unfold S
    rw [show off U x = univ.filter (fun z => z t = x t) by ext z; simp [hoff]]
    rw [Finset.sum_filter]
    apply sum_congr rfl
    intro z _
    by_cases ht : z t = x t <;> simp [Model.doJoint, U, pr, one, ht]
  have hpos : 0 < marg M.joint {t} x := marg_pos
    (fun z => prod_nonneg fun i _ => (M.pos i z (z i)).le) {t}
    (by exact prod_pos fun i _ => M.pos i x (x i))
  unfold cond
  apply (div_eq_iff hpos.ne').mpr
  rw [obs, obsY, doY]
  rw [hsplit _ _ hf hg, hsplit _ _ hf (fun _ _ _ => rfl),
    hsplit _ _ (fun _ _ _ => rfl) hg]
  have hone : S P one * S Q one = 1 := by
    rw [← hsplit _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
    exact doTotal.symm
  calc
    _ = (S P f * S Q g) * (S P one * S Q one) := by rw [hone, mul_one]
    _ = _ := by ring


/-- Validity forces the formula to agree with the observational conditional
on every positive finite model. -/
theorem necessary_observational_identity
    (n : ℕ) (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (d : Fin n → ℕ) (M : Model G fun i => Fin (d i)) (x : ∀ i, Fin (d i)) :
    (F.map r).eval M.joint x = cond M.joint {r 1} {r 0} x := by
  have hno : ¬ ∃ s, Via (under G {r 0}) s (r 0) ∧ Via (under G {r 0}) s (r 1) :=
    fun h => not_valid_of_fork G hG r hr h hv
  exact (hv d M x).trans (cond_eq_effect_of_no_fork M hG _ _ x hno).symm

section BinaryMargins

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem marg_insert_update_of_notMem (f : (∀ i, V i) → ℝ)
    (D : Finset ι) (a : ι) (ha : a ∉ D) (x : ∀ i, V i) (u : V a) :
    marg f D (Function.update x a u) = marg f D x :=
  marg_congr f D fun i hi => Function.update_of_ne
    (fun (e : i = a) => ha (e ▸ hi)) _ _

private theorem sum_cond_insert_shape10 (f : (∀ i, V i) → ℝ)
    (D : Finset ι) (b : ι) (S : Finset ι) (hb : b ∉ S ∪ D) (x : ∀ i, V i) :
    ∑ v : V b, cond f (insert b S) D (Function.update x b v) = cond f S D x := by
  have hbD : b ∉ D := fun h => hb (mem_union_right _ h)
  simp only [cond, insert_union, marg_insert_update_of_notMem f D b hbD, ← sum_div]
  rw [sum_marg_insert f hb]

private theorem conditional_pair_weight (f : (∀ i, V i) → ℝ)
    (a b : ι) (D : Finset ι) (z : ∀ i, V i)
    (hp : marg f (insert a D) z ≠ 0) :
    cond f {a} D z * cond f {b} (insert a D) z = cond f {a, b} D z := by
  rw [cond_mul_cond f a b D z hp, cond, insert_union, singleton_union, insert_comm]

private theorem shape10_total_pair (f : (∀ i, V i) → ℝ)
    (hpos : ∀ z, 0 < f z) (x : ∀ i, V i) (a b t y : ι)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (hya : y ≠ a) (hyb : y ≠ b) :
    cond f {y} {t} x =
      ∑ u : V a, ∑ v : V b,
        cond f {a, b} {t} (Function.update (Function.update x a u) b v) *
        cond f {y} {b, a, t} (Function.update (Function.update x a u) b v) := by
  have mp (S : Finset ι) (z : ∀ i, V i) : 0 < marg f S z :=
    marg_pos (fun w => (hpos w).le) S (hpos z)
  rw [cond_total f (show a ∉ ({t} : Finset ι) by simp [hat]) hya x (fun u => mp _ _)]
  apply sum_congr rfl
  intro u _
  rw [cond_total f (show b ∉ ({a, t} : Finset ι) by simp [hab.symm, hbt]) hyb
    (Function.update x a u) (fun v => mp _ _), mul_sum]
  apply sum_congr rfl
  intro v _
  have eq : cond f {a} {t} (Function.update x a u) =
      cond f {a} {t} (Function.update (Function.update x a u) b v) :=
    cond_congr f _ _ fun i hi => (Function.update_of_ne (fun h => by
      subst i
      simp [hab.symm, hbt] at hi) _ _).symm
  rw [eq, ← mul_assoc, conditional_pair_weight f a b _ _ (mp _ _).ne']

end BinaryMargins

private def binaryFormulaDifference {α β : Type*} [Fintype α] [Fintype β]
    (p q : α → β → ℝ) : ℝ :=
  ∑ u, ∑ v, ((∑ w, p u w) * (∑ w, p w v) - p u v) * q u v

private theorem binaryFormulaDifference_two (p q : Fin 2 → Fin 2 → ℝ)
    (hp : ∑ u, ∑ v, p u v = 1) :
    binaryFormulaDifference p q =
      (p 0 0 * p 1 1 - p 0 1 * p 1 0) *
      (q 0 1 + q 1 0 - q 0 0 - q 1 1) := by
  simp only [binaryFormulaDifference, Fin.sum_univ_two] at *
  calc
    _ = (p 0 0 * p 1 1 - p 0 1 * p 1 0) *
        (q 0 1 + q 1 0 - q 0 0 - q 1 1) +
        ((p 0 0 * q 0 0 + p 0 1 * q 0 1) + (p 1 0 * q 1 0 + p 1 1 * q 1 1)) *
          (((p 0 0 + p 0 1) + (p 1 0 + p 1 1)) - 1) := by ring
    _ = _ := by rw [hp]; ring

/-- If the treatment-slice probabilities of the second variable differ
across the two values of the first, independent thinning of that second
variable can yield an outcome interaction whenever either outcome contrast
is nonzero. -/
private theorem thinning_creates_interaction (p₀ p₁ d₀ d₁ : ℝ)
    (hp₀' : p₀ < 1) (hp₁' : p₁ < 1)
    (hp : p₀ ≠ p₁) (hd : d₀ ≠ 0 ∨ d₁ ≠ 0) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧
      (1 - p₀) * d₀ / (1 - s * p₀) ≠ (1 - p₁) * d₁ / (1 - s * p₁) := by
  by_contra! h
  let a := (1 - p₀) * d₀
  let b := (1 - p₁) * d₁
  have h₁ : a * (1 - p₁ / 2) = b * (1 - p₀ / 2) := by
    have hh := h (1 / 2) (by norm_num) (by norm_num)
    have e := (div_eq_div_iff (show 1 - 1 / 2 * p₀ ≠ 0 by linarith)
      (show 1 - 1 / 2 * p₁ ≠ 0 by linarith)).mp hh
    convert e using 1 <;> dsimp [a, b] <;> ring
  have h₂ : a * (1 - p₁ / 3) = b * (1 - p₀ / 3) := by
    have hh := h (1 / 3) (by norm_num) (by norm_num)
    have e := (div_eq_div_iff (show 1 - 1 / 3 * p₀ ≠ 0 by linarith)
      (show 1 - 1 / 3 * p₁ ≠ 0 by linarith)).mp hh
    convert e using 1 <;> dsimp [a, b] <;> ring
  have eq : a = b := by linarith only [h₁, h₂]
  have e : a * (p₀ - p₁) = 0 := by
    rw [← eq] at h₁
    linarith only [h₁, show a * (p₀ - p₁) = a * p₀ - a * p₁ by ring]
  have ha : a = 0 := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hp)
  have hb : b = 0 := eq.symm.trans ha
  exact hd.elim (fun hn => (mul_ne_zero (by linarith : 1 - p₀ ≠ 0) hn) ha)
    (fun hn => (mul_ne_zero (by linarith : 1 - p₁ ≠ 0) hn) hb)

private theorem via_under_cases {n : ℕ} (G : Graph (Fin n)) (t : Fin n)
    {u v : Fin n} (h : Via G u v) :
    Via (under G {t}) u v ∨ Via (under G {t}) u t := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail w v _ e ih =>
    rcases ih with ih | ih
    · by_cases hw : w = t
      · exact Or.inr (hw ▸ ih)
      · exact Or.inl (ih.tail (mem_sdiff.mpr ⟨e, by simpa⟩))
    · exact Or.inr ih

private theorem via_under_trans {n : ℕ} {G : Graph (Fin n)} {t u v : Fin n}
    (h : Via (under G {t}) u v) : Via G u v := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih => exact ih.tail (mem_sdiff.mp h).1

private theorem via_start_in_cut {n : ℕ} (H : Graph (Fin n)) (W : Finset (Fin n))
    {u v : Fin n} (hu : u ∈ W) (h : Via H u v) :
    ∃ i ∈ W, Via (bar H W) i v := by
  induction h with
  | refl => exact ⟨u, hu, Relation.ReflTransGen.refl⟩
  | @tail w v _ e ih =>
    by_cases hv : v ∈ W
    · exact ⟨v, hv, Relation.ReflTransGen.refl⟩
    · obtain ⟨i, hi, hiw⟩ := ih
      exact ⟨i, hi, hiw.tail (by simpa [bar, hv] using e)⟩

private theorem via_rank_lt {n : ℕ} {G : Graph (Fin n)} (rk : Fin n → ℕ)
    (hrk : ∀ i, ∀ j ∈ G i, rk j < rk i) {u v : Fin n}
    (h : Via G u v) (hne : u ≠ v) : rk u < rk v := by
  induction h with
  | refl => exact False.elim (hne rfl)
  | @tail w v h e ih =>
    exact if huw : u = w then huw ▸ hrk v w e else (ih huw).trans (hrk v w e)

private theorem separated_if_both_ancestors_of_t {n : ℕ} (G : Graph (Fin n))
    (t y a b : Fin n) (hyt : y ≠ t) (hat : a ≠ t) (hab : a ≠ b)
    (ha : Via (under G {t}) a t) (hb : Via (under G {t}) b t)
    (hno : ¬ ∃ i, Via (under G {t}) i t ∧ Via (under G {t}) i y) :
    DSep G {y} {a} {b, t} := by
  let H := under G {t}
  let P (i : Fin n) := Via H i t
  let Q (i : Fin n) := Via H i y
  have ht : P t := Relation.ReflTransGen.refl
  have hy : Q y := Relation.ReflTransGen.refl
  have hd (i : Fin n) : ¬ (P i ∧ Q i) := fun h => hno ⟨i, h⟩
  have inherited (i j : Fin n) (h : j ∈ G i) (hjt : j ≠ t) :
      (P i → P j) ∧ (Q i → Q j) := by
    have he : j ∈ H i := mem_sdiff.mpr ⟨h, by simpa⟩
    exact ⟨fun h => h.head he, fun h => h.head he⟩
  have hcover (U : Finset (Fin n)) (hU : ∀ i ∈ U, P i ∨ Q i) :
      ∀ i ∈ ancestors G U, P i ∨ Q i := by
    unfold ancestors
    refine iterate_mem_closed _ _ (fun S hS j hj => ?_) _ _ hU
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with hj | ⟨i, hi, hij⟩
    · exact hS _ hj
    ·
      by_cases hjt : j = t
      · exact Or.inl (hjt ▸ ht)
      · exact (hS i hi).imp (inherited i j hij hjt).1 (inherited i j hij hjt).2
  have one (u v : Fin n) (R S : Fin n → Prop)
      (hu : R u) (hv : S v) (hut : u ≠ t)
      (hRS : ∀ i, ¬ (R i ∧ S i))
      (hS : ∀ i ∈ ancestors G ({u} ∪ {v} ∪ {b, t}), R i ∨ S i)
      (hR : ∀ i j, j ∈ G i → j ≠ t → R i → R j)
      (hS' : ∀ i j, j ∈ G i → j ≠ t → S i → S j) :
      DSepDir G {u} {v} {b, t} := by
    let U := ancestors G ({u} ∪ {v} ∪ {b, t})
    have propagate (W : Finset (Fin n)) (hW : ∀ i ∈ W, i ≠ t ∧ R i) :
        ∀ j ∈ addNeighbours G U {b, t} W, j ≠ t ∧ R j := by
      intro j hj
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | ⟨hskip, i, hi, hiU, hjU, he⟩
      · exact hW j hj
      have hjt : j ≠ t := fun e => hskip (by simp [e])
      obtain ⟨hit, hiR⟩ := hW i hi
      have promote (c : Fin n) (hc : c ∈ U) (hec : i ∈ G c) : R c :=
        (hS c hc).resolve_right (fun h => hRS i ⟨hiR, hS' c i hec hit h⟩)
      refine ⟨hjt, ?_⟩
      rcases he with he | he | ⟨c, hc, hic, hjc⟩
      · exact hR i j he hjt hiR
      · exact promote j hjU he
      · exact hR c j hjc hjt (promote c hc hic)
    unfold DSepDir
    refine disjoint_left.mpr (fun i hi hv' => ?_)
    have e : i = v := mem_singleton.mp (mem_sdiff.mp hv').1
    subst i
    have got := iterate_mem_closed _ _ propagate _ _
      (fun i hi => by
        have e : i = u := mem_singleton.mp (mem_sdiff.mp hi).1
        subst i
        exact ⟨hut, hu⟩) v hi
    exact hRS v ⟨got.2, hv⟩
  refine ⟨one y a Q P hy ha hyt (fun i h => hd i h.symm) ?_ ?_ ?_,
    one a y P Q ha hy hat hd ?_ ?_ ?_⟩
  · intro i hi
    apply Or.symm
    apply hcover _ _ i hi
    intro j hj
    rcases (show j = y ∨ j = a ∨ j = b ∨ j = t by simpa [or_assoc, or_comm, or_left_comm] using hj) with rfl | rfl | rfl | rfl
    · exact Or.inr hy
    · exact Or.inl ha
    · exact Or.inl hb
    · exact Or.inl ht
  · exact fun i j e h => (inherited i j e h).2
  · exact fun i j e h => (inherited i j e h).1
  · apply hcover
    intro j hj
    rcases (show j = a ∨ j = y ∨ j = b ∨ j = t by simpa [or_assoc, or_comm, or_left_comm] using hj) with rfl | rfl | rfl | rfl
    · exact Or.inl ha
    · exact Or.inr hy
    · exact Or.inl hb
    · exact Or.inl ht
  · exact fun i j e h => (inherited i j e h).1
  · exact fun i j e h => (inherited i j e h).2

/-- Once the first conjunct holds via the common-ancestor obstruction, either
a summed role can send a signal to the outcome while avoiding the other
fixed roles, or a summed role has no other role among its descendants.
If both summed roles are ancestors of treatment, a separation already holds. -/
private theorem shape10_observational_cases {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (t y a b : Fin n) (hyt : y ≠ t) (hat : a ≠ t)
    (hab : a ≠ b)
    (hno : ¬ ∃ i, Via (under G {t}) i t ∧ Via (under G {t}) i y) :
    DSep G {y} {a} {b, t} ∨
    (Via (bar (under G {t}) {a, b}) a y ∨ Via (bar (under G {t}) {a, b}) b y) ∨
    (¬ Via G a b ∧ ¬ Via G a t ∧ ¬ Via G a y) ∨
    (¬ Via G b a ∧ ¬ Via G b t ∧ ¬ Via G b y) := by
  let H := under G {t}
  by_cases hd : Via H a y ∨ Via H b y
  · obtain ⟨i, hi, hiy⟩ : ∃ i ∈ ({a, b} : Finset (Fin n)), Via (bar H {a, b}) i y := by
      rcases hd with ha | hb
      · exact via_start_in_cut H {a, b} (by simp) ha
      · exact via_start_in_cut H {a, b} (by simp) hb
    have h : i = a ∨ i = b := by simpa using hi
    rcases h with rfl | rfl
    · exact Or.inr (Or.inl (Or.inl hiy))
    · exact Or.inr (Or.inl (Or.inr hiy))
  have hlast (u v : Fin n) (hut : ¬ Via H u t) (huy : ¬ Via H u y)
      (huv : ¬ Via G u v) : ¬ Via G u v ∧ ¬ Via G u t ∧ ¬ Via G u y :=
    ⟨huv, fun h => (via_under_cases G t h).elim hut hut,
      fun h => (via_under_cases G t h).elim huy hut⟩
  by_cases hat' : Via H a t
  · by_cases hbt' : Via H b t
    · exact Or.inl (separated_if_both_ancestors_of_t G t y a b hyt hat hab hat' hbt' hno)
    · refine Or.inr (Or.inr (Or.inr (hlast b a hbt' (fun h => hd (Or.inr h)) ?_)))
      intro h
      exact (via_under_cases G t h).elim (fun h => hbt' (h.trans hat')) hbt'
  · by_cases hbt' : Via H b t
    · refine Or.inr (Or.inr (Or.inl (hlast a b hat' (fun h => hd (Or.inl h)) ?_)))
      intro h
      exact (via_under_cases G t h).elim (fun h => hat' (h.trans hbt')) hat'
    · obtain ⟨rk, hrk⟩ := hG
      by_cases h : rk a < rk b
      · exact Or.inr (Or.inr (Or.inr (hlast b a hbt' (fun h => hd (Or.inr h))
          (fun e => Nat.lt_asymm h (via_rank_lt rk hrk e hab.symm)))))
      · exact Or.inr (Or.inr (Or.inl (hlast a b hat' (fun h => hd (Or.inl h))
          (fun e => h (via_rank_lt rk hrk e hab)))))

private def ToTerminal {n : ℕ} (G : Graph (Fin n)) (W : Finset (Fin n))
    (u v : Fin n) : Prop :=
  Via (under G W) u v ∨ ∃ w, u ∈ G w ∧ Via (under G W) w v

private def TerminalLink {n : ℕ} (G : Graph (Fin n)) (W Z : Finset (Fin n))
    (u v : Fin n) : Prop :=
  u ∈ W ∧ v ∈ W ∧ ∃ i, i ∉ Z ∧ (i ∉ W ∨ i = u ∨ i = v) ∧
    ToTerminal G W i u ∧ ToTerminal G W i v

private theorem terminalLink_symm {n : ℕ} {G : Graph (Fin n)} {W Z : Finset (Fin n)}
    {u v : Fin n} (h : TerminalLink G W Z u v) : TerminalLink G W Z v u := by
  obtain ⟨hu, hv, i, hi, hc, hl, hr⟩ := h
  exact ⟨hv, hu, i, hi, hc.imp_right Or.symm, hr, hl⟩

private theorem via_to_terminal_aux {n : ℕ} (G : Graph (Fin n))
    (W : Finset (Fin n)) {i v : Fin n} (h : Via G i v) :
    Via (under G W) i v ∨ ∃ w ∈ W, Via (under G W) i w := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail j v _ e ih =>
    rcases ih with h | h
    · by_cases hj : j ∈ W
      · exact Or.inr ⟨j, hj, h⟩
      · exact Or.inl (h.tail (mem_sdiff.mpr ⟨e, hj⟩))
    · exact Or.inr h

private theorem via_to_terminal {n : ℕ} (G : Graph (Fin n)) (W : Finset (Fin n))
    {i v : Fin n} (h : Via G i v) (hv : v ∈ W) :
    ∃ w ∈ W, Via (under G W) i w :=
  (via_to_terminal_aux G W h).elim (fun h => ⟨v, hv, h⟩) id

private theorem via_from_terminal {n : ℕ} (G : Graph (Fin n)) (W : Finset (Fin n))
    {i v : Fin n} (hi : i ∈ W) (h : Via (under G W) i v) : i = v := by
  induction h with
  | refl => rfl
  | @tail j k _ e ih =>
    exact False.elim ((mem_sdiff.mp e).2 (ih ▸ hi))

private theorem ancestors_via_role {n : ℕ} (G : Graph (Fin n))
    (W : Finset (Fin n)) {i : Fin n} (hi : i ∈ ancestors G W) :
    ∃ w ∈ W, Via G i w := by
  exact iterate_mem_closed (addParents G) (fun j => ∃ w ∈ W, Via G j w)
    (fun S hS j hj => by
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj
    rcases hj with hj | ⟨k, hk, hjk⟩
    · exact hS j hj
    · obtain ⟨w, hw, hkw⟩ := hS k hk
      exact ⟨w, hw, hkw.head hjk⟩) _ _
    (fun j hj => ⟨j, hj, Relation.ReflTransGen.refl⟩) _ hi

private theorem mem_ancestors_self {n : ℕ} (G : Graph (Fin n))
    (W : Finset (Fin n)) {i : Fin n} (hi : i ∈ W) : i ∈ ancestors G W := by
  unfold ancestors
  generalize Fintype.card (Fin n) = m
  induction m with
  | zero => exact hi
  | succ m ih => rw [Function.iterate_succ_apply']; exact mem_union_left _ ih

/-- A moral connection induces a chain of role pairs with a shared
unconditioned ancestor. Each directed branch stops when it reaches a role. -/
private theorem role_chain_of_not_dsep {n : ℕ} (G : Graph (Fin n))
    (u v : Fin n) (Z : Finset (Fin n)) (hu : u ∉ Z) (hv : v ∉ Z)
    (h : ¬ DSep G {u} {v} Z) :
    Relation.ReflTransGen (TerminalLink G (insert u (insert v Z)) Z) u v := by
  let one (x y : Fin n) (hx : x ∉ Z) (hy : y ∉ Z) (hn : ¬ DSepDir G {x} {y} Z) :
      Relation.ReflTransGen (TerminalLink G (insert x (insert y Z)) Z) x y := by
    classical
    let W : Finset (Fin n) := insert x (insert y Z)
    let A := ancestors G W
    let L := TerminalLink G W Z
    have hwx : x ∈ W := by simp [W]
    have hwy : y ∈ W := by simp [W]
    have pick (j : Fin n) (hj : j ∈ A) : ∃ r ∈ W, Via (under G W) j r := by
      obtain ⟨r, hr, hjr⟩ := ancestors_via_role G W hj
      exact via_to_terminal G W hjr hr
    let f (i : Fin n) := if hi : i ∈ A then (pick i hi).choose else x
    have hf (i : Fin n) (hi : i ∈ A) : f i ∈ W ∧ Via (under G W) i (f i) := by
      simp only [f, hi, ↓reduceDIte]
      exact (pick i hi).choose_spec
    have hfrole (i : Fin n) (hi : i ∈ W) : f i = i :=
      (via_from_terminal G W hi (hf i (mem_ancestors_self G W hi)).2).symm
    have hl (i k : Fin n) (hi : i ∈ A) (hiz : i ∉ Z) (hk : k ∈ W)
        (hik : ToTerminal G W i k) : L (f i) k :=
      ⟨(hf i hi).1, hk, i, hiz, by
        by_cases hi : i ∈ W
        · exact Or.inr (Or.inl (hfrole i hi).symm)
        · exact Or.inl hi, Or.inl (hf i hi).2, hik⟩
    have hm (i j : Fin n) (hi : i ∉ Z) (hj : j ∉ Z) (e : moralAdj G A i j) :
        Relation.ReflTransGen L (f i) (f j) := by
      obtain ⟨hiA, hjA, e⟩ := e
      have link (k : Fin n) (hk : k ∈ W) (el : ToTerminal G W i k)
          (er : ToTerminal G W j k) : Relation.ReflTransGen L (f i) (f j) :=
        (Relation.ReflTransGen.single (hl i k hiA hi hk el)).tail
          (terminalLink_symm (hl j k hjA hj hk er))
      rcases e with e | e | ⟨c, hc, hic, hjc⟩
      · exact link (f i) (hf i hiA).1 (Or.inl (hf i hiA).2)
          (Or.inr ⟨i, e, (hf i hiA).2⟩)
      · exact link (f j) (hf j hjA).1 (Or.inr ⟨j, e, (hf j hjA).2⟩)
          (Or.inl (hf j hjA).2)
      · exact link (f c) (hf c hc).1 (Or.inr ⟨c, hic, (hf c hc).2⟩)
          (Or.inr ⟨c, hjc, (hf c hc).2⟩)
    have step (S : Finset (Fin n))
        (hS : ∀ i ∈ S, i ∉ Z ∧ Relation.ReflTransGen L x (f i)) :
        ∀ j ∈ addNeighbours G A Z S, j ∉ Z ∧ Relation.ReflTransGen L x (f j) := by
      intro j hj
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with hj | ⟨hj, i, hi, e⟩
      · exact hS j hj
      · exact ⟨hj, (hS i hi).2.trans (hm i j (hS i hi).1 hj e)⟩
    have he : ({x} : Finset (Fin n)) ∪ {y} ∪ Z = W := by
      ext i
      simp [W]
    have hreach : y ∈ (addNeighbours G A Z)^[Fintype.card (Fin n)] ({x} \ Z) := by
      unfold DSepDir at hn
      rw [he, disjoint_left] at hn
      push Not at hn
      obtain ⟨i, hi, hiy⟩ := hn
      have e : i = y := mem_singleton.mp (mem_sdiff.mp hiy).1
      exact e ▸ hi
    have got := iterate_mem_closed _ _ step _ _ (fun i hi => by
      have e : i = x := mem_singleton.mp (mem_sdiff.mp hi).1
      subst i
      rw [hfrole x hwx]
      exact ⟨hx, Relation.ReflTransGen.refl⟩) y hreach
    simpa only [hfrole y hwy] using got.2
  rw [DSep, not_and_or] at h
  rcases h with h | h
  · exact one u v hu hv h
  · have he : insert v (insert u Z) = insert u (insert v Z) := insert_comm _ _ _
    have hh := one v u hv hu h
    rw [he] at hh
    have rev {S : Finset (Fin n)} {i j : Fin n}
        (h : Relation.ReflTransGen (TerminalLink G S Z) i j) :
        Relation.ReflTransGen (TerminalLink G S Z) j i := by
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ e ih => exact ih.head (terminalLink_symm e)
    exact rev hh

section MarginDeterminants

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

private def interpolateModel (M N : Model G V) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
    Model G V where
  cpt i x v := (1 - s) * M.cpt i x v + s * N.cpt i x v
  local_ i x x' e := by rw [M.local_ i x x' e, N.local_ i x x' e]
  norm i x := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, M.norm, N.norm]; ring
  pos i x v := by
    by_cases h : s = 0
    · simpa [h] using M.pos i x v
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht) (M.pos i x v).le)
        (mul_pos (lt_of_le_of_ne hs (Ne.symm h)) (N.pos i x v))

private noncomputable def marginDeterminant (D : Fin 2 → Fin 2 → Finset ι × (∀ i, V i))
    (P : (∀ i, V i) → ℝ) : ℝ :=
  let m i j := marg P (D i j).1 (D i j).2
  m 0 0 * m 1 1 - m 0 1 * m 1 0

/-- Two nonzero marginal determinants witnessed by different positive
models on the same value spaces can be made nonzero in a single model. -/
private theorem combine_margin_determinants
    (M N : Model G V) (D E : Fin 2 → Fin 2 → Finset ι × (∀ i, V i))
    (hD : marginDeterminant D M.joint ≠ 0) (hE : marginDeterminant E N.joint ≠ 0) :
    ∃ K : Model G V, marginDeterminant D K.joint ≠ 0 ∧ marginDeterminant E K.joint ≠ 0 := by
  classical
  let L (z : ∀ i, V i) : Polynomial ℝ := ∏ i,
    ((1 - Polynomial.X) * Polynomial.C (M.cpt i z (z i)) +
      Polynomial.X * Polynomial.C (N.cpt i z (z i)))
  let m (k : Finset ι × (∀ i, V i)) : Polynomial ℝ :=
    ∑ z ∈ univ.filter (fun z => ∀ i ∈ k.1, z i = k.2 i), L z
  let d (D : Fin 2 → Fin 2 → Finset ι × (∀ i, V i)) :=
    m (D 0 0) * m (D 1 1) - m (D 0 1) * m (D 1 0)
  have hm (k : Finset ι × (∀ i, V i)) (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
      (m k).eval s = marg (interpolateModel M N s hs ht).joint k.1 k.2 := by
    simp only [m, marg, Model.joint, interpolateModel]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, L, Polynomial.eval_prod, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_X,
      Polynomial.eval_C]
  have hd (D : Fin 2 → Fin 2 → Finset ι × (∀ i, V i))
      (s : ℝ) (hs : 0 ≤ s) (ht : s ≤ 1) :
      (d D).eval s = marginDeterminant D (interpolateModel M N s hs ht).joint := by
    simp only [d, marginDeterminant, Polynomial.eval_sub, Polynomial.eval_mul, hm _ _ hs ht]
  have hD0 : d D ≠ 0 := by
    intro e
    have hh := hd D 0 le_rfl zero_le_one
    have hjoint : (interpolateModel M N 0 le_rfl zero_le_one).joint = M.joint := by
      funext z
      simp [Model.joint, interpolateModel]
    rw [e, Polynomial.eval_zero, hjoint] at hh
    exact hD hh.symm
  have hE1 : d E ≠ 0 := by
    intro e
    have hh := hd E 1 zero_le_one le_rfl
    have h: (interpolateModel M N 1 zero_le_one le_rfl).joint = N.joint := by
      funext z
      simp [Model.joint, interpolateModel]
    rw [e, Polynomial.eval_zero, h] at hh
    exact hE hh.symm
  have hfinite := Polynomial.finite_setOfPred_isRoot (mul_ne_zero hD0 hE1)
  let f (k : ℕ) : ℝ := ((k : ℝ) + 2)⁻¹
  have hinj : Function.Injective f := by
    intro i j h
    have e : (i : ℝ) + 2 = (j : ℝ) + 2 := inv_injective h
    exact_mod_cast add_right_cancel e
  by_contra! h
  have hsub : Set.range f ⊆ {x | (d D * d E).IsRoot x} := by
    rintro _ ⟨k, rfl⟩
    have hh : 0 ≤ f k := by dsimp [f]; positivity
    have hh' : f k ≤ 1 := by
      dsimp [f]
      have hpos : (0 : ℝ) < k + 2 := by positivity
      rw [inv_eq_one_div, div_le_iff₀ hpos, one_mul]
      have hnon : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    by_cases hd' : marginDeterminant D (interpolateModel M N (f k) hh hh').joint = 0
    · simp [Polynomial.IsRoot, hd _ _ hh hh', hd']
    · have he := h (interpolateModel M N (f k) hh hh') hd'
      simp [Polynomial.IsRoot, hd _ _ hh hh', he]
  exact (Set.infinite_range_of_injective hinj) (hfinite.subset hsub)

end MarginDeterminants

noncomputable section
section FiniteKernels

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private structure Kernel (G : Graph ι) (V : ι → Type*) [∀ i, Fintype (V i)] where
  cpt : ∀ i, (∀ j, V j) → V i → ℝ
  local_ : ∀ i x x', (∀ j ∈ G i, x j = x' j) → cpt i x = cpt i x'
  nonneg : ∀ i x v, 0 ≤ cpt i x v
  norm : ∀ i x, ∑ v, cpt i x v = 1

private def Kernel.joint {G : Graph ι} (K : Kernel G V) (z : ∀ i, V i) : ℝ :=
  ∏ i, K.cpt i z (z i)

private def Kernel.smoothTable {G : Graph ι} (K : Kernel G V) (s : ℝ)
    (i : ι) (z : ∀ i, V i) (v : V i) : ℝ :=
  (1 - s) * K.cpt i z v + s / (Fintype.card (V i) : ℝ)

private def Kernel.smooth {G : Graph ι} (K : Kernel G V) (s : ℝ)
    (hs : 0 < s) (h₁ : s ≤ 1) : Model G V where
  cpt := K.smoothTable s
  local_ i z z' e := by unfold Kernel.smoothTable; rw [K.local_ i z z' e]
  pos i z v := by
    have h : 0 < (Fintype.card (V i) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨v⟩
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₁) (K.nonneg i z v))
      (div_pos hs h)
  norm i z := by
    have h : (Fintype.card (V i) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨z i⟩).ne'
    simp [Kernel.smoothTable, sum_add_distrib, ← mul_sum, K.norm, h,
      mul_div_cancel₀]

private def Kernel.smoothJoint {G : Graph ι} (K : Kernel G V) (s : ℝ)
    (z : ∀ i, V i) : ℝ :=
  ∏ i, K.smoothTable s i z (z i)

private theorem Kernel.smoothJoint_zero {G : Graph ι} (K : Kernel G V) :
    K.smoothJoint 0 = K.joint := by
  funext z
  simp [Kernel.smoothJoint, Kernel.smoothTable, Kernel.joint]

private theorem Kernel.continuous_marg {G : Graph ι} (K : Kernel G V)
    (D : Finset ι) (z : ∀ i, V i) :
    Continuous (fun s => marg (K.smoothJoint s) D z) := by
  unfold marg Kernel.smoothJoint Kernel.smoothTable
  fun_prop

private theorem Kernel.positive_det {G : Graph ι} (K : Kernel G V)
    (D : Fin 2 → Fin 2 → Finset ι × (∀ i, V i)) (h : marginDeterminant D K.joint ≠ 0) :
    ∃ M : Model G V, marginDeterminant D M.joint ≠ 0 := by
  let g (s : ℝ) := marginDeterminant D (K.smoothJoint s)
  have hc : Continuous g := by
    dsimp only [g, marginDeterminant]
    exact ((K.continuous_marg _ _).mul (K.continuous_marg _ _)).sub
      ((K.continuous_marg _ _).mul (K.continuous_marg _ _))
  have h₀ : g 0 ≠ 0 := by simpa only [g, K.smoothJoint_zero] using h
  have hm : g ⁻¹' ({0}ᶜ : Set ℝ) ∈ nhds 0 :=
    (isOpen_compl_singleton.preimage hc).mem_nhds h₀
  obtain ⟨e, hepos, hs⟩ := Metric.mem_nhds_iff.mp hm
  let s : ℝ := min (e / 2) (1 / 2)
  have hp : 0 < s := lt_min (by linarith) (by norm_num)
  have ht : s ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hb : s ∈ Metric.ball 0 e := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp]
    exact (min_le_left _ _).trans_lt (by linarith)
  exact ⟨K.smooth s hp ht, hs hb⟩

private theorem Kernel.marg_diag_det {G : Graph ι} (K : Kernel G V)
    (D : Fin 2 → Fin 2 → Finset ι × (∀ i, V i))
    (h₀ : 0 < marg K.joint (D 0 0).1 (D 0 0).2)
    (h₁ : 0 < marg K.joint (D 1 1).1 (D 1 1).2)
    (h01 : marg K.joint (D 0 1).1 (D 0 1).2 = 0)
    (h10 : marg K.joint (D 1 0).1 (D 1 0).2 = 0) :
    ∃ M : Model G V, marginDeterminant D M.joint ≠ 0 := by
  apply K.positive_det
  simpa only [marginDeterminant, h01, h10, mul_zero, sub_zero] using (mul_pos h₀ h₁).ne'

end FiniteKernels

private theorem ToTerminal.last_step {n : ℕ} (G : Graph (Fin n)) (W : Finset (Fin n))
    {s i : Fin n} (h : ToTerminal G W s i) (hne : i ≠ s) :
    ∃ j ∈ G i, j = s ∨ j ∉ W ∧ ToTerminal G W s j := by
  have ht (u : Fin n) (e : u ∈ G i \ W)
      (hu : ToTerminal G W s u) : ∃ j ∈ G i, j = s ∨ j ∉ W ∧ ToTerminal G W s j :=
    ⟨u, (mem_sdiff.mp e).1, Or.inr ⟨(mem_sdiff.mp e).2, hu⟩⟩
  rcases h with h | ⟨w, hsw, hw⟩
  · rcases h.cases_tail with h | ⟨u, h, e⟩
    · exact False.elim (hne h)
    · exact ht u e (Or.inl h)
  · rcases hw.cases_tail with h | ⟨u, h, e⟩
    · exact ⟨s, h ▸ hsw, Or.inl rfl⟩
    · exact ht u e (Or.inr ⟨w, hsw, h⟩)

private theorem simple_terminal_chain {n : ℕ} (G : Graph (Fin n))
    (u v : Fin n) (Z : Finset (Fin n)) (hu : u ∉ Z) (hv : v ∉ Z) (huv : u ≠ v)
    (h : ¬ DSep G {u} {v} Z) :
    ∃ (m : ℕ) (f : ℕ → Fin n), 0 < m ∧ f 0 = u ∧ f m = v ∧
      Set.InjOn f (Set.Iic m) ∧
      (∀ j < m, TerminalLink G (insert u (insert v Z)) Z (f j) (f (j+1))) := by
  classical
  let L := TerminalLink G (insert u (insert v Z)) Z
  let S : SimpleGraph (Fin n) := {
    Adj := fun i j => i ≠ j ∧ L i j
    symm := ⟨fun _ _ h => ⟨h.1.symm, terminalLink_symm h.2⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  have hwalk : ∀ {i}, Relation.ReflTransGen L u i → Nonempty (S.Walk u i) := by
    intro i hi
    induction hi with
    | refl => exact ⟨.nil⟩
    | @tail i j _ hj ih =>
      obtain ⟨w⟩ := ih
      by_cases h : i = j
      · exact ⟨h ▸ w⟩
      · exact ⟨w.concat ⟨h, hj⟩⟩
  obtain ⟨w⟩ := hwalk (role_chain_of_not_dsep G u v Z hu hv h)
  let p := w.toPath
  let q : S.Walk u v := p
  have hq : q.IsPath := p.property
  have hm : 0 < q.length := by
    by_contra! hle
    have he : q.length = 0 := by omega
    exact huv (q.getVert_zero.symm.trans (he ▸ q.getVert_length))
  exact ⟨q.length, q.getVert, hm, q.getVert_zero, q.getVert_length, hq.getVert_injOn,
    fun j hj => (q.adj_getVert_succ hj).2⟩

private abbrev Bits {n : ℕ} (W : Finset (Fin n)) (i : Fin n) :=
  ZMod 2 × ({j : Fin n // i ∉ W} → ZMod 2)

private def bitTable (c : Option (ZMod 2)) (b : ZMod 2) : ℝ :=
  match c with
  | none => 1 / 2
  | some a => if b = a then 1 else 0

private theorem bitTable_nonneg (c : Option (ZMod 2)) (b : ZMod 2) :
    0 ≤ bitTable c b := by
  cases c <;> simp [bitTable] <;> split <;> norm_num

private theorem bitTable_sum (c : Option (ZMod 2)) : ∑ b, bitTable c b = 1 := by
  cases c <;> simp [bitTable, ZMod.card]

private theorem bitTable_some_pos {a b : ZMod 2} (h : 0 < bitTable (some a) b) :
    b = a := by
  by_contra hn
  simp [bitTable, hn] at h

private theorem bitTable_pos_self (c : Option (ZMod 2)) (b : ZMod 2)
    (h : ∀ a, c = some a → b = a) : 0 < bitTable c b := by
  cases c with
  | none => norm_num [bitTable]
  | some a => simp [bitTable, h a rfl]

private theorem path_incidence_sum {n m : ℕ} (f : ℕ → Fin n)
    (hf : Set.InjOn f (Set.Iic m)) (j : ℕ) (hj : j ≤ m) (g : Fin m → ZMod 2) :
    (∑ e : Fin m, if f j = f e.val ∨ f j = f (e.val + 1) then g e else 0) =
      (if h : j < m then g ⟨j, h⟩ else 0) +
        (if h : 0 < j then g ⟨j-1, by omega⟩ else 0) := by
  classical
  have e (k : Fin m) :
      (if f j = f k.val ∨ f j = f (k.val + 1) then g k else 0) =
      (if j = k.val then g k else 0) + (if j = k.val + 1 then g k else 0) := by
    have e₁ : f j = f k.val ↔ j = k.val :=
      ⟨hf hj (show k.val ≤ m by omega), congrArg f⟩
    have e₂ : f j = f (k.val + 1) ↔ j = k.val + 1 :=
      ⟨hf hj (show k.val + 1 ≤ m by omega), congrArg f⟩
    simp only [e₁, e₂]
    split_ifs <;> first | rfl | simp_all | omega
  simp only [e, sum_add_distrib]
  congr 1
  · by_cases h : j < m
    · rw [dif_pos h, sum_eq_single ⟨j,h⟩]
      · simp
      · intro k _ hk
        exact if_neg (fun he => hk (Fin.ext he.symm))
      · simp
    · rw [dif_neg h]
      exact sum_eq_zero fun k _ => if_neg (by omega)
  · by_cases h : 0 < j
    · rw [dif_pos h, sum_eq_single ⟨j-1, by omega⟩]
      · exact if_pos (show j = j - 1 + 1 by omega)
      · intro k _ hk
        exact if_neg (fun he => hk (Fin.ext (show k.val = j-1 by omega)))
      · simp
    · rw [dif_neg h]
      exact sum_eq_zero fun k _ => if_neg (by omega)

private theorem simple_chain_internal {n m : ℕ} {G : Graph (Fin n)} {u v : Fin n} {Z : Finset (Fin n)}
    {f : ℕ → Fin n} (hf : Set.InjOn f (Set.Iic m)) (hu : f 0 = u) (hv : f m = v)
    (hj : ∀ j < m, TerminalLink G (insert u (insert v Z)) Z (f j) (f (j+1)))
    (j : ℕ) (h₁ : 0 < j) (h₂ : j < m) : f j ∈ Z := by
  have hmem := (hj j h₂).1
  simp only [mem_insert] at hmem
  rcases hmem with h | h | h
  · have := hf (show j ≤ m by omega) (show 0 ≤ m by omega) (h.trans hu.symm)
    omega
  · have := hf (show j ≤ m by omega) (show m ≤ m by omega) (h.trans hv.symm)
    omega
  · exact h

/-- A path of terminal links carries one independent bit per link.
Each internal terminal reports the sum modulo two of its incident bits. -/
private theorem determinant_of_connected {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (W₀ : Finset (Fin n)) (u v : Fin n) (Z : Finset (Fin n))
    (hu : u ∉ Z) (hv : v ∉ Z) (huv : u ≠ v) (hW₀ : W₀ ⊆ insert u (insert v Z))
    (h : ¬ DSep G {u} {v} Z) :
    let D (a b : Fin 2) : Finset (Fin n) × (∀ i, Bits W₀ i) :=
      (insert u (insert v Z), fun i =>
        (if i = u then a else if i = v then b else 0, fun _ => 0))
    ∃ M : Model G (Bits W₀), marginDeterminant D M.joint ≠ 0 := by
  classical
  obtain ⟨m, f, hm, hfu, hfv, hf, hlink⟩ := simple_terminal_chain G u v Z hu hv huv h
  let W := insert u (insert v Z)
  let inc (i : Fin n) (e : Fin m) := i = f e.val ∨ i = f (e.val + 1)
  let chooseLink (e : Fin m) := (hlink e e.isLt).2.2
  let s (e : Fin m) : Fin n := (chooseLink e).choose
  have hs (e : Fin m) : s e ∉ Z ∧ (s e ∉ W ∨ inc (s e) e) ∧
      ToTerminal G W (s e) (f e.val) ∧ ToTerminal G W (s e) (f (e.val+1)) :=
    (chooseLink e).choose_spec
  have hreach (i : Fin n) (e : Fin m) (hi : inc i e) : ToTerminal G W (s e) i :=
    hi.elim (fun eq => eq.symm ▸ (hs e).2.2.1) (fun eq => eq.symm ▸ (hs e).2.2.2)
  have hsource (i : Fin n) (e : Fin m) (hi : i ∈ W) (he : s e = i) :
      inc i e ∧ i ∉ Z :=
    ⟨((hs e).2.1.resolve_left (fun h => h (he.symm ▸ hi))).elim (fun h => he ▸ Or.inl h)
      (fun h => he ▸ Or.inr h), he ▸ (hs e).1⟩
  let active (e : Fin m) (i : Fin n) := i ≠ s e ∧ ToTerminal G W (s e) i
  let pick (e : Fin m) (i : Fin n) (hi : active e i) :=
    ToTerminal.last_step G W hi.2 hi.1
  let parent (e : Fin m) (i : Fin n) (hi : active e i) := (pick e i hi).choose
  have hp (e : Fin m) (i : Fin n) (hi : active e i) :
      parent e i hi ∈ G i ∧
        (parent e i hi = s e ∨ parent e i hi ∉ W ∧ ToTerminal G W (s e) (parent e i hi)) :=
    (pick e i hi).choose_spec
  let read (z : ∀ i, Bits W₀ i) (e : Fin m) (i : Fin n) : ZMod 2 :=
    if hi : i ∈ W then (z i).1 else (z i).2 ⟨f e.val, fun hj => hi (hW₀ hj)⟩
  let inBit (z : ∀ i, Bits W₀ i) (e : Fin m) (i : Fin n) : ZMod 2 :=
    if hi : active e i then read z e (parent e i hi) else 0
  have hemb : Function.Injective (fun e : Fin m => f e.val) := fun i j he =>
    Fin.ext (hf (show i.val ≤ m by omega) (show j.val ≤ m by omega) he)
  letI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  let lookup (k : Fin n) := Function.invFun (fun e : Fin m => f e.val) k
  have hlookup (e : Fin m) : lookup (f e.val) = e :=
    Function.leftInverse_invFun hemb e
  let signal (i : Fin n) (z : ∀ i, Bits W₀ i) (k : Fin n) : Option (ZMod 2) :=
    if ¬ i ∈ W ∧ f (lookup k).val = k ∧ active (lookup k) i
    then some (inBit z (lookup k) i) else none
  let out (i : Fin n) (z : ∀ i, Bits W₀ i) : Option (ZMod 2) :=
    if i ∈ W ∧ ¬ ∃ e, s e = i then
      some (∑ e, if inc i e then inBit z e i else 0)
    else none
  have inLocal (i : Fin n) (z z' : ∀ i, Bits W₀ i) (he : ∀ j ∈ G i, z j = z' j)
      (e : Fin m) : inBit z e i = inBit z' e i := by
    by_cases hi : active e i
    · simp only [inBit, hi, dif_pos, read, he _ (hp e i hi).1]
    · simp [inBit, hi]
  let K : Kernel G (Bits W₀) := {
    cpt := fun i z b => bitTable (out i z) b.1 *
      ∏ k : {k : Fin n // i ∉ W₀}, bitTable (signal i z k) (b.2 k)
    local_ := by
      intro i z z' he
      funext b
      simp [out, signal, inLocal i z z' he]
    nonneg := fun i z b => mul_nonneg (bitTable_nonneg ..) (prod_nonneg fun _ _ => bitTable_nonneg ..)
    norm := by
      intro i z
      rw [Fintype.sum_prod_type]
      simp only [← mul_sum, ← Fintype.prod_sum, bitTable_sum, prod_const_one, mul_one] }
  have hwire (z : ∀ i, Bits W₀ i) (hz : 0 < K.joint z) (e : Fin m) :
      ∀ i, (i = s e ∨ i ∉ W ∧ ToTerminal G W (s e) i) →
        read z e i = read z e (s e) := by
    obtain ⟨rk, hrk⟩ := hG
    have hpos : ∀ i, 0 < K.cpt i z (z i) := by
      intro i
      by_contra! h
      have h0 := h.antisymm (K.nonneg i z (z i))
      exact hz.ne' (prod_eq_zero (mem_univ i) h0)
    intro i
    induction i using (measure rk).wf.induction with
    | h i ih =>
      intro hi
      by_cases he : i = s e
      · rw [he]
      obtain ⟨hiW, hir⟩ := hi.resolve_left he
      let ha : active e i := ⟨he, hir⟩
      have eq : signal i z (f e.val) = some (inBit z e i) := by
        simp [signal, hlookup e, hiW, ha]
      let k : {k : Fin n // i ∉ W₀} := ⟨f e.val, fun h => hiW (hW₀ h)⟩
      have hk : 0 < bitTable (signal i z k) ((z i).2 k) := by
        by_contra! h
        have h0 := h.antisymm (bitTable_nonneg ..)
        have heq : K.cpt i z (z i) = 0 := by
          change _ * (∏ j : {k : Fin n // i ∉ W₀}, bitTable (signal i z ↑j) ((z i).2 j)) = 0
          rw [prod_eq_zero (mem_univ k) h0, mul_zero]
        exact (hpos i).ne' heq
      change 0 < bitTable (signal i z (f e.val)) ((z i).2 k) at hk
      rw [eq] at hk
      have hr : read z e i = (z i).2 k := by simp [read, hiW, k]
      rw [hr, bitTable_some_pos hk]
      simp only [inBit, ha, dif_pos]
      exact ih _ (hrk i _ (hp e i ha).1) (hp e i ha).2
  have hin (z : ∀ i, Bits W₀ i) (hz : 0 < K.joint z) (e : Fin m) (i : Fin n)
      (hi : active e i) :
      inBit z e i = read z e (s e) := by
    simp only [inBit, hi, dif_pos]
    exact hwire z hz e _ (hp e i hi).2
  have unique_end (i : Fin n) (hi : i ∈ W) (hiz : i ∉ Z)
      (e : Fin m) (he : inc i e) :
      ∀ k : Fin m, inc i k ↔ k = e := by
    have hor : i = u ∨ i = v := by
      simpa [W, hiz] using hi
    have hindex (k : Fin m) (hk : inc i k) :
        (i = u → k.val = 0) ∧ (i = v → k.val + 1 = m) := by
      constructor <;> intro he
      · rcases hk with hk | hk
        · exact hf (show k.val ≤ m by omega) (show 0 ≤ m by omega) (hk.symm.trans (he.trans hfu.symm))
        · have := hf (show k.val + 1 ≤ m by omega) (show 0 ≤ m by omega)
            (hk.symm.trans (he.trans hfu.symm))
          omega
      · rcases hk with hk | hk
        · have := hf (show k.val ≤ m by omega) (show m ≤ m by omega)
            (hk.symm.trans (he.trans hfv.symm))
          omega
        · exact hf (show k.val + 1 ≤ m by omega) (show m ≤ m by omega) (hk.symm.trans (he.trans hfv.symm))
    intro k
    refine ⟨fun hk => Fin.ext ?_, fun h => h.symm ▸ he⟩
    rcases hor with e' | e'
    · exact ((hindex k hk).1 e').trans ((hindex e he).1 e').symm
    · have := (hindex k hk).2 e'
      have := (hindex e he).2 e'
      omega
  have ht (z : ∀ i, Bits W₀ i) (hz : 0 < K.joint z) (i : Fin n) (hi : i ∈ W) :
      (z i).1 = ∑ e, if inc i e then read z e (s e) else 0 := by
    by_cases hsi : ∃ e, s e = i
    · obtain ⟨e, he⟩ := hsi
      obtain ⟨he', his⟩ := hsource i e hi he
      simp only [unique_end i hi his e he', sum_ite_eq', mem_univ, if_true]
      simp [read, he, hi]
    · have hpos : 0 < bitTable (out i z) (z i).1 := by
        by_contra! h
        have h0 := h.antisymm (bitTable_nonneg ..)
        have e : K.cpt i z (z i) = 0 := by change _ * _ = 0; rw [h0, zero_mul]
        exact hz.ne' (prod_eq_zero (mem_univ i) e)
      simp only [out, hi, hsi, not_false_eq_true, and_self, if_true] at hpos
      rw [bitTable_some_pos hpos]
      apply sum_congr rfl
      intro e _
      by_cases hinc : inc i e
      · simp only [hinc, if_true]
        exact hin z hz e i ⟨fun e' => hsi ⟨e, e'.symm⟩, hreach i e hinc⟩
      · simp [hinc]
  have hmarg_eq (z : ∀ i, Bits W₀ i) (hz : 0 < K.joint z)
      (hzZ : ∀ i ∈ Z, (z i).1 = 0) : (z u).1 = (z v).1 := by
    let g (e : Fin m) := read z e (s e)
    have H (j : ℕ) (hj : j ≤ m) : (z (f j)).1 =
        (if h : j < m then g ⟨j,h⟩ else 0) +
          (if h : 0 < j then g ⟨j-1, by omega⟩ else 0) := by
      have hi : f j ∈ W := by
        by_cases h : j < m
        · exact (hlink j h).1
        · rw [show j = m by omega, hfv]
          simp [W]
      rw [ht z hz (f j) hi]
      exact path_incidence_sum f hf j hj g
    have step (j : ℕ) (hj : j < m) : g ⟨j,hj⟩ = g ⟨0,hm⟩ := by
      induction j with
      | zero => rfl
      | succ j ih =>
        have h₁ : 0 < j+1 := by omega
        have h := H (j+1) (by omega)
        rw [hzZ _ (simple_chain_internal hf hfu hfv hlink _ h₁ hj), dif_pos hj, dif_pos h₁] at h
        have he : g ⟨j+1,hj⟩ = g ⟨j,by omega⟩ :=
          (CharTwo.add_eq_zero.mp h.symm)
        exact he.trans (ih (by omega))
    have hleft : (z u).1 = g ⟨0,hm⟩ := by rw [← hfu]; simpa [hm] using H 0 (by omega)
    have hright : (z v).1 = g ⟨m-1, by omega⟩ := by rw [← hfv]; simpa [hm] using H m le_rfl
    exact hleft.trans ((step (m-1) (by omega)).symm.trans hright.symm)
  let witness (b : ZMod 2) (i : Fin n) : Bits W₀ i :=
    (∑ e : Fin m, if inc i e then b else 0, fun _ => if i ∈ W then 0 else b)
  have hread (b : ZMod 2) (e : Fin m) (i : Fin n)
      (hi : i = s e ∨ i ∉ W) : read (witness b) e i = b := by
    by_cases hiW : i ∈ W
    · have eq := hi.resolve_right (not_not_intro hiW)
      obtain ⟨he, hz⟩ := hsource i e hiW eq.symm
      simp [read, hiW, witness, unique_end i hiW hz e he]
    · simp [read, hiW, witness]
  have hin' (b : ZMod 2) (e : Fin m) (i : Fin n) (hi : active e i) :
      inBit (witness b) e i = b := by
    simp only [inBit, hi, dif_pos]
    exact hread b e _ ((hp e i hi).2.imp_right And.left)
  have hwp (b : ZMod 2) : 0 < K.joint (witness b) := by
    apply prod_pos
    intro i _
    apply mul_pos
    · apply bitTable_pos_self
      intro c hc
      by_cases he : i ∈ W ∧ ¬ ∃ e, s e = i
      · dsimp only [out] at hc
        rw [if_pos he, Option.some.injEq] at hc
        rw [← hc]
        dsimp only [witness]
        apply sum_congr rfl
        intro e _
        by_cases hinc : inc i e
        · simp only [hinc, if_true]
          exact (hin' b e i ⟨fun h => he.2 ⟨e,h.symm⟩, hreach i e hinc⟩).symm
        · simp [hinc]
      · dsimp only [out] at hc
        rw [if_neg he] at hc
        contradiction
    · apply prod_pos
      intro k _
      apply bitTable_pos_self
      intro c hc
      by_cases he : ¬ i ∈ W ∧ f (lookup k).val = (k : Fin n) ∧ active (lookup k) i
      · dsimp only [signal] at hc
        rw [if_pos he, Option.some.injEq] at hc
        simp [witness, he.1, ← hc, hin' b (lookup k) i he.2.2]
      · dsimp only [signal] at hc
        rw [if_neg he] at hc
        contradiction
  have endv (b : ZMod 2) (i : Fin n) (hi : i ∈ W) (hiz : i ∉ Z)
      (e : Fin m) (he : inc i e) : witness b i =
        (b, fun _ => 0) := by
    simp [witness, hi, unique_end i hi hiz e he]
  have hwZ (b : ZMod 2) (i : Fin n) (hi : i ∈ Z) :
      witness b i = (0, fun _ => 0) := by
    have hiW : i ∈ W := by simp [W, hi]
    simp only [witness, hiW, if_true, Prod.mk.injEq, and_true]
    by_cases he : ∃ e, inc i e
    · obtain ⟨e, he⟩ := he
      obtain ⟨j, hj, rfl⟩ : ∃ j ≤ m, f j = i := by
        rcases he with he | he
        · exact ⟨e.val, by omega, he.symm⟩
        · exact ⟨e.val+1, by omega, he.symm⟩
      have h₀ : 0 < j := by
        by_contra! h
        have e : j = 0 := by omega
        subst j
        exact hu (hfu ▸ hi)
      have h₁ : j < m := by
        by_contra! h
        have e : j = m := by omega
        subst j
        exact hv (hfv ▸ hi)
      rw [path_incidence_sum f hf j hj (fun _ => b), dif_pos h₁, dif_pos h₀]
      exact CharTwo.add_self_eq_zero _
    · push Not at he
      simp only [he, if_false, sum_const_zero]
  let D (a b : Fin 2) : Finset (Fin n) × (∀ i, Bits W₀ i) :=
    (W, fun i => (if i = u then a else if i = v then b else 0, fun _ => 0))
  change ∃ M : Model G (Bits W₀), marginDeterminant D M.joint ≠ 0
  have hdiag (b : Fin 2) : 0 < marg K.joint (D b b).1 (D b b).2 := by
    have he : marg K.joint (D b b).1 (D b b).2 = marg K.joint W (witness b) := by
      apply marg_congr
      intro i hi
      have e : i = u ∨ i = v ∨ i ∈ Z := by simpa [D, W] using hi
      rcases e with rfl | rfl | hz
      · simp only [D, if_pos rfl]
        exact (endv b i hi hu ⟨0, hm⟩ (Or.inl hfu.symm)).symm
      · simp only [D, huv.symm, ite_false, if_pos rfl]
        exact (endv b i hi hv ⟨m-1, by omega⟩
          (Or.inr (by change i = f (m-1+1); rw [show m-1+1=m by omega, hfv]))).symm
      · simp [D, show i ≠ u from fun e => hu (e ▸ hz), show i ≠ v from fun e => hv (e ▸ hz), hwZ b i hz]
    rw [he]
    exact marg_pos (fun z => prod_nonneg fun i _ => K.nonneg i z (z i)) W (hwp b)
  have hoff (a b : Fin 2) (hab : a ≠ b) :
      marg K.joint (D a b).1 (D a b).2 = 0 := by
    apply sum_eq_zero
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    have he := hz
    have eu : (z u).1 = a := by
      have h := congrArg Prod.fst (he u (by simp [D, W]))
      simpa [D] using h
    have ev : (z v).1 = b := by
      have h := congrArg Prod.fst (he v (by simp [D, W]))
      simpa [D, huv.symm] using h
    apply (prod_nonneg (fun i _ => K.nonneg i z (z i))).antisymm'
    apply le_of_not_gt
    intro hp
    apply hab
    rw [← eu, ← ev]
    exact hmarg_eq z hp (fun i hi => by
      have hx := congrArg Prod.fst (he i (by simp [D, W, hi]))
      simpa [D, show i ≠ u from fun e => hu (e ▸ hi), show i ≠ v from fun e => hv (e ▸ hi)] using hx)
  exact K.marg_diag_det D (hdiag 0) (hdiag 1) (hoff 0 1 (by decide)) (hoff 1 0 (by decide))

section Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V U : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

private def reencode {G : Graph ι} (M : Model G V) (e : ∀ i, V i ≃ U i) :
    Model G U where
  cpt i z v := M.cpt i (fun j => (e j).symm (z j)) ((e i).symm v)
  local_ i z z' h := by
    rw [M.local_ i _ _ (fun j hj => congrArg (e j).symm (h j hj))]
  pos i z v := M.pos i _ _
  norm i z := by
    rw [← M.norm i (fun j => (e j).symm (z j))]
    exact Fintype.sum_equiv (e i).symm _ _ (fun _ => rfl)

private theorem marg_reencode (e : ∀ i, V i ≃ U i) (P : (∀ i, V i) → ℝ)
    (D : Finset ι) (z : ∀ i, U i) :
    marg (fun w => P (fun i => (e i).symm (w i))) D z =
      marg P D (fun i => (e i).symm (z i)) := by
  simp only [marg, sum_filter]
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun i => (e i).symm)) _ _ fun w => ?_
  simp
  rfl

private theorem cond_reencode (e : ∀ i, V i ≃ U i) (P : (∀ i, V i) → ℝ)
    (S D : Finset ι) (z : ∀ i, U i) :
    cond (fun w => P (fun i => (e i).symm (w i))) S D z =
      cond P S D (fun i => (e i).symm (z i)) := by
  simp only [cond, marg_reencode]

private theorem eval_reencode (e : ∀ i, V i ≃ U i) (P : (∀ i, V i) → ℝ)
    (H : Term ι) (z : ∀ i, U i) :
    H.eval (fun w => P (fun i => (e i).symm (w i))) z =
      H.eval P (fun i => (e i).symm (z i)) := by
  simp only [Term.eval, sum_filter, cond_reencode]
  refine Fintype.sum_equiv (Equiv.piCongrRight (fun i => (e i).symm)) _ _ fun w => ?_
  simp
  rfl

end Transport

private theorem obs_identity_types {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (x : ∀ i, V i) :
    (F.map r).eval M.joint x = cond M.joint {r 1} {r 0} x := by
  classical
  let e (i : Fin n) := Fintype.equivFin (V i)
  have he := necessary_observational_identity n G hG r hr hv
    (fun i => Fintype.card (V i)) (reencode M e) (fun i => e i (x i))
  change (F.map r).eval (fun z => M.joint (fun i => (e i).symm (z i))) _ =
    cond (fun z => M.joint (fun i => (e i).symm (z i))) _ _ _ at he
  simpa only [eval_reencode, cond_reencode, Equiv.symm_apply_apply] using he

private def pairTerm {ι : Type*} [DecidableEq ι] (t y a b : ι) : Term ι :=
  ⟨{a,b}, [(a,{t}), (b,{t}), (y,{b,a,t})]⟩

private theorem mapped_eq_pair {n : ℕ} (r : Fin 4 → Fin n) :
    F.map r = pairTerm (r 0) (r 1) (r 2) (r 3) := by
  have h : ({r 0,r 2,r 3} : Finset (Fin n)) = {r 3,r 2,r 0} := by ext i; simp [or_assoc,or_comm]
  simp [F, Term.map, pairTerm, h]

private theorem pairTerm_swap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (P : (∀ i, V i) → ℝ) (x : ∀ i, V i) (t y a b : ι) :
    (pairTerm t y a b).eval P x = (pairTerm t y b a).eval P x := by
  have h : ({b,a,t} : Finset ι) = {a,b,t} := insert_comm ..
  have hs : ({a,b} : Finset ι) = {b,a} := insert_comm a b ∅
  simp only [Term.eval, pairTerm, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, h, mul_one]
  rw [hs]
  apply sum_congr rfl
  intro z _
  ring

section ShapeAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private def pairSlice (a b : ι) (ea : Fin 2 ≃ V a) (eb : Fin 2 ≃ V b)
    (x : ∀ i, V i) (u v : Fin 2) : ∀ i, V i :=
  Function.update (Function.update x a (ea u)) b (eb v)

private def det2 (p : Fin 2 → Fin 2 → ℝ) : ℝ :=
  p 0 0 * p 1 1 - p 0 1 * p 1 0

private theorem formula_factored (P : (∀ i, V i) → ℝ) (hP : ∀ z, 0 < P z)
    (a b t y : ι) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (hya : y ≠ a)
    (hyb : y ≠ b) (ea : Fin 2 ≃ V a) (eb : Fin 2 ≃ V b) (x : ∀ i, V i) :
    let z := pairSlice a b ea eb x
    let p (u v : Fin 2) := cond P {a,b} {t} (z u v)
    let q (u v : Fin 2) := cond P {y} {b,a,t} (z u v)
    (pairTerm t y a b).eval P x - cond P {y} {t} x =
      det2 p * (q 0 1 + q 1 0 - q 0 0 - q 1 1) := by
  classical
  let z := pairSlice a b ea eb x
  let p (u v : Fin 2) := cond P {a,b} {t} (z u v)
  let q (u v : Fin 2) := cond P {y} {b,a,t} (z u v)
  have changeSum {j : ι} (e : Fin 2 ≃ V j) (h : V j → ℝ) :
      ∑ w : Fin 2, h (e w) = ∑ w : V j, h w := Fintype.sum_equiv e _ _ (fun _ => rfl)
  have pa (u v : Fin 2) : ∑ w : Fin 2, p u w = cond P {a} {t} (z u v) := by
    have e := sum_cond_insert_shape10 P {t} b {a}
      (by simp [hab.symm, hbt]) (Function.update x a (ea u))
    have hs : ({a, b} : Finset ι) = {b, a} := insert_comm a b ∅
    simp only [z, p, hs, pairSlice]
    rw [changeSum eb (fun w => cond P {b,a} {t} (Function.update (Function.update x a (ea u)) b w)), e]
    apply cond_congr
    simp [Function.update_of_ne hab, Function.update_of_ne hbt.symm]
  have pb (u v : Fin 2) : ∑ w : Fin 2, p w v = cond P {b} {t} (z u v) := by
    have hup (w v : Fin 2) := Function.update_comm hab (ea w) (eb v) x
    have e := sum_cond_insert_shape10 P {t} a {b}
      (by simp [hab, hat]) (Function.update x b (eb v))
    simp only [z, p, pairSlice, hup]
    rw [changeSum ea (fun w => cond P {a,b} {t} (Function.update (Function.update x b (eb v)) a w)), e]
    apply cond_congr
    simp [Function.update_of_ne hab.symm, Function.update_of_ne hat.symm]
  have pe : ∑ u, ∑ v, p u v = 1 := by
    simp only [fun u => pa u (0 : Fin 2)]
    have e := sum_cond_one P (show a ∉ ({t} : Finset ι) by simp [hat]) x
      (marg_pos (fun w => (hP w).le) {t} (hP x))
    rw [← e, ← changeSum ea]
    apply sum_congr rfl
    intro u _
    apply cond_congr
    simp [z, pairSlice, Function.update_of_ne hab, Function.update_of_ne hbt.symm]
  have heval : (pairTerm t y a b).eval P x =
      ∑ u : Fin 2, ∑ v : Fin 2, ((∑ w, p u w) * (∑ w, p w v)) * q u v := by
    unfold Term.eval
    change (∑ w ∈ off (insert a (insert b ∅)) x, _) = _
    rw [sum_off_insert (by simp [hab]), sum_off_insert (notMem_empty b), off_empty, sum_singleton]
    rw [sum_comm, ← changeSum ea]
    apply sum_congr rfl
    intro u _
    rw [← changeSum eb]
    apply sum_congr rfl
    intro v _
    rw [pa u v, pb u v]
    simp only [pairTerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, q, z, pairSlice]
    rw [Function.update_comm hab]
    ring
  have htot := shape10_total_pair P hP x a b t y hab hat hbt hya hyb
  rw [← changeSum ea] at htot
  have htot' : cond P {y} {t} x = ∑ u, ∑ v, p u v * q u v := by
    rw [htot]
    apply sum_congr rfl
    intro u _
    rw [← changeSum eb]
    rfl
  change _ = det2 p * _
  rw [det2, ← binaryFormulaDifference_two p q pe, heval, htot']
  simp only [binaryFormulaDifference, ← sum_sub_distrib, sub_mul]

private theorem condition_det_nonzero (P : (∀ i, V i) → ℝ) (a b t : ι)
    (hat : a ≠ t) (hbt : b ≠ t) (ea : Fin 2 ≃ V a) (eb : Fin 2 ≃ V b) (x : ∀ i, V i)
    (hm : marg P {t} x ≠ 0)
    (h : det2 (fun u v => marg P {a,b,t} (pairSlice a b ea eb x u v)) ≠ 0) :
    det2 (fun u v => cond P {a,b} {t} (pairSlice a b ea eb x u v)) ≠ 0 := by
  have he (u v : Fin 2) : marg P {t} (pairSlice a b ea eb x u v) = marg P {t} x := by
    apply marg_congr
    simp [pairSlice, Function.update_of_ne hat.symm, Function.update_of_ne hbt.symm]
  simp only [det2, cond, insert_union, singleton_union, he] at *
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div]
  exact div_ne_zero h (mul_ne_zero hm hm)

/-- A nonzero two by two margin determinant forces some outcome
probability to change across the two values of the column variable. -/
private theorem cond_contrast_of_det (l w : Fin 2 → Fin 2 → ℝ)
    (p : Fin 2 → ℝ) (hp : ∀ i, p i ≠ 0)
    (hw : ∀ i j, w i j = l i j / p j)
    (h : det2 l ≠ 0) :
    ∃ i, w i 0 ≠ w i 1 := by
  by_contra! e
  have e₀ := (div_eq_div_iff (hp 0) (hp 1)).mp (by simpa only [hw] using e 0)
  have e₁ := (div_eq_div_iff (hp 0) (hp 1)).mp (by simpa only [hw] using e 1)
  apply h
  apply (mul_left_cancel₀ (hp 1))
  rw [mul_zero, det2]
  calc
    _ = l 1 1 * (l 0 0 * p 1) - l 0 1 * (l 1 0 * p 1) := by ring
    _ = 0 := by rw [e₀, e₁]; ring

end ShapeAlgebra

private abbrev Side {ι : Type*} (A : ι → Prop) (i : ι) :=
  { k : Unit // A i } → ZMod 2

private instance {ι : Type*} (A : ι → Prop) [DecidablePred A] (i : ι) :
    Fintype (Side A i) := inferInstanceAs (Fintype ({ k : Unit // A i } → ZMod 2))

private instance {ι : Type*} (A : ι → Prop) [DecidablePred A] (i : ι) :
    DecidableEq (Side A i) := inferInstanceAs (DecidableEq ({ k : Unit // A i } → ZMod 2))

private def sideEquiv {ι : Type*} {A : ι → Prop} {i : ι} {V : ι → Type*}
    (h : ¬ A i) : V i ≃ V i × Side A i where
  toFun v := (v, fun _ => 0)
  invFun v := v.1
  left_inv _ := rfl
  right_inv v := Prod.ext rfl (funext fun k => False.elim (h k.2))

/-- Transmit an extra bit from s to the chosen directed descendants.
Each original coordinate keeps its original conditional table. -/
private theorem copy_channel {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {V : Fin n → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (s : Fin n) (A : Fin n → Prop) [DecidablePred A]
    (p : ∀ i, A i → Fin n)
    (hp : ∀ i (hi : A i), p i hi ∈ G i ∧ (p i hi = s ∨ A (p i hi)))
    (bit : V s → ZMod 2) :
    ∃ K : Kernel G (fun i => V i × Side A i),
      ∀ (D : Finset (Fin n)) (x : ∀ i, V i × Side A i),
        marg K.joint D x =
          (by
            classical
            exact ∑ z ∈ univ.filter (fun z : ∀ i, V i =>
              ∀ i ∈ D, (z i, fun _ : {k : Unit // A i} => bit (z s)) = x i), M.joint z) := by
  classical
  let proj (x : ∀ i, V i × Side A i) (i : Fin n) := (x i).1
  let enc (z : ∀ i, V i) (i : Fin n) : V i × Side A i := (z i, fun _ => bit (z s))
  let read (x : ∀ i, V i × Side A i) (j : Fin n) := if e : j = s then bit (e ▸ (x j).1)
    else if h : A j then (x j).2 ⟨(), h⟩ else 0
  let c (i : Fin n) (x : ∀ i, V i × Side A i) (v : V i × Side A i) : ℝ :=
    M.cpt i (proj x) v.1 * (if v.2 = (fun k : { k : Unit // A i } => read x (p i k.2)) then 1 else 0)
  let K : Kernel G (fun i => V i × Side A i) := {
    cpt := c
    local_ := by
      intro i x x' h
      funext v
      have he (k : { k : Unit // A i }) :
          read x (p i k.2) = read x' (p i k.2) := by
        dsimp only [read]
        rw [h _ (hp i k.2).1]
      have ep : (fun k : { k : Unit // A i } => read x (p i k.2)) =
          (fun k => read x' (p i k.2)) := funext he
      dsimp only [c]
      rw [ep, M.local_ i _ _ (fun j hj => congrArg Prod.fst (h j hj))]
    nonneg := by
      intro i x v
      exact mul_nonneg (M.pos i _ _).le (by split <;> norm_num)
    norm := by
      intro i x
      rw [Fintype.sum_prod_type]
      change ∑ a : V i, ∑ v : Side A i,
        M.cpt i (proj x) a * (if v = (fun k => read x (p i k.2)) then 1 else 0) = 1
      simp only [← mul_sum]
      rw [show (∑ v : Side A i, if v = (fun k => read x (p i k.2)) then (1 : ℝ) else 0) = 1 by
        rw [sum_eq_single (fun k => read x (p i k.2))]
        · exact if_pos rfl
        · intro v _ hv
          exact if_neg hv
        · simp]
      simp only [mul_one, M.norm] }
  refine ⟨K, ?_⟩
  have hh (z : ∀ i, V i) (j : Fin n) (hj : j = s ∨ A j) :
      read (enc z) j = bit (z s) := by
    rcases hj with rfl | hj
    · simp [read, enc]
    · by_cases he : j = s
      · subst j; simp [read, enc]
      · simp [read, enc, he, hj]
  have henc (z : ∀ i, V i) : K.joint (enc z) = M.joint z := by
    unfold Kernel.joint Model.joint
    apply prod_congr rfl
    intro i _
    change c i (enc z) (enc z i) = _
    dsimp only [c, proj]
    have he : (enc z i).2 = (fun k => read (enc z) (p i k.2)) :=
      funext fun k => (hh z _ (hp i k.2).2).symm
    rw [if_pos he, mul_one]
  have nonneg (x : ∀ i, V i × Side A i) : 0 ≤ K.joint x :=
    prod_nonneg fun i _ => K.nonneg i x (x i)
  have hele (x : ∀ i, V i × Side A i) (hx : 0 < K.joint x) : enc (proj x) = x := by
    have he (i : Fin n) (k : { k : Unit // A i }) : (x i).2 k = read x (p i k.2) := by
      by_contra hn
      have hz : c i x (x i) = 0 := by
        dsimp only [c]
        have hne : (x i).2 ≠ (fun j => read x (p i j.2)) := fun h => hn (congrFun h k)
        rw [if_neg hne, mul_zero]
      exact hx.ne' (prod_eq_zero (mem_univ i) hz)
    obtain ⟨rk, hrk⟩ := hG
    have hr (i : Fin n) : ∀ k : { k : Unit // A i }, (x i).2 k = bit ((x s).1) := by
      induction i using (measure rk).wf.induction with
      | h i ih =>
        intro k
        rw [he i k]
        obtain ⟨hp₁, hp₂⟩ := hp i k.2
        rcases hp₂ with eq | ha
        · simp [read, eq]
        · by_cases h : p i k.2 = s
          · simp [read, h]
          · simp only [read, h, ha, dif_neg, dif_pos]
            exact ih _ (hrk i _ hp₁) ⟨(), ha⟩
    funext i
    exact Prod.ext rfl (funext fun k => (hr i k).symm)
  intro D x
  unfold marg
  conv_lhs => rw [← sum_filter_add_sum_filter_not _ (fun w => 0 < K.joint w) K.joint]
  have hz (S : Finset (∀ i, V i × Side A i)) :
      ∑ w ∈ S.filter (fun w => ¬ 0 < K.joint w), K.joint w = 0 := by
    apply sum_eq_zero
    intro w hw
    simp only [mem_filter] at hw
    exact (nonneg w).antisymm' (le_of_not_gt hw.2)
  rw [hz, add_zero]
  refine sum_nbij' proj enc ?_ ?_ ?_ ?_ ?_
  · intro w hw
    have hmem := mem_filter.mp hw
    rw [mem_filter]
    exact ⟨mem_univ _, fun i hi => by
      change enc (proj w) i = x i
      rw [hele w hmem.2]
      have hh := hmem.1
      simp only [mem_filter, mem_univ, true_and] at hh
      exact hh i hi⟩
  · intro z hz
    simp only [mem_filter, mem_univ, true_and, henc] at hz ⊢
    exact ⟨hz, prod_pos fun i _ => M.pos i z (z i)⟩
  · exact fun w hw => hele w (mem_filter.mp hw).2
  · exact fun z _ => rfl
  · intro w hw
    rw [← henc, hele w (mem_filter.mp hw).2]

private def cutParent {n : ℕ} {G : Graph (Fin n)} {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (b : Fin n) (v₀ : V b) : Model (under G {b}) V where
  cpt i z v := M.cpt i (Function.update z b v₀) v
  local_ i z z' e := by
    apply M.local_
    intro j hj
    by_cases h : j = b
    · subst j; simp
    · simp only [Function.update_of_ne h]
      exact e j (mem_sdiff.mpr ⟨hj, by simpa⟩)
  norm i z := M.norm i _
  pos i z v := M.pos i _ v

private theorem cutParent_marg {n : ℕ} {G : Graph (Fin n)} {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (hG : Acyclic G) (b : Fin n) (v₀ : V b) (D : Finset (Fin n))
    (hd : ∀ i ∈ D, i ≠ b → ¬ Via G b i) (x : ∀ i, V i) :
    marg M.joint D x = marg (cutParent M b v₀).joint D x := by
  classical
  let R := (univ : Finset (Fin n)).filter (fun i => ∃ j ∈ D, Via G i j)
  let f (z : ∀ i, V i) : ℝ := if ∀ i ∈ D, z i = x i then 1 else 0
  have hR (i : Fin n) (hi : i ∈ R) (j : Fin n) (hj : j ∈ G i) : j ∈ R := by
    obtain ⟨k, hk, hik⟩ := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ j, k, hk, hik.head hj⟩
  have hF (z z' : ∀ i, V i) (e : ∀ i ∉ univ \ R, z i = z' i) :
      f z = f z' := by
    have hD (i : Fin n) (hi : i ∈ D) : i ∈ R :=
      mem_filter.mpr ⟨mem_univ i, i, hi, Relation.ReflTransGen.refl⟩
    simp only [f]
    congr 1
    exact propext (forall₂_congr (fun i hi => by simp [e i (by simp [hD i hi])]))
  have split {H : Graph (Fin n)} (N : Model H V) (hH : Acyclic H)
      (hc : ∀ i ∈ R, ∀ j ∈ H i, j ∈ R) :
      marg N.joint D x = ∑ z ∈ off R x, f z * ∏ i ∈ R, N.cpt i z (z i) := by
    rw [← sum_off_eliminate N hH x univ f R (subset_univ _) hF (fun i hi j hj _ => hc i hi j hj)]
    unfold marg
    rw [sum_filter]
    simp only [off, mem_univ, not_true, IsEmpty.forall_iff, implies_true, filter_true_of_mem]
    apply sum_congr rfl
    intro z _
    by_cases hz : ∀ i ∈ D, z i = x i <;> simp [hz, f, Model.joint]
  have hH : Acyclic (under G {b}) := by
    obtain ⟨k, hk⟩ := hG
    exact ⟨k, fun i j hj => hk i j (mem_sdiff.mp hj).1⟩
  rw [split M hG hR, split (cutParent M b v₀) hH
    (fun i hi j hj => hR i hi j (mem_sdiff.mp hj).1)]
  apply sum_congr rfl
  intro z _
  congr 1
  apply prod_congr rfl
  intro i hi
  have hb : b ∉ G i := by
    intro e
    obtain ⟨j, hj, hij⟩ := (mem_filter.mp hi).2
    have hbj : Via G b j := hij.head e
    by_cases h : j = b
    · subst j
      obtain ⟨k, hk⟩ := hG
      have hbki := hk i b e
      have hib : i ≠ b := fun hh => Nat.lt_irrefl _ (hh ▸ hbki)
      exact Nat.lt_asymm hbki (via_rank_lt k hk hij hib)
    · exact hd j hj h hbj
  exact congrFun (M.local_ i z _ (fun j hj => (Function.update_of_ne
    (fun h : j = b => hb (h ▸ hj)) ..).symm)) (z i)


section Thinning

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

private def thinModel (M : Model G V) (b : ι) (e : Fin 2 ≃ V b)
    (s : ℝ) (hs : 0 < s) (ht : s < 1) : Model G V where
  cpt i z v := if h : i = b then
    if h ▸ v = e 1 then s * M.cpt i z v
    else M.cpt i z v + (1 - s) * M.cpt i z (h.symm ▸ e 1)
    else M.cpt i z v
  local_ i z z' h := by rw [M.local_ i z z' h]
  pos i z v := by
    split
    · split
      · exact mul_pos hs (M.pos ..)
      · exact add_pos (M.pos ..) (mul_pos (sub_pos.mpr ht) (M.pos ..))
    · exact M.pos ..
  norm i z := by
    by_cases hi : i = b
    · subst i
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fin.sum_univ_two]
      have he : e 0 ≠ e 1 := e.injective.ne (by decide)
      simp [he]
      have h := M.norm b z
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fin.sum_univ_two] at h
      linarith
    · simpa only [dif_neg hi] using M.norm i z

private theorem thin_joint (M : Model G V) (b : ι) (e : Fin 2 ≃ V b)
    (hn : ∀ i, b ∉ G i) (s : ℝ) (hs : 0 < s) (ht : s < 1) (z : ∀ i, V i) :
    (thinModel M b e s hs ht).joint z =
      if z b = e 1 then s * M.joint z
      else M.joint z + (1 - s) * M.joint (Function.update z b (e 1)) := by
  classical
  let N := thinModel M b e s hs ht
  let U := (univ : Finset ι).erase b
  have fact (J : Model G V) (w : ∀ i, V i) :
      J.joint w = (∏ i ∈ U, J.cpt i w (w i)) * J.cpt b w (w b) :=
    (prod_erase_mul _ _ (mem_univ b)).symm
  have he : (∏ i ∈ U, N.cpt i z (z i)) = ∏ i ∈ U, M.cpt i z (z i) := by
    apply prod_congr rfl
    intro i hi
    simp [N, thinModel, (mem_erase.mp hi).1]
  have val (i : ι) (hi : i ≠ b) : Function.update z b (e 1) i = z i :=
    Function.update_of_ne hi _ _
  have hl (i : ι) : M.cpt i (Function.update z b (e 1)) = M.cpt i z :=
    M.local_ i _ _ fun j hj => val j (fun h => hn i (h ▸ hj))
  have he' : (∏ i ∈ U, M.cpt i (Function.update z b (e 1)) (Function.update z b (e 1) i)) =
      ∏ i ∈ U, M.cpt i z (z i) := by
    apply prod_congr rfl
    intro i hi
    rw [hl i, val i (mem_erase.mp hi).1]
  change N.joint z = _
  rw [fact N z, fact M z, fact M (Function.update z b (e 1)), he, he']
  rw [hl b, Function.update_self]
  by_cases hz : z b = e 1 <;> simp [N, thinModel, hz] <;> ring

private theorem marg_update_sum (P : (∀ i, V i) → ℝ)
    (b : ι) (D : Finset ι) (hb : b ∉ D) (v w : V b) (x : ∀ i, V i) :
    marg (fun z => P (Function.update z b w)) (insert b D) (Function.update x b v) =
      marg P (insert b D) (Function.update x b w) := by
  classical
  unfold marg
  refine sum_nbij' (fun z => Function.update z b w) (fun z => Function.update z b v) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i hi
    by_cases h : i = b
    · subst i; simp
    · have he := (mem_filter.mp hz).2 i hi
      simpa only [Function.update_of_ne h] using he
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro i hi
    by_cases h : i = b
    · subst i; simp
    · have he := (mem_filter.mp hz).2 i hi
      simpa only [Function.update_of_ne h] using he
  · intro z hz
    rw [Function.update_idem]
    have hz' := (mem_filter.mp hz).2 b (mem_insert_self ..)
    rw [Function.update_self] at hz'
    rw [← hz', Function.update_eq_self]
  · intro z hz
    rw [Function.update_idem]
    have hz' := (mem_filter.mp hz).2 b (mem_insert_self ..)
    rw [Function.update_self] at hz'
    rw [← hz', Function.update_eq_self]
  · exact fun _ _ => rfl

private theorem thin_marg (M : Model G V) (b : ι) (e : Fin 2 ≃ V b)
    (hn : ∀ i, b ∉ G i) (s : ℝ) (hs : 0 < s) (ht : s < 1)
    (D : Finset ι) (hb : b ∉ D) (x : ∀ i, V i) (v : Fin 2) :
    let N := thinModel M b e s hs ht
    let m (j : Fin 2) := marg M.joint (insert b D) (Function.update x b (e j))
    marg N.joint (insert b D) (Function.update x b (e v)) =
      if v = 1 then s * m 1 else m 0 + (1-s) * m 1 := by
  classical
  dsimp only
  have eq (z : ∀ i, V i)
      (hz : z ∈ univ.filter (fun w => ∀ i ∈ insert b D,
        w i = Function.update x b (e v) i)) : z b = e v := by
    simpa using (mem_filter.mp hz).2 b (mem_insert_self ..)
  unfold marg
  simp only [thin_joint M b e hn s hs ht]
  have isbit : v = 0 ∨ v = 1 := by omega
  rcases isbit with rfl | rfl
  · rw [if_neg (by decide : (0 : Fin 2) ≠ 1)]
    have he := marg_update_sum M.joint b D hb (e 0) (e 1) x
    unfold marg at he
    rw [← he, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun z hz => by rw [eq z hz, if_neg (e.injective.ne (by decide))]
  · rw [if_pos rfl, mul_sum]
    exact sum_congr rfl fun z hz => by rw [eq z hz, if_pos rfl]

end Thinning

section Tables

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private def pairMass (P : (∀ i, V i) → ℝ) (a b t : ι)
    (ea : Fin 2 ≃ V a) (eb : Fin 2 ≃ V b) (x : ∀ i, V i) (u v : Fin 2) : ℝ :=
  marg P {b,a,t} (pairSlice a b ea eb x u v)

private def outcomeMass (P : (∀ i, V i) → ℝ) (a b t y : ι)
    (ea : Fin 2 ≃ V a) (eb : Fin 2 ≃ V b) (x : ∀ i, V i) (u v : Fin 2) : ℝ :=
  marg P {b,y,a,t} (pairSlice a b ea eb x u v)

private def interactionPoly (L N : Fin 2 → Fin 2 → ℝ) : ℝ :=
  (N 0 0 * L 0 1 - N 0 1 * L 0 0) * (L 1 0 * L 1 1) -
    (N 1 0 * L 1 1 - N 1 1 * L 1 0) * (L 0 0 * L 0 1)

private theorem interactionPoly_iff (L N : Fin 2 → Fin 2 → ℝ) (hp : ∀ u v, L u v ≠ 0) :
    interactionPoly L N = 0 ↔
      N 0 0 / L 0 0 - N 0 1 / L 0 1 = N 1 0 / L 1 0 - N 1 1 / L 1 1 := by
  simp only [interactionPoly, sub_eq_zero]
  rw [div_sub_div _ _ (hp 0 0) (hp 0 1), div_sub_div _ _ (hp 1 0) (hp 1 1),
    div_eq_div_iff (mul_ne_zero (hp 0 0) (hp 0 1)) (mul_ne_zero (hp 1 0) (hp 1 1))]
  ac_nf

private theorem interaction_product_zero (P : (∀ i, V i) → ℝ) (hP : ∀ z, 0 < P z)
    (a b t y : ι) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (hya : y ≠ a)
    (hyb : y ≠ b) (ea : Fin 2 ≃ V a) (eb : Fin 2 ≃ V b) (x : ∀ i, V i)
    (he : (pairTerm t y a b).eval P x = cond P {y} {t} x) :
    let L := pairMass P a b t ea eb x
    let N := outcomeMass P a b t y ea eb x
    det2 L * interactionPoly L N = 0 := by
  dsimp only
  by_cases h : det2 (pairMass P a b t ea eb x) = 0
  · rw [h, zero_mul]
  have hp : ∀ D z, 0 < marg P D z := fun D z => marg_pos (fun w => (hP w).le) D (hP z)
  have hm : marg P {t} x ≠ 0 := (hp _ _).ne'
  have he' := formula_factored P hP a b t y hab hat hbt hya hyb ea eb x
  dsimp only at he'
  rw [he, sub_self] at he'
  have hset : ({a,b,t} : Finset ι) = {b,a,t} := insert_comm ..
  have hn := condition_det_nonzero P a b t hat hbt ea eb x hm (by rw [hset]; exact h)
  have eq := (mul_eq_zero.mp he'.symm).resolve_left hn
  have hy : ({y} : Finset ι) ∪ {b,a,t} = {b,y,a,t} := by
    rw [singleton_union, insert_comm]
  simp only [cond, hy] at eq
  let L := pairMass P a b t ea eb x
  let N := outcomeMass P a b t y ea eb x
  change N 0 1 / L 0 1 + N 1 0 / L 1 0 - N 0 0 / L 0 0 - N 1 1 / L 1 1 = 0 at eq
  change det2 L * interactionPoly L N = 0
  rw [(interactionPoly_iff L N (fun _ _ => (hp _ _).ne')).2 (by linarith only [eq]), mul_zero]

private theorem kernel_interaction_product_zero {G : Graph ι} (K : Kernel G V)
    (a b t y : ι) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (hya : y ≠ a)
    (hyb : y ≠ b) (ea : Fin 2 ≃ V a) (eb : Fin 2 ≃ V b) (x : ∀ i, V i)
    (he : ∀ M : Model G V, (pairTerm t y a b).eval M.joint x = cond M.joint {y} {t} x) :
    let L := pairMass K.joint a b t ea eb x
    let N := outcomeMass K.joint a b t y ea eb x
    det2 L * interactionPoly L N = 0 := by
  let g (s : ℝ) := det2 (pairMass (K.smoothJoint s) a b t ea eb x) *
    interactionPoly (pairMass (K.smoothJoint s) a b t ea eb x)
      (outcomeMass (K.smoothJoint s) a b t y ea eb x)
  have hc : Continuous g := by
    unfold g det2 interactionPoly pairMass outcomeMass
    repeat' first | apply Continuous.mul | apply Continuous.sub | exact K.continuous_marg _ _
  change det2 _ * interactionPoly _ _ = 0
  rw [← K.smoothJoint_zero]
  change g 0 = 0
  by_contra hn
  have hm : g ⁻¹' ({0}ᶜ : Set ℝ) ∈ nhds 0 :=
    (isOpen_compl_singleton.preimage hc).mem_nhds hn
  obtain ⟨e, hepos, hs⟩ := Metric.mem_nhds_iff.mp hm
  let s : ℝ := min (e / 2) (1 / 2)
  have hp : 0 < s := lt_min (by linarith) (by norm_num)
  have ht : s ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hb : s ∈ Metric.ball 0 e := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hp]
    exact (min_le_left _ _).trans_lt (by linarith)
  let M := K.smooth s hp ht
  exact hs hb (interaction_product_zero M.joint (fun z => prod_pos fun i _ => M.pos i z (z i))
    a b t y hab hat hbt hya hyb ea eb x (he M))

end Tables

private theorem channel_path {n : ℕ} {G : Graph (Fin n)} (t a b y : Fin n)
    (hyt : y ≠ t) (hya : y ≠ a) (hyb : y ≠ b)
    (h : Via (bar (under G {t}) {a,b}) a y) :
    ∃ (A : Fin n → Prop) (p : ∀ i, A i → Fin n),
      A y ∧ ¬ A t ∧ ¬ A a ∧ ¬ A b ∧
      (∀ i (hi : A i), p i hi ∈ G i ∧ (p i hi = a ∨ A (p i hi))) := by
  classical
  let H := bar (under G {t}) {a,b}
  let A i := i ≠ a ∧ i ≠ t ∧ Via H a i
  have pick (i : Fin n) (hi : A i) : ∃ j, j ∈ G i ∧ (j = a ∨ A j) := by
    rcases hi.2.2.cases_tail with he | ⟨j, hj, he⟩
    · exact False.elim (hi.1 he)
    · have he' : j ∈ (under G {t}) i := by
        unfold H bar at he
        split at he
        · simp at he
        · exact he
      rw [under, mem_sdiff, mem_singleton] at he'
      exact ⟨j, he'.1, or_iff_not_imp_left.mpr fun hn => ⟨hn, he'.2, hj⟩⟩
  refine ⟨A, fun i hi => (pick i hi).choose, ⟨hya, hyt, h⟩, fun h => h.2.1 rfl,
    fun h => h.1 rfl, ?_, fun i hi => (pick i hi).choose_spec⟩
  intro hb
  rcases hb.2.2.cases_tail with he | ⟨j, _, he⟩
  · exact hb.1 he
  · simpa [H, bar] using he

private def ObsIdentity {n : ℕ} (G : Graph (Fin n)) (t y a b : Fin n) : Prop :=
  ∀ (V : Fin n → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (x : ∀ i, V i),
    (pairTerm t y a b).eval M.joint x = cond M.joint {y} {t} x

private def bitValue {n : ℕ} {W : Finset (Fin n)} {i : Fin n} (b : Fin 2) : Bits W i :=
  (b, fun _ => 0)

private def bitEquiv {n : ℕ} {W : Finset (Fin n)} {i : Fin n} (hi : i ∈ W) :
    Fin 2 ≃ Bits W i where
  toFun := bitValue
  invFun x := x.1
  left_inv _ := rfl
  right_inv x := Prod.ext rfl (funext fun k => False.elim (k.2 hi))

private theorem paired_dependences {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (t y a b : Fin n) (hat : a ≠ t) (hbt : b ≠ t) (hyt : y ≠ t)
    (hab : a ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hAB : ¬ DSep G {a} {b} {t}) (hYB : ¬ DSep G {y} {b} {a,t}) :
    let V := Bits ({a,b,t} : Finset (Fin n))
    ∃ (M : Model G V) (x : ∀ i, V i), let ea := bitEquiv (show a ∈ ({a,b,t} : Finset (Fin n)) by simp)
      let eb := bitEquiv (show b ∈ ({a,b,t} : Finset (Fin n)) by simp)
      let L := pairMass M.joint a b t ea eb x
      let N := outcomeMass M.joint a b t y ea eb x
      det2 L ≠ 0 ∧ N 0 0 / L 0 0 ≠ N 0 1 / L 0 1 := by
  classical
  let W : Finset (Fin n) := {a,b,t}
  let V := Bits W
  let ea := bitEquiv (show a ∈ W by simp [W])
  let eb := bitEquiv (show b ∈ W by simp [W])
  let z (i : Fin n) : V i := bitValue 0
  let D (u v : Fin 2) : Finset (Fin n) × (∀ i, V i) :=
    (W, fun i => (if i = a then u else if i = b then v else 0, fun _ => 0))
  let E (u v : Fin 2) : Finset (Fin n) × (∀ i, V i) :=
    (insert y (insert b {a,t}), fun i => (if i = y then u else if i = b then v else 0, fun _ => 0))
  obtain ⟨M, hM⟩ : ∃ M : Model G V, marginDeterminant D M.joint ≠ 0 :=
    determinant_of_connected G hG W a b {t} (by simp [hat]) (by simp [hbt]) hab
      (by simp [W]) hAB
  obtain ⟨N, hN⟩ : ∃ N : Model G V, marginDeterminant E N.joint ≠ 0 :=
    determinant_of_connected G hG W y b {a,t} (by simp [hya, hyt])
      (by simp [hab.symm, hbt]) hyb (by simp [W]; grind) hYB
  obtain ⟨J,hD,hE⟩ := combine_margin_determinants M N D E hM hN
  let x (u : Fin 2) := Function.update z y (bitValue u)
  have hset : ({b,a,t} : Finset (Fin n)) = W := insert_comm ..
  have hset' : ({b,y,a,t} : Finset (Fin n)) = (E 0 0).1 := insert_comm ..
  have eD (u v w : Fin 2) :
      pairMass J.joint a b t ea eb (x w) u v = marg J.joint (D u v).1 (D u v).2 := by
    unfold pairMass
    rw [hset]
    apply marg_congr
    intro i hi
    have h : i = a ∨ i = b ∨ i = t := by simpa [W, D] using hi
    rcases h with rfl | rfl | rfl
    · simp [D, x, pairSlice, Function.update_of_ne hab, ea, bitEquiv, bitValue] <;> rfl
    · simp [D, x, pairSlice, hab.symm, eb, bitEquiv, bitValue] <;> rfl
    · simp [D, x, z, pairSlice, Function.update_of_ne hat.symm,
        Function.update_of_ne hbt.symm, Function.update_of_ne hyt.symm, hat.symm, hbt.symm, hyt.symm, bitValue] <;> rfl
  have eE (u v : Fin 2) :
      outcomeMass J.joint a b t y ea eb (x u) 0 v = marg J.joint (E u v).1 (E u v).2 := by
    unfold outcomeMass
    rw [hset']
    apply marg_congr
    intro i hi
    have hi' : i = y ∨ i = b ∨ i = a ∨ i = t := by simpa [E] using hi
    rcases hi' with rfl | rfl | rfl | rfl
    · simp [E, x, pairSlice, Function.update_of_ne hya, Function.update_of_ne hyb, bitValue] <;> rfl
    · simp [E, x, pairSlice, hyb.symm, eb, bitEquiv, bitValue] <;> rfl
    · simp [E, x, pairSlice, Function.update_of_ne hab, hab, hya.symm, ea, bitEquiv, bitValue] <;> rfl
    · simp [E, x, z, pairSlice, Function.update_of_ne hat.symm,
        Function.update_of_ne hbt.symm, Function.update_of_ne hyt.symm, hat.symm, hbt.symm, hyt.symm, bitValue] <;> rfl
  let l (u v : Fin 2) := marg J.joint (E u v).1 (E u v).2
  let p (v : Fin 2) := pairMass J.joint a b t ea eb (x 0) 0 v
  let w (u v : Fin 2) := outcomeMass J.joint a b t y ea eb (x u) 0 v /
    pairMass J.joint a b t ea eb (x u) 0 v
  obtain ⟨k, hk⟩ := cond_contrast_of_det l w p (fun v =>
    (marg_pos (fun z => prod_nonneg fun i _ => (J.pos i z (z i)).le)
      _ (prod_pos fun i _ => J.pos i _ _)).ne')
    (fun i j => by simp only [w, l, p, eD, eE]) hE
  refine ⟨J, x k, ?_, hk⟩
  change det2 (pairMass J.joint a b t ea eb (x k)) ≠ 0
  simpa only [det2, eD, marginDeterminant] using hD

private theorem obs_path_contradiction {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (t y a b : Fin n) (x : ∀ i, V i)
    (ea : Fin 2 ≃ V a) (eb : Fin 2 ≃ V b)
    (hat : a ≠ t) (hbt : b ≠ t) (hyt : y ≠ t) (hab : a ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b)
    (path : Via (bar (under G {t}) {a,b}) a y)
    (hObs : ObsIdentity G t y a b)
    (hd : det2 (pairMass M.joint a b t ea eb x) ≠ 0)
    (hq : outcomeMass M.joint a b t y ea eb x 0 0 / pairMass M.joint a b t ea eb x 0 0 ≠
      outcomeMass M.joint a b t y ea eb x 0 1 / pairMass M.joint a b t ea eb x 0 1) :
    False := by
  classical
  obtain ⟨A,p,hAy,hAt,hAa,hAb,hp⟩ := channel_path t a b y hyt hya hyb path
  let bit (v : V a) : ZMod 2 := if v = ea 0 then 1 else 0
  obtain ⟨K,hK⟩ := copy_channel hG M a A p hp bit
  let V' (i : Fin n) := V i × Side A i
  let ea' := ea.trans (sideEquiv hAa)
  let eb' := eb.trans (sideEquiv hAb)
  let x' (i : Fin n) : V' i := (x i, fun _ => 1)
  let z := pairSlice a b ea eb x
  let z' := pairSlice a b ea' eb' x'
  let L := pairMass M.joint a b t ea eb x
  let N := outcomeMass M.joint a b t y ea eb x
  let L' := pairMass K.joint a b t ea' eb' x'
  let N' := outcomeMass K.joint a b t y ea' eb' x'
  have hl (u v : Fin 2) (i : Fin n) : (z' u v i).1 = z u v i := by
    by_cases h₁ : i = a
    · subst i; simp [z,z',pairSlice,ea',sideEquiv,Function.update_of_ne hab]
    by_cases h₂ : i = b
    · subst i; simp [z,z',pairSlice,eb',sideEquiv]
    simp [z,z',pairSlice,Function.update_of_ne h₁,Function.update_of_ne h₂,x']
  have no (i : Fin n) (h : i ∈ ({b,a,t} : Finset (Fin n))) : ¬ A i := by
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact hAb
    · exact hAa
    · exact hAt
  have m1 (u v : Fin 2) : L' u v = L u v := by
    change marg K.joint _ (z' u v) = marg M.joint ({b,a,t} : Finset (Fin n)) (z u v)
    rw [hK]
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [mem_filter, mem_univ, true_and]
    apply forall₂_congr
    intro i hi
    rw [Prod.mk.injEq, hl]
    exact and_iff_left (funext fun j => False.elim (no i hi j.2))
  have m2 (u v : Fin 2) : N' u v = if u = 0 then N u v else 0 := by
    let D : Finset (Fin n) := {b,y,a,t}
    have hfind (w : ∀ i, V i) :
        (∀ i ∈ D, (w i, fun _ : {j : Unit // A i} => bit (w a)) = z' u v i) ↔
          (∀ i ∈ D, w i = z u v i) ∧ u = 0 := by
      have hval : z u v a = ea u := by simp [z, pairSlice, Function.update_of_ne hab]
      have htag : (z' u v y).2 ⟨(),hAy⟩ = 1 := by
        simp [z', pairSlice, Function.update_of_ne hya, Function.update_of_ne hyb, x']
      constructor
      · intro h
        have hbase (i : Fin n) (hi : i ∈ D) : w i = z u v i :=
          (congrArg Prod.fst (h i hi)).trans (hl u v i)
        have hbit : bit (w a) = 1 :=
          (congrFun (congrArg Prod.snd (h y (by simp [D]))) ⟨(),hAy⟩).trans htag
        rw [hbase a (by simp [D]), hval] at hbit
        refine ⟨hbase, ?_⟩
        by_contra hn
        simp [bit, ea.injective.ne hn] at hbit
      · rintro ⟨he, rfl⟩ i hi
        refine Prod.ext ((he i hi).trans (hl 0 v i).symm) ?_
        have hbit : bit (w a) = 1 := by rw [he a (by simp [D]), hval]; simp [bit]
        by_cases hy : i = y
        · subst i
          exact funext fun j => hbit.trans (by simpa using htag.symm)
        · have hm : i ∈ ({b,a,t} : Finset (Fin n)) := by
            simpa [D, hy] using hi
          exact funext fun j => False.elim (no i hm j.2)
    change marg K.joint D (z' u v) = _
    rw [hK]
    by_cases he : u = 0
    · rw [if_pos he]
      unfold N outcomeMass marg
      apply sum_congr _ (fun _ _ => rfl)
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact (hfind w).trans (and_iff_left he)
    · rw [if_neg he]
      apply sum_eq_zero
      intro w hw
      simp only [mem_filter, mem_univ, true_and] at hw
      exact False.elim (he ((hfind w).mp hw).2)
  have hh := kernel_interaction_product_zero K a b t y hab hat hbt hya hyb ea' eb' x'
    (fun J => hObs V' J x')
  change det2 L' * interactionPoly L' N' = 0 at hh
  have hn : interactionPoly L' N' = 0 := (mul_eq_zero.mp hh).resolve_left (by
    simpa only [det2, m1] using hd)
  have hpos (u v : Fin 2) : L' u v ≠ 0 := by
    rw [m1]
    exact (marg_pos (fun z => prod_nonneg fun i _ => (M.pos i z (z i)).le) _
      (prod_pos fun i _ => M.pos i _ _)).ne'
  have e := (interactionPoly_iff L' N' hpos).mp hn
  simp only [m1, m2, if_pos rfl, if_neg (by decide : (1 : Fin 2) ≠ 0), zero_div, sub_zero] at e
  exact hq (sub_eq_zero.mp e)

private theorem obs_sink_contradiction {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (M : Model G V) (t y a b : Fin n) (x : ∀ i, V i)
    (ea : Fin 2 ≃ V a) (eb : Fin 2 ≃ V b)
    (hat : a ≠ t) (hbt : b ≠ t) (hyt : y ≠ t) (hab : a ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b)
    (hsink : ¬ Via G b a ∧ ¬ Via G b t ∧ ¬ Via G b y)
    (hObs : ObsIdentity G t y a b)
    (hd : det2 (pairMass M.joint a b t ea eb x) ≠ 0)
    (hq : outcomeMass M.joint a b t y ea eb x 0 0 / pairMass M.joint a b t ea eb x 0 0 ≠
      outcomeMass M.joint a b t y ea eb x 0 1 / pairMass M.joint a b t ea eb x 0 1) :
    False := by
  classical
  let H := under G {b}
  let cut := cutParent M b (eb 0)
  have sub : H.Sub G := fun _ _ e => (mem_sdiff.mp e).1
  have nos (i : Fin n) : b ∉ H i := by simp [H, under]
  let L := pairMass cut.joint a b t ea eb x
  let N := outcomeMass cut.joint a b t y ea eb x
  have hm (D : Finset (Fin n)) (hD : D ⊆ {b,y,a,t}) (z : ∀ i, V i) :
      marg M.joint D z = marg cut.joint D z := by
    apply cutParent_marg M hG
    intro i hi hn
    have h := hD hi
    simp only [mem_insert, mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact False.elim (hn rfl)
    · exact hsink.2.2
    · exact hsink.1
    · exact hsink.2.1
  have hl (u v : Fin 2) : L u v = pairMass M.joint a b t ea eb x u v := by
    exact (hm _ (by simp) _).symm
  have hN (u v : Fin 2) : N u v = outcomeMass M.joint a b t y ea eb x u v := (hm _ (by rfl) _).symm
  have hdet : det2 L ≠ 0 := by simpa only [det2, hl] using hd
  have pos (u v : Fin 2) : 0 < L u v :=
    marg_pos (fun z => prod_nonneg fun i _ => (cut.pos i z (z i)).le) _
      (prod_pos fun i _ => cut.pos i _ _)
  let p (u : Fin 2) := L u 1 / (L u 0 + L u 1)
  let d (u : Fin 2) := N u 0 / L u 0 - N u 1 / L u 1
  have hsum (u : Fin 2) : 0 < L u 0 + L u 1 := add_pos (pos u 0) (pos u 1)
  have hpless (u : Fin 2) : p u < 1 := by
    dsimp [p]; rw [div_lt_iff₀ (hsum u), one_mul]; linarith [pos u 0]
  have hdiff : p 0 ≠ p 1 := by
    intro he
    have h := (div_eq_div_iff (hsum 0).ne' (hsum 1).ne').mp he
    apply hdet
    unfold det2
    linarith only [h, show L 0 1 * (L 1 0 + L 1 1) -
        L 1 1 * (L 0 0 + L 0 1) = -(L 0 0 * L 1 1 - L 0 1 * L 1 0) by ring]
  have hd' : d 0 ≠ 0 := sub_ne_zero.mpr (by simpa only [hl, hN] using hq)
  obtain ⟨s,hs,ht,hs'⟩ := thinning_creates_interaction (p 0) (p 1) (d 0) (d 1)
    (hpless 0) (hpless 1) hdiff (Or.inl hd')
  let J := thinModel cut b eb s hs ht
  let L' := pairMass J.joint a b t ea eb x
  let N' := outcomeMass J.joint a b t y ea eb x
  have scaleL (u v : Fin 2) :
      L' u v = if v = 1 then s * L u 1 else L u 0 + (1-s) * L u 1 :=
    thin_marg cut b eb nos s hs ht {a,t} (by simp [hab.symm, hbt]) (Function.update x a (ea u)) v
  have scaleN (u v : Fin 2) :
      N' u v = if v = 1 then s * N u 1 else N u 0 + (1-s) * N u 1 :=
    thin_marg cut b eb nos s hs ht {y,a,t} (by simp [hyb.symm,hab.symm,hbt])
      (Function.update x a (ea u)) v
  have hdet' : det2 L' = s * det2 L := by
    simp only [det2, scaleL, if_pos rfl, if_neg (by decide : (0 : Fin 2) ≠ 1), ite_true, ite_false]
    ring
  have he := interaction_product_zero J.joint (fun z => prod_pos fun i _ => J.pos i z (z i))
    a b t y hab hat hbt hya hyb ea eb x (hObs V (J.lift sub) x)
  change det2 L' * interactionPoly L' N' = 0 at he
  have eq := (interactionPoly_iff L' N' (fun u v => (marg_pos
    (fun z => prod_nonneg fun i _ => (J.pos i z (z i)).le) _
      (prod_pos fun i _ => J.pos i _ _)).ne')).mp
    ((mul_eq_zero.mp he).resolve_left (by rw [hdet']; exact mul_ne_zero hs.ne' hdet))
  have calcD (u : Fin 2) : N' u 0 / L' u 0 - N' u 1 / L' u 1 = (1-p u)*d u/(1-s*p u) := by
    have h0 : 0 < L u 0 + (1-s)*L u 1 :=
      add_pos (pos u 0) (mul_pos (sub_pos.mpr ht) (pos u 1))
    have h1 : 1 - s * p u ≠ 0 := by
      dsimp [p]; field_simp [(hsum u).ne']
      linarith only [h0]
    simp only [scaleL, scaleN, if_pos rfl, if_neg (by decide : (0 : Fin 2) ≠ 1), ite_true, ite_false]
    have rat : (1-p u)/(1-s*p u) = L u 0 / (L u 0 + (1-s)*L u 1) := by
      apply (div_eq_div_iff h1 h0.ne').mpr
      dsimp [p]
      field_simp [(hsum u).ne']
      <;> ring
    conv_rhs => rw [← div_mul_eq_mul_div, rat]
    unfold d
    field_simp [(pos u 0).ne', (pos u 1).ne', h0.ne', hs.ne']
    <;> ring
  exact hs' (by simpa only [calcD] using eq)

private theorem reject_observational {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (t y a b : Fin n) (hat : a ≠ t) (hbt : b ≠ t) (hyt : y ≠ t)
    (hab : a ≠ b) (hya : y ≠ a) (hyb : y ≠ b)
    (hAB : ¬ DSep G {a} {b} {t}) (hYB : ¬ DSep G {y} {b} {a,t})
    (hObs : ObsIdentity G t y a b)
    (hcase : Via (bar (under G {t}) {a,b}) a y ∨
      (¬ Via G b a ∧ ¬ Via G b t ∧ ¬ Via G b y)) : False := by
  obtain ⟨M,x,hD,hQ⟩ := paired_dependences hG t y a b hat hbt hyt hab hya hyb hAB hYB
  rcases hcase with h | h
  · exact obs_path_contradiction hG M t y a b x _ _ hat hbt hyt hab hya hyb h hObs hD hQ
  · exact obs_sink_contradiction hG M t y a b x _ _ hat hbt hyt hab hya hyb h hObs hD hQ

theorem necessary : Necessary F C := by
  intro n G hG r hr hv
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  refine ⟨necessary_marginal n G hG r hr hv, ?_⟩
  by_contra! h
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  have hat : a ≠ t := hr.ne (by decide)
  have hbt : b ≠ t := hr.ne (by decide)
  have hyt : y ≠ t := hr.ne (by decide)
  have hab : a ≠ b := hr.ne (by decide)
  have hya : y ≠ a := hr.ne (by decide)
  have hyb : y ≠ b := hr.ne (by decide)
  obtain ⟨hAB,hYA,hYB⟩ := h
  change ¬ DSep G {a} {b} {t} at hAB
  change ¬ DSep G {y} {a} {b,t} at hYA
  change ¬ DSep G {y} {b} {a,t} at hYB
  have hi : ObsIdentity G t y a b := by
    intro V _ _ M x
    exact mapped_eq_pair r ▸ obs_identity_types hG r hr hv M x
  have hi' : ObsIdentity G t y b a := by
    intro V _ _ M x
    rw [pairTerm_swap M.joint x t y b a]
    exact hi V M x
  have hAB' : ¬ DSep G {b} {a} {t} := fun h => hAB h.symm
  have hno : ¬ ∃ i, Via (under G {t}) i t ∧ Via (under G {t}) i y :=
    fun h => not_valid_of_fork G hG r hr h hv
  rcases shape10_observational_cases G hG t y a b hyt hat hab hno with h | (h | h) | h | h
  · exact hYA h
  · exact reject_observational hG t y a b hat hbt hyt hab hya hyb hAB hYB hi (Or.inl h)
  · have hset : ({a,b} : Finset (Fin n)) = {b,a} := insert_comm a b ∅
    rw [hset] at h
    exact reject_observational hG t y b a hbt hat hyt hab.symm hyb hya hAB' hYA hi' (Or.inl h)
  · exact reject_observational hG t y b a hbt hat hyt hab.symm hyb hya hAB' hYA hi' (Or.inr h)
  · exact reject_observational hG t y a b hat hbt hyt hab hya hyb hAB hYB hi (Or.inr h)

end

end IdTheory.Discovered.Shape10

example : IdTheory.Necessary IdTheory.Discovered.Shape10.F IdTheory.Discovered.Shape10.C :=
  IdTheory.Discovered.Shape10.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape10.F IdTheory.Discovered.Shape10.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape10.necessary

#print axioms IdTheory.Discovered.Shape10.necessary
