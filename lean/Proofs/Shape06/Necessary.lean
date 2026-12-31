import IdTheory
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.LinearCombination

namespace IdTheory.Discovered.Shape06

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b, t) P(b) P(y | a). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0, 3}), (3, ∅), (1, {2})] }

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[under T])) ∨ ((T ∈ An(Y) in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ (T ∈ An(B) in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [2] [0] [3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], [0]⟩ [2] [0] []))))))))
set_option maxHeartbeats 1600000

private theorem boundNodes {n : ℕ} {r : Fin 4 → Fin n} (hr : Function.Injective r) :
    r 2 ≠ r 0 ∧ r 2 ≠ r 1 ∧ r 2 ≠ r 3 ∧ r 3 ≠ r 0 ∧ r 3 ≠ r 1 ∧
      r 0 ≠ r 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    first | exact (by decide : (2 : Fin 4) ≠ 0) (hr h)
          | exact (by decide : (2 : Fin 4) ≠ 1) (hr h)
          | exact (by decide : (2 : Fin 4) ≠ 3) (hr h)
          | exact (by decide : (3 : Fin 4) ≠ 0) (hr h)
          | exact (by decide : (3 : Fin 4) ≠ 1) (hr h)
          | exact (by decide : (0 : Fin 4) ≠ 1) (hr h)

private theorem eval_singleton_A {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {r : Fin 4 → Fin n} (hr : Function.Injective r) {card : Fin n → ℕ}
    (hA : card (r 2) = 1) (M : Model G (fun i => Fin (card i)))
    (x : ∀ i, Fin (card i)) :
    (F.map r).eval M.joint x = marg M.joint {r 1} x := by
  classical
  obtain ⟨hat, hay, hab, hbt, hby, hty⟩ := boundNodes hr
  have hs : Subsingleton (Fin (card (r 2))) := hA ▸ inferInstanceAs (Subsingleton (Fin 1))
  have hsub (u v : Fin (card (r 2))) : u = v := hs.elim u v
  have hmargin (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      marg M.joint (insert (r 2) S) z = marg M.joint S z := by
    unfold marg
    congr 1
    ext w
    simpa using (and_iff_right_of_imp (fun _ => hsub (w (r 2)) (z (r 2))))
  have hnorm : ∀ z, marg M.joint ∅ z = 1 := by
    intro z
    rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG]
  have hp (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      0 < marg M.joint S z := by
    have hj (w : ∀ i, Fin (card i)) : 0 < M.joint w :=
      Finset.prod_pos fun i _ => M.pos i w (w i)
    exact marg_pos (fun w => (hj w).le) S (hj z)
  simp only [Term.eval, Term.map, F, image_insert, image_singleton, image_empty,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
  trans (∑ z ∈ off {r 2, r 3} x,
      (cond M.joint {r 2} {r 0, r 3} z *
        (cond M.joint {r 3} ∅ z * (cond M.joint {r 1} {r 2} z * 1))))
  · unfold off
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [Finset.mem_filter]
  have hcond (z : ∀ i, Fin (card i)) :
      cond M.joint {r 2} {r 0, r 3} z = 1 := by
    unfold cond
    rw [← Finset.insert_eq, hmargin, div_self (hp _ _).ne']
  have hy (z : ∀ i, Fin (card i)) :
      cond M.joint {r 1} {r 2} z = marg M.joint {r 1} z := by
    unfold cond
    rw [Finset.union_comm, ← Finset.insert_eq, hmargin,
      show ({r 2} : Finset (Fin n)) = insert (r 2) ∅ by rfl, hmargin, hnorm, div_one]
  have hsame : off {r 2, r 3} x = off {r 3} x := by
    ext z
    simp only [off, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    exact ⟨fun h i hi => by
      by_cases hia : i = r 2
      · subst i
        exact hsub _ _
      · exact h i ⟨hia, hi⟩, fun h i hi => h i hi.2⟩
  rw [hsame]
  simp only [hcond, hy, mul_one, one_mul]
  rw [← (Finset.insert_empty (a := r 3)), sum_off_insert (notMem_empty _), off_empty, sum_singleton]
  have hz (u : Fin (card (r 3))) :
      marg M.joint {r 1} (Function.update x (r 3) u) = marg M.joint {r 1} x := by
    apply marg_congr
    intro i hi
    have e : i = r 1 := mem_singleton.mp hi
    subst i
    exact Function.update_of_ne hby.symm _ _
  simp only [hz, Finset.insert_empty, ← sum_mul]
  rw [sum_cond_one M.joint (notMem_empty (r 3)) x (hp ∅ x), one_mul]

private theorem iterParents_path {n : ℕ} (H : Graph (Fin n)) (y : Fin n)
    (m : ℕ) {t : Fin n} (ht : t ∈ (addParents H)^[m] {y}) :
    Relation.ReflTransGen (fun p c => p ∈ H c) t y := by
  induction m generalizing t with
  | zero =>
    have : t = y := mem_singleton.mp ht
    subst t
    exact .refl
  | succ m ih =>
    rw [Function.iterate_succ_apply'] at ht
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at ht
    rcases ht with ht | ⟨c, hc, he⟩
    · exact ih ht
    · exact (Relation.ReflTransGen.single he).trans (ih hc)

private theorem enough_mass (n : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k : ℕ, k ≤ n → (15 / 16 : ℝ) < q ^ k := by
  let e : ℝ := 1 / (16 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hd : 0 < 16 * ((n : ℝ) + 1) := by linarith
  have he : 0 < e := one_div_pos.mpr hd
  have heHalf : e ≤ 1 / 2 := by
    dsimp [e]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨1 - e, by linarith, by linarith, ?_⟩
  intro k hk
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hke : (k : ℝ) * e < 1 / 16 := by
    dsimp [e]
    rw [mul_one_div, div_lt_iff₀ hd]
    linarith
  have hpow : ∀ j : ℕ, 1 - (j : ℝ) * e ≤ (1 - e) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have heq := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - e by linarith)
      have hnonneg : 0 ≤ (j : ℝ) * e * e :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he.le) he.le
      nlinarith only [heq, hnonneg]
  linarith [hpow k]

private def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

private structure CopyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n) (U : Finset (Fin n)) where
  card : Fin n → ℕ
  model : Model G (fun i => Fin (card i))
  x : Fin 2 → ∀ i, Fin (card i)
  oneCard : ∀ i ∈ U, card i = 1
  different : ∀ i ∉ U, Reach G s i → x 0 i ≠ x 1 i
  rootMass : ∀ b, (15 / 16 : ℝ) < model.doJoint {s} (x b) (x b)
  obsMass : ∀ b, (15 / 32 : ℝ) < model.joint (x b)
  rowsEqual : ∀ i, model.cpt i (x 0) (x 0 i) = model.cpt i (x 1) (x 1 i)

private theorem copyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n)
    (U : Finset (Fin n)) (hs : s ∉ U) (hU : ∀ i j, i ∈ U → i ∉ G j) :
    Nonempty (CopyWitness G s U) := by
  classical
  let R (i : Fin n) : Prop := i ∉ U ∧ Reach G s i
  have hsR : R s := ⟨hs, .refl⟩
  have step (i : Fin n) (hi : R i) (his : i ≠ s) :
      ∃ p, R p ∧ p ∈ G i := by
    rcases hi.2.cases_tail with h | ⟨p, hp, he⟩
    · exact (his h).elim
    · exact ⟨p, ⟨fun hpU => hU p i hpU he, hp⟩, he⟩
  let card (i : Fin n) := if R i then 2 else 1
  have hc (i : Fin n) : 0 < card i := by
    dsimp [card]
    split_ifs <;> decide
  let x (b : Fin 2) (i : Fin n) : Fin (card i) :=
    if h : R i then ⟨b.val, by rw [show card i = 2 by simp [card, h]]; exact b.isLt⟩ else ⟨0, hc i⟩
  let prediction (i : Fin n) (z : ∀ j, Fin (card j)) : Fin (card i) :=
    if hi : R i ∧ i ≠ s then
      ⟨(z (step i hi.1 hi.2).choose).val, by
        have hp := (step i hi.1 hi.2).choose_spec.1
        simpa [card, hp, hi.1] using (z (step i hi.1 hi.2).choose).isLt⟩
    else ⟨0, hc i⟩
  obtain ⟨q, hq, hq1, hlarge⟩ := enough_mass n
  let f (i : Fin n) (z : ∀ j, Fin (card j)) (v : Fin (card i)) : ℝ :=
    if i = s then 1 / (card i : ℝ)
    else (if v = prediction i z then q else 0) + (1 - q) / (card i : ℝ)
  let M : Model G (fun i => Fin (card i)) := {
    cpt := f
    local_ := by
      intro i z w e
      have hpred : prediction i z = prediction i w := by
        by_cases hi : R i ∧ i ≠ s
        · simp only [prediction, dite_eq_left hi, Fin.mk.injEq]
          exact congrArg Fin.val (e _ (step i hi.1 hi.2).choose_spec.2)
        · simp only [prediction, dite_eq_right hi]
      funext v
      simp [f, hpred]
    pos := by
      intro i z v
      have hp : 0 < (1 - q) / (card i : ℝ) :=
        div_pos (sub_pos.mpr hq1) (Nat.cast_pos.mpr (hc i))
      dsimp [f]
      split_ifs <;> try linarith
      exact one_div_pos.mpr (Nat.cast_pos.mpr (hc i))
    norm := by
      intro i z
      have hc' : (card i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hc i).ne'
      by_cases hi : i = s
      · subst i
        simp [f, hc']
      · simp [f, hi, Finset.sum_add_distrib]
        rw [mul_comm (card i : ℝ), div_mul_cancel₀ _ hc']
        ring
  }
  have hpred (b : Fin 2) (i : Fin n) (his : i ≠ s) : prediction i (x b) = x b i := by
    by_cases hi : R i
    · have hp := (step i hi his).choose_spec.1
      apply Fin.ext
      simp [prediction, x, hi, his, hp]
    · apply Fin.ext
      simp [prediction, x, hi]
  have hroot (b : Fin 2) : (15 / 16 : ℝ) < M.doJoint {s} (x b) (x b) := by
    have hl : q ^ (univ \ {s} : Finset (Fin n)).card ≤
        M.doJoint {s} (x b) (x b) := by
      unfold Model.doJoint
      rw [ite_eq_left (fun _ _ => rfl), ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => hq.le) (fun i hi => ?_)
      have his : i ≠ s := by simpa using hi
      change q ≤ f i (x b) (x b i)
      rw [show f i (x b) (x b i) = q + (1 - q) / (card i : ℝ) by simp [f, his, hpred b i his]]
      exact le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr hq1.le) (Nat.cast_nonneg _))
    exact (hlarge _ (by simpa using Finset.card_le_univ (univ \ {s} : Finset (Fin n)))).trans_le hl
  have hobs (b : Fin 2) : (15 / 32 : ℝ) < M.joint (x b) := by
    have hcard : card s = 2 := ite_eq_left hsR
    have hcpt : M.cpt s (x b) (x b s) ≥ 1 / 2 := by
      change (1 / 2 : ℝ) ≤ f s (x b) (x b s)
      norm_num [f, hcard]
    have hprod : M.joint (x b) = M.cpt s (x b) (x b s) * M.doJoint {s} (x b) (x b) := by
      unfold Model.joint Model.doJoint
      rw [ite_eq_left (fun _ _ => rfl), ← Finset.erase_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ s)).symm
    rw [hprod]
    calc (15 / 32 : ℝ) < (1 / 2) * M.doJoint {s} (x b) (x b) := by linarith [hroot b]
      _ ≤ _ := mul_le_mul_of_nonneg_right hcpt (M.doJoint_nonneg _ _ _)
  refine ⟨⟨card, M, x, ?_, ?_, hroot, hobs, ?_⟩⟩
  · intro i hi
    exact ite_eq_right (fun h : R i => h.1 hi)
  · intro i hi hp e
    have he := congrArg Fin.val e
    simp [x, show R i from ⟨hi, hp⟩] at he
  · intro i
    change f i (x 0) (x 0 i) = f i (x 1) (x 1 i)
    by_cases hi : i = s
    · simp [f, hi]
    · simp [f, hi, hpred 0 i hi, hpred 1 i hi]

private theorem marginal_lt_of_outside {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hout : ¬ ∀ i ∈ S, w i = z i) {c : ℝ} (hc : c < f w) :
    marg f S z < 1 - c := by
  classical
  let D := univ.filter (fun v : ∀ i, Fin (card i) => ∀ i ∈ S, v i = z i)
  have hd : (∑ v ∈ D, f v) = marg f S z := by
    unfold D marg
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext v
    simp only [Finset.mem_filter]
  rw [← hd]
  have hw : w ∉ D := by simpa [D] using hout
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (insert w D)) (fun v _ _ => hf v)
  rw [Finset.sum_insert hw, hn] at hsum
  linarith

theorem no_directed_path_avoiding_A {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    r 0 ∉ ancestors (under G {r 2}) {r 1} := by
  classical
  intro hpath
  obtain ⟨hat, hay, hab, hbt, hby, hty⟩ := boundNodes hr
  let t := r 0
  let y := r 1
  let a := r 2
  let H := under G {a}
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, h⟩ := hG
    exact ⟨rank, fun i j hj => h i j (hsub i hj)⟩
  obtain ⟨W⟩ := copyWitness H t {a} (by simpa using hat.symm)
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let card := W.card
  let M := W.model
  let x := W.x
  have hm (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  let z := Function.update (x 0) y (x 1 y)
  have hzy : z y = x 1 y := Function.update_self y (x 1 y) (x 0)
  have hzt : z t = x 0 t := Function.update_of_ne hty (x 1 y) (x 0)
  have hdiff : x 0 y ≠ x 1 y :=
    W.different y (by simpa using hay.symm) (iterParents_path H y _ hpath)
  have hleft : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (hm 1).trans_le
    exact Finset.single_le_sum (f := M.doJoint {t} (x 1))
      (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have hright : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using hzt)]
    convert marginal_lt_of_outside (M.doJoint {t} (x 0)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} z (x 0) (by simpa [hzy] using hdiff) (hm 0) using 1
    norm_num
  have hcard : card a = 1 := W.oneCard a (by simp)
  have hvalid0 := ((hv card).anti hsub) M z
  have hvalid1 := ((hv card).anti hsub) M (x 1)
  rw [eval_singleton_A hH hr hcard] at hvalid0 hvalid1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1
  linarith

private theorem cond_large_of_two_points {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S D : Finset (Fin n)) (z w : ∀ i, Fin (card i))
    (hz : (15 / 32 : ℝ) < f z) (hw : (15 / 32 : ℝ) < f w)
    (hout : ¬ ∀ i ∈ D, w i = z i) :
    (3 / 4 : ℝ) < cond f S D z := by
  classical
  have hD := marginal_lt_of_outside f hf hn D z w hout hw
  have hp := marg_pos hf D (show 0 < f z by linarith)
  have hSD : f z ≤ marg f (S ∪ D) z := by
    unfold marg
    exact Finset.single_le_sum (fun v _ => hf v) (by simp)
  rw [cond, lt_div_iff₀ hp]
  linarith

theorem no_common_source_avoiding_T_and_B {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (s : Fin n) (hs : s ≠ r 3) :
    let H := under G {r 0, r 3}
    ¬ (s ∈ ancestors H {r 0} ∧ s ∈ ancestors H {r 2} ∧ s ∈ ancestors H {r 1}) := by
  dsimp only
  rintro ⟨ht, ha, hy⟩
  classical
  obtain ⟨hat, hay, hab, hbt, hby, hty⟩ := boundNodes hr
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  let H := under G {t, b}
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have htH (j : Fin n) : t ∉ H j := fun h => (mem_sdiff.mp h).2 (by simp)
  obtain ⟨W⟩ := copyWitness H s {b} (by simpa using hs)
    (fun i j hi hj => (mem_sdiff.mp hj).2 (by simpa using Or.inr (mem_singleton.mp hi)))
  let card := W.card
  let M := W.model
  let x := W.x
  have hdt : x 0 t ≠ x 1 t :=
    W.different t (by simpa using hbt.symm) (iterParents_path H t _ ht)
  have hda : x 0 a ≠ x 1 a :=
    W.different a (by simpa using hab) (iterParents_path H a _ ha)
  have hdy : x 0 y ≠ x 1 y :=
    W.different y (by simpa using hby.symm) (iterParents_path H y _ hy)
  have hf (w : ∀ i, Fin (card i)) : 0 ≤ M.joint w :=
    Finset.prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0), M.sum_doJoint hH]
  have hA : (3 / 4 : ℝ) < cond M.joint {a} {t, b} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have hY : (3 / 4 : ℝ) < cond M.joint {y} {a} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a (by simp)))
  have hB : cond M.joint {b} ∅ (x 1) = 1 := by
    have hcardB : card b = 1 := W.oneCard b (by simp)
    have hb : Subsingleton (Fin (card b)) :=
      hcardB ▸ inferInstanceAs (Subsingleton (Fin 1))
    have he : marg M.joint {b} (x 1) = marg M.joint ∅ (x 1) := by
      unfold marg
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext w
      simp only [mem_filter, mem_singleton, forall_eq, notMem_empty, false_implies, implies_true]
      rw [hb.elim (w b) (x 1 b)]
      simp
    simp [cond, he, marg_empty, hn]
  have hformula : (9 / 16 : ℝ) < (F.map r).eval M.joint (x 1) := by
    simp only [Term.eval, Term.map, F, image_insert, image_singleton, image_empty,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint {a} {t, b} w * (cond M.joint {b} ∅ w * cond M.joint {y} {a} w)) ?_ ?_)
    · rw [hB, one_mul]
      have h := mul_lt_mul hA hY.le (by norm_num) (by linarith : 0 ≤ cond M.joint {a} {t, b} (x 1))
      linarith
    · intro w _
      have hnonneg (S D : Finset (Fin n)) : 0 ≤ cond M.joint S D w := by
        unfold cond
        exact div_nonneg (Finset.sum_nonneg fun v _ => hf v)
          (Finset.sum_nonneg fun v _ => hf v)
      exact mul_nonneg (hnonneg _ _) (mul_nonneg (hnonneg _ _) (hnonneg _ _))
    · simp
  let z := Function.update (x 0) t (x 1 t)
  have hproduct : M.doJoint {t} (x 1) z =
      ∏ i ∈ univ \ {t}, M.cpt i (x 0) (x 0 i) := by
    unfold Model.doJoint
    rw [ite_eq_left (by simp [z])]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hit : i ≠ t := by simpa using hi
    have hlocal : M.cpt i z = M.cpt i (x 0) := by
      apply M.local_
      intro j hj
      apply Function.update_of_ne
      intro e
      subst j
      exact htH i hj
    rw [hlocal]
    exact congrArg (M.cpt i (x 0)) (Function.update_of_ne hit _ _)
  have hmass : (15 / 32 : ℝ) < M.doJoint {t} (x 1) z := by
    apply (W.obsMass 0).trans_le
    have hjoint : M.joint (x 0) = M.cpt t (x 0) (x 0 t) * M.doJoint {t} (x 1) z := by
      unfold Model.joint
      rw [hproduct, ← Finset.erase_eq]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ t)).symm
    have hle : M.cpt t (x 0) (x 0 t) ≤ 1 := by
      rw [← M.norm t (x 0)]
      exact Finset.single_le_sum (fun v _ => (M.pos t (x 0) v).le) (Finset.mem_univ _)
    rw [hjoint]
    exact mul_le_of_le_one_left (M.doJoint_nonneg _ _ _) hle
  have heffect : M.effect t y (x 1) < 1 - (15 / 32 : ℝ) := by
    exact marginal_lt_of_outside (M.doJoint {t} (x 1)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} (x 1) z
      (fun h => hdy ((Function.update_of_ne hty.symm _ _).symm.trans (h y (by simp)))) hmass
  have hvalid := ((hv card).anti hsub) M (x 1)
  change _ = M.effect t y (x 1) at hvalid
  linarith

private theorem cond_eq_on_cut {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    (M : Model G (fun i => Fin (card i))) (D : Finset (Fin n)) {t a b : Fin n}
    (ht : t ∉ D) (ha : a ∈ D) (hb : b ∉ D)
    (hcut : ∀ i j, j ∈ G i → j = b ∨ (j ∈ D ↔ i ∈ D))
    (x : ∀ i, Fin (card i)) :
    cond M.joint {a} {t, b} x = cond M.joint {a} {b} x := by
  classical
  let Q (S : Finset (Fin n)) :=
    univ.filter (fun z : ∀ i, Fin (card i) => ∀ i ∈ S, z i = x i)
  have hm (S : Finset (Fin n)) : marg M.joint S x = ∑ w ∈ Q S, M.joint w := by
    unfold marg Q
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [mem_filter]
  have hp (S : Finset (Fin n)) : 0 < marg M.joint S x := by
    have h (z : ∀ i, Fin (card i)) : 0 < M.joint z :=
      Finset.prod_pos fun i _ => M.pos i z (z i)
    exact marg_pos (fun z => (h z).le) S (h x)
  unfold cond
  apply (div_eq_div_iff (hp _).ne' (hp _).ne').2
  rw [mul_comm (marg M.joint ({a} ∪ {b}) x) (marg M.joint {t, b} x)]
  simp only [← Finset.insert_eq, hm, sum_mul_sum, ← sum_product']
  let mix (u v : ∀ i, Fin (card i)) (i : Fin n) := if i ∈ D then v i else u i
  let swap (p : (∀ i, Fin (card i)) × (∀ i, Fin (card i))) :=
    (mix p.1 p.2, mix p.2 p.1)
  have hinv (p : (∀ i, Fin (card i)) × (∀ i, Fin (card i))) : swap (swap p) = p := by
    apply Prod.ext <;> funext i <;> by_cases hi : i ∈ D <;> simp [swap, mix, hi]
  refine Finset.sum_nbij' swap swap ?_ ?_ (fun p _ => hinv p) (fun p _ => hinv p) ?_
  · intro p hp'
    simp only [mem_product, Q, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq] at hp' ⊢
    obtain ⟨⟨hpa, hpt, hpb⟩, hqb⟩ := hp'
    exact ⟨⟨by simpa [swap, mix, ht] using hpt, by simpa [swap, mix, hb] using hpb⟩,
      by simpa [swap, mix, ha] using hpa, by simpa [swap, mix, hb] using hqb⟩
  · intro p hp'
    simp only [mem_product, Q, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq] at hp' ⊢
    obtain ⟨⟨hpt, hpb⟩, hqa, hqb⟩ := hp'
    exact ⟨⟨by simpa [swap, mix, ha] using hqa, by simpa [swap, mix, ht] using hpt,
      by simpa [swap, mix, hb] using hpb⟩, by simpa [swap, mix, hb] using hqb⟩
  · intro p hp'
    simp only [mem_product, Q, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
      forall_eq_or_imp, forall_eq] at hp'
    have hpb : p.1 b = p.2 b := hp'.1.2.2.trans hp'.2.symm
    simp only [Model.joint, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i ∈ D
    · have hLoc (u v : ∀ j, Fin (card j)) (e : u b = v b) :
          M.cpt i (mix u v) = M.cpt i v := by
        apply M.local_
        intro j hj
        rcases hcut i j hj with rfl | he
        · simpa [mix, hb] using e
        · simp [mix, he.2 hi]
      simp only [swap, hLoc _ _ hpb, hLoc _ _ hpb.symm, mix, ite_eq_left hi]
      exact mul_comm _ _
    · have hLoc (u v : ∀ j, Fin (card j)) : M.cpt i (mix u v) = M.cpt i u := by
        apply M.local_
        intro j hj
        rcases hcut i j hj with rfl | he
        · simp [mix, hb]
        · simp [mix, show j ∉ D from fun hj' => hi (he.1 hj')]
      simp only [swap, hLoc, mix, ite_eq_right hi]

private theorem eval_invariant_in_T {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (hscreen : ∀ w, cond f {r 2} {r 0, r 3} w = cond f {r 2} {r 3} w)
    (x : ∀ i, Fin (card i)) (v : Fin (card (r 0))) :
    (F.map r).eval f x = (F.map r).eval f (Function.update x (r 0) v) := by
  classical
  obtain ⟨hat, _, _, hbt, _, hty⟩ := boundNodes hr
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  simp only [Term.eval, Term.map, F, image_insert, image_singleton, image_empty,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, hscreen]
  refine Finset.sum_nbij' (fun w => Function.update w t v)
    (fun w => Function.update w t (x t)) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    intro i hi
    by_cases hit : i = t
    · subst i
      simp [t]
    · simpa [t, Function.update_of_ne hit] using hw i hi
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    intro i hi
    by_cases hit : i = t
    · subst i
      simp
    · simpa [t, Function.update_of_ne hit] using hw i hi
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    rw [Function.update_idem, ← hw t (by simp [t, hat.symm, hbt.symm]),
      Function.update_eq_self]
  · intro w hw
    simp only [mem_filter, mem_univ, true_and] at hw
    have hwt : w t = v := by
      simpa [t] using hw t (by simp [t, hat.symm, hbt.symm])
    rw [Function.update_idem, ← hwt, Function.update_eq_self]
  · intro w _
    have h {S D : Finset (Fin n)} (ht' : t ∉ S ∪ D) :
        cond f S D w = cond f S D (Function.update w t v) := by
      apply cond_congr
      intro i hi
      exact (Function.update_of_ne (fun e : i = t => ht' (e ▸ hi)) _ _).symm
    rw [← h (by simp [t, a, b, hat.symm, hbt.symm] : t ∉ ({a} : Finset (Fin n)) ∪ {b}),
      ← h (by simp [t, b, hbt.symm] : t ∉ ({b} : Finset (Fin n)) ∪ ∅),
      ← h (by simp [t, y, a, hty, hat.symm] : t ∉ ({y} : Finset (Fin n)) ∪ {a})]

theorem no_directed_chain_through_B_before_A {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (r 0 ∈ ancestors G {r 3} ∧ r 3 ∈ ancestors G {r 2} ∧
      r 2 ∈ ancestors G {r 1}) := by
  classical
  rintro ⟨htb, hba, hay'⟩
  obtain ⟨hat, hay, hab, hbt, hby, hty⟩ := boundNodes hr
  obtain ⟨rank, hRank⟩ := hG
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  let D := univ.filter (fun i => rank b < rank i)
  let H : Graph (Fin n) := fun i => (G i).filter (fun p => i ∉ D ∨ p ∈ D ∨ p = b)
  have hsub : H.Sub G := fun _ _ h => (mem_filter.mp h).1
  have hH : Acyclic H := ⟨rank, fun i j hj => hRank i j (hsub i hj)⟩
  have hD (i : Fin n) : i ∈ D ↔ rank b < rank i := by simp [D]
  have hcut (i j : Fin n) (h : j ∈ H i) : j = b ∨ (j ∈ D ↔ i ∈ D) := by
    have hmono : j ∈ D → i ∈ D := fun hj =>
      (hD i).2 (((hD j).1 hj).trans (hRank i j (hsub i h)))
    rcases (mem_filter.mp h).2 with hi | hj | he
    · exact Or.inr ⟨hmono, fun hi' => (hi hi').elim⟩
    · exact Or.inr ⟨hmono, fun _ => hj⟩
    · exact Or.inl he
  have left {u v : Fin n} (p : Reach G u v) :
      rank v ≤ rank b → Reach H u v ∧ rank u ≤ rank v := by
    induction p with
    | refl => exact fun _ => ⟨.refl, le_rfl⟩
    | @tail j i p he ih =>
      intro hri
      have hji := hRank i j he
      obtain ⟨ph, hle⟩ := ih (hji.le.trans hri)
      exact ⟨ph.tail (mem_filter.mpr ⟨he, Or.inl (fun h => (not_lt_of_ge hri) ((hD i).1 h))⟩),
        hle.trans hji.le⟩
  have right {u v : Fin n} (p : Reach G u v) (hu : u ∈ D ∨ u = b) :
      Reach H u v ∧ (v ∈ D ∨ v = b) := by
    induction p with
    | refl => exact ⟨.refl, hu⟩
    | @tail j i p he ih =>
      have hji := hRank i j he
      have hi : i ∈ D := (hD i).2 (by
        rcases ih.2 with hj | rfl
        · exact ((hD j).1 hj).trans hji
        · exact hji)
      exact ⟨ih.1.tail (mem_filter.mpr ⟨he, Or.inr ih.2⟩), Or.inl hi⟩
  have htbH := left (iterParents_path G b _ htb) le_rfl
  have hbyH := right ((iterParents_path G a _ hba).trans (iterParents_path G y _ hay'))
    (Or.inr rfl)
  have haD : a ∈ D :=
    (right (iterParents_path G a _ hba) (Or.inr rfl)).2.resolve_right hab
  obtain ⟨W⟩ := copyWitness H t ∅ (by simp) (by simp)
  let card := W.card
  let M := W.model
  let x := W.x
  have hm (k : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x k) (x k) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass k)
  let z := Function.update (x 1) t (x 0 t)
  have hhigh : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    exact (hm 1).trans_le (Finset.single_le_sum (f := M.doJoint {t} (x 1))
      (fun w _ => M.doJoint_nonneg _ _ w) (by simp))
  have hlow : M.effect t y z < (1 / 2 : ℝ) := by
    have hdiff : x 0 y ≠ z y := by
      rw [show z y = x 1 y from Function.update_of_ne hty.symm _ _]
      exact W.different y (by simp) (htbH.1.trans hbyH.1)
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simp [z])]
    convert marginal_lt_of_outside (M.doJoint {t} (x 0)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hH _ _) {y} z (x 0) (fun h => hdiff (h y (by simp))) (hm 0) using 1
    norm_num
  have hscreen := cond_eq_on_cut M D (fun h => (not_lt_of_ge htbH.2) ((hD _).1 h))
    haD (by simp [D]) hcut
  have hformula := eval_invariant_in_T M.joint hr hscreen (x 1) (x 0 t)
  have hv1 := ((hv card).anti hsub) M (x 1)
  have hv0 := ((hv card).anti hsub) M z
  rw [hv1, hv0] at hformula
  change M.effect t y (x 1) = M.effect t y z at hformula
  linarith

private theorem inflate_iterate_fixed {n : ℕ}
    (step : Finset (Fin n) → Finset (Fin n))
    (hinflate : ∀ S, S ⊆ step S) (S : Finset (Fin n)) :
    step (step^[n] S) = step^[n] S := by
  classical
  let L := fun k : ℕ => step^[k] S
  have hinc (k : ℕ) : L k ⊆ L (k + 1) := by
    change _ ⊆ step^[k + 1] S
    rw [Function.iterate_succ_apply']
    exact hinflate _
  by_contra hn
  have hstrict (k : ℕ) (hk : k ≤ n) : (L k).card < (L (k + 1)).card := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hinc k, ?_⟩
    intro he
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
    have hfix : step (L k) = L k := by
      simpa only [L, Function.iterate_succ_apply'] using he.symm
    have hsame : L n = L k := calc
      L n = L (d + k) := congrArg L (hd.trans (Nat.add_comm k d))
      _ = L k := by
        change step^[d + k] S = L k
        rw [Function.iterate_add_apply]
        exact Function.iterate_fixed hfix d
    apply hn
    change step (L n) = L n
    rw [hsame, hfix]
  have hsize (k : ℕ) (hk : k ≤ n + 1) : k ≤ (L k).card := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact (ih (Nat.le_of_succ_le hk)).trans_lt (hstrict k (Nat.le_of_succ_le_succ hk))
  have hmax : (L (n + 1)).card ≤ n := by simpa using Finset.card_le_univ (L (n + 1))
  exact Nat.not_succ_le_self n ((hsize (n + 1) le_rfl).trans hmax)

private theorem seed_mem_ancestors {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) : S ⊆ ancestors G S := by
  have h (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  simpa [ancestors] using h n

private theorem ancestors_parent_closed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using
      inflate_iterate_fixed (addParents G) (fun _ => Finset.subset_union_left) S
  rw [← hf]
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨i, hi, hj⟩

private theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) :
    i ∈ ancestors G S ↔ ∃ j ∈ S, Reach G i j := by
  refine ⟨?_, ?_⟩
  · have h (k : ℕ) {i : Fin n} (hi : i ∈ (addParents G)^[k] S) :
        ∃ j ∈ S, Reach G i j := by
      induction k generalizing i with
      | zero => exact ⟨i, hi, .refl⟩
      | succ k ih =>
        rw [Function.iterate_succ_apply'] at hi
        simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi
        rcases hi with hi | ⟨j, hj, hij⟩
        · exact ih hi
        · obtain ⟨u, hu, p⟩ := ih hj
          exact ⟨u, hu, p.head hij⟩
    simpa [ancestors] using fun hi => h n hi
  · rintro ⟨j, hj, p⟩
    exact Relation.ReflTransGen.head_induction_on p (seed_mem_ancestors G S hj)
      (fun he _ ih => ancestors_parent_closed G S ih he)

private theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reach G i j := by
  rw [mem_ancestors_iff_reaches]
  simp

private theorem reach_rank {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) : rank s ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hRank _ _ he).le

private theorem reach_rank_strict {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) (hsv : s ≠ v) : rank s < rank v := by
  cases p with
  | refl => exact (hsv rfl).elim
  | tail p he => exact (reach_rank hRank p).trans_lt (hRank _ _ he)

private theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reach G s v) :
    Reach (under G S) s v ∨ ∃ u ∈ S, Reach G s u ∧ Reach G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

private theorem reach_under_of_rank {n : ℕ} {G : Graph (Fin n)}
    {rank : Fin n → ℕ} (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, rank v ≤ rank u ∨ rank u < rank s) :
    Reach (under G S) s v := by
  induction p with
  | refl => exact .refl
  | @tail i j p he ih =>
    have h := hRank j i he
    have hi : i ∉ S := by
      intro hi
      rcases hS i hi with hji | his
      · exact (not_lt_of_ge hji) h
      · exact (not_lt_of_ge (reach_rank hRank p)) his
    refine (ih (fun u hu => (hS u hu).imp_left (fun hju => h.le.trans hju))).tail ?_
    exact mem_sdiff.mpr ⟨he, hi⟩

private theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

private theorem dsep_empty_of_no_common_ancestor {n : ℕ} (G : Graph (Fin n))
    (v w : Fin n)
    (h : ∀ u, ¬ (Reach G u v ∧ Reach G u w)) :
    DSep G {v} {w} ∅ := by
  classical
  have oneWay (v w : Fin n) (h : ∀ u, ¬ (Reach G u v ∧ Reach G u w)) :
      DSepDir G {v} {w} ∅ := by
    let A := ancestors G ({v} ∪ {w} ∪ ∅)
    have hA {i : Fin n} (hi : i ∈ A) : Reach G i v ∨ Reach G i w := by
      obtain ⟨j, hj, hreach⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
      simp only [union_empty, mem_union, mem_singleton] at hj
      rcases hj with rfl | rfl
      · exact Or.inl hreach
      · exact Or.inr hreach
    have step {i j : Fin n} (hi : Reach G i v) (he : moralAdj G A i j) :
        Reach G j v := by
      rcases he.2.2 with hji | hij | ⟨c, hc, hic, hjc⟩
      · exact hi.head hji
      · rcases hA he.2.1 with hj | hj
        · exact hj
        · exact (h i ⟨hi, hj.head hij⟩).elim
      · rcases hA hc with hp | hp
        · exact hp.head hjc
        · exact (h i ⟨hi, hp.head hic⟩).elim
    have inv (k : ℕ) {i : Fin n}
        (hi : i ∈ (addNeighbours G A ∅)^[k] ({v} \ ∅)) : Reach G i v := by
      induction k generalizing i with
      | zero =>
        simp only [Function.iterate_zero, id_eq, sdiff_empty, mem_singleton] at hi
        subst i
        exact .refl
      | succ k ih =>
        simp only [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter,
          mem_univ, true_and] at hi
        rcases hi with hi | ⟨_, j, hj, he⟩
        · exact ih hi
        · exact step (ih hj) he
    apply Finset.disjoint_left.mpr
    intro i hi hw
    have hiv : Reach G i v := inv _ hi
    simp only [sdiff_empty, mem_singleton] at hw
    subst i
    exact h w ⟨hiv, .refl⟩
  exact ⟨oneWay v w h, oneWay w v fun u hp => h u hp.symm⟩

private theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim

private theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

theorem causal_paths_factor_through_A {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) :
    r 0 ∈ ancestors G {r 2} ∧ r 2 ∈ ancestors G {r 1} := by
  have hn := no_directed_path_avoiding_A G hG r hr hv
  rw [mem_ancestors_singleton_iff] at hn hty ⊢
  rw [mem_ancestors_singleton_iff]
  rcases reach_under_or_through {r 2} hty with hp | ⟨u, hu, htu, huy⟩
  · exact (hn hp).elim
  · obtain rfl : u = r 2 := mem_singleton.mp hu
    exact ⟨htu, huy⟩

theorem descendant_B_cannot_reach_A {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∈ ancestors G {r 3}) :
    r 3 ∉ ancestors G {r 2} :=
  fun hba => no_directed_chain_through_B_before_A G hG r hr hv
    ⟨htb, hba, (causal_paths_factor_through_A G hG r hr hv hty).2⟩

private theorem no_common_ancestor_of_A_and_T_after_cut {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hay : Reach (under G {r 0, r 3}) (r 2) (r 1)) :
    ∀ s, ¬ (Reach (under G {r 0, r 3}) s (r 2) ∧
      Reach (under G {r 0, r 3}) s (r 0)) := by
  intro s hs
  obtain ⟨_, _, _, hbt, _, _⟩ := boundNodes hr
  have hsb : s ≠ r 3 := by
    intro he
    subst s
    exact hbt (reach_from_sink (fun i hi => (mem_sdiff.mp hi).2 (by simp)) hs.2)
  apply no_common_source_avoiding_T_and_B G hG r hr hv s hsb
  exact ⟨(mem_ancestors_singleton_iff _ _ _).mpr hs.2,
    (mem_ancestors_singleton_iff _ _ _).mpr hs.1,
    (mem_ancestors_singleton_iff _ _ _).mpr (hs.1.trans hay)⟩

private theorem reach_Y_from_A_after_cut {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (hta : Reach G (r 0) (r 2))
    (hay : Reach (under G {r 3}) (r 2) (r 1)) :
    Reach (under G {r 0, r 3}) (r 2) (r 1) := by
  obtain ⟨rank, hRank⟩ := hG
  have hat := hr.ne (by decide : (2 : Fin 4) ≠ 0)
  have hta' := reach_rank_strict hRank hta hat.symm
  let H := under G {r 3}
  have hRank' : ∀ i, ∀ j ∈ H i, rank j < rank i :=
    fun i j hj => hRank i j (mem_sdiff.mp hj).1
  have hp := reach_under_of_rank hRank' {r 0} hay (by
    simpa using Or.inr hta')
  refine reach_mono (fun j i he => ?_) hp
  change i ∈ (under (under G {r 3}) {r 0}) j at he
  obtain ⟨hG, ht⟩ := mem_sdiff.mp he
  obtain ⟨he, hb⟩ := (mem_sdiff (s := G j) (t := {r 3})).mp hG
  exact mem_sdiff.mpr ⟨he, by simpa using And.intro ht hb⟩

private theorem path_to_A_and_Y_after_cut_of_B_nondescendant {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∉ ancestors G {r 3}) :
    Reach (under G {r 0, r 3}) (r 2) (r 1) := by
  obtain ⟨h1, h2⟩ := causal_paths_factor_through_A G hG r hr hv hty
  rw [mem_ancestors_singleton_iff] at h1 h2 htb
  apply reach_Y_from_A_after_cut G hG r hr h1
  apply reach_under_of_no_through {r 3} h2
  intro u hu hp
  obtain rfl : u = r 3 := mem_singleton.mp hu
  exact htb (h1.trans hp.1)

private theorem descendant_B_no_common_source_if_Y_reachable_avoiding_B {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∈ ancestors G {r 3})
    (hay : r 2 ∈ ancestors (under G {r 3}) {r 1}) :
    ∀ s, ¬ (Reach (under G {r 0}) s (r 2) ∧
      Reach (under G {r 0}) s (r 0)) := by
  obtain ⟨rank, hRank⟩ := hG
  obtain ⟨_, _, _, hbt, _, _⟩ := boundNodes hr
  have hba := descendant_B_cannot_reach_A G ⟨rank, hRank⟩ r hr hv hty htb
  have hta := (causal_paths_factor_through_A G ⟨rank, hRank⟩ r hr hv hty).1
  rw [mem_ancestors_singleton_iff] at hta hay htb hba
  have hay' := reach_Y_from_A_after_cut G ⟨rank, hRank⟩ r hr hta hay
  intro s hs
  let H := under G {r 0}
  have hsub : H.Sub G := fun _ _ he => (mem_sdiff.mp he).1
  have htB := reach_rank_strict hRank htb hbt.symm
  have cut {v : Fin n} (p : Reach H s v) (h : ¬ Reach G (r 3) v) :
      Reach (under G {r 0, r 3}) s v := by
    have hp := reach_under_of_no_through {r 3} p (by
      intro u hu hu'
      obtain rfl : u = r 3 := mem_singleton.mp hu
      exact h (reach_mono hsub hu'.2))
    refine reach_mono (fun j i he => ?_) hp
    change i ∈ (under (under G {r 0}) {r 3}) j at he
    obtain ⟨hG, hb⟩ := mem_sdiff.mp he
    obtain ⟨he, ht⟩ := (mem_sdiff (s := G j) (t := {r 0})).mp hG
    exact mem_sdiff.mpr ⟨he, by simpa using And.intro ht hb⟩
  exact no_common_ancestor_of_A_and_T_after_cut G ⟨rank, hRank⟩ r hr hv hay' s
    ⟨cut hs.1 hba, cut hs.2 (fun p => (not_le_of_gt htB) (reach_rank hRank p))⟩

private theorem enough_mass_precise (n : ℕ) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∀ k : ℕ, k ≤ n → (127 / 128 : ℝ) < q ^ k := by
  let e : ℝ := 1 / (128 * ((n : ℝ) + 1))
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hd : 0 < 128 * ((n : ℝ) + 1) := by linarith
  have he : 0 < e := one_div_pos.mpr hd
  have heHalf : e ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  refine ⟨1 - e, by linarith, by linarith, ?_⟩
  intro k hk
  have hkn : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  have hke : (k : ℝ) * e < 1 / 128 := by
    dsimp [e]
    rw [mul_one_div, div_lt_iff₀ hd]
    linarith
  have hpow : ∀ j : ℕ, 1 - (j : ℝ) * e ≤ (1 - e) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, Nat.cast_succ]
      have heq := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - e by linarith)
      have hnonneg : 0 ≤ (j : ℝ) * e * e :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he.le) he.le
      nlinarith only [heq, hnonneg]
  linarith [hpow k]

private noncomputable def stageChance (u v : Fin 2) : ℝ :=
  if u = v then 3 / 4 else 1 / 4

private theorem stageChance_pos (u v : Fin 2) : 0 < stageChance u v := by
  unfold stageChance
  split_ifs <;> norm_num

private structure StageWitness {n : ℕ} (G : Graph (Fin n)) (t : Fin n)
    (D : Finset (Fin n)) where
  card : Fin n → ℕ
  model : Model G (fun i => Fin (card i))
  x : Fin 2 → Fin 2 → ∀ i, Fin (card i)
  treatmentVal : ∀ u v, (x u v t).val = u.val
  outcomeVal : ∀ u v i, i ∈ D → (x u v i).val = v.val
  outcomeCard : ∀ i ∈ D, card i = 2
  doMass : ∀ u v, (127 / 128 : ℝ) * stageChance u v < model.doJoint {t} (x u v) (x u v)
  obsMass : ∀ u v, (127 / 256 : ℝ) * stageChance u v < model.joint (x u v)

private theorem stageWitness {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    {t a : Fin n} (hta : t ≠ a) (p : Reach G t a)
    (W : Finset (Fin n)) (hW : ∀ i ∈ W, Reach G a i) :
    Nonempty (StageWitness G t W) := by
  classical
  obtain ⟨rank, hr⟩ := hG
  let U (i : Fin n) := Reach G t i ∧ rank i < rank a
  let D (i : Fin n) := Reach G a i
  let R (i : Fin n) := U i ∨ D i
  have htU : U t := ⟨.refl, reach_rank_strict hr p hta⟩
  have haD : D a := .refl
  have noU {i : Fin n} (hi : D i) : ¬ U i := fun h => (not_lt_of_ge (reach_rank hr hi)) h.2
  have existsParent (i : Fin n) (hi : R i) (hit : i ≠ t) :
      ∃ j ∈ G i, ((i = a ∨ U i) ∧ U j) ∨ (i ≠ a ∧ D i ∧ D j) := by
    by_cases hie : i = a
    · subst i
      rcases p.cases_tail with e | ⟨j, hp, he⟩
      · exact (hta e.symm).elim
      · exact ⟨j, he, Or.inl ⟨Or.inl rfl, hp, hr a j he⟩⟩
    · rcases hi with hu | hd
      · rcases hu.1.cases_tail with e | ⟨j, hp, he⟩
        · exact (hit e).elim
        · exact ⟨j, he, Or.inl ⟨Or.inr hu, hp, (hr i j he).trans hu.2⟩⟩
      · rcases hd.cases_tail with e | ⟨j, hp, he⟩
        · exact (hie e).elim
        · exact ⟨j, he, Or.inr ⟨hie, hd, hp⟩⟩
  let card (i : Fin n) := if R i then 2 else 1
  have hc (i : Fin n) : 0 < card i := by
    dsimp [card]
    split_ifs <;> decide
  let x (u v : Fin 2) (i : Fin n) : Fin (card i) :=
    if hi : R i then ⟨(if U i then u else v).val, by
        rw [show card i = 2 by simp [card, hi]]
        exact (if U i then u else v).isLt⟩ else ⟨0, hc i⟩
  have hxU (u v : Fin 2) {i : Fin n} (hi : U i) : (x u v i).val = u.val := by
    simp [x, hi, show R i from Or.inl hi]
  have hxD (u v : Fin 2) {i : Fin n} (hi : D i) : (x u v i).val = v.val := by
    simp [x, noU hi, show R i from Or.inr hi]
  let prediction (i : Fin n) (z : ∀ j, Fin (card j)) : Fin (card i) :=
    if hi : R i ∧ i ≠ t then
      ⟨(z (existsParent i hi.1 hi.2).choose).val, by
        have hpar := (existsParent i hi.1 hi.2).choose_spec.2
        have hR : R (existsParent i hi.1 hi.2).choose :=
          hpar.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2.2)
        simpa [card, hR, hi.1] using (z (existsParent i hi.1 hi.2).choose).isLt⟩
    else ⟨0, hc i⟩
  have hpA (u v : Fin 2) : (prediction a (x u v)).val = u.val := by
    have hh : R a ∧ a ≠ t := ⟨Or.inr haD, hta.symm⟩
    simp only [prediction, dite_eq_left hh]
    rcases (existsParent a hh.1 hh.2).choose_spec.2 with hp | hp
    · exact hxU u v hp.2
    · exact (hp.1 rfl).elim
  have hpred (u v : Fin 2) (i : Fin n) (hit : i ≠ t) (hia : i ≠ a) :
      prediction i (x u v) = x u v i := by
    apply Fin.ext
    by_cases hi : R i
    · have hh : R i ∧ i ≠ t := ⟨hi, hit⟩
      simp only [prediction, dite_eq_left hh]
      rcases (existsParent i hh.1 hh.2).choose_spec.2 with hp | hp
      · rw [hxU u v hp.2, hxU u v (hp.1.resolve_left hia)]
      · rw [hxD u v hp.2.2, hxD u v hp.2.1]
    · simp [prediction, x, hi]
  obtain ⟨q, hq, hq1, hlarge⟩ := enough_mass_precise n
  let qAt (i : Fin n) : ℝ := if i = a then 1 / 2 else q
  have hqAt (i : Fin n) : 0 < qAt i ∧ qAt i < 1 := by
    by_cases hi : i = a
    · norm_num [qAt, hi]
    · simpa [qAt, hi] using And.intro hq hq1
  let f (i : Fin n) (z : ∀ j, Fin (card j)) (v : Fin (card i)) : ℝ :=
    if i = t then 1 / (card i : ℝ)
    else (if v = prediction i z then qAt i else 0) + (1 - qAt i) / (card i : ℝ)
  let M : Model G (fun i => Fin (card i)) := {
    cpt := f
    local_ := by
      intro i z w e
      have hpred' : prediction i z = prediction i w := by
        by_cases hi : R i ∧ i ≠ t
        · simp only [prediction, dite_eq_left hi, Fin.mk.injEq]
          exact congrArg Fin.val (e _ (existsParent i hi.1 hi.2).choose_spec.1)
        · simp only [prediction, dite_eq_right hi]
      funext v
      simp [f, hpred']
    pos := by
      intro i z v
      have hp : 0 < (1 - qAt i) / (card i : ℝ) :=
        div_pos (sub_pos.mpr (hqAt i).2) (Nat.cast_pos.mpr (hc i))
      dsimp [f]
      split_ifs <;> try linarith [(hqAt i).1]
      exact one_div_pos.mpr (Nat.cast_pos.mpr (hc i))
    norm := by
      intro i z
      have hc' : (card i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hc i).ne'
      by_cases hi : i = t
      · subst i
        simp [f, hc']
      · simp [f, hi, Finset.sum_add_distrib]
        rw [mul_comm (card i : ℝ), div_mul_cancel₀ _ hc']
        ring
  }
  have hA (u v : Fin 2) : M.cpt a (x u v) (x u v a) = stageChance u v := by
    have hdiff : x u v a = prediction a (x u v) ↔ v = u := by
      rw [← Fin.val_inj, hxD u v haD, hpA u v, Fin.val_inj]
    have ha : card a = 2 := ite_eq_left (Or.inr haD)
    change f a (x u v) (x u v a) = _
    by_cases huv : u = v
    · have he := hdiff.mpr huv.symm
      simp only [f, ite_eq_right hta.symm, ite_eq_left he, qAt, ite_true,
        ha, stageChance, ite_eq_left huv]
      norm_num
    · have he := fun he => huv (hdiff.mp he).symm
      simp only [f, ite_eq_right hta.symm, ite_eq_right he, qAt, ite_true,
        ha, stageChance, ite_eq_right huv]
      norm_num
  have hdo (u v : Fin 2) :
      (127 / 128 : ℝ) * stageChance u v < M.doJoint {t} (x u v) (x u v) := by
    unfold Model.doJoint
    rw [ite_eq_left (fun _ _ => rfl)]
    let S : Finset (Fin n) := univ \ {t}
    have ha : a ∈ S := by simp [S, hta.symm]
    rw [← Finset.mul_prod_erase S _ ha, hA]
    have hl : q ^ (S.erase a).card ≤ ∏ i ∈ S.erase a, M.cpt i (x u v) (x u v i) := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => hq.le) (fun i hi => ?_)
      have hi' : i ≠ a ∧ i ≠ t := by simpa [S] using hi
      change q ≤ f i (x u v) (x u v i)
      rw [show f i (x u v) (x u v i) = q + (1 - q) / (card i : ℝ) by
        simp [f, hi'.2, hpred u v i hi'.2 hi'.1, qAt, hi'.1]]
      exact le_add_of_nonneg_right
        (div_nonneg (sub_nonneg.mpr hq1.le) (Nat.cast_nonneg _))
    rw [mul_comm (127 / 128 : ℝ)]
    exact mul_lt_mul_of_pos_left
      ((hlarge _ (by simpa using Finset.card_le_univ (S.erase a))).trans_le hl)
      (stageChance_pos u v)
  have hobs (u v : Fin 2) : (127 / 256 : ℝ) * stageChance u v < M.joint (x u v) := by
    have ht : card t = 2 := ite_eq_left (Or.inl htU)
    have hval : M.cpt t (x u v) (x u v t) = 1 / 2 := by
      change f t (x u v) (x u v t) = _
      norm_num [f, ht]
    have he : M.joint (x u v) = (1 / 2) * M.doJoint {t} (x u v) (x u v) := by
      unfold Model.joint Model.doJoint
      rw [ite_eq_left (fun _ _ => rfl), ← Finset.erase_eq,
        ← Finset.mul_prod_erase univ _ (Finset.mem_univ t), hval]
    rw [he]
    linarith [hdo u v]
  exact ⟨⟨card, M, x, fun u v => hxU u v htU, fun u v i hi => hxD u v (hW i hi),
    fun i hi => ite_eq_left (Or.inr (hW i hi)), hdo, hobs⟩⟩

private def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

private theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

private theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

private theorem agree_anti {n : ℕ} {card : Fin n → ℕ}
    {S D : Finset (Fin n)} (h : S ⊆ D) (z : ∀ i, Fin (card i)) :
    agree D z ⊆ agree S z :=
  fun _ hw => mem_agree.mpr (fun i hi => mem_agree.mp hw i (h hi))

private theorem eval_le_one_sub_summand_deficit {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ) (hp : ∀ w, 0 < P w)
    {r : Fin 4 → Fin n} (hr : Function.Injective r) (z : ∀ i, Fin (card i)) :
    (F.map r).eval P z ≤
      1 - cond P {r 2} {r 0, r 3} z * (cond P {r 3} ∅ z * (1 - cond P {r 1} {r 2} z)) := by
  classical
  obtain ⟨hat, _, hab, _, _, _⟩ := boundNodes hr
  let a := r 2
  let b := r 3
  let wgt (w : ∀ i, Fin (card i)) := cond P {a} {r 0, b} w * cond P {b} ∅ w
  let out (w : ∀ i, Fin (card i)) := cond P {r 1} {a} w
  let S := off {a, b} z
  have hpos (D : Finset (Fin n)) (w : ∀ i, Fin (card i)) : 0 < marg P D w :=
    marg_pos (fun v => (hp v).le) D (hp w)
  have hcond (U D : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      0 ≤ cond P U D w ∧ cond P U D w ≤ 1 := by
    unfold cond
    refine ⟨div_nonneg (hpos _ _).le (hpos _ _).le, (div_le_one (hpos _ _)).mpr ?_⟩
    rw [marg_eq_agree, marg_eq_agree]
    exact sum_le_sum_of_subset_of_nonneg (agree_anti subset_union_right w)
      (fun v _ _ => (hp v).le)
  have hsum : ∑ w ∈ S, wgt w = 1 := by
    have hnb : a ∉ ({b} : Finset (Fin n)) := by simpa using hab
    have haD : a ∉ ({r 0, b} : Finset (Fin n)) := by simp [a, b, hat, hab]
    change ∑ w ∈ off (insert a {b}) z, wgt w = 1
    rw [sum_off_insert hnb]
    have he (w : ∀ i, Fin (card i)) (u : Fin (card a)) :
        cond P {b} ∅ (Function.update w a u) = cond P {b} ∅ w := by
      apply cond_congr
      simp only [union_empty, mem_singleton, forall_eq]
      exact Function.update_of_ne (show b ≠ a from hab.symm) u w
    have inner (w : ∀ i, Fin (card i)) :
        ∑ u : Fin (card a), wgt (Function.update w a u) = cond P {b} ∅ w := by
      simp only [wgt, he, ← sum_mul]
      rw [sum_cond_one P haD w (hpos _ _), one_mul]
    simp only [inner]
    rw [← (Finset.insert_empty (a := b)), sum_off_insert (notMem_empty _), off_empty, sum_singleton]
    exact sum_cond_one P (notMem_empty b) z (hpos _ _)
  have hnonneg (w : ∀ i, Fin (card i)) : 0 ≤ wgt w * (1 - out w) :=
    mul_nonneg (mul_nonneg (hcond _ _ _).1 (hcond _ _ _).1)
      (sub_nonneg.mpr (hcond _ _ _).2)
  have hsingle := Finset.single_le_sum (s := S) (a := z)
    (fun w _ => hnonneg w) (by simp [S, off])
  simp only [mul_sub, mul_one, sum_sub_distrib, hsum] at hsingle
  have hval : (F.map r).eval P z = ∑ w ∈ S, wgt w * out w := by
    simp only [Term.eval, Term.map, F, image_insert, image_singleton, image_empty,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    apply sum_congr ?_ (fun w _ => (mul_assoc _ _ _).symm)
    ext w
    simp [S, off, a, b]
  rw [hval]
  have he : wgt z * out z = cond P {r 2} {r 0, r 3} z * (cond P {r 3} ∅ z * out z) :=
    mul_assoc _ _ _
  rw [he] at hsingle
  simp only [mul_sub, mul_one]
  linarith

theorem no_causal_A_with_descendant_B {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    ¬ (r 0 ∈ ancestors G {r 2} ∧ r 2 ∈ ancestors G {r 3} ∧
      r 2 ∈ ancestors G {r 1}) := by
  classical
  rintro ⟨hta, hab, hay⟩
  rw [mem_ancestors_singleton_iff] at hta hab hay
  obtain ⟨hat, hay', hab', hbt, hby, hty⟩ := boundNodes hr
  let t := r 0
  let y := r 1
  let a := r 2
  let b := r 3
  let D : Finset (Fin n) := {a, b, y}
  have haD : a ∈ D := by simp [D]
  have hbD : b ∈ D := by simp [D]
  have hyD : y ∈ D := by simp [D]
  obtain ⟨W⟩ := stageWitness G hG hat.symm hta D (by
    intro i hi
    simp only [D, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact .refl
    · exact hab
    · exact hay)
  let P := W.model.joint
  let x := W.x
  let z := Function.update (x 1 0) y (x 1 1 y)
  have hza : (z a).val = 0 := by
    dsimp only [z]
    rw [Function.update_of_ne (show a ≠ y from hay')]
    exact W.outcomeVal 1 0 a haD
  have hzb : (z b).val = 0 := by
    dsimp only [z]
    rw [Function.update_of_ne (show b ≠ y from hby)]
    exact W.outcomeVal 1 0 b hbD
  have hzy : (z y).val = 1 := by
    dsimp only [z]
    rw [Function.update_self]
    exact W.outcomeVal 1 1 y hyD
  have hzt : (z t).val = 1 := by
    dsimp only [z]
    rw [Function.update_of_ne (show t ≠ y from hty)]
    exact W.treatmentVal 1 0
  have hp (w : ∀ i, Fin (W.card i)) : 0 < P w :=
    Finset.prod_pos (fun i _ => W.model.pos i w (w i))
  have hnorm : ∑ w, P w = 1 := by
    rw [show P = W.model.joint from rfl, ← W.model.doJoint_empty z, W.model.sum_doJoint hG]
  have hpos (S : Finset (Fin n)) : 0 < marg P S z :=
    marg_pos (fun w => (hp w).le) S (hp z)
  let good := (univ : Finset (Fin 2 × Fin 2)).image (fun p => x p.1 p.2)
  have hg : (127 / 128 : ℝ) < ∑ w ∈ good, P w := by
    have hinj : Function.Injective (fun p : Fin 2 × Fin 2 => x p.1 p.2) := by
      intro p q h
      apply Prod.ext
      · apply Fin.ext
        exact (W.treatmentVal p.1 p.2).symm.trans
          ((congrArg (fun w => (w t).val) h).trans (W.treatmentVal q.1 q.2))
      · apply Fin.ext
        exact (W.outcomeVal _ _ _ haD).symm.trans
          ((congrArg (fun w => (w a).val) h).trans (W.outcomeVal _ _ _ haD))
    change _ < ∑ w ∈ good, W.model.joint w
    rw [show ∑ w ∈ good, W.model.joint w =
      ∑ p : Fin 2 × Fin 2, W.model.joint (x p.1 p.2) from sum_image hinj.injOn,
      ← univ_product_univ, sum_product]
    simp only [Fin.sum_univ_two]
    have h00 := W.obsMass 0 0
    have h01 := W.obsMass 0 1
    have h10 := W.obsMass 1 0
    have h11 := W.obsMass 1 1
    norm_num [stageChance] at h00 h01 h10 h11
    linarith
  have badMass (S : Finset (∀ i, Fin (W.card i))) (h : Disjoint S good) :
      ∑ w ∈ S, P w < (1 / 128 : ℝ) := by
    have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := P)
      (Finset.subset_univ (S ∪ good)) (fun w _ _ => (hp w).le)
    rw [sum_union h, hnorm] at hh
    linarith
  have hY : cond P {y} {a} z < (1 / 8 : ℝ) := by
    have hbad : Disjoint (agree ({y} ∪ {a}) z) good := by
      apply Finset.disjoint_left.mpr
      intro w hw hg
      rcases mem_image.mp hg with ⟨⟨u, v⟩, _, rfl⟩
      have h1 := congrArg Fin.val (mem_agree.mp hw a (by simp))
      have h2 := congrArg Fin.val (mem_agree.mp hw y (by simp))
      rw [W.outcomeVal _ _ _ haD, hza] at h1
      rw [W.outcomeVal _ _ _ hyD, hzy] at h2
      omega
    have hnum := badMass _ hbad
    have hden : (127 / 256 : ℝ) * stageChance 0 0 < marg P {a} z := by
      rw [marg_eq_agree]
      apply (W.obsMass 0 0).trans_le
      exact single_le_sum (fun w _ => (hp w).le) (show x 0 0 ∈ agree {a} z from
        mem_agree.mpr (by
          intro i hi
          obtain rfl := mem_singleton.mp hi
          exact Fin.ext ((W.outcomeVal _ _ _ haD).trans hza.symm)))
    unfold cond
    rw [div_lt_iff₀ (hpos _)]
    rw [← marg_eq_agree] at hnum
    norm_num [stageChance] at hden
    linarith
  have hztb : x 1 0 ∈ agree ({t, b} : Finset (Fin n)) z := by
    apply mem_agree.mpr
    intro i hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact Fin.ext ((W.treatmentVal 1 0).trans hzt.symm)
    · exact Fin.ext ((W.outcomeVal _ _ _ hbD).trans hzb.symm)
  have hA : (7 / 8 : ℝ) < cond P {a} {t, b} z := by
    let Q : Finset (Fin n) := {t, b}
    have hsub : agree ({a} ∪ Q) z ⊆ agree Q z := agree_anti subset_union_right z
    have hbad : Disjoint (agree Q z \ agree ({a} ∪ Q) z) good := by
      apply Finset.disjoint_left.mpr
      intro w hw hg
      rcases mem_image.mp hg with ⟨⟨u, v⟩, _, rfl⟩
      obtain ⟨hin, hout⟩ := mem_sdiff.mp hw
      have hb0 := congrArg Fin.val (mem_agree.mp hin b (by simp [Q]))
      apply hout
      apply mem_agree.mpr
      intro i hi
      simp only [mem_union, mem_singleton] at hi
      rcases hi with rfl | hi
      · exact Fin.ext ((W.outcomeVal _ _ _ haD).trans
          ((W.outcomeVal _ _ _ hbD).symm.trans (hb0.trans (hzb.trans hza.symm))))
      · exact mem_agree.mp hin i hi
    have herr := badMass _ hbad
    rw [sum_sdiff_eq_sub hsub] at herr
    rw [← marg_eq_agree, ← marg_eq_agree] at herr
    have hden : (127 / 256 : ℝ) * stageChance 1 0 < marg P Q z := by
      rw [marg_eq_agree]
      exact (W.obsMass 1 0).trans_le (single_le_sum (fun w _ => (hp w).le) hztb)
    unfold cond
    rw [lt_div_iff₀ (hpos _)]
    change _ * marg P Q z < marg P ({a} ∪ Q) z
    norm_num [stageChance] at hden
    linarith
  have hB : (3 / 8 : ℝ) < cond P {b} ∅ z := by
    simp only [cond, union_empty, marg_empty, hnorm, div_one]
    have hne : x 0 0 ≠ x 1 0 := by
      intro he
      have hh : (0 : ℕ) = 1 := (W.treatmentVal 0 0).symm.trans
        ((congrArg (fun w => (w t).val) he).trans (W.treatmentVal 1 0))
      omega
    have hS : {x 0 0, x 1 0} ⊆ agree {b} z := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact mem_agree.mpr (by
        intro i hi
        obtain rfl := mem_singleton.mp hi
        exact Fin.ext ((W.outcomeVal _ _ _ hbD).trans hzb.symm))
    have he := sum_le_sum_of_subset_of_nonneg (f := P) hS (fun w _ _ => (hp w).le)
    rw [sum_pair hne] at he
    rw [← marg_eq_agree] at he
    have h00 := W.obsMass 0 0
    have h10 := W.obsMass 1 0
    norm_num [stageChance] at h00 h10
    change W.model.joint _ + W.model.joint _ ≤ _ at he
    linarith
  have hdef : (147 / 512 : ℝ) <
      cond P {a} {t, b} z * (cond P {b} ∅ z * (1 - cond P {y} {a} z)) := by
    have h0 : (7 / 8 : ℝ) < 1 - cond P {y} {a} z := by linarith
    have h1 := mul_lt_mul hB h0.le (by norm_num)
      (show 0 ≤ cond P {b} ∅ z by linarith)
    have h2 := mul_lt_mul hA h1.le (by norm_num)
      (show 0 ≤ cond P {a} {t, b} z by linarith)
    norm_num at h2
    exact h2
  have hF := eval_le_one_sub_summand_deficit P hp hr z
  have hdo : (381 / 512 : ℝ) < W.model.effect t y z := by
    unfold Model.effect
    rw [W.model.doJoint_congr {t} (x0' := x 1 1) (by
      intro i hi
      obtain rfl := mem_singleton.mp hi
      exact Fin.ext (hzt.trans (W.treatmentVal 1 1).symm))]
    have hsingle := single_le_sum
      (f := W.model.doJoint {t} (x 1 1))
      (fun w _ => W.model.doJoint_nonneg _ _ w)
      (show x 1 1 ∈ agree {y} z from mem_agree.mpr (by
        intro i hi
        obtain rfl := mem_singleton.mp hi
        exact Fin.ext ((W.outcomeVal _ _ _ hyD).trans hzy.symm)))
    have he := W.doMass 1 1
    norm_num [stageChance] at he
    rw [marg_eq_agree]
    exact he.trans_le hsingle
  have hvalid := hv W.card W.model z
  change (F.map r).eval P z = W.model.effect t y z at hvalid
  change (F.map r).eval P z ≤
    1 - cond P {a} {t, b} z * (cond P {b} ∅ z * (1 - cond P {y} {a} z)) at hF
  linarith

private theorem sufficient_paths_for_cut_separation {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) :
    r 2 ∈ ancestors (under G {r 3}) {r 1} := by
  obtain ⟨hta, hay⟩ := causal_paths_factor_through_A G hG r hr hv hty
  have hab : r 2 ∉ ancestors G {r 3} := fun hab =>
    no_causal_A_with_descendant_B G hG r hr hv ⟨hta, hab, hay⟩
  rw [mem_ancestors_singleton_iff] at hay hab ⊢
  apply reach_under_of_no_through {r 3} hay
  intro u hu hp
  obtain rfl : u = r 3 := mem_singleton.mp hu
  exact hab hp.1

theorem descendant_B_marginal_separation {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∈ ancestors G {r 3}) :
    DSep (under G {r 0}) {r 2} {r 0} ∅ :=
  dsep_empty_of_no_common_ancestor _ _ _
    (descendant_B_no_common_source_if_Y_reachable_avoiding_B G hG r hr hv hty htb
      (sufficient_paths_for_cut_separation G hG r hr hv hty))

private theorem reach_to_cut_node {n : ℕ} {G : Graph (Fin n)}
    {s v : Fin n} (p : Reach G v s) : Reach (under G {s}) v s := by
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head i j he _ ih =>
    by_cases hi : i = s
    · subst i
      exact .refl
    · exact ih.head (mem_sdiff.mpr ⟨he, by simpa using hi⟩)

private theorem under_under_singleton {n : ℕ} (G : Graph (Fin n)) (v w : Fin n) :
    under (under G {v}) {w} = under G {v, w} := by
  funext i
  ext j
  simp only [under, mem_sdiff, mem_singleton, mem_insert, not_or]
  tauto

private theorem singleton_conditioning_of_disjoint_sources {n : ℕ}
    (G : Graph (Fin n)) {v w s : Fin n} (hvs : v ≠ s) (hws : w ≠ s)
    (hvw : ∀ i, ¬ (Reach (under G {s}) i v ∧ Reach (under G {s}) i w))
    (hvs' : ∀ i, ¬ (Reach (under G {s}) i v ∧ Reach (under G {s}) i s)) :
    DSep G {v} {w} {s} := by
  classical
  let H := under G {s}
  let A := ancestors G ({v} ∪ {w} ∪ {s})
  have classify {i j : Fin n} (p : Reach G i j) : Reach H i j ∨ Reach H i s := by
    rcases reach_under_or_through {s} p with hp | ⟨u, hu, hp, _⟩
    · exact Or.inl hp
    · obtain rfl : u = s := mem_singleton.mp hu
      exact Or.inr (reach_to_cut_node hp)
  have hA {i : Fin n} (hi : i ∈ A) : Reach H i v ∨ Reach H i w ∨ Reach H i s := by
    obtain ⟨j, hj, p⟩ := (mem_ancestors_iff_reaches G _ i).mp hi
    simp only [mem_union, mem_singleton] at hj
    rcases hj with (rfl | rfl) | rfl
    · exact (classify p).imp_right Or.inr
    · exact Or.inr (classify p)
    · exact Or.inr (Or.inr (reach_to_cut_node p))
  have edge {i j : Fin n} (hi : i ≠ s) (he : i ∈ G j) : i ∈ H j :=
    mem_sdiff.mpr ⟨he, by simpa using hi⟩
  have preserve {i j : Fin n} (hi : i ≠ s) (hj : j ≠ s)
      (he : moralAdj G A i j) (hp : Reach H i v) : Reach H j v := by
    rcases he.2.2 with hji | hij | ⟨c, hc, hic, hjc⟩
    · exact hp.head (edge hj hji)
    · rcases hA he.2.1 with h | h | h
      · exact h
      · exact (hvw i ⟨hp, h.head (edge hi hij)⟩).elim
      · exact (hvs' i ⟨hp, h.head (edge hi hij)⟩).elim
    · rcases hA hc with h | h | h
      · exact h.head (edge hj hjc)
      · exact (hvw i ⟨hp, h.head (edge hi hic)⟩).elim
      · exact (hvs' i ⟨hp, h.head (edge hi hic)⟩).elim
  have inv (u : Fin n) (hus : u ≠ s) (k : ℕ) {i : Fin n}
      (hi : i ∈ (addNeighbours G A {s})^[k] ({u} \ {s})) :
      i ≠ s ∧ (Reach H i v ↔ Reach H u v) := by
    induction k generalizing i with
    | zero =>
      obtain ⟨h, _⟩ := mem_sdiff.mp hi
      obtain rfl := mem_singleton.mp h
      exact ⟨hus, Iff.rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter,
        mem_univ, true_and, mem_singleton] at hi
      rcases hi with hi | ⟨his, j, hj, he⟩
      · exact ih hi
      · obtain ⟨hjs, hjv⟩ := ih hj
        have he' : moralAdj G A i j := ⟨he.2.1, he.1,
          he.2.2.elim (fun h => Or.inr (Or.inl h)) (fun h =>
            h.elim Or.inl (fun ⟨c, hc, h1, h2⟩ => Or.inr (Or.inr ⟨c, hc, h2, h1⟩)))⟩
        exact ⟨his, (Iff.intro (preserve his hjs he') (preserve hjs his he)).trans hjv⟩
  have hw : ¬ Reach H w v := fun h => hvw w ⟨h, .refl⟩
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hiw
    obtain rfl : i = w := mem_singleton.mp (mem_sdiff.mp hiw).1
    exact hw ((inv v hvs _ hi).2.mpr .refl)
  · have he : ancestors G ({w} ∪ {v} ∪ {s}) = A := by
      simp only [A, union_comm ({w} : Finset (Fin n)) {v}]
    unfold DSepDir
    rw [he]
    apply Finset.disjoint_left.mpr
    intro i hi hiv
    obtain rfl : i = v := mem_singleton.mp (mem_sdiff.mp hiv).1
    exact hw ((inv w hws _ hi).2.mp .refl)

theorem nondescendant_B_conditional_separation_of_disjoint_sources {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∉ ancestors G {r 3})
    (h : (∀ i, ¬ (Reach (under G {r 0, r 3}) i (r 2) ∧
                   Reach (under G {r 0, r 3}) i (r 3))) ∨
         (∀ i, ¬ (Reach (under G {r 0, r 3}) i (r 0) ∧
                   Reach (under G {r 0, r 3}) i (r 3)))) :
    DSep (under G {r 0}) {r 2} {r 0} {r 3} := by
  obtain ⟨_, _, hab, hbt, _, _⟩ := boundNodes hr
  have hh := no_common_ancestor_of_A_and_T_after_cut G hG r hr hv
    (path_to_A_and_Y_after_cut_of_B_nondescendant G hG r hr hv hty htb)
  rcases h with h | h
  · apply singleton_conditioning_of_disjoint_sources (under G {r 0}) hab hbt.symm
    · rwa [under_under_singleton]
    · rwa [under_under_singleton]
  · apply DSep.symm
    apply singleton_conditioning_of_disjoint_sources (under G {r 0}) hbt.symm hab
    · rw [under_under_singleton]
      exact fun i hp => hh i hp.symm
    · rwa [under_under_singleton]

theorem nondescendant_B_failure_requires_distinct_sources {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∉ ancestors G {r 3})
    (hfail : ¬ DSep (under G {r 0}) {r 2} {r 0} {r 3}) :
    let H := under G {r 0, r 3}
    ∃ u v, u ≠ v ∧ Reach H u (r 2) ∧ Reach H u (r 3) ∧
      Reach H v (r 0) ∧ Reach H v (r 3) := by
  classical
  dsimp only
  let H := under G {r 0, r 3}
  have ha : ∃ u, Reach H u (r 2) ∧ Reach H u (r 3) := by
    by_contra h
    exact hfail (nondescendant_B_conditional_separation_of_disjoint_sources G hG r hr hv hty htb
      (Or.inl (fun i hi => h ⟨i, hi⟩)))
  have ht : ∃ v, Reach H v (r 0) ∧ Reach H v (r 3) := by
    by_contra h
    exact hfail (nondescendant_B_conditional_separation_of_disjoint_sources G hG r hr hv hty htb
      (Or.inr (fun i hi => h ⟨i, hi⟩)))
  obtain ⟨u, hua, hub⟩ := ha
  obtain ⟨v, hvt, hvb⟩ := ht
  refine ⟨u, v, ?_, hua, hub, hvt, hvb⟩
  rintro rfl
  exact no_common_ancestor_of_A_and_T_after_cut G hG r hr hv
    (path_to_A_and_Y_after_cut_of_B_nondescendant G hG r hr hv hty htb) u ⟨hua, hvt⟩

theorem descendant_B_failure_requires_common_source {n : ℕ}
    (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∈ ancestors G {r 3})
    (hfail : ¬ DSep G {r 2} {r 3} {r 0}) :
    let H := under G {r 0}
    ∃ u, Reach H u (r 2) ∧ Reach H u (r 3) := by
  classical
  dsimp only
  obtain ⟨hat, _, _, hbt, _, _⟩ := boundNodes hr
  have hn := descendant_B_no_common_source_if_Y_reachable_avoiding_B G hG r hr hv hty htb
    (sufficient_paths_for_cut_separation G hG r hr hv hty)
  by_contra h
  exact hfail (singleton_conditioning_of_disjoint_sources G hat hbt (fun i hi => h ⟨i, hi⟩) hn)

private theorem continuous_sum_at {α : Type*} (s : Finset α)
    (f : α → ℝ → ℝ) (h : ∀ a ∈ s, ContinuousAt (f a) 0) :
    ContinuousAt (fun e => ∑ a ∈ s, f a e) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem continuous_prod_at {α : Type*} (s : Finset α)
    (f : α → ℝ → ℝ) (h : ∀ a ∈ s, ContinuousAt (f a) 0) :
    ContinuousAt (fun e => ∏ a ∈ s, f a e) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0)
  | @insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))

private theorem eq_at_zero_of_pos {f g : ℝ → ℝ}
    (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (he : ∀ e : ℝ, 0 < e → e < 1 → f e = g e) : f 0 = g 0 := by
  let l := nhdsWithin (0 : ℝ) (Set.Ioi 0)
  have : l.NeBot := nhdsWithin_Ioi_neBot (le_refl (0 : ℝ))
  apply tendsto_nhds_unique_of_eventuallyEq
    (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    (hg.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
  have hp : ∀ᶠ e in l, e ∈ Set.Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hq : ∀ᶠ e in l, e ∈ Set.Iio (1 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  exact (hp.and hq).mono (fun e h => he e h.1 h.2)

private structure ClosedTables {n : ℕ} (G : Graph (Fin n)) (card : Fin n → ℕ) where
  cpt : ∀ i, (∀ j, Fin (card j)) → Fin (card i) → ℝ
  local_ : ∀ i x x', (∀ j ∈ G i, x j = x' j) → cpt i x = cpt i x'
  nonneg : ∀ i x v, 0 ≤ cpt i x v
  norm : ∀ i x, ∑ v, cpt i x v = 1
  card_pos : ∀ i, 0 < card i

private noncomputable def ClosedTables.mix {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (D : ClosedTables G card) (e : ℝ)
    (i : Fin n) (x : ∀ j, Fin (card j)) (v : Fin (card i)) : ℝ :=
  (1 - e) * D.cpt i x v + e / (card i : ℝ)

private theorem ClosedTables.mix_zero {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (D : ClosedTables G card)
    (i : Fin n) (x : ∀ j, Fin (card j)) (v : Fin (card i)) :
    D.mix 0 i x v = D.cpt i x v := by simp [ClosedTables.mix]

private theorem ClosedTables.cont_mix {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (D : ClosedTables G card)
    (i : Fin n) (x : ∀ j, Fin (card j)) (v : Fin (card i)) :
    ContinuousAt (fun e => D.mix e i x v) 0 := by
  unfold ClosedTables.mix
  exact ((continuousAt_const.sub continuousAt_id).mul continuousAt_const).add
    (continuousAt_id.div_const _)

private noncomputable def ClosedTables.model {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (D : ClosedTables G card)
    (e : ℝ) (he : 0 < e) (he' : e < 1) : Model G (fun i => Fin (card i)) where
  cpt := D.mix e
  local_ i x x' h := by
    funext v
    simp [ClosedTables.mix, D.local_ i x x' h]
  pos i x v := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr he'.le) (D.nonneg i x v))
    (div_pos he (Nat.cast_pos.mpr (D.card_pos i)))
  norm i x := by
    have h : (card i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (D.card_pos i).ne'
    simp only [ClosedTables.mix, sum_add_distrib, ← mul_sum, D.norm, mul_one,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_comm (card i : ℝ), div_mul_cancel₀ _ h]
    ring

private noncomputable def ClosedTables.obs {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (D : ClosedTables G card)
    (e : ℝ) (x : ∀ j, Fin (card j)) : ℝ :=
  ∏ i, D.mix e i x (x i)

private noncomputable def ClosedTables.interv {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (D : ClosedTables G card)
    (I : Finset (Fin n)) (x : ∀ j, Fin (card j)) (e : ℝ)
    (z : ∀ j, Fin (card j)) : ℝ :=
  if ∀ i ∈ I, z i = x i then ∏ i ∈ univ \ I, D.mix e i z (z i) else 0

private theorem ClosedTables.cont_obs {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (D : ClosedTables G card) (x : ∀ j, Fin (card j)) :
    ContinuousAt (fun e => D.obs e x) 0 :=
  continuous_prod_at _ _ (fun i _ => D.cont_mix i x (x i))

private theorem ClosedTables.cont_interv {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (D : ClosedTables G card) (I : Finset (Fin n))
    (x z : ∀ j, Fin (card j)) :
    ContinuousAt (fun e => D.interv I x e z) 0 := by
  unfold ClosedTables.interv
  split_ifs
  · exact continuous_prod_at _ _ (fun i _ => D.cont_mix i z (z i))
  · exact continuousAt_const

private theorem continuous_marg_at {n : ℕ} {card : Fin n → ℕ}
    (f : ℝ → (∀ j, Fin (card j)) → ℝ)
    (hf : ∀ z, ContinuousAt (fun e => f e z) 0)
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) :
    ContinuousAt (fun e => marg (f e) S x) 0 :=
  continuous_sum_at _ _ (fun z _ => hf z)

private theorem ClosedTables.norm_interv {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (D : ClosedTables G card) (hG : Acyclic G)
    (I : Finset (Fin n)) (x : ∀ j, Fin (card j)) :
    ∑ z, D.interv I x 0 z = 1 := by
  apply eq_at_zero_of_pos
    (continuous_sum_at _ _ (fun z _ => D.cont_interv I x z)) continuousAt_const
  intro e he he'
  have H := (D.model e he he').sum_doJoint hG I x
  change _ = (1 : ℝ) at H
  convert H using 1
  apply sum_congr rfl
  intro z _
  simp only [ClosedTables.interv, Model.doJoint, ClosedTables.model]
  split_ifs <;> rfl

private theorem ClosedTables.norm_obs {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (D : ClosedTables G card) (hG : Acyclic G)
    (x : ∀ j, Fin (card j)) : ∑ z, D.obs 0 z = 1 := by
  have h := D.norm_interv hG ∅ x
  simpa [ClosedTables.interv, ClosedTables.obs] using h

private theorem ClosedTables.closed_valid {n : ℕ} {G : Graph (Fin n)}
    {card : Fin n → ℕ} (D : ClosedTables G card) (r : Fin 4 → Fin n)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (x : ∀ j, Fin (card j))
    (hp : ∀ z ∈ off {r 2, r 3} x,
      marg (D.obs 0) {r 0, r 3} z ≠ 0 ∧
      marg (D.obs 0) {r 2} z ≠ 0) :
    (F.map r).eval (D.obs 0) x = marg (D.interv {r 0} x 0) {r 1} x := by
  have hcont (S D' : Finset (Fin n)) (z : ∀ j, Fin (card j))
      (h : marg (D.obs 0) D' z ≠ 0) :
      ContinuousAt (fun e => cond (D.obs e) S D' z) 0 :=
    (continuous_marg_at D.obs D.cont_obs _ _).div
      (continuous_marg_at D.obs D.cont_obs _ _) h
  have hmp : marg (D.obs 0) ∅ = fun _ => ∑ z, D.obs 0 z := by
    funext z
    exact marg_empty _ _
  apply eq_at_zero_of_pos (f := fun e => (F.map r).eval (D.obs e) x)
    (g := fun e => marg (D.interv {r 0} x e) {r 1} x) ?_
    (continuous_marg_at _ (D.cont_interv {r 0} x) _ _) ?_
  rotate_left
  · intro e he he'
    have H := hv card (D.model e he he') x
    have hi : (D.model e he he').doJoint {r 0} x = D.interv {r 0} x e := by
      funext z
      simp only [Model.doJoint, ClosedTables.interv, ClosedTables.model]
      split_ifs <;> rfl
    rw [Model.effect, hi] at H
    exact H
  simp only [Term.eval, F, Term.map, image_insert, image_singleton, image_empty,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  apply continuous_sum_at
  intro z hz
  have hz' : z ∈ off {r 2, r 3} x := by simpa only [off, mem_filter] using hz
  obtain ⟨htb, ha⟩ := hp z hz'
  have hzero : marg (D.obs 0) ∅ z ≠ 0 := by
    have hnonneg w : 0 ≤ D.obs 0 w := by
      simp only [ClosedTables.obs, D.mix_zero]
      exact prod_nonneg (fun i _ => D.nonneg i w (w i))
    have hle : marg (D.obs 0) {r 2} z ≤ marg (D.obs 0) ∅ z := by
      unfold marg
      exact sum_le_sum_of_subset_of_nonneg (by simp) (fun w _ _ => hnonneg w)
    have hn : 0 ≤ marg (D.obs 0) {r 2} z := sum_nonneg (fun w _ => hnonneg w)
    exact ((lt_of_le_of_ne hn (Ne.symm ha)).trans_le hle).ne'
  exact (hcont _ _ z htb).mul ((hcont _ _ z hzero).mul (hcont _ _ z ha))

private def bitSize (b : Bool) : ℕ := if b then 2 else 1

private theorem bitSize_le (b : Bool) : bitSize b ≤ 2 := by cases b <;> decide

private def bitPart (b : Bool) (x : Fin 2) : Fin (bitSize b) :=
  if h : b = true then ⟨x.val, by simpa [bitSize, h] using x.isLt⟩
  else ⟨0, by have hb : b = false := Bool.eq_false_iff.mpr h; simp [bitSize, hb]⟩

private def pairBits (l r : Bool) (x y : Fin 2) : Fin (bitSize l * bitSize r) :=
  finProdFinEquiv (bitPart l x, bitPart r y)

private def unpairLeft {l r : Bool} (w : Fin (bitSize l * bitSize r)) : Fin 2 :=
  ⟨(finProdFinEquiv.symm w).1.val, by
    have h := (finProdFinEquiv.symm w).1.isLt
    exact h.trans_le (bitSize_le l)⟩

private def unpairRight {l r : Bool} (w : Fin (bitSize l * bitSize r)) : Fin 2 :=
  ⟨(finProdFinEquiv.symm w).2.val, by
    have h := (finProdFinEquiv.symm w).2.isLt
    exact h.trans_le (bitSize_le r)⟩

private theorem unpairLeft_pair {l r : Bool} (x y : Fin 2) (hl : l = true) :
    unpairLeft (pairBits l r x y) = x := by
  subst l
  apply Fin.ext
  simp [unpairLeft, pairBits, bitPart]

private theorem unpairRight_pair {l r : Bool} (x y : Fin 2) (hr : r = true) :
    unpairRight (pairBits l r x y) = y := by
  subst r
  apply Fin.ext
  simp [unpairRight, pairBits, bitPart]

private theorem pairBits_eq {l r : Bool} {x x' y y' : Fin 2} :
    pairBits l r x y = pairBits l r x' y' ↔
      (l = true → x = x') ∧ (r = true → y = y') := by
  constructor
  · intro h
    exact ⟨fun hl => by simpa only [unpairLeft_pair _ _ hl] using congrArg unpairLeft h,
      fun hr => by simpa only [unpairRight_pair _ _ hr] using congrArg unpairRight h⟩
  · rintro ⟨hl, hr⟩
    unfold pairBits
    congr 1
    apply Prod.ext
    · cases l <;> simp [bitPart, hl]
    · cases r <;> simp [bitPart, hr]

private theorem pairBits_left_surj (w : Fin (bitSize true * bitSize false)) :
    ∃ x : Fin 2, pairBits true false x 0 = w := by
  refine ⟨unpairLeft w, ?_⟩
  unfold pairBits
  apply finProdFinEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply Prod.ext
  · apply Fin.ext
    simp [unpairLeft, bitPart]
  · change _ = (_ : Fin 1)
    exact Subsingleton.elim _ _

private structure Wiring {n : ℕ} (G : Graph (Fin n)) (u v b : Fin n) where
  left : Fin n → Bool
  right : Fin n → Bool
  left_u : left u = true
  right_v : right v = true
  left_b : left b = true
  right_b : right b = false
  uv : u ≠ v
  ub : u ≠ b
  vb : v ≠ b
  parentL : ∀ i, left i = true → i ≠ u → ∃ j ∈ G i, left j = true ∧ j ≠ b
  parentR : ∀ i, (right i = true ∨ i = b) → i ≠ v → ∃ j ∈ G i, right j = true

private def Wiring.card {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) (i : Fin n) : ℕ :=
  bitSize (W.left i) * bitSize (W.right i)

private theorem Wiring.card_pos {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) (i : Fin n) : 0 < W.card i := by
  unfold Wiring.card
  apply Nat.mul_pos <;> simp [bitSize] <;> split <;> decide

private def Wiring.pack {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) (i : Fin n) (x y : Fin 2) : Fin (W.card i) :=
  pairBits (W.left i) (W.right i) (if i = b then max x y else x) y

private noncomputable def Wiring.predict {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) (i : Fin n) (z : ∀ j, Fin (W.card j))
    (x y : Fin 2) : Fin (W.card i) := by
  classical
  exact W.pack i
    (if h : W.left i = true ∧ i ≠ u then
        unpairLeft (z (W.parentL i h.1 h.2).choose) else x)
    (if h : (W.right i = true ∨ i = b) ∧ i ≠ v then
        unpairRight (z (W.parentR i h.1 h.2).choose) else y)

private noncomputable def Wiring.tables {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) : ClosedTables G W.card := by
  classical
  exact {
    cpt := fun i z s => ∑ p : Fin 2 × Fin 2, if s = W.predict i z p.1 p.2 then 1 / 4 else 0
    local_ := by
      intro i z w h
      have he (x y : Fin 2) : W.predict i z x y = W.predict i w x y := by
        unfold Wiring.predict
        congr 1
        · split_ifs with hl
          · rw [h _ (W.parentL _ hl.1 hl.2).choose_spec.1]
          · rfl
        · split_ifs with hr
          · rw [h _ (W.parentR _ hr.1 hr.2).choose_spec.1]
          · rfl
      funext s
      simp only [he]
    nonneg := by
      intro i z s
      apply sum_nonneg
      intro p _
      split_ifs <;> norm_num
    norm := by
      intro i z
      rw [sum_comm]
      simp only [sum_ite_eq', mem_univ, ite_true]
      norm_num
    card_pos := W.card_pos
  }

private theorem Wiring.predict_pack {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) (i : Fin n) (x y x' y' : Fin 2) :
    W.predict i (fun j => W.pack j x y) x' y' =
      W.pack i (if i = u then x' else x) (if i = v then y' else y) := by
  classical
  unfold Wiring.predict Wiring.pack
  simp only [Wiring.card]
  by_cases hib : i = b
  · subst i
    have hiu : b ≠ u := W.ub.symm
    have hiv : b ≠ v := W.vb.symm
    have hl : W.left b = true ∧ b ≠ u := ⟨W.left_b, hiu⟩
    have hr : (W.right b = true ∨ b = b) ∧ b ≠ v := ⟨Or.inr rfl, hiv⟩
    rw [dite_eq_left hl, dite_eq_left hr]
    have hj := (W.parentL b hl.1 hl.2).choose_spec.2
    have hk := (W.parentR b hr.1 hr.2).choose_spec.2
    rw [ite_eq_right hiu, ite_eq_right hiv]
    simp only [ite_eq_right hj.2, unpairLeft_pair _ _ hj.1, unpairRight_pair _ _ hk]
  · simp only [ite_eq_right hib]
    rw [pairBits_eq]
    constructor
    · intro hl
      by_cases hu : i = u
      · simp [hu]
      · have h : W.left i = true ∧ i ≠ u := ⟨hl, hu⟩
        rw [dite_eq_left h, ite_eq_right hu]
        have hj := (W.parentL i h.1 h.2).choose_spec.2
        simp [hj.2, unpairLeft_pair _ _ hj.1]
    · intro hr
      by_cases hv : i = v
      · simp [hv]
      · have h : (W.right i = true ∨ i = b) ∧ i ≠ v := ⟨Or.inl hr, hv⟩
        rw [dite_eq_left h, ite_eq_right hv]
        exact unpairRight_pair _ _ (W.parentR i h.1 h.2).choose_spec.2

private theorem Wiring.table_pack {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) (i : Fin n) (x y : Fin 2) :
    W.tables.cpt i (fun j => W.pack j x y) (W.pack i x y) =
      if i = u ∨ i = v then (1 / 2 : ℝ) else 1 := by
  classical
  simp only [Wiring.tables, W.predict_pack, Fintype.sum_prod_type]
  by_cases hu : i = u
  · subst i
    simp only [ite_true, ite_eq_right W.uv, true_or]
    have h (s : Fin 2) :
        W.pack u x y = W.pack u s y ↔ x = s := by
      simp [Wiring.pack, Wiring.card, W.ub, pairBits_eq, W.left_u]
    simp only [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [mul_ite, mul_zero]
    rw [sum_ite_eq]
    norm_num
  · by_cases hv : i = v
    · subst i
      simp only [ite_eq_right hu, ite_true, or_true]
      have h (s : Fin 2) :
          W.pack v x y = W.pack v x s ↔ y = s := by
        simp [Wiring.pack, Wiring.card, W.vb, pairBits_eq, W.right_v]
      simp only [h, sum_ite_eq, mem_univ, ite_true, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    · simp [hu, hv]
      norm_num

private theorem Wiring.obs_pack {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) (x y : Fin 2) :
    W.tables.obs 0 (fun j => W.pack j x y) = 1 / 4 := by
  classical
  simp only [ClosedTables.obs, ClosedTables.mix_zero, W.table_pack]
  have e : (∏ i : Fin n, if i = u ∨ i = v then (1 / 2 : ℝ) else 1) =
      ∏ i ∈ ({u, v} : Finset (Fin n)), if i = u ∨ i = v then (1 / 2 : ℝ) else 1 := by
    symm
    apply prod_subset (subset_univ _)
    intro i _ hi
    simpa using hi
  rw [e, prod_insert (by simpa using W.uv), prod_singleton]
  norm_num

private theorem Wiring.obs_injective {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) :
    Function.Injective (fun p : Fin 2 × Fin 2 => fun i => W.pack i p.1 p.2) := by
  intro p q h
  apply Prod.ext
  · have h' := congrFun h u
    simp [Wiring.pack, Wiring.card, W.ub, pairBits_eq] at h'
    exact h'.1 W.left_u
  · have h' := congrFun h v
    simp [Wiring.pack, Wiring.card, W.vb, pairBits_eq] at h'
    exact h'.2 W.right_v

private theorem four_world_marg {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w)
    (hn : ∑ w, f w = 1)
    (s : Fin 2 × Fin 2 → ∀ i, Fin (card i)) (hs : Function.Injective s)
    (hm : ∀ p, f (s p) = 1 / 4)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg f S z = ∑ p : Fin 2 × Fin 2, if ∀ i ∈ S, s p i = z i then 1 / 4 else 0 := by
  classical
  let U := univ.image s
  have hUsum : ∑ w ∈ U, f w = 1 := by
    rw [sum_image (fun _ _ _ _ e => hs e)]
    simp only [hm, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    norm_num
  have hout (w : ∀ i, Fin (card i)) (hw : w ∉ U) : f w = 0 := by
    have hle := sum_le_sum_of_subset_of_nonneg (subset_univ (insert w U)) (fun i _ _ => hf i)
    rw [sum_insert hw, hUsum, hn] at hle
    linarith [hf w]
  let g (w : ∀ i, Fin (card i)) : ℝ := if ∀ i ∈ S, w i = z i then f w else 0
  have hg (w : ∀ i, Fin (card i)) (hw : w ∉ U) : g w = 0 := by simp [g, hout w hw]
  have e : marg f S z = ∑ w, g w := by
    unfold marg
    rw [sum_filter]
    exact sum_congr rfl (fun w _ => by simp [g])
  rw [e, ← sum_subset (subset_univ U) (fun w _ hw => hg w hw), sum_image (fun _ _ _ _ e => hs e)]
  exact sum_congr rfl (fun p _ => by simp [g, hm])

private theorem Wiring.marg_pack {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) (hG : Acyclic G)
    (S : Finset (Fin n)) (z : ∀ i, Fin (W.card i)) :
    marg (W.tables.obs 0) S z =
      ∑ p : Fin 2 × Fin 2, if ∀ i ∈ S, W.pack i p.1 p.2 = z i then 1 / 4 else 0 := by
  apply four_world_marg (s := fun p i => W.pack i p.1 p.2)
  · intro w
    simp only [ClosedTables.obs, ClosedTables.mix_zero]
    exact prod_nonneg (fun i _ => W.tables.nonneg i w (w i))
  · exact W.tables.norm_obs hG z
  · exact W.obs_injective
  · exact fun p => W.obs_pack p.1 p.2

private theorem Wiring.pack_left_eq {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) {i : Fin n} (hi : i ≠ b)
    (hl : W.left i = true) (hr : W.right i = false) (x y x' y' : Fin 2) :
    W.pack i x y = W.pack i x' y' ↔ x = x' := by
  simp [Wiring.pack, Wiring.card, hi, hl, hr, pairBits_eq]

private theorem Wiring.pack_right_eq {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) {i : Fin n} (hi : i ≠ b)
    (hl : W.left i = false) (hr : W.right i = true) (x y x' y' : Fin 2) :
    W.pack i x y = W.pack i x' y' ↔ y = y' := by
  simp [Wiring.pack, Wiring.card, hi, hl, hr, pairBits_eq]

private theorem Wiring.pack_b_eq {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) (x y x' : Fin 2) :
    W.pack b x y = W.pack b x' 0 ↔ max x y = x' := by
  simp [Wiring.pack, Wiring.card, W.left_b, W.right_b, pairBits_eq, show (0 : Fin 2) ≤ x' from
    Fin.zero_le x']

private theorem Wiring.pack_surj {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) {i : Fin n}
    (hl : W.left i = true) (hr : W.right i = false) (w : Fin (W.card i)) :
    ∃ x : Fin 2, W.pack i x 0 = w := by
  unfold Wiring.card at w
  have h (w : Fin (bitSize (W.left i) * bitSize (W.right i))) :
      ∃ x : Fin 2, pairBits (W.left i) (W.right i) x 0 = w := by
    revert w
    rw [hl, hr]
    exact pairBits_left_surj
  obtain ⟨x, hx⟩ := h w
  exact ⟨x, by
    unfold Wiring.pack
    simp only [Wiring.card]
    split_ifs
    · simpa [max_eq_left (Fin.zero_le x)] using hx
    · exact hx⟩

private theorem Wiring.interv_pack {n : ℕ} {G : Graph (Fin n)} {u v b t : Fin n}
    (W : Wiring G u v b) (x : ∀ i, Fin (W.card i)) (p q : Fin 2)
    (hs : W.pack t p q = x t) :
    W.tables.interv {t} x 0 (fun i => W.pack i p q) =
      if t = u ∨ t = v then (1 / 2 : ℝ) else 1 / 4 := by
  classical
  let w := fun i => W.pack i p q
  have hobs := W.obs_pack p q
  have htab := W.table_pack t p q
  have e : W.tables.obs 0 w =
      W.tables.cpt t w (w t) * W.tables.interv {t} x 0 w := by
    unfold ClosedTables.obs ClosedTables.interv
    rw [ite_eq_left (by simpa using hs), ← erase_eq]
    simp only [ClosedTables.mix_zero]
    exact (mul_prod_erase _ _ (mem_univ _)).symm
  change W.tables.obs 0 w = _ at hobs
  change W.tables.cpt t w (w t) = _ at htab
  rw [hobs, htab] at e
  split_ifs at e ⊢ <;> linarith

private theorem Wiring.interv_update {n : ℕ} {G : Graph (Fin n)} {u v b t : Fin n}
    (W : Wiring G u v b) (x : ∀ i, Fin (W.card i)) (p q : Fin 2)
    (hsink : ∀ i, t ∉ G i) :
    W.tables.interv {t} x 0 (Function.update (fun i => W.pack i p q) t (x t)) =
      if t = u ∨ t = v then (1 / 2 : ℝ) else 1 / 4 := by
  classical
  let w := fun i => W.pack i p q
  let z := Function.update w t (x t)
  have h := W.interv_pack (t := t) w p q rfl
  convert h using 1
  unfold ClosedTables.interv
  rw [ite_eq_left (by simp), ite_eq_left (by simp [w])]
  apply prod_congr rfl
  intro i hi
  have hit : i ≠ t := by simpa using hi
  rw [W.tables.mix_zero, W.tables.mix_zero, Function.update_of_ne hit]
  rw [W.tables.local_ i z w]
  intro j hj
  exact Function.update_of_ne (show j ≠ t from fun h => hsink i (h ▸ hj)) _ _

private theorem marginal_le_of_outside {n : ℕ} {card : Fin n → ℕ}
    (f : (∀ i, Fin (card i)) → ℝ) (hf : ∀ w, 0 ≤ f w) (hn : ∑ w, f w = 1)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i))
    (U : Finset (∀ i, Fin (card i))) (hU : ∀ w ∈ U, ¬ ∀ i ∈ S, w i = z i) :
    marg f S z ≤ 1 - ∑ w ∈ U, f w := by
  classical
  have hdis : Disjoint U (univ.filter (fun w : ∀ i, Fin (card i) => ∀ i ∈ S, w i = z i)) :=
    Finset.disjoint_left.mpr (fun w hw hz => hU w hw (mem_filter.mp hz).2)
  have hle := sum_le_sum_of_subset_of_nonneg (f := f)
    (subset_univ (U ∪ univ.filter (fun w => ∀ i ∈ S, w i = z i))) (fun w _ _ => hf w)
  rw [sum_union hdis, hn] at hle
  have hm : ∑ w ∈ univ.filter (fun w : ∀ i, Fin (card i) => ∀ i ∈ S, w i = z i), f w = marg f S z := by
    unfold marg
    congr 1
    ext w
    simp only [mem_filter]
  rw [hm] at hle
  linarith

private theorem Wiring.interv_nonneg {n : ℕ} {G : Graph (Fin n)} {u v b : Fin n}
    (W : Wiring G u v b) (I : Finset (Fin n)) (x z : ∀ i, Fin (W.card i)) :
    0 ≤ W.tables.interv I x 0 z := by
  simp only [ClosedTables.interv, ClosedTables.mix_zero]
  split_ifs
  · exact prod_nonneg (fun i _ => W.tables.nonneg i z (z i))
  · exact le_rfl

private theorem Wiring.effect_le {n : ℕ} {G : Graph (Fin n)} {u v b t y : Fin n}
    (W : Wiring G u v b) (hG : Acyclic G)
    (hty : t ≠ y) (htL : W.left t = false) (hyb : y ≠ b) (hyL : W.left y = true) (hyR : W.right y = false)
    (h : t = v ∨ (t ≠ u ∧ t ≠ v ∧ ∀ i, t ∉ G i)) :
    marg (W.tables.interv {t} (fun i => W.pack i 1 0) 0) {y}
      (fun i => W.pack i 1 0) ≤ 1 / 2 := by
  classical
  let x := fun i => W.pack i 1 0
  let f := W.tables.interv {t} x 0
  have hno (q : Fin 2) : W.pack y 0 q ≠ x y := by
    simp [x, W.pack_left_eq hyb hyL hyR]
  rcases h with e | ⟨htu, htv, hsink⟩
  · subst t
    let z := fun i => W.pack i 0 0
    have hz : z v = x v := by
      exact (W.pack_right_eq W.vb htL W.right_v _ _ _ _).mpr rfl
    have hm : f z = 1 / 2 := by
      simpa [f, z] using W.interv_pack x 0 0 hz
    have hl := marginal_le_of_outside f (W.interv_nonneg _ _) (W.tables.norm_interv hG _ _)
      {y} x {z} (by simpa [z] using hno 0)
    rw [sum_singleton, hm] at hl
    linarith
  · let z (q : Fin 2) := Function.update (fun i => W.pack i 0 q) t (x t)
    have hd : z 0 ≠ z 1 := by
      intro e
      have he := congrFun e v
      change Function.update (fun i => W.pack i 0 0) t (x t) v =
        Function.update (fun i => W.pack i 0 1) t (x t) v at he
      rw [Function.update_of_ne htv.symm, Function.update_of_ne htv.symm] at he
      simp only [Wiring.pack, Wiring.card, ite_eq_right W.vb, pairBits_eq] at he
      exact (by decide : (0 : Fin 2) ≠ 1) (he.2 W.right_v)
    have hm (q : Fin 2) : f (z q) = 1 / 4 := by
      simpa [f, z, htu, htv] using W.interv_update x 0 q hsink
    have hn (q : Fin 2) : z q y ≠ x y := by
      simpa [z, Function.update_of_ne hty.symm] using hno q
    have hl := marginal_le_of_outside f (W.interv_nonneg _ _) (W.tables.norm_interv hG _ _)
      {y} x {z 0, z 1} (by
        intro w hw
        rcases mem_insert.mp hw with e | e
        · subst w; simpa using hn 0
        · obtain rfl := mem_singleton.mp e; simpa using hn 1)
    rw [sum_insert (by simpa using hd), sum_singleton, hm, hm] at hl
    linarith

private theorem Wiring.obstruction {n : ℕ} {G : Graph (Fin n)} {u v : Fin n}
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (W : Wiring G u v (r 3)) (hG : Acyclic G)
    (htL : W.left (r 0) = false) (htR : W.right (r 0) = true)
    (haL : W.left (r 2) = true) (haR : W.right (r 2) = false)
    (hyL : W.left (r 1) = true) (hyR : W.right (r 1) = false)
    (h : r 0 = v ∨ (r 0 ≠ u ∧ r 0 ≠ v ∧ ∀ i, r 0 ∉ G i)) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  intro hv
  obtain ⟨hat, hay, hab, hbt, hby, hty⟩ := boundNodes hr
  let x := fun i => W.pack i 1 0
  let f := W.tables.obs 0
  have hM (z : ∀ i, Fin (W.card i)) (hz : z ∈ off {r 2, r 3} x) :
      ∃ a b : Fin 2,
        (W.pack (r 2) a 0 = z (r 2)) ∧ (W.pack (r 3) b 0 = z (r 3)) ∧
        marg f {r 0, r 3} z = 1 / 4 ∧
        marg f ({r 2} ∪ {r 0, r 3}) z = (if a = b then 1 / 4 else 0) ∧
        marg f {r 2} z = 1 / 2 ∧
        marg f ({r 1} ∪ {r 2}) z = (if a = 1 then 1 / 2 else 0) ∧
        marg f {r 3} z = (if b = 1 then 3 / 4 else 1 / 4) := by
    obtain ⟨a, ha⟩ := W.pack_surj haL haR (z (r 2))
    obtain ⟨b, hb⟩ := W.pack_surj W.left_b W.right_b (z (r 3))
    have hz' : ∀ i ∉ ({r 2, r 3} : Finset (Fin n)), z i = x i := by
      simpa only [off, mem_filter, mem_univ, true_and] using hz
    have htz := hz' (r 0) (by simp [hat.symm, hbt.symm])
    have hyz := hz' (r 1) (by simp [hay.symm, hby.symm])
    refine ⟨a, b, ha, hb, ?_⟩
    simp only [f, W.marg_pack hG, ← ha, ← hb, htz, hyz, x, singleton_union, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
      W.pack_left_eq hab haL haR, W.pack_left_eq hby.symm hyL hyR,
      W.pack_right_eq hbt.symm htL htR, W.pack_b_eq]
    fin_cases a <;> fin_cases b <;>
      norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, max_def]
  have hp : ∀ z ∈ off {r 2, r 3} x, marg f {r 0, r 3} z ≠ 0 ∧ marg f {r 2} z ≠ 0 := by
    intro z hz
    obtain ⟨a, b, _, _, htb, _, ha, _, _⟩ := hM z hz
    rw [htb, ha]
    norm_num
  have hn : ∀ z, marg f ∅ z = 1 := fun z => by
    rw [marg_empty, W.tables.norm_obs hG z]
  have hval := W.tables.closed_valid r hv x hp
  change (F.map r).eval f x = marg (W.tables.interv {r 0} x 0) {r 1} x at hval
  have he : (F.map r).eval f x = 3 / 4 := by
    have hsum : (F.map r).eval f x = ∑ z ∈ off {r 2, r 3} x,
        cond f {r 2} {r 0, r 3} z * (cond f {r 3} ∅ z * cond f {r 1} {r 2} z) := by
      simp only [Term.eval, Term.map, F, image_insert, image_singleton, image_empty,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      apply sum_congr _ (fun _ _ => rfl)
      ext z
      simp only [off, mem_filter]
    rw [hsum, sum_eq_single x]
    · have hm := hM x (by simp [off])
      obtain ⟨a, b, ha, hb, htb, hatb, ma, mya, mb⟩ := hm
      have eA := (W.pack_left_eq hab haL haR _ _ _ _).mp ha
      have eB := (W.pack_b_eq b 0 1).mp hb
      simp only [max_eq_left (Fin.zero_le b)] at eB
      subst a
      subst b
      unfold cond
      rw [htb, hatb, mya, ma, union_empty, mb, hn]
      norm_num
    · intro z hz hzx
      obtain ⟨a, b, ha, hb, htb, hatb, ma, mya, mb⟩ := hM z hz
      have h : ¬ (a = 1 ∧ b = 1) := by
        rintro ⟨rfl, rfl⟩
        apply hzx
        funext i
        by_cases hia : i = r 2
        · subst i; exact ha.symm
        · by_cases hib : i = r 3
          · subst i; exact hb.symm
          · have hz' : ∀ j ∉ ({r 2, r 3} : Finset (Fin n)), z j = x j := by
              simpa only [off, mem_filter, mem_univ, true_and] using hz
            exact hz' i (by simp [hia, hib])
      by_cases ha' : a = 1
      · have hb' : a ≠ b := fun e => h ⟨ha', e.symm.trans ha'⟩
        unfold cond
        rw [hatb, htb]
        simp [hb']
      · unfold cond
        rw [mya, ma]
        simp [ha']
    · intro hn'
      exact (hn' (by simp [off])).elim
  have hle := W.effect_le hG hty htL hby.symm hyL hyR h
  change marg (W.tables.interv {r 0} x 0) {r 1} x ≤ 1 / 2 at hle
  linarith

private theorem make_wiring {n : ℕ} (G : Graph (Fin n)) (r : Fin 4 → Fin n)
    (hr : Function.Injective r) (u v : Fin n)
    (huv : u ≠ v) (hut : u ≠ r 0) (hub : u ≠ r 3)
    (hva : v ≠ r 2) (hvy : v ≠ r 1) (hvb : v ≠ r 3)
    (hua : Reach (under G {r 0, r 3}) u (r 2))
    (huy : Reach (under G {r 0, r 3}) u (r 1))
    (hub' : Reach (under G {r 0, r 3}) u (r 3))
    (hvt : Reach (under G {r 2, r 1, r 3}) v (r 0))
    (hvb' : Reach (under G {r 2, r 1, r 3}) v (r 3))
    (h : r 0 = v ∨ (r 0 ≠ u ∧ r 0 ≠ v ∧ ∀ i, r 0 ∉ G i)) :
    Acyclic G → ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  intro hG
  obtain ⟨hat, hay, hab, hbt, hby, hty⟩ := boundNodes hr
  let U (i : Fin n) := i = r 3 ∨ (i ≠ r 0 ∧ Reach (under G {r 0, r 3}) u i)
  let V (i : Fin n) := i ∉ ({r 2, r 1, r 3} : Finset (Fin n)) ∧
    Reach (under G {r 2, r 1, r 3}) v i
  have pu (i : Fin n) (hi : U i) (hiu : i ≠ u) :
      ∃ j ∈ G i, U j ∧ j ≠ r 3 := by
    have hreach : Reach (under G {r 0, r 3}) u i := by
      rcases hi with rfl | hi
      · exact hub'
      · exact hi.2
    rcases hreach.cases_tail with e | ⟨j, hp, he⟩
    · exact (hiu e).elim
    · obtain ⟨he, hj⟩ := mem_sdiff.mp he
      have hj' : j ≠ r 0 ∧ j ≠ r 3 := by simpa using hj
      exact ⟨j, he, Or.inr ⟨hj'.1, hp⟩, hj'.2⟩
  have pv (i : Fin n) (hi : V i ∨ i = r 3) (hiv : i ≠ v) :
      ∃ j ∈ G i, V j := by
    have hreach : Reach (under G {r 2, r 1, r 3}) v i := by
      rcases hi with hi | rfl
      · exact hi.2
      · exact hvb'
    rcases hreach.cases_tail with e | ⟨j, hp, he⟩
    · exact (hiv e).elim
    · obtain ⟨he, hj⟩ := mem_sdiff.mp he
      exact ⟨j, he, hj, hp⟩
  let W : Wiring G u v (r 3) := {
    left := fun i => decide (U i)
    right := fun i => decide (V i)
    left_u := by simp [U, hut, Reach, Relation.ReflTransGen.refl]
    right_v := by simp [V, hva, hvy, hvb, Reach, Relation.ReflTransGen.refl]
    left_b := by simp [U]
    right_b := by simp [V]
    uv := huv
    ub := hub
    vb := hvb
    parentL := by simpa only [decide_eq_true_eq] using pu
    parentR := by simpa only [decide_eq_true_eq] using pv
  }
  apply W.obstruction r hr hG _ _ _ _ _ _ h
  · simp [W, U, hbt.symm]
  · simp [W, V, hat.symm, hty, hbt.symm, hvt]
  · simp [W, U, hat, hua]
  · simp [W, V]
  · simp [W, U, hty.symm, huy]
  · simp [W, V]

private theorem acyclic_subgraph {n : ℕ} {G H : Graph (Fin n)}
    (hG : Acyclic G) (h : H.Sub G) : Acyclic H := by
  obtain ⟨rank, hr⟩ := hG
  exact ⟨rank, fun i j hj => hr i j (h i hj)⟩

private theorem under_subgraph {n : ℕ} (G : Graph (Fin n)) (S : Finset (Fin n)) :
    (under G S).Sub G := fun _ _ he => (mem_sdiff.mp he).1

private theorem under_insert_repeat {n : ℕ} (G : Graph (Fin n)) (t b : Fin n) :
    under (under G {t}) {t, b} = under G {t, b} := by
  funext i
  ext j
  simp [under]
  tauto

theorem nondescendant_B_conditional_separation {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∉ ancestors G {r 3}) :
    DSep (under G {r 0}) {r 2} {r 0} {r 3} := by
  classical
  by_contra hsep
  obtain ⟨u, v, huv, hua, hub, hvt, hvb⟩ :=
    nondescendant_B_failure_requires_distinct_sources G hG r hr hv hty htb hsep
  obtain ⟨hat, hay, hab, hbt, hby, ht_y⟩ := boundNodes hr
  obtain ⟨haT, _⟩ := causal_paths_factor_through_A G hG r hr hv hty
  rw [mem_ancestors_singleton_iff] at haT hty htb
  let H := under G {r 0, r 3}
  let G' := under G {r 0}
  have hy := path_to_A_and_Y_after_cut_of_B_nondescendant G hG r hr hv
    ((mem_ancestors_singleton_iff _ _ _).mpr hty)
    (fun p => htb ((mem_ancestors_singleton_iff _ _ _).mp p))
  have hcut (i : Fin n) : r 0 ∉ H i := fun he => (mem_sdiff.mp he).2 (by simp)
  have hcutB (i : Fin n) : r 3 ∉ H i := fun he => (mem_sdiff.mp he).2 (by simp)
  have hut : u ≠ r 0 := fun e => hat.symm (reach_from_sink hcut (e ▸ hua))
  have huB : u ≠ r 3 := fun e => hab.symm (reach_from_sink hcutB (e ▸ hua))
  have hvt' : v ≠ r 0 := fun e => hbt.symm (reach_from_sink hcut (e ▸ hvb))
  have hvB : v ≠ r 3 := fun e => hbt (reach_from_sink hcutB (e ▸ hvt))
  obtain ⟨rank, hRank⟩ := hG
  have hha : rank (r 0) < rank (r 2) := reach_rank_strict hRank haT hat.symm
  have hhy : rank (r 0) < rank (r 1) := reach_rank_strict hRank hty ht_y
  have hsubH : H.Sub G := under_subgraph G _
  have hvT := reach_mono hsubH hvt
  have hvA : v ≠ r 2 := fun e => (not_le_of_gt hha) (e ▸ reach_rank hRank hvT)
  have hvY : v ≠ r 1 := fun e => (not_le_of_gt hhy) (e ▸ reach_rank hRank hvT)
  have cut {j : Fin n} (p : Reach H v j)
      (nA : ¬ Reach G (r 2) j) (nY : ¬ Reach G (r 1) j) :
      Reach (under G' {r 2, r 1, r 3}) v j := by
    have pp := reach_under_of_no_through {r 2, r 1} p (by
      intro i hi hp
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact nA (reach_mono hsubH hp.2)
      · exact nY (reach_mono hsubH hp.2))
    apply reach_mono _ pp
    intro i k he
    simp only [H, G', under, mem_sdiff, mem_insert, mem_singleton, not_or] at he ⊢
    tauto
  have hT := cut hvt (fun p => (not_le_of_gt hha) (reach_rank hRank p))
    (fun p => (not_le_of_gt hhy) (reach_rank hRank p))
  have hB := cut hvb (fun p => htb (haT.trans p)) (fun p => htb (hty.trans p))
  have e : under G' {r 0, r 3} = H := under_insert_repeat G _ _
  have hc := make_wiring G' r hr u v huv hut huB hvA hvY hvB
    (e.symm ▸ hua) (e.symm ▸ hua.trans hy) (e.symm ▸ hub) hT hB
    (Or.inr ⟨hut.symm, hvt'.symm, fun i he => (mem_sdiff.mp he).2 (by simp)⟩)
  exact hc (acyclic_subgraph ⟨rank, hRank⟩ (under_subgraph G _))
    (fun card => (hv card).anti (under_subgraph G _))

theorem descendant_B_conditional_separation {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) (htb : r 0 ∈ ancestors G {r 3}) :
    DSep G {r 2} {r 3} {r 0} := by
  classical
  by_contra hsep
  obtain ⟨u, hua, hub⟩ := descendant_B_failure_requires_common_source G hG r hr hv hty htb hsep
  obtain ⟨hat, hay, hab, hbt, hby, ht_y⟩ := boundNodes hr
  obtain ⟨hta, hay'⟩ := causal_paths_factor_through_A G hG r hr hv hty
  have hba := descendant_B_cannot_reach_A G hG r hr hv hty htb
  have hab' : r 2 ∉ ancestors G {r 3} := fun e =>
    no_causal_A_with_descendant_B G hG r hr hv ⟨hta, e, hay'⟩
  have hpath := sufficient_paths_for_cut_separation G hG r hr hv hty
  rw [mem_ancestors_singleton_iff] at hta hty htb hay' hba hab' hpath
  have hyb : ¬ Reach G (r 1) (r 3) := fun p => hab' (hay'.trans p)
  have hcut {j : Fin n} (p : Reach (under G {r 0}) u j)
      (hn : ¬ (Reach G u (r 3) ∧ Reach G (r 3) j)) :
      Reach (under G {r 0, r 3}) u j := by
    rw [← under_under_singleton]
    apply reach_under_of_no_through {r 3} p
    intro i hi hp
    obtain rfl := mem_singleton.mp hi
    exact hn ⟨reach_mono (under_subgraph G _) hp.1, reach_mono (under_subgraph G _) hp.2⟩
  have ha := hcut hua (fun hp => hba hp.2)
  have hb : Reach (under G {r 0, r 3}) u (r 3) := by
    rw [← under_under_singleton]
    exact reach_to_cut_node hub
  have hut : u ≠ r 0 := fun e => hat.symm
    (reach_from_sink (fun i he => (mem_sdiff.mp he).2 (by simp)) (e ▸ hua))
  have huB : u ≠ r 3 := fun e => hba (reach_mono (under_subgraph G _) (e ▸ hua))
  have hy := reach_Y_from_A_after_cut G hG r hr hta hpath
  have hb' : Reach (under G {r 2, r 1, r 3}) (r 0) (r 3) := by
    have hh := reach_under_of_no_through {r 2, r 1}
      (reach_to_cut_node htb : Reach (under G {r 3}) (r 0) (r 3)) (by
        intro i hi hp
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hab' (reach_mono (under_subgraph G _) hp.2)
        · exact hyb (reach_mono (under_subgraph G _) hp.2))
    apply reach_mono _ hh
    intro i j he
    simp only [under, mem_sdiff, mem_insert, mem_singleton, not_or] at he ⊢
    tauto
  exact make_wiring G r hr u (r 0) hut hut huB hat.symm ht_y hbt.symm ha
    (ha.trans hy) hb .refl hb' (Or.inl rfl) hG hv

private theorem Wiring.pack_optional_eq {n : ℕ} {G : Graph (Fin n)} {u v c : Fin n}
    (W : Wiring G u v c) {i : Fin n} (hi : i ≠ c) (hr : W.right i = false)
    (x y x' y' : Fin 2) :
    W.pack i x y = W.pack i x' y' ↔ (W.left i = true → x = x') := by
  simp [Wiring.pack, Wiring.card, hi, hr, pairBits_eq]

private theorem Wiring.pack_optional_surj {n : ℕ} {G : Graph (Fin n)} {u v c : Fin n}
    (W : Wiring G u v c) {i : Fin n} (hr : W.right i = false) (w : Fin (W.card i)) :
    ∃ x : Fin 2, W.pack i x 0 = w := by
  by_cases hl : W.left i = true
  · exact W.pack_surj hl hr w
  · have hl' : W.left i = false := Bool.eq_false_iff.mpr hl
    have e : W.card i = 1 := by simp [Wiring.card, bitSize, hl', hr]
    have hs : Subsingleton (Fin (W.card i)) := e ▸ inferInstanceAs (Subsingleton (Fin 1))
    exact ⟨0, hs.elim _ _⟩

private theorem Wiring.outcome_obstruction {n : ℕ} {G : Graph (Fin n)} {u : Fin n}
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (W : Wiring G u (r 0) (r 2)) (hG : Acyclic G)
    (htL : W.left (r 0) = false)
    (hbR : W.right (r 3) = false)
    (hyL : W.left (r 1) = true) (hyR : W.right (r 1) = false) :
    ¬ ValidAll G (F.map r) (r 0) (r 1) := by
  classical
  intro hv
  obtain ⟨hat, hay, hab, hbt, hby, hty⟩ := boundNodes hr
  let x := fun i => W.pack i 1 0
  let f := W.tables.obs 0
  let active := W.left (r 3) = true
  have hM (z : ∀ i, Fin (W.card i)) (hz : z ∈ off {r 2, r 3} x) :
      ∃ a b : Fin 2,
        W.pack (r 2) a 0 = z (r 2) ∧ W.pack (r 3) b 0 = z (r 3) ∧
        marg f {r 0, r 3} z = (if active then 1 / 4 else 1 / 2) ∧
        marg f ({r 2} ∪ {r 0, r 3}) z = (if active → a = b then 1 / 4 else 0) ∧
        marg f {r 2} z = (if a = 1 then 3 / 4 else 1 / 4) ∧
        marg f ({r 1} ∪ {r 2}) z = (if a = 1 then 1 / 2 else 0) ∧
        marg f {r 3} z = (if active then 1 / 2 else 1) := by
    obtain ⟨a, ha⟩ := W.pack_surj W.left_b W.right_b (z (r 2))
    obtain ⟨b, hb⟩ := W.pack_optional_surj hbR (z (r 3))
    have hz' : ∀ i ∉ ({r 2, r 3} : Finset (Fin n)), z i = x i := by
      simpa only [off, mem_filter, mem_univ, true_and] using hz
    have htz := hz' (r 0) (by simp [hat.symm, hbt.symm])
    have hyz := hz' (r 1) (by simp [hay.symm, hby.symm])
    refine ⟨a, b, ha, hb, ?_⟩
    simp only [f, W.marg_pack hG, ← ha, ← hb, htz, hyz, x, singleton_union, mem_insert,
      mem_singleton, forall_eq_or_imp, forall_eq, W.pack_optional_eq hab.symm hbR,
      W.pack_left_eq hay.symm hyL hyR, W.pack_right_eq hat.symm htL W.right_v,
      W.pack_b_eq, ← show active = (W.left (r 3) = true) from rfl]
    by_cases ha' : active <;> fin_cases a <;> fin_cases b <;>
      norm_num [ha', Fintype.sum_prod_type, Fin.sum_univ_two, max_def]
  have hp : ∀ z ∈ off {r 2, r 3} x, marg f {r 0, r 3} z ≠ 0 ∧ marg f {r 2} z ≠ 0 := by
    intro z hz
    obtain ⟨a, b, _, _, htb, _, ha, _, _⟩ := hM z hz
    rw [htb, ha]
    by_cases h : active <;> by_cases ha : a = 1 <;> norm_num [h, ha]
  have hn : ∀ z, marg f ∅ z = 1 := fun z => by
    rw [marg_empty, W.tables.norm_obs hG z]
  have summand (z : ∀ i, Fin (W.card i)) (hz : z ∈ off {r 2, r 3} x) :
      cond f {r 2} {r 0, r 3} z * (cond f {r 3} ∅ z * cond f {r 1} {r 2} z) =
        if z = x then 1 / 3 else 0 := by
    obtain ⟨a, b, ha, hb, htb, hatb, ma, mya, mb⟩ := hM z hz
    have hzx : z = x ↔ a = 1 ∧ (active → b = 1) := by
      constructor
      · rintro rfl
        exact ⟨by simpa only [x, W.pack_b_eq, max_eq_left (Fin.zero_le a)] using ha,
          by simpa only [x, W.pack_optional_eq hab.symm hbR] using hb⟩
      · rintro ⟨rfl, hb'⟩
        funext i
        by_cases hia : i = r 2
        · subst i; exact ha.symm
        · by_cases hib : i = r 3
          · subst i
            exact hb.symm.trans ((W.pack_optional_eq hab.symm hbR _ _ _ _).mpr hb')
          · have hz' : ∀ j ∉ ({r 2, r 3} : Finset (Fin n)), z j = x j := by
              simpa only [off, mem_filter, mem_univ, true_and] using hz
            exact hz' i (by simp [hia, hib])
    unfold cond
    rw [hatb, htb, mya, ma, union_empty, mb, hn]
    rw [ite_congr (propext hzx) (fun _ => rfl) (fun _ => rfl)]
    by_cases ha' : active <;> fin_cases a <;> fin_cases b <;> norm_num [ha']
  have he : (F.map r).eval f x = 1 / 3 := by
    have hsum : (F.map r).eval f x = ∑ z ∈ off {r 2, r 3} x,
        cond f {r 2} {r 0, r 3} z * (cond f {r 3} ∅ z * cond f {r 1} {r 2} z) := by
      simp only [Term.eval, Term.map, F, image_insert, image_singleton, image_empty,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      apply sum_congr _ (fun _ _ => rfl)
      ext z
      simp only [off, mem_filter]
    rw [hsum, sum_congr rfl summand, sum_ite_eq']
    simp [off]
  have hval := W.tables.closed_valid r hv x hp
  change (F.map r).eval f x = marg (W.tables.interv {r 0} x 0) {r 1} x at hval
  have hm : W.tables.interv {r 0} x 0 x = 1 / 2 := by
    simpa [x] using W.interv_pack (t := r 0) x 1 0 rfl
  have hle : (1 / 2 : ℝ) ≤ marg (W.tables.interv {r 0} x 0) {r 1} x := by
    rw [← hm]
    unfold marg
    exact single_le_sum (fun z _ => W.interv_nonneg _ _ z) (by simp)
  linarith

theorem no_common_A_Y_source_after_cut {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) :
    ∀ u, ¬ (Reach (under G {r 0, r 2}) u (r 1) ∧
      Reach (under G {r 0, r 2}) u (r 2)) := by
  classical
  rintro u ⟨huy, hua⟩
  obtain ⟨hat, hay, hab, hbt, hby, ht_y⟩ := boundNodes hr
  obtain ⟨hta, hay'⟩ := causal_paths_factor_through_A G hG r hr hv hty
  have hno : ¬ (r 0 ∈ ancestors G {r 3} ∧ r 3 ∈ ancestors G {r 2}) :=
    fun h => no_directed_chain_through_B_before_A G hG r hr hv ⟨h.1, h.2, hay'⟩
  rw [mem_ancestors_singleton_iff, mem_ancestors_singleton_iff] at hno
  rw [mem_ancestors_singleton_iff] at hta hay'
  obtain ⟨rank, hRank⟩ := hG
  have hY : ¬ Reach G (r 1) (r 2) :=
    fun p => (not_le_of_gt (reach_rank_strict hRank hay' hay)) (reach_rank hRank p)
  let L := under G {r 0, r 2}
  let R := under G {r 2, r 1, r 3}
  have hur : u ≠ r 0 := fun e => ht_y
    (reach_from_sink (fun i he => (mem_sdiff.mp he).2 (by simp)) (e ▸ huy))
  have hua' : u ≠ r 2 := fun e => hay
    (reach_from_sink (fun i he => (mem_sdiff.mp he).2 (by simp)) (e ▸ huy))
  have hta' : Reach R (r 0) (r 2) := by
    have h := reach_to_cut_node hta
    apply reach_mono _
      (reach_under_of_no_through {r 1, r 3} h (by
        intro i hi hp
        simp only [mem_insert, mem_singleton] at hi
        rcases hi with rfl | rfl
        · exact hY (reach_mono (under_subgraph G _) hp.2)
        · exact hno ⟨reach_mono (under_subgraph G _) hp.1, reach_mono (under_subgraph G _) hp.2⟩))
    intro i j he
    simp only [R, under, mem_sdiff, mem_insert, mem_singleton, not_or] at he ⊢
    tauto
  let U (i : Fin n) := i = r 2 ∨ (i ≠ r 0 ∧ Reach L u i)
  let V (i : Fin n) := i ∉ ({r 2, r 1, r 3} : Finset (Fin n)) ∧ Reach R (r 0) i
  have pu (i : Fin n) (hi : U i) (hiu : i ≠ u) :
      ∃ j ∈ G i, U j ∧ j ≠ r 2 := by
    have hreach : Reach L u i := by
      rcases hi with rfl | hi
      · exact hua
      · exact hi.2
    rcases hreach.cases_tail with e | ⟨j, hp, he⟩
    · exact (hiu e).elim
    · obtain ⟨he, hj⟩ := mem_sdiff.mp he
      have hj' : j ≠ r 0 ∧ j ≠ r 2 := by simpa using hj
      exact ⟨j, he, Or.inr ⟨hj'.1, hp⟩, hj'.2⟩
  have pv (i : Fin n) (hi : V i ∨ i = r 2) (hit : i ≠ r 0) :
      ∃ j ∈ G i, V j := by
    have hreach : Reach R (r 0) i := by
      rcases hi with hi | rfl
      · exact hi.2
      · exact hta'
    rcases hreach.cases_tail with e | ⟨j, hp, he⟩
    · exact (hit e).elim
    · obtain ⟨he, hj⟩ := mem_sdiff.mp he
      exact ⟨j, he, hj, hp⟩
  let W : Wiring G u (r 0) (r 2) := {
    left := fun i => decide (U i)
    right := fun i => decide (V i)
    left_u := by simp [U, hur, Reach, Relation.ReflTransGen.refl]
    right_v := by simp [V, hat.symm, ht_y, hbt.symm, Reach, Relation.ReflTransGen.refl]
    left_b := by simp [U]
    right_b := by simp [V]
    uv := hur
    ub := hua'
    vb := hat.symm
    parentL := by simpa only [decide_eq_true_eq] using pu
    parentR := by simpa only [decide_eq_true_eq] using pv
  }
  refine W.outcome_obstruction r hr ⟨rank, hRank⟩ ?_ ?_ ?_ ?_ hv
  · simp [W, U, hat.symm]
  · simp [W, V]
  · simp [W, U, ht_y.symm, show Reach L u (r 1) from huy]
  · simp [W, V]

theorem causal_outcome_failure_requires_common_source {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1})
    (hfail : ¬ DSep G {r 1} {r 0} {r 2}) :
    ∃ u, Reach (under G {r 0, r 2}) u (r 0) ∧ Reach (under G {r 0, r 2}) u (r 1) := by
  classical
  have hAy := no_common_A_Y_source_after_cut G hG r hr hv hty
  obtain ⟨hat, hay, _, _, _, ht_y⟩ := boundNodes hr
  have hn := no_directed_path_avoiding_A G hG r hr hv
  rw [mem_ancestors_singleton_iff] at hn
  let H := under G {r 2}
  have cutY {u : Fin n} (p : Reach H u (r 1)) : Reach (under G {r 0, r 2}) u (r 1) := by
    rw [show ({r 0, r 2} : Finset (Fin n)) = {r 2, r 0} from pair_comm _ _,
      ← under_under_singleton]
    exact reach_under_of_no_through {r 0} p (fun i hi h => hn ((mem_singleton.mp hi) ▸ h.2))
  have cutT {u : Fin n} (p : Reach H u (r 0)) : Reach (under G {r 0, r 2}) u (r 0) := by
    rw [show ({r 0, r 2} : Finset (Fin n)) = {r 2, r 0} from pair_comm _ _,
      ← under_under_singleton]
    exact reach_to_cut_node p
  by_contra h
  apply hfail
  apply singleton_conditioning_of_disjoint_sources G hay.symm hat.symm
  · intro u hp
    exact h ⟨u, cutT hp.2, cutY hp.1⟩
  · intro u hp
    rcases reach_under_or_through {r 0} hp.2 with hcut | ⟨v, hv, p, _⟩
    · rw [under_under_singleton, show ({r 2, r 0} : Finset (Fin n)) = {r 0, r 2} from
        pair_comm _ _] at hcut
      exact hAy u ⟨cutY hp.1, hcut⟩
    · obtain rfl := mem_singleton.mp hv
      exact h ⟨u, cutT p, cutY hp.1⟩

private theorem eval_lower_on_mediator {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {r : Fin 4 → Fin n} (hr : Function.Injective r) {card : Fin n → ℕ}
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i))
    (hc : ∀ z, cond M.joint {r 2} {r 0, r 3} z = cond M.joint {r 2} {r 0} z)
    (hA : (3 / 4 : ℝ) < cond M.joint {r 2} {r 0} x)
    (hY : (3 / 4 : ℝ) < cond M.joint {r 1} {r 2} x) :
    (9 / 16 : ℝ) < (F.map r).eval M.joint x := by
  classical
  obtain ⟨hat, hay, hab, hbt, hby, hty⟩ := boundNodes hr
  have hn : marg M.joint ∅ x = 1 := by
    rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hG]
  have hnonneg (S D : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      0 ≤ cond M.joint S D z := by
    unfold cond
    exact div_nonneg
      (sum_nonneg (fun w _ => prod_nonneg (fun i _ => (M.pos i w (w i)).le)))
      (sum_nonneg (fun w _ => prod_nonneg (fun i _ => (M.pos i w (w i)).le)))
  let f (z : ∀ i, Fin (card i)) := cond M.joint {r 2} {r 0, r 3} z *
      (cond M.joint {r 3} ∅ z * cond M.joint {r 1} {r 2} z)
  have eg : (F.map r).eval M.joint x = ∑ z ∈ off {r 2, r 3} x, f z := by
    simp only [Term.eval, Term.map, F, image_insert, image_singleton, image_empty,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [off, mem_filter]
  rw [eg, show ({r 2, r 3} : Finset (Fin n)) = insert (r 3) {r 2} from pair_comm _ _,
    sum_off_insert (by simpa using hab.symm)]
  apply lt_of_lt_of_le ?_ (single_le_sum (a := x) (fun z _ =>
    sum_nonneg (fun v _ => mul_nonneg (hnonneg _ _ _) (mul_nonneg (hnonneg _ _ _) (hnonneg _ _ _))))
    (by simp [off]))
  have e (v : Fin (card (r 3))) :
      f (Function.update x (r 3) v) = cond M.joint {r 3} ∅ (Function.update x (r 3) v) *
        (cond M.joint {r 2} {r 0} x * cond M.joint {r 1} {r 2} x) := by
    unfold f
    rw [hc]
    have eA : cond M.joint {r 2} {r 0} (Function.update x (r 3) v) =
        cond M.joint {r 2} {r 0} x := by
      apply cond_congr
      intro i hi
      apply Function.update_of_ne
      simp only [mem_union, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hab
      · exact hbt.symm
    have eY : cond M.joint {r 1} {r 2} (Function.update x (r 3) v) =
        cond M.joint {r 1} {r 2} x := by
      apply cond_congr
      intro i hi
      apply Function.update_of_ne
      simp only [mem_union, mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact hby.symm
      · exact hab
    rw [eA, eY]
    ring
  change (9 / 16 : ℝ) < ∑ v : Fin (card (r 3)), f (Function.update x (r 3) v)
  simp_rw [e]
  rw [← sum_mul, sum_cond_one M.joint (notMem_empty (r 3)) x (by rw [hn]; norm_num), one_mul]
  nlinarith only [mul_lt_mul hA hY.le (by norm_num)
    (show 0 ≤ cond M.joint {r 2} {r 0} x from hnonneg _ _ _)]

theorem no_common_T_Y_source_after_cut {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) :
    ∀ u, ¬ (Reach (under G {r 0, r 2}) u (r 0) ∧
      Reach (under G {r 0, r 2}) u (r 1)) := by
  classical
  rintro u ⟨hut, huy⟩
  obtain ⟨hat, hay, hab, hbt, hby, ht_y⟩ := boundNodes hr
  obtain ⟨hta, hay'⟩ := causal_paths_factor_through_A G hG r hr hv hty
  have hNo := no_directed_path_avoiding_A G hG r hr hv
  have hNoB : ¬ (Reach G (r 0) (r 3) ∧ Reach G (r 3) (r 2)) := fun h =>
    no_directed_chain_through_B_before_A G hG r hr hv
      ⟨(mem_ancestors_singleton_iff _ _ _).mpr h.1,
        (mem_ancestors_singleton_iff _ _ _).mpr h.2, hay'⟩
  rw [mem_ancestors_singleton_iff] at hta hNo
  let t := r 0
  let a := r 2
  let b := r 3
  let y := r 1
  let L := under G {a}
  let K := under G {t, a}
  have hsubL : L.Sub G := under_subgraph G _
  have hsubK : K.Sub L := fun _ _ he => by
    simpa only [K, L, under, mem_sdiff, mem_insert, mem_singleton, not_or] using
      And.intro (mem_sdiff.mp he).1 (fun hh : _ = a => (mem_sdiff.mp he).2 (by simp [hh]))
  let D := univ.filter (fun i => i ≠ t ∧ Reach L t i ∧ Reach G i a)
  have memD (i : Fin n) : i ∈ D ↔ i ≠ t ∧ Reach L t i ∧ Reach G i a := by simp [D]
  have htD : t ∉ D := fun h => ((memD t).mp h).1 rfl
  have hbD : b ∉ D := fun h => hNoB ⟨reach_mono hsubL ((memD b).mp h).2.1, ((memD b).mp h).2.2⟩
  have htaL : Reach L t a := reach_to_cut_node hta
  have haD : a ∈ D := (memD a).mpr ⟨hat, htaL, .refl⟩
  let H : Graph (Fin n) := fun i => (L i).filter
    (fun j => if i ∈ D then j ∈ D ∨ j = t else j ∉ D ∧ j ≠ t)
  have hsubH : H.Sub G := fun i j hj => hsubL i (mem_filter.mp hj).1
  have hH : Acyclic H := acyclic_subgraph hG hsubH
  obtain ⟨rank, hRank⟩ := hG
  have haPath {i : Fin n} (p : Reach L t i) (h : Reach G i a) : Reach H t i := by
    induction p with
    | refl => exact .refl
    | @tail i j p he ih =>
      have hGedge : i ∈ G j := hsubL j he
      have hjne : j ≠ t := by
        have hl := reach_rank hRank (reach_mono hsubL p)
        exact fun e => (not_lt_of_ge hl) (e ▸ hRank j i hGedge)
      have hjD : j ∈ D := (memD j).mpr ⟨hjne, p.tail he, h⟩
      have hiA : Reach G i a := h.head hGedge
      refine (ih hiA).tail (mem_filter.mpr ⟨he, ?_⟩)
      rw [ite_eq_left hjD]
      by_cases e : i = t
      · exact Or.inr e
      · exact Or.inl ((memD i).mpr ⟨e, p, hiA⟩)
  have outside {i j : Fin n} (p : Reach K i j)
      (hd : ∀ s, Reach K s j → s ∉ D) : Reach H i j := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head i k he p ih =>
      apply ih.head
      refine mem_filter.mpr ⟨hsubK k he, ?_⟩
      rw [ite_eq_right (hd k p)]
      exact ⟨hd i (p.head he), fun e => (mem_sdiff.mp he).2 (by simp [e])⟩
  have htPath : Reach H u t := outside hut (fun s p hs => by
    obtain ⟨hst, hts, _⟩ := (memD s).mp hs
    exact (not_le_of_gt (reach_rank_strict hRank (reach_mono hsubL hts) hst.symm))
      (reach_rank hRank (reach_mono hsubL (reach_mono hsubK p))))
  have hyPath : Reach H u y := outside huy (fun s p hs =>
    hNo (((memD s).mp hs).2.1.trans (reach_mono hsubK p)))
  have huA : Reach H u a := htPath.trans (haPath htaL .refl)
  obtain ⟨W⟩ := copyWitness H u ∅ (by simp) (by simp)
  let M := W.model
  let x := W.x
  have htDiff := W.different t (by simp) htPath
  have haDiff := W.different a (by simp) huA
  have hyDiff := W.different y (by simp) hyPath
  have hf (w : ∀ i, Fin (W.card i)) : 0 ≤ M.joint w :=
    prod_nonneg (fun i _ => (M.pos i w (w i)).le)
  have hn : ∑ w, M.joint w = 1 := by rw [← M.doJoint_empty (x 0), M.sum_doJoint hH]
  have hA := cond_large_of_two_points M.joint hf hn {a} {t} (x 1) (x 0)
    (W.obsMass 1) (W.obsMass 0) (fun h => htDiff (h t (by simp)))
  have hY := cond_large_of_two_points M.joint hf hn {y} {a} (x 1) (x 0)
    (W.obsMass 1) (W.obsMass 0) (fun h => haDiff (h a (by simp)))
  have hc (z : ∀ i, Fin (W.card i)) :
      cond M.joint {a} {t, b} z = cond M.joint {a} {t} z := by
    rw [show ({t, b} : Finset (Fin n)) = {b, t} from pair_comm _ _]
    apply cond_eq_on_cut M D hbD haD htD
    intro i j hj
    have he := (mem_filter.mp hj).2
    by_cases hi : i ∈ D
    · rw [ite_eq_left hi] at he
      exact he.elim (fun hj => Or.inr (by simp [hi, hj])) Or.inl
    · rw [ite_eq_right hi] at he
      exact Or.inr (by simp [hi, he.1])
  have hFormula := eval_lower_on_mediator hH hr M (x 1) hc hA hY
  let z := fun i => if i ∈ D ∨ i = t then x 1 i else x 0 i
  have hout : z y = x 0 y := by
    have hyD : y ∉ D := fun h => hNo ((memD y).mp h).2.1
    simp [z, hyD, show y ≠ t from ht_y.symm]
  have tmass : M.doJoint {t} (x 1) z = ∏ i ∈ univ \ {t}, M.cpt i (x 0) (x 0 i) := by
    unfold Model.doJoint
    rw [ite_eq_left (by simp [z])]
    refine prod_congr rfl ?_
    intro i hi
    have hit : i ≠ t := by simpa using hi
    by_cases hiD : i ∈ D
    · have he : M.cpt i z = M.cpt i (x 1) := by
        apply M.local_
        intro j hj
        have hp := (mem_filter.mp hj).2
        rw [ite_eq_left hiD] at hp
        exact ite_eq_left hp
      rw [he, show z i = x 1 i from ite_eq_left (Or.inl hiD)]
      exact (W.rowsEqual i).symm
    · have he : M.cpt i z = M.cpt i (x 0) := by
        apply M.local_
        intro j hj
        have hp := (mem_filter.mp hj).2
        rw [ite_eq_right hiD] at hp
        exact ite_eq_right (not_or.mpr hp)
      rw [he, show z i = x 0 i from ite_eq_right (not_or.mpr ⟨hiD, hit⟩)]
  have hm : (15 / 32 : ℝ) < M.doJoint {t} (x 1) z := by
    apply (W.obsMass 0).trans_le
    have e : M.joint (x 0) = M.cpt t (x 0) (x 0 t) * M.doJoint {t} (x 1) z := by
      unfold Model.joint
      rw [tmass, ← erase_eq]
      exact (mul_prod_erase _ _ (mem_univ t)).symm
    have hp : M.cpt t (x 0) (x 0 t) ≤ 1 := by
      rw [← M.norm t (x 0)]
      exact single_le_sum (fun v _ => (M.pos t (x 0) v).le) (mem_univ _)
    rw [e]
    exact mul_le_of_le_one_left (M.doJoint_nonneg _ _ _) hp
  have hEffect := marginal_lt_of_outside (M.doJoint {t} (x 1)) (M.doJoint_nonneg _ _)
    (M.sum_doJoint hH _ _) {y} (x 1) z (by simpa [hout] using hyDiff) hm
  have hh := ((hv W.card).anti hsubH) M (x 1)
  change _ = marg (M.doJoint {t} (x 1)) {y} (x 1) at hh
  linarith

theorem causal_outcome_separation {n : ℕ} (G : Graph (Fin n))
    (hG : Acyclic G) (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) :
    DSep G {r 1} {r 0} {r 2} := by
  classical
  by_contra h
  obtain ⟨u, hu⟩ := causal_outcome_failure_requires_common_source G hG r hr hv hty h
  exact no_common_T_Y_source_after_cut G hG r hr hv hty u hu

theorem noncausal_failure_sources {n : ℕ} (G : Graph (Fin n))
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hay : ¬ DSep G {r 2} {r 1} ∅)
    (hat : ¬ DSep G {r 2} {r 0} {r 3}) :
    (∃ u, Reach G u (r 2) ∧ Reach G u (r 1)) ∧
      ((∃ v, Reach (under G {r 3}) v (r 2) ∧ Reach (under G {r 3}) v (r 0)) ∨
       (∃ v w, v ≠ w ∧
          Reach (under G {r 3}) v (r 2) ∧ Reach (under G {r 3}) v (r 3) ∧
          Reach (under G {r 3}) w (r 0) ∧ Reach (under G {r 3}) w (r 3))) := by
  classical
  obtain ⟨_, _, hab, hbt, _, _⟩ := boundNodes hr
  constructor
  · by_contra h
    exact hay (dsep_empty_of_no_common_ancestor G _ _ (fun u hu => h ⟨u, hu⟩))
  by_cases hAT : ∃ v, Reach (under G {r 3}) v (r 2) ∧ Reach (under G {r 3}) v (r 0)
  · exact Or.inl hAT
  · right
    have hAB : ∃ v, Reach (under G {r 3}) v (r 2) ∧ Reach (under G {r 3}) v (r 3) := by
      by_contra h
      exact hat (singleton_conditioning_of_disjoint_sources G hab hbt.symm
        (fun v hv => hAT ⟨v, hv⟩) (fun v hv => h ⟨v, hv⟩))
    have hTB : ∃ v, Reach (under G {r 3}) v (r 0) ∧ Reach (under G {r 3}) v (r 3) := by
      by_contra h
      exact hat (singleton_conditioning_of_disjoint_sources G hbt.symm hab
        (fun v hv => hAT ⟨v, hv.symm⟩) (fun v hv => h ⟨v, hv⟩)).symm
    obtain ⟨v, hvA, hvB⟩ := hAB
    obtain ⟨w, hwT, hwB⟩ := hTB
    exact ⟨v, w, fun e => hAT ⟨v, hvA, e ▸ hwT⟩, hvA, hvB, hwT, hwB⟩

theorem causal_necessary {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (hty : r 0 ∈ ancestors G {r 1}) : C.Holds G r := by
  classical
  have hY := causal_outcome_separation G hG r hr hv hty
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil,
    LawfulSingleton.insert_empty_eq, bar_empty, under_empty]
  by_cases hb : r 0 ∈ ancestors G {r 3}
  · exact Or.inr (Or.inr (Or.inr ⟨hty, hY, hb,
      descendant_B_conditional_separation G hG r hr hv hty hb,
      descendant_B_marginal_separation G hG r hr hv hty hb⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨hty, hY, hb,
      nondescendant_B_conditional_separation G hG r hr hv hty hb⟩))

private theorem sum_drop_nonancestors {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (K : (i : Fin n) → (Fin n → Fin 2) → Fin 2 → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    (S D : Finset (Fin n)) (hS : ∀ i ∈ S, G i ⊆ S) (hD : D ⊆ S)
    (x : Fin n → Fin 2) (U : Finset (Fin n)) (hU : Disjoint S U) :
    (∑ z ∈ off (D ∪ U) x, ∏ i ∈ S ∪ U, K i z (z i)) =
      ∑ z ∈ off D x, ∏ i ∈ S, K i z (z i) := by
  classical
  obtain ⟨rank, hrank⟩ := hG
  induction U using Finset.strongInduction with
  | H U ih =>
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨m, hm, hmax⟩ := U.exists_max_image rank hne
    have hmS : m ∉ S := fun h => Finset.disjoint_left.mp hU h hm
    have hmD : m ∉ D := fun h => hmS (hD h)
    have hmfree : m ∉ D ∪ U.erase m := by simp [hmD]
    have hmprod : m ∉ S ∪ U.erase m := by simp [hmS]
    have hchild : ∀ i ∈ S ∪ U.erase m, m ∉ G i := by
      intro i hi he
      rcases mem_union.mp hi with hi | hi
      · exact hmS (hS i hi he)
      · exact (not_lt_of_ge (hmax i (mem_of_mem_erase hi))) (hrank i m he)
    have hself : m ∉ G m := fun he => (lt_irrefl _) (hrank m m he)
    have he (L : Finset (Fin n)) : L ∪ U = insert m (L ∪ U.erase m) := by
      rw [← union_insert, insert_erase hm]
    rw [he D, sum_off_insert hmfree, he S]
    have hterm (z : Fin n → Fin 2) (u : Fin 2) :
        (∏ i ∈ insert m (S ∪ U.erase m), K i (Function.update z m u)
          (Function.update z m u i)) =
          K m z u * ∏ i ∈ S ∪ U.erase m, K i z (z i) := by
      rw [prod_insert hmprod, Function.update_self]
      congr 1
      · exact congrFun (hK m _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hself (e ▸ hj)) u z) u
      · apply prod_congr rfl
        intro i hi
        rw [Function.update_of_ne (show i ≠ m from fun e => hmprod (e ▸ hi))]
        exact congrFun (hK i _ _ fun j hj =>
          Function.update_of_ne (show j ≠ m from fun e => hchild i hi (e ▸ hj)) u z) (z i)
    simp only [hterm, ← sum_mul, hn, one_mul]
    exact ih _ (erase_ssubset hm) (hU.mono_right (erase_subset _ _))

private theorem marg_ancestral_binary {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (K : (i : Fin n) → (Fin n → Fin 2) → Fin 2 → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    (y : Fin n) (x : Fin n → Fin 2) :
    marg (fun z => ∏ i, K i z (z i)) {y} x =
      ∑ z ∈ off ((ancestors G {y}).erase y) x, ∏ i ∈ ancestors G {y}, K i z (z i) := by
  classical
  let S := ancestors G {y}
  have hy : y ∈ S := seed_mem_ancestors G {y} (mem_singleton_self y)
  have hf : S.erase y ∪ (univ \ S) = univ \ {y} := by
    ext i
    simp only [mem_union, mem_erase, mem_sdiff, mem_univ, true_and, mem_singleton]
    have : i = y → i ∈ S := fun e => e ▸ hy
    tauto
  have hp : S ∪ (univ \ S) = univ := by ext i; simp
  have hdis : Disjoint S (univ \ S) :=
    disjoint_left.mpr (fun i hi hj => (mem_sdiff.mp hj).2 hi)
  have H := sum_drop_nonancestors hG K hK hn S (S.erase y)
    (fun i hi j hj => ancestors_parent_closed G {y} hi hj) (erase_subset _ _) x _ hdis
  rw [hf, hp] at H
  rw [← H]
  unfold marg off
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp

private theorem effect_eq_marg_binary {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    (M : Model G (fun _ => Fin 2)) (t y : Fin n) (ht : t ∉ ancestors G {y})
    (x : Fin n → Fin 2) :
    M.effect t y x = marg M.joint {y} x := by
  classical
  let K (i : Fin n) (z : Fin n → Fin 2) (v : Fin 2) : ℝ :=
    if i = t then (if v = x t then 1 else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : Fin n → Fin 2) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : Fin n → Fin 2) : ∑ v, K i z v = 1 := by
    by_cases hi : i = t <;> simp [K, hi, M.norm]
  have e : M.doJoint {t} x = fun z => ∏ i, K i z (z i) := by
    funext z
    rw [Model.doJoint, ← erase_eq, ← mul_prod_erase _ _ (mem_univ t)]
    have hp : ∏ i ∈ univ.erase t, K i z (z i) = ∏ i ∈ univ.erase t, M.cpt i z (z i) :=
      prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
    simp only [hp, K, ite_eq_left rfl, mem_singleton, forall_eq]
    split_ifs <;> simp
  unfold Model.effect Model.joint
  rw [e, marg_ancestral_binary hG K hK hn,
    marg_ancestral_binary hG M.cpt M.local_ M.norm]
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun i hi =>
    ite_eq_right (show i ≠ t from fun e => ht (e ▸ hi))))

private def binaryState {n : ℕ} (r : Fin 4 → Fin n)
    (t y a b : Fin 2) (i : Fin n) : Fin 2 :=
  if i = r 0 then t else if i = r 1 then y else if i = r 2 then a else
    if i = r 3 then b else 0

private theorem binaryState_roles {n : ℕ} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (t y a b : Fin 2) :
    binaryState r t y a b (r 0) = t ∧ binaryState r t y a b (r 1) = y ∧
      binaryState r t y a b (r 2) = a ∧ binaryState r t y a b (r 3) = b := by
  obtain ⟨hat, hay, hab, hbt, hby, hty⟩ := boundNodes hr
  simp [binaryState, hty.symm, hat, hay, hbt, hby, hab.symm]

private noncomputable def binaryMarg {n : ℕ} {R : Type*} [CommRing R]
    (f : (Fin n → Fin 2) → R) (r : Fin 4 → Fin n) (S : Finset (Fin n))
    (t y a b : Fin 2) : R :=
  ∑ w ∈ univ.filter (fun w : Fin n → Fin 2 =>
    ∀ i ∈ S, w i = binaryState r t y a b i), f w

private theorem binaryMarg_eq_marg {n : ℕ} (f : (Fin n → Fin 2) → ℝ)
    (r : Fin 4 → Fin n) (S : Finset (Fin n)) (t y a b : Fin 2) :
    binaryMarg f r S t y a b = marg f S (binaryState r t y a b) := by
  unfold binaryMarg marg
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [mem_filter]

private noncomputable def ayScore {n : ℕ} {R : Type*} [CommRing R]
    (f : (Fin n → Fin 2) → R) (r : Fin 4 → Fin n) : R :=
  let m := binaryMarg f r
  m {r 1, r 2} 0 1 1 0 * m {r 2} 0 1 0 0 -
    m {r 1, r 2} 0 1 0 0 * m {r 2} 0 1 1 0

private noncomputable def atScore {n : ℕ} {R : Type*} [CommRing R]
    (f : (Fin n → Fin 2) → R) (r : Fin 4 → Fin n) : R :=
  let m := binaryMarg f r
  m {r 2, r 0, r 3} 0 1 1 0 * m {r 3} 0 1 0 0 * m {r 0, r 3} 0 1 0 1 +
    m {r 2, r 0, r 3} 0 1 1 1 * m {r 3} 0 1 0 1 * m {r 0, r 3} 0 1 0 0 -
    m {r 2} 0 1 1 0 * m {r 0, r 3} 0 1 0 0 * m {r 0, r 3} 0 1 0 1

private theorem binary_formula_eval {n : ℕ} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (f : (Fin n → Fin 2) → ℝ)
    (hn : ∑ w, f w = 1) :
    (F.map r).eval f (binaryState r 0 1 0 0) =
      ∑ b : Fin 2, ∑ a : Fin 2,
        binaryMarg f r {r 2, r 0, r 3} 0 1 a b /
          binaryMarg f r {r 0, r 3} 0 1 0 b *
        (binaryMarg f r {r 3} 0 1 0 b *
        (binaryMarg f r {r 1, r 2} 0 1 a 0 / binaryMarg f r {r 2} 0 1 a 0)) := by
  classical
  obtain ⟨hat, hay, hab, hbt, hby, hty⟩ := boundNodes hr
  let x := binaryState r 0 1 0 0
  let g (z : Fin n → Fin 2) :=
    cond f {r 2} {r 0, r 3} z * (cond f {r 3} ∅ z * cond f {r 1} {r 2} z)
  have he : (F.map r).eval f x = ∑ z ∈ off {r 2, r 3} x, g z := by
    simp only [Term.eval, Term.map, F, image_insert, image_singleton, image_empty,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    apply sum_congr _ (fun _ _ => rfl)
    ext w
    simp only [off, mem_filter]
  rw [he, sum_off_insert (show r 2 ∉ ({r 3} : Finset (Fin n)) by simpa using hab),
    ← (Finset.insert_empty (a := r 3)), sum_off_insert (notMem_empty _),
    off_empty, sum_singleton]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  let z := Function.update (Function.update x (r 3) b) (r 2) a
  have ez : z (r 0) = 0 ∧ z (r 1) = 1 ∧ z (r 2) = a ∧ z (r 3) = b := by
    simp [z, x, Function.update_of_ne, hat.symm, hbt.symm, hay.symm, hby.symm,
      hab.symm, binaryState_roles hr]
  have em (S : Finset (Fin n)) (t y u v : Fin 2)
      (e : ∀ i ∈ S, z i = binaryState r t y u v i) :
      marg f S z = binaryMarg f r S t y u v := by rw [binaryMarg_eq_marg, marg_congr f S e]
  have eATB := em {r 2, r 0, r 3} 0 1 a b (by
    simp [ez, binaryState_roles hr])
  have eTB := em {r 0, r 3} 0 1 0 b (by simp [ez, binaryState_roles hr])
  have eB := em {r 3} 0 1 0 b (by simp [ez, binaryState_roles hr])
  have eAY := em {r 1, r 2} 0 1 a 0 (by simp [ez, binaryState_roles hr])
  have eA := em {r 2} 0 1 a 0 (by simp [ez, binaryState_roles hr])
  change g z = _
  unfold g cond
  simp only [singleton_union, union_empty, eATB, eTB, eB, eAY, eA,
    marg_empty, hn, div_one, insert_empty]

private theorem binary_marg_split {n : ℕ} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (f : (Fin n → Fin 2) → ℝ) (S : Finset (Fin n))
    (a y b : Fin 2) (ha : r 2 ∉ S) :
    binaryMarg f r (insert (r 2) S) 0 y 0 b +
      binaryMarg f r (insert (r 2) S) 0 y 1 b =
    binaryMarg f r S 0 y a b := by
  let z := binaryState r 0 y a b
  have e (u : Fin 2) : Function.update z (r 2) u = binaryState r 0 y u b := by
    funext i
    by_cases h : i = r 2
    · subst i
      simp [binaryState_roles hr]
    · simp [z, Function.update_of_ne, h, binaryState]
  simpa only [e, Fin.sum_univ_two, binaryMarg_eq_marg] using sum_marg_insert f ha z

private theorem valid_binary_scores {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1))
    (ht : r 0 ∉ ancestors G {r 1}) (M : Model G (fun _ => Fin 2)) :
    ayScore M.joint r * atScore M.joint r = 0 := by
  classical
  obtain ⟨hat, hay, hab, hbt, hby, hty⟩ := boundNodes hr
  let f := M.joint
  let x := binaryState r 0 1 0 0
  let A (a : Fin 2) := binaryMarg f r {r 2} 0 1 a 0
  let B (b : Fin 2) := binaryMarg f r {r 3} 0 1 0 b
  let AY (a : Fin 2) := binaryMarg f r {r 1, r 2} 0 1 a 0
  let TB (b : Fin 2) := binaryMarg f r {r 0, r 3} 0 1 0 b
  let ATB (a b : Fin 2) := binaryMarg f r {r 2, r 0, r 3} 0 1 a b
  let Y := marg f {r 1} x
  have hp (w : Fin n → Fin 2) : 0 < f w := prod_pos (fun i _ => M.pos i w (w i))
  have hm (S : Finset (Fin n)) (t y a b : Fin 2) :
      0 < binaryMarg f r S t y a b := by
    rw [binaryMarg_eq_marg]
    exact marg_pos (fun w => (hp w).le) S (hp _)
  have hTB (b : Fin 2) : 0 < TB b := hm _ _ _ _ _
  have hA (a : Fin 2) : 0 < A a := hm _ _ _ _ _
  have hn : ∑ w, f w = 1 := by rw [show f = M.doJoint ∅ x from (M.doJoint_empty x).symm, M.sum_doJoint hG]
  have eA : A 0 + A 1 = 1 := by
    have H := binary_marg_split hr f ∅ 0 1 0 (notMem_empty _)
    simpa only [A, insert_empty, binaryMarg_eq_marg, marg_empty, hn] using H
  have eB : B 0 + B 1 = 1 := by
    have H := sum_marg_insert f (S := ∅) (notMem_empty (r 3)) x
    have e (v : Fin 2) : Function.update x (r 3) v = binaryState r 0 1 0 v := by
      funext i
      by_cases h : i = r 3
      · subst i; simp [binaryState_roles hr]
      · simp [x, Function.update_of_ne, h, binaryState]
    simpa only [B, Fin.sum_univ_two, insert_empty, e, binaryMarg_eq_marg, marg_empty, hn] using H
  have eY : AY 0 + AY 1 = Y := by
    have H := binary_marg_split hr f {r 1} 0 1 0 (by simpa using hay)
    rw [pair_comm (r 2) (r 1)] at H
    simpa only [AY, Y, x, binaryMarg_eq_marg] using H
  have et (b : Fin 2) : ATB 0 b + ATB 1 b = TB b := by
    exact binary_marg_split hr f {r 0, r 3} 0 1 b (by simp [hat, hab])
  let u := AY 1 / A 1 - AY 0 / A 0
  let w := ATB 1 0 / TB 0 * B 0 + ATB 1 1 / TB 1 * B 1
  have ef : (F.map r).eval f x = AY 0 / A 0 + u * w := by
    rw [binary_formula_eval hr f hn]
    change (∑ b : Fin 2, ∑ a : Fin 2, ATB a b / TB b * (B b * (AY a / A a))) = _
    simp only [Fin.sum_univ_two]
    have hrow (b : Fin 2) : ATB 0 b / TB b = 1 - ATB 1 b / TB b := by
      apply (eq_sub_iff_add_eq).mpr
      rw [← add_div, et, div_self (hTB _).ne']
    rw [hrow, hrow]
    dsimp only [u, w]
    linear_combination (AY 0 / A 0) * eB
  have ey : Y = AY 0 / A 0 + u * A 1 := by
    have h0 : AY 0 / A 0 * A 0 = AY 0 := div_mul_cancel₀ _ (hA _).ne'
    have h1 : AY 1 / A 1 * A 1 = AY 1 := div_mul_cancel₀ _ (hA _).ne'
    dsimp only [u]
    linear_combination -eY - h0 - h1 + (AY 0 / A 0) * eA
  have H := hv (fun _ => 2) M x
  change (F.map r).eval f x = M.effect (r 0) (r 1) x at H
  rw [effect_eq_marg_binary hG M _ _ ht, ef] at H
  change AY 0 / A 0 + u * w = Y at H
  have hzero : u * (w - A 1) = 0 := by rw [ey] at H; linarith [mul_sub u w (A 1)]
  rcases mul_eq_zero.mp hzero with h | h
  · have HAY : AY 1 * A 0 = AY 0 * A 1 :=
      (div_eq_div_iff (hA 1).ne' (hA 0).ne').mp (sub_eq_zero.mp h)
    change (AY 1 * A 0 - AY 0 * A 1) * _ = 0
    rw [HAY, sub_self, zero_mul]
  · have h' := sub_eq_zero.mp h
    have e (b : Fin 2) : ATB 1 b / TB b * TB b = ATB 1 b :=
      div_mul_cancel₀ _ (hTB _).ne'
    have hh : ATB 1 0 * B 0 * TB 1 + ATB 1 1 * B 1 * TB 0 =
        A 1 * TB 0 * TB 1 := by
      dsimp only [w] at h'
      linear_combination TB 0 * TB 1 * h' - B 0 * TB 1 * e 0 - B 1 * TB 0 * e 1
    change _ * (ATB 1 0 * B 0 * TB 1 + ATB 1 1 * B 1 * TB 0 -
      A 1 * TB 0 * TB 1) = 0
    rw [hh, sub_self, mul_zero]

private theorem valid_closed_binary_scores {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (ht : r 0 ∉ ancestors G {r 1})
    (D : ClosedTables G (fun _ => 2)) :
    ayScore (D.obs 0) r * atScore (D.obs 0) r = 0 := by
  have hm (S : Finset (Fin n)) (t y a b : Fin 2) :
      ContinuousAt (fun e => binaryMarg (D.obs e) r S t y a b) 0 := by
    simp only [binaryMarg_eq_marg]
    exact continuous_marg_at D.obs D.cont_obs _ _
  have f := ((hm {r 1, r 2} 0 1 1 0).mul (hm {r 2} 0 1 0 0)).sub
    ((hm {r 1, r 2} 0 1 0 0).mul (hm {r 2} 0 1 1 0))
  have g := (((hm {r 2, r 0, r 3} 0 1 1 0).mul (hm {r 3} 0 1 0 0)).mul
    (hm {r 0, r 3} 0 1 0 1)).add (((hm {r 2, r 0, r 3} 0 1 1 1).mul
      (hm {r 3} 0 1 0 1)).mul (hm {r 0, r 3} 0 1 0 0))
  have g' := g.sub (((hm {r 2} 0 1 1 0).mul (hm {r 0, r 3} 0 1 0 0)).mul
    (hm {r 0, r 3} 0 1 0 1))
  apply eq_at_zero_of_pos (f := fun e => ayScore (D.obs e) r * atScore (D.obs e) r)
    (g := fun _ => 0) (f.mul g') continuousAt_const
  intro e he he'
  exact valid_binary_scores hG hr hv ht (D.model e he he')

private noncomputable def ClosedTables.interpolateBinary {n : ℕ} {G : Graph (Fin n)}
    (D E : ClosedTables G (fun _ => 2)) (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) :
    ClosedTables G (fun _ => 2) where
  cpt i z v := (1 - e) * D.cpt i z v + e * E.cpt i z v
  local_ i z w h := by rw [D.local_ i z w h, E.local_ i z w h]
  nonneg i z v := add_nonneg (mul_nonneg (sub_nonneg.mpr he') (D.nonneg i z v))
    (mul_nonneg he (E.nonneg i z v))
  norm i z := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, D.norm, E.norm]; ring
  card_pos _ := by decide

private theorem binary_score_witnesses_incompatible {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {r : Fin 4 → Fin n} (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (ht : r 0 ∉ ancestors G {r 1})
    (D E : ClosedTables G (fun _ => 2))
    (hD : ayScore (D.obs 0) r ≠ 0) (hE : atScore (E.obs 0) r ≠ 0) : False := by
  classical
  let P (z : Fin n → Fin 2) : Polynomial ℝ :=
    ∏ i, ((1 - Polynomial.X) * Polynomial.C (D.cpt i z (z i)) +
      Polynomial.X * Polynomial.C (E.cpt i z (z i)))
  let Q := ayScore P r * atScore P r
  have evalMarg (e : ℝ) (S : Finset (Fin n)) (t y a b : Fin 2) :
      (binaryMarg P r S t y a b).eval e =
        binaryMarg (fun z => (P z).eval e) r S t y a b := by
    simp only [binaryMarg]
    exact map_sum (Polynomial.evalRingHom e) _ _
  have evalAY (e : ℝ) :
      (ayScore P r).eval e = ayScore (fun z => (P z).eval e) r := by
    simp only [ayScore, Polynomial.eval_sub, Polynomial.eval_mul, evalMarg]
  have evalAT (e : ℝ) :
      (atScore P r).eval e = atScore (fun z => (P z).eval e) r := by
    simp only [atScore, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, evalMarg]
  have evalP (e : ℝ) (he : 0 ≤ e) (he' : e ≤ 1) :
      (fun z => (P z).eval e) = (D.interpolateBinary E e he he').obs 0 := by
    funext z
    change (Polynomial.evalRingHom e) (P z) = _
    simp only [P, map_prod, map_add, map_mul, map_sub, map_one, Polynomial.coe_evalRingHom,
      Polynomial.eval_X, Polynomial.eval_C, ClosedTables.obs, ClosedTables.mix_zero,
      ClosedTables.interpolateBinary]
  have evalQ (e : ℝ) (he : 0 < e) (he' : e < 1) : Q.eval e = 0 := by
    simp only [Q, Polynomial.eval_mul, evalAY, evalAT]
    rw [evalP e he.le he'.le]
    exact valid_closed_binary_scores hG hr hv ht _
  have hQ : Q = 0 := by
    by_contra hh
    have hi : (Set.Ioo (0 : ℝ) 1).Infinite := Set.Ioo_infinite (by norm_num)
    apply hi ((Q.roots.toFinset.finite_toSet).subset ?_)
    intro e he
    exact Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr ⟨hh, evalQ e he.1 he.2⟩)
  rcases mul_eq_zero.mp hQ with h | h
  · apply hD
    have H := congrArg (Polynomial.eval 0) h
    rw [evalAY] at H
    have e : (fun z => (P z).eval 0) = D.obs 0 := by
      rw [evalP 0 le_rfl zero_le_one]
      funext z
      simp [ClosedTables.obs, ClosedTables.mix_zero, ClosedTables.interpolateBinary]
    simpa only [e, Polynomial.eval_zero] using H
  · apply hE
    have H := congrArg (Polynomial.eval 1) h
    rw [evalAT] at H
    have e : (fun z => (P z).eval 1) = E.obs 0 := by
      rw [evalP 1 zero_le_one le_rfl]
      funext z
      simp [ClosedTables.obs, ClosedTables.mix_zero, ClosedTables.interpolateBinary]
    simpa only [e, Polynomial.eval_zero] using H

private noncomputable def binaryTables {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (pred : Fin n → (Fin n → Fin 2) → Fin 2)
    (hp : ∀ i x y, (∀ j ∈ G i, x j = y j) → pred i x = pred i y) :
    ClosedTables G (fun _ => 2) where
  cpt i z v := if i ∈ S then 1 / 2 else if v = pred i z then 1 else 0
  local_ i x y h := by rw [hp i x y h]
  nonneg i z v := by split_ifs <;> norm_num
  norm i z := by
    by_cases h : i ∈ S <;>
      simp [h, sum_ite_eq', sum_const, card_univ, Fintype.card_fin]
  card_pos _ := by decide

private theorem binaryTables_obs {n : ℕ} {G : Graph (Fin n)}
    {S : Finset (Fin n)} {pred : Fin n → (Fin n → Fin 2) → Fin 2}
    {hp : ∀ i x y, (∀ j ∈ G i, x j = y j) → pred i x = pred i y}
    (w : Fin n → Fin 2) (hw : ∀ i ∉ S, w i = pred i w) :
    (binaryTables G S pred hp).obs 0 w = (1 / 2 : ℝ) ^ S.card := by
  simp only [ClosedTables.obs, ClosedTables.mix_zero, binaryTables]
  rw [← prod_const (s := S)]
  calc
    _ = ∏ i ∈ S, if i ∈ S then (1 / 2 : ℝ) else if w i = pred i w then 1 else 0 := by
      symm
      apply prod_subset (subset_univ S)
      intro i _ hi
      simp [hi, hw i hi]
    _ = _ := prod_congr rfl (fun _ hi => ite_eq_left hi)

private theorem uniform_binary_marg {n : ℕ} {Ω : Type*} [Fintype Ω]
    {G : Graph (Fin n)} (hG : Acyclic G)
    (D : ClosedTables G (fun _ => 2)) (w : Ω → Fin n → Fin 2)
    (hw : Function.Injective w) (p : ℝ)
    (hp : (Fintype.card Ω : ℝ) * p = 1) (hm : ∀ q, D.obs 0 (w q) = p)
    (r : Fin 4 → Fin n) (S : Finset (Fin n)) (t y a b : Fin 2) :
    binaryMarg (D.obs 0) r S t y a b =
      ∑ q : Ω, if ∀ i ∈ S, w q i = binaryState r t y a b i then p else 0 := by
  classical
  let U := univ.image w
  have hnon (z : Fin n → Fin 2) : 0 ≤ D.obs 0 z := by
    simp only [ClosedTables.obs, ClosedTables.mix_zero]
    exact prod_nonneg (fun i _ => D.nonneg i z (z i))
  have hu : ∑ z ∈ U, D.obs 0 z = 1 := by
    rw [sum_image (fun _ _ _ _ e => hw e)]
    simpa only [hm, sum_const, card_univ, nsmul_eq_mul] using hp
  have hout (z : Fin n → Fin 2) (hz : z ∉ U) : D.obs 0 z = 0 := by
    have H := sum_le_sum_of_subset_of_nonneg (subset_univ (insert z U)) (fun i _ _ => hnon i)
    rw [sum_insert hz, hu, D.norm_obs hG z] at H
    linarith [hnon z]
  let g (z : Fin n → Fin 2) :=
    if ∀ i ∈ S, z i = binaryState r t y a b i then D.obs 0 z else 0
  unfold binaryMarg
  rw [sum_filter]
  change ∑ z, g z = _
  rw [← sum_subset (subset_univ U) (fun z _ hz => by simp [g, hout z hz]),
    sum_image (fun _ _ _ _ e => hw e)]
  exact sum_congr rfl (fun q _ => by simp [g, hm])

private theorem binary_parent {n : ℕ} {G : Graph (Fin n)} {u i : Fin n}
    (h : Reach G u i) (hi : i ≠ u) : ∃ j ∈ G i, Reach G u j := by
  rcases h.cases_tail with e | ⟨j, hj, edge⟩
  · exact (hi e).elim
  · exact ⟨j, edge, hj⟩

private theorem ay_score_witness {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    {r : Fin 4 → Fin n} (hr : Function.Injective r) (u : Fin n)
    (huA : Reach G u (r 2)) (huY : Reach G u (r 1)) :
    ∃ D : ClosedTables G (fun _ => 2), ayScore (D.obs 0) r ≠ 0 := by
  classical
  let w (p : Fin 2) (i : Fin n) := if Reach G u i then p else 0
  let pred (i : Fin n) (z : Fin n → Fin 2) :=
    if h : Reach G u i ∧ i ≠ u then z (binary_parent h.1 h.2).choose else 0
  have hp (i : Fin n) (z z' : Fin n → Fin 2) (e : ∀ j ∈ G i, z j = z' j) :
      pred i z = pred i z' := by
    unfold pred
    split_ifs with h
    · exact e _ (binary_parent h.1 h.2).choose_spec.1
    · rfl
  let D := binaryTables G {u} pred hp
  have hc (p : Fin 2) (i : Fin n) (hi : i ∉ ({u} : Finset (Fin n))) :
      w p i = pred i (w p) := by
    have hi' : i ≠ u := fun e => hi (mem_singleton.mpr e)
    unfold pred
    split_ifs with hh
    · simp only [w, ite_eq_left hh.1, ite_eq_left (binary_parent hh.1 hh.2).choose_spec.2]
    · simp [w, show ¬ Reach G u i from fun h => hh ⟨h, hi'⟩]
  have hobs (p : Fin 2) : D.obs 0 (w p) = 1 / 2 := by
    simpa only [D, card_singleton, pow_one] using binaryTables_obs (w p) (hc p)
  have hw : Function.Injective w := by
    intro p q e
    simpa [w, show Reach G u u from .refl] using congrFun e u
  refine ⟨D, ?_⟩
  simp only [ayScore, uniform_binary_marg hG D w hw (1 / 2) (by norm_num) hobs,
    mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, binaryState_roles hr,
    w, ite_eq_left huA, ite_eq_left huY, Fin.sum_univ_two]
  norm_num

private theorem at_score_trek_witness {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    {r : Fin 4 → Fin n} (hr : Function.Injective r) (u : Fin n)
    (huA : Reach (under G {r 3}) u (r 2)) (huT : Reach (under G {r 3}) u (r 0)) :
    ∃ D : ClosedTables G (fun _ => 2), atScore (D.obs 0) r ≠ 0 := by
  classical
  obtain ⟨_, _, hab, hbt, _, _⟩ := boundNodes hr
  let H := under G {r 3}
  have hsink (i : Fin n) : r 3 ∉ H i := fun e => (mem_sdiff.mp e).2 (mem_singleton_self _)
  have hub : u ≠ r 3 := fun e => hab.symm (reach_from_sink hsink (e ▸ huA))
  let R (i : Fin n) := i ≠ r 3 ∧ Reach H u i
  let w (p : Fin 2 × Fin 2) (i : Fin n) := if i = r 3 then p.2 else if R i then p.1 else 0
  have par (i : Fin n) (h : R i ∧ i ≠ u) :
      ∃ j ∈ G i, R j := by
    obtain ⟨j, hj, hreach⟩ := binary_parent h.1.2 h.2
    exact ⟨j, (mem_sdiff.mp hj).1, fun e => hsink i (e ▸ hj), hreach⟩
  let pred (i : Fin n) (z : Fin n → Fin 2) :=
    if h : R i ∧ i ≠ u then z (par i h).choose else 0
  have hp (i : Fin n) (z z' : Fin n → Fin 2) (e : ∀ j ∈ G i, z j = z' j) :
      pred i z = pred i z' := by
    unfold pred
    split_ifs with h
    · exact e _ (par i h).choose_spec.1
    · rfl
  let D := binaryTables G {u, r 3} pred hp
  have hc (p : Fin 2 × Fin 2) (i : Fin n) (hi : i ∉ ({u, r 3} : Finset (Fin n))) :
      w p i = pred i (w p) := by
    have hi' : i ≠ u ∧ i ≠ r 3 := by simpa using hi
    unfold pred
    split_ifs with hh
    · have hj := (par i hh).choose_spec.2
      simp [w, hi'.2, hh.1, hj, hj.1]
    · simp [w, hi'.2, show ¬ R i from fun h => hh ⟨h, hi'.1⟩]
  have hobs (p : Fin 2 × Fin 2) : D.obs 0 (w p) = 1 / 4 := by
    rw [show D.obs 0 (w p) = (1 / 2 : ℝ) ^ ({u, r 3} : Finset (Fin n)).card
      from binaryTables_obs (w p) (hc p),
      card_insert_of_notMem (show u ∉ ({r 3} : Finset (Fin n)) by simpa using hub), card_singleton]
    norm_num
  have hw : Function.Injective w := by
    intro p q e
    exact Prod.ext (by simpa [w, hub, R, show Reach H u u from .refl] using congrFun e u)
      (by simpa [w] using congrFun e (r 3))
  refine ⟨D, ?_⟩
  simp only [atScore, uniform_binary_marg hG D w hw (1 / 4) (by norm_num) hobs,
    mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, binaryState_roles hr,
    w, ite_eq_right hab, ite_eq_right hbt.symm,
    ite_eq_left (show R (r 2) from ⟨hab, huA⟩),
    ite_eq_left (show R (r 0) from ⟨hbt.symm, huT⟩), Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

private theorem at_score_collider_witness {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    {r : Fin 4 → Fin n} (hr : Function.Injective r) (u v : Fin n) (huv : u ≠ v)
    (huA : Reach (under G {r 3}) u (r 2)) (huB : Reach (under G {r 3}) u (r 3))
    (hvT : Reach (under G {r 3}) v (r 0)) (hvB : Reach (under G {r 3}) v (r 3))
    (hAT : ∀ i, ¬ (Reach (under G {r 3}) i (r 2) ∧ Reach (under G {r 3}) i (r 0))) :
    ∃ D : ClosedTables G (fun _ => 2), atScore (D.obs 0) r ≠ 0 := by
  classical
  obtain ⟨_, _, hab, hbt, _, _⟩ := boundNodes hr
  let H := under G {r 3}
  have hs : H.Sub G := under_subgraph G _
  obtain ⟨rank, hRank⟩ := hG
  have hRankH (i j : Fin n) (h : j ∈ H i) : rank j < rank i := hRank i j (hs i h)
  let meet := univ.filter (fun i => Reach H u i ∧ Reach H v i ∧ Reach H i (r 3))
  have hmeet : meet.Nonempty := ⟨r 3, mem_filter.mpr ⟨mem_univ _, huB, hvB, .refl⟩⟩
  obtain ⟨c, hc, hmin⟩ := meet.exists_min_image rank hmeet
  obtain ⟨huc, hvc, hcB⟩ := (mem_filter.mp hc).2
  have hA : ¬ Reach H c (r 2) := fun h => hAT v ⟨hvc.trans h, hvT⟩
  have hT : ¬ Reach H c (r 0) := fun h => hAT u ⟨huA, huc.trans h⟩
  have hcu : c ≠ u := fun e => hA (e.symm ▸ huA)
  have hcv : c ≠ v := fun e => hT (e.symm ▸ hvT)
  let L (i : Fin n) := Reach H u i ∧ i ≠ c ∧ (Reach H i (r 2) ∨ Reach H i c)
  let R (i : Fin n) := Reach H v i ∧ i ≠ c ∧ (Reach H i (r 0) ∨ Reach H i c)
  let M (i : Fin n) := Reach H c i ∧ Reach H i (r 3)
  have left_u : L u := ⟨.refl, hcu.symm, Or.inl huA⟩
  have right_v : R v := ⟨.refl, hcv.symm, Or.inl hvT⟩
  have left_A : L (r 2) := ⟨huA, fun e => hA (by rw [e]; exact .refl), Or.inl .refl⟩
  have right_T : R (r 0) := ⟨hvT, fun e => hT (by rw [e]; exact .refl), Or.inl .refl⟩
  have mid_c : M c := ⟨.refl, hcB⟩
  have mid_B : M (r 3) := ⟨hcB, .refl⟩
  have LR (i : Fin n) (hl : L i) (hr' : R i) : False := by
    rcases hl.2.2 with ha | hh
    · exact hAT v ⟨hr'.1.trans ha, hvT⟩
    · have hi : i ∈ meet := mem_filter.mpr ⟨mem_univ _, hl.1, hr'.1, hh.trans hcB⟩
      exact (not_lt_of_ge (hmin i hi)) (reach_rank_strict hRankH hh hl.2.1)
  have LM (i : Fin n) (hl : L i) (hm : M i) : False := by
    rcases hl.2.2 with ha | hh
    · exact hA (hm.1.trans ha)
    · exact (not_lt_of_ge (reach_rank hRankH hm.1)) (reach_rank_strict hRankH hh hl.2.1)
  have RM (i : Fin n) (hr' : R i) (hm : M i) : False := by
    rcases hr'.2.2 with ht | hh
    · exact hT (hm.1.trans ht)
    · exact (not_lt_of_ge (reach_rank hRankH hm.1)) (reach_rank_strict hRankH hh hr'.2.1)
  have parL (i : Fin n) (hi : (L i ∨ i = c) ∧ i ≠ u) : ∃ j ∈ G i, L j := by
    have p : Reach H u i := hi.1.elim (fun h => h.1) (fun e => e.symm ▸ huc)
    obtain ⟨j, hj, huj⟩ := binary_parent p hi.2
    refine ⟨j, hs i hj, huj, ?_, ?_⟩
    · intro e
      rcases hi.1 with hl | hc'
      · have ce : c ∈ H i := e ▸ hj
        rcases hl.2.2 with q | q
        · exact hA (q.head ce)
        · exact (not_lt_of_ge (reach_rank hRankH q)) (hRankH i c ce)
      · have ce : c ∈ H c := by simpa only [e, hc'] using hj
        exact (lt_irrefl _) (hRankH c c ce)
    · rcases hi.1 with hl | hc'
      · exact hl.2.2.imp (fun p => p.head hj) (fun p => p.head hj)
      · exact Or.inr (.single (hc' ▸ hj))
  have parR (i : Fin n) (hi : (R i ∨ i = c) ∧ i ≠ v) : ∃ j ∈ G i, R j := by
    have p : Reach H v i := hi.1.elim (fun h => h.1) (fun e => e.symm ▸ hvc)
    obtain ⟨j, hj, hvj⟩ := binary_parent p hi.2
    refine ⟨j, hs i hj, hvj, ?_, ?_⟩
    · intro e
      rcases hi.1 with hl | hc'
      · have ce : c ∈ H i := e ▸ hj
        rcases hl.2.2 with q | q
        · exact hT (q.head ce)
        · exact (not_lt_of_ge (reach_rank hRankH q)) (hRankH i c ce)
      · have ce : c ∈ H c := by simpa only [e, hc'] using hj
        exact (lt_irrefl _) (hRankH c c ce)
    · rcases hi.1 with hl | hc'
      · exact hl.2.2.imp (fun p => p.head hj) (fun p => p.head hj)
      · exact Or.inr (.single (hc' ▸ hj))
  have parM (i : Fin n) (hi : M i ∧ i ≠ c) : ∃ j ∈ G i, M j := by
    obtain ⟨j, hj, hcj⟩ := binary_parent hi.1.1 hi.2
    exact ⟨j, hs i hj, hcj, hi.1.2.head hj⟩
  let w (p : Fin 2 × Fin 2) (i : Fin n) :=
    if L i then p.1 else if R i then p.2 else if M i then max p.1 p.2 else 0
  have wl (p : Fin 2 × Fin 2) (i : Fin n) (h : L i) : w p i = p.1 := ite_eq_left h
  have wr (p : Fin 2 × Fin 2) (i : Fin n) (h : R i) : w p i = p.2 := by
    simp [w, h, show ¬ L i from fun l => LR i l h]
  have wm (p : Fin 2 × Fin 2) (i : Fin n) (h : M i) : w p i = max p.1 p.2 := by
    simp [w, h, show ¬ L i from fun l => LM i l h, show ¬ R i from fun q => RM i q h]
  let pred (i : Fin n) (z : Fin n → Fin 2) :=
    if hC : i = c then
      max (z (parL i ⟨Or.inr hC, hC.symm ▸ hcu⟩).choose)
          (z (parR i ⟨Or.inr hC, hC.symm ▸ hcv⟩).choose)
    else if h : L i ∧ i ≠ u then z (parL i ⟨Or.inl h.1, h.2⟩).choose
    else if h : R i ∧ i ≠ v then z (parR i ⟨Or.inl h.1, h.2⟩).choose
    else if h' : M i then z (parM i ⟨h', hC⟩).choose else 0
  have hp (i : Fin n) (z z' : Fin n → Fin 2) (e : ∀ j ∈ G i, z j = z' j) :
      pred i z = pred i z' := by
    unfold pred
    split_ifs with hi hl hr' hm
    · rw [e _ (parL i ⟨Or.inr hi, hi.symm ▸ hcu⟩).choose_spec.1,
        e _ (parR i ⟨Or.inr hi, hi.symm ▸ hcv⟩).choose_spec.1]
    · exact e _ (parL i ⟨Or.inl hl.1, hl.2⟩).choose_spec.1
    · exact e _ (parR i ⟨Or.inl hr'.1, hr'.2⟩).choose_spec.1
    · exact e _ (parM i ⟨hm, hi⟩).choose_spec.1
    · rfl
  let D := binaryTables G {u, v} pred hp
  have consistent (p : Fin 2 × Fin 2) (i : Fin n) (hi : i ∉ ({u,v} : Finset (Fin n))) :
      w p i = pred i (w p) := by
    have hi' : i ≠ u ∧ i ≠ v := by simpa using hi
    unfold pred
    split_ifs with hiC hl hr' hm
    · rw [wm _ _ (hiC.symm ▸ mid_c),
        wl _ _ (parL i ⟨Or.inr hiC, hiC.symm ▸ hcu⟩).choose_spec.2,
        wr _ _ (parR i ⟨Or.inr hiC, hiC.symm ▸ hcv⟩).choose_spec.2]
    · rw [wl _ i hl.1, wl _ _ (parL i ⟨Or.inl hl.1, hl.2⟩).choose_spec.2]
    · rw [wr _ i hr'.1, wr _ _ (parR i ⟨Or.inl hr'.1, hr'.2⟩).choose_spec.2]
    · rw [wm _ i hm, wm _ _ (parM i ⟨hm, hiC⟩).choose_spec.2]
    · simp [w, show ¬ L i from fun h => hl ⟨h, hi'.1⟩,
        show ¬ R i from fun h => hr' ⟨h, hi'.2⟩, hm]
  have hobs (p : Fin 2 × Fin 2) : D.obs 0 (w p) = 1 / 4 := by
    rw [show D.obs 0 (w p) = (1 / 2 : ℝ) ^ ({u, v} : Finset (Fin n)).card
      from binaryTables_obs (w p) (consistent p),
      card_insert_of_notMem (show u ∉ ({v} : Finset (Fin n)) by simpa using huv), card_singleton]
    norm_num
  have hw : Function.Injective w := by
    intro p q e
    exact Prod.ext ((wl p u left_u).symm.trans ((congrFun e u).trans (wl q u left_u)))
      ((wr p v right_v).symm.trans ((congrFun e v).trans (wr q v right_v)))
  refine ⟨D, ?_⟩
  simp only [atScore, uniform_binary_marg ⟨rank, hRank⟩ D w hw (1 / 4) (by norm_num) hobs,
    mem_insert, mem_singleton, forall_eq_or_imp, forall_eq, binaryState_roles hr,
    wl _ _ left_A, wr _ _ right_T, wm _ _ mid_B, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num [max_def]

private theorem noncausal_necessary {n : ℕ} (G : Graph (Fin n)) (hG : Acyclic G)
    (r : Fin 4 → Fin n) (hr : Function.Injective r)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) (ht : r 0 ∉ ancestors G {r 1}) :
    DSep G {r 2} {r 1} ∅ ∨ DSep G {r 2} {r 0} {r 3} := by
  classical
  by_contra h
  have hAY : ¬ DSep G {r 2} {r 1} ∅ := fun h' => h (Or.inl h')
  have hAT : ¬ DSep G {r 2} {r 0} {r 3} := fun h' => h (Or.inr h')
  obtain ⟨⟨s, hsA, hsY⟩, paths⟩ := noncausal_failure_sources G r hr hAY hAT
  obtain ⟨D, hD⟩ := ay_score_witness G hG hr s hsA hsY
  have hE : ∃ E : ClosedTables G (fun _ => 2), atScore (E.obs 0) r ≠ 0 := by
    by_cases ht' : ∃ u, Reach (under G {r 3}) u (r 2) ∧ Reach (under G {r 3}) u (r 0)
    · obtain ⟨u, huA, huT⟩ := ht'
      exact at_score_trek_witness G hG hr u huA huT
    · rcases paths with ht'' | ⟨u, v, huv, huA, huB, hvT, hvB⟩
      · exact (ht' ht'').elim
      · exact at_score_collider_witness G hG hr u v huv huA huB hvT hvB (fun i hi => ht' ⟨i, hi⟩)
  obtain ⟨E, hE⟩ := hE
  exact binary_score_witnesses_incompatible hG hr hv ht D E hD hE

theorem necessary : Necessary F C := by
  intro n G hG r hr hv
  by_cases ht : r 0 ∈ ancestors G {r 1}
  · exact causal_necessary G hG r hr hv ht
  · have h := noncausal_necessary G hG r hr hv ht
    simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil,
      LawfulSingleton.insert_empty_eq, bar_empty, under_empty]
    exact h.elim (fun h => Or.inl ⟨ht, h⟩) (fun h => Or.inr (Or.inl ⟨ht, h⟩))

end IdTheory.Discovered.Shape06

example : IdTheory.Necessary IdTheory.Discovered.Shape06.F IdTheory.Discovered.Shape06.C :=
  IdTheory.Discovered.Shape06.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape06.F IdTheory.Discovered.Shape06.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape06.necessary

#print axioms IdTheory.Discovered.Shape06.necessary
