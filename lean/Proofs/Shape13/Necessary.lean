import IdTheory
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Conv
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Ring.Real

namespace IdTheory.Discovered.Shape13

open IdTheory Finset

/-- The shape: sum_{a, b} P(a) P(b) P(y | a, b, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, ∅), (3, ∅), (1, {0, 2, 3})] }

/-- The criterion: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))
private abbrev Bit := Fin 2

/-- A small DAG with four observed roles and an independent hidden root
for each listed fork. -/
private structure Pattern where
  arcs : List (Fin 4 × Fin 4)
  forks : List (Fin 4 × Fin 4)

private abbrev Slot (p : Pattern) := Fin (4 + p.forks.length)

private def smallR (p : Pattern) : Fin 4 → Slot p := Fin.castLE (by omega)
private def smallH (p : Pattern) (i : Fin p.forks.length) : Slot p :=
  ⟨4 + i.val, by omega⟩

private def pGraph (p : Pattern) : Graph (Slot p) := fun w =>
  univ.filter fun v => ∃ j : Fin 4, w = smallR p j ∧
    ((∃ i : Fin 4, v = smallR p i ∧ (i,j) ∈ p.arcs) ∨
      (∃ i : Fin p.forks.length, v = smallH p i ∧
        (j = p.forks[i].1 ∨ j = p.forks[i].2)))

private def obsTerm (p : Pattern) : Term (Slot p) :=
  F.map (smallR p)

private def counterProb {m : ℕ} (G : Graph (Fin m)) (i : Fin m) (x : Fin m → Bit) : ℚ :=
  (1 + ∏ j ∈ G i, (1 + 2 * (x j : ℕ)) : ℕ) / (4 + 4 * 3^(G i).card : ℕ)

private def counterModel {m : ℕ} (G : Graph (Fin m)) : RatModel G (fun _ => Bit) where
  cpt i x b := if b = 1 then counterProb G i x else 1 - counterProb G i x
  local_ i x x' h := by
    have he : counterProb G i x = counterProb G i x' := by
      unfold counterProb
      congr 1
      apply congrArg (fun m : ℕ => ((1 + m : ℕ) : ℚ))
      exact prod_congr rfl fun j hj => by rw [h j hj]
    simp only [he]
  pos i x b := by
    have hnum : (∏ j ∈ G i, (1 + 2 * (x j : ℕ))) ≤ ∏ _j ∈ G i, 3 := by
      exact prod_le_prod' fun j _ => by have := (x j).isLt; omega
    simp only [prod_const] at hnum
    have hlt : (1 + ∏ j ∈ G i, (1 + 2 * (x j : ℕ))) < 4 + 4 * 3^(G i).card := by omega
    have hden : 0 < 4 + 4 * 3^(G i).card := by omega
    have hpos : 0 < counterProb G i x := by
      unfold counterProb
      apply div_pos <;> exact_mod_cast (by omega : _)
    have hsmall : counterProb G i x < 1 := by
      unfold counterProb
      rw [div_lt_one (by exact_mod_cast hden)]
      exact_mod_cast hlt
    split_ifs
    · exact hpos
    · linarith
  norm i x := by simp [Fin.sum_univ_succ]

private def witnessX {m : ℕ} : Fin m → Bit := fun _ => 1

private def falsifies (p : Pattern) : Prop :=
  let M := counterModel (pGraph p)
  (obsTerm p).eval M.joint witnessX ≠ marg (M.doJoint {0} witnessX) {1} witnessX

private def patterns : List Pattern :=
  [⟨[(1,0)], []⟩,
   ⟨[], [(0,1)]⟩,
   ⟨[(0,1),(1,2)], []⟩,
   ⟨[(0,2),(1,2)], []⟩,
   ⟨[(1,2),(1,3)], []⟩,
   ⟨[(0,2),(2,1)], []⟩,
   ⟨[(1,3),(2,1)], []⟩,
   ⟨[(1,3),(2,3)], []⟩,
   ⟨[(1,2)], [(0,2)]⟩,
   ⟨[(0,2)], [(1,2)]⟩,
   ⟨[(1,3)], [(1,2)]⟩,
   ⟨[(3,2)], [(1,2)]⟩,
   ⟨[], [(0,2),(1,2)]⟩,
   ⟨[(1,2)], [(2,3)]⟩,
   ⟨[], [(1,2),(2,3)]⟩,
   ⟨[(0,2),(2,3),(3,1)], []⟩,
   ⟨[(2,1),(2,3),(3,1)], []⟩,
   ⟨[(2,3),(3,1)], [(1,2)]⟩,
   ⟨[(2,1),(3,1)], [(2,3)]⟩]

private def swapRole (i : Fin 4) : Fin 4 := if i = 2 then 3 else if i = 3 then 2 else i

private def swapPattern (p : Pattern) : Pattern :=
  ⟨p.arcs.map (fun (v,w) => (swapRole v, swapRole w)),
    p.forks.map (fun (v,w) => (swapRole v, swapRole w))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem patterns_falsify (p : Pattern) (hp : p ∈ patterns) :
    falsifies p ∧ falsifies (swapPattern p) := by
  simp only [patterns, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst p <;> constructor <;> unfold falsifies <;> dsimp only <;> decide +kernel


open Filter
open scoped Topology
noncomputable section

private theorem validAll_values {n : ℕ} {G : Graph (Fin n)} {F' : Term (Fin n)}
    {t y : Fin n} (hv : ValidAll G F' t y) (V : Fin n → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] : Valid G V F' t y := by
  let W := fun i => Fin (Fintype.card (V i))
  let e : ∀ i, V i ≃ W i := fun i => Fintype.equivFin (V i)
  let E : (∀ i, V i) ≃ (∀ i, W i) := Equiv.piCongrRight e
  intro M x
  let N : Model G W :=
    { cpt := fun i w v => M.cpt i (E.symm w) ((e i).symm v)
      local_ := fun i w w' h => by
        change (fun v => M.cpt i (E.symm w) ((e i).symm v)) = _
        rw [M.local_ i (E.symm w) (E.symm w') (by
          intro j hj
          change (e j).symm (w j) = (e j).symm (w' j)
          rw [h j hj])]
      pos := fun i w v => M.pos i _ _
      norm := fun i w => (Fintype.sum_equiv (e i).symm _ _ (fun _ => rfl)).trans (M.norm i _) }
  have hE (S : Finset (Fin n)) (z : ∀ i, V i) :
      (∀ i ∈ S, z i = x i) ↔ (∀ i ∈ S, E z i = E x i) := by
    simp [E, Equiv.piCongrRight_apply]
  have hE' (S : Finset (Fin n)) (z : ∀ i, V i) :
      (∀ i ∉ S, z i = x i) ↔ (∀ i ∉ S, E z i = E x i) := by
    simp [E, Equiv.piCongrRight_apply]
  have j (z : ∀ i, V i) : N.joint (E z) = M.joint z := by
    simp [Model.joint, N, E, Equiv.piCongrRight_apply]
  have jd (z : ∀ i, V i) : N.doJoint {t} (E x) (E z) = M.doJoint {t} x z := by
    simp only [Model.doJoint, ← hE]
    simp [N, E, Equiv.piCongrRight_apply]
  have hm (f : (∀ i, V i) → ℝ) (g : (∀ i, W i) → ℝ) (hg : ∀ z, g (E z) = f z)
      (S : Finset (Fin n)) (z : ∀ i, V i) : marg f S z = marg g S (E z) := by
    simp only [marg, sum_filter]
    apply Fintype.sum_equiv E
    intro a
    have e' : (∀ i ∈ S, a i = z i) ↔ (∀ i ∈ S, E a i = E z i) := by
      simp [E, Equiv.piCongrRight_apply]
    by_cases h : ∀ i ∈ S, a i = z i
    · rw [ite_eq_left h, ite_eq_left (e'.mp h), hg]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (e'.mpr h'))]
  have he := hv (fun i => Fintype.card (V i)) N (E x)
  rw [Model.effect, ← hm _ _ jd] at he
  rw [Model.effect, ← he]
  simp only [Term.eval, sum_filter]
  apply Fintype.sum_equiv E
  intro z
  by_cases h : ∀ i ∉ F'.summed, z i = x i
  · rw [ite_eq_left h, ite_eq_left ((hE' _ _).mp h)]
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [cond, hm _ _ j]
  · rw [ite_eq_right h, ite_eq_right (fun he => h ((hE' _ _).mpr he))]

private def wtJoint {ι : Type*} [Fintype ι] {V : ι → Type*} (K : ∀ i, (∀ j, V j) → V i → ℝ)
    (x : ∀ i, V i) : ℝ := ∏ i, K i x (x i)

private def wtDo {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, DecidableEq (V i)] (K : ∀ i, (∀ j, V j) → V i → ℝ)
    (t : ι) (x z : ∀ i, V i) : ℝ :=
  if z t = x t then ∏ i ∈ univ.erase t, K i z (z i) else 0

/-- A weakly nonnegative kernel inherits the identity at assignments where all
its observational denominators are nonzero. Mix each table with the uniform law
and take the right-hand limit at zero. -/
private theorem valid_nonneg {n : ℕ} {G : Graph (Fin n)} {F' : Term (Fin n)}
    {t y : Fin n} (hv : ValidAll G F' t y) (V : Fin n → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (K : ∀ i, (∀ j, V j) → V i → ℝ)
    (localK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (nonnegK : ∀ i x v, 0 ≤ K i x v) (normK : ∀ i x, ∑ v, K i x v = 1)
    (x : ∀ i, V i)
    (hd : ∀ z ∈ off F'.summed x, ∀ f ∈ F'.factors, marg (wtJoint K) f.2 z ≠ 0) :
    F'.eval (wtJoint K) x = marg (wtDo K t x) {y} x := by
  let J (δ : ℝ) (i : Fin n) (z : ∀ j, V j) (v : V i) :=
    (1 - δ) * K i z v + δ * (Fintype.card (V i) : ℝ)⁻¹
  have hzero : J 0 = K := by funext i z v; simp [J]
  have H (δ : ℝ) (hδ : δ ∈ Set.Ioo (0 : ℝ) 1) :
      F'.eval (wtJoint (J δ)) x = marg (wtDo (J δ) t x) {y} x := by
    let M : Model G V :=
      { cpt := J δ
        local_ := fun i z z' h => by
          funext v
          simp only [J, localK i z z' h]
        pos := fun i z v =>
          add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hδ.2]) (nonnegK i z v))
            (mul_pos hδ.1 (inv_pos.mpr (by
              let : Nonempty (V i) := ⟨x i⟩
              exact_mod_cast Fintype.card_pos)))
        norm := fun i z => by
          let : Nonempty (V i) := ⟨x i⟩
          have hc : (Fintype.card (V i) : ℝ) ≠ 0 := by
            exact_mod_cast Fintype.card_ne_zero
          simp only [J, sum_add_distrib, ← mul_sum, normK i z, mul_one,
            sum_const, card_univ, nsmul_eq_mul]
          rw [mul_inv_cancel₀ hc,
            mul_one]
          ring }
    have h := validAll_values hv V M x
    rw [Model.effect] at h
    have hj : wtJoint (J δ) = M.joint := rfl
    have hjd : wtDo (J δ) t x = M.doJoint {t} x := by
      funext z
      simp [wtDo, Model.doJoint, sdiff_singleton_eq_erase, M]
    rwa [hj, hjd]
  have hJ (i : Fin n) (z : ∀ i, V i) (v : V i) :
      Continuous (fun δ : ℝ => J δ i z v) := by unfold J; fun_prop
  have hW (z : ∀ i, V i) : Continuous (fun δ : ℝ => wtJoint (J δ) z) := by
    unfold wtJoint
    exact continuous_finsetProd _ fun i _ => hJ i z (z i)
  have hM (S : Finset (Fin n)) (z : ∀ i, V i) :
      Continuous (fun δ : ℝ => marg (wtJoint (J δ)) S z) := by
    unfold marg
    exact continuous_finsetSum _ fun w _ => hW w
  have hL : ContinuousAt (fun δ : ℝ => F'.eval (wtJoint (J δ)) x) 0 := by
    unfold Term.eval
    refine tendsto_finsetSum _ ?_
    intro z hz
    have hden := hd z hz
    generalize F'.factors = fs at hden ⊢
    induction fs with
    | nil => exact continuousAt_const
    | cons f fs ih =>
      simp only [List.map_cons, List.prod_cons]
      apply ContinuousAt.mul
      · exact (hM ({f.1} ∪ f.2) z).continuousAt.div (hM f.2 z).continuousAt
          (by
            change marg (wtJoint (J 0)) f.2 z ≠ 0
            rw [hzero]
            exact hden f List.mem_cons_self)
      · exact ih (fun f hf => hden f (List.mem_cons_of_mem _ hf))
  have hR : Continuous (fun δ : ℝ => marg (wtDo (J δ) t x) {y} x) := by
    unfold marg
    apply continuous_finsetSum
    intro z _
    by_cases hz : z t = x t
    · simpa only [wtDo, ite_eq_left hz] using
        (continuous_finsetProd (univ.erase t) fun i _ => hJ i z (z i))
    · simpa only [wtDo, ite_eq_right hz] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have he : (fun δ : ℝ => F'.eval (wtJoint (J δ)) x)
      =ᶠ[𝓝[>] 0] (fun δ : ℝ => marg (wtDo (J δ) t x) {y} x) := by
    have hpos : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0 := self_mem_nhdsWithin
    have hlt : Set.Iio (1 : ℝ) ∈ 𝓝[>] 0 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [hpos, hlt] with δ hp hl
    exact H δ ⟨hp, hl⟩
  have hlim := tendsto_nhds_unique_of_eventuallyEq
    (hL.tendsto.mono_left nhdsWithin_le_nhds)
    (hR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) he
  simpa only [hzero] using hlim

end


private def Hidden {n : ℕ} (r : Fin 4 → Fin n) (v : Fin n) : Prop :=
  ∀ i, v ≠ r i

/-- A directed path to the first bound role it meets. -/
private inductive First {n : ℕ} (G : Graph (Fin n)) (r : Fin 4 → Fin n) :
    Fin n → Fin 4 → Prop
  | hit (i) : First G r (r i) i
  | step {v w i} : Hidden r v → v ∈ G w → First G r w i → First G r v i

private def Dir {n : ℕ} (G : Graph (Fin n)) (r : Fin 4 → Fin n) (i j : Fin 4) : Prop :=
  ∃ w, r i ∈ G w ∧ First G r w j

private def Fork {n : ℕ} (G : Graph (Fin n)) (r : Fin 4 → Fin n) (i j : Fin 4) : Prop :=
  ∃ v, Hidden r v ∧ First G r v i ∧ First G r v j

private theorem first_at_role {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) {i j : Fin 4} (h : First G r (r i) j) : i = j := by
  generalize hv : r i = v at h
  cases h with
  | hit j => exact hr hv
  | step hd _ _ => exact False.elim (hd _ hv.symm)

private theorem first_mono {n : ℕ} {G K : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hsub : G.Sub K) {v : Fin n} {i : Fin 4}
    (h : First G r v i) : First K r v i := by
  induction h with
  | hit => exact .hit _
  | step hd he _ ih => exact .step hd (hsub _ he) ih

private theorem dir_under {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    {i j : Fin 4} (h : Dir (under G {r 0}) r i j) :
    Dir G r i j ∧ i ≠ 0 := by
  obtain ⟨w, he, hw⟩ := h
  have e := Finset.mem_sdiff.mp he
  exact ⟨⟨w, e.1, first_mono (fun _ _ hz => (Finset.mem_sdiff.mp hz).1) hw⟩,
    fun hi => e.2 (by simp [hi])⟩

private theorem fork_under {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    {i j : Fin 4} (h : Fork (under G {r 0}) r i j) : Fork G r i j := by
  obtain ⟨v, hh, h₁, h₂⟩ := h
  exact ⟨v, hh, first_mono (fun _ _ hz => (Finset.mem_sdiff.mp hz).1) h₁,
    first_mono (fun _ _ hz => (Finset.mem_sdiff.mp hz).1) h₂⟩

private theorem fork_symm {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    {i j : Fin 4} (h : Fork G r i j) : Fork G r j i := by
  obtain ⟨v, hh, hi, hj⟩ := h
  exact ⟨v, hh, hj, hi⟩

private theorem ancestor_first {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    {R : Fin 4 → Prop} (hc : ∀ i j, Dir G r i j → R j → R i)
    {S : Finset (Fin n)} (hS : ∀ v ∈ S, ∃ i, R i ∧ v = r i)
    {v : Fin n} (hv : v ∈ ancestors G S) : ∃ i, R i ∧ First G r v i := by
  classical
  have hstep (v w : Fin n) (he : v ∈ G w)
      (hw : ∃ i, R i ∧ First G r w i) : ∃ i, R i ∧ First G r v i := by
    obtain ⟨i, hi, hwi⟩ := hw
    by_cases hh : Hidden r v
    · exact ⟨i, hi, .step hh he hwi⟩
    · unfold Hidden at hh
      push Not at hh
      obtain ⟨j, rfl⟩ := hh
      exact ⟨j, hc _ _ ⟨w, he, hwi⟩ hi, .hit _⟩
  have hN (m : ℕ) (v : Fin n) (hv : v ∈ (addParents G)^[m] S) :
      ∃ i, R i ∧ First G r v i := by
    induction m generalizing v with
    | zero =>
      obtain ⟨i, hi, rfl⟩ := hS v hv
      exact ⟨i, hi, .hit _⟩
    | succ m ih =>
      simp only [Function.iterate_succ_apply', addParents, mem_union, mem_filter, mem_univ,
        true_and] at hv
      rcases hv with hv | ⟨w, hw, he⟩
      · exact ih v hv
      · exact hstep v w he (ih w hw)
  exact hN _ v hv

private theorem not_ancestor_of_closed {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) {R : Fin 4 → Prop} (hc : ∀ i j, Dir G r i j → R j → R i)
    {i j : Fin 4} (hj : R j) (hi : ¬ R i) : r i ∉ ancestors G {r j} := by
  intro h
  obtain ⟨k, hk, hp⟩ := ancestor_first hc (by
    intro v hv
    exact ⟨j, hj, mem_singleton.mp hv⟩) h
  have e := first_at_role hr hp
  exact hi (e.symm ▸ hk)

/-- An ancestral role coloring extends to the ancestral moral graph.
An unbound node inherits the color of any first ancestral role it can reach.
Two such roles have a common unbound ancestor and therefore agree in color. -/
private theorem dsep_of_colors {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (X Y Z : Finset (Fin 4))
    (R : Fin 4 → Prop) (c : Fin 4 → Bool)
    (hR : ∀ i ∈ X ∪ Y ∪ Z, R i)
    (hX : ∀ i ∈ X, c i = false) (hY : ∀ j ∈ Y, c j = true)
    (hc : ∀ i j, Dir G r i j → R j → R i)
    (hd : ∀ i j, Dir G r i j → i ∉ Z → R j → c i = c j)
    (hb : ∀ i j, Fork G r i j → R i → R j → c i = c j) :
    DSep G (X.image r) (Y.image r) (Z.image r) := by
  classical
  let S := (X.image r) ∪ (Y.image r) ∪ (Z.image r)
  let A := ancestors G S
  have hasFirst (v : Fin n) (hv : v ∈ A) : ∃ i, R i ∧ First G r v i := by
    apply ancestor_first hc _ hv
    intro w hw
    rw [show S = (X ∪ Y ∪ Z).image r by simp [S, image_union]] at hw
    obtain ⟨i, hi, e⟩ := mem_image.mp hw
    exact ⟨i, hR i hi, e.symm⟩
  let color (v : Fin n) := if h : v ∈ A then c (hasFirst v h).choose else false
  have color_of (v : Fin n) (hv : v ∈ A) {i : Fin 4} (hi : R i)
      (hp : First G r v i) : color v = c i := by
    simp only [color, dite_eq_left hv]
    obtain ⟨hk, hw⟩ := (hasFirst v hv).choose_spec
    by_cases hh : Hidden r v
    · exact hb _ _ ⟨v, hh, hw, hp⟩ hk hi
    · unfold Hidden at hh
      push Not at hh
      obtain ⟨j, rfl⟩ := hh
      rw [← first_at_role hr hw, ← first_at_role hr hp]
  have stepColor (v w : Fin n) (hv : v ∈ A) (hw : w ∈ A) (hz : v ∉ Z.image r)
      (he : v ∈ G w) : color v = color w := by
    obtain ⟨i, hi, hp⟩ := hasFirst w hw
    rw [color_of w hw hi hp]
    by_cases hh : Hidden r v
    · exact color_of v hv hi (.step hh he hp)
    · unfold Hidden at hh
      push Not at hh
      obtain ⟨j, rfl⟩ := hh
      have hjz : j ∉ Z := fun hj => hz (mem_image.mpr ⟨_, hj, rfl⟩)
      have hj : Dir G r j i := ⟨w, he, hp⟩
      rw [color_of _ hv (hc _ _ hj hi) (.hit _)]
      exact hd _ _ hj hjz hi
  have color_edge (v w : Fin n) (h : moralAdj G A v w)
      (hv : v ∉ Z.image r) (hw : w ∉ Z.image r) : color v = color w := by
    obtain ⟨hva, hwa, h | h | ⟨k, hk, hvk, hwk⟩⟩ := h
    · exact (stepColor w v hwa hva hw h).symm
    · exact stepColor v w hva hwa hv h
    · exact (stepColor v k hva hk hv hvk).trans (stepColor w k hwa hk hw hwk).symm
  have baseAnc : S ⊆ A := by
    have inc (m : ℕ) : S ⊆ (addParents G)^[m] S := by
      induction m with
      | zero => exact Subset.rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact inc _
  have baseColor (U : Finset (Fin 4)) (b : Bool) (hU : U ⊆ X ∪ Y ∪ Z)
      (hcol : ∀ i ∈ U, c i = b) {v : Fin n} (hv : v ∈ U.image r) : color v = b := by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    apply (color_of _ (baseAnc _) (hR _ (hU hi)) (.hit _)).trans (hcol _ hi)
    rw [show S = (X ∪ Y ∪ Z).image r by simp [S, image_union]]
    exact mem_image_of_mem r (hU hi)
  have visit (U : Finset (Fin 4)) (b : Bool) (hU : U ⊆ X ∪ Y ∪ Z)
      (hcol : ∀ i ∈ U, c i = b) (m : ℕ) (v : Fin n)
      (hv : v ∈ (addNeighbours G A (Z.image r))^[m] (U.image r \ Z.image r)) :
      v ∉ Z.image r ∧ color v = b := by
    induction m generalizing v with
    | zero =>
      exact ⟨(mem_sdiff.mp hv).2, baseColor U b hU hcol (mem_sdiff.mp hv).1⟩
    | succ m ih =>
      simp only [Function.iterate_succ_apply', addNeighbours, mem_union, mem_filter, mem_univ,
        true_and] at hv
      obtain h | ⟨hz, w, hw, he⟩ := hv
      · exact ih v h
      · have hp := ih w hw
        exact ⟨hz, (color_edge w v he hp.1 hz).symm.trans hp.2⟩
  have hXu : X ⊆ X ∪ Y ∪ Z := subset_union_left.trans subset_union_left
  have hYu : Y ⊆ X ∪ Y ∪ Z := subset_union_right.trans subset_union_left
  constructor
  · apply disjoint_left.mpr
    intro v hv hw
    have hYv := baseColor Y true hYu hY (mem_sdiff.mp hw).1
    have hXv := (visit X false hXu hX _ v hv).2
    simp_all
  · apply disjoint_left.mpr
    intro v hv hw
    have he : Y.image r ∪ X.image r ∪ Z.image r = S := by simp [S, union_comm (Y.image r)]
    rw [he] at hv
    have hXv := baseColor X false hXu hX (mem_sdiff.mp hw).1
    have hYv := (visit Y true hYu hY _ v hv).2
    simp_all

noncomputable section

/-- Each source bit can travel from its origin through unbound nodes.
When paths share a vertex, the node has separate coordinates for the source bits. -/
private inductive Relay {n : ℕ} (G : Graph (Fin n)) (r : Fin 4 → Fin n) (o : Fin n) :
    Fin n → Prop
  | origin : Relay G r o o
  | step {v w} : Relay G r o v → v ∈ G w → Hidden r w → Relay G r o w

private theorem relay_to_role {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    {o v w : Fin n} {j : Fin 4}
    (hf : First G r w j) (hl : Relay G r o v) (he : v ∈ G w) :
    ∃ u, Relay G r o u ∧ u ∈ G (r j) := by
  induction hf generalizing v with
  | hit => exact ⟨v, hl, he⟩
  | step hh h _ ih => exact ih (.step hl he hh) h

private theorem relay_from_hidden {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    {o : Fin n} {j : Fin 4} (hh : Hidden r o) (hf : First G r o j) :
    ∃ u, Relay G r o u ∧ u ∈ G (r j) := by
  cases hf with
  | hit => exact (hh _ rfl).elim
  | step _ he hf => exact relay_to_role hf .origin he

private def Supported {n : ℕ} (G : Graph (Fin n)) (r : Fin 4 → Fin n) (p : Pattern) : Prop :=
  (∀ ij ∈ p.arcs, Dir G r ij.1 ij.2) ∧ (∀ ij ∈ p.forks, Fork G r ij.1 ij.2)

private structure Routing {n : ℕ} (G : Graph (Fin n)) (r : Fin 4 → Fin n) (p : Pattern) where
  origin : Slot p → Fin n
  role_origin : ∀ i, origin (smallR p i) = r i
  hidden_origin : ∀ i, Hidden r (origin (smallH p i))
  input_exists : ∀ i, ∀ j ∈ pGraph p i,
    ∃ u, Relay G r (origin j) u ∧ u ∈ G (origin i)

private theorem slot_cases (p : Pattern) (i : Slot p) :
    (∃ j, i = smallR p j) ∨ ∃ j, i = smallH p j := by
  by_cases h : i.val < 4
  · exact Or.inl ⟨⟨i.val,h⟩, rfl⟩
  · exact Or.inr ⟨⟨i.val - 4, by have := i.isLt; omega⟩, Fin.ext (by
      change i.val = 4 + (i.val - 4)
      omega)⟩

private theorem smallR_inj (p : Pattern) : Function.Injective (smallR p) :=
  Fin.castLE_injective _

private def buildRouting {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n} {p : Pattern}
    (hs : Supported G r p) : Routing G r p := by
  let fork (i : Fin p.forks.length) := hs.2 p.forks[i] (List.getElem_mem i.isLt)
  let o (i : Slot p) := if h : i.val < 4 then r ⟨i.val,h⟩ else
    (fork ⟨i.val - 4, by have := i.isLt; omega⟩).choose
  have hoR (i : Fin 4) : o (smallR p i) = r i := by
    simp only [o, smallR, Fin.val_castLE, i.isLt, dite_true]
  have hoH (i : Fin p.forks.length) : o (smallH p i) = (fork i).choose := by
    simp only [o, smallH, show ¬ 4 + i.val < 4 by omega, dite_false]
    have he : (⟨4 + i.val - 4, by omega⟩ : Fin p.forks.length) = i := Fin.ext (by simp)
    exact congrArg (fun j => (fork j).choose) he
  refine ⟨o, hoR, fun i => by rw [hoH]; exact (fork i).choose_spec.1, ?_⟩
  intro i j hj
  unfold pGraph at hj
  obtain ⟨v, rfl, ⟨w, rfl, ha⟩ | ⟨w, rfl, ha⟩⟩ := (mem_filter.mp hj).2
  · rw [hoR, hoR]
    obtain ⟨u, he, hf⟩ := hs.1 _ ha
    exact relay_to_role hf .origin he
  · rw [hoR, hoH]
    obtain ⟨hh, ha₁, ha₂⟩ := (fork w).choose_spec
    rcases ha with he | he
    · exact relay_from_hidden hh (he ▸ ha₁)
    · exact relay_from_hidden hh (he ▸ ha₂)

private theorem relay_role {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    {o : Fin n} {i : Fin 4} (h : Relay G r o (r i)) : o = r i := by
  generalize hv : r i = v at h
  cases h with
  | origin => rfl
  | step _ _ hh => exact (hh _ hv.symm).elim

namespace Routing

variable {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n} {p : Pattern}
variable (L : Routing G r p)

private theorem origin_at_role (hr : Function.Injective r) {i : Fin 4} {j : Slot p}
    (h : L.origin j = r i) : j = smallR p i := by
  rcases slot_cases p j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact congrArg (smallR p) (hr ((L.role_origin k).symm.trans h))
  · exact (L.hidden_origin k i h).elim

private instance relayDecidable (o v : Fin n) : Decidable (Relay G r o v) :=
  Classical.propDecidable _

private abbrev FieldAt (v : Fin n) := {j : Slot p // Relay G r (L.origin j) v}
private abbrev Values (v : Fin n) := L.FieldAt v → Bit

private def expand (z : Slot p → Bit) : ∀ v, L.Values v := fun _ j => z j.val

private def read (z : ∀ v, L.Values v) : Slot p → Bit :=
  fun j => z (L.origin j) ⟨j, .origin⟩

private theorem read_expand (z : Slot p → Bit) : L.read (L.expand z) = z := rfl

private theorem expand_inj : Function.Injective L.expand :=
  Function.LeftInverse.injective L.read_expand

private def atRole (hr : Function.Injective r) (i : Fin 4) :
    L.Values (r i) ≃ Bit where
  toFun u := u ⟨smallR p i, L.role_origin i ▸ Relay.origin⟩
  invFun b := fun _ => b
  left_inv u := by
    funext j
    have e := L.origin_at_role hr (relay_role j.property)
    exact congrArg u (Subtype.ext e.symm)
  right_inv _ := rfl

private theorem expand_eq_role (hr : Function.Injective r) (i : Fin 4) (z : Slot p → Bit)
    (w : ∀ v, L.Values v) :
    L.expand z (r i) = w (r i) ↔ z (smallR p i) = L.atRole hr i (w (r i)) :=
  (L.atRole hr i).injective.eq_iff.symm

private theorem relay_prev {o v : Fin n} (hp : Relay G r o v) :
    v = o ∨ ∃ u, u ∈ G v ∧ Relay G r o u := by
  cases hp with
  | origin => exact Or.inl rfl
  | step hu e _ => exact Or.inr ⟨_, e, hu⟩

private def before (v : Fin n) (j : L.FieldAt v) (h : v ≠ L.origin j.val) :
    {u : Fin n // u ∈ G v ∧ Relay G r (L.origin j.val) u} :=
  let he := (relay_prev j.property).resolve_left h
  ⟨he.choose, he.choose_spec⟩

private def inp (j i : Slot p) (h : j ∈ pGraph p i) :
    {v : Fin n // Relay G r (L.origin j) v ∧ v ∈ G (L.origin i)} :=
  ⟨(L.input_exists i j h).choose, (L.input_exists i j h).choose_spec⟩

private def inputs (z : ∀ v, L.Values v) (i : Slot p) : Slot p → Bit :=
  fun j => if h : j ∈ pGraph p i then z (L.inp j i h).val ⟨j, (L.inp j i h).property.1⟩ else 0

private def cell (M : Model (pGraph p) (fun _ => Bit)) (v : Fin n)
    (z : ∀ w, L.Values w) (j : L.FieldAt v) (b : Bit) : ℝ :=
  if h : v = L.origin j.val then M.cpt j.val (L.inputs z j.val) b else
    if b = z (L.before v j h).val ⟨j.val, (L.before v j h).property.2⟩ then 1 else 0

private def kernel (M : Model (pGraph p) (fun _ => Bit)) (v : Fin n)
    (z : ∀ w, L.Values w) (b : L.Values v) : ℝ := ∏ j, L.cell M v z j (b j)

private theorem kernel_local (M : Model (pGraph p) (fun _ => Bit)) (v : Fin n)
    (z z' : ∀ w, L.Values w) (h : ∀ w ∈ G v, z w = z' w) :
    L.kernel M v z = L.kernel M v z' := by
  funext b
  apply prod_congr rfl
  intro j _
  unfold cell
  split
  next hv =>
    apply congrFun (M.local_ j.val (L.inputs z j.val) (L.inputs z' j.val) ?_)
    intro i hi
    simp only [inputs, dite_eq_left hi]
    have hm : (L.inp i j.val hi).val ∈ G v :=
      Eq.mpr (congrArg (fun w => (L.inp i j.val hi).val ∈ G w) hv)
        (L.inp i j.val hi).property.2
    exact congrFun (h _ hm) _
  next hv => rw [h _ (L.before v j hv).property.1]

private theorem kernel_nonneg (M : Model (pGraph p) (fun _ => Bit)) (v : Fin n)
    (z : ∀ w, L.Values w) (b : L.Values v) : 0 ≤ L.kernel M v z b := by
  apply prod_nonneg
  intro j _
  unfold cell
  split
  · exact (M.pos _ _ _).le
  · split <;> norm_num

private theorem kernel_norm (M : Model (pGraph p) (fun _ => Bit)) (v : Fin n)
    (z : ∀ w, L.Values w) : ∑ b, L.kernel M v z b = 1 := by
  classical
  unfold kernel
  rw [← Fintype.prod_sum]
  apply prod_eq_one
  intro j _
  unfold cell
  split
  · exact M.norm _ _
  · simp

private theorem cell_expand (M : Model (pGraph p) (fun _ => Bit)) (v : Fin n)
    (z : Slot p → Bit) (j : L.FieldAt v) :
    L.cell M v (L.expand z) j (z j.val) =
      if v = L.origin j.val then M.cpt j.val z (z j.val) else 1 := by
  unfold cell
  split
  next h =>
    change M.cpt _ _ _ = M.cpt _ _ _
    exact congrFun (M.local_ j.val (L.inputs (L.expand z) j.val) z
      (by intro k hk; simp [inputs, hk, expand])) _
  next _ => simp [expand]

private theorem joint_expand_prod (M : Model (pGraph p) (fun _ => Bit))
    (S : Finset (Fin n)) (z : Slot p → Bit) :
    ∏ v ∈ S, L.kernel M v (L.expand z) (L.expand z v) =
      ∏ j ∈ univ.filter (fun j => L.origin j ∈ S), M.cpt j z (z j) := by
  classical
  calc
    _ = ∏ v ∈ S, ∏ j : Slot p, if v = L.origin j then M.cpt j z (z j) else 1 := by
      apply prod_congr rfl
      intro v _
      simp only [kernel, expand, L.cell_expand]
      refine (Finset.prod_subtype (p := fun j => Relay G r (L.origin j) v)
        (univ.filter (fun j => Relay G r (L.origin j) v)) (by simp)
        (fun j => if v = L.origin j then M.cpt j z (z j) else 1)).symm.trans ?_
      apply prod_subset (filter_subset _ _)
      intro j _ hj
      have hn : v ≠ L.origin j := by
        intro e
        apply hj
        exact mem_filter.mpr ⟨mem_univ _, by rw [e]; exact .origin⟩
      exact ite_eq_right hn
    _ = ∏ j : Slot p, ∏ v ∈ S, if v = L.origin j then M.cpt j z (z j) else 1 :=
      Finset.prod_comm
    _ = _ := by simp only [prod_ite_eq', prod_filter]

private theorem joint_expand (M : Model (pGraph p) (fun _ => Bit)) (z : Slot p → Bit) :
    wtJoint (L.kernel M) (L.expand z) = M.joint z := by
  simpa [wtJoint, Model.joint] using L.joint_expand_prod M univ z

private theorem do_expand (hr : Function.Injective r) (M : Model (pGraph p) (fun _ => Bit))
    (x z : Slot p → Bit) :
    wtDo (L.kernel M) (r 0) (L.expand x) (L.expand z) = M.doJoint {0} x z := by
  have e : L.expand z (r 0) = L.expand x (r 0) ↔ z 0 = x 0 :=
    L.expand_eq_role hr 0 z (L.expand x)
  have he (j : Slot p) : L.origin j = r 0 ↔ j = 0 := by
    constructor
    · exact L.origin_at_role hr
    · rintro rfl
      exact L.role_origin 0
  simpa [wtDo, Model.doJoint, e, sdiff_singleton_eq_erase, mem_erase, he, filter_ne'] using
    congrArg (fun q : ℝ => if z 0 = x 0 then q else 0)
      (L.joint_expand_prod M (univ.erase (r 0)) z)

private theorem expand_of_copies (z : ∀ v, L.Values v)
    (hc : ∀ v (j : L.FieldAt v) (h : v ≠ L.origin j.val),
      z v j = z (L.before v j h).val ⟨j.val, (L.before v j h).property.2⟩)
    (hG : Acyclic G) : z = L.expand (L.read z) := by
  obtain ⟨rank, hrank⟩ := hG
  have h (v : Fin n) : z v = L.expand (L.read z) v := by
    induction v using (measure rank).wf.induction with
    | h v ih =>
      funext j
      by_cases he : v = L.origin j.val
      · cases j with
        | mk j hj =>
          change v = L.origin j at he
          subst v
          rfl
      · rw [hc v j he, ih _ (hrank _ _ (L.before v j he).property.1)]
        rfl
  exact funext h

private theorem zero_outside (_hr : Function.Injective r) (M : Model (pGraph p) (fun _ => Bit))
    (hG : Acyclic G) (z : ∀ v, L.Values v) (hz : z ∉ Set.range L.expand) :
    wtJoint (L.kernel M) z = 0 ∧ ∀ x, wtDo (L.kernel M) (r 0) x z = 0 := by
  classical
  have hc : ¬ ∀ v (j : L.FieldAt v) (h : v ≠ L.origin j.val),
      z v j = z (L.before v j h).val ⟨j.val, (L.before v j h).property.2⟩ := by
    intro h
    exact hz ⟨_, (L.expand_of_copies z h hG).symm⟩
  push Not at hc
  obtain ⟨v, j, he, hne⟩ := hc
  have hv : v ≠ r 0 := by
    intro e
    have ht : Relay G r (L.origin j.val) (r 0) := e ▸ j.property
    exact he (e.trans (relay_role ht).symm)
  have hc : L.kernel M v z (z v) = 0 := by
    apply prod_eq_zero (mem_univ j)
    simp [cell, he, hne]
  constructor
  · exact prod_eq_zero (mem_univ v) hc
  · intro x
    unfold wtDo
    split
    · exact prod_eq_zero (by simp [hv]) hc
    · rfl

end Routing
end
noncomputable section

private theorem supported_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (e : α → β) (he : Function.Injective e) (g : β → ℝ)
    (hzero : ∀ b ∉ Set.range e, g b = 0)
    (P : α → Prop) [DecidablePred P] (Q : β → Prop) [DecidablePred Q]
    (hP : ∀ a, P a ↔ Q (e a)) :
    ∑ b ∈ univ.filter Q, g b = ∑ a ∈ univ.filter P, g (e a) := by
  rw [← sum_image (fun _ _ _ _ h => he h)]
  symm
  apply sum_subset
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hb
    exact mem_filter.mpr ⟨mem_univ _, (hP a).mp (mem_filter.mp ha).2⟩
  · intro b hb ha
    apply hzero
    rintro ⟨a, rfl⟩
    exact ha (mem_image_of_mem e (mem_filter.mpr ⟨mem_univ _, (hP a).mpr (mem_filter.mp hb).2⟩))

private theorem forall_on_image {α β : Type*} [DecidableEq β] (r : α → β)
    (S : Finset α) (f : β → Prop) : (∀ j ∈ S.image r, f j) ↔ (∀ i ∈ S, f (r i)) :=
  ⟨fun h i hi => h _ (mem_image_of_mem r hi), fun h j hj => by
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact h _ hi⟩

namespace Routing

variable {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n} {p : Pattern}
variable (L : Routing G r p)

private theorem marg_expand (hr : Function.Injective r) (S : Finset (Fin 4))
    (f : (∀ v, L.Values v) → ℝ) (g : (Slot p → Bit) → ℝ)
    (hz : ∀ z ∉ Set.range L.expand, f z = 0) (he : ∀ z, f (L.expand z) = g z)
    (x : ∀ v, L.Values v) (w : Slot p → Bit)
    (hx : ∀ i ∈ S, L.atRole hr i (x (r i)) = w (smallR p i)) :
    marg f (S.image r) x = marg g (S.image (smallR p)) w := by
  classical
  simp only [marg]
  have hw (z : Slot p → Bit) :
      (∀ i ∈ S.image (smallR p), z i = w i) ↔
      (∀ i ∈ S.image r, L.expand z i = x i) := by
    rw [forall_on_image, forall_on_image]
    constructor <;> intro h i hi
    · exact (L.expand_eq_role hr i z x).mpr ((h _ hi).trans (hx _ hi).symm)
    · exact ((L.expand_eq_role hr i z x).mp (h _ hi)).trans (hx _ hi)
  have hsum := supported_sum L.expand L.expand_inj f hz
    (fun z => ∀ i ∈ S.image (smallR p), z i = w i) (fun z => ∀ i ∈ S.image r, z i = x i) hw
  refine (sum_congr ?_ (fun z _ => rfl)).trans (hsum.trans (sum_congr ?_ (fun z _ => he z)))
  all_goals ext v; simp

private theorem pos_marg (M : Model (pGraph p) (fun _ => Bit))
    (S : Finset (Slot p)) (x : Slot p → Bit) : 0 < marg M.joint S x := by
  apply marg_pos
  · intro z
    exact (prod_pos fun i _ => M.pos i z (z i)).le
  · exact prod_pos fun i _ => M.pos i x (x i)

private theorem eval_eq_of_factor_products {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] {V : α → Type*} {W : β → Type*}
    [∀ i, Fintype (V i)] [∀ i, Fintype (W i)] [∀ i, DecidableEq (V i)] [∀ i, DecidableEq (W i)]
    (r₁ : Fin 4 → α) (r₂ : Fin 4 → β)
    (h₁ : r₁ 2 ≠ r₁ 3) (h₂ : r₂ 2 ≠ r₂ 3) (x₁ : ∀ i, V i) (x₂ : ∀ i, W i)
    (f₁ : (∀ i, V i) → ℝ) (f₂ : (∀ i, W i) → ℝ)
    (e : ∀ i, V (r₁ i) ≃ W (r₂ i))
    (hx : ∀ i, e i (x₁ (r₁ i)) = x₂ (r₂ i))
    (hp : ∀ z₁ z₂, (∀ i, e i (z₁ (r₁ i)) = z₂ (r₂ i)) →
      (((F.map r₁).factors.map fun f => cond f₁ {f.1} f.2 z₁).prod) =
      (((F.map r₂).factors.map fun f => cond f₂ {f.1} f.2 z₂).prod))
    (hr₁ : Function.Injective r₁) (hr₂ : Function.Injective r₂) :
    (F.map r₁).eval f₁ x₁ = (F.map r₂).eval f₂ x₂ := by
  classical
  have eq₁ : (F.map r₁).summed = {r₁ 2, r₁ 3} := by simp [F, Term.map]
  have eq₂ : (F.map r₂).summed = {r₂ 2, r₂ 3} := by simp [F, Term.map]
  change (∑ z₁ ∈ off (F.map r₁).summed x₁, _) =
    (∑ z₂ ∈ off (F.map r₂).summed x₂, _)
  rw [eq₁, eq₂]
  rw [sum_off_insert (o := r₁ 2) (S := {r₁ 3}) (by simpa),
    sum_off_insert (o := r₂ 2) (S := {r₂ 3}) (by simpa)]
  have eq₃ : ({r₁ 3} : Finset α) = insert (r₁ 3) ∅ := rfl
  have eq₄ : ({r₂ 3} : Finset β) = insert (r₂ 3) ∅ := rfl
  conv_lhs => rw [eq₃, sum_off_insert (notMem_empty (a := r₁ 3)), off_empty, sum_singleton]
  conv_rhs => rw [eq₄, sum_off_insert (notMem_empty (a := r₂ 3)), off_empty, sum_singleton]
  apply Fintype.sum_equiv (e 3)
  intro b
  apply Fintype.sum_equiv (e 2)
  intro a
  apply hp
  intro i
  by_cases hi : i = 2
  · subst i; simp
  by_cases hj : i = 3
  · subst i; simp [h₁.symm, h₂.symm]
  · rw [Function.update_of_ne (hr₁.ne hi), Function.update_of_ne (hr₁.ne hj),
      Function.update_of_ne (hr₂.ne hi), Function.update_of_ne (hr₂.ne hj), hx]

include L in
private theorem simulation (hr : Function.Injective r) (hG : Acyclic G)
    (M : Model (pGraph p) (fun _ => Bit)) (w : Slot p → Bit)
    (hv : ValidAll G (F.map r) (r 0) (r 1)) :
    (obsTerm p).eval M.joint w = M.effect 0 1 w := by
  let x := L.expand w
  let P := wtJoint (L.kernel M)
  have hj (S : Finset (Fin 4)) (z : ∀ v, L.Values v) (a : Slot p → Bit)
      (ha : ∀ i ∈ S, L.atRole hr i (z (r i)) = a (smallR p i)) :
      marg P (S.image r) z = marg M.joint (S.image (smallR p)) a :=
    L.marg_expand hr S P _ (fun z hz => (L.zero_outside hr M hG z hz).1)
      (L.joint_expand M) z a ha
  have hmain : (F.map r).eval P x = marg (wtDo (L.kernel M) (r 0) x) {r 1} x := by
    apply valid_nonneg hv L.Values (L.kernel M) (L.kernel_local M) (L.kernel_nonneg M)
      (L.kernel_norm M) x
    intro z _ f hf
    have hf' : ∃ g ∈ F.factors, f = (r g.1, g.2.image r) := by
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
      exact ⟨g, hg, rfl⟩
    obtain ⟨g, _, rfl⟩ := hf'
    let a (j : Slot p) : Bit := if h : ∃ i, smallR p i = j then
      L.atRole hr h.choose (z (r h.choose)) else 0
    rw [hj g.2 z a (by
      intro i _
      have h : ∃ i', smallR p i' = smallR p i := ⟨i, rfl⟩
      simp only [a, dite_eq_left h]
      exact congrArg (fun j => L.atRole hr j (z (r j))) ((smallR_inj p) h.choose_spec).symm)]
    exact (pos_marg M _ _).ne'
  have hEff : marg (wtDo (L.kernel M) (r 0) x) {r 1} x = M.effect 0 1 w := by
    have hs : smallR p 1 = 1 := Fin.ext (by
      simp [smallR, Fin.val_natCast, Nat.mod_eq_of_lt (show 1 < 4 + p.forks.length by omega)])
    simpa only [Model.effect, image_singleton, hs] using
      L.marg_expand hr {1} _ _ (fun z hz => (L.zero_outside hr M hG z hz).2 x)
        (L.do_expand hr M w) x w (by intro i _; rfl)
  rw [hEff] at hmain
  rw [← hmain]
  symm
  apply eval_eq_of_factor_products r (smallR p) (hr.ne (by decide)) ((smallR_inj p).ne (by decide))
    x w P M.joint (L.atRole hr) (fun _ => rfl) _ hr (smallR_inj p)
  intro z₁ z₂ hz
  congr 1
  simp only [Term.map, List.map_map]
  apply List.map_congr_left
  intro g _
  change cond P {r g.1} (g.2.image r) z₁ =
    cond M.joint {smallR p g.1} (g.2.image (smallR p)) z₂
  have hU : ({r g.1} : Finset (Fin n)) ∪ g.2.image r = ({g.1} ∪ g.2).image r := by
    rw [image_union, image_singleton]
  have hU' : ({smallR p g.1} : Finset (Slot p)) ∪ g.2.image (smallR p) =
      ({g.1} ∪ g.2).image (smallR p) := by rw [image_union, image_singleton]
  simp only [cond, hU, hU']
  rw [hj _ _ _ (fun i _ => hz i), hj _ _ _ (fun i _ => hz i)]

end Routing

private theorem forbid_supported {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (hG : Acyclic G) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (p : Pattern) (hp : falsifies p) : ¬ Supported G r p := by
  intro hs
  let L := buildRouting hs
  have validP : Valid (pGraph p) (fun _ => Bit) (obsTerm p) 0 1 :=
    fun M x => L.simulation hr hG M x hv
  exact (counterModel (pGraph p)).not_valid (obsTerm p) 0 1 witnessX hp validP

end
private theorem roles4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private theorem sep_under_of_colors {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (X Y Z : Finset (Fin 4)) (c : Fin 4 → Bool)
    (hX : ∀ i ∈ X, c i = false) (hY : ∀ i ∈ Y, c i = true)
    (hd : ∀ i j, Dir G r i j → i ≠ 0 → i ∉ Z → c i = c j)
    (hb : ∀ i j, Fork G r i j → c i = c j) :
    DSep (under G {r 0}) (X.image r) (Y.image r) (Z.image r) :=
  dsep_of_colors hr X Y Z (fun _ => True) c (by simp) hX hY (by simp)
    (fun i j h hz _ => hd i j (dir_under h).1 (dir_under h).2 hz)
    (fun i j h _ _ => hb i j (fork_under h))

private theorem recognize_none {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hr : Function.Injective r)
    (nt : ¬ Dir G r 1 0) (ht : ¬ Fork G r 0 1)
    (ha : ¬ (Dir G r 1 2 ∨ Dir G r 2 1 ∨ Fork G r 1 2))
    (hb : ¬ (Dir G r 1 3 ∨ Dir G r 3 1 ∨ Fork G r 1 3)) :
    DSep G {r 1} {r 2, r 3} {r 0} ∧ DSep (under G {r 0}) {r 1} {r 0} ∅ := by
  let c : Fin 4 → Bool := fun i => i != 1
  have h10 : Fork G r 1 0 → Fork G r 0 1 := fork_symm
  have h21 : Fork G r 2 1 → Fork G r 1 2 := fork_symm
  have h31 : Fork G r 3 1 → Fork G r 1 3 := fork_symm
  have hB (i j : Fin 4) (h : Fork G r i j) : c i = c j := by
    rcases roles4 i with rfl|rfl|rfl|rfl <;>
      rcases roles4 j with rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; tauto)
  have hD (i j : Fin 4) (h : Dir G r i j) (hi : i ≠ 0) : c i = c j := by
    rcases roles4 i with rfl|rfl|rfl|rfl <;>
      rcases roles4 j with rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; tauto)
  constructor
  · simpa using dsep_of_colors hr {1} {2,3} {0} (fun _ => True) c
      (by simp) (by simp [c]) (by simp [c]) (by simp)
      (fun i j h hi _ => hD i j h (by simpa using hi)) (fun i j h _ _ => hB i j h)
  · simpa using sep_under_of_colors hr {1} {0} ∅ c
      (by simp [c]) (by simp [c]) (fun i j h hi _ => hD i j h hi) hB

set_option maxHeartbeats 1500000 in
private theorem recognize_one {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) {a b : Fin 4}
    (hs : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
    (nt : ¬ Dir G r 1 0) (ht : ¬ Fork G r 0 1)
    (nb : ¬ (Dir G r 1 b ∨ Dir G r b 1 ∨ Fork G r 1 b))
    (nta : ¬ Dir G r 0 a)
    (nby : Dir G r 1 a → ¬ Dir G r 0 1)
    (ntb : Dir G r b a → ¬ Dir G r 0 b)
    (nba : (Dir G r 1 a ∨ Fork G r 1 a) → ¬ Dir G r b a)
    (hta : (Dir G r 1 a ∨ Fork G r 1 a) → ¬ Fork G r 0 a)
    (hab : (Dir G r 1 a ∨ Fork G r 1 a) → ¬ Fork G r a b) :
    DSep G {r 1} {r b} {r 0, r a} ∧ r 0 ∉ ancestors G {r a} ∧
      DSep (under G {r 0}) {r 1} {r 0} {r a} := by
  classical
  have hc4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = a ∨ i = b := by
    obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := hs <;>
      rcases roles4 i with rfl|rfl|rfl|rfl <;> simp
  have ha0 : a ≠ 0 := by obtain ⟨rfl,_⟩ | ⟨rfl,_⟩ := hs <;> decide
  have ha1 : a ≠ 1 := by obtain ⟨rfl,_⟩ | ⟨rfl,_⟩ := hs <;> decide
  have hb0 : b ≠ 0 := by obtain ⟨_,rfl⟩ | ⟨_,rfl⟩ := hs <;> decide
  have hb1 : b ≠ 1 := by obtain ⟨_,rfl⟩ | ⟨_,rfl⟩ := hs <;> decide
  have hab' : a ≠ b := by obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := hs <;> decide
  have h10 : Fork G r 1 0 → Fork G r 0 1 := fork_symm
  have hbY : Fork G r b 1 → Fork G r 1 b := fork_symm
  have haY : Fork G r a 1 → Fork G r 1 a := fork_symm
  have haT : Fork G r a 0 → Fork G r 0 a := fork_symm
  have hba : Fork G r b a → Fork G r a b := fork_symm
  let c : Fin 4 → Bool := fun i => if i = 1 then false
    else if i = a then decide (¬ (Dir G r 1 a ∨ Fork G r 1 a)) else true
  have c0 : c 0 = true := by simp [c, ha0.symm]
  have c1 : c 1 = false := by simp [c]
  have cb : c b = true := by simp [c, hb1, hab'.symm]
  have ca : c a = decide (¬ (Dir G r 1 a ∨ Fork G r 1 a)) := by simp [c, ha1]
  have caF : c a = false ↔ Dir G r 1 a ∨ Fork G r 1 a := by
    simp only [ca, decide_eq_false_iff_not, not_not]
  have caT : c a = true ↔ ¬ (Dir G r 1 a ∨ Fork G r 1 a) := by simp [ca]
  have cFa : false = c a ↔ Dir G r 1 a ∨ Fork G r 1 a := eq_comm.trans caF
  have cTa : true = c a ↔ ¬ (Dir G r 1 a ∨ Fork G r 1 a) := eq_comm.trans caT
  have hD (i j : Fin 4) (h : Dir G r i j) (hi : i ≠ 0) (hia : i ≠ a) : c i = c j := by
    rcases hc4 i with rfl|rfl|rfl|rfl
    · exact (hi rfl).elim
    · rcases hc4 j with rfl|rfl|rfl|rfl <;>
        simp only [c0, c1, cb, caF, caT, cFa, cTa, Bool.false_eq_true] <;>
        first | exact nt h | exact Or.inl h | exact nb (Or.inl h)
    · exact (hia rfl).elim
    · rcases hc4 j with rfl|rfl|rfl|rfl <;>
        simp only [c0, c1, cb, caF, caT, cFa, cTa, Bool.true_eq_false] <;>
        first | exact nb (Or.inr (Or.inl h)) | exact fun hd => nba hd h
  have hB (i j : Fin 4) (h : Fork G r i j) : c i = c j := by
    rcases hc4 i with rfl|rfl|rfl|rfl <;>
      rcases hc4 j with rfl|rfl|rfl|rfl <;>
      simp only [c0, c1, cb, caF, caT, cFa, cTa, Bool.false_eq_true, Bool.true_eq_false] <;>
      first
      | exact Or.inr h
      | exact Or.inr (haY h)
      | exact fun hd => hta hd h
      | exact fun hd => hta hd (haT h)
      | exact fun hd => hab hd h
      | exact fun hd => hab hd (hba h)
      | exact ht h
      | exact ht (h10 h)
      | exact nb (Or.inr (Or.inr h))
      | exact nb (Or.inr (Or.inr (hbY h)))
  constructor
  · simpa using dsep_of_colors hr {1} {b} {0,a} (fun _ => True) c
      (by simp) (by simpa using c1) (by simpa using cb) (by simp)
      (fun i j h hi _ => hD i j h (fun e : i = 0 => hi (by simp [e]))
        (fun e => hi (by simp [e]))) (fun i j h _ _ => hB i j h)
  constructor
  · refine not_ancestor_of_closed hr (R := fun i => i = a ∨ (i = b ∧ Dir G r b a) ∨
      (i = 1 ∧ Dir G r 1 a)) ?_ (Or.inl rfl) (by simp [ha0.symm, hb0.symm])
    intro i j h hj
    rcases hj with rfl | ⟨rfl, hba'⟩ | ⟨rfl, hya⟩
    · rcases hc4 i with rfl|rfl|rfl|rfl
      · exact (nta h).elim
      · exact Or.inr (Or.inr ⟨rfl, h⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
    · rcases hc4 i with rfl|rfl|rfl|rfl
      · exact (ntb hba' h).elim
      · exact (nb (Or.inl h)).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨rfl, hba'⟩)
    · rcases hc4 i with rfl|rfl|rfl|rfl
      · exact (nby hya h).elim
      · exact Or.inr (Or.inr ⟨rfl, hya⟩)
      · exact Or.inl rfl
      · exact (nb (Or.inr (Or.inl h))).elim
  · simpa using sep_under_of_colors hr {1} {0} {a} c
      (by simpa using c1) (by simpa using c0) (fun i j h hi hia => hD i j h hi (by simpa using hia)) hB

set_option maxHeartbeats 1500000 in
private theorem recognize_both {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hr : Function.Injective r)
    (nt : ¬ Dir G r 1 0) (ht : ¬ Fork G r 0 1)
    (d02 : ¬ Dir G r 0 2) (d03 : ¬ Dir G r 0 3)
    (d12 : ¬ Dir G r 1 2) (d13 : ¬ Dir G r 1 3)
    (d23 : ¬ Dir G r 2 3) (d32 : ¬ Dir G r 3 2) (h23 : ¬ Fork G r 2 3)
    (h02 : Fork G r 1 2 → ¬ Fork G r 0 2)
    (h03 : Fork G r 1 3 → ¬ Fork G r 0 3) :
    DSep G {r 2} {r 3} ∅ ∧ r 0 ∉ ancestors G {r 2} ∧ r 0 ∉ ancestors G {r 3} ∧
      DSep (under G {r 0}) {r 1} {r 0} {r 2, r 3} := by
  classical
  have h10 : Fork G r 1 0 → Fork G r 0 1 := fork_symm
  have h20 : Fork G r 2 0 → Fork G r 0 2 := fork_symm
  have h30 : Fork G r 3 0 → Fork G r 0 3 := fork_symm
  have h21 : Fork G r 2 1 → Fork G r 1 2 := fork_symm
  have h31 : Fork G r 3 1 → Fork G r 1 3 := fork_symm
  have h32 : Fork G r 3 2 → Fork G r 2 3 := fork_symm
  let R : Fin 4 → Prop := fun i => i = 2 ∨ i = 3
  have hcl (i j : Fin 4) (h : Dir G r i j) (hj : R j) : R i := by
    rcases hj with rfl|rfl <;> rcases roles4 i with rfl|rfl|rfl|rfl <;> simp [R] <;> tauto
  constructor
  · let c : Fin 4 → Bool := fun i => i != 2
    have hD (i j : Fin 4) (h : Dir G r i j) (hj : R j) : c i = c j := by
      rcases hj with rfl|rfl <;> rcases hcl i _ h (by simp [R]) with rfl|rfl <;>
        first | rfl | (exfalso; tauto)
    have hB (i j : Fin 4) (h : Fork G r i j) (hi : R i) (hj : R j) : c i = c j := by
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | rfl | (exfalso; tauto)
    simpa using dsep_of_colors hr {2} {3} ∅ R c (by simp [R]) (by simp [c])
      (by simp [c]) hcl (fun i j h _ hj => hD i j h hj) hB
  refine ⟨not_ancestor_of_closed hr hcl (by simp [R]) (by simp [R]),
    not_ancestor_of_closed hr hcl (by simp [R]) (by simp [R]), ?_⟩
  let c : Fin 4 → Bool := fun i => if i = 1 then false
    else if i = 2 then decide (¬ Fork G r 1 2)
    else if i = 3 then decide (¬ Fork G r 1 3) else true
  have hD (i j : Fin 4) (h : Dir G r i j) (hi : i ≠ 0) (hz : i ∉ ({2,3} : Finset (Fin 4))) :
      c i = c j := by
    rcases roles4 i with rfl|rfl|rfl|rfl
    · exact (hi rfl).elim
    · rcases roles4 j with rfl|rfl|rfl|rfl
      · exact (nt h).elim
      · rfl
      · exact (d12 h).elim
      · exact (d13 h).elim
    · exact (hz (by simp)).elim
    · exact (hz (by simp)).elim
  have c0 : c 0 = true := by simp [c]
  have c1 : c 1 = false := by simp [c]
  have c2F : c 2 = false ↔ Fork G r 1 2 := by simp [c]
  have c3F : c 3 = false ↔ Fork G r 1 3 := by simp [c]
  have c2T : c 2 = true ↔ ¬ Fork G r 1 2 := by simp [c]
  have c3T : c 3 = true ↔ ¬ Fork G r 1 3 := by simp [c]
  have cF2 : false = c 2 ↔ Fork G r 1 2 := eq_comm.trans c2F
  have cF3 : false = c 3 ↔ Fork G r 1 3 := eq_comm.trans c3F
  have cT2 : true = c 2 ↔ ¬ Fork G r 1 2 := eq_comm.trans c2T
  have cT3 : true = c 3 ↔ ¬ Fork G r 1 3 := eq_comm.trans c3T
  have hB (i j : Fin 4) (h : Fork G r i j) : c i = c j := by
    rcases roles4 i with rfl|rfl|rfl|rfl <;> rcases roles4 j with rfl|rfl|rfl|rfl <;>
      (try simp only [c0, c1, c2F, c3F, c2T, c3T, cF2, cF3, cT2, cT3,
        Bool.false_eq_true, Bool.true_eq_false]) <;>
      first
      | exact h
      | exact h21 h
      | exact h31 h
      | exact ht h
      | exact ht (h10 h)
      | exact h23 h
      | exact h23 (h32 h)
      | exact fun hd => h02 hd h
      | exact fun hd => h03 hd h
      | exact fun hd => h02 hd (h20 h)
      | exact fun hd => h03 hd (h30 h)
      | exact (h23 h).elim
      | exact (h23 (h32 h)).elim
  simpa using sep_under_of_colors hr {1} {0} {2,3} c (by simp [c]) (by simp [c]) hD hB

set_option maxHeartbeats 1500000 in
theorem necessary : Necessary F C := by
  intro n G hG r hr hv
  have forbid (p : Pattern) (hp : p ∈ patterns) :
      ¬ Supported G r p ∧ ¬ Supported G r (swapPattern p) :=
    ⟨forbid_supported hr hG hv _ (patterns_falsify p hp).1,
      forbid_supported hr hG hv _ (patterns_falsify p hp).2⟩
  have no1 : ¬ (Dir G r 1 0) := by
    have h := (forbid ⟨[(1,0)], []⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(1,0)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no2 : ¬ (Fork G r 0 1) := by
    have h := (forbid ⟨[], [(0,1)]⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[], [(0,1)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no3 : ¬ (Dir G r 0 1 ∧ Dir G r 1 2) := by
    have h := (forbid ⟨[(0,1), (1,2)], []⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(0,1), (1,2)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no3_swap : ¬ (Dir G r 0 1 ∧ Dir G r 1 3) := by
    have h := (forbid ⟨[(0,1), (1,2)], []⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(0,1), (1,3)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no4 : ¬ (Dir G r 0 2 ∧ Dir G r 1 2) := by
    have h := (forbid ⟨[(0,2), (1,2)], []⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(0,2), (1,2)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no4_swap : ¬ (Dir G r 0 3 ∧ Dir G r 1 3) := by
    have h := (forbid ⟨[(0,2), (1,2)], []⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(0,3), (1,3)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no5 : ¬ (Dir G r 1 2 ∧ Dir G r 1 3) := by
    have h := (forbid ⟨[(1,2), (1,3)], []⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(1,2), (1,3)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no5_swap : ¬ (Dir G r 1 3 ∧ Dir G r 1 2) := by
    have h := (forbid ⟨[(1,2), (1,3)], []⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(1,3), (1,2)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no6 : ¬ (Dir G r 0 2 ∧ Dir G r 2 1) := by
    have h := (forbid ⟨[(0,2), (2,1)], []⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(0,2), (2,1)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no6_swap : ¬ (Dir G r 0 3 ∧ Dir G r 3 1) := by
    have h := (forbid ⟨[(0,2), (2,1)], []⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(0,3), (3,1)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no7 : ¬ (Dir G r 1 3 ∧ Dir G r 2 1) := by
    have h := (forbid ⟨[(1,3), (2,1)], []⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(1,3), (2,1)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no7_swap : ¬ (Dir G r 1 2 ∧ Dir G r 3 1) := by
    have h := (forbid ⟨[(1,3), (2,1)], []⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(1,2), (3,1)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no8 : ¬ (Dir G r 1 3 ∧ Dir G r 2 3) := by
    have h := (forbid ⟨[(1,3), (2,3)], []⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(1,3), (2,3)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no8_swap : ¬ (Dir G r 1 2 ∧ Dir G r 3 2) := by
    have h := (forbid ⟨[(1,3), (2,3)], []⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(1,2), (3,2)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no9 : ¬ (Dir G r 1 2 ∧ Fork G r 0 2) := by
    have h := (forbid ⟨[(1,2)], [(0,2)]⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(1,2)], [(0,2)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no9_swap : ¬ (Dir G r 1 3 ∧ Fork G r 0 3) := by
    have h := (forbid ⟨[(1,2)], [(0,2)]⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(1,3)], [(0,3)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no10 : ¬ (Dir G r 0 2 ∧ Fork G r 1 2) := by
    have h := (forbid ⟨[(0,2)], [(1,2)]⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(0,2)], [(1,2)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no10_swap : ¬ (Dir G r 0 3 ∧ Fork G r 1 3) := by
    have h := (forbid ⟨[(0,2)], [(1,2)]⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(0,3)], [(1,3)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no11 : ¬ (Dir G r 1 3 ∧ Fork G r 1 2) := by
    have h := (forbid ⟨[(1,3)], [(1,2)]⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(1,3)], [(1,2)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no11_swap : ¬ (Dir G r 1 2 ∧ Fork G r 1 3) := by
    have h := (forbid ⟨[(1,3)], [(1,2)]⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(1,2)], [(1,3)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no12 : ¬ (Dir G r 3 2 ∧ Fork G r 1 2) := by
    have h := (forbid ⟨[(3,2)], [(1,2)]⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(3,2)], [(1,2)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no12_swap : ¬ (Dir G r 2 3 ∧ Fork G r 1 3) := by
    have h := (forbid ⟨[(3,2)], [(1,2)]⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(2,3)], [(1,3)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no13 : ¬ (Fork G r 0 2 ∧ Fork G r 1 2) := by
    have h := (forbid ⟨[], [(0,2), (1,2)]⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[], [(0,2), (1,2)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no13_swap : ¬ (Fork G r 0 3 ∧ Fork G r 1 3) := by
    have h := (forbid ⟨[], [(0,2), (1,2)]⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[], [(0,3), (1,3)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no14 : ¬ (Dir G r 1 2 ∧ Fork G r 2 3) := by
    have h := (forbid ⟨[(1,2)], [(2,3)]⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(1,2)], [(2,3)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no14_swap : ¬ (Dir G r 1 3 ∧ Fork G r 3 2) := by
    have h := (forbid ⟨[(1,2)], [(2,3)]⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(1,3)], [(3,2)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no15 : ¬ (Fork G r 1 2 ∧ Fork G r 2 3) := by
    have h := (forbid ⟨[], [(1,2), (2,3)]⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[], [(1,2), (2,3)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no15_swap : ¬ (Fork G r 1 3 ∧ Fork G r 3 2) := by
    have h := (forbid ⟨[], [(1,2), (2,3)]⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[], [(1,3), (3,2)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no16 : ¬ (Dir G r 0 2 ∧ Dir G r 2 3 ∧ Dir G r 3 1) := by
    have h := (forbid ⟨[(0,2), (2,3), (3,1)], []⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(0,2), (2,3), (3,1)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no16_swap : ¬ (Dir G r 0 3 ∧ Dir G r 3 2 ∧ Dir G r 2 1) := by
    have h := (forbid ⟨[(0,2), (2,3), (3,1)], []⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(0,3), (3,2), (2,1)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no17 : ¬ (Dir G r 2 1 ∧ Dir G r 2 3 ∧ Dir G r 3 1) := by
    have h := (forbid ⟨[(2,1), (2,3), (3,1)], []⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(2,1), (2,3), (3,1)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no17_swap : ¬ (Dir G r 3 1 ∧ Dir G r 3 2 ∧ Dir G r 2 1) := by
    have h := (forbid ⟨[(2,1), (2,3), (3,1)], []⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(3,1), (3,2), (2,1)], []⟩ at h
    simpa [Supported, and_assoc] using h
  have no18 : ¬ (Dir G r 2 3 ∧ Dir G r 3 1 ∧ Fork G r 1 2) := by
    have h := (forbid ⟨[(2,3), (3,1)], [(1,2)]⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(2,3), (3,1)], [(1,2)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no18_swap : ¬ (Dir G r 3 2 ∧ Dir G r 2 1 ∧ Fork G r 1 3) := by
    have h := (forbid ⟨[(2,3), (3,1)], [(1,2)]⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(3,2), (2,1)], [(1,3)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no19 : ¬ (Dir G r 2 1 ∧ Dir G r 3 1 ∧ Fork G r 2 3) := by
    have h := (forbid ⟨[(2,1), (3,1)], [(2,3)]⟩ (by simp [patterns])).1
    change ¬ Supported G r ⟨[(2,1), (3,1)], [(2,3)]⟩ at h
    simpa [Supported, and_assoc] using h
  have no19_swap : ¬ (Dir G r 3 1 ∧ Dir G r 2 1 ∧ Fork G r 3 2) := by
    have h := (forbid ⟨[(2,1), (3,1)], [(2,3)]⟩ (by simp [patterns])).2
    change ¬ Supported G r ⟨[(3,1), (2,1)], [(3,2)]⟩ at h
    simpa [Supported, and_assoc] using h
  have h23sym : Fork G r 3 2 ↔ Fork G r 2 3 := ⟨fork_symm, fork_symm⟩
  let near2 := Dir G r 1 2 ∨ Dir G r 2 1 ∨ Fork G r 1 2
  let near3 := Dir G r 1 3 ∨ Dir G r 3 1 ∨ Fork G r 1 3
  have nt2 : near2 → ¬ Dir G r 0 2 := by dsimp only [near2]; clear * - no4 no6 no10; tauto
  have nt3 : near3 → ¬ Dir G r 0 3 := by dsimp only [near3]; clear * - no4_swap no6_swap no10_swap; tauto
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq]
  by_cases h2 : near2 <;> by_cases h3 : near3
  · right; right; right
    change Dir G r 1 2 ∨ Dir G r 2 1 ∨ Fork G r 1 2 at h2
    change Dir G r 1 3 ∨ Dir G r 3 1 ∨ Fork G r 1 3 at h3
    have dy2 : ¬ Dir G r 1 2 := by clear * - h3 no5 no7_swap no11_swap; tauto
    have dy3 : ¬ Dir G r 1 3 := by clear * - h2 no5 no7 no11; tauto
    have d23 : ¬ Dir G r 2 3 := by clear * - h2 h3 dy2 dy3 no12_swap no17 no18; tauto
    have d32 : ¬ Dir G r 3 2 := by clear * - h2 h3 dy2 dy3 no12 no17_swap no18_swap; tauto
    have b23 : ¬ Fork G r 2 3 := by clear * - h2 h3 dy2 dy3 no15 no15_swap no19 h23sym; tauto
    exact recognize_both hr no1 no2 (nt2 h2) (nt3 h3) dy2 dy3 d23 d32 b23
      (by clear * - no13; tauto) (by clear * - no13_swap; tauto)
  · right; left
    change Dir G r 1 2 ∨ Dir G r 2 1 ∨ Fork G r 1 2 at h2
    exact recognize_one hr (a := 2) (b := 3) (Or.inl ⟨rfl, rfl⟩)
      no1 no2 h3 (nt2 h2)
      (by clear * - no3; tauto)
      (by clear * - h2 no16_swap no8_swap no12; tauto)
      (by clear * - no8_swap no12; tauto)
      (by clear * - no9 no13; tauto)
      (by clear * - no14 no15; tauto)
  · right; right; left
    change Dir G r 1 3 ∨ Dir G r 3 1 ∨ Fork G r 1 3 at h3
    exact recognize_one hr (a := 3) (b := 2) (Or.inr ⟨rfl, rfl⟩)
      no1 no2 h2 (nt3 h3)
      (by clear * - no3_swap; tauto)
      (by clear * - h3 no16 no8 no12_swap; tauto)
      (by clear * - no8 no12_swap; tauto)
      (by clear * - no9_swap no13_swap; tauto)
      (by clear * - no14_swap no15_swap; tauto)
  · exact Or.inl (recognize_none hr no1 no2 h2 h3)

end IdTheory.Discovered.Shape13

example : IdTheory.Necessary IdTheory.Discovered.Shape13.F IdTheory.Discovered.Shape13.C :=
  IdTheory.Discovered.Shape13.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape13.F IdTheory.Discovered.Shape13.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape13.necessary

#print axioms IdTheory.Discovered.Shape13.necessary
