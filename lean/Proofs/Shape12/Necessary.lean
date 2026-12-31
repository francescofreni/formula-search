import IdTheory
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.ITauto

namespace IdTheory.Discovered.Shape12

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | t) P(b) P(y | a, b, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {0}), (3, ∅), (1, {0, 2, 3})] }

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))
section

private theorem marg_transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (e : ∀ i, V i ≃ W i) (f : (∀ i, W i) → ℝ) (S : Finset ι)
    (x : ∀ i, V i) :
    marg (fun z => f (fun i => e i (z i))) S x =
      marg f S (fun i => e i (x i)) := by
  classical
  unfold marg
  apply Finset.sum_bij' (fun z _ i => e i (z i)) (fun z _ i => (e i).symm (z i))
  · simp only [mem_filter, mem_univ, true_and]
    intro z hz i hi
    exact congrArg (e i) (hz i hi)
  · simp only [mem_filter, mem_univ, true_and]
    intro z hz i hi
    simpa only [Equiv.symm_apply_apply] using congrArg (e i).symm (hz i hi)
  · intro z hz
    funext i
    exact (e i).symm_apply_apply (z i)
  · intro z hz
    funext i
    exact (e i).apply_symm_apply (z i)
  · intros
    rfl

private theorem eval_transport {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V W : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
    (e : ∀ i, V i ≃ W i) (f : (∀ i, W i) → ℝ) (D : Term ι)
    (x : ∀ i, V i) :
    D.eval (fun z => f (fun i => e i (z i))) x =
      D.eval f (fun i => e i (x i)) := by
  classical
  unfold Term.eval
  apply Finset.sum_bij' (fun z _ i => e i (z i)) (fun z _ i => (e i).symm (z i))
  · simp only [mem_filter, mem_univ, true_and]
    intro z hz i hi
    exact congrArg (e i) (hz i hi)
  · simp only [mem_filter, mem_univ, true_and]
    intro z hz i hi
    simpa only [Equiv.symm_apply_apply] using congrArg (e i).symm (hz i hi)
  · intro z hz
    funext i
    exact (e i).symm_apply_apply (z i)
  · intro z hz
    funext i
    exact (e i).apply_symm_apply (z i)
  · intro z hz
    simp only [cond, marg_transport e]

private theorem valid_of_validAll {n : ℕ} {G : Graph (Fin n)}
    {D : Term (Fin n)} {t y : Fin n} (h : ValidAll G D t y)
    (W : Fin n → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] :
    Valid G W D t y := by
  intro M x
  let e (i : Fin n) : Fin (Fintype.card (W i)) ≃ W i := (Fintype.equivFin (W i)).symm
  let V := fun i : Fin n => Fin (Fintype.card (W i))
  let N : Model G V := {
    cpt := fun i z v => M.cpt i (fun j => e j (z j)) (e i v)
    local_ := by
      intro i z z' hz
      rw [M.local_ i _ _ (fun j hj => congrArg (e j) (hz j hj))]
    pos := fun i z v => M.pos i _ _
    norm := by
      intro i z
      exact ((e i).sum_comp (fun v => M.cpt i (fun j => e j (z j)) v)).trans (M.norm i _)
  }
  let x' (i : Fin n) := (e i).symm (x i)
  have hx : (fun i => e i (x' i)) = x := by
    funext i
    exact (e i).apply_symm_apply (x i)
  have he := h (fun i => Fintype.card (W i)) N x'
  have hj : N.joint = fun z => M.joint (fun i => e i (z i)) := rfl
  have hd : N.doJoint {t} x' = fun z => M.doJoint {t} x (fun i => e i (z i)) := by
    funext z
    have hf : (∀ i ∈ ({t} : Finset (Fin n)), e i (z i) = x i) ↔
        (∀ i ∈ ({t} : Finset (Fin n)), z i = x' i) := by
      rw [← hx]
      simp only [Equiv.apply_eq_iff_eq]
    simp only [Model.doJoint, hf, N]
  rw [hj, eval_transport e, Model.effect, hd, marg_transport e, hx] at he
  exact he

end

section

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

private abbrev Space (e : α → ι) (i : ι) := {j : α // e j = i} → Fin 2

private def unpack (e : α → ι) (z : ∀ i, Space e i) (j : α) : Fin 2 :=
  z (e j) ⟨j, rfl⟩

private def pack (e : α → ι) (w : α → Fin 2) (i : ι) : Space e i :=
  fun j => w j.val

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
private theorem unpack_pack (e : α → ι) (w : α → Fin 2) :
    unpack e (pack e w) = w := rfl

omit [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι] in
private theorem pack_unpack (e : α → ι) (z : ∀ i, Space e i) :
    pack e (unpack e z) = z := by
  funext i j
  obtain ⟨j, rfl⟩ := j
  rfl

omit [Fintype α] [DecidableEq α] [Fintype ι] in
private theorem pack_eq_at_iff {e : α → ι} {S : Finset α}
    (he : ∀ j ∈ S, ∀ k, e k = e j → k = j)
    {w w' : α → Fin 2} :
    (∀ i ∈ S.image e, pack e w i = pack e w' i) ↔
      ∀ j ∈ S, w j = w' j := by
  constructor
  · intro h j hj
    exact congrFun (h (e j) (mem_image_of_mem e hj)) ⟨j, rfl⟩
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    funext k
    have hk : k.val = j := he j hj k.val k.property
    simpa only [pack, hk] using h j hj

private theorem marg_pack {e : α → ι} {S : Finset α}
    (he : ∀ j ∈ S, ∀ k, e k = e j → k = j)
    (P : (α → Fin 2) → ℝ) (w : α → Fin 2) :
    marg (fun z => P (unpack e z)) (S.image e) (pack e w) = marg P S w := by
  classical
  unfold marg
  apply Finset.sum_bij' (fun z _ => unpack e z) (fun z _ => pack e z)
  · intro z hz
    have h := (Finset.mem_filter.mp hz).2
    rw [← pack_unpack e z] at h
    exact Finset.mem_filter.mpr ⟨mem_univ _, (pack_eq_at_iff he).mp h⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨mem_univ _, (pack_eq_at_iff he).mpr (Finset.mem_filter.mp hz).2⟩
  · intros
    apply pack_unpack
  · intros
    apply unpack_pack
  · intros
    rfl

private theorem eval_pack {e : α → ι} {O : Finset α}
    (he : ∀ j ∈ O, ∀ k, e k = e j → k = j)
    (P : (α → Fin 2) → ℝ) (D : Term α)
    (hsummed : D.summed ⊆ O)
    (hfactors : ∀ p ∈ D.factors, insert p.1 p.2 ⊆ O)
    (x : α → Fin 2) :
    (D.map e).eval (fun z => P (unpack e z)) (pack e x) = D.eval P x := by
  classical
  have hs (w w' : α → Fin 2) :
      (∀ i ∉ D.summed.image e, pack e w i = pack e w' i) ↔
        ∀ j ∉ D.summed, w j = w' j := by
    constructor
    · intro h j hj
      have hh : e j ∉ D.summed.image e := by
        intro hj'
        obtain ⟨k, hk, hk'⟩ := mem_image.mp hj'
        exact hj (he k (hsummed hk) j hk'.symm ▸ hk)
      exact congrFun (h (e j) hh) ⟨j, rfl⟩
    · intro h i hi
      funext j
      exact h j.val (fun hj => hi (mem_image.mpr ⟨j.val, hj, j.property⟩))
  unfold Term.eval
  apply Finset.sum_bij' (fun z _ => unpack e z) (fun z _ => pack e z)
  · intro z hz
    have h := (Finset.mem_filter.mp hz).2
    rw [← pack_unpack e z] at h
    exact Finset.mem_filter.mpr ⟨mem_univ _, (hs _ _).mp h⟩
  · intro z hz
    exact Finset.mem_filter.mpr ⟨mem_univ _, (hs _ _).mpr (Finset.mem_filter.mp hz).2⟩
  · intros
    apply pack_unpack
  · intros
    apply unpack_pack
  · intro z hz
    rw [← pack_unpack e z]
    simp only [Term.map, List.map_map, Function.comp_def, unpack_pack]
    congr 1
    apply List.map_congr_left
    intro f hf
    have he' : ({e f.1} : Finset ι) = ({f.1} : Finset α).image e := by simp
    have hwhole : ∀ j ∈ ({f.1} ∪ f.2 : Finset α), ∀ k, e k = e j → k = j := by
      intro j hj
      exact he j (hfactors f hf (by simpa using hj))
    rw [he', cond, cond, ← image_union, marg_pack hwhole,
      marg_pack (S := f.2) (fun j hj => he j (hfactors f hf (mem_insert_of_mem hj)))]

private noncomputable def extendModel {e : α → ι} {H : Graph α} {G : Graph ι}
    (h : ∀ j k, k ∈ H j → e k ∈ G (e j))
    (M : Model H (fun _ => Fin 2)) : Model G (Space e) where
  cpt i z v := ∏ j : {j : α // e j = i}, M.cpt j.val (unpack e z) (v j)
  local_ := by
    intro i z z' hz
    funext v
    apply prod_congr rfl
    intro j hj
    apply congrFun (M.local_ j.val _ _ ?_) (v j)
    intro k hk
    have hp : e k ∈ G i := j.property ▸ h j.val k hk
    exact congrFun (hz (e k) hp) ⟨k, rfl⟩
  pos := by
    intro i z v
    exact prod_pos (fun j _ => M.pos j.val _ _)
  norm := by
    intro i z
    rw [← Fintype.prod_sum]
    simp only [M.norm, prod_const_one]

private theorem extend_joint {e : α → ι} {H : Graph α} {G : Graph ι}
    (h : ∀ j k, k ∈ H j → e k ∈ G (e j))
    (M : Model H (fun _ => Fin 2)) :
    (extendModel h M).joint = fun z => M.joint (unpack e z) := by
  funext z
  simp only [Model.joint, extendModel]
  rw [← prod_fiberwise univ e (fun j => M.cpt j (unpack e z) (unpack e z j))]
  apply prod_congr rfl
  intro i hi
  rw [prod_subtype _ (p := fun j => e j = i) (fun _ => by simp)]
  apply prod_congr rfl
  rintro ⟨j, rfl⟩ _
  rfl

private theorem extend_doJoint {e : α → ι} {H : Graph α} {G : Graph ι}
    (h : ∀ j k, k ∈ H j → e k ∈ G (e j))
    (M : Model H (fun _ => Fin 2)) (t : α) (ht : ∀ j, e j = e t → j = t)
    (x : α → Fin 2) :
    (extendModel h M).doJoint {e t} (pack e x) =
      fun z => M.doJoint {t} x (unpack e z) := by
  funext z
  have hz : z (e t) = pack e x (e t) ↔ unpack e z t = x t := by
    nth_rw 1 [← pack_unpack e z]
    simpa using pack_eq_at_iff (e := e) (S := {t}) (by simpa using ht)
      (w := unpack e z) (w' := x)
  simp only [Model.doJoint, mem_singleton, forall_eq, hz, extendModel]
  split_ifs
  · rw [← prod_fiberwise_of_maps_to (s := univ \ {t}) (t := univ \ {e t})
      (g := e) (by simpa using fun j hj h => hj (ht j h))
      (fun j => M.cpt j (unpack e z) (unpack e z j))]
    apply prod_congr rfl
    intro i hi
    have hi' : i ≠ e t := by simpa using hi
    have hmem (j : α) : j ∈ (univ \ {t}).filter (fun k => e k = i) ↔ e j = i := by
      simp only [mem_filter, mem_sdiff, mem_univ, mem_singleton, true_and]
      exact ⟨And.right, fun hh => ⟨fun k => hi' (hh.symm.trans (congrArg e k)), hh⟩⟩
    rw [prod_subtype _ hmem]
    apply prod_congr rfl
    rintro ⟨j, rfl⟩ _
    rfl
  · rfl

private theorem effect_pack {e : α → ι} {H : Graph α} {G : Graph ι}
    (h : ∀ j k, k ∈ H j → e k ∈ G (e j))
    (M : Model H (fun _ => Fin 2)) (t y : α)
    (ht : ∀ j, e j = e t → j = t) (hy : ∀ j, e j = e y → j = y)
    (x : α → Fin 2) :
    (extendModel h M).effect (e t) (e y) (pack e x) = M.effect t y x := by
  unfold Model.effect
  rw [extend_doJoint h M t ht]
  have hy' : ∀ j ∈ ({y} : Finset α), ∀ k, e k = e j → k = j := by simpa
  have hi : ({e y} : Finset ι) = ({y} : Finset α).image e := by simp
  rw [hi, marg_pack hy']

end

private theorem restriction_binary {α : Type} [Fintype α] [DecidableEq α] {n : ℕ} {G : Graph (Fin n)} {H : Graph α}
    {e : α → Fin n} {O : Finset α}
    (he : ∀ j ∈ O, ∀ k, e k = e j → k = j)
    (h : ∀ j k, k ∈ H j → e k ∈ G (e j))
    (D : Term α) (t y : α) (ht : t ∈ O) (hy : y ∈ O)
    (hsummed : D.summed ⊆ O)
    (hfactors : ∀ p ∈ D.factors, insert p.1 p.2 ⊆ O)
    (hv : ValidAll G (D.map e) (e t) (e y)) :
    Valid H (fun _ => Fin 2) D t y := by
  intro M x
  have eq := valid_of_validAll hv (Space e) (extendModel h M) (pack e x)
  rw [extend_joint h M, eval_pack he _ _ hsummed hfactors,
    effect_pack h M t y (he t ht) (he y hy)] at eq
  exact eq

section

private def score {m : ℕ} (H : Graph (Fin m)) (i : Fin m) (x : Fin m → Fin 2) : ℕ :=
  ∑ j ∈ H i, (x j).val

private def probability {m : ℕ} (H : Graph (Fin m)) (i : Fin m) (x : Fin m → Fin 2) : ℚ :=
  let s := score H i x
  (2 + i.val + 2 * s * s) / (2 * (m : ℚ) * m + m + 3)

private theorem score_le {m : ℕ} (H : Graph (Fin m)) (i : Fin m) (x : Fin m → Fin 2) :
    score H i x ≤ m := by
  unfold score
  calc
    _ ≤ ∑ _j ∈ H i, 1 := by
      apply sum_le_sum
      intro j hj
      have h := (x j).isLt
      omega
    _ ≤ m := by simpa using card_le_univ (H i)

private def testCpt {m : ℕ} (H : Graph (Fin m)) (i : Fin m)
    (x : Fin m → Fin 2) (v : Fin 2) : ℚ :=
  if v = 0 then 1 - probability H i x else probability H i x

private def testModel {m : ℕ} (H : Graph (Fin m)) : RatModel H (fun _ => Fin 2) where
  cpt := testCpt H
  local_ := by
    intro i x x' h
    have eq : score H i x = score H i x' :=
      sum_congr rfl (fun j hj => congrArg Fin.val (h j hj))
    funext v
    simp only [testCpt, probability, eq]
  pos := by
    intro i x v
    have hm : (0 : ℚ) ≤ m := by positivity
    have hi : (i.val : ℚ) < m := by exact_mod_cast i.isLt
    have hs : (score H i x : ℚ) ≤ m := by exact_mod_cast score_le H i x
    have hs0 : (0 : ℚ) ≤ score H i x := by positivity
    have hb : (score H i x : ℚ) * score H i x ≤ (m : ℚ) * m :=
      mul_le_mul hs hs hs0 hm
    have hd : (0 : ℚ) < 2 * (m : ℚ) * m + m + 3 := by positivity
    have h0 : 0 < probability H i x := by
      unfold probability
      positivity
    have h1 : probability H i x < 1 := by
      unfold probability
      apply (div_lt_iff₀ hd).mpr
      nlinarith
    simp only [testCpt]
    split_ifs <;> linarith
  norm := by
    intro i x
    rw [Fin.sum_univ_two]
    simp [testCpt]

private def dagOf {m : ℕ} (edges : List (Fin m × Fin m)) : Graph (Fin m) :=
  fun i => ((edges.filter (fun edge => edge.2 == i)).map Prod.fst).toFinset

private def sumBinary : (m : ℕ) → ((Fin m → Fin 2) → ℚ) → ℚ
  | 0, f => f Fin.elim0
  | m + 1, f => sumBinary m (fun z => f (Fin.cons 0 z)) +
      sumBinary m (fun z => f (Fin.cons 1 z))

private theorem sumBinary_eq (m : ℕ) (f : (Fin m → Fin 2) → ℚ) :
    sumBinary m f = ∑ z, f z := by
  induction m with
  | zero =>
    let u : Unique (Fin 0 → Fin 2) := ⟨⟨Fin.elim0⟩, fun z => by
      funext j
      exact Fin.elim0 j⟩
    exact (@Fintype.sum_unique _ _ _ _ u f).symm
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 2)).sum_comp f,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    exact congrArg₂ (· + ·) (ih _) (ih _)

private def eqOn {m : ℕ} (S : Finset (Fin m)) (z x : Fin m → Fin 2) : Bool :=
  (List.finRange m).all fun j => !decide (j ∈ S) || decide (z j = x j)

private theorem eqOn_iff {m : ℕ} (S : Finset (Fin m)) (z x : Fin m → Fin 2) :
    eqOn S z x = true ↔ ∀ j ∈ S, z j = x j := by
  simp [eqOn, List.all_eq_true, or_iff_not_imp_left]

private def testMarg {m : ℕ} (f : (Fin m → Fin 2) → ℚ)
    (S : Finset (Fin m)) (x : Fin m → Fin 2) : ℚ :=
  sumBinary m fun z => if eqOn S z x then f z else 0

private theorem testMarg_eq {m : ℕ} (f : (Fin m → Fin 2) → ℚ)
    (S : Finset (Fin m)) (x : Fin m → Fin 2) :
    testMarg f S x = marg f S x := by
  rw [testMarg, sumBinary_eq, marg, sum_filter]
  apply sum_congr rfl
  intro z hz
  by_cases h : ∀ j ∈ S, z j = x j <;> simp [eqOn_iff, h]

private def testEval {m : ℕ} (D : Term (Fin m))
    (f : (Fin m → Fin 2) → ℚ) (x : Fin m → Fin 2) : ℚ :=
  sumBinary m fun z =>
    if eqOn (univ \ D.summed) z x then
      (D.factors.map fun p => testMarg f ({p.1} ∪ p.2) z / testMarg f p.2 z).prod
    else 0

private theorem testEval_eq {m : ℕ} (D : Term (Fin m))
    (f : (Fin m → Fin 2) → ℚ) (x : Fin m → Fin 2) :
    testEval D f x = D.eval f x := by
  rw [testEval, sumBinary_eq, Term.eval, sum_filter]
  apply sum_congr rfl
  intro z hz
  by_cases h : ∀ j ∉ D.summed, z j = x j <;>
    simp [eqOn_iff, testMarg_eq, cond, h]

private def testDo {m : ℕ} (H : Graph (Fin m)) (t : Fin m)
    (x z : Fin m → Fin 2) : ℚ :=
  if z t = x t then ∏ i ∈ univ \ {t}, testCpt H i z (z i) else 0

private theorem testDo_eq {m : ℕ} (H : Graph (Fin m)) (t : Fin m)
    (x : Fin m → Fin 2) :
    testDo H t x = (testModel H).doJoint {t} x := by
  funext z
  simp [testDo, RatModel.doJoint, testModel]

private abbrev Pattern := Σ k : ℕ, List (Fin (4 + k) × Fin (4 + k))

private def roles (k : ℕ) : Fin 4 → Fin (4 + k) :=
  Fin.castAdd k

private abbrev Edge := Fin 4 × Fin 4

private structure Obstruction where
  arrows : List Edge
  forks : List Edge

private def obstructions : List Obstruction :=
  [⟨[], [(0, 1)]⟩,
   ⟨[], [(0, 2), (0, 3), (1, 2)]⟩,
   ⟨[], [(0, 3), (1, 3)]⟩,
   ⟨[], [(1, 2), (2, 3)]⟩,
   ⟨[], [(1, 3), (2, 3)]⟩,
   ⟨[(0, 3)], [(1, 3)]⟩,
   ⟨[(1, 0)], []⟩,
   ⟨[(1, 2)], [(0, 2), (0, 3)]⟩,
   ⟨[(1, 2)], [(1, 3)]⟩,
   ⟨[(1, 2)], [(2, 3)]⟩,
   ⟨[(1, 3)], [(0, 3)]⟩,
   ⟨[(1, 3)], [(1, 2)]⟩,
   ⟨[(1, 3)], [(2, 3)]⟩,
   ⟨[(2, 0)], [(1, 2)]⟩,
   ⟨[(2, 1)], [(0, 2)]⟩,
   ⟨[(2, 3)], [(1, 3)]⟩,
   ⟨[(3, 0)], [(0, 2), (1, 2)]⟩,
   ⟨[(3, 2)], [(1, 2)]⟩,
   ⟨[(0, 1), (1, 3)], []⟩,
   ⟨[(0, 3), (1, 3)], []⟩,
   ⟨[(1, 2), (1, 3)], []⟩,
   ⟨[(1, 2), (2, 0)], []⟩,
   ⟨[(1, 3), (2, 1)], []⟩,
   ⟨[(2, 0), (2, 1)], []⟩,
   ⟨[(1, 3), (2, 3)], []⟩,
   ⟨[(1, 2), (3, 0)], [(0, 2)]⟩,
   ⟨[(2, 1), (3, 0)], [(2, 3)]⟩,
   ⟨[(2, 3), (3, 0)], [(1, 2)]⟩,
   ⟨[(0, 3), (3, 1)], []⟩,
   ⟨[(1, 2), (3, 1)], []⟩,
   ⟨[(2, 1), (3, 1)], [(2, 3)]⟩,
   ⟨[(2, 3), (3, 1)], [(1, 2)]⟩,
   ⟨[(1, 2), (3, 2)], []⟩,
   ⟨[(2, 1), (3, 2)], [(0, 3)]⟩,
   ⟨[(2, 1), (3, 2)], [(1, 3)]⟩,
   ⟨[(1, 2), (2, 3), (3, 0)], []⟩,
   ⟨[(2, 1), (2, 3), (3, 0)], []⟩,
   ⟨[(0, 2), (2, 3), (3, 1)], []⟩,
   ⟨[(2, 1), (2, 3), (3, 1)], []⟩,
   ⟨[(2, 1), (3, 0), (3, 2)], []⟩,
   ⟨[(2, 1), (3, 1), (3, 2)], []⟩]

private def Obstruction.present (q : Obstruction) (D L : Fin 4 → Fin 4 → Prop) : Prop :=
  (∀ e ∈ q.arrows, D e.1 e.2) ∧ (∀ e ∈ q.forks, L e.1 e.2)

private def Obstruction.expand (q : Obstruction) : Pattern :=
  let k := q.forks.length
  ⟨k, q.arrows.map (fun e => (roles k e.1, roles k e.2)) ++
    (List.finRange k).flatMap (fun j =>
      [(Fin.natAdd 4 j, roles k q.forks[j].1), (Fin.natAdd 4 j, roles k q.forks[j].2)])⟩

private def listedPatterns : List Pattern := obstructions.map Obstruction.expand

private def discrepancy (p : Pattern) : Prop :=
  let H := dagOf p.2
  let x : Fin (4 + p.1) → Fin 2 := fun _ => 0
  testEval (F.map (roles p.1)) (testModel H).joint x ≠
    testMarg (testDo H (roles p.1 0) x) {roles p.1 1} x

private instance (p : Pattern) : Decidable (discrepancy p) := by
  unfold discrepancy
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private theorem listedDiscrepancy (p : Pattern) (hp : p ∈ listedPatterns) : discrepancy p := by
  have h : listedPatterns.all (fun q => decide (discrepancy q)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem listedInvalid (p : Pattern) (hp : p ∈ listedPatterns) :
    ¬ Valid (dagOf p.2) (fun _ => Fin 2) (F.map (roles p.1))
      (roles p.1 0) (roles p.1 1) := by
  have h := listedDiscrepancy p hp
  unfold discrepancy at h
  simp only [testEval_eq, testMarg_eq, testDo_eq] at h
  exact (testModel (dagOf p.2)).not_valid _ _ _ (fun _ => 0) h

/-- Each listed countermodel refutes validity on any graph containing
its edges, allowing distinct auxiliary sources to occupy the same vertex. -/
theorem excludes_listed_obstructions {n : ℕ} {G : Graph (Fin n)}
    {r : Fin 4 → Fin n} (hv : ValidAll G (F.map r) (r 0) (r 1))
    (p : Pattern) (hp : p ∈ listedPatterns) (e : Fin (4 + p.1) → Fin n)
    (he : ∀ j k, e k = e (roles p.1 j) → k = roles p.1 j)
    (hr : ∀ j, e (roles p.1 j) = r j)
    (hE : ∀ j k, k ∈ dagOf p.2 j → e k ∈ G (e j)) : False := by
  have hterm : (F.map (roles p.1)).map e = F.map r := by
    have heq : e ∘ roles p.1 = r := funext hr
    simp only [Term.map, image_image, List.map_map, Function.comp_def] at *
    rw [← heq]
  have hv' : ValidAll G ((F.map (roles p.1)).map e)
      (e (roles p.1 0)) (e (roles p.1 1)) := by
    rwa [hterm, hr, hr]
  let O := univ.image (roles p.1)
  have he' : ∀ j ∈ O, ∀ k, e k = e j → k = j := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact he i
  have hm (i : Fin 4) : roles p.1 i ∈ O := mem_image_of_mem _ (mem_univ _)
  have hs : (F.map (roles p.1)).summed ⊆ O := by
    simp [F, Term.map, insert_subset_iff, hm]
  have hf : ∀ f ∈ (F.map (roles p.1)).factors, insert f.1 f.2 ⊆ O := by
    intro f hf
    simp only [F, Term.map, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      simp [image_insert, image_empty, insert_subset_iff, hm]
  exact listedInvalid p hp
    (restriction_binary he' hE (F.map (roles p.1)) (roles p.1 0) (roles p.1 1)
      (hm 0) (hm 1) hs hf hv')

end

section

open Filter

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- Each added coordinate copies a predecessor, and ultimately copies an
original coordinate. Each original parent is read at the end of its wire. -/
private structure Wires (α β : Type) where
  source : β → α
  depth : β → ℕ
  prev : β → α ⊕ β
  feed : α → α → α ⊕ β
  prev_source : ∀ b, Sum.elim id source (prev b) = source b
  prev_depth : ∀ b c, prev b = Sum.inr c → depth c < depth b
  feed_source : ∀ i j, Sum.elim id source (feed i j) = j

variable (W : Wires α β) {H : Graph α} (M : Model H (fun _ => Fin 2))

private def readOriginal (z : α ⊕ β → Fin 2) : α → Fin 2 := fun a => z (.inl a)

private def copy (x : α → Fin 2) : α ⊕ β → Fin 2 :=
  Sum.elim x (fun b => x (W.source b))

private def consistent (z : α ⊕ β → Fin 2) : Prop :=
  ∀ b, z (Sum.inr b) = z (W.prev b)

private instance (z : α ⊕ β → Fin 2) : Decidable (consistent W z) := by
  unfold consistent
  infer_instance

private theorem copy_prev (x : α → Fin 2) (b : β) :
    copy W x (W.prev b) = x (W.source b) := by
  rw [show copy W x = x ∘ Sum.elim id W.source by funext i; cases i <;> rfl]
  exact congrArg x (W.prev_source b)

private theorem copy_feed (x : α → Fin 2) (i j : α) :
    copy W x (W.feed i j) = x j := by
  rw [show copy W x = x ∘ Sum.elim id W.source by funext u; cases u <;> rfl]
  exact congrArg x (W.feed_source i j)

private theorem consistent_eq (z : α ⊕ β → Fin 2) :
    consistent W z ↔ copy W (readOriginal z) = z := by
  constructor
  · intro h
    have hcopy (b : β) : z (.inr b) = z (.inl (W.source b)) := by
      induction hd : W.depth b using Nat.strong_induction_on generalizing b with
      | ind d ih =>
        have hs := W.prev_source b
        rw [h b]
        cases hp : W.prev b with
        | inl a =>
          simp only [hp, Sum.elim_inl, id_eq] at hs
          rw [hs]
        | inr c =>
          simp only [hp, Sum.elim_inr] at hs
          rw [ih _ (hd ▸ W.prev_depth b c hp) c rfl, hs]
    funext i
    cases i with
    | inl a => rfl
    | inr b => exact (hcopy b).symm
  · intro h
    rw [← h]
    intro b
    exact (copy_prev W (readOriginal z) b).symm

private def wireGraph (H : Graph α) : Graph (α ⊕ β) :=
  Sum.elim (fun i => (H i).image (W.feed i)) (fun b => {W.prev b})

private noncomputable def noisyTable (p : ℝ)
    (i : α ⊕ β) (z : α ⊕ β → Fin 2) (v : Fin 2) : ℝ :=
  match i with
  | .inl a => M.cpt a (fun j => z (W.feed a j)) v
  | .inr b => if v = z (W.prev b) then 1 - p else p

private noncomputable def noisyModel (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    Model (wireGraph W H) (fun _ => Fin 2) where
  cpt := noisyTable W M p
  local_ := by
    rintro (i | b) z z' h
    · exact M.local_ i _ _ (fun j hj => h _ (mem_image_of_mem _ hj))
    · have e := h (W.prev b) (mem_singleton_self _)
      funext v
      simp only [noisyTable, e]
  pos := by
    rintro (i | b) z v
    · exact M.pos i _ _
    · simp only [noisyTable]
      split_ifs <;> linarith
  norm := by
    rintro (i | b) z
    · exact M.norm i _
    · rcases Fin.eq_zero_or_eq_succ (z (W.prev b)) with h | ⟨j, hj⟩
      · simp [noisyTable, Fin.sum_univ_two, h]
      · have hz : z (W.prev b) = 1 := by fin_cases j; exact hj
        simp [noisyTable, Fin.sum_univ_two, hz]

private noncomputable def wireJoint (p : ℝ) (z : α ⊕ β → Fin 2) : ℝ :=
  ∏ i, noisyTable W M p i z (z i)

private noncomputable def wireDo (p : ℝ) (t : α) (x : α → Fin 2)
    (z : α ⊕ β → Fin 2) : ℝ :=
  if z (.inl t) = x t then
    ∏ i ∈ univ \ {Sum.inl t}, noisyTable W M p i z (z i)
  else 0

private theorem wireJoint_zero (z : α ⊕ β → Fin 2) :
    wireJoint W M 0 z = if consistent W z then M.joint (readOriginal z) else 0 := by
  classical
  by_cases h : consistent W z
  · rw [if_pos h, wireJoint, Fintype.prod_sum_type]
    have hz := (consistent_eq W z).mp h
    have hinl (a : α) :
        noisyTable W M 0 (.inl a) z (z (.inl a)) =
          M.cpt a (readOriginal z) (readOriginal z a) := by
      change M.cpt a (fun j => z (W.feed a j)) _ = _
      congr 1
      funext j
      exact (congrFun hz (W.feed a j)).symm.trans (copy_feed W _ a j)
    simp only [hinl, Model.joint]
    have hr (b : β) : noisyTable W M 0 (.inr b) z (z (.inr b)) = 1 := by
      simp [noisyTable, h b]
    simp [hr]
  · rw [if_neg h]
    obtain ⟨b, hb⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ (Sum.inr b)) (by simp [noisyTable, hb])

private theorem wireDo_zero (t : α) (x : α → Fin 2) (z : α ⊕ β → Fin 2) :
    wireDo W M 0 t x z =
      if consistent W z then M.doJoint {t} x (readOriginal z) else 0 := by
  classical
  by_cases h : consistent W z
  · rw [if_pos h, wireDo, Model.doJoint]
    simp only [mem_singleton, forall_eq, readOriginal]
    split_ifs with ht
    · simp only [sdiff_eq_filter, prod_filter]
      rw [Fintype.prod_sum_type]
      have hz := (consistent_eq W z).mp h
      have hinl (a : α) :
          noisyTable W M 0 (.inl a) z (z (.inl a)) =
            M.cpt a (readOriginal z) (readOriginal z a) := by
        change M.cpt a (fun j => z (W.feed a j)) _ = _
        congr 1
        funext j
        exact (congrFun hz (W.feed a j)).symm.trans (copy_feed W _ a j)
      have hr (b : β) : noisyTable W M 0 (.inr b) z (z (.inr b)) = 1 := by
        simp [noisyTable, h b]
      simp [hinl, hr]
      rfl
    · rfl
  · rw [if_neg h, wireDo]
    split_ifs
    · obtain ⟨b, hb⟩ := not_forall.mp h
      exact prod_eq_zero (i := Sum.inr b) (by simp) (by simp [noisyTable, hb])
    · rfl

private theorem wireMarg_zero (f : (α → Fin 2) → ℝ)
    (S : Finset α) (z : α ⊕ β → Fin 2) :
    marg (fun w => if consistent W w then f (readOriginal w) else 0)
      (S.image Sum.inl) z = marg f S (readOriginal z) := by
  classical
  unfold marg
  rw [← sum_filter]
  apply Finset.sum_bij' (fun w _ => readOriginal w) (fun w _ => copy W w)
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, forall_mem_image] at hw ⊢
    exact hw.1
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, forall_mem_image] at hw ⊢
    refine ⟨hw, (consistent_eq W _).mpr ?_⟩
    rfl
  · intro w hw
    exact (consistent_eq W _).mp (mem_filter.mp hw).2
  · intros
    rfl
  · intros
    rfl

private theorem eval_wire_zero (D : Term α) (x : α → Fin 2) :
    (D.map (Sum.inl : α → α ⊕ β)).eval (wireJoint W M 0) (copy W x) =
      D.eval M.joint x := by
  classical
  unfold Term.eval
  have hl (z : α ⊕ β → Fin 2) :
      (∀ i ∉ (D.map (Sum.inl : α → α ⊕ β)).summed, z i = copy W x i) ↔
        (∀ i ∉ D.summed, z (Sum.inl i) = x i) ∧
          (∀ b, z (Sum.inr b) = x (W.source b)) := by
    constructor
    · intro h
      exact ⟨fun i hi => h _ (by simpa [Term.map] using hi), fun b => h _ (by simp [Term.map])⟩
    · rintro ⟨ha, hb⟩ (i | b) hi
      · exact ha i (by simpa [Term.map] using hi)
      · exact hb b
  apply Finset.sum_bij' (fun z _ => readOriginal z)
    (fun z _ => Sum.elim z (fun b => x (W.source b)))
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, ((hl z).mp (mem_filter.mp hz).2).1⟩
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (hl _).mpr ⟨(mem_filter.mp hz).2, fun _ => rfl⟩⟩
  · intro z hz
    funext i
    cases i with
    | inl i => rfl
    | inr b => exact (((hl z).mp (mem_filter.mp hz).2).2 b).symm
  · intros
    rfl
  · intro z hz
    simp only [Term.map, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro f hf
    have hfun : wireJoint W M 0 =
        fun w => if consistent W w then M.joint (readOriginal w) else 0 :=
      funext (wireJoint_zero W M)
    simp only [cond, hfun]
    rw [show ({Sum.inl f.1} : Finset (α ⊕ β)) = ({f.1} : Finset α).image Sum.inl by simp,
      ← Finset.image_union, wireMarg_zero, wireMarg_zero]

private theorem wireTable_continuous (i : α ⊕ β) (z : α ⊕ β → Fin 2) (v : Fin 2) :
    Continuous (fun p => noisyTable W M p i z v) := by
  cases i with
  | inl a => exact continuous_const
  | inr b =>
    by_cases h : v = z (W.prev b)
    · simp only [noisyTable, if_pos h]
      exact continuous_const.sub continuous_id
    · simp only [noisyTable, if_neg h]
      exact continuous_id

private theorem wireJoint_continuous (z : α ⊕ β → Fin 2) :
    Continuous (fun p => wireJoint W M p z) :=
  continuous_finsetProd _ (fun i _ => wireTable_continuous W M i z (z i))

private theorem wireDo_continuous (t : α) (x : α → Fin 2) (z : α ⊕ β → Fin 2) :
    Continuous (fun p => wireDo W M p t x z) := by
  by_cases h : z (.inl t) = x t
  · simpa only [wireDo, if_pos h] using
      continuous_finsetProd (univ \ {Sum.inl t})
        (fun i _ => wireTable_continuous W M i z (z i))
  · simpa only [wireDo, if_neg h] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))

private theorem wireMarg_continuous {f : ℝ → (α ⊕ β → Fin 2) → ℝ}
    (hf : ∀ z, Continuous (fun p => f p z)) (S : Finset (α ⊕ β)) (z : α ⊕ β → Fin 2) :
    Continuous (fun p => marg (f p) S z) :=
  continuous_finsetSum _ (fun w _ => hf w)

private theorem eval_wire_continuous (D : Term α) (x : α → Fin 2) :
    ContinuousAt (fun p => (D.map (Sum.inl : α → α ⊕ β)).eval
      (wireJoint W M p) (copy W x)) 0 := by
  classical
  unfold ContinuousAt Term.eval
  apply tendsto_finsetSum
  intro z hz
  simp only [Term.map, List.map_map, Function.comp_def]
  apply tendsto_list_prod
  intro f hf
  unfold cond
  refine (wireMarg_continuous (wireJoint_continuous W M) _ _).continuousAt.div
    (wireMarg_continuous (wireJoint_continuous W M) _ _).continuousAt ?_
  have hw : wireJoint W M 0 = fun w => if consistent W w then
      M.joint (readOriginal w) else 0 := funext (wireJoint_zero W M)
  rw [hw, wireMarg_zero]
  have hpos (w : α → Fin 2) : 0 < M.joint w := prod_pos (fun i _ => M.pos i w (w i))
  exact (marg_pos (fun w => (hpos w).le) _ (hpos _)).ne'

private theorem wire_effect_zero (t y : α) (x : α → Fin 2) :
    marg (wireDo W M 0 t x) {Sum.inl y} (copy W x) = M.effect t y x := by
  classical
  have hw : wireDo W M 0 t x = fun w => if consistent W w then
      M.doJoint {t} x (readOriginal w) else 0 := funext (wireDo_zero W M t x)
  rw [hw, show ({Sum.inl y} : Finset (α ⊕ β)) = ({y} : Finset α).image Sum.inl by simp,
    wireMarg_zero]
  rfl

private theorem valid_contract_wires (D : Term α) (t y : α)
    (hv : Valid (wireGraph W H) (fun _ => Fin 2)
      (D.map (Sum.inl : α → α ⊕ β)) (.inl t) (.inl y)) :
    Valid H (fun _ => Fin 2) D t y := by
  intro M x
  let U := nhdsWithin (0 : ℝ) (Set.Ioo 0 1)
  have hclosure : (0 : ℝ) ∈ closure (Set.Ioo 0 1) := by
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    norm_num
  letI : U.NeBot := mem_closure_iff_nhdsWithin_neBot.mp hclosure
  have hEq : (fun p => (D.map (Sum.inl : α → α ⊕ β)).eval
        (wireJoint W M p) (copy W x)) =ᶠ[U]
      (fun p => marg (wireDo W M p t x) {Sum.inl y} (copy W x)) := by
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioo 0 1)] with p hp
    have he := hv (noisyModel W M p hp.1 hp.2) (copy W x)
    have hd : (noisyModel W M p hp.1 hp.2).doJoint {Sum.inl t} (copy W x) =
        wireDo W M p t x := by
      funext z
      simp only [Model.doJoint, wireDo, mem_singleton, forall_eq]
      rfl
    rw [Model.effect, hd] at he
    exact he
  have hL := (eval_wire_continuous W M D x).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioo 0 1))
  have hR := (wireMarg_continuous (wireDo_continuous W M t x)
    {Sum.inl y} (copy W x)).continuousAt.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioo 0 1) (a := (0 : ℝ)))
  have h := tendsto_nhds_unique_of_eventuallyEq hL hR hEq
  simpa only [eval_wire_zero, wire_effect_zero] using h

end

section

variable {ι : Type} [DecidableEq ι]

/-- A directed path with the internal vertices in reverse order. -/
private inductive Chain (G : Graph ι) (O : Finset ι) (u : ι) : List ι → ι → Prop
  | edge {v} : u ∈ G v → Chain G O u [] v
  | step {v w l} : Chain G O u l v → v ∉ O → v ∈ G w → Chain G O u (v :: l) w

private def pathAt (u : ι) (l : List ι) (k : ℕ) : ι :=
  l[k]?.getD u

private theorem chain_head {G : Graph ι} {O : Finset ι} {u v : ι} {l : List ι}
    (h : Chain G O u l v) : pathAt u l 0 ∈ G v := by
  cases h <;> simpa [pathAt]

private theorem chain_steps {G : Graph ι} {O : Finset ι} {u v : ι} {l : List ι}
    (h : Chain G O u l v) (k : ℕ) (hk : k < l.length) :
    pathAt u l (k + 1) ∈ G (pathAt u l k) := by
  induction h generalizing k with
  | edge e => simp at hk
  | @step i j l p ho e ih =>
    cases k with
    | zero => simpa [pathAt] using chain_head p
    | succ k =>
      exact ih k (by simpa using hk)

private theorem chain_hidden {G : Graph ι} {O : Finset ι} {u v : ι} {l : List ι}
    (h : Chain G O u l v) (k : ℕ) (hk : k < l.length) : pathAt u l k ∉ O := by
  induction h generalizing k with
  | edge e => simp at hk
  | @step i j l p ho e ih =>
    cases k with
    | zero => exact ho
    | succ k => exact ih k (by simpa using hk)

end

section

variable {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]

private abbrev WireIndex (L : α × α → List ι) := Σ p : α × α, Fin (L p).length

private def slot (L : α × α → List ι) (p : α × α) (k : ℕ) : α ⊕ WireIndex L :=
  if h : k < (L p).length then .inr ⟨p, ⟨k, h⟩⟩ else .inl p.2

private def pathWires (L : α × α → List ι) : Wires α (WireIndex L) where
  source b := b.1.2
  depth b := (L b.1).length - b.2.val
  prev b := slot L b.1 (b.2.val + 1)
  feed i j := slot L (i, j) 0
  prev_source := by intro ⟨p, k⟩; simp [slot]; split <;> rfl
  prev_depth := by
    rintro ⟨p, k⟩ c hc
    simp only [slot] at hc
    split at hc
    · cases hc
      simp only
      omega
    · simp at hc
  feed_source := by intro i j; simp [slot]; split <;> rfl

private def mapWires (e : α → ι) (L : α × α → List ι) : α ⊕ WireIndex L → ι :=
  Sum.elim e (fun b => pathAt (e b.1.2) (L b.1) b.2.val)

private theorem map_slot (e : α → ι) (L : α × α → List ι) (p : α × α) (k : ℕ) :
    mapWires e L (slot L p k) = pathAt (e p.2) (L p) k := by
  simp only [slot]
  split
  · rfl
  · rename_i hk
    simp [mapWires, pathAt, List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hk)]

private theorem mapWires_edges (e : α → ι) {H : Graph α} {G : Graph ι}
    {O : Finset ι} (L : α × α → List ι)
    (hL : ∀ i j, j ∈ H i → Chain G O (e j) (L (i, j)) (e i))
    (h0 : ∀ i j, j ∉ H i → L (i, j) = []) :
    ∀ i j, j ∈ wireGraph (pathWires L) H i → mapWires e L j ∈ G (mapWires e L i) := by
  rintro (i | ⟨p, k⟩) j hj
  · obtain ⟨v, hv, rfl⟩ := mem_image.mp hj
    change mapWires e L (slot L (i, v) 0) ∈ G (e i)
    rw [map_slot]
    exact chain_head (hL i v hv)
  · have hj' : j = slot L p (k.val + 1) := mem_singleton.mp hj
    rw [hj', map_slot]
    change pathAt (e p.2) (L p) (k.val + 1) ∈ G (pathAt (e p.2) (L p) k.val)
    have hp : p.2 ∈ H p.1 := by
      by_contra h
      have hk := k.isLt
      have habs := congrArg List.length (h0 _ _ h)
      simp only [List.length_nil] at habs
      exact (Nat.not_lt_zero k.val) (Eq.mp (congrArg (fun m => k.val < m) habs) hk)
    exact chain_steps (hL p.1 p.2 hp) _ k.isLt

private theorem mapWires_hidden (e : α → ι) {H : Graph α} {G : Graph ι}
    {O : Finset ι} (L : α × α → List ι)
    (hL : ∀ i j, j ∈ H i → Chain G O (e j) (L (i, j)) (e i))
    (h0 : ∀ i j, j ∉ H i → L (i, j) = []) (b : WireIndex L) :
    mapWires e L (.inr b) ∉ O := by
  obtain ⟨p, k⟩ := b
  have hp : p.2 ∈ H p.1 := by
    by_contra h
    have hk := k.isLt
    have habs := congrArg List.length (h0 _ _ h)
    simp only [List.length_nil] at habs
    exact (Nat.not_lt_zero k.val) (Eq.mp (congrArg (fun m => k.val < m) habs) hk)
  exact chain_hidden (hL p.1 p.2 hp) _ k.isLt

end

private theorem map_map_term {α β γ : Type} [DecidableEq β] [DecidableEq γ]
    (D : Term α) (e : α → β) (f : β → γ) :
    (D.map e).map f = D.map (f ∘ e) := by
  simp [Term.map, Finset.image_image, List.map_map, Function.comp_def]

/-- Validity survives contraction of directed paths whose internal nodes
avoid the variables appearing in the formula and the target. -/
private theorem restriction_along_paths {α : Type} [Fintype α] [DecidableEq α]
    {n : ℕ} {G : Graph (Fin n)} {H : Graph α} {e : α → Fin n} {O : Finset α}
    (he : ∀ j ∈ O, ∀ k, e k = e j → k = j)
    (hE : ∀ i j, j ∈ H i → ∃ l, Chain G (O.image e) (e j) l (e i))
    (D : Term α) (t y : α) (ht : t ∈ O) (hy : y ∈ O)
    (hsummed : D.summed ⊆ O)
    (hfactors : ∀ p ∈ D.factors, insert p.1 p.2 ⊆ O)
    (hv : ValidAll G (D.map e) (e t) (e y)) :
    Valid H (fun _ => Fin 2) D t y := by
  classical
  let L : α × α → List (Fin n) := fun p =>
    if h : p.2 ∈ H p.1 then (hE p.1 p.2 h).choose else []
  have hL (i j : α) (hj : j ∈ H i) : Chain G (O.image e) (e j) (L (i, j)) (e i) := by
    simpa [L, hj] using (hE i j hj).choose_spec
  have h0 (i j : α) (hj : j ∉ H i) : L (i, j) = [] := by simp [L, hj]
  let E := mapWires e L
  let O' := O.image (Sum.inl : α → α ⊕ WireIndex L)
  have he' : ∀ j ∈ O', ∀ k, E k = E j → k = j := by
    intro j hj k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    cases k with
    | inl k => exact congrArg Sum.inl (he i hi k hk)
    | inr k =>
      change mapWires e L (.inr k) = e i at hk
      exact (mapWires_hidden e L hL h0 k (hk.symm ▸ mem_image_of_mem e hi)).elim
  have hs' : (D.map (Sum.inl : α → α ⊕ WireIndex L)).summed ⊆ O' :=
    image_subset_image hsummed
  have hf' : ∀ p ∈ (D.map (Sum.inl : α → α ⊕ WireIndex L)).factors, insert p.1 p.2 ⊆ O' := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    simpa only [image_insert] using (image_subset_image (f := (Sum.inl : α → α ⊕ WireIndex L))
      (hfactors q hq))
  have hv' : ValidAll G ((D.map (Sum.inl : α → α ⊕ WireIndex L)).map E)
      (E (.inl t)) (E (.inl y)) := by
    rw [map_map_term]
    exact hv
  exact valid_contract_wires (pathWires L) D t y
    (restriction_binary he' (mapWires_edges e L hL h0) _ _ _
      (mem_image_of_mem _ ht) (mem_image_of_mem _ hy) hs' hf' hv')

section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem chain_prepend {G : Graph ι} {O : Finset ι} {u v w : ι} {l : List ι}
    (h : Chain G O v l w) (hu : u ∈ G v) (hv : v ∉ O) :
    Chain G O u (l ++ [v]) w := by
  induction h with
  | edge e => exact .step (.edge hu) hv e
  | step p ho e ih => exact .step ih ho e

private theorem chain_mono {G H : Graph ι} {O : Finset ι} {u v : ι} {l : List ι}
    (h : Chain G O u l v) (hsub : G.Sub H) : Chain H O u l v := by
  induction h with
  | edge e => exact .edge (hsub _ e)
  | step p ho e ih => exact .step ih ho (hsub _ e)

private theorem chain_rank {G : Graph ι} {O : Finset ι} {u v : ι} {l : List ι}
    (h : Chain G O u l v) {rank : ι → ℕ}
    (hr : ∀ i, ∀ j ∈ G i, rank j < rank i) : rank u < rank v := by
  induction h with
  | edge e => exact hr _ _ e
  | step p ho e ih => exact ih.trans (hr _ _ e)

private theorem chain_first {G : Graph ι} {O : Finset ι} {u v : ι} {l : List ι}
    (h : Chain G O u l v) : ∃ w, u ∈ G w := by
  induction h with
  | edge e => exact ⟨_, e⟩
  | step p ho e ih => exact ih

variable (G : Graph ι) (r : Fin 4 → ι)

private def observed : Finset ι := univ.image r

private def directed (i j : Fin 4) : Prop :=
  ∃ l, Chain G (observed r) (r i) l (r j)

private def forked (i j : Fin 4) : Prop :=
  ∃ u ∉ observed r, ∃ l l', Chain G (observed r) u l (r i) ∧
    Chain G (observed r) u l' (r j)

/-- A vertex either is the specified role or reaches it along a path with
only unbound vertices before the role. -/
private def reachesRole (v : ι) (j : Fin 4) : Prop :=
  v = r j ∨ v ∉ observed r ∧ ∃ l, Chain G (observed r) v l (r j)

private theorem reachesRole_prepend {u v : ι} {j : Fin 4} (h : reachesRole G r v j)
    (hu : u ∈ G v) : ∃ l, Chain G (observed r) u l (r j) := by
  rcases h with rfl | ⟨hv, l, hl⟩
  · exact ⟨[], .edge hu⟩
  · exact ⟨_, chain_prepend hl hu hv⟩

private theorem ancestor_roles {A : Fin 4 → Prop} {S : Finset (Fin 4)}
    (hS : ∀ i ∈ S, A i)
    (hD : ∀ i j, directed G r i j → A j → A i) {v : ι}
    (hv : v ∈ ancestors G (S.image r)) :
    ∃ i, A i ∧ reachesRole G r v i := by
  unfold ancestors at hv
  generalize Fintype.card ι = m at hv
  induction m generalizing v with
  | zero =>
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact ⟨i, hS i hi, Or.inl rfl⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply', addParents, mem_union] at hv
    rcases hv with hv | hv
    · exact ih hv
    · obtain ⟨u, hu, huv⟩ := (mem_filter.mp hv).2
      obtain ⟨i, hi, hui⟩ := ih hu
      obtain ⟨l, hl⟩ := reachesRole_prepend G r hui huv
      by_cases hO : v ∈ observed r
      · obtain ⟨j, _, rfl⟩ := mem_image.mp hO
        exact ⟨j, hD _ _ ⟨l, hl⟩ hi, Or.inl rfl⟩
      · exact ⟨i, hi, Or.inr ⟨hO, l, hl⟩⟩

private theorem role_ancestor {A : Fin 4 → Prop} {S : Finset (Fin 4)}
    (hr : Function.Injective r) (hS : ∀ i ∈ S, A i)
    (hD : ∀ i j, directed G r i j → A j → A i)
    {i : Fin 4} (h : r i ∈ ancestors G (S.image r)) : A i := by
  obtain ⟨j, hj, he⟩ := ancestor_roles G r hS hD h
  rcases he with he | ⟨he, _⟩
  · rwa [hr he]
  · exact (he (mem_image_of_mem r (mem_univ i))).elim

private abbrev Port := Fin 4 ⊕ Fin 4

private def outPort (i : Fin 4) : Port := .inl i

private def inPort (i : Fin 4) : Port := .inr i

private def representative (v : ι) (i : Fin 4) : Port :=
  if v = r i then outPort i else inPort i

private theorem parent_to_port {A : Fin 4 → Prop} {S : Finset (Fin 4)}
    {Q : Port → Port → Prop}
    (hRefl : ∀ p, Q p p)
    (hJ : ∀ i, A i → i ∉ S → Q (outPort i) (inPort i))
    (hD : ∀ i j, A i → A j → i ∉ S → directed G r i j → Q (outPort i) (inPort j))
    (hB : ∀ i j, A i → A j → forked G r i j → Q (inPort i) (inPort j))
    {u v : ι} {i j : Fin 4} (hi : A i) (hj : A j)
    (hu : reachesRole G r u i) (hv : reachesRole G r v j)
    (huS : u ∉ S.image r) (he : u ∈ G v) :
    Q (representative r u i) (inPort j) := by
  obtain ⟨l, hl⟩ := reachesRole_prepend G r hv he
  rcases hu with rfl | ⟨huO, m, hm⟩
  · have hiS : i ∉ S := fun h => huS (mem_image_of_mem r h)
    by_cases h : i = j
    · subst j
      simpa [representative] using (hJ i hi hiS)
    · simpa [representative] using (hD i j hi hj hiS ⟨l, hl⟩)
  · have hn : u ≠ r i := fun h => huO (h ▸ mem_image_of_mem r (mem_univ i))
    by_cases h : i = j
    · subst j
      simpa [representative, hn] using (hRefl (inPort i))
    · simpa [representative, hn] using (hB i j hi hj ⟨u, huO, m, l, hm, hl⟩)

private theorem port_to_representative {A : Fin 4 → Prop} {S : Finset (Fin 4)}
    {Q : Port → Port → Prop} (hRefl : ∀ p, Q p p) (hSymm : Symmetric Q)
    (hJ : ∀ i, A i → i ∉ S → Q (outPort i) (inPort i))
    {v : ι} {i : Fin 4} (hi : A i) (hv : v ∉ S.image r) :
    Q (inPort i) (representative r v i) := by
  by_cases h : v = r i
  · subst v
    have hiS : i ∉ S := fun he => hv (mem_image_of_mem r he)
    simpa [representative] using (hSymm (hJ i hi hiS))
  · simpa [representative, h] using (hRefl (inPort i))

private theorem projected_dsep {x y : Fin 4} {S : Finset (Fin 4)}
    (hr : Function.Injective r) (hx : x ∉ S) (hy : y ∉ S)
    {A : Fin 4 → Prop} {Q : Port → Port → Prop}
    (hRefl : ∀ p, Q p p) (hSymm : Symmetric Q) (hTrans : ∀ ⦃a b c⦄, Q a b → Q b c → Q a c)
    (hA : ∀ i ∈ insert x (insert y S), A i)
    (hAnc : ∀ i j, directed G r i j → A j → A i)
    (hJ : ∀ i, A i → i ∉ S → Q (outPort i) (inPort i))
    (hD : ∀ i j, A i → A j → i ∉ S → directed G r i j → Q (outPort i) (inPort j))
    (hB : ∀ i j, A i → A j → forked G r i j → Q (inPort i) (inPort j))
    (hXY : ¬ Q (outPort x) (outPort y)) :
    DSep G {r x} {r y} (S.image r) := by
  let U := ancestors G ((insert x (insert y S)).image r)
  have prep (v : ι) (hv : v ∈ U) : ∃ i, A i ∧ reachesRole G r v i :=
    ancestor_roles G r hA hAnc hv
  have connector {u v : ι} (h : moralAdj G U u v)
      (huS : u ∉ S.image r) (hvS : v ∉ S.image r)
      {i j : Fin 4} (hi : A i) (hj : A j)
      (hu : reachesRole G r u i) (hv : reachesRole G r v j) :
      Q (representative r u i) (representative r v j) := by
    rcases h.2.2 with he | he | ⟨w, hw, huw, hvw⟩
    · exact hSymm (hTrans (parent_to_port G r hRefl hJ hD hB hj hi hv hu hvS he)
        (port_to_representative r hRefl hSymm hJ hi huS))
    · exact hTrans (parent_to_port G r hRefl hJ hD hB hi hj hu hv huS he)
        (port_to_representative r hRefl hSymm hJ hj hvS)
    · obtain ⟨k, hk, hkw⟩ := prep w hw
      exact hTrans (parent_to_port G r hRefl hJ hD hB hi hk hu hkw huS huw)
        (hSymm (parent_to_port G r hRefl hJ hD hB hj hk hv hkw hvS hvw))
  have reach (a : Fin 4) (k : ℕ) (v : ι)
      (hv : v ∈ (addNeighbours G U (S.image r))^[k] ({r a} \ S.image r)) :
      v ∉ S.image r ∧ ∀ j, A j → reachesRole G r v j →
        Q (outPort a) (representative r v j) := by
    induction k generalizing v with
    | zero =>
      obtain ⟨hv, hn⟩ := mem_sdiff.mp hv
      obtain rfl := mem_singleton.mp hv
      refine ⟨hn, fun j hj h => ?_⟩
      rcases h with h | ⟨h, _⟩
      · obtain rfl := hr h
        simpa [representative] using (hRefl (outPort a))
      · exact (h (mem_image_of_mem r (mem_univ a))).elim
    | succ k ih =>
      rw [Function.iterate_succ_apply', addNeighbours, mem_union] at hv
      rcases hv with hv | hv
      · exact ih _ hv
      · obtain ⟨hvS, u, hu, huv⟩ := (mem_filter.mp hv).2
        obtain ⟨huS, huu⟩ := ih _ hu
        obtain ⟨i, hi, hui⟩ := prep u huv.1
        exact ⟨hvS, fun j hj hvj => hTrans (huu i hi hui) (connector huv huS hvS hi hj hui hvj)⟩
  have hU : {r x} ∪ {r y} ∪ S.image r = (insert x (insert y S)).image r := by
    simp [Finset.union_assoc]
  have hDir (a b : Fin 4)
      (he : {r a} ∪ {r b} ∪ S.image r = (insert x (insert y S)).image r)
      (hb : A b) (hn : ¬ Q (outPort a) (outPort b)) :
      DSepDir G {r a} {r b} (S.image r) := by
    unfold DSepDir
    rw [he]
    refine Finset.disjoint_left.mpr (fun v hv hvb => ?_)
    obtain rfl := mem_singleton.mp (mem_sdiff.mp hvb).1
    exact hn (by simpa [representative] using (reach a _ _ hv).2 b hb (Or.inl rfl))
  exact ⟨hDir x y hU (hA y (by simp)) hXY,
    hDir y x (by rw [Finset.union_comm ({r y} : Finset ι) {r x}, hU])
      (hA x (by simp)) (fun h => hXY (hSymm h))⟩

end

section

private def close {α : Type} : List α → (α → α → Prop) → α → α → Prop
  | [], R => R
  | p :: ps, R => fun i j => close ps R i j ∨ close ps R i p ∧ close ps R p j

private theorem close_base {α : Type} (l : List α) {R : α → α → Prop}
    {i j : α} (h : R i j) : close l R i j := by
  induction l with
  | nil => exact h
  | cons a l ih => exact Or.inl ih

private theorem close_symm {α : Type} (l : List α) {R : α → α → Prop}
    (h : Symmetric R) : Symmetric (close l R) := by
  induction l with
  | nil => exact h
  | cons p ps ih =>
    intro i j e
    rcases e with e | ⟨e₁, e₂⟩
    · exact Or.inl (ih e)
    · exact Or.inr ⟨ih e₂, ih e₁⟩

private theorem close_pivot {α : Type} (l : List α) {R : α → α → Prop}
    {p : α} (hp : p ∈ l) {i j : α}
    (hi : close l R i p) (hj : close l R p j) : close l R i j := by
  induction l generalizing i j with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hp
    · rcases hi with a | ⟨a, _⟩ <;> rcases hj with b | ⟨_, b⟩ <;> exact Or.inr ⟨a, b⟩
    · rcases hi with a | ⟨a, b⟩ <;> rcases hj with c | ⟨c, d⟩
      · exact Or.inl (ih hp a c)
      · exact Or.inr ⟨ih hp a c, d⟩
      · exact Or.inr ⟨a, ih hp b c⟩
      · exact Or.inr ⟨a, d⟩

private def roleClosure (D : Fin 4 → Fin 4 → Prop) : Fin 4 → Fin 4 → Prop :=
  close [0, 1, 2, 3] (fun i j => i = j ∨ D i j)

private theorem roleClosure_refl (D : Fin 4 → Fin 4 → Prop) : ∀ i, roleClosure D i i :=
  fun _ => close_base _ (Or.inl rfl)

private theorem roleClosure_trans (D : Fin 4 → Fin 4 → Prop) : ∀ ⦃i p j⦄, roleClosure D i p → roleClosure D p j → roleClosure D i j := by
  intro i p j hi hj
  apply close_pivot _ _ hi hj
  fin_cases p <;> decide

private theorem roleClosure_symm (D : Fin 4 → Fin 4 → Prop) (hD : Symmetric D) :
    Symmetric (roleClosure D) :=
  close_symm _ (fun {_ _} h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr (hD e)))

private def cutDir (D : Fin 4 → Fin 4 → Prop) (K : Finset (Fin 4)) (i j : Fin 4) : Prop :=
  i ∉ K ∧ D i j

private def ancestorOf (D : Fin 4 → Fin 4 → Prop) (x y : Fin 4)
    (S : Finset (Fin 4)) (i : Fin 4) : Prop :=
  roleClosure D i x ∨ roleClosure D i y ∨ ∃ j ∈ S, roleClosure D i j

private def portLink (D L : Fin 4 → Fin 4 → Prop) (x y : Fin 4)
    (S : Finset (Fin 4)) (i j : Fin 4) : Prop :=
  ancestorOf D x y S i ∧ ancestorOf D x y S j ∧
    ((i ∉ S ∧ D i j) ∨ (j ∉ S ∧ D j i) ∨ L i j ∨ L j i)

private def projSep (D L : Fin 4 → Fin 4 → Prop) (x y : Fin 4) (S : Finset (Fin 4)) : Prop :=
  ¬ roleClosure (portLink D L x y S) x y

private def projCriterion (D L : Fin 4 → Fin 4 → Prop) : Prop :=
  (projSep (cutDir D {0}) L 0 1 ∅ ∧ projSep D L 1 3 {2, 0}) ∨
  ((¬ roleClosure D 0 3) ∧ projSep (cutDir D {0}) L 0 1 {3} ∧
    (projSep D L 2 3 {0} ∨ projSep D L 1 2 {3, 0}))

private theorem projSep_sound {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {r : Fin 4 → ι} {D L : Fin 4 → Fin 4 → Prop}
    (hr : Function.Injective r)
    (hD : ∀ i j, directed G r i j → D i j)
    (hL : ∀ i j, forked G r i j → L i j)
    {x y : Fin 4} {S : Finset (Fin 4)} (hx : x ∉ S) (hy : y ∉ S)
    (h : projSep D L x y S) : DSep G {r x} {r y} (S.image r) := by
  let E := portLink D L x y S
  let role : Port → Fin 4 := Sum.elim id id
  let Q : Port → Port → Prop := fun i j => roleClosure E (role i) (role j)
  have hs : Symmetric E := by
    intro i j
    unfold E portLink
    tauto
  apply projected_dsep G r hr hx hy (A := ancestorOf D x y S) (Q := Q)
    (fun i => roleClosure_refl E (role i)) (fun {_ _} e => roleClosure_symm E hs e)
    (fun {_ _ _} a b => roleClosure_trans E a b) _ _ (fun i _ _ => roleClosure_refl E i) _ _ h
  · intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact Or.inl (roleClosure_refl D _)
    · rcases mem_insert.mp hi with rfl | hi
      · exact Or.inr (Or.inl (roleClosure_refl D _))
      · exact Or.inr (Or.inr ⟨i, hi, roleClosure_refl D _⟩)
  · intro i j he hj
    have he' : roleClosure D i j := close_base _ (Or.inr (hD _ _ he))
    rcases hj with hj | hj | ⟨k, hk, hj⟩
    · exact Or.inl (roleClosure_trans D he' hj)
    · exact Or.inr (Or.inl (roleClosure_trans D he' hj))
    · exact Or.inr (Or.inr ⟨k, hk, roleClosure_trans D he' hj⟩)
  · exact fun i j hi hj hs' he =>
      close_base _ (Or.inr ⟨hi, hj, Or.inl ⟨hs', hD i j he⟩⟩)
  · exact fun i j hi hj he => close_base _ (Or.inr ⟨hi, hj, Or.inr (Or.inr (Or.inl (hL i j he)))⟩)

private theorem directed_under {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (r : Fin 4 → ι) (K : Finset (Fin 4))
    {i j : Fin 4} (h : directed (under G (K.image r)) r i j) :
    cutDir (directed G r) K i j := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨v, hv⟩ := chain_first hl
  exact ⟨fun hi => (mem_sdiff.mp hv).2 (mem_image_of_mem r hi),
    ⟨l, chain_mono hl (fun _ _ h => (mem_sdiff.mp h).1)⟩⟩

private theorem forked_under {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (r : Fin 4 → ι) (K : Finset (Fin 4))
    {i j : Fin 4} (h : forked (under G (K.image r)) r i j) : forked G r i j := by
  obtain ⟨u, hu, l, l', h₁, h₂⟩ := h
  exact ⟨u, hu, l, l', chain_mono h₁ (fun _ _ h => (mem_sdiff.mp h).1),
    chain_mono h₂ (fun _ _ h => (mem_sdiff.mp h).1)⟩

private theorem criterion_of_proj {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (r : Fin 4 → ι) (hr : Function.Injective r)
    (hc : projCriterion (directed G r) (forked G r)) : C.Holds G r := by
  have sep₁ {i j : Fin 4} {S : Finset (Fin 4)} (hi : i ∉ S) (hj : j ∉ S)
      (h : projSep (directed G r) (forked G r) i j S) : DSep G {r i} {r j} (S.image r) :=
    projSep_sound hr (fun _ _ h => h) (fun _ _ h => h) hi hj h
  have sep₂ {S : Finset (Fin 4)} (h0 : 0 ∉ S) (h1 : 1 ∉ S)
      (h : projSep (cutDir (directed G r) {0}) (forked G r) 0 1 S) :
      DSep (under G {r 0}) {r 0} {r 1} (S.image r) := by
    simpa only [image_singleton] using
      (projSep_sound (G := under G (({0} : Finset (Fin 4)).image r)) hr
        (fun _ _ h => directed_under G r {0} h) (fun _ _ h => forked_under G r {0} h) h0 h1 h)
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty,
    LawfulSingleton.insert_empty_eq]
  have hant (h : ¬ roleClosure (directed G r) 0 3) : r 0 ∉ ancestors G {r 3} := by
    intro he
    apply h
    apply role_ancestor G r hr (S := {3}) (A := fun i => roleClosure (directed G r) i 3)
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact roleClosure_refl _ _
    · exact fun i j h => roleClosure_trans _ (close_base _ (Or.inr h))
    · simpa only [image_singleton] using he
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2, h3 | h3⟩
  · exact Or.inl ⟨by simpa using sep₂ (S := ∅) (by decide) (by decide) h1,
      by simpa using sep₁ (S := {2, 0}) (by decide) (by decide) h2⟩
  · exact Or.inr (Or.inl ⟨hant h1, by simpa using sep₂ (S := {3}) (by decide) (by decide) h2,
      by simpa using sep₁ (S := {0}) (by decide) (by decide) h3⟩)
  · exact Or.inr (Or.inr ⟨hant h1, by simpa using sep₂ (S := {3}) (by decide) (by decide) h2,
      by simpa using sep₁ (S := {3, 0}) (by decide) (by decide) h3⟩)

end

private theorem no_obstruction {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
    (hr : Function.Injective r) (hv : ValidAll G (F.map r) (r 0) (r 1))
    (q : Obstruction) (hq : q ∈ obstructions) :
    ¬ q.present (directed G r) (forked G r) := by
  classical
  intro hp
  let k := q.forks.length
  let p := q.expand
  let edges : List (Fin (4 + k) × Fin (4 + k)) := p.2
  have hf (j : Fin k) : forked G r q.forks[j].1 q.forks[j].2 :=
    hp.2 _ (List.getElem_mem j.isLt)
  let source (j : Fin k) := (hf j).choose
  let e : Fin (4 + k) → Fin n := Fin.addCases r source
  have he (i : Fin 4) : e (roles k i) = r i := Fin.addCases_left i
  have he' (i : Fin k) : e (Fin.natAdd 4 i) = source i := Fin.addCases_right i
  let O := univ.image (roles k)
  have hO : O.image e = observed r := by
    change (univ.image (roles k)).image e = univ.image r
    rw [Finset.image_image, show e ∘ roles k = r from funext he]
  have huniq (i : Fin 4) (j : Fin (4 + k)) :
      e j = e (roles k i) → j = roles k i := by
    refine Fin.addCases (fun j h => ?_) (fun j h => ?_) j
    · change e (roles k j) = e (roles k i) at h
      rw [he, he] at h
      exact congrArg (roles k) (hr h)
    · rw [he', he] at h
      have hh : source j ∉ observed r := (hf j).choose_spec.1
      exact (hh (h.symm ▸ mem_image_of_mem r (mem_univ i))).elim
  have hE : ∀ i j : Fin (4 + k), j ∈ dagOf edges i → ∃ l, Chain G (O.image e) (e j) l (e i) := by
    intro i j hj
    have hm : (j, i) ∈ edges := by
      obtain ⟨ei, hei, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
      obtain ⟨hei, hi⟩ := List.mem_filter.mp hei
      have hi' : ei.2 = i := beq_iff_eq.mp hi
      rwa [← hi', Prod.eta]
    rw [hO]
    change (j, i) ∈ q.arrows.map _ ++ (List.finRange k).flatMap _ at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨ed, hed, ee⟩ := List.mem_map.mp hm
      have h₁ := congrArg Prod.fst ee
      have h₂ := congrArg Prod.snd ee
      change roles k ed.1 = j at h₁
      change roles k ed.2 = i at h₂
      rw [← h₁, ← h₂, he, he]
      exact hp.1 ed hed
    · obtain ⟨f, _, hm⟩ := List.mem_flatMap.mp hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      obtain ⟨_, l, l', h₁, h₂⟩ := (hf f).choose_spec
      rcases hm with hm | hm
      · have hs := congrArg Prod.fst hm
        have hd := congrArg Prod.snd hm
        change j = Fin.natAdd 4 f at hs
        change i = roles k q.forks[f].1 at hd
        rw [hs, hd, he', he]
        exact ⟨l, h₁⟩
      · have hs := congrArg Prod.fst hm
        have hd := congrArg Prod.snd hm
        change j = Fin.natAdd 4 f at hs
        change i = roles k q.forks[f].2 at hd
        rw [hs, hd, he', he]
        exact ⟨l', h₂⟩
  have huniq' : ∀ j ∈ O, ∀ a, e a = e j → a = j := by
    intro j hj
    obtain ⟨i, _, rfl⟩ := mem_image.mp hj
    exact huniq i
  have hmem (i : Fin 4) : roles k i ∈ O := mem_image_of_mem _ (mem_univ _)
  have hs : (F.map (roles k)).summed ⊆ O := by
    simp [F, Term.map, insert_subset_iff, hmem]
  have hf' : ∀ f ∈ (F.map (roles k)).factors, insert f.1 f.2 ⊆ O := by
    intro f hf
    simp only [F, Term.map, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;>
      simp [image_insert, image_empty, insert_subset_iff, hmem]
  have hv' : ValidAll G ((F.map (roles k)).map e) (e (roles k 0)) (e (roles k 1)) := by
    rwa [map_map_term, show e ∘ roles k = r by exact funext he, he, he]
  exact listedInvalid p (List.mem_map.mpr ⟨q, hq, rfl⟩) (restriction_along_paths
    huniq' hE _ _ _ (hmem 0) (hmem 1) hs hf' hv')

private def orderedFork (L : Fin 4 → Fin 4 → Prop) (i j : Fin 4) : Prop :=
  if i.val ≤ j.val then L i j else L j i

private theorem roleClosure_self (D : Fin 4 → Fin 4 → Prop) (i : Fin 4) :
    roleClosure D i i ↔ True := iff_true_intro (roleClosure_refl D i)

private theorem roleClosure_01 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 0 1 ↔
      D 0 1 ∨ (D 0 2 ∧ D 2 1) ∨ (D 0 3 ∧ D 3 1) ∨
        (D 0 2 ∧ D 2 3 ∧ D 3 1) ∨ (D 0 3 ∧ D 3 2 ∧ D 2 1) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem roleClosure_02 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 0 2 ↔
      D 0 2 ∨ (D 0 1 ∧ D 1 2) ∨ (D 0 3 ∧ D 3 2) ∨
        (D 0 1 ∧ D 1 3 ∧ D 3 2) ∨ (D 0 3 ∧ D 3 1 ∧ D 1 2) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem roleClosure_03 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 0 3 ↔
      D 0 3 ∨ (D 0 1 ∧ D 1 3) ∨ (D 0 2 ∧ D 2 3) ∨
        (D 0 1 ∧ D 1 2 ∧ D 2 3) ∨ (D 0 2 ∧ D 2 1 ∧ D 1 3) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem roleClosure_10 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 1 0 ↔
      D 1 0 ∨ (D 1 2 ∧ D 2 0) ∨ (D 1 3 ∧ D 3 0) ∨
        (D 1 2 ∧ D 2 3 ∧ D 3 0) ∨ (D 1 3 ∧ D 3 2 ∧ D 2 0) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem roleClosure_12 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 1 2 ↔
      D 1 2 ∨ (D 1 0 ∧ D 0 2) ∨ (D 1 3 ∧ D 3 2) ∨
        (D 1 0 ∧ D 0 3 ∧ D 3 2) ∨ (D 1 3 ∧ D 3 0 ∧ D 0 2) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem roleClosure_13 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 1 3 ↔
      D 1 3 ∨ (D 1 0 ∧ D 0 3) ∨ (D 1 2 ∧ D 2 3) ∨
        (D 1 0 ∧ D 0 2 ∧ D 2 3) ∨ (D 1 2 ∧ D 2 0 ∧ D 0 3) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem roleClosure_20 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 2 0 ↔
      D 2 0 ∨ (D 2 1 ∧ D 1 0) ∨ (D 2 3 ∧ D 3 0) ∨
        (D 2 1 ∧ D 1 3 ∧ D 3 0) ∨ (D 2 3 ∧ D 3 1 ∧ D 1 0) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem roleClosure_21 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 2 1 ↔
      D 2 1 ∨ (D 2 0 ∧ D 0 1) ∨ (D 2 3 ∧ D 3 1) ∨
        (D 2 0 ∧ D 0 3 ∧ D 3 1) ∨ (D 2 3 ∧ D 3 0 ∧ D 0 1) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem roleClosure_23 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 2 3 ↔
      D 2 3 ∨ (D 2 0 ∧ D 0 3) ∨ (D 2 1 ∧ D 1 3) ∨
        (D 2 0 ∧ D 0 1 ∧ D 1 3) ∨ (D 2 1 ∧ D 1 0 ∧ D 0 3) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem roleClosure_30 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 3 0 ↔
      D 3 0 ∨ (D 3 1 ∧ D 1 0) ∨ (D 3 2 ∧ D 2 0) ∨
        (D 3 1 ∧ D 1 2 ∧ D 2 0) ∨ (D 3 2 ∧ D 2 1 ∧ D 1 0) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem roleClosure_31 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 3 1 ↔
      D 3 1 ∨ (D 3 0 ∧ D 0 1) ∨ (D 3 2 ∧ D 2 1) ∨
        (D 3 0 ∧ D 0 2 ∧ D 2 1) ∨ (D 3 2 ∧ D 2 0 ∧ D 0 1) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem roleClosure_32 (D : Fin 4 → Fin 4 → Prop) :
    roleClosure D 3 2 ↔
      D 3 2 ∨ (D 3 0 ∧ D 0 2) ∨ (D 3 1 ∧ D 1 2) ∨
        (D 3 0 ∧ D 0 1 ∧ D 1 2) ∨ (D 3 1 ∧ D 1 0 ∧ D 0 2) := by
  simp [roleClosure, close, Fin.reduceFinMk, Fin.reduceEq]
  itauto!

private theorem obstruction_complete (D L : Fin 4 → Fin 4 → Prop)
    (h : ∀ q ∈ obstructions, ¬ q.present D L) : projCriterion D (orderedFork L) := by
  simp only [obstructions, Obstruction.present, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true, true_and, Prod.fst, Prod.snd] at h
  simp [projCriterion, projSep, roleClosure_self, roleClosure_01, roleClosure_02,
    roleClosure_03, roleClosure_10, roleClosure_12, roleClosure_13, roleClosure_20,
    roleClosure_21, roleClosure_23, roleClosure_30, roleClosure_31, roleClosure_32, portLink,
    ancestorOf, cutDir, orderedFork, Finset.exists_mem_insert, Fin.reduceFinMk,
    Fin.reduceEq, Fin.reduceLE]
  grind (splits := 30) only

private theorem ordered_forks {ι : Type} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (r : Fin 4 → ι) : orderedFork (forked G r) = forked G r := by
  have hs {i j : Fin 4} (h : forked G r i j) : forked G r j i := by
    obtain ⟨u, hu, l, l', hl, hl'⟩ := h
    exact ⟨u, hu, l', l, hl', hl⟩
  funext i j
  unfold orderedFork
  split
  · rfl
  · exact propext ⟨hs, hs⟩

theorem necessary : Necessary F C := by
  intro n G _ r hr hv
  apply criterion_of_proj G r hr
  rw [← ordered_forks G r]
  exact obstruction_complete (directed G r) (forked G r) (no_obstruction hr hv)

end IdTheory.Discovered.Shape12

example : IdTheory.Necessary IdTheory.Discovered.Shape12.F IdTheory.Discovered.Shape12.C :=
  IdTheory.Discovered.Shape12.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape12.F IdTheory.Discovered.Shape12.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape12.necessary

#print axioms IdTheory.Discovered.Shape12.necessary
