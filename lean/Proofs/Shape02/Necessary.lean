import IdTheory
import Mathlib.Topology.Instances.Real.Lemmas

namespace IdTheory.Discovered.Shape02

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b) P(b | t) P(y | a, b, t). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {3}), (3, {0}), (1, {0, 2, 3})] }

/-- The criterion: ((({Y} ⊥ {T} | {} in G[under T]) ∧ ({A} ⊥ {T} | {B} in G)) ∨ (({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G)) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({B} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {T} | {A, B} in G[under T]) ∧ (({A} ⊥ {T} | {B} in G) ∨ (¬(T ∈ An(B) in G) ∧ ({A} ⊥ {T} | {B} in G[bar T]))) ∧ ({Y} ⊥ {B} | {T} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [2] [0] [3])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[], [0]⟩ [3] [0] []))) (.and (.dsep ⟨[], [0]⟩ [1] [0] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[0], []⟩ [2] [0] [3]))) (.dsep ⟨[0], []⟩ [1] [3] [0]))))))
noncomputable section

private theorem continuousAtSum {I : Type*} {s : Finset I}
    {f : I → ℝ → ℝ} {p : ℝ} (h : ∀ i ∈ s, ContinuousAt (f i) p) :
    ContinuousAt (fun u => ∑ i ∈ s, f i u) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : ℝ => (0 : ℝ)) p)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

private theorem continuousAtListProd {I : Type*} {s : List I}
    {f : I → ℝ → ℝ} {p : ℝ} (h : ∀ i ∈ s, ContinuousAt (f i) p) :
    ContinuousAt (fun u => (s.map fun i => f i u).prod) p := by
  induction s with
  | nil => exact continuousAt_const
  | cons i s ih =>
    exact (h i List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem not_valid_of_nonnegative_cpt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    {G : Graph ι} (F' : Term ι) (t y : ι) (x : ∀ i, V i)
    (cpt : ∀ i, (∀ j, V j) → V i → ℝ)
    (hloc : ∀ i z z', (∀ j ∈ G i, z j = z' j) → cpt i z = cpt i z')
    (hzero : ∀ i z v, 0 ≤ cpt i z v)
    (hnorm : ∀ i z, ∑ v, cpt i z v = 1)
    (hden : ∀ z f, f ∈ F'.factors →
      marg (fun w => ∏ i, cpt i w (w i)) f.2 z ≠ 0)
    (hne : F'.eval (fun z => ∏ i, cpt i z (z i)) x ≠
      marg (fun z => if z t = x t then ∏ i ∈ univ.erase t, cpt i z (z i) else 0)
        {y} x) :
    ¬ Valid G V F' t y := by
  classical
  intro hv
  let weight (u : ℝ) (i : ι) (z : ∀ j, V j) (v : V i) : ℝ :=
    (1 - u) * cpt i z v + u * (Fintype.card (V i) : ℝ)⁻¹
  have w0 (i : ι) (z : ∀ j, V j) (v : V i) : weight 0 i z v = cpt i z v := by
    simp [weight]
  have wc (i : ι) (z : ∀ j, V j) (v : V i) : Continuous (fun u => weight u i z v) :=
    ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  let J (u : ℝ) (z : ∀ j, V j) := ∏ i, weight u i z (z i)
  let D (u : ℝ) (z : ∀ j, V j) :=
    if z t = x t then ∏ i ∈ univ.erase t, weight u i z (z i) else 0
  have jc (z : ∀ i, V i) : Continuous (fun u => J u z) :=
    continuous_finsetProd _ fun i _ => wc i z (z i)
  have dc (z : ∀ i, V i) : Continuous (fun u => D u z) := by
    unfold D
    split
    · exact continuous_finsetProd _ fun i _ => wc i z (z i)
    · exact continuous_const
  have mc (f : ℝ → (∀ i, V i) → ℝ) (hf : ∀ z, Continuous (fun u => f u z))
      (S : Finset ι) (z : ∀ i, V i) : Continuous (fun u => marg (f u) S z) :=
    continuous_finsetSum _ fun w _ => hf w
  have tc : ContinuousAt (fun u => F'.eval (J u) x) 0 := by
    unfold Term.eval
    apply continuousAtSum
    intro z _
    apply continuousAtListProd
    intro f hf
    exact (mc J jc (insert f.1 f.2) z).continuousAt.div
      (mc J jc f.2 z).continuousAt (by simpa only [J, w0] using hden z f hf)
  let err (u : ℝ) := F'.eval (J u) x - marg (D u) {y} x
  have ec : ContinuousAt err 0 := tc.sub (mc D dc {y} x).continuousAt
  have nz : err 0 ≠ 0 := by simpa only [err, J, D, w0, sub_ne_zero] using hne
  have near : 0 ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact ⟨le_rfl, zero_le_one⟩
  obtain ⟨u, une, hu⟩ := mem_closure_iff_nhds.mp near _ (ec.eventually_ne nz)
  have hc (i : ι) : (0 : ℝ) < Fintype.card (V i) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x i⟩)
  let M : Model G V :=
    { cpt := weight u
      local_ := fun i z z' h => by
        funext v
        simp only [weight, hloc i z z' h]
      pos := fun i z v =>
        add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu.2.le) (hzero i z v))
          (mul_pos hu.1 (inv_pos.mpr (hc i)))
      norm := fun i z => by
        simp only [weight, sum_add_distrib, ← mul_sum, hnorm, mul_one, sum_const,
          card_univ, nsmul_eq_mul]
        calc
          _ = 1 - u + u * ((Fintype.card (V i) : ℝ) * (Fintype.card (V i) : ℝ)⁻¹) := by ring
          _ = 1 := by rw [mul_inv_cancel₀ (hc i).ne', mul_one, sub_add_cancel] }
  have hM := hv M x
  have hD : M.doJoint {t} x = D u := by
    funext z
    simp [M, Model.doJoint, D, erase_eq]
  apply une
  change F'.eval M.joint x - marg (D u) {y} x = 0
  rw [hM, Model.effect, hD, sub_self]

end

private def projectValues {m n : ℕ} (e : Fin m ↪ Fin n)
    {small : Fin m → ℕ} {large : Fin n → ℕ} (hcard : ∀ j, Fin (large (e j)) ≃ Fin (small j))
    (x : ∀ i, Fin (large i)) (j : Fin m) : Fin (small j) :=
  hcard j (x (e j))

private noncomputable def liftValues {m n : ℕ} (e : Fin m ↪ Fin n)
    {small : Fin m → ℕ} {large : Fin n → ℕ} (hcard : ∀ j, Fin (large (e j)) ≃ Fin (small j))
    (x : ∀ i, Fin (large i)) (z : ∀ j, Fin (small j)) (i : Fin n) : Fin (large i) := by
  classical
  by_cases h : ∃ j, e j = i
  · exact Fin.cast (congrArg large h.choose_spec) ((hcard h.choose).symm (z h.choose))
  · exact x i

private theorem project_lift {m n : ℕ} (e : Fin m ↪ Fin n)
    {small : Fin m → ℕ} {large : Fin n → ℕ} (hcard : ∀ j, Fin (large (e j)) ≃ Fin (small j))
    (x : ∀ i, Fin (large i)) (z : ∀ j, Fin (small j)) :
    projectValues e hcard (liftValues e hcard x z) = z := by
  classical
  funext j
  have h : ∃ k, e k = e j := ⟨j, rfl⟩
  have he : h.choose = j := e.injective h.choose_spec
  have aux (k : Fin m) (hk : e k = e j) (heq : k = j) :
      hcard j (Fin.cast (congrArg large hk) ((hcard k).symm (z k))) = z j := by
    subst k
    simp
  simp only [projectValues, liftValues, dite_eq_left h]
  exact aux _ h.choose_spec he

private theorem project_mem_off {m n : ℕ} (e : Fin m ↪ Fin n)
    {small : Fin m → ℕ} {large : Fin n → ℕ} (hcard : ∀ j, Fin (large (e j)) ≃ Fin (small j))
    (S : Finset (Fin m)) {x z : ∀ i, Fin (large i)} (hz : z ∈ off (S.image e) x) :
    projectValues e hcard z ∈ off S (projectValues e hcard x) := by
  simp only [off, mem_filter, mem_univ, true_and] at hz ⊢
  intro j hj
  have hje : e j ∉ S.image e := by simpa [e.injective.eq_iff] using hj
  exact congrArg (hcard j) (hz _ hje)

private theorem project_inj_off {m n : ℕ} (e : Fin m ↪ Fin n)
    {small : Fin m → ℕ} {large : Fin n → ℕ} (hcard : ∀ j, Fin (large (e j)) ≃ Fin (small j))
    (S : Finset (Fin m)) {x z w : ∀ i, Fin (large i)}
    (hz : z ∈ off (S.image e) x) (hw : w ∈ off (S.image e) x)
    (he : projectValues e hcard z = projectValues e hcard w) : z = w := by
  simp only [off, mem_filter, mem_univ, true_and] at hz hw
  funext i
  by_cases hi : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hi
    exact (hcard j).injective (congrFun he j)
  · have hn : i ∉ S.image e := fun him => hi (by
      obtain ⟨j, _, hj⟩ := mem_image.mp him
      exact ⟨j, hj⟩)
    exact (hz i hn).trans (hw i hn).symm

private theorem project_surj_off {m n : ℕ} (e : Fin m ↪ Fin n)
    {small : Fin m → ℕ} {large : Fin n → ℕ} (hcard : ∀ j, Fin (large (e j)) ≃ Fin (small j))
    (S : Finset (Fin m)) (x : ∀ i, Fin (large i)) (z : ∀ j, Fin (small j))
    (hz : z ∈ off S (projectValues e hcard x)) :
    ∃ w ∈ off (S.image e) x, projectValues e hcard w = z := by
  classical
  refine ⟨liftValues e hcard x z, ?_, project_lift e hcard x z⟩
  simp only [off, mem_filter, mem_univ, true_and] at hz ⊢
  intro i hi
  by_cases hs : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := hs
    have hn : j ∉ S := fun hm => hi (mem_image_of_mem _ hm)
    apply (hcard j).injective
    exact (congrFun (project_lift e hcard x z) j).trans (hz j hn)
  · simp [liftValues, hs]

theorem eval_of_role_marginals {m n : ℕ} (e : Fin m ↪ Fin n)
    {small : Fin m → ℕ} {large : Fin n → ℕ} (hcard : ∀ j, Fin (large (e j)) ≃ Fin (small j))
    (F' : Term (Fin m)) (J : (∀ i, Fin (large i)) → ℝ)
    (J' : (∀ j, Fin (small j)) → ℝ)
    (hm : ∀ S z, marg J (S.image e) z = marg J' S (projectValues e hcard z))
    (x : ∀ i, Fin (large i)) :
    (F'.map e).eval J x = F'.eval J' (projectValues e hcard x) := by
  classical
  unfold Term.eval
  change (∑ z ∈ off (F'.summed.image e) x, _) =
    ∑ z ∈ off F'.summed (projectValues e hcard x), _
  refine sum_bij (fun z _ => projectValues e hcard z)
    (fun z hz => project_mem_off e hcard F'.summed hz)
    (fun _ hz _ hw he => project_inj_off e hcard F'.summed hz hw he)
    (fun z hz => by
      obtain ⟨w, hw, he⟩ := project_surj_off e hcard F'.summed x z hz
      exact ⟨w, hw, he⟩) ?_
  intro z _
  simp only [Term.map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  change cond J {e p.1} (p.2.image e) z = cond J' {p.1} p.2 (projectValues e hcard z)
  unfold cond
  rw [← image_singleton, ← image_union, hm, hm]

theorem not_validAll_of_role_law {m n : ℕ} (e : Fin m ↪ Fin n)
    {small : Fin m → ℕ} {large : Fin n → ℕ} (hcard : ∀ j, Fin (large (e j)) ≃ Fin (small j))
    {G : Graph (Fin n)} (F' : Term (Fin m)) (t y : Fin m)
    (J : (∀ j, Fin (small j)) → ℝ) (hJ : ∀ z, 0 < J z)
    (x : ∀ i, Fin (large i)) (p : ℝ)
    (cpt : ∀ i, (∀ j, Fin (large j)) → Fin (large i) → ℝ)
    (hloc : ∀ i z z', (∀ j ∈ G i, z j = z' j) → cpt i z = cpt i z')
    (hzero : ∀ i z v, 0 ≤ cpt i z v) (hnorm : ∀ i z, ∑ v, cpt i z v = 1)
    (hobs : ∀ S z, marg (fun w => ∏ i, cpt i w (w i)) (S.image e) z =
      marg J S (projectValues e hcard z))
    (hdo : marg (fun w => if w (e t) = x (e t) then ∏ i ∈ univ.erase (e t), cpt i w (w i)
        else 0) {e y} x = p)
    (hne : F'.eval J (projectValues e hcard x) ≠ p) :
    ¬ ValidAll G (F'.map e) (e t) (e y) := by
  intro hv
  refine not_valid_of_nonnegative_cpt (F'.map e) (e t) (e y) x cpt hloc hzero hnorm ?_ ?_
    (hv large)
  · intro z f hf
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hf
    change marg (fun w => ∏ i, cpt i w (w i)) (g.2.image e) z ≠ 0
    rw [hobs]
    exact (marg_pos (fun w => (hJ w).le) _ (hJ _)).ne'
  · rw [eval_of_role_marginals e hcard F' _ J hobs x, hdo]
    exact hne

theorem marg_of_supported_embedding {α β ι : Type*}
    [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    [Fintype α] [Fintype β] (e : α ↪ β)
    (value : β → ∀ i, V i) (J : β → ℝ) (p : α → ℝ)
    (hweight : ∀ a, J (e a) = p a)
    (hzero : ∀ b, (¬ ∃ a, e a = b) → J b = 0)
    (S : Finset ι) (x : ∀ i, V i) :
    (∑ b ∈ univ.filter (fun b => ∀ i ∈ S, value b i = x i), J b) =
      ∑ a ∈ univ.filter (fun a => ∀ i ∈ S, value (e a) i = x i), p a := by
  let U := univ.filter (fun a => ∀ i ∈ S, value (e a) i = x i)
  let W := univ.filter (fun b => ∀ i ∈ S, value b i = x i)
  change ∑ b ∈ W, J b = ∑ a ∈ U, p a
  have hsub : U.map e ⊆ W := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hb
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  calc
    ∑ b ∈ W, J b = ∑ b ∈ U.map e, J b := by
      symm
      refine sum_subset hsub fun b hb hn => hzero b ?_
      rintro ⟨a, rfl⟩
      exact hn (mem_map.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hb).2⟩, rfl⟩)
    _ = ∑ a ∈ U, p a := by
      rw [sum_map]
      exact sum_congr rfl fun a _ => hweight a
noncomputable section

/-- Each signal is generated at its host. Other carriers copy it from a parent. -/
structure SignalRouting {q n : ℕ} (H : Graph (Fin q)) (G : Graph (Fin n)) where
  host : Fin q → Fin n
  slots : Fin n → Finset (Fin q)
  own : ∀ s, s ∈ slots (host s)
  prev : Fin n → Fin q → Fin n
  copy : ∀ i s, s ∈ slots i → host s ≠ i →
    prev i s ∈ G i ∧ s ∈ slots (prev i s)
  input : Fin q → Fin q → Fin n
  reads : ∀ s u, u ∈ H s → input s u ∈ G (host s) ∧ u ∈ slots (input s u)

namespace SignalRouting

variable {q n : ℕ} {H : Graph (Fin q)} {G : Graph (Fin n)}
variable (R : SignalRouting H G)

private abbrev Slot (i : Fin n) := {s // s ∈ R.slots i}

private def card (i : Fin n) : ℕ := Fintype.card (R.Slot i → Fin 2)

private def readVec (i : Fin n) : Fin (R.card i) ≃ (R.Slot i → Fin 2) :=
  (Fintype.equivFin _).symm

private def read (z : ∀ i, Fin (R.card i)) (i : Fin n) (s : Fin q) : Fin 2 :=
  if h : s ∈ R.slots i then R.readVec i (z i) ⟨s, h⟩ else 0

private def lifted (w : Fin q → Fin 2) (i : Fin n) : Fin (R.card i) :=
  (R.readVec i).symm fun s => w s

private theorem read_lifted (w : Fin q → Fin 2) (i : Fin n) (s : Fin q)
    (hs : s ∈ R.slots i) : R.read (R.lifted w) i s = w s := by
  simp [read, lifted, hs]

private def extract (z : ∀ i, Fin (R.card i)) (s : Fin q) : Fin 2 :=
  R.read z (R.host s) s

private theorem extract_lifted (w : Fin q → Fin 2) : R.extract (R.lifted w) = w := by
  funext s
  exact R.read_lifted w _ _ (R.own s)

private def embedding : (Fin q → Fin 2) ↪ (∀ i, Fin (R.card i)) :=
  ⟨R.lifted, fun _ _ h => by simpa only [extract_lifted] using congrArg R.extract h⟩

private def inputVal (z : ∀ i, Fin (R.card i)) (s : Fin q) (u : Fin q) : Fin 2 :=
  R.read z (R.input s u) u

private def slotCpt (M : Model H (fun _ => Fin 2)) (i : Fin n)
    (z : ∀ i, Fin (R.card i)) (s : R.Slot i) (v : Fin 2) : ℝ :=
  if R.host s = i then M.cpt s (R.inputVal z s) v
  else if v = R.read z (R.prev i s) s then 1 else 0

private def cpt (M : Model H (fun _ => Fin 2)) (i : Fin n)
    (z : ∀ i, Fin (R.card i)) (v : Fin (R.card i)) : ℝ :=
  ∏ s : R.Slot i, R.slotCpt M i z s (R.readVec i v s)

private theorem cpt_local (M : Model H (fun _ => Fin 2)) (i : Fin n)
    (z z' : ∀ i, Fin (R.card i)) (h : ∀ j ∈ G i, z j = z' j) :
    R.cpt M i z = R.cpt M i z' := by
  funext v
  apply prod_congr rfl
  intro s _
  by_cases hs : R.host s = i
  · simp only [slotCpt, ite_eq_left hs]
    apply congrFun (M.local_ _ _ _ ?_)
    intro u hu
    have he := (R.reads s u hu).1
    rw [hs] at he
    simp only [inputVal, read, h _ he]
  · have he := (R.copy i s s.property hs).1
    simp only [slotCpt, ite_eq_right hs]
    have he' : R.read z (R.prev i s) s = R.read z' (R.prev i s) s := by
      simp only [read]
      split
      · rw [h _ he]
      · rfl
    rw [he']

private theorem cpt_nonneg (M : Model H (fun _ => Fin 2)) (i : Fin n)
    (z : ∀ i, Fin (R.card i)) (v : Fin (R.card i)) : 0 ≤ R.cpt M i z v := by
  unfold cpt
  apply prod_nonneg
  intro s _
  unfold slotCpt
  split
  · exact (M.pos _ _ _).le
  · split <;> norm_num

private theorem cpt_norm (M : Model H (fun _ => Fin 2)) (i : Fin n)
    (z : ∀ i, Fin (R.card i)) : ∑ v, R.cpt M i z v = 1 := by
  unfold cpt
  calc
    (∑ v, ∏ s, R.slotCpt M i z s (R.readVec i v s)) =
        ∑ w : R.Slot i → Fin 2, ∏ s, R.slotCpt M i z s (w s) :=
      (R.readVec i).sum_comp (fun w => ∏ s, R.slotCpt M i z s (w s))
    _ = 1 := ?_
  rw [← Fintype.prod_sum]
  apply prod_eq_one
  intro s _
  unfold slotCpt
  split
  · exact M.norm _ _
  · simp

private theorem slot_lifted (M : Model H (fun _ => Fin 2)) (i : Fin n)
    (w : Fin q → Fin 2) (s : R.Slot i) :
    R.slotCpt M i (R.lifted w) s (R.readVec i (R.lifted w i) s) =
      if R.host s = i then M.cpt s w (w s) else 1 := by
  have hv : R.readVec i (R.lifted w i) s = w s := by simp [lifted]
  by_cases hs : R.host s = i
  · simp only [slotCpt, hv, ite_eq_left hs]
    exact congrFun (M.local_ _ _ _ fun u hu =>
      R.read_lifted w _ _ (R.reads s u hu).2) _
  · simp only [slotCpt, hv, ite_eq_right hs,
      R.read_lifted w _ _ (R.copy i s s.property hs).2, ite_true]

private theorem prod_lifted (M : Model H (fun _ => Fin 2)) (w : Fin q → Fin 2)
    (S : Finset (Fin n)) :
    (∏ i ∈ S, R.cpt M i (R.lifted w) (R.lifted w i)) =
      ∏ s ∈ univ.filter (fun s => R.host s ∈ S), M.cpt s w (w s) := by
  classical
  simp only [cpt, slot_lifted]
  have step (i : Fin n) :
      (∏ s : R.Slot i, if R.host s = i then M.cpt s w (w s) else 1) =
      ∏ s ∈ univ.filter (fun s => R.host s = i), M.cpt s w (w s) := by
    let weight (s : Fin q) := if R.host s = i then M.cpt s w (w s) else 1
    change (∏ s : R.Slot i, weight s) = ∏ s ∈ univ.filter (fun s => R.host s = i), M.cpt s w (w s)
    rw [Finset.prod_coe_sort, Finset.prod_filter]
    change (∏ s ∈ R.slots i, weight s) = ∏ s, weight s
    apply prod_subset (show R.slots i ⊆ univ from subset_univ _)
    · intro s _ hs
      change (if R.host s = i then M.cpt s w (w s) else 1) = 1
      apply ite_eq_right
      intro he
      apply hs
      rw [← he]
      exact R.own s
  calc
    _ = ∏ i ∈ S, ∏ s ∈ univ.filter (fun s => R.host s = i), M.cpt s w (w s) :=
      prod_congr rfl fun i _ => step i
    _ = _ := by
      exact Finset.prod_fiberwise_eq_prod_filter univ S R.host (fun s => M.cpt s w (w s))

private theorem copy_if_nonzero (M : Model H (fun _ => Fin 2))
    (z : ∀ i, Fin (R.card i)) (S : Finset (Fin n))
    (h : (∏ i ∈ S, R.cpt M i z (z i)) ≠ 0)
    (i : Fin n) (hi : i ∈ S) (s : Fin q) (hs : s ∈ R.slots i)
    (hne : R.host s ≠ i) :
    R.read z i s = R.read z (R.prev i s) s := by
  by_contra he
  apply h
  apply prod_eq_zero hi
  unfold cpt
  apply prod_eq_zero (mem_univ (⟨s, hs⟩ : R.Slot i))
  simpa [slotCpt, hne, read, hs] using (ite_eq_right he :
    (if R.read z i s = R.read z (R.prev i s) s then (1 : ℝ) else 0) = 0)

private theorem mem_range_of_nonzero (M : Model H (fun _ => Fin 2))
    (hG : Acyclic G) (z : ∀ i, Fin (R.card i)) (S : Finset (Fin n))
    (hS : ∀ i ∉ S, ∀ s ∈ R.slots i, R.host s = i)
    (h : (∏ i ∈ S, R.cpt M i z (z i)) ≠ 0) :
    ∃ w, R.lifted w = z := by
  obtain ⟨rank, hrank⟩ := hG
  have read_eq (i : Fin n) (s : Fin q) (hs : s ∈ R.slots i) :
      R.read z i s = R.extract z s := by
    induction hi : rank i using Nat.strong_induction_on generalizing i with
    | ind k ih =>
      by_cases he : R.host s = i
      · simp only [extract, he]
      · have hin : i ∈ S := by
          by_contra hn
          exact he (hS i hn s hs)
        have hp := R.copy i s hs he
        exact (R.copy_if_nonzero M z S h i hin s hs he).trans
          (ih _ (hi ▸ hrank i _ hp.1) _ hp.2 rfl)
  refine ⟨R.extract z, ?_⟩
  funext i
  apply (R.readVec i).injective
  funext s
  simpa only [lifted, Equiv.apply_symm_apply, read, dite_eq_left s.property] using
    (read_eq i s s.property).symm

end SignalRouting

end
noncomputable section

private def roleMass {m q : ℕ} (e : Fin m ↪ Fin q) (f : (Fin q → Fin 2) → ℝ)
    (v : Fin m → Fin 2) : ℝ :=
  ∑ w ∈ univ.filter (fun w : Fin q → Fin 2 => (fun j => w (e j)) = v), f w

private theorem marg_roleMass {m q : ℕ} (e : Fin m ↪ Fin q)
    (f : (Fin q → Fin 2) → ℝ) (S : Finset (Fin m)) (v : Fin m → Fin 2) :
    marg (roleMass e f) S v =
      ∑ w ∈ univ.filter (fun w : Fin q → Fin 2 => ∀ j ∈ S, w (e j) = v j), f w := by
  classical
  let U := univ.filter (fun v' : Fin m → Fin 2 => ∀ j ∈ S, v' j = v j)
  let p (w : Fin q → Fin 2) (j : Fin m) := w (e j)
  calc
    marg (roleMass e f) S v = ∑ v' ∈ U, ∑ w ∈ univ.filter (fun w => p w = v'), f w := by
      unfold marg roleMass
      apply sum_congr _ _
      · apply Finset.ext
        intro j
        simp only [@mem_filter, U]
      · intro j _
        rfl
    _ = ∑ w ∈ univ.filter (fun w => p w ∈ U), f w :=
      sum_fiberwise_eq_sum_filter univ U p f
    _ = _ := by
      apply sum_congr _ (fun _ _ => rfl)
      apply Finset.ext
      intro w
      simp only [mem_filter, mem_univ, true_and, U, p]

private theorem roleMass_pos {m q : ℕ} (e : Fin m ↪ Fin q)
    (f : (Fin q → Fin 2) → ℝ) (hf : ∀ w, 0 < f w) (v : Fin m → Fin 2) :
    0 < roleMass e f v := by
  classical
  let w := liftValues e (large := fun _ => 2) (fun _ => Equiv.refl (Fin 2)) (fun _ => 0) v
  have hw : w ∈ univ.filter (fun w : Fin q → Fin 2 => (fun j => w (e j)) = v) :=
    mem_filter.mpr ⟨mem_univ _, by
      exact project_lift e (large := fun _ => 2) (fun _ => Equiv.refl (Fin 2)) (fun _ => 0) v⟩
  have h := single_le_sum (f := f) (fun z _ => (hf z).le) hw
  exact (hf w).trans_le h

namespace SignalRouting

variable {m q n : ℕ} {H : Graph (Fin q)} {G : Graph (Fin n)}
variable (R : SignalRouting H G)
variable (e : Fin m ↪ Fin q) (r : Fin m ↪ Fin n)

private def roleEquiv
    (hslot : ∀ j, R.slots (r j) = {e j}) (j : Fin m) :
    Fin (R.card (r j)) ≃ Fin 2 :=
  let s : R.Slot (r j) := ⟨e j, by rw [hslot]; exact mem_singleton_self _⟩
  (R.readVec (r j)).trans
    { toFun := fun f => f s
      invFun := fun v _ => v
      left_inv := fun f => by
        funext u
        have hu : u = s := Subtype.ext (mem_singleton.mp (hslot j ▸ u.property))
        rw [hu]
      right_inv := fun _ => rfl }

private theorem project_lifted
    (hslot : ∀ j, R.slots (r j) = {e j}) (w : Fin q → Fin 2) :
    projectValues r (R.roleEquiv e r hslot) (R.lifted w) = fun j => w (e j) := by
  funext j
  simp [projectValues, roleEquiv, lifted]

private theorem host_eq_role (hhost : ∀ j, R.host (e j) = r j)
    (hslot : ∀ j, R.slots (r j) = {e j}) (j : Fin m) (s : Fin q) :
    R.host s = r j ↔ s = e j := by
  constructor
  · intro h
    have hm := R.own s
    rw [h, hslot] at hm
    exact mem_singleton.mp hm
  · rintro rfl
    exact hhost j

private theorem role_agrees (hslot : ∀ j, R.slots (r j) = {e j})
    (S : Finset (Fin m)) (z : ∀ i, Fin (R.card i)) (w : Fin q → Fin 2) :
    (∀ i ∈ S.image r, R.lifted w i = z i) ↔
    (∀ j ∈ S, w (e j) = projectValues r (R.roleEquiv e r hslot) z j) := by
  have aux (j : Fin m) := congrFun (R.project_lifted e r hslot w) j
  simp only [projectValues] at aux ⊢
  simp only [forall_mem_image]
  exact forall_congr' fun j => imp_congr_right fun _ => by
    rw [← aux]
    exact (R.roleEquiv e r hslot j).injective.eq_iff.symm

private theorem routed_obs (hG : Acyclic G) (hslot : ∀ j, R.slots (r j) = {e j})
    (M : Model H (fun _ => Fin 2)) (S : Finset (Fin m)) (z : ∀ i, Fin (R.card i)) :
    marg (fun w => ∏ i, R.cpt M i w (w i)) (S.image r) z =
      marg (roleMass e M.joint) S (projectValues r (R.roleEquiv e r hslot) z) := by
  classical
  unfold marg
  rw [marg_of_supported_embedding R.embedding (fun w => w) _ M.joint]
  · change _ = marg (roleMass e M.joint) S _
    rw [marg_roleMass]
    apply sum_congr _ (fun _ _ => rfl)
    apply Finset.ext
    intro w
    simp only [@mem_filter, mem_univ, true_and]
    exact R.role_agrees e r hslot S z w
  · intro w
    change (∏ i, R.cpt M i (R.lifted w) (R.lifted w i)) = M.joint w
    simp [prod_lifted, Model.joint]
  · intro w hw
    by_contra hne
    exact hw (R.mem_range_of_nonzero M hG w univ (by simp) hne)

private theorem routed_do (hG : Acyclic G)
    (hhost : ∀ j, R.host (e j) = r j) (hslot : ∀ j, R.slots (r j) = {e j})
    (M : Model H (fun _ => Fin 2)) (t y : Fin m) (z : Fin q → Fin 2) :
    marg (fun w => if w (r t) = R.lifted z (r t) then
        ∏ i ∈ univ.erase (r t), R.cpt M i w (w i) else 0) {r y} (R.lifted z) =
      M.effect (e t) (e y) z := by
  classical
  unfold Model.effect marg
  rw [marg_of_supported_embedding R.embedding (fun w => w) _
    (M.doJoint {e t} z)]
  · apply sum_congr _ (fun _ _ => rfl)
    apply Finset.ext
    intro w
    simp only [@mem_filter, mem_univ, true_and]
    change (∀ i ∈ ({r y} : Finset (Fin n)), R.lifted w i = R.lifted z i) ↔
      (∀ i ∈ ({e y} : Finset (Fin q)), w i = z i)
    simpa only [image_singleton, mem_singleton, forall_eq, project_lifted] using
      R.role_agrees e r hslot {y} (R.lifted z) w
  · intro w
    have ht := R.role_agrees e r hslot {t} (R.lifted z) w
    simp only [image_singleton, mem_singleton, forall_eq, project_lifted] at ht
    have hp : univ.filter (fun s => R.host s ∈ (univ.erase (r t) : Finset (Fin n))) =
        (univ \ {e t} : Finset (Fin q)) := by
      ext s
      simp [R.host_eq_role e r hhost hslot t s]
    change (if R.lifted w (r t) = R.lifted z (r t) then
      ∏ i ∈ univ.erase (r t), R.cpt M i (R.lifted w) (R.lifted w i) else 0) = _
    rw [prod_lifted, hp]
    simp [Model.doJoint, ht]
  · intro w hw
    by_contra hne
    by_cases ht : w (r t) = R.lifted z (r t)
    · apply hw
      apply R.mem_range_of_nonzero M hG w (univ.erase (r t)) _ (by simpa [ht] using hne)
      intro i hi s hs
      have hi' : i = r t := by simpa using hi
      subst i
      rw [hslot, mem_singleton] at hs
      simpa only [hs] using hhost t
    · exact hne (ite_eq_right ht)

theorem countermodel (hG : Acyclic G)
    (hhost : ∀ j, R.host (e j) = r j) (hslot : ∀ j, R.slots (r j) = {e j})
    (M : Model H (fun _ => Fin 2)) (F' : Term (Fin m)) (t y : Fin m)
    (z : Fin q → Fin 2)
    (hne : (F'.map e).eval M.joint z ≠ M.effect (e t) (e y) z) :
    ¬ ValidAll G (F'.map r) (r t) (r y) := by
  have hJ (w : Fin q → Fin 2) : 0 < M.joint w :=
    prod_pos fun i _ => M.pos i w (w i)
  refine not_validAll_of_role_law r (R.roleEquiv e r hslot) F' t y
    (roleMass e M.joint) (roleMass_pos e M.joint hJ) (R.lifted z)
    (M.effect (e t) (e y) z) (R.cpt M) (R.cpt_local M) (R.cpt_nonneg M)
    (R.cpt_norm M) (R.routed_obs e r hG hslot M) (R.routed_do e r hG hhost hslot M t y z) ?_
  rw [R.project_lifted e r hslot]
  have hEval := eval_of_role_marginals e (fun _ => Equiv.refl (Fin 2))
    F' M.joint (roleMass e M.joint) ?_
    z
  · rw [hEval] at hne
    exact hne
  · intro S w
    change marg M.joint (S.image e) w =
      marg (roleMass e M.joint) S (fun j => w (e j))
    rw [marg_roleMass]
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    apply Finset.ext
    intro u
    simp only [@mem_filter, mem_univ, true_and, forall_mem_image]

end SignalRouting

end

/-- A directed path whose nodes after the source are outside the bound roles. -/
inductive RelayPath {n : ℕ} (G : Graph (Fin n)) (roles : Finset (Fin n))
    (src : Fin n) : Fin n → Prop
  | start : RelayPath G roles src src
  | step {i j} : RelayPath G roles src i → i ∈ G j → j ∉ roles →
      RelayPath G roles src j

/-- A directed route with no bound role in its interior. -/
def RelayEdge {n : ℕ} (G : Graph (Fin n)) (roles : Finset (Fin n))
    (src dst : Fin n) : Prop :=
  ∃ p, RelayPath G roles src p ∧ p ∈ G dst

namespace RelayPath

theorem prepend {n : ℕ} {G : Graph (Fin n)} {roles : Finset (Fin n)}
    {u v w : Fin n} (hp : RelayPath G roles v w) (h : u ∈ G v) (hv : v ∉ roles) :
    RelayPath G roles u w := by
  induction hp with
  | start => exact .step .start h hv
  | step _ he hn ih => exact .step ih he hn

theorem start_of_mem_roles {n : ℕ} {G : Graph (Fin n)} {roles : Finset (Fin n)}
    {u v : Fin n} (hp : RelayPath G roles u v) (hv : v ∈ roles) : u = v := by
  cases hp with
  | start => rfl
  | step _ _ hn => exact (hn hv).elim

end RelayPath

namespace SignalRouting

variable {q n : ℕ} {H : Graph (Fin q)} {G : Graph (Fin n)}

private noncomputable def pathSlots (roles : Finset (Fin n)) (host : Fin q → Fin n)
    (i : Fin n) : Finset (Fin q) := by
  classical
  exact univ.filter fun s => RelayPath G roles (host s) i

private theorem mem_pathSlots (roles : Finset (Fin n)) (host : Fin q → Fin n)
    {i : Fin n} {s : Fin q} :
    s ∈ pathSlots (G := G) roles host i ↔ RelayPath G roles (host s) i := by
  classical
  simp [pathSlots]

noncomputable def ofPaths (roles : Finset (Fin n)) (host : Fin q → Fin n)
    (routes : ∀ s u, u ∈ H s → RelayEdge G roles (host u) (host s)) :
    SignalRouting H G := by
  classical
  have prev (i : Fin n) (s : Fin q) (hs : s ∈ pathSlots (G := G) roles host i)
      (hne : host s ≠ i) :
      ∃ p ∈ G i, s ∈ pathSlots (G := G) roles host p := by
    have hp := (mem_pathSlots roles host).mp hs
    cases hp with
    | start => exact (hne rfl).elim
    | step hpath he _ => exact ⟨_, he, (mem_pathSlots roles host).mpr hpath⟩
  let getPrev (i : Fin n) (s : Fin q) : Fin n :=
    if h : s ∈ pathSlots (G := G) roles host i ∧ host s ≠ i
      then (prev i s h.1 h.2).choose else i
  let getInput (s u : Fin q) : Fin n :=
    if h : u ∈ H s then (routes s u h).choose else host u
  refine ⟨host, pathSlots (G := G) roles host, fun s => (mem_pathSlots (G := G) roles host).mpr .start,
    getPrev, ?_, getInput, ?_⟩
  · intro i s hs hn
    simpa only [getPrev, dite_eq_left (And.intro hs hn)] using
      (prev i s hs hn).choose_spec
  · intro s u hu
    simp only [getInput, dite_eq_left hu]
    exact ⟨(routes s u hu).choose_spec.2,
      (mem_pathSlots roles host).mpr (routes s u hu).choose_spec.1⟩

theorem countermodel_of_paths {m : ℕ} (e : Fin m ↪ Fin q) (r : Fin m ↪ Fin n)
    (host : Fin q → Fin n) (hfiber : ∀ j s, host s = r j ↔ s = e j)
    (route : ∀ s u, u ∈ H s → RelayEdge G (univ.image r) (host u) (host s))
    (hG : Acyclic G) (M : Model H (fun _ => Fin 2)) (F' : Term (Fin m))
    (t y : Fin m) (z : Fin q → Fin 2)
    (hne : (F'.map e).eval M.joint z ≠ M.effect (e t) (e y) z) :
    ¬ ValidAll G (F'.map r) (r t) (r y) := by
  let R := ofPaths (univ.image r) host route
  have hhost (j : Fin m) : R.host (e j) = r j :=
    (hfiber j (e j)).mpr rfl
  have hslot (j : Fin m) : R.slots (r j) = {e j} := by
    ext s
    change s ∈ pathSlots (G := G) (univ.image r) host (r j) ↔ s ∈ {e j}
    rw [mem_pathSlots, mem_singleton, ← hfiber]
    exact ⟨fun hp => hp.start_of_mem_roles (mem_image_of_mem _ (mem_univ j)),
      fun h => by rw [← h]; exact .start⟩
  exact R.countermodel e r hG hhost hslot M F' t y z hne

end SignalRouting

private theorem iterate_extends {ι : Type*} {f : Finset ι → Finset ι}
    (hf : ∀ S, S ⊆ f S) (k : ℕ) (S : Finset ι) : S ⊆ f^[k] S := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

private theorem iterate_fixed_at_card {ι : Type*} [Fintype ι]
    {f : Finset ι → Finset ι} (hf : ∀ S, S ⊆ f S) (S : Finset ι) :
    f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S := by
  classical
  have grow (k : ℕ) (h : f (f^[k] S) ≠ f^[k] S) : k < (f (f^[k] S)).card := by
    induction k with
    | zero =>
      exact (Nat.zero_le _).trans_lt
        (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
    | succ k ih =>
      have hs := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩)
      have hn : f (f^[k] S) ≠ f^[k] S := by
        intro he
        apply h
        rw [Function.iterate_succ_apply', he]
        exact he
      have hk := ih hn
      rw [Function.iterate_succ_apply'] at hs ⊢
      omega
  by_contra h
  exact (not_lt_of_ge (Finset.card_le_univ _)) (grow _ h)

private theorem subset_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  iterate_extends (fun _ _ h => mem_union_left _ h) _ _

private theorem parent_mem_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {S : Finset ι} {i j : ι} (hi : i ∈ ancestors G S) (h : j ∈ G i) :
    j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S :=
    iterate_fixed_at_card (fun _ _ hx => mem_union_left _ hx) S
  rw [← hf]
  exact mem_union_right _ ((@mem_filter).mpr ⟨mem_univ _, i, hi, h⟩)

private theorem moral_symm {ι : Type*} [DecidableEq ι] {G : Graph ι} {A : Finset ι}
    {i j : ι} (h : moralAdj G A i j) : moralAdj G A j i := by
  rcases h with ⟨hi, hj, h | h | ⟨c, hc, hci, hcj⟩⟩
  · exact ⟨hj, hi, Or.inr (Or.inl h)⟩
  · exact ⟨hj, hi, Or.inl h⟩
  · exact ⟨hj, hi, Or.inr (Or.inr ⟨c, hc, hcj, hci⟩)⟩

private theorem dsepDir_of_color {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (X Y Z : Finset ι) (color : ι → Prop)
    (start : ∀ i ∈ X, i ∉ Z → color i) (finish : ∀ i ∈ Y, i ∉ Z → ¬ color i)
    (same : ∀ i j, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j →
      i ∉ Z → j ∉ Z → (color i ↔ color j)) :
    DSepDir G X Y Z := by
  let N := addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z
  have hc (k : ℕ) (i : ι) (hi : i ∈ N^[k] (X \ Z)) : i ∉ Z ∧ color i := by
    induction k generalizing i with
    | zero =>
      have hx := mem_sdiff.mp hi
      exact ⟨hx.2, start i hx.1 hx.2⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hi
      rcases mem_union.mp hi with hi | hi
      · exact ih i hi
      · obtain ⟨hn, j, hj, hm⟩ := ((@mem_filter).mp hi).2
        exact ⟨hn, (same j i hm (ih j hj).1 hn).mp (ih j hj).2⟩
  apply disjoint_left.mpr
  intro i hi hiy
  exact finish i (mem_sdiff.mp hiy).1 (mem_sdiff.mp hiy).2 (hc _ i hi).2

private theorem color_of_dsepDir {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {X Y Z : Finset ι} (h : DSepDir G X Y Z) :
    ∃ color : ι → Prop, (∀ i ∈ X, i ∉ Z → color i) ∧
      (∀ i ∈ Y, i ∉ Z → ¬ color i) ∧
      (∀ i j, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j →
        i ∉ Z → j ∉ Z → (color i ↔ color j)) := by
  let N := addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z
  let R := N^[Fintype.card ι] (X \ Z)
  have hfix : N R = R := iterate_fixed_at_card (fun _ _ hx => mem_union_left _ hx) _
  have step (i j : ι) (ha : moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j)
      (hj : j ∉ Z) (hi : i ∈ R) : j ∈ R :=
    hfix ▸ mem_union_right _ ((@mem_filter).mpr ⟨mem_univ _, hj, i, hi, ha⟩)
  refine ⟨fun i => i ∈ R, ?_, ?_, ?_⟩
  · exact fun i hx hz => iterate_extends (fun _ _ hi => mem_union_left _ hi) _ _
      (mem_sdiff.mpr ⟨hx, hz⟩)
  · exact fun i hy hz hi => disjoint_left.mp h hi (mem_sdiff.mpr ⟨hy, hz⟩)
  · exact fun i j ha hi hj => ⟨step i j ha hj, step j i (moral_symm ha) hi⟩

/-- Directed paths and hidden forks in G have representing edges in H. -/
structure ProjectionWitness {m q n : ℕ}
    (G : Graph (Fin n)) (H : Graph (Fin q)) (r : Fin m ↪ Fin n) (e : Fin m ↪ Fin q) : Prop where
  directed : ∀ i j, RelayEdge G (univ.image r) (r i) (r j) → e i ∈ H (e j)
  fork : ∀ v, v ∉ univ.image r → ∀ i j, i ≠ j →
    RelayEdge G (univ.image r) v (r i) → RelayEdge G (univ.image r) v (r j) →
    ∃ u ∉ univ.image e, u ∈ H (e i) ∧ u ∈ H (e j)

namespace ProjectionWitness

variable {m q n : ℕ} {G : Graph (Fin n)} {H : Graph (Fin q)}
variable {r : Fin m ↪ Fin n} {e : Fin m ↪ Fin q}

private theorem trail_of_parent {i v : Fin n} {j : Fin m}
    (hp : i ∈ G v) (hv : v = r j ∨
      (v ∉ univ.image r ∧ RelayEdge G (univ.image r) v (r j))) :
    RelayEdge G (univ.image r) i (r j) := by
  rcases hv with rfl | ⟨hn, p, hpath, hlast⟩
  · exact ⟨i, .start, hp⟩
  · exact ⟨p, hpath.prepend hp hn, hlast⟩

include r e in
private theorem ancestor_family (P : ProjectionWitness G H r e)
    (S : Finset (Fin m)) {i : Fin n} (hi : i ∈ ancestors G (S.image r)) :
    ∃ j, e j ∈ ancestors H (S.image e) ∧
      (i = r j ∨ (i ∉ univ.image r ∧ RelayEdge G (univ.image r) i (r j))) := by
  unfold ancestors at hi
  have aux (k : ℕ) (v : Fin n) (hv : v ∈ (addParents G)^[k] (S.image r)) :
      ∃ j, e j ∈ ancestors H (S.image e) ∧
        (v = r j ∨ (v ∉ univ.image r ∧ RelayEdge G (univ.image r) v (r j))) := by
    induction k generalizing v with
    | zero =>
      obtain ⟨j, hs, rfl⟩ := mem_image.mp hv
      exact ⟨j, subset_ancestors H _ (mem_image_of_mem _ hs), Or.inl rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hv
      rcases mem_union.mp hv with hv | hv
      · exact ih v hv
      · have hv' : ∃ w ∈ (addParents G)^[k] (S.image r), v ∈ G w := by
          simpa only [@mem_filter, mem_univ, true_and] using hv
        obtain ⟨w, hw, hvw⟩ := hv'
        obtain ⟨j, hj, hf⟩ := ih w hw
        have ht := trail_of_parent hvw hf
        by_cases hn : v ∈ univ.image r
        · obtain ⟨l, _, rfl⟩ := mem_image.mp hn
          exact ⟨l, parent_mem_ancestors hj (P.directed l j ht), Or.inl rfl⟩
        · exact ⟨j, hj, Or.inr ⟨hn, ht⟩⟩
  exact aux _ i hi

theorem ancestors_role (P : ProjectionWitness G H r e) (S : Finset (Fin m)) (i : Fin m)
    (hi : r i ∈ ancestors G (S.image r)) : e i ∈ ancestors H (S.image e) := by
  obtain ⟨j, hj, he | ⟨hn, _⟩⟩ := P.ancestor_family S hi
  · simpa only [r.injective he] using hj
  · exact (hn (mem_image_of_mem _ (mem_univ i))).elim

theorem dsepDir (P : ProjectionWitness G H r e) (X Y Z : Finset (Fin m))
    (h : DSepDir H (X.image e) (Y.image e) (Z.image e)) :
    DSepDir G (X.image r) (Y.image r) (Z.image r) := by
  classical
  obtain ⟨color, start, finish, hc⟩ := color_of_dsepDir h
  simp only [← image_union] at hc ⊢
  let S := X ∪ Y ∪ Z
  let A := ancestors H (S.image e)
  let B := ancestors G (S.image r)
  let family (j : Fin m) (p : Fin q) := p ∉ Z.image e ∧ (p = e j ∨ p ∈ H (e j))
  let shade (j : Fin m) := ∃ p, family j p ∧ color p
  have shade_eq (j : Fin m) (hj : e j ∈ A) (p : Fin q) (hp : family j p) :
      shade j ↔ color p := by
    constructor
    · rintro ⟨u, hu, hcu⟩
      have ha (v : Fin q) (hv : family j v) : v ∈ A := by
        rcases hv.2 with rfl | hv
        · exact hj
        · exact parent_mem_ancestors hj hv
      rcases hu.2 with he | he <;> rcases hp.2 with hpe | hpe
      · rwa [hpe, ← he]
      · have hm : moralAdj H A u p := ⟨ha u hu, ha p hp, Or.inl (he ▸ hpe)⟩
        exact (hc u p hm hu.1 hp.1).mp hcu
      · have hm : moralAdj H A u p := ⟨ha u hu, ha p hp, Or.inr (Or.inl (hpe ▸ he))⟩
        exact (hc u p hm hu.1 hp.1).mp hcu
      · have hm : moralAdj H A u p := ⟨ha u hu, ha p hp,
          Or.inr (Or.inr ⟨e j, hj, he, hpe⟩)⟩
        exact (hc u p hm hu.1 hp.1).mp hcu
    · intro hcp
      exact ⟨p, hp, hcp⟩
  let paint (v : Fin n) := (∃ j, r j = v ∧ color (e j)) ∨
    (v ∉ univ.image r ∧ ∃ j, e j ∈ A ∧ RelayEdge G (univ.image r) v (r j) ∧ shade j)
  have paint_role (j : Fin m) : paint (r j) ↔ color (e j) := by
    constructor
    · rintro (⟨l, he, hcl⟩ | ⟨hn, _⟩)
      · simpa only [r.injective he] using hcl
      · exact (hn (mem_image_of_mem _ (mem_univ j))).elim
    · exact fun hj => Or.inl ⟨j, rfl, hj⟩
  have paint_family (v : Fin n) (hv : v ∉ Z.image r) (j : Fin m) (hj : e j ∈ A)
      (ht : v = r j ∨ RelayEdge G (univ.image r) v (r j)) : paint v ↔ shade j := by
    by_cases hr : v ∈ univ.image r
    · obtain ⟨l, _, rfl⟩ := mem_image.mp hr
      have hne : e l ∉ Z.image e := by
        intro he
        obtain ⟨k, hk, heq⟩ := mem_image.mp he
        have hkl : k = l := e.injective heq
        exact hv (hkl ▸ mem_image_of_mem r hk)
      have hm : family j (e l) := ⟨hne, ht.imp (fun he => congrArg e (r.injective he)) (P.directed l j)⟩
      exact (paint_role l).trans (shade_eq j hj _ hm).symm
    · have ht' := ht.resolve_left (fun he => hr (he ▸ mem_image_of_mem r (mem_univ j)))
      constructor
      · rintro (⟨l, rfl, _⟩ | ⟨_, l, hl, htrail, hshade⟩)
        · exact (hr (mem_image_of_mem _ (mem_univ l))).elim
        · by_cases hel : l = j
          · simpa only [hel] using hshade
          · obtain ⟨p, hp, hpL, hpJ⟩ := P.fork v hr l j hel htrail ht'
            have hpZ : p ∉ Z.image e := fun hz => hp (mem_image.mpr (by obtain ⟨l, _, rfl⟩ := mem_image.mp hz; exact ⟨l, mem_univ _, rfl⟩))
            exact (shade_eq j hj p ⟨hpZ, Or.inr hpJ⟩).mpr
              ((shade_eq l hl p ⟨hpZ, Or.inr hpL⟩).mp hshade)
      · exact fun hshade => Or.inr ⟨hr, j, hj, ht', hshade⟩
  have edge_color (v u : Fin n) (hv : v ∈ B) (hvu : u ∈ G v)
      (hvZ : v ∉ Z.image r) (huZ : u ∉ Z.image r) : paint v ↔ paint u := by
    obtain ⟨j, hj, hf⟩ := P.ancestor_family S hv
    exact (paint_family v hvZ j hj (hf.imp id And.right)).trans
      (paint_family u huZ j hj (Or.inr (trail_of_parent hvu hf))).symm
  apply dsepDir_of_color _ _ _ _ paint
  · intro v hv hn
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have hjZ : e j ∉ Z.image e := by simpa [e.injective.eq_iff, r.injective.eq_iff] using hn
    exact (paint_role j).mpr (start _ (mem_image_of_mem _ hj) hjZ)
  · intro v hv hn hvC
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have hjZ : e j ∉ Z.image e := by simpa [e.injective.eq_iff, r.injective.eq_iff] using hn
    exact finish _ (mem_image_of_mem _ hj) hjZ ((paint_role j).mp hvC)
  · intro v u hm hv hu
    simp only [← image_union] at hm
    rcases hm with ⟨hva, hua, he | he | ⟨c, hca, hvc, huc⟩⟩
    · exact edge_color v u hva he hv hu
    · exact (edge_color u v hua he hu hv).symm
    · obtain ⟨j, hj, hf⟩ := P.ancestor_family S hca
      exact (paint_family v hv j hj (Or.inr (trail_of_parent hvc hf))).trans
        (paint_family u hu j hj (Or.inr (trail_of_parent huc hf))).symm

theorem dsep (P : ProjectionWitness G H r e) (X Y Z : Finset (Fin m))
    (h : DSep H (X.image e) (Y.image e) (Z.image e)) :
    DSep G (X.image r) (Y.image r) (Z.image r) :=
  ⟨P.dsepDir X Y Z h.1, P.dsepDir Y X Z h.2⟩

end ProjectionWitness
namespace RelayPath

theorem mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {roles : Finset (Fin n)} {u v : Fin n} (hp : RelayPath G roles u v) :
    RelayPath H roles u v := by
  induction hp with
  | start => exact .start
  | step _ he hv ih => exact .step ih (h _ he) hv

theorem start_or_child {n : ℕ} {G : Graph (Fin n)}
    {roles : Finset (Fin n)} {u v : Fin n} (h : RelayPath G roles u v) :
    u = v ∨ ∃ w, u ∈ G w := by
  induction h with
  | start => exact Or.inl rfl
  | @step i j _ he _ ih =>
    rcases ih with rfl | hchild
    · exact Or.inr ⟨j, he⟩
    · exact Or.inr hchild

end RelayPath

namespace RelayEdge

theorem mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {roles : Finset (Fin n)} {u v : Fin n} (hp : RelayEdge G roles u v) :
    RelayEdge H roles u v := by
  obtain ⟨p, hp, he⟩ := hp
  exact ⟨p, hp.mono h, h _ he⟩

private theorem source_has_child {n : ℕ} {G : Graph (Fin n)}
    {roles : Finset (Fin n)} {u v : Fin n} (h : RelayEdge G roles u v) :
    ∃ w, u ∈ G w := by
  obtain ⟨p, hp, he⟩ := h
  rcases hp.start_or_child with rfl | hw
  · exact ⟨v, he⟩
  · exact hw

end RelayEdge

private theorem roleSet_image {m n : ℕ} (r : Fin m ↪ Fin n) (l : List (Fin m)) :
    roleSet r l = l.toFinset.image r := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

private theorem mem_mut_iff {m n : ℕ} (M : Mut m) (G : Graph (Fin n))
    (r : Fin m ↪ Fin n) (i j : Fin n) :
    i ∈ M.graph G r j ↔ (i ∈ G j ∧ j ∉ roleSet r M.bar ∧ i ∉ roleSet r M.under) := by
  unfold Mut.graph bar under
  by_cases h : j ∈ roleSet r M.bar <;> simp [h]

private def role10 : Fin 4 ↪ Fin 10 := Fin.castLEEmb (by omega)
private def root10 (p : Fin 6) : Fin 10 := Fin.natAdd 4 p
private def pair (p : Fin 6) : Fin 4 × Fin 4 :=
  ![(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)] p

private def roleIdx (i j : Fin 4) : Nat :=
  3 * i.val + (if j < i then j.val else j.val - 1)

/-- An edge is represented by its bit index in the projected mixed graph. -/
private def edgeIdx (i j : Fin 10) : Option Nat :=
  Fin.addCases
    (fun a : Fin 4 => Fin.addCases
      (fun b : Fin 4 => if a = b then none else some (roleIdx a b))
      (fun _ : Fin 6 => none) j)
    (fun p : Fin 6 => Fin.addCases
      (fun b : Fin 4 => if b = (pair p).1 ∨ b = (pair p).2 then some (12 + p.val) else none)
      (fun _ : Fin 6 => none) j) i

private def bitGraph (w : Nat → Bool) : Graph (Fin 10) := fun j =>
  univ.filter fun i => (edgeIdx i j).any w

private def submask (m n : Nat) : Bool := m &&& n == m
private def insertMask (m : Nat) (L : List Nat) : List Nat :=
  if L.any (fun n => submask n m) then L else m :: L.filter (fun n => !submask m n)

private def reduceMasks (L : List Nat) : List Nat := L.foldr insertMask []

private def plusMask (P Q : List Nat) : List Nat := reduceMasks (P ++ Q)
private def timesMask (P Q : List Nat) : List Nat :=
  reduceMasks (P.flatMap fun p => Q.map fun q => p ||| q)
private def sumMasks {n : Nat} (P : Fin n → List Nat) : List Nat :=
  reduceMasks ((List.finRange n).flatMap P)

private def supports (w : Nat → Bool) (P : List Nat) : Prop :=
  ∃ m ∈ P, ∀ i, m.testBit i = true → w i = true

private theorem submask_bits {m n : Nat} (h : submask m n = true)
    {i : Nat} (hi : m.testBit i = true) : n.testBit i = true := by
  have he : m &&& n = m := beq_iff_eq.mp h
  have hb := congrArg (fun x : Nat => x.testBit i) he
  simpa [Nat.testBit_and, hi] using hb

private theorem supports_insert (w : Nat → Bool) (m : Nat) (L : List Nat) :
    supports w (insertMask m L) ↔ supports w (m :: L) := by
  unfold insertMask
  split
  next h =>
    obtain ⟨p, hp, hs⟩ := List.any_eq_true.mp h
    constructor
    · rintro ⟨a, ha, hw⟩
      exact ⟨a, List.mem_cons_of_mem _ ha, hw⟩
    · rintro ⟨a, ha, hw⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨p, hp, fun i hi => hw i (submask_bits hs hi)⟩
      · exact ⟨a, ha, hw⟩
  next _ =>
    constructor
    · rintro ⟨a, ha, hw⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨a, by simp, hw⟩
      · exact ⟨a, List.mem_cons_of_mem _ (List.mem_filter.mp ha).1, hw⟩
    · rintro ⟨a, ha, hw⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨a, by simp, hw⟩
      · by_cases h : submask m a = true
        · exact ⟨m, by simp, fun i hi => hw i (submask_bits h hi)⟩
        · refine ⟨a, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨ha, ?_⟩), hw⟩
          simp [h]

private theorem supports_cons (w : Nat → Bool) (m : Nat) (L : List Nat) :
    supports w (m :: L) ↔ (∀ i, m.testBit i = true → w i = true) ∨ supports w L := by
  simp only [supports, List.mem_cons]
  constructor
  · rintro ⟨a, rfl | ha, hw⟩
    · exact Or.inl hw
    · exact Or.inr ⟨a, ha, hw⟩
  · rintro (hw | ⟨a, ha, hw⟩)
    · exact ⟨m, Or.inl rfl, hw⟩
    · exact ⟨a, Or.inr ha, hw⟩

private theorem supports_reduce (w : Nat → Bool) (L : List Nat) :
    supports w (reduceMasks L) ↔ supports w L := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    change supports w (insertMask a (reduceMasks L)) ↔ supports w (a :: L)
    rw [supports_insert, supports_cons, supports_cons, ih]

private theorem supports_plus (w : Nat → Bool) (P Q : List Nat) :
    supports w (plusMask P Q) ↔ supports w P ∨ supports w Q := by
  rw [plusMask, supports_reduce]
  simp only [supports, List.mem_append]
  constructor
  · rintro ⟨m, hm | hm, hw⟩
    · exact Or.inl ⟨m, hm, hw⟩
    · exact Or.inr ⟨m, hm, hw⟩
  · rintro (⟨m, hm, hw⟩ | ⟨m, hm, hw⟩)
    · exact ⟨m, Or.inl hm, hw⟩
    · exact ⟨m, Or.inr hm, hw⟩

private theorem supports_times (w : Nat → Bool) (P Q : List Nat) :
    supports w (timesMask P Q) ↔ supports w P ∧ supports w Q := by
  rw [timesMask, supports_reduce]
  simp only [supports, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨m, ⟨p, hp, q, hq, rfl⟩, hw⟩
    exact ⟨⟨p, hp, fun i hi => hw i (by simp [Nat.testBit_or, hi])⟩,
      ⟨q, hq, fun i hi => hw i (by simp [Nat.testBit_or, hi])⟩⟩
  · rintro ⟨⟨p, hp, hwp⟩, q, hq, hwq⟩
    refine ⟨p ||| q, ⟨p, hp, q, hq, rfl⟩, fun i hi => ?_⟩
    rw [Nat.testBit_or, Bool.or_eq_true] at hi
    exact hi.elim (hwp i) (hwq i)

private theorem supports_sum {n : Nat} (w : Nat → Bool) (P : Fin n → List Nat) :
    supports w (sumMasks P) ↔ ∃ i, supports w (P i) := by
  rw [sumMasks, supports_reduce]
  simp only [supports, List.mem_flatMap, List.mem_finRange, true_and]
  exact ⟨fun ⟨m, ⟨i, hi⟩, hm⟩ => ⟨i, m, hi, hm⟩,
    fun ⟨i, m, hi, hm⟩ => ⟨m, ⟨i, hi⟩, hm⟩⟩

private def constantMask (b : Bool) : List Nat := if b then [0] else []
private theorem supports_constant (w : Nat → Bool) (b : Bool) :
    supports w (constantMask b) ↔ b = true := by
  cases b <;> simp [supports, constantMask]

private def atomMask (e : Option Nat) : List Nat :=
  e.elim [] fun j => [2 ^ j]

private theorem supports_atom (w : Nat → Bool) (e : Option Nat) :
    supports w (atomMask e) ↔ e.any w = true := by
  cases e with
  | none => simp [atomMask, supports]
  | some j => simp [atomMask, supports, Nat.testBit_two_pow]

private def edgeMasks (M : Mut 4) (i j : Fin 10) : List Nat :=
  if j ∈ roleSet role10 M.bar ∨ i ∈ roleSet role10 M.under then [] else
    atomMask (edgeIdx i j)

private theorem supports_edge (w : Nat → Bool) (M : Mut 4) (i j : Fin 10) :
    supports w (edgeMasks M i j) ↔ i ∈ M.graph (bitGraph w) role10 j := by
  rw [mem_mut_iff]
  by_cases hb : j ∈ roleSet role10 M.bar <;>
    by_cases hu : i ∈ roleSet role10 M.under
  · simp [edgeMasks, hb, hu, supports]
  · simp [edgeMasks, hb, hu, supports]
  · simp [edgeMasks, hb, hu, supports]
  · simp [edgeMasks, hb, hu, supports_atom, bitGraph]

private def impliesMasks (P Q : List Nat) : Bool :=
  P.all fun p => Q.any fun q => submask q p

private theorem supports_imp {w : Nat → Bool} {P Q : List Nat}
    (h : impliesMasks P Q = true) (hp : supports w P) : supports w Q := by
  obtain ⟨p, hp, hw⟩ := hp
  obtain ⟨q, hq, hs⟩ := List.any_eq_true.mp (List.all_eq_true.mp h p hp)
  exact ⟨q, hq, fun i hi => hw i (submask_bits hs hi)⟩

private def ancCheck (M : Mut 4) (S : Finset (Fin 10)) (A : Fin 10 → List Nat)
    (i : Fin 10) : Bool :=
  impliesMasks (constantMask (decide (i ∈ S))) (A i) &&
    (List.finRange 10).all (fun j => impliesMasks (timesMask (A j) (edgeMasks M i j)) (A i))

private theorem supports_ancestor (w : Nat → Bool) (M : Mut 4) (S : Finset (Fin 10))
    (A : Fin 10 → List Nat) (hA : ∀ i, ancCheck M S A i = true)
    (i : Fin 10) (hi : i ∈ ancestors (M.graph (bitGraph w) role10) S) :
    supports w (A i) := by
  unfold ancestors at hi
  generalize Fintype.card (Fin 10) = k at hi
  induction k generalizing i with
  | zero =>
    exact supports_imp (Bool.and_eq_true_iff.mp (hA i)).1 ((supports_constant _ _).mpr
      (decide_eq_true hi))
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hi
    rcases mem_union.mp hi with hi | hi
    · exact ih i hi
    · have hmem : ∃ j ∈ (addParents (M.graph (bitGraph w) role10))^[k] S,
          i ∈ M.graph (bitGraph w) role10 j := by
        simpa only [@mem_filter, mem_univ, true_and] using hi
      obtain ⟨j, hj, he⟩ := hmem
      exact supports_imp
        (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hA i)).2 j (List.mem_finRange j))
        ((supports_times _ _ _).mpr ⟨ih j hj, (supports_edge _ _ _ _).mpr he⟩)

private def moralMasks (M : Mut 4) (A : Fin 10 → List Nat) (i j : Fin 10) : List Nat :=
  plusMask (timesMask (A i) (edgeMasks M j i))
    (plusMask (timesMask (A j) (edgeMasks M i j))
      (sumMasks fun k => timesMask (A k) (timesMask (edgeMasks M i k) (edgeMasks M j k))))

private theorem supports_moral (w : Nat → Bool) (M : Mut 4) (S : Finset (Fin 10))
    (A : Fin 10 → List Nat) (hA : ∀ i, ancCheck M S A i = true) (i j : Fin 10)
    (h : moralAdj (M.graph (bitGraph w) role10) (ancestors (M.graph (bitGraph w) role10) S) i j) :
    supports w (moralMasks M A i j) := by
  unfold moralMasks
  simp only [supports_plus, supports_times, supports_sum, supports_edge]
  rcases h with ⟨hi, hj, h | h | ⟨k, hk, hki, hkj⟩⟩
  · exact Or.inl ⟨supports_ancestor w M S A hA i hi, h⟩
  · exact Or.inr (Or.inl ⟨supports_ancestor w M S A hA j hj, h⟩)
  · exact Or.inr (Or.inr ⟨k, supports_ancestor w M S A hA k hk, hki, hkj⟩)

private def reachCheck (M : Mut 4) (X Z : Finset (Fin 10)) (A R : Fin 10 → List Nat)
    (j : Fin 10) : Bool :=
  impliesMasks (constantMask (decide (j ∈ X \ Z))) (R j) &&
    (List.finRange 10).all (fun i => if j ∈ Z then true else
      impliesMasks (timesMask (R i) (moralMasks M A i j)) (R j))

private theorem supports_reach (w : Nat → Bool) (M : Mut 4) (X Y Z : Finset (Fin 10))
    (A R : Fin 10 → List Nat) (hA : ∀ i, ancCheck M (X ∪ Y ∪ Z) A i = true)
    (hR : ∀ i, reachCheck M X Z A R i = true)
    (j : Fin 10) (h : ¬ DSep (M.graph (bitGraph w) role10) X Y Z)
    (hy : Y = {j}) : supports w (R j) := by
  let G := M.graph (bitGraph w) role10
  have hd : ¬ DSepDir G X Y Z := by
    intro hd
    apply h
    obtain ⟨p, hp, hq, hh⟩ := color_of_dsepDir hd
    exact ⟨hd, dsepDir_of_color G Y X Z (fun i => ¬ p i) hq
      (fun i hi hz hnp => hnp (hp i hi hz))
      (fun i j hm hi hj => (hh i j (by simpa [union_comm X Y] using hm) hi hj).not)⟩
  obtain ⟨v, hv, hY⟩ := not_disjoint_iff.mp hd
  have he : v = j := by simpa only [hy, mem_singleton] using (mem_sdiff.mp hY).1
  subst v
  have aux (k : Nat) (i : Fin 10)
      (hi : i ∈ (addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z)^[k] (X \ Z)) :
      supports w (R i) := by
    induction k generalizing i with
    | zero =>
      exact supports_imp (Bool.and_eq_true_iff.mp (hR i)).1
        ((supports_constant _ _).mpr (decide_eq_true hi))
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hi
      rcases mem_union.mp hi with hi | hi
      · exact ih i hi
      · have hmem : i ∉ Z ∧ ∃ p ∈
            (addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z)^[k] (X \ Z),
            moralAdj G (ancestors G (X ∪ Y ∪ Z)) p i := by
          simpa only [@mem_filter, mem_univ, true_and] using hi
        obtain ⟨hz, p, hp, hm⟩ := hmem
        have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (hR i)).2 p (List.mem_finRange p)
        rw [ite_eq_right hz] at hh
        exact supports_imp hh ((supports_times _ _ _).mpr
          ⟨ih p hp, supports_moral w M (X ∪ Y ∪ Z) A hA p i hm⟩)
  exact aux _ j hv

private structure SeparationCertificate where
  mutation : Mut 4
  x : Fin 4
  y : Fin 4
  z : List (Fin 4)
  a : Fin 10 → List Nat
  r : Fin 10 → List Nat

private def SeparationCertificate.check (s : SeparationCertificate) (i : Fin 10) : Bool :=
  ancCheck s.mutation (roleSet role10 [s.x] ∪ roleSet role10 [s.y] ∪ roleSet role10 s.z) s.a i &&
    reachCheck s.mutation (roleSet role10 [s.x]) (roleSet role10 s.z) s.a s.r i

private theorem SeparationCertificate.sound (s : SeparationCertificate)
    (hs : ∀ i, s.check i = true) (w : Nat → Bool)
    (h : ¬ DSep (s.mutation.graph (bitGraph w) role10) (roleSet role10 [s.x])
      (roleSet role10 [s.y]) (roleSet role10 s.z)) :
    supports w (s.r (role10 s.y)) :=
  supports_reach w s.mutation _ _ _ s.a s.r
    (fun i => (Bool.and_eq_true_iff.mp (hs i)).1) (fun i => (Bool.and_eq_true_iff.mp (hs i)).2)
    _ h (by simp)

private def marginalTY : SeparationCertificate :=
  ⟨⟨[], [0]⟩, 1, 0, [],
    ![[0],
     [0],
     [64, 128, 768, 1280],
     [512, 1024, 2112, 2176],
     [4096],
     [8192],
     [16384],
     [32768],
     [65536],
     [131136, 131200, 131584, 132096]],
    ![[8, 80, 192, 544, 784, 896, 1344, 1536, 2144, 2688, 3136, 4096, 8320, 9472, 17408, 18560, 32832, 33536, 66048, 67648, 131712, 132160],
     [0],
     [72, 80, 128, 608, 776, 784, 800, 1280, 1600, 2144, 3136, 4160, 4864, 17472, 32832, 33536, 66112, 66304, 67648, 132160],
     [520, 544, 592, 704, 784, 896, 1024, 2120, 2128, 2144, 2176, 4608, 6208, 8832, 33344, 33536, 34880, 66048, 67648, 131712],
     [4096],
     [8200, 8272, 8320, 8736, 8976, 9472, 9728, 10336, 11328, 12288, 25600, 41024, 41728, 74240, 75840, 140352],
     [16392, 16464, 16576, 16928, 17168, 17280, 17408, 18528, 18560, 20480, 24704, 49216, 49920, 82432, 84032, 148096],
     [32768],
     [65536],
     [131144, 131152, 131200, 131592, 131616, 131856, 132096, 133216, 135232, 135680, 163904, 164608, 197120, 198720]]⟩

set_option maxHeartbeats 10000000 in
private theorem marginalTY_checked (i : Fin 10) : marginalTY.check i = true := by
  fin_cases i <;> decide +kernel

private def conditionalAT : SeparationCertificate :=
  ⟨⟨[], []⟩, 2, 0, [3],
    ![[0],
     [8, 16, 32],
     [0],
     [0],
     [4096],
     [8192],
     [16384],
     [32768],
     [65536],
     [131072]],
    ![[2, 17, 24, 52, 64, 136, 161, 164, 260, 289, 296, 4112, 4256, 4384, 8192, 16432, 16544, 16640, 32776, 32801, 32804, 36896, 49184, 65556, 65800, 81936, 131076, 131105, 131112, 135200, 147456, 196616],
     [10, 16, 35, 38, 72, 97, 100, 136, 160, 268, 288, 4130, 4192, 8200, 8225, 8228, 12320, 16418, 16480, 16648, 24608, 32776, 32800, 65800, 131084, 131104, 147464, 196616],
     [0],
     [],
     [4098, 4112, 4160, 4232, 4256, 4356, 4384, 12288, 20736, 36872, 36896, 69896, 135172, 135200, 151552, 200712],
     [8192],
     [16386, 16401, 16408, 16432, 16448, 16520, 16544, 16640, 20496, 24576, 49160, 49184, 81936, 147456],
     [32768],
     [65542, 65546, 65552, 65571, 65604, 65608, 65633, 65672, 65696, 65792, 69666, 69728, 73732, 73736, 73761, 77856, 81922, 81984, 90112, 98312, 98336, 196608],
     [131072]]⟩

set_option maxHeartbeats 10000000 in
private theorem conditionalAT_checked (i : Fin 10) : conditionalAT.check i = true := by
  fin_cases i <;> decide +kernel

private def conditionalYA : SeparationCertificate :=
  ⟨⟨[], []⟩, 1, 2, [3, 0],
    ![[0],
     [0],
     [0],
     [0],
     [4096],
     [8192],
     [16384],
     [32768],
     [65536],
     [131072]],
    ![[],
     [0],
     [16, 72, 128, 288, 4160, 8200, 12288, 16480, 16648, 20736, 24608, 32768, 65792, 81984, 90112, 131104, 147464, 151552, 196608],
     [],
     [4096],
     [8200, 8208, 8320, 8480, 12288, 24608, 40960, 73984, 90112, 139296, 204800],
     [16392, 16416, 16464, 16576, 16656, 16768, 20480, 24592, 24704, 49216, 49408, 57344, 81920, 147472, 147584, 180224],
     [32768],
     [65536],
     [131088, 131104, 131144, 131200, 135232, 139272, 143360, 147464, 151552, 163840, 196608]]⟩

set_option maxHeartbeats 10000000 in
private theorem conditionalYA_checked (i : Fin 10) : conditionalYA.check i = true := by
  fin_cases i <;> decide +kernel

private def conditionalTY : SeparationCertificate :=
  ⟨⟨[], [0]⟩, 1, 0, [2, 3],
    ![[0],
     [0],
     [0],
     [0],
     [4096],
     [8192],
     [16384],
     [32768],
     [65536],
     [131072]],
    ![[8, 4096, 8208, 16416, 40960, 81920, 139296, 147472, 180224, 204800],
     [0],
     [],
     [],
     [4096],
     [8200, 8208, 12288, 24608, 40960, 90112, 139296, 204800],
     [16392, 16416, 20480, 24592, 57344, 81920, 147472, 180224],
     [32768],
     [65536],
     [131088, 131104, 139272, 143360, 147464, 151552, 163840, 196608]]⟩

set_option maxHeartbeats 10000000 in
private theorem conditionalTY_checked (i : Fin 10) : conditionalTY.check i = true := by
  fin_cases i <;> decide +kernel

private def barAT : SeparationCertificate :=
  ⟨⟨[0], []⟩, 2, 0, [3],
    ![[0],
     [16, 32],
     [0],
     [0],
     [4112, 4128],
     [8192],
     [16384],
     [32768],
     [65536],
     [131072]],
    ![[2, 17, 52, 161, 164, 260, 289, 32801, 32804, 65556, 131076, 131105],
     [16, 35, 38, 160, 288, 32800, 131104],
     [0],
     [],
     [4112, 4131, 4134, 4256, 4384, 36896, 135200],
     [8192],
     [16390, 16405, 16419, 16432, 16544, 16640, 49184, 81936, 147456],
     [32768],
     [65542, 65552, 65571, 65696, 65792, 98336, 196608],
     [131072]]⟩

set_option maxHeartbeats 10000000 in
private theorem barAT_checked (i : Fin 10) : barAT.check i = true := by
  fin_cases i <;> decide +kernel

private def marginalBT : SeparationCertificate :=
  ⟨⟨[], [0]⟩, 3, 0, [],
    ![[0],
     [8, 32, 80, 272],
     [64, 136, 160, 256],
     [0],
     [4096],
     [8192],
     [16384],
     [32776, 32800, 32832, 33024],
     [65536],
     [131072]],
    ![[40, 112, 224, 280, 320, 392, 512, 1032, 1104, 2112, 2184, 4128, 4368, 8352, 8448, 16384, 32864, 33032, 65544, 65616, 131136, 131208],
     [32, 272, 328, 392, 520, 592, 1032, 1104, 2120, 2128, 2184, 8456, 16392, 16464, 33032, 65544, 65616, 131144, 131152, 131208],
     [104, 112, 160, 256, 576, 648, 1096, 1104, 1160, 2112, 2184, 4192, 16448, 16520, 32864, 65608, 65616, 65672, 131136, 131208],
     [0],
     [4128, 4368, 4416, 4488, 4608, 5128, 5200, 6208, 6280, 12544, 20480, 37128, 69640, 69712, 135232, 135304],
     [8232, 8304, 8352, 8448, 8704, 9224, 9296, 10304, 10376, 12320, 24576, 41056, 73736, 73808, 139328, 139400],
     [16384],
     [32800, 33024, 33288, 33344, 33800, 33872, 34880, 34952, 49160, 49216, 98312, 98384, 163904, 163976],
     [65536],
     [131072]]⟩

set_option maxHeartbeats 10000000 in
private theorem marginalBT_checked (i : Fin 10) : marginalBT.check i = true := by
  fin_cases i <;> decide +kernel

private def barYB : SeparationCertificate :=
  ⟨⟨[0], []⟩, 1, 3, [0],
    ![[0],
     [0],
     [128, 256],
     [0],
     [4096],
     [8320, 8448],
     [16384],
     [32768],
     [65536],
     [131072]],
    ![[],
     [0],
     [128, 272, 288, 1280, 33024, 65792],
     [32, 272, 384, 1024, 2176, 33024, 65536, 131200],
     [4096],
     [8320, 8464, 8480, 9472, 41216, 73984],
     [16416, 16656, 16768, 17408, 18560, 49408, 81920, 147584],
     [32768],
     [65536],
     [131104, 131200, 131344, 132096, 164096, 196608]]⟩

set_option maxHeartbeats 10000000 in
private theorem barYB_checked (i : Fin 10) : barYB.check i = true := by
  fin_cases i <;> decide +kernel

private def treatmentAncestors : Fin 10 → List Nat :=
  ![[4, 33, 162, 258, 273],
     [12, 32, 84, 266, 272],
     [68, 97, 140, 160, 256],
     [0],
     [4100, 4128, 4354, 4368],
     [8196, 8225, 8352, 8448],
     [16384],
     [32780, 32800, 32836, 33024],
     [65536],
     [131072]]

set_option maxHeartbeats 10000000 in
private theorem treatmentAncestors_checked (i : Fin 10) :
    ancCheck ⟨[], []⟩ {role10 3} treatmentAncestors i = true := by
  fin_cases i <;> decide +kernel

private def badMasks : List Nat :=
  timesMask
    (plusMask (marginalTY.r (role10 0))
      (timesMask (conditionalAT.r (role10 0)) (conditionalYA.r (role10 2))))
    (plusMask
      (plusMask (conditionalTY.r (role10 0))
        (timesMask (conditionalAT.r (role10 0))
          (plusMask (treatmentAncestors (role10 0)) (barAT.r (role10 0)))))
      (timesMask (marginalBT.r (role10 0)) (barYB.r (role10 3))))

private theorem failed_logic {a b c d e f g k pa pb pc pd pe pf pg pk : Prop}
    (h : ¬ ((a ∧ b) ∨ (a ∧ c) ∨ (d ∧ (b ∨ (¬ k ∧ e)) ∧ f) ∨
      (d ∧ (b ∨ (¬ k ∧ e)) ∧ g)))
    (ha : ¬ a → pa) (hb : ¬ b → pb) (hc : ¬ c → pc) (hd : ¬ d → pd)
    (he : ¬ e → pe) (hf : ¬ f → pf) (hg : ¬ g → pg) (hk : k → pk) :
    (pa ∨ (pb ∧ pc)) ∧ ((pd ∨ (pb ∧ (pk ∨ pe))) ∨ (pf ∧ pg)) := by
  classical
  constructor
  · by_cases ha' : a
    · exact Or.inr ⟨hb (fun h' => h (Or.inl ⟨ha', h'⟩)),
        hc (fun h' => h (Or.inr (Or.inl ⟨ha', h'⟩)))⟩
    · exact Or.inl (ha ha')
  · by_cases hd' : d
    · by_cases hm : b ∨ (¬ k ∧ e)
      · exact Or.inr ⟨hf (fun h' => h (Or.inr (Or.inr (Or.inl ⟨hd', hm, h'⟩)))),
          hg (fun h' => h (Or.inr (Or.inr (Or.inr ⟨hd', hm, h'⟩))))⟩
      · refine Or.inl (Or.inr ⟨hb (fun h' => hm (Or.inl h')), ?_⟩)
        by_cases hk' : k
        · exact Or.inl (hk hk')
        · exact Or.inr (he (fun h' => hm (Or.inr ⟨hk', h'⟩)))
    · exact Or.inl (Or.inl (hd hd'))

set_option maxHeartbeats 2000000 in
private theorem failureSupports (w : Nat → Bool) (h : ¬ C.Holds (bitGraph w) role10) :
    supports w badMasks := by
  have h₁ := marginalTY.sound marginalTY_checked w
  have h₂ := conditionalAT.sound conditionalAT_checked w
  have h₃ := conditionalYA.sound conditionalYA_checked w
  have h₄ := conditionalTY.sound conditionalTY_checked w
  have h₅ := barAT.sound barAT_checked w
  have h₆ := marginalBT.sound marginalBT_checked w
  have h₇ := barYB.sound barYB_checked w
  have h₈ : role10 0 ∈ ancestors ((⟨[], []⟩ : Mut 4).graph (bitGraph w) role10) {role10 3} →
      supports w (treatmentAncestors (role10 0)) :=
    supports_ancestor w _ _ _ treatmentAncestors_checked _
  dsimp only [marginalTY, conditionalAT, conditionalYA, conditionalTY, barAT, marginalBT,
    barYB] at h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [C, Crit.Holds] at h
  simp only [badMasks, supports_plus, supports_times]
  exact failed_logic h h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈

private def patterns0 : List Nat := [8, 17, 18, 52]
private def patterns1 : List Nat := [84, 112, 130, 161]
private def patterns2 : List Nat := [164, 196, 224, 276]
private def patterns3 : List Nat := [289, 290, 292, 336]
private def patterns4 : List Nat := [352, 388, 448, 544]
private def patterns5 : List Nat := [784, 896, 1104, 1344]
private def patterns6 : List Nat := [1536, 2144, 2240, 2688]
private def patterns7 : List Nat := [3136, 4096, 8208, 8324]
private def patterns8 : List Nat := [8352, 8480, 8576, 9472]
private def patterns9 : List Nat := [16432, 16480, 16544, 16656]
private def patterns10 : List Nat := [16672, 16768, 17408, 18560]
private def patterns11 : List Nat := [24608, 32770, 32801, 32804]
private def patterns12 : List Nat := [32836, 32864, 33028, 33088]
private def patterns13 : List Nat := [33536, 40960, 49184, 49408]
private def patterns14 : List Nat := [65556, 65616, 65794, 65796]
private def patterns15 : List Nat := [65856, 66048, 67648, 73984]
private def patterns16 : List Nat := [81936, 81984, 82176, 90112]
private def patterns17 : List Nat := [131092, 131105, 131106, 131108]
private def patterns18 : List Nat := [131168, 131204, 131264, 131712]
private def patterns19 : List Nat := [132160, 139296, 147472, 147488]
private def patterns20 : List Nat := [147584, 163844, 180224, 196610]
private def patterns21 : List Nat := [196612, 196672, 204800, 212992]

private def counterPatterns : List Nat :=
  patterns0 ++ patterns1 ++ patterns2 ++ patterns3 ++
  patterns4 ++ patterns5 ++ patterns6 ++ patterns7 ++
  patterns8 ++ patterns9 ++ patterns10 ++ patterns11 ++
  patterns12 ++ patterns13 ++ patterns14 ++ patterns15 ++
  patterns16 ++ patterns17 ++ patterns18 ++ patterns19 ++
  patterns20 ++ patterns21

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 12000 in
private theorem badMasks_covered : impliesMasks badMasks counterPatterns = true := by
  decide +kernel

private def hidden {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n) (p : Fin 6) : Prop :=
  ∃ v ∉ univ.image r, RelayEdge G (univ.image r) v (r (pair p).1) ∧
    RelayEdge G (univ.image r) v (r (pair p).2)

private def roleWarrant {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n) (k : Nat) : Prop :=
  ∃ i j : Fin 4, i ≠ j ∧ roleIdx i j = k ∧ RelayEdge G (univ.image r) (r i) (r j)

private def warrants {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n) (k : Nat) : Prop :=
  roleWarrant G r k ∨ ∃ p : Fin 6, 12 + p.val = k ∧ hidden G r p

private noncomputable def graphBits {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n)
    (k : Nat) : Bool := by
  classical
  exact decide (warrants G r k)

private theorem graphBits_iff {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n) (k : Nat) :
    graphBits G r k = true ↔ warrants G r k := by
  classical
  simp [graphBits]

private theorem roleIdx_lt (i j : Fin 4) (h : i ≠ j) : roleIdx i j < 12 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | decide

private theorem roleIdx_inj (i j a b : Fin 4) (hij : i ≠ j) (hab : a ≠ b)
    (h : roleIdx i j = roleIdx a b) : i = a ∧ j = b := by
  have hh : ∀ i j a b : Fin 4, i ≠ j → a ≠ b → roleIdx i j = roleIdx a b →
      i = a ∧ j = b := by decide +kernel
  exact hh i j a b hij hab h

private theorem roleBit_iff {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n)
    (i j : Fin 4) (hne : i ≠ j) :
    graphBits G r (roleIdx i j) = true ↔ RelayEdge G (univ.image r) (r i) (r j) := by
  rw [graphBits_iff]
  constructor
  · rintro (⟨a, b, hab, he, hp⟩ | ⟨p, he, _⟩)
    · obtain ⟨rfl, rfl⟩ := roleIdx_inj a b i j hab hne he
      exact hp
    · have ht := roleIdx_lt i j hne
      omega
  · exact fun h => Or.inl ⟨i, j, hne, rfl, h⟩

private theorem rootBit_iff {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n) (p : Fin 6) :
    graphBits G r (12 + p.val) = true ↔ hidden G r p := by
  rw [graphBits_iff]
  constructor
  · rintro (⟨a, b, hab, he, _⟩ | ⟨q, he, hh⟩)
    · have ht := roleIdx_lt a b hab
      omega
    · have h : q = p := Fin.ext (by omega)
      simpa only [h] using hh
  · exact fun h => Or.inr ⟨p, rfl, h⟩

private theorem edgeIdx_roles (i j : Fin 4) :
    edgeIdx (role10 i) (role10 j) = if i = j then none else some (roleIdx i j) := by
  change edgeIdx (Fin.castAdd 6 i) (Fin.castAdd 6 j) = _
  simp [edgeIdx, Fin.addCases_left]

private theorem edgeIdx_root_role (p : Fin 6) (j : Fin 4) :
    edgeIdx (root10 p) (role10 j) =
      if j = (pair p).1 ∨ j = (pair p).2 then some (12 + p.val) else none := by
  change edgeIdx (Fin.natAdd 4 p) (Fin.castAdd 6 j) = _
  simp [edgeIdx, Fin.addCases_right, Fin.addCases_left]

private theorem edgeIdx_into_root (i : Fin 10) (p : Fin 6) : edgeIdx i (root10 p) = none := by
  change edgeIdx i (Fin.natAdd 4 p) = _
  induction i using Fin.addCases (m := 4) (n := 6) <;> simp [edgeIdx]

private theorem root10_not_role (p : Fin 6) : root10 p ∉ univ.image role10 := by
  intro h
  obtain ⟨i, _, he⟩ := mem_image.mp h
  have he' := congrArg Fin.val he
  change i.val = 4 + p.val at he'
  omega

private theorem paired (i j : Fin 4) (h : i < j) :
    ∃ p : Fin 6, pair p = (i, j) := by
  have ht : ∀ i j : Fin 4, i < j → ∃ p : Fin 6, pair p = (i, j) := by decide +kernel
  exact ht i j h

private theorem relay_lt {n : Nat} {G : Graph (Fin n)} {rank : Fin n → Nat}
    (hr : ∀ i, ∀ j ∈ G i, rank j < rank i) {roles : Finset (Fin n)} {u v : Fin n}
    (h : RelayEdge G roles u v) : rank u < rank v := by
  have aux {w : Fin n} (p : RelayPath G roles u w) : rank u ≤ rank w := by
    induction p with
    | start => exact le_rfl
    | step _ he _ ih => exact ih.trans (hr _ _ he).le
  obtain ⟨w, hp, he⟩ := h
  exact (aux hp).trans_lt (hr _ _ he)

private theorem bit_projection {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n)
    (hG : Acyclic G) (M : Mut 4) :
    ProjectionWitness (M.graph G r) (M.graph (bitGraph (graphBits G r)) role10) r role10 := by
  obtain ⟨rank, hr⟩ := hG
  have sub : (M.graph G r).Sub G := fun i j h => ((mem_mut_iff M G r j i).mp h).1
  have role_mem (l : List (Fin 4)) (j : Fin 4) :
      r j ∈ roleSet r l ↔ role10 j ∈ roleSet role10 l := by
    simp [roleSet_image, r.injective.eq_iff, role10.injective.eq_iff]
  have not_bar (u v : Fin n) (h : RelayEdge (M.graph G r) (univ.image r) u v) :
      v ∉ roleSet r M.bar := by
    obtain ⟨p, _, hp⟩ := h
    exact ((mem_mut_iff M G r p v).mp hp).2.1
  have not_under (u v : Fin n) (h : RelayEdge (M.graph G r) (univ.image r) u v) :
      u ∉ roleSet r M.under := by
    obtain ⟨p, hp⟩ := h.source_has_child
    exact ((mem_mut_iff M G r u p).mp hp).2.2
  constructor
  · intro i j h
    have ht := relay_lt hr (h.mono sub)
    have hne : i ≠ j := fun he => (lt_irrefl _ (he ▸ ht))
    apply (mem_mut_iff M _ role10 _ _).mpr
    refine ⟨?_, fun he => not_bar _ _ h ((role_mem M.bar j).mpr he),
      fun he => not_under _ _ h ((role_mem M.under i).mpr he)⟩
    simp [bitGraph, edgeIdx_roles, hne, (roleBit_iff G r i j hne).mpr (h.mono sub)]
  · intro v hv i j hne hi hj
    have mk (a b : Fin 4) (hab : a < b)
        (ha : RelayEdge (M.graph G r) (univ.image r) v (r a))
        (hb : RelayEdge (M.graph G r) (univ.image r) v (r b)) :
        ∃ u ∉ univ.image role10, u ∈ M.graph (bitGraph (graphBits G r)) role10 (role10 a) ∧
          u ∈ M.graph (bitGraph (graphBits G r)) role10 (role10 b) := by
      obtain ⟨p, hp⟩ := paired a b hab
      have hex : hidden G r p := ⟨v, hv, by simpa only [hp] using ha.mono sub,
        by simpa only [hp] using hb.mono sub⟩
      have hbit := (rootBit_iff G r p).mpr hex
      have hnot : root10 p ∉ roleSet role10 M.under := by
        rw [roleSet_image]
        intro h
        obtain ⟨k, _, hk⟩ := mem_image.mp h
        exact root10_not_role p (mem_image.mpr ⟨k, mem_univ _, hk⟩)
      exact ⟨root10 p, root10_not_role p,
        (mem_mut_iff M _ role10 _ _).mpr ⟨by simp [bitGraph, edgeIdx_root_role, hp, hbit],
          fun he => not_bar _ _ ha ((role_mem M.bar a).mpr he), hnot⟩,
        (mem_mut_iff M _ role10 _ _).mpr ⟨by simp [bitGraph, edgeIdx_root_role, hp, hbit],
          fun he => not_bar _ _ hb ((role_mem M.bar b).mpr he), hnot⟩⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact mk i j hlt hi hj
    · obtain ⟨u, hu, huj, hui⟩ := mk j i hgt hj hi
      exact ⟨u, hu, hui, huj⟩

private theorem bit_holds {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n) (hG : Acyclic G)
    (h : C.Holds (bitGraph (graphBits G r)) role10) : C.Holds G r := by
  let e := role10
  have hd (M : Mut 4) (X Y Z : List (Fin 4))
      (hs : DSep (M.graph (bitGraph (graphBits G r)) e) (roleSet e X) (roleSet e Y) (roleSet e Z)) :
      DSep (M.graph G r) (roleSet r X) (roleSet r Y) (roleSet r Z) := by
    simpa only [roleSet_image] using (bit_projection G r hG M).dsep _ _ _
      (by simpa only [roleSet_image] using hs)
  have ha (M : Mut 4) (t b : Fin 4)
      (hs : e t ∉ ancestors (M.graph (bitGraph (graphBits G r)) e) {e b}) :
      r t ∉ ancestors (M.graph G r) {r b} := by
    intro hcontra
    apply hs
    simpa only [image_singleton] using (bit_projection G r hG M).ancestors_role {b} t
      (by simpa only [image_singleton] using hcontra)
  simp only [C, Crit.Holds] at h ⊢
  have ha' :
      DSep ((⟨[], []⟩ : Mut 4).graph (bitGraph (graphBits G r)) e) (roleSet e [2]) (roleSet e [0])
          (roleSet e [3]) ∨
        (e 0 ∉ ancestors ((⟨[], []⟩ : Mut 4).graph (bitGraph (graphBits G r)) e) {e 3} ∧
          DSep ((⟨[0], []⟩ : Mut 4).graph (bitGraph (graphBits G r)) e)
            (roleSet e [2]) (roleSet e [0]) (roleSet e [3])) →
      DSep ((⟨[], []⟩ : Mut 4).graph G r) (roleSet r [2]) (roleSet r [0]) (roleSet r [3]) ∨
        (r 0 ∉ ancestors ((⟨[], []⟩ : Mut 4).graph G r) {r 3} ∧
          DSep ((⟨[0], []⟩ : Mut 4).graph G r) (roleSet r [2]) (roleSet r [0]) (roleSet r [3])) := by
    rintro (hs | ⟨hn, hs⟩)
    · exact Or.inl (hd _ _ _ _ hs)
    · exact Or.inr ⟨ha _ _ _ hn, hd _ _ _ _ hs⟩
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inl ⟨hd _ _ _ _ h1, hd _ _ _ _ h2⟩
  · exact Or.inr (Or.inl ⟨hd _ _ _ _ h1, hd _ _ _ _ h2⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hd _ _ _ _ h1, ha' h2, hd _ _ _ _ h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hd _ _ _ _ h1, ha' h2, hd _ _ _ _ h3⟩))

private def activeRoots (m : Nat) : List (Fin 6) :=
  (List.finRange 6).filter fun p => m.testBit (12 + p.val)

private abbrev patternSize (m : Nat) : Nat := 4 + (activeRoots m).length

private def patternRole (m : Nat) : Fin 4 ↪ Fin (patternSize m) :=
  Fin.castLEEmb (by simp [patternSize])

private def patternVertex (m : Nat) (i : Fin (patternSize m)) : Fin 10 :=
  Fin.addCases (fun j : Fin 4 => role10 j)
    (fun p : Fin (activeRoots m).length => root10 ((activeRoots m).get p)) i

private def patternGraph (m : Nat) : Graph (Fin (patternSize m)) := fun j =>
  univ.filter fun i => (edgeIdx (patternVertex m i) (patternVertex m j)).any m.testBit

private def parentState (m : Nat) (i : Fin (patternSize m)) (x : Fin (patternSize m) → Fin 2) :
    Nat :=
  ((List.finRange (patternSize m)).map fun j => if j ∈ patternGraph m i then
    2 ^ j.val * (x j).val else 0).sum

private def salt (m : Nat) : Nat :=
  if m = 131168 ∨ m = 147584 ∨ m = 196610 ∨ m = 196672 then 2 else 1

private def weight (m : Nat) (i : Fin (patternSize m)) (x : Fin (patternSize m) → Fin 2) :
    Nat :=
  if i.val < 4 then
    let a := parentState m i x + 31 * i.val + 17 * salt m
    1 + (a ^ 3 + 7 * a ^ 2 + 13 * a + salt m) % 15
  else 8

private theorem weight_bounds (m : Nat) (i : Fin (patternSize m))
    (x : Fin (patternSize m) → Fin 2) : 0 < weight m i x ∧ weight m i x < 16 := by
  unfold weight
  split
  · dsimp only
    omega
  · decide

private theorem weight_local (m : Nat) (i : Fin (patternSize m))
    (x x' : Fin (patternSize m) → Fin 2) (h : ∀ j ∈ patternGraph m i, x j = x' j) :
    weight m i x = weight m i x' := by
  have he : parentState m i x = parentState m i x' := by
    unfold parentState
    congr 1
    apply List.map_congr_left
    intro j _
    by_cases hj : j ∈ patternGraph m i
    · simp only [hj, ite_true, h j hj]
    · simp only [hj, ite_false]
  simp only [weight, he]

private def ratWeight (m : Nat) (i : Fin (patternSize m))
    (x : Fin (patternSize m) → Fin 2) (v : Fin 2) : ℚ :=
  let p : ℚ := (weight m i x : ℚ) / 16
  if v = 1 then p else 1 - p

private def patternModel (m : Nat) :
    RatModel (patternGraph m) (fun _ => Fin 2) where
  cpt := ratWeight m
  local_ i x x' h := by funext v; simp only [ratWeight, weight_local m i x x' h]
  pos i x v := by
    have hz : (0 : ℚ) < (weight m i x : ℚ) := by exact_mod_cast (weight_bounds m i x).1
    have ht : (weight m i x : ℚ) < 16 := by exact_mod_cast (weight_bounds m i x).2
    unfold ratWeight
    split <;> linarith
  norm i x := by
    rw [Fin.sum_univ_two]
    simp [ratWeight]

private def differs (m : Nat) : Prop :=
  let M := patternModel m
  let e := patternRole m
  let z : Fin (patternSize m) → Fin 2 := fun _ => 1
  (F.map e).eval M.joint z ≠ marg (M.doJoint {e 0} z) {e 1} z

private instance (m : Nat) : Decidable (differs m) := by
  unfold differs; infer_instance

section
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000

private theorem patternCheck0 : patterns0.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck1 : patterns1.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck2 : patterns2.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck3 : patterns3.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck4 : patterns4.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck5 : patterns5.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck6 : patterns6.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck7 : patterns7.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck8 : patterns8.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck9 : patterns9.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck10 : patterns10.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck11 : patterns11.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck12 : patterns12.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck13 : patterns13.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck14 : patterns14.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck15 : patterns15.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck16 : patterns16.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck17 : patterns17.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck18 : patterns18.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck19 : patterns19.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck20 : patterns20.all (fun m => decide (differs m)) = true := by
  decide +kernel
private theorem patternCheck21 : patterns21.all (fun m => decide (differs m)) = true := by
  decide +kernel

private theorem all_patterns_differ :
    counterPatterns.all (fun m => decide (differs m)) = true := by
  simp only [counterPatterns, List.all_append, patternCheck0, patternCheck1, patternCheck2, patternCheck3, patternCheck4, patternCheck5, patternCheck6,
    patternCheck7, patternCheck8, patternCheck9, patternCheck10, patternCheck11, patternCheck12, patternCheck13,
    patternCheck14, patternCheck15, patternCheck16, patternCheck17, patternCheck18, patternCheck19, patternCheck20,
    patternCheck21, Bool.and_self]
end

private theorem pattern_discrepancy (m : Nat) (h : m ∈ counterPatterns) :
    let e := patternRole m
    let M := (patternModel m).toModel
    let z : Fin (patternSize m) → Fin 2 := fun _ => 1
    (F.map e).eval M.joint z ≠ M.effect (e 0) (e 1) z := by
  have hn : differs m := of_decide_eq_true (List.all_eq_true.mp all_patterns_differ m h)
  unfold differs at hn
  dsimp only at hn ⊢
  rw [RatModel.toModel_joint, IdTheory.eval_cast, Model.effect, RatModel.toModel_doJoint,
    IdTheory.marg_cast]
  exact_mod_cast hn

private def atRoot (m : Nat) (p : Fin (activeRoots m).length) : Fin 6 :=
  (activeRoots m).get p

private theorem active_bit (m : Nat) (p : Fin (activeRoots m).length) :
    m.testBit (12 + (atRoot m p).val) = true := by
  have hp : atRoot m p ∈ activeRoots m := List.get_mem _ _
  unfold activeRoots at hp
  exact (List.mem_filter.mp hp).2

private theorem patternVertex_role (m : Nat) (i : Fin 4) :
    patternVertex m (patternRole m i) = role10 i := by
  change patternVertex m (Fin.castAdd (activeRoots m).length i) = _
  simp [patternVertex]

private theorem patternVertex_root (m : Nat) (p : Fin (activeRoots m).length) :
    patternVertex m (Fin.natAdd 4 p) = root10 (atRoot m p) := by
  simp [patternVertex, atRoot]

private theorem active_witness {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n) (m : Nat)
    (h : ∀ i, m.testBit i = true → graphBits G r i = true) (p : Fin (activeRoots m).length) :
    hidden G r (atRoot m p) :=
  (rootBit_iff G r _).mp (h _ (active_bit m p))

private noncomputable def patternHost {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n)
    (m : Nat) (h : ∀ i, m.testBit i = true → graphBits G r i = true)
    (i : Fin (patternSize m)) : Fin n :=
  Fin.addCases (fun j : Fin 4 => r j)
    (fun p : Fin (activeRoots m).length => (active_witness G r m h p).choose) i

private theorem patternHost_left {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n)
    (m : Nat) (h : ∀ i, m.testBit i = true → graphBits G r i = true) (i : Fin 4) :
    patternHost G r m h (Fin.castAdd (activeRoots m).length i) = r i := by
  simp only [patternHost, Fin.addCases_left]

private theorem patternHost_right {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n)
    (m : Nat) (h : ∀ i, m.testBit i = true → graphBits G r i = true)
    (p : Fin (activeRoots m).length) :
    patternHost G r m h (Fin.natAdd 4 p) = (active_witness G r m h p).choose := by
  simp only [patternHost, Fin.addCases_right]

private theorem patternHost_roles {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n)
    (m : Nat) (h : ∀ i, m.testBit i = true → graphBits G r i = true)
    (j : Fin 4) (i : Fin (patternSize m)) : patternHost G r m h i = r j ↔ i = patternRole m j := by
  change patternHost G r m h i = r j ↔ i = Fin.castAdd (activeRoots m).length j
  induction i using Fin.addCases (m := 4) (n := (activeRoots m).length) with
  | left i => simp [patternHost, r.injective.eq_iff]
  | right p =>
    have hn := (active_witness G r m h p).choose_spec.1
    have hne : (active_witness G r m h p).choose ≠ r j :=
      fun he => hn (he.symm ▸ mem_image_of_mem _ (mem_univ j))
    have hne' : Fin.natAdd 4 p ≠ Fin.castAdd (activeRoots m).length j := by
      intro he
      have hv := congrArg Fin.val he
      change 4 + p.val = j.val at hv
      omega
    simp only [patternHost, Fin.addCases_right, hne, hne']

private theorem patternHost_edges {n : Nat} (G : Graph (Fin n)) (r : Fin 4 ↪ Fin n)
    (m : Nat) (h : ∀ i, m.testBit i = true → graphBits G r i = true)
    (s u : Fin (patternSize m)) (he : u ∈ patternGraph m s) :
    RelayEdge G (univ.image r) (patternHost G r m h u) (patternHost G r m h s) := by
  have hm : (edgeIdx (patternVertex m u) (patternVertex m s)).any m.testBit = true := by
    simpa [patternGraph] using he
  induction s using Fin.addCases (m := 4) (n := (activeRoots m).length) with
  | left j =>
    have hv : patternVertex m (Fin.castAdd (activeRoots m).length j) = role10 j :=
      patternVertex_role m j
    rw [hv] at hm
    rw [patternHost_left]
    induction u using Fin.addCases (m := 4) (n := (activeRoots m).length) with
    | left i =>
      have hu : patternVertex m (Fin.castAdd (activeRoots m).length i) = role10 i :=
        patternVertex_role m i
      rw [hu, edgeIdx_roles] at hm
      rw [patternHost_left]
      by_cases hn : i = j
      · simp [hn] at hm
      · exact (roleBit_iff G r i j hn).mp (h _ (by simpa [hn] using hm))
    | right p =>
      rw [patternVertex_root, edgeIdx_root_role] at hm
      rw [patternHost_right]
      have hp : j = (pair (atRoot m p)).1 ∨ j = (pair (atRoot m p)).2 := by
        by_contra hn
        simp [hn] at hm
      rcases hp with he | he
      · exact he.symm ▸ (active_witness G r m h p).choose_spec.2.1
      · exact he.symm ▸ (active_witness G r m h p).choose_spec.2.2
  | right p =>
    simp [patternVertex_root, edgeIdx_into_root] at hm

theorem necessary : Necessary F C := by
  intro n G hG r hr hvalid
  let r' : Fin 4 ↪ Fin n := ⟨r, hr⟩
  by_contra hfail
  have hb : ¬ C.Holds (bitGraph (graphBits G r')) role10 :=
    fun hh => hfail (bit_holds G r' hG hh)
  obtain ⟨m, hm, hw⟩ := supports_imp badMasks_covered (failureSupports _ hb)
  exact SignalRouting.countermodel_of_paths (patternRole m) r' (patternHost G r' m hw)
    (patternHost_roles G r' m hw) (patternHost_edges G r' m hw) hG
    (patternModel m).toModel F 0 1 (fun _ => 1) (pattern_discrepancy m hm) hvalid

end IdTheory.Discovered.Shape02

example : IdTheory.Necessary IdTheory.Discovered.Shape02.F IdTheory.Discovered.Shape02.C :=
  IdTheory.Discovered.Shape02.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape02.F IdTheory.Discovered.Shape02.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape02.necessary

#print axioms IdTheory.Discovered.Shape02.necessary
