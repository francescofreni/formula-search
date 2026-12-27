import IdTheory.DoCalculus

/-!
# Derivations and their soundness

A derivation rewrites `P(y | do t)` into a formula. Its states are normal
forms `∑_S ∏ P_{do X}(v | D)`: a set `S` of summed variables and a list of
factors, each a conditional of the law under an intervention on `X` at the
current values. A step either reorders the factors, applies the law of
total probability, adds a factor that sums to one, or applies one of the
rules of the do-calculus to the first factor. Every step preserves the
value of the normal form (`Step.apply_sound`), so a derivation that ends
at the factors of a formula proves the formula valid (`Certifies.valid`).
Only the do-calculus is assumed, as the hypothesis `DoCalculus`.
-/

open Finset

namespace IdTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-! ## Sums over assignments -/

/-- The assignments that agree with `x` outside `S`. -/
def off (S : Finset ι) (x : ∀ j, V j) : Finset (∀ j, V j) :=
  univ.filter fun z => ∀ i ∉ S, z i = x i

theorem off_empty (x : ∀ j, V j) : off ∅ x = {x} := by
  ext z
  simp only [off, mem_filter, mem_univ, true_and, mem_singleton]
  constructor
  · intro h
    funext i
    exact h i (notMem_empty i)
  · rintro rfl i _
    rfl

theorem sum_off_insert {o : ι} {S : Finset ι} (ho : o ∉ S) (x : ∀ j, V j)
    (h : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (insert o S) x, h z =
      ∑ z ∈ off S x, ∑ u : V o, h (Function.update z o u) := by
  rw [← Finset.sum_product' (s := off S x) (t := (univ : Finset (V o)))
    (f := fun z u => h (Function.update z o u))]
  symm
  refine Finset.sum_nbij' (fun p => Function.update p.1 o p.2)
    (fun z => (Function.update z o (x o), z o)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [off, mem_product, mem_filter, mem_univ, true_and, and_true] at hp ⊢
    intro i hi
    rw [Finset.mem_insert, not_or] at hi
    rw [Function.update_of_ne hi.1]
    exact hp i hi.2
  · intro z hz
    simp only [off, mem_product, mem_filter, mem_univ, true_and, and_true] at hz ⊢
    intro i hi
    by_cases hio : i = o
    · subst hio; simp
    · rw [Function.update_of_ne hio]
      exact hz i (by simp [hio, hi])
  · intro p hp
    simp only [off, mem_product, mem_filter, mem_univ, true_and, and_true] at hp
    have e : p.1 o = x o := hp o ho
    refine Prod.ext ?_ ?_
    · simp only [Function.update_idem, ← e, Function.update_eq_self]
    · simp
  · intro z _
    simp
  · intro p _
    rfl

/-! ## Margins and conditionals -/

theorem marg_congr (f : (∀ j, V j) → ℝ) (S : Finset ι) {z z' : ∀ j, V j}
    (e : ∀ i ∈ S, z i = z' i) : marg f S z = marg f S z' := by
  unfold marg
  congr 1
  apply Finset.filter_congr
  intro w _
  exact forall₂_congr fun i hi => by rw [e i hi]

theorem cond_congr (f : (∀ j, V j) → ℝ) (S C : Finset ι) {z z' : ∀ j, V j}
    (e : ∀ i ∈ S ∪ C, z i = z' i) : cond f S C z = cond f S C z' := by
  unfold cond
  rw [marg_congr f (S ∪ C) e,
    marg_congr f C fun i hi => e i (mem_union_right _ hi)]

theorem marg_pos {f : (∀ j, V j) → ℝ} (hf : ∀ z, 0 ≤ f z) (S : Finset ι)
    {z : ∀ j, V j} (hz : 0 < f z) : 0 < marg f S z := by
  unfold marg
  exact Finset.sum_pos' (fun w _ => hf w) ⟨z, by simp, hz⟩

theorem marg_empty (f : (∀ j, V j) → ℝ) (z : ∀ j, V j) : marg f ∅ z = ∑ w, f w := by
  simp [marg]

/-- Summing a margin over one more variable. -/
theorem sum_marg_insert (f : (∀ j, V j) → ℝ) {w : ι} {S : Finset ι} (hw : w ∉ S)
    (z : ∀ j, V j) :
    ∑ u : V w, marg f (insert w S) (Function.update z w u) = marg f S z := by
  unfold marg
  rw [← Finset.sum_fiberwise (univ.filter fun x' : ∀ j, V j => ∀ i ∈ S, x' i = z i)
    (fun x' => x' w)]
  refine Finset.sum_congr rfl fun u _ => ?_
  congr 1
  ext x'
  simp only [mem_filter, mem_univ, true_and, Finset.mem_insert, forall_eq_or_imp,
    Function.update_self]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i hi => ?_, h1⟩
    rw [h2 i hi, Function.update_of_ne (by rintro rfl; exact hw hi)]
  · rintro ⟨h1, h2⟩
    refine ⟨h2, fun i hi => ?_⟩
    rw [h1 i hi, Function.update_of_ne (by rintro rfl; exact hw hi)]

/-- The law of total probability. -/
theorem cond_total (f : (∀ j, V j) → ℝ) {v w : ι} {D : Finset ι} (hwD : w ∉ D)
    (hvw : v ≠ w) (z : ∀ j, V j)
    (hpos : ∀ u, 0 < marg f (insert w D) (Function.update z w u)) :
    cond f {v} D z = ∑ u : V w, cond f {w} D (Function.update z w u) *
      cond f {v} (insert w D) (Function.update z w u) := by
  have hD : ∀ u, marg f D (Function.update z w u) = marg f D z := fun u =>
    marg_congr f D fun i hi => Function.update_of_ne (by rintro rfl; exact hwD hi) _ _
  simp only [cond, ← Finset.insert_eq]
  have hterm : ∀ u, marg f (insert w D) (Function.update z w u) /
      marg f D (Function.update z w u) *
      (marg f (insert v (insert w D)) (Function.update z w u) /
        marg f (insert w D) (Function.update z w u)) =
      marg f (insert w (insert v D)) (Function.update z w u) / marg f D z := by
    intro u
    rw [hD u, Finset.insert_comm v w, div_mul_div_comm, mul_comm (marg f D z),
      mul_div_mul_left _ _ (hpos u).ne']
  simp only [hterm]
  rw [← Finset.sum_div, sum_marg_insert f (by simp [hwD, Ne.symm hvw])]

/-- A conditional sums to one. -/
theorem sum_cond_one (f : (∀ j, V j) → ℝ) {v : ι} {C : Finset ι} (hv : v ∉ C)
    (z : ∀ j, V j) (hpos : 0 < marg f C z) :
    ∑ u : V v, cond f {v} C (Function.update z v u) = 1 := by
  have hC : ∀ u, marg f C (Function.update z v u) = marg f C z := fun u =>
    marg_congr f C fun i hi => Function.update_of_ne (by rintro rfl; exact hv hi) _ _
  simp only [cond, ← Finset.insert_eq, hC]
  rw [← Finset.sum_div, sum_marg_insert f hv]
  exact div_self hpos.ne'

/-- The chain rule for two variables. -/
theorem cond_mul_cond (f : (∀ j, V j) → ℝ) (u w : ι) (D : Finset ι) (z : ∀ j, V j)
    (h : marg f (insert u D) z ≠ 0) :
    cond f {u} D z * cond f {w} (insert u D) z =
      marg f (insert w (insert u D)) z / marg f D z := by
  simp only [cond, ← Finset.insert_eq]
  rw [div_mul_div_comm, mul_comm (marg f D z), mul_div_mul_left _ _ h]

/-! ## Interventional laws -/

section Model

variable {G : Graph ι} (M : Model G V)

theorem Model.doJoint_congr (X : Finset ι) {x0 x0' : ∀ j, V j}
    (e : ∀ i ∈ X, x0 i = x0' i) : M.doJoint X x0 = M.doJoint X x0' := by
  funext z
  unfold Model.doJoint
  have h : (∀ i ∈ X, z i = x0 i) ↔ (∀ i ∈ X, z i = x0' i) :=
    forall₂_congr fun i hi => by rw [e i hi]
  simp only [h]

theorem Model.doJoint_nonneg (X : Finset ι) (x0 z : ∀ j, V j) : 0 ≤ M.doJoint X x0 z := by
  unfold Model.doJoint
  split_ifs
  · exact Finset.prod_nonneg fun i _ => (M.pos i z (z i)).le
  · exact le_rfl

theorem Model.doJoint_pos (X : Finset ι) {x0 z : ∀ j, V j} (h : ∀ i ∈ X, z i = x0 i) :
    0 < M.doJoint X x0 z := by
  unfold Model.doJoint
  rw [if_pos h]
  exact Finset.prod_pos fun i _ => M.pos i z (z i)

theorem Model.doJoint_empty (z : ∀ j, V j) : M.doJoint ∅ z = M.joint := by
  funext w
  simp [Model.doJoint, Model.joint]

theorem Model.marg_doJoint_pos (X C : Finset ι) (z : ∀ j, V j) :
    0 < marg (M.doJoint X z) C z :=
  marg_pos (M.doJoint_nonneg X z) C (M.doJoint_pos X fun _ _ => rfl)

/-- The truncated product sums to one on an acyclic graph. -/
theorem Model.sum_doJoint (hG : Acyclic G) (X : Finset ι) (x0 : ∀ j, V j) :
    ∑ z, M.doJoint X x0 z = 1 := by
  obtain ⟨r, hr⟩ := hG
  -- Sum over the variables `U` outside `X`, by induction on `U`.
  have key : ∀ U : Finset ι, ∑ z ∈ off U x0, ∏ i ∈ U, M.cpt i z (z i) = 1 := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      rcases U.eq_empty_or_nonempty with rfl | hne
      · simp [off_empty]
      obtain ⟨m, hm, hmax⟩ := U.exists_max_image r hne
      have hmU : m ∉ U.erase m := Finset.notMem_erase m U
      rw [← Finset.insert_erase hm, sum_off_insert hmU]
      have hchild : ∀ i ∈ U.erase m, m ∉ G i := by
        intro i hi hmi
        have := hr i m hmi
        have := hmax i (Finset.mem_of_mem_erase hi)
        omega
      have hm_self : m ∉ G m := fun h => lt_irrefl _ (hr m m h)
      calc ∑ z ∈ off (U.erase m) x0, ∑ u : V m,
            ∏ i ∈ insert m (U.erase m), M.cpt i (Function.update z m u)
              (Function.update z m u i)
          = ∑ z ∈ off (U.erase m) x0, (∑ u : V m, M.cpt m z u) *
              ∏ i ∈ U.erase m, M.cpt i z (z i) := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.prod_insert hmU, Function.update_self]
            congr 1
            · exact congrFun (M.local_ m _ _ fun j hj =>
                Function.update_of_ne (by rintro rfl; exact hm_self hj) _ _) u
            · refine Finset.prod_congr rfl fun i hi => ?_
              have hne : i ≠ m := Finset.ne_of_mem_erase hi
              rw [Function.update_of_ne hne]
              exact congrFun (M.local_ i _ _ fun j hj =>
                Function.update_of_ne (by rintro rfl; exact hchild i hi hj) _ _) (z i)
        _ = 1 := by
            simp only [M.norm, one_mul]
            exact ih _ (Finset.erase_ssubset hm)
  rw [← key (univ \ X)]
  unfold Model.doJoint off
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [mem_sdiff, mem_univ, true_and, not_not]

theorem Model.effect_eq_cond (hG : Acyclic G) (T Y : ι) (x : ∀ j, V j) :
    M.effect T Y x = cond (M.doJoint {T} x) {Y} ∅ x := by
  unfold Model.effect cond
  rw [marg_empty, M.sum_doJoint hG, Finset.union_empty, div_one]

end Model

/-! ## Normal forms -/

/-- The factor `P_{do X}(v | D)`, with the intervention at the current
values. -/
structure Factor (ι : Type*) where
  X : Finset ι
  v : ι
  D : Finset ι
  deriving DecidableEq

/-- The variables a factor reads. -/
def Factor.deps (f : Factor ι) : Finset ι := f.X ∪ insert f.v f.D

/-- A factor whose intervened, conditioned and target variables are
distinct. -/
def Factor.WF (f : Factor ι) : Prop := Disjoint f.X f.D ∧ f.v ∉ f.X ∧ f.v ∉ f.D

instance (f : Factor ι) : Decidable f.WF := by unfold Factor.WF; infer_instance

variable {G : Graph ι}

/-- The value of a factor at `z`. -/
noncomputable def Factor.sem (M : Model G V) (f : Factor ι) (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint f.X z) {f.v} f.D z

theorem Factor.sem_congr (M : Model G V) (f : Factor ι) {z z' : ∀ j, V j}
    (e : ∀ i ∈ f.deps, z i = z' i) : f.sem M z = f.sem M z' := by
  unfold Factor.sem
  rw [M.doJoint_congr f.X fun i hi => e i (mem_union_left _ hi)]
  exact cond_congr _ _ _ fun i hi => e i (by
    unfold Factor.deps
    simp only [mem_union, Finset.mem_insert, mem_singleton] at hi ⊢
    tauto)

/-- The value of the normal form `∑_S ∏ fs`. -/
noncomputable def nf (M : Model G V) (S : Finset ι) (fs : List (Factor ι))
    (x : ∀ j, V j) : ℝ :=
  ∑ z ∈ off S x, (fs.map fun f => f.sem M z).prod

/-- A derivation step. All but `perm` and `addOne` act on the first
factor `(X, v, D)`. -/
inductive Step (ι : Type*)
  /-- Reorder the factors. -/
  | perm (fs : List (Factor ι))
  /-- `P(v | D) = ∑_w P(w | D) P(v | D, w)`. -/
  | insert (w : ι)
  /-- Add the factor `P(w | C)`, which sums to one over `w`. -/
  | addOne (w : ι) (C : Finset ι)
  /-- Rule 1: change `D` to `D'`, a subset or superset of `D`. -/
  | rule1 (D' : Finset ι)
  /-- Rule 2, observing to intervening: move `Z ⊆ D` into `X`. -/
  | rule2in (Z : Finset ι)
  /-- Rule 2, intervening to observing: move `Z ⊆ X` into `D`. -/
  | rule2out (Z : Finset ι)
  /-- Rule 3: drop `Z ⊆ X` from the intervention. -/
  | rule3 (Z : Finset ι)
  /-- Refactorize the first two factors:
  `P(u | D) P(w | D, u) = P(w | D) P(u | D, w)`. -/
  | swap

/-- The condition of Rule 1 for the first factor and the new set `D'`. -/
def rule1Ok (G : Graph ι) (f : Factor ι) (D' : Finset ι) : Prop :=
  f.WF ∧ Disjoint f.X D' ∧ f.v ∉ D' ∧
    ((D' ⊆ f.D ∧ DSep (bar G f.X) {f.v} (f.D \ D') (f.X ∪ D')) ∨
     (f.D ⊆ D' ∧ DSep (bar G f.X) {f.v} (D' \ f.D) (f.X ∪ f.D)))

instance (G : Graph ι) (f : Factor ι) (D' : Finset ι) : Decidable (rule1Ok G f D') := by
  unfold rule1Ok; infer_instance

/-- One step; `none` when its conditions fail. -/
def Step.apply (G : Graph ι) :
    Finset ι × List (Factor ι) → Step ι → Option (Finset ι × List (Factor ι))
  | (S, fs), .perm fs' => if fs.Perm fs' then some (S, fs') else none
  | (S, fs), .addOne w C =>
      if w ∉ S ∧ w ∉ C ∧ ∀ g ∈ fs, w ∉ g.deps then some (Insert.insert w S, ⟨∅, w, C⟩ :: fs)
      else none
  | (_, []), _ => none
  | (_, [_]), .swap => none
  | (S, f :: g :: rest), .swap =>
      if f.WF ∧ g.X = f.X ∧ g.D = Insert.insert f.v f.D ∧ g.v ∉ f.X ∧ g.v ∉ f.D ∧ g.v ≠ f.v then
        some (S, ⟨f.X, g.v, f.D⟩ :: ⟨f.X, f.v, Insert.insert g.v f.D⟩ :: rest)
      else none
  | (S, f :: rest), .insert w =>
      if w ∉ S ∧ ∀ g ∈ f :: rest, w ∉ g.deps then
        some (Insert.insert w S, ⟨f.X, w, f.D⟩ :: ⟨f.X, f.v, Insert.insert w f.D⟩ :: rest)
      else none
  | (S, f :: rest), .rule1 D' =>
      if rule1Ok G f D' then some (S, ⟨f.X, f.v, D'⟩ :: rest) else none
  | (S, f :: rest), .rule2in Z =>
      if f.WF ∧ Z ⊆ f.D ∧ DSep (under (bar G f.X) Z) {f.v} Z (f.X ∪ (f.D \ Z)) then
        some (S, ⟨f.X ∪ Z, f.v, f.D \ Z⟩ :: rest)
      else none
  | (S, f :: rest), .rule2out Z =>
      if f.WF ∧ Z ⊆ f.X ∧ DSep (under (bar G (f.X \ Z)) Z) {f.v} Z ((f.X \ Z) ∪ f.D) then
        some (S, ⟨f.X \ Z, f.v, Z ∪ f.D⟩ :: rest)
      else none
  | (S, f :: rest), .rule3 Z =>
      if f.WF ∧ Z ⊆ f.X ∧
          DSep (bar (bar G (f.X \ Z)) (Z \ ancestors (bar G (f.X \ Z)) f.D)) {f.v} Z
            ((f.X \ Z) ∪ f.D) then
        some (S, ⟨f.X \ Z, f.v, f.D⟩ :: rest)
      else none

/-- Run a derivation. -/
def run (G : Graph ι) (st : Finset ι × List (Factor ι)) :
    List (Step ι) → Option (Finset ι × List (Factor ι))
  | [] => some st
  | s :: ss => (Step.apply G st s).bind fun st' => run G st' ss

/-- The factors of a formula, as observational factors. -/
def Term.factorsNF (F : Term ι) : List (Factor ι) := F.factors.map fun p => ⟨∅, p.1, p.2⟩

/-- `steps` derive `F` from `P(y | do t)` on `G`. -/
def Certifies (G : Graph ι) (T Y : ι) (F : Term ι) (steps : List (Step ι)) : Prop :=
  ∃ S fs, run G (∅, [⟨{T}, Y, ∅⟩]) steps = some (S, fs) ∧ S = F.summed ∧ fs.Perm F.factorsNF

/-- A checkable form of `Certifies`. -/
def certifies (G : Graph ι) (T Y : ι) (F : Term ι) (steps : List (Step ι)) : Bool :=
  match run G (∅, [⟨{T}, Y, ∅⟩]) steps with
  | some (S, fs) => decide (S = F.summed) && decide (fs.Perm F.factorsNF)
  | none => false

theorem certifies_spec {G : Graph ι} {T Y : ι} {F : Term ι} {steps : List (Step ι)}
    (h : certifies G T Y F steps = true) : Certifies G T Y F steps := by
  unfold certifies at h
  split at h
  · rename_i S fs e
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨S, fs, e, h.1, h.2⟩
  · exact absurd h (by simp)

/-! ## Soundness -/

section Sound

variable (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
include dc hG

theorem nf_head2 {S : Finset ι} {f g f' g' : Factor ι} {rest : List (Factor ι)}
    (e : ∀ z, f.sem M z * g.sem M z = f'.sem M z * g'.sem M z) (x : ∀ j, V j) :
    nf M S (f :: g :: rest) x = nf M S (f' :: g' :: rest) x := by
  unfold nf
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [List.map_cons, List.prod_cons, ← mul_assoc, e]

theorem nf_head {S : Finset ι} {f f' : Factor ι} {rest : List (Factor ι)}
    (e : ∀ z, f.sem M z = f'.sem M z) (x : ∀ j, V j) :
    nf M S (f :: rest) x = nf M S (f' :: rest) x := by
  unfold nf
  simp only [List.map_cons, List.prod_cons, e]

theorem Step.apply_swap_sound {S : Finset ι} {fs : List (Factor ι)}
    {st' : Finset ι × List (Factor ι)}
    (h : Step.apply G (S, fs) .swap = some st') (x : ∀ j, V j) :
    nf M S fs x = nf M st'.1 st'.2 x := by
  match fs, h with
  | [], h => simp [Step.apply] at h
  | [_], h => simp [Step.apply] at h
  | f :: g :: rest, h =>
    simp only [Step.apply] at h
    split_ifs at h with hc
    cases h
    obtain ⟨⟨_, hvX, hvD⟩, hX, hD, hwX, hwD, hwv⟩ := hc
    refine nf_head2 dc hG M (fun z => ?_) x
    unfold Factor.sem
    simp only [hX, hD]
    rw [cond_mul_cond _ _ _ _ _ (M.marg_doJoint_pos _ _ _).ne',
      cond_mul_cond _ _ _ _ _ (M.marg_doJoint_pos _ _ _).ne', Finset.insert_comm]

/-- Every step preserves the value of the normal form. -/
theorem Step.apply_sound {st st' : Finset ι × List (Factor ι)} {s : Step ι}
    (h : Step.apply G st s = some st') (x : ∀ j, V j) :
    nf M st.1 st.2 x = nf M st'.1 st'.2 x := by
  obtain ⟨S, fs⟩ := st
  cases s with
  | perm fs' =>
    simp only [Step.apply] at h
    split_ifs at h with hp
    cases h
    unfold nf
    exact Finset.sum_congr rfl fun z _ => (hp.map _).prod_eq
  | addOne w C =>
    simp only [Step.apply] at h
    split_ifs at h with hc
    cases h
    obtain ⟨hwS, hwC, hdeps⟩ := hc
    unfold nf
    rw [sum_off_insert (V := V) hwS]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hrest : ∀ u, (fs.map fun f => f.sem M (Function.update z w u)) =
        fs.map fun f => f.sem M z := fun u =>
      List.map_congr_left fun g hg => (g.sem_congr M fun i hi =>
        Function.update_of_ne (by rintro rfl; exact hdeps g hg hi) _ _)
    have hone : ∑ u : V w, (⟨∅, w, C⟩ : Factor ι).sem M (Function.update z w u) = 1 := by
      unfold Factor.sem
      simp only [M.doJoint_empty]
      exact sum_cond_one _ hwC z (by
        rw [← M.doJoint_empty z]; exact M.marg_doJoint_pos ∅ C z)
    simp only [List.map_cons, List.prod_cons, hrest, ← Finset.sum_mul, hone, one_mul]
  | insert w =>
    cases fs with
    | nil => simp [Step.apply] at h
    | cons f rest =>
      simp only [Step.apply] at h
      split_ifs at h with hc
      cases h
      obtain ⟨hwS, hdeps⟩ := hc
      have hf := hdeps f List.mem_cons_self
      simp only [Factor.deps, mem_union, Finset.mem_insert, not_or] at hf
      obtain ⟨hwX, hwv, hwD⟩ := hf
      unfold nf
      rw [sum_off_insert (V := V) hwS]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hX : ∀ u, M.doJoint f.X (Function.update z w u) = M.doJoint f.X z := fun u =>
        M.doJoint_congr f.X fun i hi => Function.update_of_ne (by rintro rfl; exact hwX hi) _ _
      have hrest : ∀ u, (rest.map fun g => g.sem M (Function.update z w u)) =
          rest.map fun g => g.sem M z := fun u =>
        List.map_congr_left fun g hg => (g.sem_congr M fun i hi =>
          Function.update_of_ne (by rintro rfl; exact hdeps g (List.mem_cons_of_mem _ hg) hi) _ _)
      have htot := cond_total (M.doJoint f.X z) hwD (Ne.symm hwv) z fun u => by
        rw [← hX u]; exact M.marg_doJoint_pos _ _ _
      simp only [List.map_cons, List.prod_cons, hrest]
      simp only [Factor.sem, hX]
      rw [htot, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      ring
  | rule1 D' =>
    cases fs with
    | nil => simp [Step.apply] at h
    | cons f rest =>
      simp only [Step.apply] at h
      split_ifs at h with hc
      cases h
      refine nf_head dc hG M (fun z => ?_) x
      obtain ⟨⟨hXD, hvX, hvD⟩, hXD', hvD', hsep⟩ := hc
      unfold Factor.sem
      simp only
      rcases hsep with ⟨hsub, hs⟩ | ⟨hsub, hs⟩
      · have := dc.rule1 G hG M f.X {f.v} (f.D \ D') D' z z (fun _ _ => rfl)
          (disjoint_singleton_right.2 hvX)
          (Finset.disjoint_of_subset_right sdiff_subset hXD) hXD'
          (disjoint_singleton_left.2 fun h => hvD (mem_sdiff.1 h).1)
          (disjoint_singleton_left.2 hvD') sdiff_disjoint hs
        rwa [Finset.sdiff_union_of_subset hsub] at this
      · have := dc.rule1 G hG M f.X {f.v} (D' \ f.D) f.D z z (fun _ _ => rfl)
          (disjoint_singleton_right.2 hvX)
          (Finset.disjoint_of_subset_right sdiff_subset hXD') hXD
          (disjoint_singleton_left.2 fun h => hvD' (mem_sdiff.1 h).1)
          (disjoint_singleton_left.2 hvD) sdiff_disjoint hs
        rw [Finset.sdiff_union_of_subset hsub] at this
        exact this.symm
  | rule2in Z =>
    cases fs with
    | nil => simp [Step.apply] at h
    | cons f rest =>
      simp only [Step.apply] at h
      split_ifs at h with hc
      cases h
      refine nf_head dc hG M (fun z => ?_) x
      obtain ⟨⟨hXD, hvX, hvD⟩, hZ, hs⟩ := hc
      unfold Factor.sem
      simp only
      have := dc.rule2 G hG M f.X {f.v} Z (f.D \ Z) z z (fun _ _ => rfl)
        (disjoint_singleton_right.2 hvX) (Finset.disjoint_of_subset_right hZ hXD)
        (Finset.disjoint_of_subset_right sdiff_subset hXD)
        (disjoint_singleton_left.2 fun h => hvD (hZ h))
        (disjoint_singleton_left.2 fun h => hvD (mem_sdiff.1 h).1)
        disjoint_sdiff hs
      rw [Finset.union_sdiff_of_subset hZ] at this
      exact this
  | rule2out Z =>
    cases fs with
    | nil => simp [Step.apply] at h
    | cons f rest =>
      simp only [Step.apply] at h
      split_ifs at h with hc
      cases h
      refine nf_head dc hG M (fun z => ?_) x
      obtain ⟨⟨hXD, hvX, hvD⟩, hZ, hs⟩ := hc
      unfold Factor.sem
      simp only
      have := dc.rule2 G hG M (f.X \ Z) {f.v} Z f.D z z (fun _ _ => rfl)
        (disjoint_singleton_right.2 fun h => hvX (mem_sdiff.1 h).1) sdiff_disjoint
        (Finset.disjoint_of_subset_left sdiff_subset hXD)
        (disjoint_singleton_left.2 fun h => hvX (hZ h)) (disjoint_singleton_left.2 hvD)
        (Finset.disjoint_of_subset_left hZ hXD) hs
      rw [Finset.sdiff_union_of_subset hZ] at this
      exact this.symm
  | swap => exact Step.apply_swap_sound dc hG M h x
  | rule3 Z =>
    cases fs with
    | nil => simp [Step.apply] at h
    | cons f rest =>
      simp only [Step.apply] at h
      split_ifs at h with hc
      cases h
      refine nf_head dc hG M (fun z => ?_) x
      obtain ⟨⟨hXD, hvX, hvD⟩, hZ, hs⟩ := hc
      unfold Factor.sem
      simp only
      have := dc.rule3 G hG M (f.X \ Z) {f.v} Z f.D z z (fun _ _ => rfl)
        (disjoint_singleton_right.2 fun h => hvX (mem_sdiff.1 h).1) sdiff_disjoint
        (Finset.disjoint_of_subset_left sdiff_subset hXD)
        (disjoint_singleton_left.2 fun h => hvX (hZ h)) (disjoint_singleton_left.2 hvD)
        (Finset.disjoint_of_subset_left hZ hXD) hs
      rw [Finset.sdiff_union_of_subset hZ] at this
      exact this

theorem run_sound {st st' : Finset ι × List (Factor ι)} {steps : List (Step ι)}
    (h : run G st steps = some st') (x : ∀ j, V j) :
    nf M st.1 st.2 x = nf M st'.1 st'.2 x := by
  induction steps generalizing st with
  | nil =>
    simp only [run, Option.some.injEq] at h
    subst h
    rfl
  | cons s ss ih =>
    simp only [run, Option.bind_eq_some_iff] at h
    obtain ⟨st'', h1, h2⟩ := h
    rw [Step.apply_sound dc hG M h1 x, ih h2]

/-- **Soundness.** A certified derivation proves the formula valid. -/
theorem Certifies.valid {T Y : ι} {F : Term ι} {steps : List (Step ι)}
    (h : Certifies G T Y F steps) (x : ∀ j, V j) :
    F.eval M.joint x = M.effect T Y x := by
  obtain ⟨S, fs, hrun, hS, hperm⟩ := h
  have e := run_sound dc hG M hrun x
  simp only at e
  rw [M.effect_eq_cond hG]
  have start : nf M ∅ [⟨{T}, Y, ∅⟩] x = cond (M.doJoint {T} x) {Y} ∅ x := by
    simp [nf, off_empty, Factor.sem]
  rw [← start, e]
  unfold nf Term.eval off
  rw [hS]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [(hperm.map _).prod_eq]
  simp only [Term.factorsNF, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp [Factor.sem, M.doJoint_empty]

end Sound

/-- Soundness for every finite value space. -/
theorem certifies_valid {G : Graph ι} (hG : Acyclic G) {T Y : ι} {F : Term ι}
    {steps : List (Step ι)} (h : certifies G T Y F steps = true)
    (dc : DoCalculus ι V) : Valid G V F T Y :=
  fun M x => (certifies_spec h).valid dc hG M x

/-- Soundness on a graph on `Fin n` for every finite value space. -/
theorem Certifies.validAll (dc : DoCalculusAll) {n : ℕ} {G : Graph (Fin n)}
    (hG : Acyclic G) {T Y : Fin n} {F : Term (Fin n)} {steps : List (Step (Fin n))}
    (h : Certifies G T Y F steps) : ValidAll G F T Y :=
  fun card M x => h.valid (dc n card) hG M x

end IdTheory
