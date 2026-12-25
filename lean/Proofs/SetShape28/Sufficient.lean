import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetCancel
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape28

open IdTheory Finset

/-- The shape: (sum_{a} P(a | t) ((sum_{b} P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 {0}) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {T, Y} | {B} in G)) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {A} | {B, T} in G)) ∨ (({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {Y} | {T} in G[bar A,T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [3] [])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [0, 1] [3])) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))) (.and (.dsep ⟨[2], []⟩ [2] [3] []) (.and (.dsep ⟨[], [2]⟩ [2] [0, 1] [3]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2]) (.dsep ⟨[2, 0], []⟩ [2] [1] [0]))))))))

/-- When a variable `C` may be removed, from A: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); from B: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- The part `C` of B is shared: ({T} ⊥ {B} | {A, C} in G). -/
def W : Crit 5 := (.dsep ⟨[], []⟩ [0] [3] [2, 4])

/-- The treatment leaves the outcome factor: ({Y} ⊥ {T} | {A, B, C} in G). -/
def L : Crit 5 := (.dsep ⟨[], []⟩ [1] [0] [2, 3, 4])

/-- A variable leaves the outcome factor with the treatment: ({Y} ⊥ {D} | {A, B, C, T} in G); (({Y} ⊥ {D} | {A, B, C, T} in G) ∨ ({D} ⊥ {A, T} | {B, C} in G)); (({B} ⊥ {D} | {C} in G) ∧ ({Y} ⊥ {D} | {A, B, C, T} in G)). -/
def D₁ : Fin 3 → Crit 6 := ![(.dsep ⟨[], []⟩ [1] [5] [2, 3, 4, 0]), (.or (.dsep ⟨[], []⟩ [1] [5] [2, 3, 4, 0]) (.dsep ⟨[], []⟩ [5] [2, 0] [3, 4])), (.and (.dsep ⟨[], []⟩ [3] [5] [4]) (.dsep ⟨[], []⟩ [1] [5] [2, 3, 4, 0]))]

/-- A variable leaves the outcome factor without the treatment: ({Y} ⊥ {D} | {A, B, C} in G); (({Y} ⊥ {D} | {A, B, C} in G) ∨ ({D} ⊥ {A} | {B, C} in G)); (({B} ⊥ {D} | {C} in G) ∧ ({Y} ⊥ {D} | {A, B, C} in G)). -/
def D₂ : Fin 3 → Crit 6 := ![(.dsep ⟨[], []⟩ [1] [5] [2, 3, 4]), (.or (.dsep ⟨[], []⟩ [1] [5] [2, 3, 4]) (.dsep ⟨[], []⟩ [5] [2] [3, 4])), (.and (.dsep ⟨[], []⟩ [3] [5] [4]) (.dsep ⟨[], []⟩ [1] [5] [2, 3, 4]))]

/-- The criterion that remains with the treatment: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({Y} ⊥ {A} | {B, T} in G))). -/
def E₁ : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [2] [3] [0]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))))

/-- Its removals: (({Y} ⊥ {C} | {A, B, T} in G) ∨ ({C} ⊥ {B} | {A, T} in G)); (({Y} ⊥ {C} | {A, B, T} in G) ∨ ({C} ⊥ {A, T} | {B} in G)). -/
def DE₁ : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], []⟩ [4] [3] [2, 0])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3, 0]) (.dsep ⟨[], []⟩ [4] [2, 0] [3]))]

/-- The criterion that remains without the treatment: ((¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({A} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A} in G[bar T,A]) ∧ ¬(A ∈ An(B) in G) ∧ ({Y} ⊥ {A} | {B} in G[under A]))). -/
def E₂ : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [3] [2]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0]) (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.dsep ⟨[], [2]⟩ [1] [2] [3]))))))))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({C} ⊥ {T, B} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({C} ⊥ {A} | {B} in G)). -/
def DE₂ : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [4] [0, 3] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [4] [2] [3]))]

/-- A step to the effect: (({B} ⊥ {A, C} | {D} in G[bar A]) ∧ ¬(A ∈ An(D) in G) ∧ ({A} ⊥ {T, Y} | {B, C, D} in G[under A]) ∧ ({T} ⊥ {Y} | {A, C, D} in G[bar A; under T]) ∧ (({Y} ⊥ {A, C, D} | {T} in G[bar A,T]) ∨ ((¬(T ∈ An(D) in G) ∧ ({T} ⊥ {D} | {A, C} in G[bar A])) ∧ ({Y} ⊥ {A, C} | {T, D} in G[bar A,T])) ∨ (¬(A ∈ An(C) in G[bar T]) ∧ ({C} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A, D} | {T, C} in G[bar A,T])) ∨ (¬(A ∈ An(C) in G[bar T]) ∧ ({C} ⊥ {T} | {} in G[under T]) ∧ (¬(T ∈ An(D) in G) ∧ ({T} ⊥ {D} | {A, C} in G[bar A])) ∧ ({D} ⊥ {C} | {T} in G[bar T]) ∧ ({Y} ⊥ {A} | {T, C, D} in G[bar A,T])))). -/
def W_1 : Crit 6 := (.and (.dsep ⟨[2], []⟩ [3] [2, 4] [5]) (.and (.not (.anc ⟨[], []⟩ 2 5)) (.and (.dsep ⟨[], [2]⟩ [2] [0, 1] [3, 4, 5]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2, 4, 5]) (.or (.dsep ⟨[2, 0], []⟩ [1] [2, 4, 5] [0]) (.or (.and (.and (.not (.anc ⟨[], []⟩ 0 5)) (.dsep ⟨[2], []⟩ [0] [5] [2, 4])) (.dsep ⟨[2, 0], []⟩ [1] [2, 4] [0, 5])) (.or (.and (.not (.anc ⟨[0], []⟩ 2 4)) (.and (.dsep ⟨[], [0]⟩ [4] [0] []) (.dsep ⟨[2, 0], []⟩ [1] [2, 5] [0, 4]))) (.and (.not (.anc ⟨[0], []⟩ 2 4)) (.and (.dsep ⟨[], [0]⟩ [4] [0] []) (.and (.and (.not (.anc ⟨[], []⟩ 0 5)) (.dsep ⟨[2], []⟩ [0] [5] [2, 4])) (.and (.dsep ⟨[0], []⟩ [5] [4] [0]) (.dsep ⟨[2, 0], []⟩ [1] [2] [0, 4, 5]))))))))))))

/-- Its criterion: true. -/
def C_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.cancel 1 W L D₁ D₂
    (E₁.pruned DE₁) (E₂.pruned DE₂))
    (GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1)))) D

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {A B U X Y Z T S J : Finset ι}
variable {f g : (∀ i, V i) → ℝ}

/- Sums and dependence on coordinates. -/
/-- Sum over all values on A, leaving the other coordinates fixed. -/
private def sm (A : Finset ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) :=
  ∑ z ∈ off A x, f z

/-- Changing values within A cannot change the value of f. -/
private def Free (A : Finset ι) (f : (∀ i, V i) → ℝ) : Prop :=
  ∀ x z, (∀ i ∉ A, z i = x i) → f z = f x

private lemma sm_empty (f : (∀ i, V i) → ℝ) : sm ∅ f = f := by
  funext x
  simp [sm, off_empty]

private lemma sm_union (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm (A ∪ B) f = sm A (sm B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => rw [union_empty, sm_empty]
  | @insert b B hb ih =>
    obtain ⟨ha, h⟩ := disjoint_insert_right.mp h
    rw [union_insert]
    funext x
    have e := congrFun (ih h (fun z => ∑ u : V b, f (Function.update z b u))) x
    simpa only [sm, sum_off_insert hb, sum_off_insert (show b ∉ A ∪ B by simp [ha, hb])]
      using e

private lemma sm_comm (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm A (sm B f) = sm B (sm A f) := by
  rw [← sm_union h, union_comm, sm_union h.symm]

private lemma Free.sm {A B : Finset ι} (hf : Free A f) (h : Disjoint A B) :
    Free A (sm B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => rwa [sm_empty]
  | @insert b B hb ih =>
    obtain ⟨_, h⟩ := disjoint_insert_right.mp h
    have aux : Free A (fun z => ∑ u : V b, f (Function.update z b u)) := by
      intro x z e
      refine sum_congr rfl fun u _ => hf _ _ ?_
      intro i hi
      by_cases he : i = b
      · subst i; simp
      · simp only [Function.update_of_ne he, e i hi]
    intro x z e
    simpa only [sm, sum_off_insert hb] using ih aux h x z e

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private lemma Free.mul (hf : Free A f) (hg : Free A g) : Free A (f * g) := by
  intro x z e
  simp only [Pi.mul_apply, hf x z e, hg x z e]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private lemma Free.div (hf : Free A f) (hg : Free A g) : Free A (f / g) := by
  intro x z e
  simp only [Pi.div_apply, hf x z e, hg x z e]

private lemma sm_mul (hf : Free A f) (g : (∀ i, V i) → ℝ) :
    sm A (f * g) = f * sm A g := by
  funext x
  simp only [sm, Pi.mul_apply, Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [hf x z (mem_filter.mp hz).2]

private lemma sm_div (hg : Free A g) (f : (∀ i, V i) → ℝ) :
    sm A (f / g) = sm A f / g := by
  funext x
  simp only [sm, Pi.div_apply, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [hg x z (mem_filter.mp hz).2]

private lemma sm_marg (h : Disjoint A B) (f : (∀ i, V i) → ℝ) :
    sm A (marg f (A ∪ B)) = marg f B := by
  induction A using Finset.induction_on with
  | empty => rw [empty_union, sm_empty]
  | @insert a A ha ih =>
    obtain ⟨hb, h⟩ := disjoint_insert_left.mp h
    funext x
    rw [← ih h]
    simp only [sm, insert_union, sum_off_insert ha,
      sum_marg_insert f (show a ∉ A ∪ B by simp [ha, hb])]

/- Conditional kernels and their averages. -/
private def p (X Y U : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond (M.doJoint X z) Y U z

private lemma p_obs (Y U : Finset ι) (z : ∀ i, V i) :
    p M ∅ Y U z = cond M.joint Y U z := by rw [p, M.doJoint_empty]

private lemma p_pos (X Y U : Finset ι) (z : ∀ i, V i) : 0 < p M X Y U z :=
  div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)

private lemma pf (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    Free A (p M X Y U) := by
  intro x z e
  unfold p
  rw [M.doJoint_congr X (x0' := x) fun i hi => e i (disjoint_left.mp hx.symm hi)]
  apply cond_congr
  exact fun i hi => e i (disjoint_left.mp (disjoint_union_right.mpr ⟨hy,hu⟩).symm hi)

private lemma chain (X T Y U : Finset ι) :
    p M X T U * p M X Y (T ∪ U) = p M X (T ∪ Y) U := by
  funext x
  simp only [Pi.mul_apply, p, cond]
  rw [div_mul_div_comm, mul_comm (marg _ U x),
    mul_div_mul_left _ _ (M.marg_doJoint_pos X (T ∪ U) x).ne',
    union_left_comm Y T, union_assoc]

private lemma sm_p (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    sm A (p M X (A ∪ Y) U) = p M X Y U := by
  funext x
  have h := congrFun (sm_marg (disjoint_union_right.mpr ⟨hy,hu⟩) (M.doJoint X x)) x
  simp only [p, cond, union_assoc, sm] at h ⊢
  rw [← h, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  have e := (mem_filter.mp hz).2
  rw [M.doJoint_congr X (x0' := x) fun i hi => e i (disjoint_left.mp hx.symm hi),
    marg_congr _ U (z' := x) fun i hi => e i (disjoint_left.mp hu.symm hi)]

private lemma p_empty (X U : Finset ι) : p M X ∅ U = 1 := by
  funext z
  simp only [p, cond, empty_union, Pi.one_apply, div_self (M.marg_doJoint_pos X U z).ne']

private lemma sm_one (hx : Disjoint A X) (hu : Disjoint A U) :
    sm A (p M X A U) = 1 := by
  simpa only [union_empty, p_empty] using sm_p M hx (Y := ∅) (by simp) hu

private lemma total (hx : Disjoint A X) (hy : Disjoint A Y) (hu : Disjoint A U) :
    sm A (p M X A U * p M X Y (A ∪ U)) = p M X Y U := by
  rw [chain, sm_p M hx hy hu]

/-- Average f over A with observational weights P(A | U). -/
private def av (A U : Finset ι) (f : (∀ i, V i) → ℝ) := sm A (p M ∅ A U * f)

private lemma av_empty (U : Finset ι) (f : (∀ i, V i) → ℝ) : av M ∅ U f = f := by
  rw [av, sm_empty, p_empty, one_mul]

private lemma av_pos (A U : Finset ι) (hf : ∀ z, 0 < f z) (x : ∀ i, V i) :
    0 < av M A U f x :=
  sum_pos' (fun z _ => (mul_pos (p_pos M _ _ _ z) (hf z)).le)
    ⟨x, by simp [off], mul_pos (p_pos M _ _ _ x) (hf x)⟩

private lemma av_free (ha : Disjoint Z A) (hu : Disjoint Z U) (hf : Free Z f) :
    Free Z (av M A U f) :=
  ((pf M (by simp) ha hu).mul hf).sm ha

private lemma av_const (hu : Disjoint A U) (hf : Free A f) : av M A U f = f := by
  rw [av, mul_comm, sm_mul hf, sm_one M (by simp) hu, mul_one]

private lemma av_total (hy : Disjoint A Y) (hu : Disjoint A U) :
    av M A U (p M ∅ Y (A ∪ U)) = p M ∅ Y U :=
  total M (by simp) hy hu

private lemma av_mul (hf : Free A f) (U : Finset ι) (g : (∀ i, V i) → ℝ) :
    av M A U (f * g) = f * av M A U g := by
  rw [av, av, mul_left_comm, sm_mul hf]

private lemma av_div (hg : Free A g) (U : Finset ι) (f : (∀ i, V i) → ℝ) :
    av M A U (f / g) = av M A U f / g := by
  unfold av
  rw [← mul_div_assoc, sm_div hg]

private lemma av_split (hab : Disjoint A B) (hbu : Disjoint B U)
    (f : (∀ i, V i) → ℝ) :
    av M (A ∪ B) U f = av M A U (av M B (A ∪ U) f) := by
  unfold av
  rw [← sm_mul (pf M (by simp) hab.symm hbu), ← mul_assoc, chain, sm_union hab]

private lemma av_comm (hab : Disjoint A B) (hbu : Disjoint B U) (haz : Disjoint A Z)
    (f : (∀ i, V i) → ℝ) :
    av M A U (av M B Z f) = av M B Z (av M A U f) := by
  unfold av
  rw [← sm_mul (pf M (by simp) hab.symm hbu), ← sm_mul (pf M (by simp) hab haz),
    sm_comm hab, mul_left_comm]

private theorem addParents_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let A (m : ℕ) := (addParents G)^[m] S
  have next (m : ℕ) : A (m + 1) = addParents G (A m) :=
    Function.iterate_succ_apply' _ _ _
  have strict (m : ℕ) (h : A m ≠ A (m + 1)) : A m ⊂ A (m + 1) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, h⟩
    rw [next m]
    exact Finset.subset_union_left
  have growth (m : ℕ) : A m ≠ A (m + 1) → m + 1 ≤ (A (m + 1)).card := by
    induction m with
    | zero =>
      intro h
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (card_lt_card (strict 0 h)))
    | succ m ih =>
      intro h
      have prev : A m ≠ A (m + 1) := by
        intro e
        apply h
        exact (next m).trans ((congrArg (addParents G) e).trans (next (m + 1)).symm)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih prev) (card_lt_card (strict (m + 1) h)))
  change addParents G (A (Fintype.card ι)) = A (Fintype.card ι)
  rw [← next]
  by_contra h
  exact (Nat.not_succ_le_self _) (le_trans (growth _ (Ne.symm h)) (card_le_univ _))

private theorem seed_subset_ancestors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = m
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans subset_union_left


/-- Cutting incoming arrows isolates the entire non-ancestral set in
the relevant moral graph. -/
private lemma bar_sep (h : ¬ ∃ i ∈ X, i ∈ ancestors G Y) :
    DSep (bar G X) X Y ∅ := by
  let H' := bar G X
  let K := ancestors G Y
  let N := ancestors H' (X ∪ Y)
  have d : Disjoint X K := disjoint_left.mpr fun i hi hj => h ⟨i,hi,hj⟩
  have dy := disjoint_of_subset_right (seed_subset_ancestors G Y) d
  have root {i : ι} (hi : i ∈ X) : H' i = ∅ := by simp [H', bar, hi]
  have parent {i j : ι} (hi : i ∈ X ∪ K) (hj : j ∈ H' i) : j ∈ K := by
    have hn : i ∉ X := fun h => (notMem_empty j) (root h ▸ hj)
    have hj' : j ∈ G i := by simpa [H', bar, hn] using hj
    change j ∈ ancestors G Y
    rw [← addParents_ancestors G Y]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, (mem_union.mp hi).resolve_left hn, hj'⟩)
  have sub (m : ℕ) : (addParents H')^[m] (X ∪ Y) ⊆ X ∪ K := by
    induction m with
    | zero => exact union_subset_union (Subset.refl X) (seed_subset_ancestors G Y)
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih hj
      · obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
        exact mem_union_right _ (parent (ih hi) hji)
  have noParent {i j : ι} (hi : i ∈ N) (hj : j ∈ X) (e : j ∈ H' i) : False :=
    disjoint_left.mp d hj (parent (sub _ hi) e)
  have fixed : addNeighbours H' N ∅ X = X := by
    refine Subset.antisymm ?_ subset_union_left
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hj
    obtain ⟨i, hi, _, hj, e | e | ⟨c,hc,he,_⟩⟩ := (mem_filter.mp hj).2.2
    · simp [root hi] at e
    · exact (noParent hj hi e).elim
    · exact (noParent hc hi he).elim
  have avoid (m : ℕ) : Disjoint ((addNeighbours H' N ∅)^[m] Y) X := by
    induction m with
    | zero => exact dy.symm
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      refine disjoint_left.mpr fun j hj hjX => ?_
      rcases mem_union.mp hj with hj | hj
      · exact disjoint_left.mp ih hj hjX
      obtain ⟨i, _, hi, _, e | e | ⟨c,hc,_,he⟩⟩ := (mem_filter.mp hj).2.2
      · exact noParent hi hjX e
      · simp [root hjX] at e
      · exact noParent hc hjX he
  simp only [DSep, DSepDir, union_empty, sdiff_empty, union_comm Y X]
  exact ⟨by rw [Function.iterate_fixed fixed]; exact dy, avoid _⟩

omit [Fintype ι] in
private lemma du (h : Disjoint A B) (k : Disjoint A U) : Disjoint A (B ∪ U) :=
  disjoint_union_right.mpr ⟨h,k⟩

omit [Fintype ι] in
private lemma dl (h : Disjoint A U) (k : Disjoint B U) : Disjoint (A ∪ B) U :=
  disjoint_union_left.mpr ⟨h,k⟩

private structure Sep (T Y A B : Finset ι) : Prop where
  ty : Disjoint T Y
  ta : Disjoint T A
  tb : Disjoint T B
  ya : Disjoint Y A
  yb : Disjoint Y B
  ab : Disjoint A B

/-- Average the joint conditional over B. Taking the outcome set to be
T ∪ Y gives the numerator, and taking it to be T gives the denominator. -/
private def q (Y A B : Finset ι) := av M B ∅ (p M ∅ Y (A ∪ B))
private def ratio (T Y A B : Finset ι) := q M (T ∪ Y) A B / sm Y (q M (T ∪ Y) A B)
private def mix (T Y A B : Finset ι) := av M A T (ratio M T Y A B)
private def simple (T Y A B J : Finset ι) :=
  av M A T (av M B ∅ (p M ∅ Y (J ∪ (A ∪ B))))

private lemma eval_shape (R : Fin 4 → Finset ι) (d : Disjoint (R 1) (R 3))
    (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = mix M (R 0) (R 1) (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_div, SetFormula.eval_mul, SetFormula.eval_prob, ← p_obs]
  unfold mix ratio q av
  rw [← sm_union d, ← chain]
  rfl

private lemma denom (d : Sep T Y A B) :
    sm Y (q M (T ∪ Y) A B) = q M T A B := by
  unfold q av
  rw [sm_comm d.yb, sm_mul (pf M (by simp) d.yb (by simp)), union_comm T Y,
    sm_p M (by simp) d.ty.symm (du d.ya d.yb)]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private lemma divide (hg : ∀ z, 0 < g z) (f : (∀ i, V i) → ℝ) : g * f / g = f := by
  funext x
  simp only [Pi.div_apply, Pi.mul_apply, mul_comm (g x), mul_div_cancel_right₀ _ (hg x).ne']

private lemma norm_joint (hyx : Disjoint Y X) (hyt : Disjoint Y T) (hyu : Disjoint Y U)
    (e : q M (T ∪ Y) A B = p M X (T ∪ Y) U) :
    ratio M T Y A B = p M X Y (T ∪ U) := by
  rw [ratio, e, union_comm T Y, sm_p M hyx hyt hyu, union_comm Y T, ← chain,
    divide (p_pos M _ _ _)]

section Rules
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private lemma obs (hyz : Disjoint Y Z) (hyu : Disjoint Y U) (hzu : Disjoint Z U)
    (h : DSep G Y Z U) : p M ∅ Y (Z ∪ U) = p M ∅ Y U := by
  funext z
  exact dc.rule1 G hG M ∅ Y Z U z z (fun _ _ => rfl) (by simp) (by simp) (by simp)
    hyz hyu hzu (by simpa using h)

private lemma exch (hyz : Disjoint Y Z) (hyu : Disjoint Y U) (hzu : Disjoint Z U)
    (h : DSep (under G Z) Y Z U) : p M ∅ Y (Z ∪ U) = p M Z Y U := by
  funext z
  simpa only [p, empty_union] using dc.rule2 G hG M ∅ Y Z U z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyz hyu hzu (by simpa using h)

private lemma unconf (hyz : Disjoint Y Z) (h : DSep (under G Z) Y Z ∅) :
    p M ∅ Y Z = p M Z Y ∅ := by
  simpa only [union_empty] using exch M dc hG hyz (by simp) (by simp) h

private lemma dropAct (hxy : Disjoint X Y) (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (h : DSep (bar G (Z ∪ X)) Y Z X) : p M (X ∪ Z) Y ∅ = p M X Y ∅ := by
  have e : bar (bar G X) Z = bar G (Z ∪ X) := by
    funext i
    by_cases hi : i ∈ Z <;> simp [bar, hi]
  funext z
  exact dc.rule3 G hG M X Y Z ∅ z z (fun _ _ => rfl)
    hxy hxz (by simp) hyz (by simp) (by simp) (by simpa [e] using h)

private lemma dropAll (hyz : Disjoint Y Z) (h : DSep (bar G Z) Y Z ∅) :
    p M Z Y ∅ = p M ∅ Y ∅ := by
  simpa only [empty_union] using dropAct M dc hG (X := ∅) (by simp) (by simp) hyz
    (by simpa using h)

private lemma afterAct (hxy : Disjoint X Y) (hxz : Disjoint X Z) (hyz : Disjoint Y Z)
    (h : DSep (under (bar G X) Z) Y Z X)
    (k : DSep (bar G (X ∪ Z)) Y X Z) : p M X Y Z = p M Z Y ∅ := by
  rw [← dropAct M dc hG hyz.symm hxz.symm hxy.symm k, union_comm Z X]
  funext z
  simpa only [p, union_empty] using dc.rule2 G hG M X Y Z ∅ z z (fun _ _ => rfl)
    hxy hxz (by simp) hyz (by simp) (by simp) (by simpa using h)

private lemma adjust (hyz : Disjoint Y Z) (hyb : Disjoint Y B) (hzb : Disjoint Z B)
    (h : DSep (bar G Z) Z B ∅) (k : DSep (under G Z) Y Z B) :
    av M B ∅ (p M ∅ Y (Z ∪ B)) = p M Z Y ∅ := by
  rw [exch M dc hG hyz hyb hzb k, av, ← dropAll M dc hG hzb.symm h.symm]
  simpa only [union_empty] using total M hzb.symm hyb.symm (U := ∅) (by simp)

private lemma obs0 (hyz : Disjoint Y Z) (h : DSep G Y Z ∅) :
    p M ∅ Y Z = p M ∅ Y ∅ := by
  simpa only [union_empty] using obs M dc hG hyz (by simp) (by simp) h

omit dc hG in
private lemma tot0 (hy : Disjoint A Y) : av M A ∅ (p M ∅ Y A) = p M ∅ Y ∅ := by
  simpa only [union_empty] using av_total M hy (U := ∅) (by simp)


private lemma simple_yb (d : Sep T Y A B) (h : DSep (under G T) Y T ∅)
    (k : DSep G Y B (A ∪ T)) : simple M T Y A B T = p M T Y ∅ := by
  have e : T ∪ (A ∪ B) = B ∪ (A ∪ T) := by ac_rfl
  rw [simple, e, obs M dc hG d.yb (du d.ya d.ty.symm) (du d.ab.symm d.tb.symm) k,
    av_const M (by simp) (pf M (by simp) d.yb.symm (du d.ab.symm d.tb.symm)),
    av_total M d.ya.symm d.ta.symm, unconf M dc hG d.ty.symm h]

private lemma simple_ya (d : Sep T Y A B) (h : DSep (bar G T) T B ∅)
    (k : DSep (under G T) Y T B) (l : DSep G Y A (B ∪ T)) :
    simple M T Y A B T = p M T Y ∅ := by
  have e : T ∪ (A ∪ B) = A ∪ (B ∪ T) := by ac_rfl
  rw [simple, e, obs M dc hG d.ya (du d.yb d.ty.symm) (du d.ab d.ta.symm) l,
    union_comm B T, adjust M dc hG d.ty.symm d.yb d.tb h k,
    av_const M d.ta.symm (pf M d.ta.symm d.ya.symm (by simp))]

private lemma simple_ab (d : Sep T Y A B) (h : ¬ ∃ i ∈ T, i ∈ ancestors G B)
    (k : DSep (under G T) Y T B) (l : DSep G A B T) :
    simple M T Y A B T = p M T Y ∅ := by
  have e : T ∪ (A ∪ B) = A ∪ (B ∪ T) := by ac_rfl
  have r : av M A T (p M ∅ Y (A ∪ (B ∪ T))) = p M ∅ Y (B ∪ T) := by
    have t := av_total M d.ya.symm (du d.ab d.ta.symm)
    unfold av at t ⊢
    rw [obs M dc hG d.ab d.ta.symm d.tb.symm l] at t
    exact t
  rw [simple, e, av_comm M d.ab d.tb.symm (by simp), r, union_comm B T,
    adjust M dc hG d.ty.symm d.yb d.tb (bar_sep h) k]

private lemma base1 (R : Fin 4 → Finset ι) (d : Sep (R 0) (R 1) (R 2) (R 3))
    (hc : E₁.HoldsSets G R) :
    simple M (R 0) (R 1) (R 2) (R 3) (R 0) = p M (R 0) (R 1) ∅ := by
  simp only [E₁, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  rcases hc with ⟨h,k⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩
  · exact simple_yb M dc hG d h.symm k
  · exact simple_ab M dc hG d h k.symm l
  · exact simple_ya M dc hG d (bar_sep h) k.symm l

private lemma base2 (R : Fin 4 → Finset ι) (d : Sep (R 0) (R 1) (R 2) (R 3))
    (hc : E₂.HoldsSets G R) :
    simple M (R 0) (R 1) (R 2) (R 3) ∅ = p M (R 0) (R 1) ∅ := by
  simp only [E₂, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  generalize R 0 = T, R 1 = Y, R 2 = A, R 3 = B at d hc ⊢
  rw [simple, empty_union]
  rcases hc with ⟨h,k⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l⟩ | ⟨h,k,l,m⟩ | ⟨h,k,l,m,n⟩
  · rw [obs M dc hG d.ya d.yb d.ab k, tot0 M d.yb.symm,
      av_const M d.ta.symm (pf M (by simp) d.ya.symm (by simp)),
      dropAll M dc hG d.ty.symm (bar_sep h).symm]
  · rw [union_comm A B, obs M dc hG d.yb d.ya d.ab.symm l,
      av_const M (by simp) (pf M (by simp) d.yb.symm d.ab.symm),
      dropAll M dc hG d.ty.symm (bar_sep h).symm]
    unfold av
    rw [obs0 M dc hG d.ta.symm k]
    exact tot0 M d.ya.symm
  · rw [dropAll M dc hG d.ty.symm (bar_sep h).symm, union_comm A B]
    have t := av_total M d.yb.symm d.ab.symm
    unfold av at t ⊢
    rw [obs0 M dc hG d.ab.symm l.symm] at t
    rw [t, obs0 M dc hG d.ta.symm k]
    exact tot0 M d.ya.symm
  · rw [union_comm A B, obs M dc hG d.yb d.ya d.ab.symm h,
      av_const M (by simp) (pf M (by simp) d.yb.symm d.ab.symm),
      ← obs M dc hG d.ty.symm d.ya d.ta k, union_comm T A,
      av_total M d.ya.symm d.ta.symm, unconf M dc hG d.ty.symm l]
  · rw [← obs M dc hG d.ty.symm (du d.ya d.yb) (du d.ta d.tb) l]
    exact simple_ab M dc hG d h k m
  · rw [adjust M dc hG d.ya d.yb d.ab (bar_sep m) n,
      ← afterAct M dc hG d.ty d.ta d.ya k l, av, unconf M dc hG d.ta.symm h]
    simpa only [union_empty] using total M d.ta.symm d.ya.symm (U := ∅) (by simp)

private lemma easy_cancel (d : Sep T Y A B) (h : DSep G T B A) :
    mix M T Y A B = simple M T Y A B T := by
  have e : p M ∅ T (A ∪ B) = p M ∅ T A := by
    rw [union_comm A B, obs M dc hG d.tb d.ta d.ab.symm h]
  have k := pf M (X := ∅) (by simp) d.tb.symm d.ab.symm
  rw [mix, ratio, denom M d, q, q, ← chain, e, av_mul M k, av_const M (by simp) k,
    divide (p_pos M _ _ _)]
  rfl

private lemma baseC (R : Fin 4 → Finset ι) (d : Sep (R 0) (R 1) (R 2) (R 3))
    (hc : C.HoldsSets G R) :
    mix M (R 0) (R 1) (R 2) (R 3) = p M (R 0) (R 1) ∅ := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  generalize R 0 = T, R 1 = Y, R 2 = A, R 3 = B at d hc ⊢
  have ct := av_const M d.ta.symm (pf M d.ta.symm d.ya.symm (U := ∅) (by simp))
  rcases hc with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k,l,m⟩ | ⟨h,k,l,m⟩
  · have e : q M (T ∪ Y) A B = p M ∅ (T ∪ Y) A := by
      have t := av_total M (du d.tb.symm d.yb.symm) d.ab.symm
      unfold q av
      unfold av at t
      rw [obs0 M dc hG d.ab.symm k.symm, union_comm B A] at t
      exact t
    rw [mix, norm_joint M (by simp) d.ty.symm d.ya e, union_comm T A,
      av_total M d.ya.symm d.ta.symm, unconf M dc hG d.ty.symm h.symm]
  · have e : T ∪ (A ∪ B) = B ∪ (A ∪ T) := by ac_rfl
    have g := pf M (X := ∅) (by simp) d.yb.symm (du d.ab.symm d.tb.symm)
    rw [mix, ratio, denom M d, q, ← chain, e,
      obs M dc hG d.yb (du d.ya d.ty.symm) (du d.ab.symm d.tb.symm) k,
      mul_comm, av_mul M g, mul_comm, q, divide (av_pos M B ∅ (p_pos M _ _ _)),
      av_total M d.ya.symm d.ta.symm, unconf M dc hG d.ty.symm h.symm]
  · have e : q M (T ∪ Y) A B = p M ∅ (T ∪ Y) ∅ := by
      rw [q, obs M dc hG (dl d.ta d.ya) (dl d.tb d.yb) d.ab k.symm,
        tot0 M (du d.tb.symm d.yb.symm)]
    rw [mix, norm_joint M (by simp) d.ty.symm (by simp) e, union_empty,
      unconf M dc hG d.ty.symm h.symm, ct]
  · rw [easy_cancel M dc hG d l, simple_ya M dc hG d h k.symm m]
  · have e : q M (T ∪ Y) A B = p M A (T ∪ Y) ∅ :=
      adjust M dc hG (dl d.ta d.ya) (dl d.tb d.yb) d.ab h k.symm
    rw [mix, norm_joint M d.ya d.ty.symm (by simp) e, union_empty,
      afterAct M dc hG d.ya.symm d.ta.symm d.ty.symm l.symm m.symm, ct]


private structure Apart (Z T Y A B : Finset ι) : Prop where
  t : Disjoint Z T
  y : Disjoint Z Y
  a : Disjoint Z A
  b : Disjoint Z B

/- The step splitting both roles. Decomposition and weak union follow by
restricting the seeds of moral reachability and enlarging the blocking set. -/
omit dc hG in
private lemma ancSub {G' : Graph ι} (hg : G'.Sub G) (hs : S ⊆ U) :
    ancestors G' S ⊆ ancestors G U := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj|hj
    · exact mem_union_left _ (ih hj)
    obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, ih hi, hg i hji⟩)

omit dc hG in
private lemma ancSum (G : Graph ι) (S U : Finset ι) :
    ancestors G (S ∪ U) = ancestors G S ∪ ancestors G U := by
  have e (I J : Finset ι) : addParents G (I ∪ J) = addParents G I ∪ addParents G J := by
    ext i
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and, or_and_right,
      exists_or]
    simp only [or_assoc, or_left_comm]
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, e]

omit dc hG in
private lemma restrictDir (h : DSepDir G X Y Z)
    (ha : A ⊆ X) (hb : B ⊆ Y) (hz : Z ⊆ U) (hs : A ∪ B ∪ U ⊆ X ∪ Y ∪ Z) :
    DSepDir G A B U := by
  let I := ancestors G (A ∪ B ∪ U)
  let J := ancestors G (X ∪ Y ∪ Z)
  have sub : I ⊆ J := ancSub (fun _ => Subset.rfl) hs
  have edge {i j : ι} (e : moralAdj G I i j) : moralAdj G J i j := by
    refine ⟨sub e.1, sub e.2.1, ?_⟩
    rcases e.2.2 with e | e | ⟨c,hc,hi,hj⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨c, sub hc, hi, hj⟩)
  have reach (k : ℕ) :
      (addNeighbours G I U)^[k] (A \ U) ⊆ (addNeighbours G J Z)^[k] (X \ Z) := by
    induction k with
    | zero =>
      exact fun _ hi => mem_sdiff.mpr ⟨ha (mem_sdiff.mp hi).1,
        fun e => (mem_sdiff.mp hi).2 (hz e)⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi|hi
      · exact mem_union_left _ (ih hi)
      obtain ⟨hiU, j, hj, e⟩ := (mem_filter.mp hi).2
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun p => hiU (hz p), j, ih hj, edge e⟩)
  exact Disjoint.mono (reach _) (fun _ hi => mem_sdiff.mpr ⟨hb (mem_sdiff.mp hi).1,
    fun e => (mem_sdiff.mp hi).2 (hz e)⟩) h

omit dc hG in
private lemma sepParts (h : DSep G Y (A ∪ S) U) :
    DSep G Y A U ∧ DSep G Y S (A ∪ U) := by
  have e : Y ∪ S ∪ (A ∪ U) = Y ∪ (A ∪ S) ∪ U := by ac_rfl
  have e' : S ∪ Y ∪ (A ∪ U) = A ∪ S ∪ Y ∪ U := by ac_rfl
  exact ⟨⟨restrictDir h.1 Subset.rfl subset_union_left Subset.rfl
              (union_subset_union (union_subset_union Subset.rfl subset_union_left) Subset.rfl),
            restrictDir h.2 subset_union_left Subset.rfl Subset.rfl
              (union_subset_union (union_subset_union subset_union_left Subset.rfl) Subset.rfl)⟩,
         ⟨restrictDir h.1 Subset.rfl subset_union_right subset_union_right e.subset,
          restrictDir h.2 subset_union_right Subset.rfl subset_union_right e'.subset⟩⟩

private lemma obsDo (d : Sep X Y Z U) (h : DSep (bar G X) Y Z (X ∪ U)) :
    p M X Y (Z ∪ U) = p M X Y U := by
  funext x
  exact dc.rule1 G hG M X Y Z U x x (fun _ _ => rfl) d.ty d.ta d.tb d.ya d.yb d.ab h

private lemma exchDo (d : Sep X Y Z U) (h : DSep (under (bar G X) Z) Y Z (X ∪ U)) :
    p M X Y (Z ∪ U) = p M (X ∪ Z) Y U := by
  funext x
  exact dc.rule2 G hG M X Y Z U x x (fun _ _ => rfl) d.ty d.ta d.tb d.ya d.yb d.ab h

/-- Remove observations S by Rule 1, then actions A by Rule 3.
U is the context that stays in the conditional. -/
private lemma dropContext (d : Sep T Y A U) (s : Apart S T Y A U)
    (hn : Disjoint A (ancestors (bar G T) U))
    (h : DSep (bar G (A ∪ T)) Y (A ∪ S) (T ∪ U)) :
    p M (A ∪ T) Y (S ∪ U) = p M T Y U := by
  obtain ⟨ha, hs⟩ := sepParts h
  rw [← union_assoc] at hs
  have ds : Sep (A ∪ T) Y S U :=
    ⟨dl d.ya.symm d.ty, (du s.a s.t).symm, dl d.ab d.tb, s.y.symm, d.yb, s.b⟩
  rw [obsDo M dc hG ds hs, union_comm A T]
  have e : bar (bar G T) A = bar G (A ∪ T) := by
    funext i
    by_cases hi : i ∈ A <;> simp [bar, hi]
  funext x
  exact dc.rule3 G hG M T Y A U x x (fun _ _ => rfl) d.ty d.ta d.tb d.ya d.yb d.ab
    (by rw [sdiff_eq_self_of_disjoint hn, e]; exact ha)

/-- After splitting the B weight, the conditional average over B
is an ordinary marginalization in the law under intervention on A. -/
private lemma contextJoint (d : Sep A B S Z) (u : Apart U A B S Z)
    (hb : DSep (bar G A) B (A ∪ S) Z) (hn : Disjoint A (ancestors G Z))
    (hu : DSep (under G A) A U (B ∪ (S ∪ Z))) :
    q M U (A ∪ S) (B ∪ Z) = av M Z ∅ (p M A U (S ∪ Z)) := by
  have db : Sep ∅ B A Z := ⟨by simp, by simp, by simp, d.ty.symm, d.yb, d.tb⟩
  have sb : Apart S ∅ B A Z := ⟨by simp, d.ya.symm, d.ta.symm, d.ab⟩
  have eb : p M A B (S ∪ Z) = p M ∅ B Z := by
    simpa only [union_empty] using dropContext M dc hG db sb
      (by simpa using hn) (by simpa using hb)
  have e : A ∪ S ∪ (B ∪ Z) = A ∪ (B ∪ (S ∪ Z)) := by ac_rfl
  rw [q, e, exch M dc hG u.t (du u.y (du u.a u.b)) (du d.ty (du d.ta d.tb)) hu.symm,
    union_comm B Z, av_split M d.yb.symm (by simp), union_empty]
  apply congrArg (av M Z ∅)
  rw [av, ← eb, total M d.ty.symm u.y.symm (du d.ya d.yb)]

private def weighted (Z : Finset ι) (w f : (∀ i, V i) → ℝ) :=
  av M Z ∅ (w * f) / av M Z ∅ w

omit dc hG in
private lemma weighted_const (hf : Free Z f) (hw : ∀ x, 0 < g x) :
    weighted M Z g f = f := by
  rw [weighted, mul_comm, av_mul M hf, mul_comm, divide (av_pos M _ _ hw)]

omit dc hG in
private lemma weighted_fixed (hg : Free Z g) (hw : ∀ x, 0 < g x) (f : (∀ i, V i) → ℝ) :
    weighted M Z g f = av M Z ∅ f := by
  rw [weighted, av_mul M hg, av_const M (by simp) hg, divide hw]

/-- Summing the joint over Y gives the normalizer. Exchange observation
of T for intervention after factoring the joint. -/
private lemma contextRatio (d : Sep A B S Z) (t : Apart T A B S Z)
    (y : Apart Y A B S Z) (ty : Disjoint T Y)
    (hb : DSep (bar G A) B (A ∪ S) Z) (hn : Disjoint A (ancestors G Z))
    (hu : DSep (under G A) A (T ∪ Y) (B ∪ (S ∪ Z)))
    (ht : DSep (under (bar G A) T) T Y (A ∪ (S ∪ Z))) :
    ratio M T Y (A ∪ S) (B ∪ Z) =
      weighted M Z (p M A T (S ∪ Z)) (p M (A ∪ T) Y (S ∪ Z)) := by
  have u : Apart (T ∪ Y) A B S Z :=
    ⟨dl t.t y.t, dl t.y y.y, dl t.a y.a, dl t.b y.b⟩
  have dt : Sep A Y T (S ∪ Z) :=
    ⟨y.t.symm, t.t.symm, du d.ta d.tb, ty.symm, du y.a y.b, du t.a t.b⟩
  have e : sm Y (av M Z ∅ (p M A (T ∪ Y) (S ∪ Z))) =
      av M Z ∅ (p M A T (S ∪ Z)) := by
    unfold av
    rw [sm_comm y.b, sm_mul (pf M (by simp) y.b (by simp)), union_comm T Y,
      sm_p M y.t ty.symm (du y.a y.b)]
  rw [ratio, contextJoint M dc hG d u hb hn hu, e, ← chain, exchDo M dc hG dt ht.symm]
  rfl

/-- When the treatment weight ignores Z, the Z average uses its original
weights. These coincide with the interventional weights given U. -/
private lemma averageZ (d : Sep T Y A S) (z : Apart Z T Y A S)
    (hn : ¬ ∃ i ∈ T, i ∈ ancestors G Z) (ht : DSep (bar G A) T Z (A ∪ S))
    (zu : Disjoint Z U) (he : p M T Z U = p M T Z ∅) :
    weighted M Z (p M A T (S ∪ Z)) (p M T Y (Z ∪ U)) = p M T Y U := by
  have dz : Sep A T Z S :=
    ⟨d.ta.symm, z.a.symm, d.ab, z.t.symm, d.tb, z.b⟩
  rw [union_comm S Z, obsDo M dc hG dz ht,
    weighted_fixed M (pf M z.a z.t z.b) (p_pos M _ _ _), av,
    ← dropAll M dc hG z.t (bar_sep hn).symm, ← he, total M z.t z.y zu]

private lemma averageS (d : Sep T Y A S) (h : DSep (under G T) S T ∅) :
    av M (A ∪ S) T (p M T Y S) = p M T Y ∅ := by
  rw [union_comm A S, av_split M d.ab.symm d.ta.symm,
    av_const M (du d.ab d.ta.symm) (pf M d.ta.symm d.ya.symm d.ab),
    av, unconf M dc hG d.tb.symm h]
  simpa only [union_empty] using total M d.tb.symm d.yb.symm (U := ∅) (by simp)

/-- S and Z are the parts isolated from the first and second summed roles.
The four alternatives retain neither, just Z, just S, or both contexts. -/
private lemma viaSplit (R : Fin 6 → Finset ι)
    (d : Sep (R 0) (R 1) (R 2) (R 3))
    (s : Apart (R 4) (R 0) (R 1) (R 2) (R 3))
    (z : Apart (R 5) (R 0) (R 1) (R 2) (R 3)) (sz : Disjoint (R 4) (R 5))
    (h : W_1.HoldsSets G R) :
    mix M (R 0) (R 1) (R 2 ∪ R 4) (R 3 ∪ R 5) = p M (R 0) (R 1) ∅ := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at h
  generalize R 0 = T, R 1 = Y, R 2 = A, R 3 = B, R 4 = S, R 5 = Z at d s z sz h ⊢
  obtain ⟨hb, hn, hu, ht, casesW⟩ := h
  have na : Disjoint A (ancestors G Z) := disjoint_left.mpr fun i hi hj => hn ⟨i,hi,hj⟩
  have nz : Disjoint A (ancestors (bar G T) Z) := by
    have sub : (bar G T).Sub G := by
      intro i
      by_cases hi : i ∈ T <;> simp [bar, hi]
    exact disjoint_of_subset_right (ancSub sub Subset.rfl) na
  have ab : Sep A B S Z :=
    ⟨d.ab, s.a.symm, z.a.symm, s.b.symm, z.b.symm, sz⟩
  have ta : Apart T A B S Z := ⟨d.ta, d.tb, s.t.symm, z.t.symm⟩
  have ya : Apart Y A B S Z := ⟨d.ya, d.yb, s.y.symm, z.y.symm⟩
  have ds : Sep T Y A S := ⟨d.ty, d.ta, s.t.symm, d.ya, s.y.symm, s.a.symm⟩
  have dz : Sep T Y A Z := ⟨d.ty, d.ta, z.t.symm, d.ya, z.y.symm, z.a.symm⟩
  have zs : Apart Z T Y A S := ⟨z.t, z.y, z.a, sz.symm⟩
  have ct := av_const M (du d.ta s.t.symm).symm
    (pf M (du d.ta s.t.symm).symm (du d.ya s.y.symm).symm (U := ∅) (by simp))
  have pos := p_pos M A T (S ∪ Z)
  rw [mix, contextRatio M dc hG ab ta ya d.ty hb na hu ht]
  rcases casesW with h | ⟨⟨nt,k⟩,h⟩ | ⟨ns,l,h⟩ | ⟨ns,l,⟨nt,k⟩,m,h⟩
  · have d0 : Sep T Y A ∅ := ⟨d.ty, d.ta, by simp, d.ya, by simp, by simp⟩
    have sz0 : Apart (S ∪ Z) T Y A ∅ := ⟨dl s.t z.t, dl s.y z.y, dl s.a z.a, by simp⟩
    have e : p M (A ∪ T) Y (S ∪ Z) = p M T Y ∅ := by
      simpa only [union_empty] using dropContext M dc hG d0 sz0 (by simp) (by simpa using h)
    rw [e, weighted_const M (pf M z.t z.y (by simp)) pos, ct]
  · have ss : Apart S T Y A Z := ⟨s.t, s.y, s.a, sz⟩
    have e := averageZ M dc hG ds zs nt k (U := ∅) (by simp) rfl
    rw [union_empty] at e
    rw [dropContext M dc hG dz ss nz h, e, ct]
  · have naS : Disjoint A (ancestors (bar G T) S) :=
      disjoint_left.mpr fun i hi hj => ns ⟨i,hi,hj⟩
    have e := dropContext M dc hG ds zs naS h
    rw [union_comm Z S] at e
    rw [e, weighted_const M (pf M z.t z.y sz.symm) pos, averageS M dc hG ds l]
  · have naS : Disjoint A (ancestors (bar G T) S) :=
      disjoint_left.mpr fun i hi hj => ns ⟨i,hi,hj⟩
    have db : Sep T Y A (S ∪ Z) :=
      ⟨d.ty, d.ta, du s.t.symm z.t.symm, d.ya, du s.y.symm z.y.symm, du s.a.symm z.a.symm⟩
    have none : Apart ∅ T Y A (S ∪ Z) := ⟨by simp, by simp, by simp, by simp⟩
    have e : p M (A ∪ T) Y (S ∪ Z) = p M T Y (S ∪ Z) := by
      simpa only [empty_union] using dropContext M dc hG db none
        (by rw [ancSum]; exact du naS nz) (by simpa using h)
    have tz : Sep T Z S ∅ := ⟨z.t.symm, s.t.symm, by simp, sz.symm, by simp, by simp⟩
    have law : p M T Z S = p M T Z ∅ := by
      simpa only [union_empty] using obsDo M dc hG tz (by simpa using m)
    have ez := averageZ M dc hG ds zs nt k sz.symm law
    rw [union_comm Z S] at ez
    rw [e, ez, averageS M dc hG ds l]


/- Removing coordinates from a conditional average. -/
private lemma peel (hzy : Disjoint Z Y) (hzu : Disjoint Z U)
    (hza : Disjoint Z A) (hya : Disjoint Y A)
    (h : DSep G Y Z A ∨ p M ∅ Z U = p M ∅ Z A) :
    av M Z U (p M ∅ Y (Z ∪ A)) = p M ∅ Y A := by
  rcases h with h | h
  · rw [obs M dc hG hzy.symm hya hza h,
      av_const M hzu (pf M (by simp) hzy hza)]
  · unfold av
    rw [h]
    exact av_total M hzy hza

private lemma obs_part (hzt : Disjoint Z T) (hzb : Disjoint Z B) (hza : Disjoint Z A)
    (htb : Disjoint T B) (hta : Disjoint T A) (hba : Disjoint B A)
    (h : DSep G Z (T ∪ B) A) :
    p M ∅ Z (B ∪ A) = p M ∅ Z A := by
  have e := obs M dc hG (du hzt hzb) hza (dl hta hba) h
  rw [union_assoc] at e
  rw [← av_total M hzt.symm (du htb hta), e,
    av_const M (du htb hta) (pf M (by simp) hzt.symm hta)]

private lemma weights (d : Sep T Y A B) (z : Apart Z T Y A B)
    (h : DSep G Z (T ∪ B) A) :
    p M ∅ Z (A ∪ T) = p M ∅ Z (A ∪ B) := by
  have e := obs_part M dc hG z.t z.b z.a d.tb d.ta d.ab.symm h
  rw [union_comm T B] at h
  rw [union_comm A B, e, union_comm A T,
    obs_part M dc hG z.b z.t z.a d.tb.symm d.ab.symm d.ta h]

/-- If Z is independent of (T,B) given A, the chain rule in both orders
shows that adding Z to A does not change the treatment weight. -/
private lemma stableT (d : Sep T Y A B) (z : Apart Z T Y A B)
    (h : DSep G Z (T ∪ B) A) :
    p M ∅ T (Z ∪ (A ∪ B)) = p M ∅ T (A ∪ B) := by
  have e := obs_part M dc hG z.t z.b z.a d.tb d.ta d.ab.symm h
  have k := obs M dc hG (du z.t z.b) z.a (dl d.ta d.ab.symm) h
  have l : p M ∅ Z (T ∪ (A ∪ B)) = p M ∅ Z (A ∪ B) := by
    rw [union_comm A B, e, ← union_assoc, k]
  have m := chain M ∅ Z T (A ∪ B)
  rw [union_comm Z T, ← chain, l, mul_comm (p M ∅ T (A ∪ B))] at m
  funext x
  exact mul_left_cancel₀ (p_pos M ∅ Z (A ∪ B) x).ne' (congrFun m x)

private lemma removeA (d : Sep T Y A B) (z : Apart Z T Y A B)
    (h : DSep G (T ∪ Y) Z (A ∪ B) ∨ DSep G Z (T ∪ B) A) :
    mix M T Y (A ∪ Z) B = mix M T Y A B := by
  rw [mix, mix, av_split M z.a.symm z.t]
  have e : A ∪ Z ∪ B = Z ∪ (A ∪ B) := by ac_rfl
  rcases h with h | h
  · have k : q M (T ∪ Y) (A ∪ Z) B = q M (T ∪ Y) A B := by
      unfold q
      rw [e, obs M dc hG (dl z.t.symm z.y.symm) (du (dl d.ta d.ya) (dl d.tb d.yb))
        (du z.a z.b) h]
    have f : Free Z (q M (T ∪ Y) A B) :=
      av_free M z.b (by simp) (pf M (by simp) (du z.t z.y) (du z.a z.b))
    rw [ratio, k, av_const M (du z.a z.t) (f.div (f.sm z.y))]
    rfl
  · have d' : Sep T Y (A ∪ Z) B :=
      ⟨d.ty, du d.ta z.t.symm, d.tb, du d.ya z.y.symm, d.yb, dl d.ab z.b⟩
    have k : q M T (A ∪ Z) B = q M T A B := by
      unfold q
      rw [e, stableT M dc hG d z h]
    have f : Free Z (q M T A B) :=
      av_free M z.b (by simp) (pf M (by simp) z.t (du z.a z.b))
    rw [ratio, denom M d', k, av_div M f, ratio, denom M d]
    have t := peel M dc hG (du z.t z.y) (du z.a z.t) (du z.a z.b)
      (du (dl d.ta d.ya) (dl d.tb d.yb)) (Or.inr (weights M dc hG d z h))
    unfold q
    rw [e, av_comm M z.b (du d.ab.symm d.tb.symm) (by simp), t]

private lemma removeB (d : Sep T Y A B) (z : Apart Z T Y A B)
    (h : DSep G (T ∪ Y) Z (A ∪ B) ∨ DSep G A Z B) :
    mix M T Y A (B ∪ Z) = mix M T Y A B := by
  have k : q M (T ∪ Y) A (B ∪ Z) = q M (T ∪ Y) A B := by
    have e : A ∪ (B ∪ Z) = Z ∪ (A ∪ B) := by ac_rfl
    unfold q
    rw [av_split M z.b.symm (by simp), union_empty, e]
    apply congrArg (av M B ∅)
    exact peel M dc hG (du z.t z.y) z.b (du z.a z.b)
      (du (dl d.ta d.ya) (dl d.tb d.yb)) (h.imp_right fun hj =>
        (obs M dc hG z.a z.b d.ab hj.symm).symm)
  unfold mix ratio
  rw [k]

private lemma simpleA (d : Sep T Y A B) (z : Apart Z T Y A B)
    (jy : Disjoint J Y) (jz : Disjoint J Z)
    (h : DSep G Y Z (J ∪ (A ∪ B)) ∨ p M ∅ Z (A ∪ T) = p M ∅ Z (J ∪ (A ∪ B))) :
    simple M T Y (A ∪ Z) B J = simple M T Y A B J := by
  have e : J ∪ (A ∪ Z ∪ B) = Z ∪ (J ∪ (A ∪ B)) := by ac_rfl
  unfold simple
  rw [av_split M z.a.symm z.t, av_comm M z.b (du d.ab.symm d.tb.symm) (by simp), e,
    peel M dc hG z.y (du z.a z.t) (du jz.symm (du z.a z.b)) (du jy.symm (du d.ya d.yb)) h]

/-- The same averaging step handles the unshared part of B during cancellation
and the B removals in both simpler formulas. -/
private lemma peelB (hzy : Disjoint Z Y) (hzb : Disjoint Z B) (hzs : Disjoint Z S)
    (hzu : Disjoint Z U) (hyu : Disjoint Y U) (hby : Disjoint B Y)
    (hsy : Disjoint S Y) (hub : Disjoint U B) (hus : Disjoint U S)
    (h : DSep G Y Z (U ∪ (B ∪ S)) ∨ DSep G Z U (B ∪ S)) :
    av M (B ∪ Z) S (p M ∅ Y (U ∪ (B ∪ Z ∪ S))) =
      av M B S (p M ∅ Y (U ∪ (B ∪ S))) := by
  have e : U ∪ (B ∪ Z ∪ S) = Z ∪ (U ∪ (B ∪ S)) := by ac_rfl
  rw [av_split M hzb.symm hzs, e]
  apply congrArg (av M B S)
  exact peel M dc hG hzy (du hzb hzs) (du hzu (du hzb hzs))
    (du hyu (du hby.symm hsy.symm)) (h.imp_right fun hj =>
      (obs M dc hG hzu (du hzb hzs) (du hub hus) hj).symm)

private lemma simpleB (d : Sep T Y A B) (z : Apart Z T Y A B)
    (jy : Disjoint J Y) (jz : Disjoint J Z) (jb : Disjoint J B)
    (h : DSep G Y Z (A ∪ J ∪ B) ∨ DSep G Z (A ∪ J) B) :
    simple M T Y A (B ∪ Z) J = simple M T Y A B J := by
  have e : J ∪ (A ∪ (B ∪ Z)) = A ∪ J ∪ (B ∪ Z) := by ac_rfl
  have e' : J ∪ (A ∪ B) = A ∪ J ∪ B := by ac_rfl
  rw [simple, simple, e, e']
  apply congrArg (av M A T)
  simpa only [union_empty] using peelB M dc hG z.y z.b (S := ∅) (by simp)
    (du z.a jz.symm) (du d.ya jy.symm) d.yb.symm (by simp) (dl d.ab jb)
    (by simp) (by simpa only [union_empty] using h)


private lemma simple1A (d : Sep T Y A B) (z : Apart Z T Y A B)
    (h : (DE₁ 0).HoldsSets G ![T,Y,A,B,Z]) :
    simple M T Y (A ∪ Z) B T = simple M T Y A B T := by
  apply simpleA M dc hG d z d.ty z.t.symm
  have hh : DSep G Y Z (T ∪ (A ∪ B)) ∨ DSep G Z B (A ∪ T) := by
    simpa [DE₁, Crit.HoldsSets, Mut.graphSets, roleUnion, union_comm, union_left_comm,
      union_assoc] using h
  apply hh.imp_right
  intro k
  have e : T ∪ (A ∪ B) = B ∪ (A ∪ T) := by ac_rfl
  rw [e, obs M dc hG z.b (du z.a z.t) (du d.ab.symm d.tb.symm) k]

private lemma simple2A (d : Sep T Y A B) (z : Apart Z T Y A B)
    (h : (DE₂ 0).HoldsSets G ![T,Y,A,B,Z]) :
    simple M T Y (A ∪ Z) B ∅ = simple M T Y A B ∅ := by
  apply simpleA M dc hG d z (by simp) (by simp)
  rw [empty_union]
  have hh : DSep G Y Z (A ∪ B) ∨ DSep G Z (T ∪ B) A := by
    simpa [DE₂, Crit.HoldsSets, Mut.graphSets, roleUnion] using h
  exact hh.imp_right (weights M dc hG d z)

end Rules
end

noncomputable section
variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
variable {T Y A B Z S : Finset (Fin n)}

/-- Induction for any of the three formulas with two summed roles. -/
private lemma prune4 {c : GraphCond 4} {dr : Fin 2 → Crit 5}
    (P : Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Finset (Fin n) → Prop)
    (base : ∀ R, Sep (R 0) (R 1) (R 2) (R 3) → c n G R → P (R 0) (R 1) (R 2) (R 3))
    (sa : ∀ {T Y A B Z}, Sep T Y A B → Apart Z T Y A B →
      (dr 0).HoldsSets G ![T,Y,A,B,Z] → P T Y A B → P T Y (A ∪ Z) B)
    (sb : ∀ {T Y A B Z}, Sep T Y A B → Apart Z T Y A B →
      (dr 1).HoldsSets G ![T,Y,A,B,Z] → P T Y A B → P T Y A (B ∪ Z))
    {R : Fin 4 → Finset (Fin n)} (hc : GraphCond.Pruned c dr n G R)
    (d : Sep (R 0) (R 1) (R 2) (R 3)) : P (R 0) (R 1) (R 2) (R 3) := by
  induction hc with
  | base R h => exact base R d h
  | step R i v hv hd _ ih =>
    rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl | rfl
    · have sub : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
      have d' : Sep (R 0) (R 1) (R 2 \ {v}) (R 3) :=
        ⟨d.ty, disjoint_of_subset_right sdiff_subset d.ta, d.tb,
          disjoint_of_subset_right sdiff_subset d.ya, d.yb, disjoint_of_subset_left sdiff_subset d.ab⟩
      have z : Apart {v} (R 0) (R 1) (R 2 \ {v}) (R 3) :=
        ⟨disjoint_of_subset_left sub d.ta.symm, disjoint_of_subset_left sub d.ya.symm,
          disjoint_sdiff, disjoint_of_subset_left sub d.ab⟩
      have e : isolateRole R 0 v = ![R 0,R 1,R 2 \ {v},R 3,{v}] := by
        funext j
        rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by decide) j with
          rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [e] at hd
      simpa only [sdiff_union_of_subset sub] using sa d' z hd (ih d')
    · have sub : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
      have d' : Sep (R 0) (R 1) (R 2) (R 3 \ {v}) :=
        ⟨d.ty, d.ta, disjoint_of_subset_right sdiff_subset d.tb, d.ya,
          disjoint_of_subset_right sdiff_subset d.yb, disjoint_of_subset_right sdiff_subset d.ab⟩
      have z : Apart {v} (R 0) (R 1) (R 2) (R 3 \ {v}) :=
        ⟨disjoint_of_subset_left sub d.tb.symm, disjoint_of_subset_left sub d.yb.symm,
          disjoint_of_subset_left sub d.ab.symm, disjoint_sdiff⟩
      have e : isolateRole R 1 v = ![R 0,R 1,R 2,R 3 \ {v},{v}] := by
        funext j
        rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by decide) j with
          rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [e] at hd
      simpa only [sdiff_union_of_subset sub] using sb d' z hd (ih d')

include dc hG
private lemma pruned1 (R : Fin 4 → Finset (Fin n)) (d : Sep (R 0) (R 1) (R 2) (R 3))
    (h : E₁.pruned DE₁ n G R) :
    simple M (R 0) (R 1) (R 2) (R 3) (R 0) = p M (R 0) (R 1) ∅ := by
  refine prune4 (fun T Y A B => simple M T Y A B T = p M T Y ∅)
    (base1 M dc hG) ?_ ?_ ((GraphCond.pruned_sets E₁ DE₁ G R).mpr h) d
  · intro T Y A B Z d z k ih
    exact (simple1A M dc hG d z k).trans ih
  · intro T Y A B Z d z k ih
    refine (simpleB M dc hG d z d.ty z.t.symm d.tb ?_).trans ih
    simpa [DE₁, Crit.HoldsSets, Mut.graphSets, roleUnion, union_assoc, union_comm,
      union_left_comm] using k

private lemma pruned2 (R : Fin 4 → Finset (Fin n)) (d : Sep (R 0) (R 1) (R 2) (R 3))
    (h : E₂.pruned DE₂ n G R) :
    simple M (R 0) (R 1) (R 2) (R 3) ∅ = p M (R 0) (R 1) ∅ := by
  refine prune4 (fun T Y A B => simple M T Y A B ∅ = p M T Y ∅)
    (base2 M dc hG) ?_ ?_ ((GraphCond.pruned_sets E₂ DE₂ G R).mpr h) d
  · intro T Y A B Z d z k ih
    exact (simple2A M dc hG d z k).trans ih
  · intro T Y A B Z d z k ih
    refine (simpleB M dc hG d z (by simp) (by simp) (by simp) ?_).trans ih
    simpa [DE₂, Crit.HoldsSets, Mut.graphSets, roleUnion] using k


/- Cancellation. The flag changes only the conditioning set of the
outcome. Throughout the induction the outer averaging law stays P(A|T). -/
private def givenA (b : Bool) (T A : Finset (Fin n)) :=
  bif b then A ∪ T else A

private def innerAvg (b : Bool) (T Y A B S : Finset (Fin n)) :=
  av M B S (p M ∅ Y (givenA b T A ∪ (B ∪ S)))

/-- The inner average is constant in the remaining shared coordinates,
and its outer average already equals the effect. -/
private def Reduced (b : Bool) (T Y A B S : Finset (Fin n)) : Prop :=
  Free S (innerAvg M b T Y A B S) ∧
  av M A T (innerAvg M b T Y A B S) = p M T Y ∅

omit dc hG in
private lemma given_disj (b : Bool) (ha : Disjoint Z A) (ht : Disjoint Z T) :
    Disjoint Z (givenA b T A) := by
  cases b
  · exact ha
  · exact du ha ht

omit dc hG [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
private lemma free_union {f : (∀ i, V i) → ℝ} (ha : Free A f) (hb : Free B f) :
    Free (A ∪ B) f := by
  intro x z e
  let w : ∀ i, V i := fun i => if i ∈ A then x i else z i
  refine (ha w z ?_).trans (hb x w ?_)
  · intro i hi
    simp [w, hi]
  · intro i hi
    by_cases h : i ∈ A
    · simp [w, h]
    · simp [w, h, e i (by simp [hi, h])]

private lemma loseT (d : Sep T Y A B) (s : Apart S T Y A B)
    (h : DSep G Y T (A ∪ (B ∪ S))) (ih : Reduced M false T Y A B S) :
    Reduced M true T Y A B S := by
  have e : innerAvg M true T Y A B S = innerAvg M false T Y A B S := by
    have k : A ∪ T ∪ (B ∪ S) = T ∪ (A ∪ (B ∪ S)) := by ac_rfl
    simp only [innerAvg, givenA, Bool.cond_true, Bool.cond_false, k,
      obs M dc hG d.ty.symm (du d.ya (du d.yb s.y.symm)) (du d.ta (du d.tb s.t.symm)) h]
  unfold Reduced
  rw [e]
  exact ih

private lemma loseA (b : Bool) (d : Sep T Y A B) (s : Apart S T Y A B)
    (z : Apart Z T Y A B) (zs : Disjoint Z S)
    (h : ((bif b then D₁ else D₂) 0).HoldsSets G ![T,Y,A,B,S,Z])
    (ih : Reduced M b T Y A B S) : Reduced M b T Y (A ∪ Z) B S := by
  have hh : DSep G Y Z (givenA b T A ∪ (B ∪ S)) := by
    cases b <;> simpa [givenA, D₁, D₂, Crit.HoldsSets, Mut.graphSets, roleUnion,
      union_assoc, union_comm, union_left_comm] using h
  have e : innerAvg M b T Y (A ∪ Z) B S = innerAvg M b T Y A B S := by
    have k : givenA b T (A ∪ Z) ∪ (B ∪ S) = Z ∪ (givenA b T A ∪ (B ∪ S)) := by
      cases b <;> simp [givenA, union_comm, union_left_comm]
    rw [innerAvg, k, obs M dc hG z.y.symm
      (du (given_disj b d.ya d.ty.symm) (du d.yb s.y.symm))
      (du (given_disj b z.a z.t) (du z.b zs)) hh]
    rfl
  have hf : Free Z (innerAvg M b T Y A B S) :=
    av_free M z.b zs (pf M (by simp) z.y (du (given_disj b z.a z.t) (du z.b zs)))
  unfold Reduced
  rw [e, av_split M z.a.symm z.t, av_const M (du z.a z.t) hf]
  exact ih

private lemma loseB (b : Bool) (d : Sep T Y A B) (s : Apart S T Y A B)
    (z : Apart Z T Y A B) (zs : Disjoint Z S)
    (h : ((bif b then D₁ else D₂) 1).HoldsSets G ![T,Y,A,B,S,Z])
    (ih : Reduced M b T Y A B S) : Reduced M b T Y A (B ∪ Z) S := by
  have e : innerAvg M b T Y A (B ∪ Z) S = innerAvg M b T Y A B S := by
    apply peelB M dc hG z.y z.b zs (given_disj b z.a z.t)
      (given_disj b d.ya d.ty.symm) d.yb.symm s.y
      (given_disj b d.ab.symm d.tb.symm).symm (given_disj b s.a s.t).symm
    cases b <;> simpa [givenA, D₁, D₂, Crit.HoldsSets, Mut.graphSets, roleUnion,
      union_assoc, union_comm, union_left_comm] using h
  unfold Reduced
  rw [e]
  exact ih

private lemma loseS (b : Bool) (d : Sep T Y A B) (s : Apart S T Y A B)
    (z : Apart Z T Y A B) (zs : Disjoint Z S)
    (h : ((bif b then D₁ else D₂) 2).HoldsSets G ![T,Y,A,B,S,Z])
    (ih : Reduced M b T Y A B S) : Reduced M b T Y A B (S ∪ Z) := by
  have hh : DSep G B Z S ∧ DSep G Y Z (givenA b T A ∪ (B ∪ S)) := by
    cases b <;> simpa [givenA, D₁, D₂, Crit.HoldsSets, Mut.graphSets, roleUnion,
      union_assoc, union_comm, union_left_comm] using h
  have e : innerAvg M b T Y A B (S ∪ Z) = innerAvg M b T Y A B S := by
    have k : givenA b T A ∪ (B ∪ (S ∪ Z)) = Z ∪ (givenA b T A ∪ (B ∪ S)) := by ac_rfl
    unfold innerAvg av
    rw [k, obs M dc hG z.y.symm (du (given_disj b d.ya d.ty.symm) (du d.yb s.y.symm))
        (du (given_disj b z.a z.t) (du z.b zs)) hh.2,
      union_comm S Z, obs M dc hG z.b.symm s.b.symm zs hh.1]
  have hf : Free Z (innerAvg M b T Y A B S) :=
    av_free M z.b zs (pf M (by simp) z.y (du (given_disj b z.a z.t) (du z.b zs)))
  unfold Reduced
  rw [e]
  exact ⟨free_union ih.1 hf, ih.2⟩


private lemma cancellation {b : Bool} {R : Fin 5 → Finset (Fin n)}
    (hc : Cancels L D₁ D₂ (E₁.pruned DE₁) (E₂.pruned DE₂) n G b R)
    (d : Sep (R 0) (R 1) (R 2) (R 3)) (s : Apart (R 4) (R 0) (R 1) (R 2) (R 3)) :
    Reduced M b (R 0) (R 1) (R 2) (R 3) (R 4) := by
  induction hc with
  | done b R he h =>
    change R 4 = ∅ at he
    rw [he]
    constructor
    · intro x z e
      rw [show z = x from funext fun i => e i (notMem_empty _)]
    · let r : Fin 4 → Finset (Fin n) := fun i => R i.castSucc
      cases b
      · have k : simple M (R 0) (R 1) (R 2) (R 3) ∅ = p M (R 0) (R 1) ∅ :=
          pruned2 M dc hG r d h
        simpa [innerAvg, givenA, simple] using k
      · have k : simple M (R 0) (R 1) (R 2) (R 3) (R 0) = p M (R 0) (R 1) ∅ :=
          pruned1 M dc hG r d h
        simpa [innerAvg, givenA, simple, union_comm, union_left_comm, union_assoc] using k
  | treatment R h _ ih =>
    apply loseT M dc hG d s _ (ih d s)
    simpa [L, Crit.HoldsSets, Mut.graphSets, roleUnion] using h
  | step b R i v hv hd _ ih =>
    rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl | rfl | rfl
    · have sub : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
      have d' : Sep (R 0) (R 1) (R 2 \ {v}) (R 3) :=
        ⟨d.ty, disjoint_of_subset_right sdiff_subset d.ta, d.tb,
          disjoint_of_subset_right sdiff_subset d.ya, d.yb, disjoint_of_subset_left sdiff_subset d.ab⟩
      have s' : Apart (R 4) (R 0) (R 1) (R 2 \ {v}) (R 3) :=
        ⟨s.t, s.y, disjoint_of_subset_right sdiff_subset s.a, s.b⟩
      have z : Apart {v} (R 0) (R 1) (R 2 \ {v}) (R 3) :=
        ⟨disjoint_of_subset_left sub d.ta.symm, disjoint_of_subset_left sub d.ya.symm,
          disjoint_sdiff, disjoint_of_subset_left sub d.ab⟩
      have e : isolateRole R 0 v = ![R 0,R 1,R 2 \ {v},R 3,R 4,{v}] := by
        funext j
        rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) j with
          rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [e] at hd
      simpa only [sdiff_union_of_subset sub] using
        loseA M dc hG b d' s' z (disjoint_of_subset_left sub s.a.symm) hd (ih d' s')
    · have sub : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
      have d' : Sep (R 0) (R 1) (R 2) (R 3 \ {v}) :=
        ⟨d.ty, d.ta, disjoint_of_subset_right sdiff_subset d.tb, d.ya,
          disjoint_of_subset_right sdiff_subset d.yb, disjoint_of_subset_right sdiff_subset d.ab⟩
      have s' : Apart (R 4) (R 0) (R 1) (R 2) (R 3 \ {v}) :=
        ⟨s.t, s.y, s.a, disjoint_of_subset_right sdiff_subset s.b⟩
      have z : Apart {v} (R 0) (R 1) (R 2) (R 3 \ {v}) :=
        ⟨disjoint_of_subset_left sub d.tb.symm, disjoint_of_subset_left sub d.yb.symm,
          disjoint_of_subset_left sub d.ab.symm, disjoint_sdiff⟩
      have e : isolateRole R 1 v = ![R 0,R 1,R 2,R 3 \ {v},R 4,{v}] := by
        funext j
        rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) j with
          rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [e] at hd
      simpa only [sdiff_union_of_subset sub] using
        loseB M dc hG b d' s' z (disjoint_of_subset_left sub s.b.symm) hd (ih d' s')
    · have sub : {v} ⊆ R 4 := singleton_subset_iff.mpr hv
      have s' : Apart (R 4 \ {v}) (R 0) (R 1) (R 2) (R 3) :=
        ⟨disjoint_of_subset_left sdiff_subset s.t, disjoint_of_subset_left sdiff_subset s.y,
          disjoint_of_subset_left sdiff_subset s.a, disjoint_of_subset_left sdiff_subset s.b⟩
      have z : Apart {v} (R 0) (R 1) (R 2) (R 3) :=
        ⟨disjoint_of_subset_left sub s.t, disjoint_of_subset_left sub s.y,
          disjoint_of_subset_left sub s.a, disjoint_of_subset_left sub s.b⟩
      have e : isolateRole R 2 v = ![R 0,R 1,R 2,R 3,R 4 \ {v},{v}] := by
        funext j
        rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) j with
          rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
      rw [e] at hd
      simpa only [sdiff_union_of_subset sub] using
        loseS M dc hG b d s' z disjoint_sdiff hd (ih d s')


omit dc hG in
private lemma splitShared (h : Disjoint S B) (f : (∀ i, V i) → ℝ) :
    av M (B ∪ S) ∅ f = av M S ∅ (av M B S f) := by
  rw [union_comm B S, av_split M h (by simp), union_empty]

/-- Split the joint B weight into P(S) P(B|S). Rule 1 takes the
treatment factor outside the inner sum. The resulting inner average
is free of S, so the remaining treatment weight cancels. -/
private lemma cancelRatio (d : Sep T Y A B) (s : Apart S T Y A B)
    (h : DSep G T B (A ∪ S)) (r : Reduced M true T Y A B S) :
    mix M T Y A (B ∪ S) = p M T Y ∅ := by
  have d' : Sep T Y A (B ∪ S) :=
    ⟨d.ty, d.ta, du d.tb s.t.symm, d.ya, du d.yb s.y.symm, du d.ab s.a.symm⟩
  have hw : p M ∅ T (A ∪ (B ∪ S)) = p M ∅ T (A ∪ S) := by
    rw [union_left_comm, obs M dc hG d.tb (du d.ta s.t.symm) (du d.ab.symm s.b.symm) h]
  have f := pf M (X := ∅) (by simp) d.tb.symm (du d.ab.symm s.b.symm)
  have et : q M T A (B ∪ S) = av M S ∅ (p M ∅ T (A ∪ S)) := by
    rw [q, hw, splitShared M s.b, av_const M s.b.symm f]
  have ej : q M (T ∪ Y) A (B ∪ S) =
      q M T A (B ∪ S) * innerAvg M true T Y A B S := by
    have e : T ∪ (A ∪ (B ∪ S)) = givenA true T A ∪ (B ∪ S) := by
      change _ = A ∪ T ∪ (B ∪ S)
      ac_rfl
    rw [et, q, ← chain, hw, e, splitShared M s.b, av_mul M f]
    change av M S ∅ (p M ∅ T (A ∪ S) * innerAvg M true T Y A B S) = _
    rw [mul_comm, av_mul M r.1, mul_comm]
  have hp : ∀ x, 0 < q M T A (B ∪ S) x := av_pos M _ _ (p_pos M _ _ _)
  rw [mix, ratio, denom M d', ej, divide hp]
  exact r.2

private lemma viaTwoSound (R : Fin 4 → Finset (Fin n)) (d : Sep (R 0) (R 1) (R 2) (R 3))
    (h : GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1) n G R) :
    mix M (R 0) (R 1) (R 2) (R 3) = p M (R 0) (R 1) ∅ := by
  obtain ⟨S, hs, Z, hz, hw, _⟩ := h
  change S ⊆ R 2 at hs
  change Z ⊆ R 3 at hz
  let r := ![R 0, R 1, R 2 \ S, R 3 \ Z, S, Z]
  have d' : Sep (R 0) (R 1) (R 2 \ S) (R 3 \ Z) :=
    ⟨d.ty, disjoint_of_subset_right sdiff_subset d.ta,
      disjoint_of_subset_right sdiff_subset d.tb, disjoint_of_subset_right sdiff_subset d.ya,
      disjoint_of_subset_right sdiff_subset d.yb, Disjoint.mono sdiff_subset sdiff_subset d.ab⟩
  have s : Apart S (R 0) (R 1) (R 2 \ S) (R 3 \ Z) :=
    ⟨disjoint_of_subset_left hs d.ta.symm, disjoint_of_subset_left hs d.ya.symm,
      disjoint_sdiff, Disjoint.mono hs sdiff_subset d.ab⟩
  have z : Apart Z (R 0) (R 1) (R 2 \ S) (R 3 \ Z) :=
    ⟨disjoint_of_subset_left hz d.tb.symm, disjoint_of_subset_left hz d.yb.symm,
      Disjoint.mono hz sdiff_subset d.ab.symm, disjoint_sdiff⟩
  have e : isolateSet (isolateSet R 0 S) (1 : Fin 2).castSucc Z = r := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by decide) i with
      rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [e] at hw
  have v := viaSplit M dc hG r d' s z (Disjoint.mono hs hz d.ab) hw
  change mix M (R 0) (R 1) (R 2 \ S ∪ S) (R 3 \ Z ∪ Z) = p M (R 0) (R 1) ∅ at v
  rwa [sdiff_union_of_subset hs, sdiff_union_of_subset hz] at v

private lemma core (R : Fin 4 → Finset (Fin n)) (d : Sep (R 0) (R 1) (R 2) (R 3))
    (h : (C.sets.or (GraphCond.or (GraphCond.cancel 1 W L D₁ D₂
      (E₁.pruned DE₁) (E₂.pruned DE₂))
      (GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1)))) n G R) :
    mix M (R 0) (R 1) (R 2) (R 3) = p M (R 0) (R 1) ∅ := by
  rcases h with hc | h
  · exact baseC M dc hG R d hc
  rcases h with ⟨S, sub, hw, hc⟩ | hv
  case inr => exact viaTwoSound M dc hG R d hv
  change S ⊆ R 3 at sub
  have d' : Sep (R 0) (R 1) (R 2) (R 3 \ S) :=
    ⟨d.ty, d.ta, disjoint_of_subset_right sdiff_subset d.tb, d.ya,
      disjoint_of_subset_right sdiff_subset d.yb, disjoint_of_subset_right sdiff_subset d.ab⟩
  have s : Apart S (R 0) (R 1) (R 2) (R 3 \ S) :=
    ⟨disjoint_of_subset_left sub d.tb.symm, disjoint_of_subset_left sub d.yb.symm,
      disjoint_of_subset_left sub d.ab.symm, disjoint_sdiff⟩
  have k : DSep G (R 0) (R 3 \ S) (R 2 ∪ S) := by
    simp only [W, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
    exact hw
  simpa only [sdiff_union_of_subset sub] using
    cancelRatio M dc hG d' s k (cancellation M dc hG hc d' s)

private lemma sound (R : Fin 4 → Finset (Fin n)) (d : Sep (R 0) (R 1) (R 2) (R 3))
    (h : H n G R) :
    mix M (R 0) (R 1) (R 2) (R 3) = p M (R 0) (R 1) ∅ := by
  unfold H at h
  refine prune4 (fun T Y A B => mix M T Y A B = p M T Y ∅)
    (core M dc hG) ?_ ?_ h d
  · intro T Y A B Z d z k ih
    refine (removeA M dc hG d z ?_).trans ih
    simpa [D, Crit.HoldsSets, Mut.graphSets, roleUnion] using k
  · intro T Y A B Z d z k ih
    refine (removeB M dc hG d z ?_).trans ih
    simpa [D, Crit.HoldsSets, Mut.graphSets, roleUnion] using k

end

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr h card M x
  have d : Sep (R 0) (R 1) (R 2) (R 3) :=
    ⟨hr.disjoint 0 1 (by decide), hr.disjoint 0 2 (by decide),
     hr.disjoint 0 3 (by decide), hr.disjoint 1 2 (by decide),
     hr.disjoint 1 3 (by decide), hr.disjoint 2 3 (by decide)⟩
  rw [eval_shape M R d.yb, sound M (dc n card) hG R d h, hr.treatment, hr.outcome,
    M.effect_eq_cond hG]
  rfl


end IdTheory.Discovered.Shape28

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape28.F IdTheory.Discovered.Shape28.H :=
  IdTheory.Discovered.Shape28.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape28.F IdTheory.Discovered.Shape28.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape28.sufficient

#print axioms IdTheory.Discovered.Shape28.sufficient
