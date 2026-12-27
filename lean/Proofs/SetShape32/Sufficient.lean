import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetCancel
import IdTheory.SetVia

namespace IdTheory.Discovered.Shape32

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: ((((({T} ⊥ {A} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G))) ∧ (({A} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T, A} in G) ∨ (({T} ⊥ {B} | {A} in G) ∧ ({A} ⊥ {Y} | {T, B} in G)))) ∨ (({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {Y} | {T} in G[bar T,A]))). -/
def C : Crit 4 := (.or (.and (.or (.and (.dsep ⟨[0], []⟩ [0] [2] []) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0]))) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.or (.dsep ⟨[], []⟩ [3] [1] [0, 2]) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [2] [1] [0, 3]))))) (.and (.dsep ⟨[2], []⟩ [2] [3] []) (.and (.dsep ⟨[], [2]⟩ [2] [0, 1] [3]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2]) (.dsep ⟨[0, 2], []⟩ [2] [1] [0])))))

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

/-- The criterion that remains with the treatment: ((({Y} ⊥ {A, B} | {T} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({Y} ⊥ {T} | {A} in G[under T])) ∨ (({Y} ⊥ {A} | {T, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T])) ∨ (({A} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {A, B} in G[under T]))). -/
def C_E1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [2, 3] [0]) (.dsep ⟨[], [0]⟩ [1] [0] [])) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [1] [0] [2]))) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3]))) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [2, 3])))))))

/-- Its removals: (({T, B} ⊥ {C} | {A} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T, A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_E1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 3] [4] [2]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a, b} P(a) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_E1_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_E1_1 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D_E1_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: P(y | a, b, do(t)) averaged: ({T} ⊥ {Y} | {A, B} in G[under T]). -/
def W_E1_2 : Crit 4 := (.dsep ⟨[], [0]⟩ [0] [1] [2, 3])

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def C_E1_2 : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3)))

/-- Its removals: ((({C} ⊥ {B} | {A} in G[bar T]) ∧ (¬(T ∈ An(A) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])); ((({C} ⊥ {A} | {B} in G[bar T]) ∧ (¬(T ∈ An(B) in G) ∧ ¬(T ∈ An(C) in G))) ∨ ({C} ⊥ {Y} | {A, B} in G[bar T])). -/
def D_E1_2 : Fin 2 → Crit 5 := ![(.or (.and (.dsep ⟨[0], []⟩ [4] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3])), (.or (.and (.dsep ⟨[0], []⟩ [4] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.not (.anc ⟨[], []⟩ 0 4)))) (.dsep ⟨[0], []⟩ [4] [1] [2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H_E1 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_E1.sets
    (GraphCond.or (GraphCond.viaWhole W_E1_1 ![[0], [1], [2], [3]] (C_E1_1.pruned D_E1_1))
    (GraphCond.viaWhole W_E1_2 ![[0], [1], [2], [3]] (C_E1_2.pruned D_E1_2)))) D_E1

/-- The criterion that remains without the treatment: (¬(T ∈ An(Y) in G) ∧ ¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G)). -/
def E₂ : Crit 4 := (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 2 2)) (.not (.anc ⟨[], []⟩ 3 3))))

/-- Its removals: (({Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); (({Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def DE₂ : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the effect: (({B} ⊥ {A, C} | {D} in G[bar A]) ∧ ¬(A ∈ An(D) in G) ∧ ({A} ⊥ {T, Y} | {B, C, D} in G[under A]) ∧ ({T} ⊥ {Y} | {A, C, D} in G[bar A; under T]) ∧ (({Y} ⊥ {A, C, D} | {T} in G[bar A,T]) ∨ ((¬(T ∈ An(D) in G) ∧ ({T} ⊥ {D} | {A, C} in G[bar A])) ∧ ({Y} ⊥ {A, C} | {T, D} in G[bar A,T])) ∨ (¬(A ∈ An(C) in G[bar T]) ∧ ¬(T ∈ An(C) in G) ∧ ({Y} ⊥ {A, D} | {T, C} in G[bar A,T])) ∨ (¬(A ∈ An(C) in G[bar T]) ∧ ¬(T ∈ An(C) in G) ∧ (¬(T ∈ An(D) in G) ∧ ({T} ⊥ {D} | {A, C} in G[bar A])) ∧ ({D} ⊥ {C} | {T} in G[bar T]) ∧ ({Y} ⊥ {A} | {T, C, D} in G[bar A,T])))). -/
def W_1 : Crit 6 := (.and (.dsep ⟨[2], []⟩ [3] [2, 4] [5]) (.and (.not (.anc ⟨[], []⟩ 2 5)) (.and (.dsep ⟨[], [2]⟩ [2] [0, 1] [3, 4, 5]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2, 4, 5]) (.or (.dsep ⟨[2, 0], []⟩ [1] [2, 4, 5] [0]) (.or (.and (.and (.not (.anc ⟨[], []⟩ 0 5)) (.dsep ⟨[2], []⟩ [0] [5] [2, 4])) (.dsep ⟨[2, 0], []⟩ [1] [2, 4] [0, 5])) (.or (.and (.not (.anc ⟨[0], []⟩ 2 4)) (.and (.not (.anc ⟨[], []⟩ 0 4)) (.dsep ⟨[2, 0], []⟩ [1] [2, 5] [0, 4]))) (.and (.not (.anc ⟨[0], []⟩ 2 4)) (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.and (.not (.anc ⟨[], []⟩ 0 5)) (.dsep ⟨[2], []⟩ [0] [5] [2, 4])) (.and (.dsep ⟨[0], []⟩ [5] [4] [0]) (.dsep ⟨[2, 0], []⟩ [1] [2] [0, 4, 5]))))))))))))

/-- Its criterion: true. -/
def C_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.cancel 1 W L D₁ D₂
    H_E1 (E₂.pruned DE₂))
    (GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1)))) D

noncomputable section
set_option maxHeartbeats 400000

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

abbrev Fn (V : ι → Type) := (∀ j, V j) → ℝ

def total (A : Finset ι) (f : Fn V) : Fn V := fun x => ∑ z ∈ off A x, f z

def Free (A : Finset ι) (f : Fn V) : Prop :=
  ∀ x, ∀ z ∈ off A x, f z = f x

variable {A B S U Z X Y T J K : Finset ι} {f g : Fn V}

theorem sameOff {x z : ∀ j, V j} (hz : z ∈ off A x) (h : Disjoint A B) :
    ∀ i ∈ B, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (fun ha => disjoint_left.mp h ha hi)

theorem free_cond (p : Fn V) (h : Disjoint A (B ∪ S)) :
    Free A (cond p B S) :=
  fun _ _ hz => cond_congr p B S (sameOff hz h)

theorem Free.mul (hf : Free A f) (hg : Free A g) : Free A (f * g) :=
  fun x z hz => congrArg₂ (· * ·) (hf x z hz) (hg x z hz)

theorem Free.div (hf : Free A f) (hg : Free A g) : Free A (f / g) :=
  fun x z hz => congrArg₂ (· / ·) (hf x z hz) (hg x z hz)

theorem total_empty (f : Fn V) : total ∅ f = f := by
  funext x
  simp [total, off_empty]

theorem total_union (h : Disjoint A B) (f : Fn V) :
    total (A ∪ B) f = total A (total B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [total_empty]
  | @insert i B hi ih =>
    rw [disjoint_insert_right] at h
    have e (D : Finset ι) (hd : i ∉ D) :
        total (insert i D) f =
        total D (fun z => ∑ u : V i, f (Function.update z i u)) :=
      funext fun x => sum_off_insert hd x f
    rw [union_insert, e _ (by simp [h.1, hi]), e _ hi, ih h.2]

theorem total_comm (h : Disjoint A B) (f : Fn V) :
    total A (total B f) = total B (total A f) := by
  rw [← total_union h, union_comm, total_union h.symm]

theorem Free.totalOf (hf : Free A f) (h : Disjoint A B) : Free A (total B f) := by
  induction B using Finset.induction_on generalizing f with
  | empty => simpa [total_empty] using hf
  | @insert i B hi ih =>
    rw [disjoint_insert_right] at h
    have e : total (insert i B) f =
        total B (fun z => ∑ u : V i, f (Function.update z i u)) :=
      funext fun x => sum_off_insert hi x f
    rw [e]
    apply ih _ h.2
    intro x z hz
    refine sum_congr rfl fun u _ => hf _ _ ?_
    rw [off, mem_filter]
    refine ⟨mem_univ _, fun j hj => ?_⟩
    by_cases e : j = i
    · subst j; simp
    · rw [Function.update_of_ne e, Function.update_of_ne e]
      exact (mem_filter.mp hz).2 _ hj

theorem total_mul (h : Free A f) (g : Fn V) :
    total A (f * g) = f * total A g := by
  funext x
  simp only [total, Pi.mul_apply, mul_sum]
  exact sum_congr rfl fun z hz => congrArg (· * g z) (h x z hz)

theorem total_marg (p : Fn V) (h : Disjoint A B) :
    total A (marg p (A ∪ B)) = marg p B := by
  induction A using Finset.induction_on with
  | empty => simp [total_empty]
  | @insert i A hi ih =>
    rw [disjoint_insert_left] at h
    have e := sum_marg_insert p (show i ∉ A ∪ B by simp [hi, h.1])
    funext x
    rw [insert_union, total, sum_off_insert hi]
    simp only [e]
    exact congrFun (ih h.2) x

theorem total_cond (p : Fn V) (h : Disjoint A (B ∪ S)) :
    total A (cond p (A ∪ B) S) = cond p B S := by
  funext x
  have eq (z : ∀ j, V j) (hz : z ∈ off A x) :
      marg p S z = marg p S x :=
    marg_congr p S (sameOff hz (disjoint_union_right.mp h).2)
  unfold cond
  rw [union_assoc, ← congrFun (total_marg p h) x]
  simp only [total, sum_div]
  exact sum_congr rfl fun z hz => by rw [eq z hz]

theorem chain (p : Fn V) (U Y S : Finset ι) (x : ∀ j, V j)
    (hp : 0 < marg p (U ∪ S) x) :
    cond p (U ∪ Y) S x = cond p U S x * cond p Y (U ∪ S) x := by
  unfold cond
  rw [div_mul_div_comm, mul_comm (marg p S x), mul_div_mul_left _ _ hp.ne',
    union_comm U Y, union_assoc]

variable (M : Model G V)

def P (A S : Finset ι) : Fn V := cond M.joint A S

def av (A S : Finset ι) (f : Fn V) := total A (P M A S * f)

theorem obs_pos (A : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint A x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

theorem Ppos (A S : Finset ι) (x : ∀ j, V j) : 0 < P M A S x :=
  div_pos (obs_pos M _ _) (obs_pos M _ _)

theorem Pfree (h : Disjoint A (B ∪ S)) : Free A (P M B S) :=
  free_cond M.joint h

theorem Pchain (A B S : Finset ι) :
    P M (A ∪ B) S = P M A S * P M B (A ∪ S) :=
  funext fun z => chain _ _ _ _ z (obs_pos M _ _)

theorem av_total (h : Disjoint A (B ∪ S)) :
    av M A S (P M B (A ∪ S)) = P M B S := by
  rw [av, ← Pchain]
  exact total_cond _ h

theorem av_mul (h : Free A f) (S : Finset ι) (g : Fn V) :
    av M A S (f * g) = f * av M A S g := by
  unfold av
  rw [mul_left_comm, total_mul h]

theorem av_div (h : Free A g) (S : Finset ι) (f : Fn V) :
    av M A S (f / g) = av M A S f / g := by
  funext x
  simp only [av, total, Pi.mul_apply, Pi.div_apply, sum_div]
  exact sum_congr rfl fun z hz => by rw [h x z hz, mul_div_assoc]

theorem av_const (h : Disjoint A S) (hf : Free A f) : av M A S f = f := by
  have e : total A (P M A S) = 1 := by
    have ht := total_cond M.joint (A := A) (B := ∅) (S := S) (by simpa using h)
    rw [union_empty] at ht
    funext x
    rw [P, ht, cond, empty_union, div_self (obs_pos M _ _).ne']
    rfl
  rw [av, mul_comm, total_mul hf, e, mul_one]

theorem av_empty (S : Finset ι) (f : Fn V) : av M ∅ S f = f := by
  apply av_const M (disjoint_empty_left _)
  intro x z hz
  rw [off_empty, mem_singleton] at hz
  rw [hz]

theorem av_pos (A S : Finset ι) (hf : ∀ z, 0 < f z) (x : ∀ j, V j) :
    0 < av M A S f x :=
  sum_pos (fun z _ => mul_pos (Ppos M _ _ z) (hf z)) ⟨x, by simp [off]⟩

theorem av_free (h : Disjoint A (B ∪ S)) (hf : Free A f) : Free A (av M B S f) :=
  ((Pfree M h).mul hf).totalOf (disjoint_union_right.mp h).1

theorem av_split (h : Disjoint B (A ∪ S)) (f : Fn V) :
    av M (A ∪ B) S f = av M A S (av M B (A ∪ S) f) := by
  unfold av
  rw [total_union (disjoint_union_right.mp h).1.symm, Pchain, mul_assoc, total_mul (Pfree M h)]

theorem av_comm (h : Disjoint A (B ∪ S)) (k : Disjoint B (A ∪ Z)) (f : Fn V) :
    av M A Z (av M B S f) = av M B S (av M A Z f) := by
  unfold av
  rw [← total_mul (Pfree M k), total_comm (disjoint_union_right.mp h).1,
    mul_left_comm, total_mul (Pfree M h)]

theorem av_comm0 (h : Disjoint A B) (f : Fn V) :
    av M A ∅ (av M B ∅ f) = av M B ∅ (av M A ∅ f) :=
  av_comm M (by simpa using h) (by simpa using h.symm) f

theorem av_split0 (h : Disjoint A B) (f : Fn V) :
    av M (A ∪ B) ∅ f = av M A ∅ (av M B A f) := by
  rw [av_split M (by simpa using h.symm), union_empty]


omit [Fintype ι] in
theorem dj (h : Disjoint A B) (k : Disjoint A S) : Disjoint A (B ∪ S) :=
  disjoint_union_right.mpr ⟨h,k⟩

omit [Fintype ι] in
theorem jd (h : Disjoint A S) (k : Disjoint B S) : Disjoint (A ∪ B) S :=
  disjoint_union_left.mpr ⟨h,k⟩

omit [Fintype ι] in
theorem de (h : Disjoint A B) : Disjoint A (B ∪ ∅) := by simpa using h

theorem av_change (h : P M A S = P M A Z) (f : Fn V) :
    av M A S f = av M A Z f := by rw [av, av, h]

theorem av_marg (h : Disjoint A B) (hf : Free A f) :
    av M A ∅ (av M B A f) = av M B ∅ f := by
  rw [← av_split0 M h, union_comm, av_split0 M h.symm, av_const M h hf]

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] in
theorem div_cancel (f g : Fn V) (h : ∀ x, 0 < f x) : f * g / f = g := by
  funext x
  exact mul_div_cancel_left₀ _ (h x).ne'

def act (X Y S : Finset ι) : Fn V := fun x => cond (M.doJoint X x) Y S x

theorem act_free (h : Disjoint A X) (k : Disjoint A (Y ∪ S)) :
    Free A (act M X Y S) := by
  intro x z hz
  unfold act
  rw [M.doJoint_congr _ (sameOff hz h)]
  exact cond_congr _ _ _ (sameOff hz k)

theorem total_act (h : Disjoint A X) (k : Disjoint A (Y ∪ S)) :
    total A (act M X (A ∪ Y) S) = act M X Y S := by
  funext x
  refine Eq.trans ?_ (congrFun (total_cond (M.doJoint X x) k) x)
  refine sum_congr rfl fun z hz => ?_
  rw [act, M.doJoint_congr _ (sameOff hz h)]

section Causal
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem obs (hs : DSep G Y X S) (hyx : Disjoint Y X)
    (hy : Disjoint Y S) (hx : Disjoint X S) :
    P M Y (X ∪ S) = P M Y S := by
  funext x
  have e := dc.rule1 G hG M ∅ Y X S x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyx hy hx (by simpa using hs)
  simpa only [Model.doJoint_empty] using! e

theorem indep (hs : DSep G Y X ∅) (h : Disjoint Y X) :
    P M Y X = P M Y ∅ := by
  simpa only [union_empty] using obs M dc hG hs h (by simp) (by simp)

theorem exchange (hs : DSep (under G X) Y X S) (hyx : Disjoint Y X)
    (hy : Disjoint Y S) (hx : Disjoint X S) :
    P M Y (X ∪ S) = act M X Y S := by
  funext x
  have e := dc.rule2 G hG M ∅ Y X S x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyx hy hx (by simpa using hs)
  simpa only [Model.doJoint_empty, empty_union] using! e

theorem drop_act (hs : DSep (bar G X) Y X ∅) (h : Disjoint Y X) :
    act M X Y ∅ = P M Y ∅ := by
  funext x
  have e := dc.rule3 G hG M ∅ Y X ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) h (by simp) (by simp) (by simpa using hs)
  simpa only [Model.doJoint_empty, empty_union] using! e

theorem adjust (h : Disjoint X A) (hy : Disjoint Y X) (ha : Disjoint Y A)
    (h1 : DSep (bar G X) A X ∅) (h2 : DSep (under G X) Y X A) :
    av M A ∅ (P M Y (X ∪ A)) = act M X Y ∅ := by
  rw [exchange M dc hG h2 hy ha h, av, ← drop_act M dc hG h1 h.symm]
  have eq : act M X A ∅ * act M X Y A = act M X (A ∪ Y) ∅ := by
    funext x
    simpa only [union_empty] using!
      (chain (M.doJoint X x) A Y ∅ x (M.marg_doJoint_pos _ _ _)).symm
  rw [eq, total_act M h.symm (de ha.symm)]

theorem remove_act (hta : Disjoint T A) (hyt : Disjoint Y T) (hya : Disjoint Y A)
    (h3 : DSep (under (bar G A) T) T Y A)
    (h4 : DSep (bar G (T ∪ A)) A Y T) :
    act M A Y T = act M T Y ∅ := by
  have cut : bar (bar G T) A = bar G (T ∪ A) := by
    funext i
    by_cases hi : i ∈ A <;> simp [bar, hi]
  funext x
  have e2 := dc.rule2 G hG M A Y T ∅ x x (fun _ _ => rfl)
    hya.symm hta.symm (by simp) hyt (by simp) (by simp) (by simpa using h3.symm)
  have e3 := dc.rule3 G hG M T Y A ∅ x x (fun _ _ => rfl)
    hyt.symm hta (by simp) hya (by simp) (by simp) (by simpa [cut] using h4.symm)
  rw [union_empty, union_comm] at e2
  exact e2.trans e3

-- Either the response does not depend on the extra variables,
-- or their weights are the correct conditional weights.
theorem collapse (h : Disjoint X (Y ∪ (Z ∪ S))) (hy : Disjoint Y (Z ∪ S))
    (hz : Disjoint Z S) (ci : DSep G Y X (Z ∪ S) ∨ DSep G X Z S) :
    av M X S (P M Y (X ∪ (Z ∪ S))) = P M Y (Z ∪ S) := by
  obtain ⟨hxy,hx⟩ := disjoint_union_right.mp h
  obtain ⟨hxz,hxs⟩ := disjoint_union_right.mp hx
  rcases ci with ci | ci
  · rw [obs M dc hG ci hxy.symm hy hx, av_const M hxs (Pfree M h)]
  · rw [← av_change M (obs M dc hG ci hxz hxs hz), av_total M h]

end Causal


def q (U A B : Finset ι) := av M B ∅ (P M U (A ∪ B))

def ratio (T Y A B : Finset ι) := q M (T ∪ Y) A B / q M T A B

def shape (T Y A B : Finset ι) := av M A ∅ (ratio M T Y A B)

def simple (T Y A B : Finset ι) := av M A ∅ (av M B ∅ (P M Y (T ∪ (A ∪ B))))

def inner (T Y A B S : Finset ι) := av M B S (P M Y (T ∪ (A ∪ (B ∪ S))))

theorem q_pos (U A B : Finset ι) (x : ∀ j, V j) : 0 < q M U A B x :=
  av_pos M _ _ (Ppos M _ _) x

theorem total_q (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B) :
    total Y (q M (T ∪ Y) A B) = q M T A B := by
  unfold q av
  rw [total_comm hyb, total_mul (Pfree M (de hyb)), union_comm T Y]
  exact congrArg (fun g => total B (P M B ∅ * g)) (total_cond _ (dj hyt (dj hya hyb)))

theorem eval_shape {n : ℕ} {R : Fin 4 → Finset (Fin n)}
    {t y : Fin n} (hr : Binding R t y)
    {G' : Graph (Fin n)} {V' : Fin n → Type} [∀ i, Fintype (V' i)] [∀ i, DecidableEq (V' i)]
    (N : Model G' V') (x : ∀ j, V' j) :
    (F.bindSets R).eval N.joint x = shape N (R 0) (R 1) (R 2) (R 3) x := by
  have h := hr.disjoint 1 3 (by decide)
  have den := total_q N (hr.disjoint 1 0 (by decide)) (hr.disjoint 1 2 (by decide)) h
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    SetFormula.eval_sum, SetFormula.eval_mul, SetFormula.eval_prob, SetFormula.eval_div]
  let f := P N (R 3) ∅ * (P N (R 0) (R 2 ∪ R 3) * P N (R 1) (R 0 ∪ (R 2 ∪ R 3)))
  change av N (R 2) ∅ (total (R 3) f / total (R 1 ∪ R 3) f) x = _
  rw [total_union h, shape, ratio, ← den]
  unfold f
  rw [← Pchain]
  rfl

theorem Free.union (h : Free A f) (k : Free B f) : Free (A ∪ B) f := by
  intro x z hz
  let w : ∀ i, V i := fun i => if i ∈ A then z i else x i
  refine (k w z ?_).trans (h x w ?_)
  · refine mem_filter.mpr ⟨mem_univ _, fun i hi => ?_⟩
    by_cases ha : i ∈ A
    · simp [w, ha]
    · simp only [w, ite_eq_right ha]
      exact (mem_filter.mp hz).2 i (by simp [ha, hi])
  · exact mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_right hi⟩

theorem free_empty (f : Fn V) : Free ∅ f := by
  intro x z hz
  rw [off_empty, mem_singleton] at hz
  rw [hz]

theorem inner_free (ht : Disjoint X T) (hy : Disjoint X Y) (ha : Disjoint X A)
    (hb : Disjoint X B) (hs : Disjoint X S) :
    Free X (inner M T Y A B S) :=
  av_free M (dj hb hs) (Pfree M (dj hy (dj ht (dj ha (dj hb hs)))))

section Algebra
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- The shared part S carries all dependence of the treatment weight on B ∪ S.
theorem cancel_ratio (hta : Disjoint T A) (htb : Disjoint T B) (hts : Disjoint T S)
    (hab : Disjoint A B) (hbs : Disjoint B S)
    (hw : DSep G T B (A ∪ S)) (hf : Free S (inner M T Y A B S)) :
    ratio M T Y A (B ∪ S) = inner M T Y A B S := by
  have et : P M T (A ∪ (B ∪ S)) = P M T (A ∪ S) := by
    rw [union_left_comm]
    exact obs M dc hG hw htb (dj hta hts) (dj hab.symm hbs)
  have ft := Pfree M (dj htb.symm (dj hab.symm hbs))
  have split (f : Fn V) : av M (B ∪ S) ∅ f = av M S ∅ (av M B S f) := by
    rw [union_comm, av_split0 M hbs.symm]
  have den : q M T A (B ∪ S) = av M S ∅ (P M T (A ∪ S)) := by
    rw [q, split, et, av_const M hbs ft]
  rw [ratio, den, q, split, Pchain, et, av_mul M ft]
  change av M S ∅ (P M T (A ∪ S) * inner M T Y A B S) / _ = _
  rw [mul_comm, av_mul M hf, mul_comm, div_cancel _ _ (av_pos M _ _ (Ppos M _ _))]

theorem cancel_all (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hw : DSep G T B A) :
    shape M T Y A B = simple M T Y A B := by
  have e := cancel_ratio M dc hG hta htb (disjoint_empty_right T) hab
    (disjoint_empty_right B) (by simpa using hw) (free_empty (inner M T Y A B ∅))
  simp only [union_empty, inner] at e
  rw [shape, e, simple]

theorem adjust_y (hyt : Disjoint Y T) (hta : Disjoint T A) (hya : Disjoint Y A)
    (h : (DSep (bar G T) T A ∅ ∧ DSep (under G T) T Y A) ∨
         (DSep (under G T) T Y ∅ ∧ DSep G A Y T)) :
    av M A ∅ (P M Y (T ∪ A)) = act M T Y ∅ := by
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact adjust M dc hG hta hyt hya h1.symm h2.symm
  · have ex := exchange M dc hG h1.symm hyt (by simp) (by simp)
    rw [union_empty] at ex
    rw [union_comm, obs M dc hG h2.symm hya hyt hta.symm,
      av_const M (by simp) (Pfree M (dj hya.symm hta.symm)), ex]

theorem q_indep (hab : Disjoint A B) (hub : Disjoint U B)
    (hs : DSep G A B ∅) :
    q M U A B = P M U A := by
  rw [q, ← av_change M (indep M dc hG hs.symm hab.symm), union_comm,
    av_total M (dj hub.symm hab.symm)]

theorem reduction (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h : DSep G A B ∅ ∨ DSep G B Y (T ∪ A) ∨ (DSep G T B A ∧ DSep G A Y (T ∪ B))) :
    shape M T Y A B = av M A ∅ (P M Y (T ∪ A)) := by
  rcases h with hs | hs | ⟨hs,hr⟩
  · rw [shape, ratio, q_indep M dc hG hab (jd htb hyb) hs, q_indep M dc hG hab htb hs,
      Pchain, div_cancel _ _ (Ppos M _ _)]
  · have ey : P M Y (T ∪ (A ∪ B)) = P M Y (T ∪ A) := by
      rw [← union_assoc, union_comm]
      exact obs M dc hG hs.symm hyb (dj hyt hya) (dj htb.symm hab.symm)
    have fy := Pfree M (dj hyb.symm (dj htb.symm hab.symm))
    rw [shape, ratio, q, Pchain, ey, mul_comm, av_mul M fy, mul_comm]
    exact congrArg (av M A ∅) (div_cancel (q M T A B) _ (q_pos M _ _ _))
  · have ey : P M Y (T ∪ (A ∪ B)) = P M Y (T ∪ B) := by
      rw [union_left_comm]
      exact obs M dc hG hr.symm hya (dj hyt hyb) (dj hta.symm hab)
    have fy := Pfree M (dj hya.symm (dj hta.symm hab))
    have eb := obs M dc hG hs.symm htb.symm hab.symm hta
    have e : P M Y (T ∪ A) = av M B A (P M Y (T ∪ B)) := by
      rw [← av_total M (dj hyb.symm (dj htb.symm hab.symm)),
        av_change M eb, union_left_comm B T, union_comm B A, ey]
    rw [cancel_all M dc hG hta htb hab hs, simple, ey, e, av_marg M hab fy,
      av_const M (by simp) (av_free M (de hab) fy)]

theorem second_case (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (h1 : DSep (bar G A) A B ∅) (h2 : DSep (under G A) A (T ∪ Y) B)
    (h3 : DSep (under (bar G A) T) T Y A) (h4 : DSep (bar G (T ∪ A)) A Y T) :
    shape M T Y A B = act M T Y ∅ := by
  have eq : q M (T ∪ Y) A B = act M A (T ∪ Y) ∅ :=
    adjust M dc hG hab (jd hta hya) (jd htb hyb) h1.symm h2.symm
  have den : q M T A B = act M A T ∅ := by
    rw [← total_q M hyt hya hyb, eq, union_comm T Y, total_act M hya (de hyt)]
  have er : ratio M T Y A B = act M A Y T := by
    rw [ratio, eq, den]
    funext x
    have hp : 0 < cond (M.doJoint A x) T ∅ x :=
      div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
    simp only [Pi.div_apply, act, chain (M.doJoint A x) T Y ∅ x (M.marg_doJoint_pos _ _ _),
      union_empty, mul_div_cancel_left₀ _ hp.ne']
  rw [shape, er, remove_act M dc hG hta hyt hya h3 h4,
    av_const M (by simp) (act_free M hta.symm (de hya.symm))]

end Algebra


section Removal
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem removeB (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G (T ∪ Y) X (A ∪ B) ∨ DSep G A X B) :
    shape M T Y A (B ∪ X) = shape M T Y A B := by
  have eq : q M (T ∪ Y) A (B ∪ X) = q M (T ∪ Y) A B := by
    rw [q, av_split0 M hxb.symm, union_comm B X, union_left_comm A X,
      collapse M dc hG (dj (dj hxt hxy) (dj hxa hxb)) (jd (dj hta htb) (dj hya hyb))
        hab (ci.imp_right DSep.symm)]
    rfl
  have den : q M T A (B ∪ X) = q M T A B := by
    rw [← total_q M hyt hya (dj hyb hxy.symm), eq, total_q M hyt hya hyb]
  rw [shape, ratio, eq, den]
  rfl

-- Decompose independence from a joint set, then use the chain rule
-- to change the order of the two conditional factors.
theorem weights (hta : Disjoint T A) (htb : Disjoint T B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G X (T ∪ B) A) :
    P M X (A ∪ B) = P M X A ∧ P M T (X ∪ (A ∪ B)) = P M T (A ∪ B) := by
  have e := obs M dc hG ci (dj hxt hxb) hxa (jd hta hab.symm)
  rw [union_assoc, union_comm B A] at e
  have ex : P M X (A ∪ B) = P M X A := by
    rw [← av_total M (dj hxt.symm (dj hta htb)), e,
        av_const M (dj hta htb) (Pfree M (dj hxt.symm hta))]
  refine ⟨ex, ?_⟩
  have eq := Pchain M X T (A ∪ B)
  rw [union_comm X T, Pchain, e, ex, mul_comm (P M T _)] at eq
  funext z
  exact mul_left_cancel₀ (Ppos M X A z).ne' (congrFun eq.symm z)

theorem removeA (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G (T ∪ Y) X (A ∪ B) ∨ DSep G X (T ∪ B) A) :
    shape M T Y (A ∪ X) B = shape M T Y A B := by
  have h1 := dj hxt hxy
  have h2 := dj hxa hxb
  have h3 := jd (dj hta htb) (dj hya hyb)
  have shift : A ∪ X ∪ B = X ∪ (A ∪ B) := by ac_rfl
  have den : q M T (A ∪ X) B = q M T A B := by
    rcases ci with ci | ci
    · rw [← total_q M hyt (dj hya hxy.symm) hyb, ← total_q M hyt hya hyb]
      unfold q
      rw [shift, obs M dc hG ci h1.symm h3 h2]
    · unfold q
      rw [shift, (weights M dc hG hta htb hab hxt hxa hxb ci).2]
  have num : av M X A (q M (T ∪ Y) (A ∪ X) B) = q M (T ∪ Y) A B := by
    unfold q
    rw [av_comm M (de hxb) (dj hxb.symm hab.symm), shift]
    rcases ci with ci | ci
    · rw [obs M dc hG ci h1.symm h3 h2, av_const M hxa (Pfree M (dj h1 h2))]
    · rw [← av_change M (weights M dc hG hta htb hab hxt hxa hxb ci).1,
        av_total M (dj h1 h2)]
  have hf : Free X (q M T A B) := av_free M (de hxb) (Pfree M (dj hxt h2))
  rw [shape, av_split0 M hxa.symm, ratio, den, av_div M hf, num]
  rfl

-- The two simpler formulas use the same removal lemma with T or ∅.
theorem simpleB (hyt : Disjoint Y T) (_hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G Y X (T ∪ (A ∪ B)) ∨ DSep G X (T ∪ A) B) :
    simple M T Y A (B ∪ X) = simple M T Y A B := by
  rw [← union_assoc T A B] at ci
  have eq := collapse M dc hG (dj hxy (dj (dj hxt hxa) hxb))
    (dj (dj hyt hya) hyb) (jd htb hab) ci
  rw [simple, av_split0 M hxb.symm,
    show T ∪ (A ∪ (B ∪ X)) = X ∪ (T ∪ A ∪ B) by ac_rfl, eq, union_assoc T A B]
  rfl

omit dc hG in
theorem simple_symm (hab : Disjoint A B) (T Y : Finset ι) :
    simple M T Y A B = simple M T Y B A := by
  rw [simple, av_comm0 M hab, union_comm A B, simple]

theorem simpleA (hyt : Disjoint Y T) (hta : Disjoint T A) (htb : Disjoint T B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : DSep G Y X (T ∪ (A ∪ B)) ∨ DSep G X (T ∪ B) A) :
    simple M T Y (A ∪ X) B = simple M T Y A B := by
  rw [simple_symm M (jd hab hxb), simple_symm M hab]
  rw [union_comm A B] at ci
  exact simpleB M dc hG hyt htb hta hyb hya hab.symm hxt hxy hxb hxa ci

theorem innerB (hyt : Disjoint Y T) (htb : Disjoint T B) (hts : Disjoint T S)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hys : Disjoint Y S)
    (hab : Disjoint A B) (has : Disjoint A S)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (hxs : Disjoint X S)
    (ci : DSep G Y X (A ∪ (B ∪ (S ∪ T))) ∨ DSep G X (A ∪ T) (B ∪ S)) :
    inner M T Y A (B ∪ X) S = inner M T Y A B S := by
  rw [show A ∪ (B ∪ (S ∪ T)) = A ∪ T ∪ (B ∪ S) by ac_rfl] at ci
  have eq := collapse M dc hG (dj hxy (dj (dj hxa hxt) (dj hxb hxs)))
    (dj (dj hya hyt) (dj hyb hys)) (jd (dj hab has) (dj htb hts)) ci
  rw [inner, av_split M (dj hxb hxs),
    show T ∪ (A ∪ (B ∪ X ∪ S)) = X ∪ (A ∪ T ∪ (B ∪ S)) by ac_rfl,
    eq, show A ∪ T ∪ (B ∪ S) = T ∪ (A ∪ (B ∪ S)) by ac_rfl]
  rfl

theorem innerA (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hys : Disjoint Y S) (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hxa : Disjoint X A) (hxb : Disjoint X B) (hxs : Disjoint X S)
    (ci : DSep G Y X (A ∪ (B ∪ (S ∪ T)))) :
    inner M T Y (A ∪ X) B S = inner M T Y A B S := by
  rw [show A ∪ (B ∪ (S ∪ T)) = T ∪ (A ∪ (B ∪ S)) by ac_rfl] at ci
  rw [inner, show T ∪ (A ∪ X ∪ (B ∪ S)) = X ∪ (T ∪ (A ∪ (B ∪ S))) by ac_rfl,
    obs M dc hG ci hxy.symm (dj hyt (dj hya (dj hyb hys))) (dj hxt (dj hxa (dj hxb hxs)))]
  rfl

theorem innerS (hyt : Disjoint Y T) (hya : Disjoint Y A) (hyb : Disjoint Y B)
    (hys : Disjoint Y S) (hbs : Disjoint B S) (hxt : Disjoint X T) (hxy : Disjoint X Y)
    (hxa : Disjoint X A) (hxb : Disjoint X B) (hxs : Disjoint X S)
    (ci : DSep G B X S ∧ DSep G Y X (A ∪ (B ∪ (S ∪ T)))) :
    inner M T Y A B (S ∪ X) = inner M T Y A B S := by
  rw [show A ∪ (B ∪ (S ∪ T)) = T ∪ (A ∪ (B ∪ S)) by ac_rfl] at ci
  rw [inner, show T ∪ (A ∪ (B ∪ (S ∪ X))) = X ∪ (T ∪ (A ∪ (B ∪ S))) by ac_rfl,
    obs M dc hG ci.2 hxy.symm (dj hyt (dj hya (dj hyb hys))) (dj hxt (dj hxa (dj hxb hxs))),
    union_comm S X, av_change M (obs M dc hG ci.1 hxb.symm hbs hxs)]
  rfl

end Removal

theorem parentClosure_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have step (R : Finset ι) : R ⊆ f R := by
    exact subset_union_left
  -- Every earlier step was strict if the current iterate is still growing.
  have growth (k : ℕ) : f (f^[k] S) ≠ f^[k] S → k ≤ (f^[k] S).card := by
    induction k with
    | zero => exact fun _ => Nat.zero_le _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have hne : f (f^[k] S) ≠ f^[k] S := fun e => h (congrArg f e)
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨step _, hne.symm⟩)
      exact Nat.lt_of_le_of_lt (ih hne) hlt
  by_contra h
  change f (f^[Fintype.card ι] S) ≠ f^[Fintype.card ι] S at h
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨step _, h.symm⟩)
  exact (not_lt_of_ge (card_le_univ _)) (lt_of_le_of_lt (growth _ h) hlt)

theorem parentClosure_mono {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G H : Graph ι} (hGH : G.Sub H) (S : Finset ι) (k : ℕ) :
    (addParents G)^[k] S ⊆ (addParents H)^[k] S := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hj ⊢
    rcases hj with hj | ⟨i, hi, hp⟩
    · exact Or.inl (ih hj)
    · exact Or.inr ⟨i, ih hi, hGH i hp⟩

theorem ancestors_union_shape13 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S R : Finset ι) :
    ancestors G (S ∪ R) = ancestors G S ∪ ancestors G R := by
  have step (U V : Finset ι) : addParents G (U ∪ V) =
      addParents G U ∪ addParents G V := by
    ext j
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    constructor
    · rintro ((hu | hv) | ⟨i, (hi | hi), hp⟩)
      · exact Or.inl (Or.inl hu)
      · exact Or.inr (Or.inl hv)
      · exact Or.inl (Or.inr ⟨i, hi, hp⟩)
      · exact Or.inr (Or.inr ⟨i, hi, hp⟩)
    · rintro ((hu | ⟨i, hi, hp⟩) | (hv | ⟨i, hi, hp⟩))
      · exact Or.inl (Or.inl hu)
      · exact Or.inr ⟨i, Or.inl hi, hp⟩
      · exact Or.inl (Or.inr hv)
      · exact Or.inr ⟨i, Or.inr hi, hp⟩
  unfold ancestors
  induction Fintype.card ι with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, step]

/-- After cutting the incoming edges of a nonancestor, it is isolated in the
ancestral moral graph used for this separation. -/
theorem separated_after_cut {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Graph ι} {t : ι} {X W : Finset ι}
    (h : t ∉ ancestors G (X ∪ W)) :
    DSep (bar G {t}) X {t} W := by
  let H := bar G {t}
  let A := ancestors H (X ∪ W ∪ {t})
  have hsub : H.Sub G := by
    intro i
    by_cases hi : i = t <;> simp [H, bar, hi]
  have htH : H t = ∅ := by simp [H, bar]
  have htXW : t ∉ X ∪ W := by
    apply mt _ h
    intro ht
    unfold ancestors
    induction Fintype.card ι with
    | zero => exact ht
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have htX : t ∉ X := fun hx => htXW (mem_union_left _ hx)
  have htW : t ∉ W := fun hw => htXW (mem_union_right _ hw)
  have hroot : ancestors H {t} = {t} := by
    unfold ancestors
    exact Function.iterate_fixed (by simp [addParents, htH]) _
  have hA : A = ancestors H (X ∪ W) ∪ {t} := by
    simp only [A, ancestors_union_shape13 H (X ∪ W) {t}, hroot]
  have hnoParent {i : ι} (hi : i ∈ A) : t ∉ H i := by
    rw [hA, mem_union, mem_singleton] at hi
    rcases hi with hi | rfl
    · intro hp
      apply h
      have hi' : i ∈ ancestors G (X ∪ W) := parentClosure_mono hsub _ _ hi
      rw [← parentClosure_fixed G (X ∪ W)]
      apply mem_union_right
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨i, hi', hsub i hp⟩
    · simp [htH]
  have hleft (i : ι) : ¬ moralAdj H A i t := by
    rintro ⟨hi, _, hp | hp | ⟨c, hc, _, hp⟩⟩
    · exact hnoParent hi hp
    · simp [htH] at hp
    · exact hnoParent hc hp
  have hright (i : ι) : ¬ moralAdj H A t i := by
    rintro ⟨_, hi, hp | hp | ⟨c, hc, hp, _⟩⟩
    · simp [htH] at hp
    · exact hnoParent hi hp
    · exact hnoParent hc hp
  have htDiff : ({t} : Finset ι) \ W = {t} := sdiff_eq_left.mpr (by simp [htW])
  have hfwd (k : ℕ) : t ∉ (addNeighbours H A W)^[k] (X \ W) := by
    induction k with
    | zero => exact fun ht => htX (mem_sdiff.mp ht).1
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and]
      rintro (hm | ⟨_, i, _, hadj⟩)
      · exact ih hm
      · exact hleft i hadj
  have hrev : addNeighbours H A W {t} = {t} := by
    ext j
    simp only [addNeighbours, mem_union, mem_filter, mem_univ, mem_singleton,
      exists_eq_left, hright, and_false, or_false]
  constructor
  · unfold DSepDir
    rw [show X ∪ {t} ∪ W = X ∪ W ∪ {t} by ac_rfl, htDiff]
    exact disjoint_singleton_right.mpr (hfwd _)
  · unfold DSepDir
    rw [show {t} ∪ X ∪ W = X ∪ W ∪ {t} by ac_rfl, htDiff]
    change Disjoint ((addNeighbours H A W)^[Fintype.card ι] {t}) (X \ W)
    rw [Function.iterate_fixed hrev]
    exact disjoint_singleton_left.mpr (fun hm => htX (mem_sdiff.mp hm).1)


section Bases
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem backdoor {t : ι} (hyt : Disjoint Y {t}) (hta : Disjoint {t} A) (hya : Disjoint Y A)
    (hn : t ∉ ancestors G A) (hs : DSep (under G {t}) Y {t} A) :
    av M A ∅ (P M Y ({t} ∪ A)) = act M {t} Y ∅ :=
  adjust M dc hG hta hyt hya (separated_after_cut (by simpa using hn)) hs

theorem one_adj {t : ι} (hyt : Disjoint Y {t}) (hta : Disjoint {t} A) (htb : Disjoint {t} B)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (ci : DSep G Y B ({t} ∪ A)) (hn : t ∉ ancestors G A)
    (hs : DSep (under G {t}) Y {t} A) :
    simple M {t} Y A B = act M {t} Y ∅ := by
  rw [simple, show {t} ∪ (A ∪ B) = B ∪ ({t} ∪ A) by ac_rfl,
    obs M dc hG ci hyb (dj hyt hya) (dj htb.symm hab.symm),
    av_const M (disjoint_empty_right B) (Pfree M (dj hyb.symm (dj htb.symm hab.symm))),
    backdoor M dc hG hyt hta hya hn hs]

theorem baseC (R : Fin 4 → Finset ι)
    (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (hc : C.HoldsSets G R) :
    shape M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hc
  have hyt := hd 1 0 (by decide)
  have hta := hd 0 2 (by decide)
  have htb := hd 0 3 (by decide)
  have hya := hd 1 2 (by decide)
  have hyb := hd 1 3 (by decide)
  have hab := hd 2 3 (by decide)
  rcases hc with ⟨h1,h2⟩ | ⟨h1,h2,h3,h4⟩
  · rw [reduction M dc hG hyt hta htb hya hyb hab h2, adjust_y M dc hG hyt hta hya h1]
  · exact second_case M dc hG hyt hta htb hya hyb hab h1 h2 h3 h4

theorem baseE₁ (R : Fin 4 → Finset ι) (t : ι) (ht : R 0 = {t})
    (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (hc : C_E1.HoldsSets G R) :
    simple M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  simp only [C_E1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
    biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty, ht,
    mem_singleton, exists_eq_left] at hc
  have hyt := hd 1 0 (by decide)
  have hta := hd 0 2 (by decide)
  have htb := hd 0 3 (by decide)
  have hya := hd 1 2 (by decide)
  have hyb := hd 1 3 (by decide)
  have hab := hd 2 3 (by decide)
  rw [ht] at hyt hta htb ⊢
  rcases hc with ⟨ci,hs⟩ | ⟨ci,hn,hs⟩ | ⟨ci,hn,hs⟩ | ⟨ci,hn,hm,hs⟩
  · have ex := exchange M dc hG hs hyt (by simp) (by simp)
    rw [union_empty] at ex
    rw [simple, union_comm, obs M dc hG ci (dj hya hyb) hyt (jd hta.symm htb.symm),
      av_const M (disjoint_empty_right (R 3)) (Pfree M (dj hyb.symm htb.symm)),
      av_const M (by simp) (Pfree M (dj hya.symm hta.symm)), ex]
  · exact one_adj M dc hG hyt hta htb hya hyb hab ci hn hs
  · rw [simple_symm M hab]
    exact one_adj M dc hG hyt htb hta hyb hya hab.symm ci hn hs
  · have hna : t ∉ ancestors G (R 2 ∪ R 3) := by
      rw [ancestors_union_shape13]
      simp [hn, hm]
    rw [simple, ← av_change M (indep M dc hG ci.symm hab.symm), ← av_split0 M hab,
      backdoor M dc hG hyt (dj hta htb) (dj hya hyb) hna hs]

omit dc hG in
theorem self_empty (ha : ¬ ∃ i ∈ A, i ∈ ancestors G A) : A = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  apply ha
  refine ⟨i, hi, ?_⟩
  unfold ancestors
  induction Fintype.card ι with
  | zero => exact hi
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact mem_union_left _ ih

theorem baseE₂ (R : Fin 4 → Finset ι) (t : ι) (ht : R 0 = {t})
    (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (hc : E₂.HoldsSets G R) :
    simple M ∅ (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  simp only [E₂, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
    biUnion_empty, bar_empty, under_empty, ht, mem_singleton, exists_eq_left] at hc
  have hs : DSep (bar G (R 0)) (R 1) (R 0) ∅ := by
    rw [ht]
    exact separated_after_cut (by simpa using hc.1)
  rw [simple, self_empty hc.2.1, self_empty hc.2.2, av_empty, av_empty,
    union_empty, union_empty, drop_act M dc hG hs (hd 1 0 (by decide))]

end Bases


end

noncomputable section
set_option maxHeartbeats 500000
variable {n k : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {R : Fin (k + 2) → Finset (Fin n)}

theorem trim_bind {Q : Fin (k + 1 + 2) → Finset (Fin n)} (h : Binding Q t y) :
    Binding (k := k) (fun i => Q i.castSucc) t y := by
  refine ⟨?_, ?_, fun i j hij => h.disjoint _ _ ((Fin.castSucc_injective _).ne hij)⟩
  · exact h.treatment
  · exact h.outcome

theorem split_bind (h : Binding R t y) {i : Fin k} {S : Finset (Fin n)}
    (hs : S ⊆ R i.succ.succ) : Binding (k := k+1) (isolateSet R i S) t y := by
  let j := i.succ.succ
  let r := Function.update R j (R j \ S)
  have sub (a) : r a ⊆ R a := by
    by_cases e : a = j
    · subst a
      simp only [r, Function.update_self]
      exact sdiff_subset
    · rw [show r a = R a from Function.update_of_ne e _ _]
  have sep (a) : Disjoint (r a) S := by
    by_cases e : a = j
    · subst a
      simp only [r, Function.update_self]
      exact sdiff_disjoint
    · exact disjoint_of_subset_left (sub a) (disjoint_of_subset_right hs (h.disjoint _ _ e))
  let q : Fin (k+2+1) → Finset (Fin n) := Fin.snoc (α := fun _ => Finset (Fin n)) r S
  have old (a) : q (Fin.castSucc a) = r a := Fin.snoc_castSucc _ _ _
  have last : q (Fin.last (k+2)) = S := Fin.snoc_last _ _
  refine ⟨?_, ?_, ?_⟩
  · change q (Fin.castSucc (0 : Fin (k+2))) = _
    rw [old, show r 0 = R 0 from Function.update_of_ne (Fin.succ_ne_zero _).symm _ _, h.treatment]
  · change q (Fin.castSucc (1 : Fin (k+2))) = _
    rw [old, show r 1 = R 1 from Function.update_of_ne (Fin.succ_succ_ne_one i).symm _ _, h.outcome]
  · change ∀ a b, a ≠ b → Disjoint (q a) (q b)
    intro a b
    cases a using Fin.lastCases <;> cases b using Fin.lastCases
    · exact fun hne => (hne rfl).elim
    · rw [last, old]
      exact fun _ => (sep _).symm
    · rw [old, last]
      exact fun _ => sep _
    · rw [old, old]
      intro hne
      exact disjoint_of_subset_left (sub _) (disjoint_of_subset_right (sub _)
        (h.disjoint _ _ (fun e => hne (congrArg Fin.castSucc e))))

theorem iso_bind (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (k := k+1) (isolateRole R i v) t y :=
  split_bind h (singleton_subset_iff.mpr hv)

theorem rem_bind (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (remove R i v) t y := by
  have hq := trim_bind (iso_bind h hv)
  simpa only [isolateRole, Fin.snoc_castSucc] using hq

theorem two (i : Fin 2) : i = 0 ∨ i = 1 := by revert i; decide
theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

def onT (b : Bool) (T : Finset (Fin n)) := bif b then T else ∅

theorem on_disj (b : Bool) {T A : Finset (Fin n)} (h : Disjoint T A) :
    Disjoint (onT b T) A := by
  cases b
  · exact disjoint_empty_left _
  · exact h

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG


theorem shape_step {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    shape M (R 0) (R 1) (R 2) (R 3) =
      shape M (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
  have d := (iso_bind h hv).disjoint
  have hyt := d 1 0 (by decide)
  have hta := d 0 2 (by decide)
  have htb := d 0 3 (by decide)
  have hya := d 1 2 (by decide)
  have hyb := d 1 3 (by decide)
  have hab := d 2 3 (by decide)
  have hxt := d 4 0 (by decide)
  have hxy := d 4 1 (by decide)
  have hxa := d 4 2 (by decide)
  have hxb := d 4 3 (by decide)
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases two i with rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact removeA M dc hG hyt hta htb hya hyb hab hxt hxy hxa hxb hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact removeB M dc hG hyt hta htb hya hyb hab hxt hxy hxa hxb hd

theorem simple_step {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (b : Bool) (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : ((bif b then D_E1 else DE₂) i).HoldsSets G (isolateRole R i v)) :
    simple M (onT b (R 0)) (R 1) (R 2) (R 3) =
      simple M (onT b (R 0)) (R 1) (remove R i v 2) (remove R i v 3) := by
  have d := (iso_bind h hv).disjoint
  have hyt := (on_disj b (d 0 1 (by decide))).symm
  have hta := on_disj b (d 0 2 (by decide))
  have htb := on_disj b (d 0 3 (by decide))
  have hya := d 1 2 (by decide)
  have hyb := d 1 3 (by decide)
  have hab := d 2 3 (by decide)
  have hxt := (on_disj b (d 0 4 (by decide))).symm
  have hxy := d 4 1 (by decide)
  have hxa := d 4 2 (by decide)
  have hxb := d 4 3 (by decide)
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases two i with rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    refine simpleA M dc hG hyt hta htb hya hyb hab hxt hxy hxa hxb ?_
    cases b
    · simp only [Bool.cond_false, DE₂, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
        roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty, onT, empty_union] at hd ⊢
      exact hd.imp_right DSep.symm
    · simp only [Bool.cond_true, D_E1, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
        roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty] at hd
      exact hd.symm.imp_right DSep.symm
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    refine simpleB M dc hG hyt hta htb hya hyb hab hxt hxy hxa hxb ?_
    cases b
    · simp only [Bool.cond_false, DE₂, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
        roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty, onT, empty_union] at hd ⊢
      exact hd.imp_right DSep.symm
    · simp only [Bool.cond_true, D_E1, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets,
        roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, bar_empty, under_empty] at hd
      exact hd.symm.imp_right DSep.symm


end

noncomputable section
set_option maxHeartbeats 700000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}
variable {A B S U Z X Y T J K : Finset ι} {f g : Fn V}

-- Compare the two searches in the ancestral moral graphs. This allows
-- shrinking an endpoint, moving part of it to the conditioning set,
-- and conditioning on roots in an intervention graph.
theorem restrictDir {X' Y' S' : Finset ι}
    (h : DSepDir G X Y S) (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hs : S ⊆ S')
    (hm : ∀ i j, i ∉ S' → j ∉ S' →
      moralAdj G (ancestors G (X' ∪ Y' ∪ S')) i j →
      moralAdj G (ancestors G (X ∪ Y ∪ S)) i j) :
    DSepDir G X' Y' S' := by
  let L := addNeighbours G (ancestors G (X' ∪ Y' ∪ S')) S'
  let R := addNeighbours G (ancestors G (X ∪ Y ∪ S)) S
  have sub (k : ℕ) : ∀ i ∈ L^[k] (X' \ S'), i ∈ R^[k] (X \ S) ∧ i ∉ S' := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨a,b⟩ := mem_sdiff.mp hi
      exact ⟨mem_sdiff.mpr ⟨hx a, fun e => b (hs e)⟩, b⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact ⟨mem_union_left _ (ih i hi).1, (ih i hi).2⟩
      obtain ⟨ni,j,hj,he⟩ := (mem_filter.mp hi).2
      exact ⟨mem_union_right _ (mem_filter.mpr ⟨mem_univ _, fun e => ni (hs e),
        j, (ih j hj).1, hm _ _ (ih j hj).2 ni he⟩), ni⟩
  exact Disjoint.mono (fun i hi => (sub (Fintype.card ι) i hi).1)
    (fun _ hj => mem_sdiff.mpr ⟨hy (mem_sdiff.mp hj).1,
      fun e => (mem_sdiff.mp hj).2 (hs e)⟩) h

theorem sepPart {B' S' : Finset ι} (h : DSep G A B S)
    (hb : B' ⊆ B) (hs : S ⊆ S') (he : B' ∪ S' ⊆ B ∪ S) :
    DSep G A B' S' := by
  have sub : ancestors G (A ∪ B' ∪ S') ⊆ ancestors G (A ∪ B ∪ S) := by
    have eq : A ∪ B' ∪ S' ∪ (A ∪ B ∪ S) = A ∪ B ∪ S := by
      rw [union_assoc A B', union_assoc A B S, union_eq_right]
      exact union_subset_union Subset.rfl he
    exact union_eq_right.mp (by rw [← ancestors_union_shape13, eq])
  have hm (i j : ι) (m : moralAdj G (ancestors G (A ∪ B' ∪ S')) i j) :
      moralAdj G (ancestors G (A ∪ B ∪ S)) i j := by
    refine ⟨sub m.1, sub m.2.1, m.2.2.imp_right (Or.imp_right ?_)⟩
    rintro ⟨c,hc,e⟩
    exact ⟨c,sub hc,e⟩
  refine ⟨restrictDir h.1 Subset.rfl hb hs (fun i j _ _ => hm i j),
    restrictDir h.2 hb Subset.rfl hs ?_⟩
  rw [union_comm B' A, union_comm B A]
  exact fun i j _ _ => hm i j

theorem sepFirst (h : DSep G Y (A ∪ B) S) : DSep G Y A S :=
  sepPart h subset_union_left Subset.rfl (union_subset_union subset_union_left Subset.rfl)

theorem sepRest (h : DSep G Y (A ∪ B) S) : DSep G Y B (A ∪ S) :=
  sepPart h subset_union_right subset_union_right (by rw [union_left_comm, union_assoc])

theorem sepRootDir (h : DSepDir (bar G T) Y B S) :
    DSepDir (bar G T) Y B (T ∪ S) := by
  refine restrictDir h Subset.rfl Subset.rfl subset_union_right ?_
  have root : ancestors (bar G T) T = T := by
    unfold ancestors
    apply Function.iterate_fixed
    ext i
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
    refine or_iff_left ?_
    rintro ⟨c,hc,hic⟩
    simp [bar,hc] at hic
  intro i j hi hj
  rw [show Y ∪ B ∪ (T ∪ S) = T ∪ (Y ∪ B ∪ S) by ac_rfl, ancestors_union_shape13, root]
  rintro ⟨ai,aj,e⟩
  refine ⟨(mem_union.mp ai).resolve_left (fun e => hi (mem_union_left _ e)),
    (mem_union.mp aj).resolve_left (fun e => hj (mem_union_left _ e)),
    e.imp_right (Or.imp_right ?_)⟩
  rintro ⟨c,hc,hic,hjc⟩
  rcases mem_union.mp hc with hc | hc
  · simp [bar,hc] at hic
  · exact ⟨c,hc,hic,hjc⟩

theorem sepRoot (h : DSep (bar G T) Y B S) : DSep (bar G T) Y B (T ∪ S) :=
  ⟨sepRootDir h.1, sepRootDir h.2⟩

variable (M : Model G V)

theorem act_chain (T A B S : Finset ι) :
    act M T (A ∪ B) S = act M T A S * act M T B (A ∪ S) :=
  funext fun x => chain _ _ _ _ x (M.marg_doJoint_pos _ _ _)

theorem av_act (hat : Disjoint A T) (ha : Disjoint A (Y ∪ S))
    (hw : P M A Z = act M T A S) :
    av M A Z (act M T Y (A ∪ S)) = act M T Y S := by
  rw [av, hw, ← act_chain, total_act M hat ha]

theorem av_act0 (hat : Disjoint A T) (ha : Disjoint A Y)
    (hw : P M A ∅ = act M T A ∅) :
    av M A ∅ (act M T Y A) = act M T Y ∅ := by
  simpa only [union_empty] using av_act M hat (de ha) hw

theorem act_pos (T A S : Finset ι) (x : ∀ j, V j) :
    0 < act M T A S x :=
  div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)

theorem act_empty (Y S : Finset ι) : act M ∅ Y S = P M Y S := by
  funext x
  simp only [act, Model.doJoint_empty, P]

omit [Fintype ι] in
theorem bar_twice (G : Graph ι) (A T : Finset ι) : bar (bar G T) A = bar G (A ∪ T) := by
  funext i
  by_cases hi : i ∈ A <;> simp [bar, hi]

omit [Fintype ι] in
theorem barSub (G : Graph ι) (T : Finset ι) : (bar G T).Sub G := by
  intro i
  by_cases hi : i ∈ T <;> simp [bar,hi]

theorem noAncBar (ha : ¬ ∃ i ∈ A, i ∈ ancestors G S) (T : Finset ι) :
    ¬ ∃ i ∈ A, i ∈ ancestors (bar G T) S := by
  rintro ⟨i,hi,hi'⟩
  exact ha ⟨i, hi, parentClosure_mono (barSub G T) _ _ hi'⟩

theorem noAncUnion (ha : ¬ ∃ i ∈ A, i ∈ ancestors G J)
    (hb : ¬ ∃ i ∈ A, i ∈ ancestors G K) : ¬ ∃ i ∈ A, i ∈ ancestors G (J ∪ K) := by
  rw [ancestors_union_shape13]
  rintro ⟨i,hi,h⟩
  exact (mem_union.mp h).elim (fun e => ha ⟨i,hi,e⟩) (fun e => hb ⟨i,hi,e⟩)

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem act_obs (hty : Disjoint T Y) (htx : Disjoint T X) (hts : Disjoint T S)
    (hyx : Disjoint Y X) (hys : Disjoint Y S) (hxs : Disjoint X S)
    (hs : DSep (bar G T) Y X (T ∪ S)) :
    act M T Y (X ∪ S) = act M T Y S :=
  funext fun z => dc.rule1 G hG M T Y X S z z (fun _ _ => rfl) hty htx hts hyx hys hxs hs

theorem act_exchange (hty : Disjoint T Y) (htx : Disjoint T X) (hts : Disjoint T S)
    (hyx : Disjoint Y X) (hys : Disjoint Y S) (hxs : Disjoint X S)
    (hs : DSep (under (bar G T) X) Y X (T ∪ S)) :
    act M T Y (X ∪ S) = act M (T ∪ X) Y S :=
  funext fun z => dc.rule2 G hG M T Y X S z z (fun _ _ => rfl) hty htx hts hyx hys hxs hs

theorem act_drop (hty : Disjoint T Y) (htx : Disjoint T X) (hts : Disjoint T S)
    (hyx : Disjoint Y X) (hys : Disjoint Y S) (hxs : Disjoint X S)
    (hn : ¬ ∃ i ∈ X, i ∈ ancestors (bar G T) S)
    (hs : DSep (bar G (X ∪ T)) Y X (T ∪ S)) :
    act M (X ∪ T) Y S = act M T Y S := by
  have e : X \ ancestors (bar G T) S = X :=
    sdiff_eq_left.mpr (disjoint_left.mpr fun i hi ha => hn ⟨i,hi,ha⟩)
  rw [union_comm X T]
  exact funext fun z => dc.rule3 G hG M T Y X S z z (fun _ _ => rfl)
    hty htx hts hyx hys hxs (by rw [e, bar_twice]; exact hs)

theorem act_nonanc {t : ι} (ht : T = {t}) (hat : Disjoint A T)
    (hn : ¬ ∃ i ∈ T, i ∈ ancestors G A) :
    P M A ∅ = act M T A ∅ := by
  subst T
  exact (drop_act M dc hG (separated_after_cut
    (by rw [union_empty]; exact fun e => hn ⟨_,mem_singleton_self _,e⟩)) hat).symm

theorem act_nonanc_cond {t : ι} (ht : T = {t}) (hxt : Disjoint X T) (hbt : Disjoint B T)
    (hn : ¬ ∃ i ∈ T, i ∈ ancestors G B)
    (hm : ¬ ∃ i ∈ T, i ∈ ancestors G X) :
    P M X B = act M T X B := by
  have e := act_nonanc M dc hG ht (jd hbt hxt) (noAncUnion hn hm)
  rw [Pchain, act_chain, union_empty, act_nonanc M dc hG ht hbt hn] at e
  funext z
  exact mul_left_cancel₀ (act_pos M T B ∅ z).ne' (congrFun e z)

-- After exchanging T in the response, both weights are still observational.
def postAvg (T Y A B : Finset ι) :=
  av M A ∅ (av M B ∅ (act M T Y (A ∪ B)))

omit dc hG in
theorem post_symm (hab : Disjoint A B) (T Y : Finset ι) :
    postAvg M T Y A B = postAvg M T Y B A := by
  rw [postAvg, av_comm0 M hab, union_comm A B, postAvg]

theorem postB {t : ι} (ht : T = {t}) (hyt : Disjoint Y T) (hta : Disjoint T A)
    (htb : Disjoint T B) (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : (DSep (bar G T) X A B ∧ (¬ ∃ i ∈ T, i ∈ ancestors G B) ∧
      (¬ ∃ i ∈ T, i ∈ ancestors G X)) ∨ DSep (bar G T) X Y (A ∪ B)) :
    postAvg M T Y A (B ∪ X) = postAvg M T Y A B := by
  rw [postAvg, av_split0 M hxb.symm, show A ∪ (B ∪ X) = X ∪ (A ∪ B) by ac_rfl, postAvg]
  rcases ci with ⟨hs,hn,hm⟩ | hs
  · have hw := act_nonanc_cond M dc hG ht hxt htb.symm hn hm
    have eq := act_obs M dc hG hxt.symm hta htb hxa hxb hab (sepRoot hs)
    rw [av_act M hxt (dj hxy (dj hxa hxb)) (hw.trans eq.symm)]
  · rw [act_obs M dc hG hyt.symm hxt.symm (dj hta htb) hxy.symm
      (dj hya hyb) (dj hxa hxb) (sepRoot hs.symm),
      av_const M hxb (act_free M hxt (dj hxy (dj hxa hxb)))]

theorem postA {t : ι} (ht : T = {t}) (hyt : Disjoint Y T) (hta : Disjoint T A)
    (htb : Disjoint T B) (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hxt : Disjoint X T) (hxy : Disjoint X Y) (hxa : Disjoint X A) (hxb : Disjoint X B)
    (ci : (DSep (bar G T) X B A ∧ (¬ ∃ i ∈ T, i ∈ ancestors G A) ∧
      (¬ ∃ i ∈ T, i ∈ ancestors G X)) ∨ DSep (bar G T) X Y (A ∪ B)) :
    postAvg M T Y (A ∪ X) B = postAvg M T Y A B := by
  rw [post_symm M (jd hab hxb), post_symm M hab]
  rw [union_comm A B] at ci
  exact postB M dc hG ht hyt htb hta hyb hya hab.symm hxt hxy hxb hxa ci

end

noncomputable section
set_option maxHeartbeats 700000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}

theorem regroup_id (R : Fin 4 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3]] R = R := by
  have four : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  funext i
  have id (j : Fin 4) : roleUnion R [j] = R j := by simp [roleUnion]
  rcases four i with rfl | rfl | rfl | rfl
  · exact id 0
  · exact id 1
  · exact id 2
  · exact id 3

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem post_step {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D_E1_2 i).HoldsSets G (isolateRole R i v)) :
    postAvg M (R 0) (R 1) (R 2) (R 3) =
      postAvg M (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
  have d := (iso_bind h hv).disjoint
  have hyt := d 1 0 (by decide)
  have hta := d 0 2 (by decide)
  have htb := d 0 3 (by decide)
  have hya := d 1 2 (by decide)
  have hyb := d 1 3 (by decide)
  have hab := d 2 3 (by decide)
  have hxt := d 4 0 (by decide)
  have hxy := d 4 1 (by decide)
  have hxa := d 4 2 (by decide)
  have hxb := d 4 3 (by decide)
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases two i with rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D_E1_2, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact postA M dc hG (iso_bind h hv).treatment hyt hta htb hya hyb hab hxt hxy hxa hxb hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    simp only [D_E1_2, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hd
    exact postB M dc hG (iso_bind h hv).treatment hyt hta htb hya hyb hab hxt hxy hxa hxb hd

theorem post_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hc : Crit.Pruned C_E1_2 D_E1_2 G R) :
    postAvg M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  induction hc with
  | base R hc =>
    simp only [C_E1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
      biUnion_empty, bar_empty, under_empty] at hc
    rw [postAvg, self_empty hc.1, self_empty hc.2, av_empty, av_empty, union_empty]
  | step R i v hv hd _ ih =>
    rw [post_step M dc hG h i v hv hd]
    have e := ih (rem_bind h hv)
    rcases two i with rfl | rfl <;> exact e

theorem noT_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hc : Crit.Pruned E₂ DE₂ G R) :
    simple M ∅ (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  induction hc with
  | base R hc => exact baseE₂ M dc hG R t h.treatment h.disjoint hc
  | step R i v hv hd _ ih =>
    have e := simple_step M dc hG h false i v hv hd
    simp only [onT, Bool.cond_false] at e
    rw [e]
    have e' := ih (rem_bind h hv)
    rcases two i with rfl | rfl <;> exact e'

theorem withT_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hc : H_E1 n G R) :
    simple M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  unfold H_E1 at hc
  induction hc with
  | base R hc =>
    have d := h.disjoint
    have hyt := d 1 0 (by decide)
    have hys := dj (d 1 2 (by decide)) (d 1 3 (by decide))
    have hts := dj (d 0 2 (by decide)) (d 0 3 (by decide))
    rcases hc with hc | ⟨hw,hc⟩ | ⟨hw,hc⟩
    · exact baseE₁ M dc hG R t h.treatment d hc
    · rw [regroup_id] at hc
      simp only [W_E1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
      have e := noT_valid M dc hG h hc
      rw [simple, empty_union] at e
      rw [simple, obs M dc hG hw hyt hys hts]
      exact e
    · rw [regroup_id] at hc
      simp only [W_E1_2, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty] at hw
      rw [simple, exchange M dc hG hw.symm hyt hys hts]
      exact post_valid M dc hG h hc
  | step R i v hv hd _ ih =>
    have e := simple_step M dc hG h true i v hv hd
    simp only [onT, Bool.cond_true] at e
    rw [e]
    have e' := ih (rem_bind h hv)
    rcases two i with rfl | rfl <;> exact e'

theorem simple_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (b : Bool) (hc : (bif b then H_E1 else E₂.pruned DE₂) n G R) :
    simple M (onT b (R 0)) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  cases b
  · exact noT_valid M dc hG h hc
  · exact withT_valid M dc hG h hc

theorem inner_step {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    (b : Bool) (i : Fin 3) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : ((bif b then D₁ else D₂) i).HoldsSets G (isolateRole R i v)) :
    inner M (onT b (R 0)) (R 1) (R 2) (R 3) (R 4) =
      inner M (onT b (R 0)) (R 1) (remove R i v 2) (remove R i v 3) (remove R i v 4) := by
  have d := (iso_bind h hv).disjoint
  have hyt := (on_disj b (d 0 1 (by decide))).symm
  have htb := on_disj b (d 0 3 (by decide))
  have hts := on_disj b (d 0 4 (by decide))
  have hya := d 1 2 (by decide)
  have hyb := d 1 3 (by decide)
  have hys := d 1 4 (by decide)
  have hab := d 2 3 (by decide)
  have has := d 2 4 (by decide)
  have hbs := d 3 4 (by decide)
  have hxt := (on_disj b (d 0 5 (by decide))).symm
  have hxy := d 5 1 (by decide)
  have hxa := d 5 2 (by decide)
  have hxb := d 5 3 (by decide)
  have hxs := d 5 4 (by decide)
  have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
  rcases three i with rfl | rfl | rfl
  · change R 2 = R 2 \ {v} ∪ {v} at eq
    rw [eq]
    refine innerA M dc hG hyt hya hyb hys hxt hxy hxa hxb hxs ?_
    cases b
    · simpa only [onT, Bool.cond_false, D₂, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] using! hd
    · simpa only [onT, Bool.cond_true, D₁, Matrix.cons_val_zero, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil, biUnion_insert,
        biUnion_empty, union_empty, bar_empty, under_empty] using! hd
  · change R 3 = R 3 \ {v} ∪ {v} at eq
    rw [eq]
    refine innerB M dc hG hyt htb hts hya hyb hys hab has hxt hxy hxa hxb hxs ?_
    cases b
    · simpa only [onT, Bool.cond_false, D₂, Matrix.cons_val_one, Matrix.cons_val_zero,
        Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
        biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] using! hd
    · simpa only [onT, Bool.cond_true, D₁, Matrix.cons_val_one, Matrix.cons_val_zero,
        Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
        biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] using! hd
  · change R 4 = R 4 \ {v} ∪ {v} at eq
    rw [eq]
    refine innerS M dc hG hyt hya hyb hys hbs hxt hxy hxa hxb hxs ?_
    cases b
    · simpa only [onT, Bool.cond_false, D₂, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] using! hd
    · simpa only [onT, Bool.cond_true, D₁, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
        List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] using! hd


-- In addition to validity of the outer average, keep track of independence
-- from all the shared coordinates, even when a step deletes one of them.
theorem cancels_valid {R : Fin 5 → Finset (Fin n)} (h : Binding R t y)
    {b : Bool} (hc : Cancels L D₁ D₂ H_E1 (E₂.pruned DE₂) n G b R) :
    Free (R 4) (inner M (onT b (R 0)) (R 1) (R 2) (R 3) (R 4)) ∧
    av M (R 2) ∅ (inner M (onT b (R 0)) (R 1) (R 2) (R 3) (R 4)) = act M (R 0) (R 1) ∅ := by
  induction hc with
  | done b R hs he =>
    change R 4 = ∅ at hs
    rw [hs]
    refine ⟨free_empty _, ?_⟩
    rw [inner, union_empty]
    apply simple_valid M dc hG (trim_bind h) b
    cases b <;> exact he
  | treatment R hl _ ih =>
    have d := h.disjoint
    simp only [L, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
      List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hl
    have eq := obs M dc hG hl (d 1 0 (by decide))
      (dj (d 1 2 (by decide)) (dj (d 1 3 (by decide)) (d 1 4 (by decide))))
      (dj (d 0 2 (by decide)) (dj (d 0 3 (by decide)) (d 0 4 (by decide))))
    simpa only [onT, Bool.cond_true, Bool.cond_false, inner, empty_union, eq] using ih h
  | step b R i v hv hd _ ih =>
    rw [inner_step M dc hG h b i v hv hd]
    obtain ⟨hf, he⟩ := ih (rem_bind h hv)
    have d := (iso_bind h hv).disjoint
    have fresh := inner_free M (on_disj b (d 0 5 (by decide))).symm (d 5 1 (by decide))
      (d 5 2 (by decide)) (d 5 3 (by decide)) (d 5 4 (by decide))
    have eq := (sdiff_union_of_subset (singleton_subset_iff.mpr hv)).symm
    rcases three i with rfl | rfl | rfl
    · change R 2 = R 2 \ {v} ∪ {v} at eq
      refine ⟨hf, ?_⟩
      change Free {v} (inner M (onT b (R 0)) (R 1) (remove R 0 v 2) (remove R 0 v 3) (remove R 0 v 4)) at fresh
      rw [eq, av_split0 M sdiff_disjoint, av_const M disjoint_sdiff fresh]
      exact he
    · exact ⟨hf, he⟩
    · change R 4 = R 4 \ {v} ∪ {v} at eq
      refine ⟨?_, he⟩
      rw [eq]
      exact hf.union fresh

theorem cancel_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hc : GraphCond.cancel 1 W L D₁ D₂ H_E1 (E₂.pruned DE₂) n G R) :
    shape M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  obtain ⟨S, hs, hw, hc⟩ := hc
  have hr := split_bind h hs
  obtain ⟨hf, he⟩ := cancels_valid M dc hG hr hc
  simp only [W, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  have d := hr.disjoint
  have e := cancel_ratio M dc hG (d 0 2 (by decide)) (d 0 3 (by decide))
    (d 0 4 (by decide)) (d 2 3 (by decide)) (d 3 4 (by decide)) hw hf
  change ratio M (R 0) (R 1) (R 2) (R 3 \ S ∪ S) = _ at e
  change S ⊆ R 3 at hs
  rw [sdiff_union_of_subset hs] at e
  rw [shape, e]
  exact he

end

noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}
variable {A B S U Z X Y T J K : Finset ι} {f g : Fn V}
variable (M : Model G V)

-- A ratio of weighted averages simplifies when either the response or
-- the weight is independent of the variable being averaged out.
def weighted (K : Finset ι) (f g : Fn V) :=
  av M K ∅ (f * g) / av M K ∅ f

theorem weighted_out (hp : ∀ z, 0 < f z) (hf : Free K g) :
    weighted M K f g = g := by
  rw [weighted, mul_comm, av_mul M hf, mul_comm, div_cancel _ _ (av_pos M _ _ hp)]

theorem weighted_in (hp : ∀ z, 0 < f z) (hf : Free K f) (g : Fn V) :
    weighted M K f g = av M K ∅ g := by
  rw [weighted, av_mul M hf, av_const M (disjoint_empty_right _) hf, div_cancel _ _ hp]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- In the graph with both actions, discard Z from the observations
-- and then discard the action on A.
theorem act_reduce (hat : Disjoint A T) (hay : Disjoint A Y)
    (haz : Disjoint A Z) (has : Disjoint A S) (hty : Disjoint T Y)
    (htz : Disjoint T Z) (hts : Disjoint T S) (hyz : Disjoint Y Z)
    (hys : Disjoint Y S) (hzs : Disjoint Z S)
    (hn : ¬ ∃ i ∈ A, i ∈ ancestors (bar G T) S)
    (hs : DSep (bar G (A ∪ T)) Y (A ∪ Z) (T ∪ S)) :
    act M (A ∪ T) Y (Z ∪ S) = act M T Y S := by
  have hz := sepRest hs
  rw [← union_assoc] at hz
  rw [act_obs M dc hG (jd hay hty) (jd haz htz) (jd has hts) hyz hys hzs hz,
    act_drop M dc hG hty hat.symm hts hay.symm hys has hn (sepFirst hs)]

-- J is the part of the first summed role left as a condition.
-- K is the part of the second role averaged after adjustment.
theorem split_weight (hab : Disjoint A B) (haj : Disjoint A J) (hak : Disjoint A K)
    (hbj : Disjoint B J) (hbk : Disjoint B K) (hjk : Disjoint J K)
    (hs : DSep (bar G A) B (A ∪ J) K)
    (hn : ¬ ∃ i ∈ A, i ∈ ancestors G K) :
    P M B K = act M A B (J ∪ K) := by
  have h1 := act_obs M dc hG hab haj hak hbj hbk hjk (sepRest hs)
  have h2 := act_drop M dc hG (disjoint_empty_left B) (disjoint_empty_left A)
    (disjoint_empty_left K) hab.symm hbk hak (by simpa using hn)
    (by simpa only [union_empty, empty_union] using sepFirst hs)
  rw [union_empty, act_empty] at h2
  exact (h1.trans h2).symm

theorem split_q (hau : Disjoint A U) (hab : Disjoint A B) (haj : Disjoint A J)
    (hak : Disjoint A K) (hbu : Disjoint B U) (hbj : Disjoint B J) (hbk : Disjoint B K)
    (huj : Disjoint U J) (huk : Disjoint U K)
    (hw : P M B K = act M A B (J ∪ K))
    (hs : DSep (under G A) A U (B ∪ (J ∪ K))) :
    q M U (A ∪ J) (B ∪ K) = av M K ∅ (act M A U (J ∪ K)) := by
  have he := exchange M dc hG hs.symm hau.symm (dj hbu.symm (dj huj huk))
    (dj hab (dj haj hak))
  rw [q, union_comm B K, av_split0 M hbk.symm,
    show A ∪ J ∪ (K ∪ B) = A ∪ (B ∪ (J ∪ K)) by ac_rfl,
    he, av_act M hab.symm (dj hbu (dj hbj hbk)) hw]

theorem split_ratio (hat : Disjoint A T) (hay : Disjoint A Y) (hab : Disjoint A B)
    (haj : Disjoint A J) (hak : Disjoint A K)
    (hbt : Disjoint B T) (hby : Disjoint B Y) (hbj : Disjoint B J) (hbk : Disjoint B K)
    (hty : Disjoint T Y) (htj : Disjoint T J) (htk : Disjoint T K)
    (hyj : Disjoint Y J) (hyk : Disjoint Y K) (hjk : Disjoint J K)
    (hs : DSep (bar G A) B (A ∪ J) K)
    (hn : ¬ ∃ i ∈ A, i ∈ ancestors G K)
    (he : DSep (under G A) A (T ∪ Y) (B ∪ (J ∪ K)))
    (hx : DSep (under (bar G A) T) T Y (A ∪ (J ∪ K))) :
    ratio M T Y (A ∪ J) (B ∪ K) =
    weighted M K (act M A T (J ∪ K)) (act M (A ∪ T) Y (J ∪ K)) := by
  have hw := split_weight M dc hG hab haj hak hbj hbk hjk hs hn
  have num := split_q M dc hG (dj hat hay) hab haj hak (dj hbt hby) hbj hbk
    (jd htj hyj) (jd htk hyk) hw he
  have den := split_q M dc hG hat hab haj hak hbt hbj hbk htj htk hw (sepFirst he)
  have ey := act_exchange M dc hG hay hat (dj haj hak) hty.symm (dj hyj hyk) (dj htj htk) hx.symm
  rw [ratio, num, den, act_chain, ey, weighted]

theorem treatment_free (hat : Disjoint A T) (haj : Disjoint A J) (hak : Disjoint A K)
    (htj : Disjoint T J) (htk : Disjoint T K) (hjk : Disjoint J K)
    (hs : DSep (bar G A) T K (A ∪ J)) :
    Free K (act M A T (J ∪ K)) := by
  rw [union_comm J K, act_obs M dc hG hat hak haj htk htj hjk.symm hs]
  exact act_free M hak.symm (dj htk.symm hjk.symm)

omit dc hG in
theorem average_context (haj : Disjoint A J) (hat : Disjoint A T) (hay : Disjoint A Y)
    (htj : Disjoint T J) (hyj : Disjoint Y J)
    (hr : f = act M T Y ∅ ∨ (P M J ∅ = act M T J ∅ ∧ f = act M T Y J)) :
    av M (A ∪ J) ∅ f = act M T Y ∅ := by
  rcases hr with rfl | ⟨hw, rfl⟩
  · exact av_const M (disjoint_empty_right _)
      (act_free M (jd hat htj.symm) (de (jd hay hyj.symm)))
  · rw [av_split0 M haj, av_marg M haj (act_free M hat (dj hay haj)),
      av_act0 M htj.symm hyj.symm hw]

theorem contexts {t : ι} (ht : T = {t})
    (hat : Disjoint A T) (hay : Disjoint A Y) (haj : Disjoint A J) (hak : Disjoint A K)
    (hty : Disjoint T Y) (htj : Disjoint T J) (htk : Disjoint T K)
    (hyj : Disjoint Y J) (hyk : Disjoint Y K) (hjk : Disjoint J K)
    (hn : ¬ ∃ i ∈ A, i ∈ ancestors G K)
    (hc :
      DSep (bar G (A ∪ T)) Y (A ∪ (J ∪ K)) T ∨
      (((¬ ∃ i ∈ T, i ∈ ancestors G K) ∧ DSep (bar G A) T K (A ∪ J)) ∧
        DSep (bar G (A ∪ T)) Y (A ∪ J) (T ∪ K)) ∨
      ((¬ ∃ i ∈ A, i ∈ ancestors (bar G T) J) ∧ (¬ ∃ i ∈ T, i ∈ ancestors G J) ∧
        DSep (bar G (A ∪ T)) Y (A ∪ K) (T ∪ J)) ∨
      ((¬ ∃ i ∈ A, i ∈ ancestors (bar G T) J) ∧ (¬ ∃ i ∈ T, i ∈ ancestors G J) ∧
        ((¬ ∃ i ∈ T, i ∈ ancestors G K) ∧ DSep (bar G A) T K (A ∪ J)) ∧
        DSep (bar G T) K J T ∧ DSep (bar G (A ∪ T)) Y A (T ∪ (J ∪ K)))) :
    av M (A ∪ J) ∅ (weighted M K (act M A T (J ∪ K)) (act M (A ∪ T) Y (J ∪ K))) =
      act M T Y ∅ := by
  have hp := act_pos M A T (J ∪ K)
  have hnk := noAncBar hn T
  apply average_context M haj hat hay htj hyj
  rcases hc with hy | ⟨⟨hk,hs⟩,hy⟩ | ⟨ha,hj,hy⟩ | ⟨ha,hj,⟨hk,hs⟩,hi,hy⟩
  · left
    have e := act_reduce M dc hG hat hay (dj haj hak) (disjoint_empty_right A)
      hty (dj htj htk) (disjoint_empty_right _) (dj hyj hyk)
      (disjoint_empty_right _) (disjoint_empty_right _) (by simp) (by simpa using hy)
    rw [union_empty] at e
    rw [e, weighted_out M hp (act_free M htk.symm (de hyk.symm))]
  · left
    have e := act_reduce M dc hG hat hay haj hak hty htj htk hyj hyk hjk hnk hy
    have hf := treatment_free M dc hG hat haj hak htj htk hjk hs
    rw [e, weighted_in M hp hf, av_act0 M htk.symm hyk.symm (act_nonanc M dc hG ht htk.symm hk)]
  · refine Or.inr ⟨act_nonanc M dc hG ht htj.symm hj, ?_⟩
    have e := act_reduce M dc hG hat hay hak haj hty htk htj hyk hyj hjk.symm ha hy
    rw [union_comm K J] at e
    rw [e, weighted_out M hp (act_free M htk.symm (dj hyk.symm hjk.symm))]
  · refine Or.inr ⟨act_nonanc M dc hG ht htj.symm hj, ?_⟩
    have e := act_drop M dc hG hty hat.symm (dj htj htk) hay.symm (dj hyj hyk)
      (dj haj hak) (noAncUnion ha hnk) hy
    have hf := treatment_free M dc hG hat haj hak htj htk hjk hs
    have ek := act_obs M dc hG htk htj (disjoint_empty_right T) hjk.symm
      (disjoint_empty_right _) (disjoint_empty_right _) (by simpa using hi)
    rw [union_empty] at ek
    have hw := (act_nonanc M dc hG ht htk.symm hk).trans ek.symm
    rw [e, weighted_in M hp hf, union_comm J K, av_act M htk.symm (dj hyk.symm hjk.symm) hw]

theorem split_case (R : Fin 6 → Finset ι) {t : ι} (ht : R 0 = {t})
    (d : ∀ i j, i ≠ j → Disjoint (R i) (R j)) (hw : W_1.HoldsSets G R) :
    shape M (R 0) (R 1) (R 2 ∪ R 4) (R 3 ∪ R 5) = act M (R 0) (R 1) ∅ := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hw
  obtain ⟨hs, hn, he, hx, hc⟩ := hw
  have hat := d 2 0 (by decide)
  have hay := d 2 1 (by decide)
  have haj := d 2 4 (by decide)
  have hak := d 2 5 (by decide)
  have hty := d 0 1 (by decide)
  have htj := d 0 4 (by decide)
  have htk := d 0 5 (by decide)
  have hyj := d 1 4 (by decide)
  have hyk := d 1 5 (by decide)
  have hjk := d 4 5 (by decide)
  rw [shape, split_ratio M dc hG hat hay (d 2 3 (by decide)) haj hak
    (d 3 0 (by decide)) (d 3 1 (by decide)) (d 3 4 (by decide)) (d 3 5 (by decide))
    hty htj htk hyj hyk hjk hs hn he hx]
  exact contexts M dc hG ht hat hay haj hak hty htj htk hyj hyk hjk hn hc

end

noncomputable section
set_option maxHeartbeats 800000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
include dc hG

theorem via_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y)
    (hc : GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1) n G R) :
    shape M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  obtain ⟨J,hj,K,hk,hw,_⟩ := hc
  have hr := split_bind (split_bind h hj) hk
  have e := split_case M dc hG _ hr.treatment hr.disjoint hw
  change J ⊆ R 2 at hj
  change K ⊆ R 3 at hk
  change shape M (R 0) (R 1) (R 2 \ J ∪ J) (R 3 \ K ∪ K) = act M (R 0) (R 1) ∅ at e
  rw [sdiff_union_of_subset hj, sdiff_union_of_subset hk] at e
  exact e

theorem pruned_valid {R : Fin 4 → Finset (Fin n)} (h : Binding R t y) (hc : H n G R) :
    shape M (R 0) (R 1) (R 2) (R 3) = act M (R 0) (R 1) ∅ := by
  unfold H at hc
  induction hc with
  | base R hc =>
    rcases hc with hc | hc | hc
    · exact baseC M dc hG R h.disjoint hc
    · exact cancel_valid M dc hG h hc
    · exact via_valid M dc hG h hc
  | step R i v hv hd _ ih =>
    rw [shape_step M dc hG h i v hv hd]
    have e := ih (rem_bind h hv)
    rcases two i with rfl | rfl <;> exact e

end

theorem sufficient : Formula.SetSufficient F H := by
  intro dc n G hG R t y hr hc card M x
  rw [eval_shape hr M, pruned_valid M (dc n card) hG hr hc, hr.treatment, hr.outcome,
    Model.effect_eq_cond M hG]
  rfl


end IdTheory.Discovered.Shape32

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape32.F IdTheory.Discovered.Shape32.H :=
  IdTheory.Discovered.Shape32.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape32.F IdTheory.Discovered.Shape32.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape32.sufficient

#print axioms IdTheory.Discovered.Shape32.sufficient
