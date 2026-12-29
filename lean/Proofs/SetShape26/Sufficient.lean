import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart

namespace IdTheory.Discovered.Shape26

open IdTheory Finset

/-- The shape: ((sum_{a, b} P(a) P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{a, b, y} P(a) P(b) P(t | a, b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.div (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3}))))) (.sum {1, 2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: false. -/
def C : Crit 4 := .ff

/-- When a variable `C` may be removed, from A: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({B} ⊥ {C} | {A} in G)); from B: (({T, Y} ⊥ {C} | {A, B} in G) ∨ ({A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [3] [4] [2])), (.or (.dsep ⟨[], []⟩ [0, 1] [4] [2, 3]) (.dsep ⟨[], []⟩ [2] [4] [3]))]

/-- A step to the ratio with P(t, y | c, d, do(a, b)) in the place of P(t, y | a, b, c, d): ({A, B} ⊥ {T, Y} | {C, D} in G[under A,B]). -/
def W_1 : Crit 6 := (.dsep ⟨[], [2, 3]⟩ [2, 3] [0, 1] [4, 5])

/-- Its criterion: false. -/
def C_1 : Crit 6 := .ff

/-- Its removals: false; false; (({T, Y} ⊥ {E} | {A, B, C, D} in G[bar A,B]) ∨ (for some part F of B: (({E} ⊥ {A} | {C} in G[under A]) ∧ ¬(F ∈ An(C) in G[bar A]) ∧ ({E} ⊥ {B, F} | {C, A} in G[bar A,F]) ∧ ({E} ⊥ {D} | {C, A, B, F} in G[bar A,B,F])))); (({T, Y} ⊥ {E} | {A, B, C, D} in G[bar A,B]) ∨ (for some part F of A: (({E} ⊥ {B} | {D} in G[under B]) ∧ ¬(F ∈ An(D) in G[bar B]) ∧ ({E} ⊥ {A, F} | {D, B} in G[bar B,F]) ∧ ({E} ⊥ {C} | {D, B, A, F} in G[bar B,A,F])))). -/
def D_1 : Fin 4 → GraphCond 7 := ![(Crit.sets (.ff : Crit 7)),
  (Crit.sets (.ff : Crit 7)),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3], []⟩ [0, 1] [6] [2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 1 (.and (.dsep ⟨[], [2]⟩ [6] [2] [4]) (.and (.not (.anc ⟨[2], []⟩ 7 4)) (.and (.dsep ⟨[2, 7], []⟩ [6] [3, 7] [4, 2]) (.dsep ⟨[2, 3, 7], []⟩ [6] [5] [4, 2, 3, 7])))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3], []⟩ [0, 1] [6] [2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], [3]⟩ [6] [3] [5]) (.and (.not (.anc ⟨[3], []⟩ 7 5)) (.and (.dsep ⟨[3, 7], []⟩ [6] [2, 7] [5, 3]) (.dsep ⟨[3, 2, 7], []⟩ [6] [4] [5, 3, 2, 7]))))))]

/-- A step to the same ratio, with the parts of a and b: true. -/
def W_1_1 : Crit 8 := .tt

/-- Its criterion: false. -/
def C_1_1 : Crit 8 := .ff

/-- Its removals: false; false; false; false; false; false. -/
def D_1_1 : Fin 6 → Crit 9 := ![.ff, .ff, .ff, .ff, .ff, .ff]

/-- A step to P(y | c, d, do(a, b, t)) averaged over P(a, c) P(b, d): (({T} ⊥ {Y} | {A, B, C, D, E, F, G, H} in G[bar A,B,E,F; under T]) ∧ ({T} ⊥ {A, B, C, D} | {E, F, G, H} in G[bar A,B,E,F]) ∧ ({Y} ⊥ {E, F, G, H} | {A, B, C, D, T} in G[bar A,B,E,F,T]) ∧ ({A, C} ⊥ {E, G} | {} in G) ∧ ({B, D} ⊥ {F, H} | {} in G)). -/
def W_1_1_1 : Crit 10 := (.and (.dsep ⟨[2, 3, 6, 7], [0]⟩ [0] [1] [2, 3, 4, 5, 6, 7, 8, 9]) (.and (.dsep ⟨[2, 3, 6, 7], []⟩ [0] [2, 3, 4, 5] [6, 7, 8, 9]) (.and (.dsep ⟨[2, 3, 6, 7, 0], []⟩ [1] [6, 7, 8, 9] [2, 3, 4, 5, 0]) (.and (.dsep ⟨[], []⟩ [2, 4] [6, 8] []) (.dsep ⟨[], []⟩ [3, 5] [7, 9] [])))))

/-- Its criterion: (¬(A ∈ An(A) in G) ∧ ¬(B ∈ An(B) in G) ∧ ¬(C ∈ An(C) in G) ∧ ¬(D ∈ An(D) in G)). -/
def C_1_1_1 : Crit 6 := (.and (.not (.anc ⟨[], []⟩ 2 2)) (.and (.not (.anc ⟨[], []⟩ 3 3)) (.and (.not (.anc ⟨[], []⟩ 4 4)) (.not (.anc ⟨[], []⟩ 5 5)))))

/-- Its removals: (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ ((¬(E ∈ An(C) in G) ∧ ¬(E ∈ An(D) in G)) ∧ ({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T,E]))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ ((¬(E ∈ An(C) in G) ∧ ¬(E ∈ An(D) in G)) ∧ ({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T,E]))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ (for some part F of B: (({E} ⊥ {A} | {C} in G[under A]) ∧ ¬(F ∈ An(C) in G[bar A]) ∧ ({E} ⊥ {B, F} | {C, A} in G[bar A,F]) ∧ ((¬(T ∈ An(C) in G[bar A,B,F]) ∧ ({E} ⊥ {T} | {C, A, B, F} in G[bar A,B,F,T])) ∨ ({E} ⊥ {T} | {C, A, B, F} in G[bar A,B,F])) ∧ ({E} ⊥ {D} | {C, A, B, F, T} in G[bar A,B,F,T])))); (({Y} ⊥ {E} | {T, A, B, C, D} in G[bar A,B,T]) ∨ (for some part F of A: (({E} ⊥ {B} | {D} in G[under B]) ∧ ¬(F ∈ An(D) in G[bar B]) ∧ ({E} ⊥ {A, F} | {D, B} in G[bar B,F]) ∧ ((¬(T ∈ An(D) in G[bar B,A,F]) ∧ ({E} ⊥ {T} | {D, B, A, F} in G[bar B,A,F,T])) ∨ ({E} ⊥ {T} | {D, B, A, F} in G[bar B,A,F])) ∧ ({E} ⊥ {C} | {D, B, A, F, T} in G[bar B,A,F,T])))). -/
def D_1_1_1 : Fin 4 → GraphCond 7 := ![(GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 6 4)) (.not (.anc ⟨[], []⟩ 6 5))) (.dsep ⟨[2, 3, 0, 6], []⟩ [1] [6] [0, 2, 3, 4, 5])) : Crit 7))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (Crit.sets ((.and (.and (.not (.anc ⟨[], []⟩ 6 4)) (.not (.anc ⟨[], []⟩ 6 5))) (.dsep ⟨[2, 3, 0, 6], []⟩ [1] [6] [0, 2, 3, 4, 5])) : Crit 7))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 1 (.and (.dsep ⟨[], [2]⟩ [6] [2] [4]) (.and (.not (.anc ⟨[2], []⟩ 7 4)) (.and (.dsep ⟨[2, 7], []⟩ [6] [3, 7] [4, 2]) (.and (.or (.and (.not (.anc ⟨[2, 3, 7], []⟩ 0 4)) (.dsep ⟨[2, 3, 7, 0], []⟩ [6] [0] [4, 2, 3, 7])) (.dsep ⟨[2, 3, 7], []⟩ [6] [0] [4, 2, 3, 7])) (.dsep ⟨[2, 3, 7, 0], []⟩ [6] [5] [4, 2, 3, 7, 0]))))))),
  (GraphCond.or (Crit.sets ((.dsep ⟨[2, 3, 0], []⟩ [1] [6] [0, 2, 3, 4, 5]) : Crit 7))
    (GraphCond.somePart 0 (.and (.dsep ⟨[], [3]⟩ [6] [3] [5]) (.and (.not (.anc ⟨[3], []⟩ 7 5)) (.and (.dsep ⟨[3, 7], []⟩ [6] [2, 7] [5, 3]) (.and (.or (.and (.not (.anc ⟨[3, 2, 7], []⟩ 0 5)) (.dsep ⟨[3, 2, 7, 0], []⟩ [6] [0] [5, 3, 2, 7])) (.dsep ⟨[3, 2, 7], []⟩ [6] [0] [5, 3, 2, 7])) (.dsep ⟨[3, 2, 7, 0], []⟩ [6] [4] [5, 3, 2, 7, 0])))))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_1_1 : GraphCond 8 := GraphCond.Pruned
  (GraphCond.or C_1_1.sets
    (GraphCond.viaTwo 2 3 W_1_1_1 ![[0], [1], [2, 6], [3, 7], [4], [5]] (GraphCond.PrunedBy C_1_1_1.sets D_1_1_1))) D_1_1

/-- After removals, the criterion or one of the steps holds. -/
def H_1 : GraphCond 6 := GraphCond.PrunedBy
  (GraphCond.or C_1.sets
    (GraphCond.viaTwo 0 1 W_1_1 ![[0], [1], [2], [3], [4], [5], [6], [7]] H_1_1)) D_1

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3], [4], [5]] H_1)) D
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
theorem restrictDir {G' : Graph ι} {X' Y' S' : Finset ι}
    (h : DSepDir G X Y S) (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hs : S ⊆ S')
    (hm : ∀ i j, i ∉ S' → j ∉ S' →
      moralAdj G' (ancestors G' (X' ∪ Y' ∪ S')) i j →
      moralAdj G (ancestors G (X ∪ Y ∪ S)) i j) :
    DSepDir G' X' Y' S' := by
  let L := addNeighbours G' (ancestors G' (X' ∪ Y' ∪ S')) S'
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
  refine ⟨restrictDir (G' := G) h.1 Subset.rfl hb hs (fun i j _ _ => hm i j),
    restrictDir (G' := G) h.2 hb Subset.rfl hs ?_⟩
  rw [union_comm B' A, union_comm B A]
  exact fun i j _ _ => hm i j

theorem sepFirst (h : DSep G Y (A ∪ B) S) : DSep G Y A S :=
  sepPart h subset_union_left Subset.rfl (union_subset_union subset_union_left Subset.rfl)

theorem sepRootDir (h : DSepDir (bar G T) Y B S) :
    DSepDir (bar G T) Y B (T ∪ S) := by
  refine restrictDir (G' := bar G T) h Subset.rfl Subset.rfl subset_union_right ?_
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

end
noncomputable section
set_option maxHeartbeats 800000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}
variable {A B S U Z X Y T J K : Finset ι}

-- Deleting arrows preserves both directions of separation.
theorem sepDirSub {G' : Graph ι} (hg : G'.Sub G) (h : DSepDir G X Y S) :
    DSepDir G' X Y S := by
  let N := ancestors G (X ∪ Y ∪ S)
  let N' := ancestors G' (X ∪ Y ∪ S)
  have sub : N' ⊆ N := parentClosure_mono hg (X ∪ Y ∪ S) (Fintype.card ι)
  have edge {i j : ι} (e : moralAdj G' N' i j) : moralAdj G N i j := by
    obtain ⟨hi,hj,e⟩ := e
    refine ⟨sub hi, sub hj, ?_⟩
    rcases e with e | e | ⟨c,hc,ei,ej⟩
    · exact Or.inl (hg i e)
    · exact Or.inr (Or.inl (hg j e))
    · exact Or.inr (Or.inr ⟨c,sub hc,hg c ei,hg c ej⟩)
  exact restrictDir h Subset.rfl Subset.rfl Subset.rfl (fun i j _ _ => edge)

theorem sepUnder (h : DSep G Y X S) : DSep (under G X) Y X S := by
  have sub : (under G X).Sub G := fun _ => sdiff_subset
  exact ⟨sepDirSub sub h.1, sepDirSub sub h.2⟩

variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- If an observation can be discarded, Rule 2 first lets us
-- replace the corresponding action by that observation.
theorem irrelevant_action (hty : Disjoint T Y) (htx : Disjoint T X)
    (hts : Disjoint T S) (hyx : Disjoint Y X) (hys : Disjoint Y S)
    (hxs : Disjoint X S) (hs : DSep (bar G T) Y X (T ∪ S)) :
    act M T Y S = act M (T ∪ X) Y S :=
  (act_obs M dc hG hty htx hts hyx hys hxs hs).symm.trans
    (act_exchange M dc hG hty htx hts hyx hys hxs (sepUnder hs))


end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}
variable {A B C D E X U T Y : Finset ι}
variable (M : Model G V)

def value (X U A B C D : Finset ι) : Fn V :=
  av M (A ∪ C) ∅ (av M (B ∪ D) ∅ (act M (A ∪ B ∪ X) U (C ∪ D)))

theorem value_swap (X U A B C D : Finset ι)
    (h : Disjoint (A ∪ C) (B ∪ D)) :
    value M X U A B C D = value M X U B A D C := by
  unfold value
  rw [av_comm0 M h, union_comm A B, union_comm C D]

theorem value_context
    (he : Disjoint E (A ∪ (B ∪ (C ∪ (D ∪ (X ∪ U))))))
    (hb : Disjoint (B ∪ D) (A ∪ C))
    (hw : P M E (A ∪ C) = act M (A ∪ B ∪ X) E (C ∪ D)) :
    value M X U A B (C ∪ E) D = value M X U A B C D := by
  have ea : A ∪ (C ∪ E) = (A ∪ C) ∪ E := by ac_rfl
  have ec : (C ∪ E) ∪ D = E ∪ (C ∪ D) := by ac_rfl
  have h := he
  simp only [disjoint_union_right] at h
  unfold value
  rw [ea, ec, av_split0 M (jd h.1.symm h.2.2.1.symm),
    av_comm M (A := E) (B := B ∪ D) (S := ∅) (Z := A ∪ C)
      (de (dj h.2.1 h.2.2.2.1)) (by simpa using jd (dj h.2.1.symm (disjoint_union_left.mp hb).1) (dj h.2.2.2.1.symm (disjoint_union_left.mp hb).2)),
    av_act M (dj (dj h.1 h.2.1) h.2.2.2.2.1) (dj h.2.2.2.2.2 (dj h.2.2.1 h.2.2.2.1)) hw]

theorem value_action
    (he : Disjoint E (A ∪ (B ∪ (C ∪ (D ∪ (X ∪ U))))))
    (hk : act M ((A ∪ E) ∪ B ∪ X) U (C ∪ D) = act M (A ∪ B ∪ X) U (C ∪ D)) :
    value M X U (A ∪ E) B C D = value M X U A B C D := by
  have h := he
  simp only [disjoint_union_right] at h
  unfold value
  rw [hk, show (A ∪ E) ∪ C = (A ∪ C) ∪ E by ac_rfl,
    av_split0 M (jd h.1.symm h.2.2.1.symm),
    av_const M (dj h.1 h.2.2.1)
      (av_free M (de (dj h.2.1 h.2.2.2.1))
        (act_free M (dj (dj h.1 h.2.1) h.2.2.2.2.1)
          (dj h.2.2.2.2.2 (dj h.2.2.1 h.2.2.2.1))))]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem partWeight {F : Finset ι}
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hEF : Disjoint E F)
    (hEC : Disjoint E C) (hED : Disjoint E D)
    (hAB : Disjoint A B) (hAF : Disjoint A F) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hBF : Disjoint B F) (hBC : Disjoint B C)
    (hBD : Disjoint B D) (hFC : Disjoint F C) (hFD : Disjoint F D)
    (hCD : Disjoint C D)
    (h₁ : DSep (under G A) E A C)
    (hn : ¬ ∃ i ∈ F, i ∈ ancestors (bar G A) C)
    (h₂ : DSep (bar G (A ∪ F)) E (B ∪ F) (C ∪ A))
    (h₃ : DSep (bar G (A ∪ B ∪ F)) E D (C ∪ A ∪ B ∪ F)) :
    P M E (A ∪ C) = act M (A ∪ B ∪ F) E (C ∪ D) := by
  have e₁ := exchange M dc hG h₁ hEA hEC hAC
  have e₂ := act_drop M dc hG hEA.symm hAF hAC hEF hEC hFC hn
    (by rw [union_comm F A]; exact sepFirst (A := F) (B := B) (by simpa only [union_comm B F, union_comm C A] using h₂))
  have s₂ : DSep (bar G (A ∪ F)) E B ((A ∪ F) ∪ C) := by
    exact sepPart h₂ subset_union_left (by intro i hi; simp only [mem_union] at hi ⊢; tauto)
      (by intro i hi; simp only [mem_union] at hi ⊢; tauto)
  have e₃ := irrelevant_action M dc hG (jd hEA.symm hEF.symm)
    (jd hAB hBF.symm) (jd hAC hFC) hEB hEC hBC s₂
  have e₄ := act_obs M dc hG (jd (jd hEA.symm hEB.symm) hEF.symm)
    (jd (jd hAD hBD) hFD) (jd (jd hAC hBC) hFC) hED hEC hCD.symm
    (by simpa only [show C ∪ A ∪ B ∪ F = (A ∪ B ∪ F) ∪ C by ac_rfl] using h₃)
  rw [union_comm D C] at e₄
  rw [e₁, ← e₂, union_comm F A, e₃, show (A ∪ F) ∪ B = A ∪ B ∪ F by ac_rfl, ← e₄]

end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D E X U T S : Finset ι}
variable (M : Model G V)

theorem value_contextIgnore
    (he : Disjoint E (A ∪ (B ∪ (C ∪ (D ∪ (X ∪ U))))))
    (hk : act M (A ∪ B ∪ X) U (E ∪ (C ∪ D)) = act M (A ∪ B ∪ X) U (C ∪ D)) :
    value M X U A B (C ∪ E) D = value M X U A B C D := by
  have h := he
  simp only [disjoint_union_right] at h
  unfold value
  rw [show (C ∪ E) ∪ D = E ∪ (C ∪ D) by ac_rfl, hk,
    show A ∪ (C ∪ E) = (A ∪ C) ∪ E by ac_rfl,
    av_split0 M (jd h.1.symm h.2.2.1.symm),
    av_const M (dj h.1 h.2.2.1)
      (av_free M (de (dj h.2.1 h.2.2.2.1))
        (act_free M (dj (dj h.1 h.2.1) h.2.2.2.2.1)
          (dj h.2.2.2.2.2 (dj h.2.2.1 h.2.2.2.1))))]

private def randomized (A : Finset ι) (x : ∀ i, V i) : Model (bar G A) V where
  cpt i w := if i ∈ A then M.cpt i x else M.cpt i w
  local_ i w w' e := by
    by_cases h : i ∈ A
    · simp [h]
    · simp only [ite_eq_right h]
      exact M.local_ i w w' (by simpa [bar,h] using e)
  pos i w v := by split <;> exact M.pos _ _ _
  norm i w := by split <;> exact M.norm _ _

private theorem randomized_do (A X : Finset ι) (x z : ∀ i, V i) :
    (randomized M A x).doJoint (A ∪ X) z = M.doJoint (A ∪ X) z := by
  funext w
  unfold Model.doJoint
  split
  · apply prod_congr rfl
    intro i hi
    have hit : i ∉ A := fun h => (mem_sdiff.mp hi).2 (mem_union_left _ h)
    simp [randomized,hit]
  · rfl

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem action_free_subset
    (hAU : Disjoint A U) (hAX : Disjoint A X) (hAS : Disjoint A S)
    (hXU : Disjoint X U) (hXS : Disjoint X S) (hUS : Disjoint U S)
    (hs : DSep (bar G (A ∪ X)) U A (X ∪ S)) :
    Free A (act M (A ∪ X) U S) := by
  intro x z hz
  let N := randomized M A x
  have hk : Acyclic (bar G A) := by
    obtain ⟨r,hr⟩ := hG
    exact ⟨r,fun i j hj => hr i j (barSub G A i hj)⟩
  have cut : bar (bar (bar G A) X) (A \ ancestors (bar (bar G A) X) S) =
      bar G (A ∪ X) := by
    funext i
    by_cases ha : i ∈ A <;> by_cases hx : i ∈ X <;> simp [bar, ha, hx]
  have eq : act M (A ∪ X) U S = act N X U S := by
    funext w
    have e := dc.rule3 (bar G A) hk N X U A S w w (fun _ _ => rfl)
      hXU hAX.symm hXS hAU.symm hUS hAS (by rw [cut]; exact hs)
    rw [union_comm X A, randomized_do M A X x w] at e
    exact e
  rw [eq]
  exact act_free N hAX (dj hAU hAS) x z hz

end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)
private theorem bind_remove {k : ℕ} {R : Fin (k+2) → Finset (Fin n)}
    (h : Binding R t y) (i : Fin k) (v : Fin n) : Binding (remove R i v) t y := by
  have sub (j) : remove R i v j ⊆ R j := by
    unfold remove
    by_cases e : j = i.succ.succ
    · subst j; rw [Function.update_self]; exact sdiff_subset
    · rw [Function.update_of_ne e]
  constructor
  · rw [remove, Function.update_of_ne (Fin.succ_ne_zero _).symm, h.treatment]
  · rw [remove, Function.update_of_ne (show (1 : Fin (k+2)) ≠ i.succ.succ from fun e => Fin.succ_ne_zero i (Fin.succ_inj.mp e.symm)), h.outcome]
  · exact fun a b e => disjoint_of_subset_left (sub a)
      (disjoint_of_subset_right (sub b) (h.disjoint a b e))

private theorem empty_of_not_anc {S : Finset (Fin n)}
    (h : ¬ ∃ i ∈ S, i ∈ ancestors G S) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  apply h
  refine ⟨i, hi, ?_⟩
  unfold ancestors
  induction Fintype.card (Fin n) with
  | zero => exact hi
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact mem_union_left _ ih

private theorem bind_split {k : ℕ} {Q : Fin (k + 2) → Finset (Fin n)}
    (h : Binding Q t y) (i : Fin k) {J : Finset (Fin n)} (hj : J ⊆ Q i.succ.succ) :
    Binding (isolateSet Q i J) t y := by
  let Q' := Function.update Q i.succ.succ (Q i.succ.succ \ J)
  have old (a : Fin (k+2)) : isolateSet Q i J a.castSucc = Q' a := by
    unfold isolateSet
    rw [Fin.snoc_castSucc]
  have new : isolateSet Q i J (Fin.last (k+2)) = J := by
    unfold isolateSet
    rw [Fin.snoc_last]
  have sub (a) : Q' a ⊆ Q a := by
    unfold Q'
    by_cases e : a = i.succ.succ
    · subst a; rw [Function.update_self]; exact sdiff_subset
    · rw [Function.update_of_ne e]
  have sep (a) : Disjoint (Q' a) J := by
    unfold Q'
    by_cases e : a = i.succ.succ
    · subst a; rw [Function.update_self]; exact sdiff_disjoint
    · rw [Function.update_of_ne e]
      exact disjoint_of_subset_right hj (h.disjoint _ _ e)
  constructor
  · refine (old 0).trans ?_
    unfold Q'
    rw [Function.update_of_ne (Fin.succ_ne_zero _).symm, h.treatment]
  · refine (old 1).trans ?_
    unfold Q'
    rw [Function.update_of_ne (show (1 : Fin (k+2)) ≠ i.succ.succ from
      fun e => Fin.succ_ne_zero i (Fin.succ_inj.mp e.symm)), h.outcome]
  · intro a b
    refine Fin.lastCases ?_ (fun j => ?_) a
    · refine Fin.lastCases ?_ (fun l => ?_) b
      · exact fun h => (h rfl).elim
      · intro _
        rw [new, old]
        exact (sep l).symm
    · refine Fin.lastCases ?_ (fun l => ?_) b
      · intro _
        rw [new, old]
        exact sep j
      · intro he
        rw [old, old]
        exact disjoint_of_subset_left (sub j) (disjoint_of_subset_right (sub l)
          (h.disjoint j l (fun e => he (congrArg Fin.castSucc e))))

end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n k : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

private theorem bind_isolate {R : Fin (k+2) → Finset (Fin n)}
    (h : Binding R t y) {i : Fin k} {v : Fin n} (hv : v ∈ R i.succ.succ) :
    Binding (isolateRole R i v) t y :=
  bind_split h i (singleton_subset_iff.mpr hv)

include hG in
private theorem deep_base {R : Fin 6 → Finset (Fin n)}
    (hr : Binding R t y) (hc : C_1_1_1.HoldsSets G R) :
    value M {t} {y} (R 2) (R 3) (R 4) (R 5) = M.effect t y := by
  simp only [C_1_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_nil,
    biUnion_empty, bar_empty, under_empty] at hc
  rw [empty_of_not_anc hc.1, empty_of_not_anc hc.2.1,
    empty_of_not_anc hc.2.2.1, empty_of_not_anc hc.2.2.2]
  simp only [value, empty_union, av_empty]
  funext x
  exact (M.effect_eq_cond hG t y x).symm

end

noncomputable section
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D E X U : Finset ι}
variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem value_action_rule
    (he : Disjoint E (A ∪ (B ∪ (C ∪ (D ∪ (X ∪ U))))))
    (hiU : Disjoint (A ∪ B ∪ X) U) (hiS : Disjoint (A ∪ B ∪ X) (C ∪ D))
    (huS : Disjoint U (C ∪ D))
    (hc : DSep (bar G (A ∪ B ∪ X)) U E ((A ∪ B ∪ X) ∪ (C ∪ D)) ∨
      ((¬ ∃ i ∈ E, i ∈ ancestors G C) ∧ (¬ ∃ i ∈ E, i ∈ ancestors G D)) ∧
      DSep (bar G (E ∪ (A ∪ B ∪ X))) U E ((A ∪ B ∪ X) ∪ (C ∪ D))) :
    value M X U (A ∪ E) B C D = value M X U A B C D := by
  apply value_action M he
  have h := he
  simp only [disjoint_union_right] at h
  have hei := dj (dj h.1 h.2.1) h.2.2.2.2.1
  have hes := dj h.2.2.1 h.2.2.2.1
  rw [show (A ∪ E) ∪ B ∪ X = E ∪ (A ∪ B ∪ X) by ac_rfl]
  rcases hc with hs | ⟨⟨hnc,hnd⟩,hs⟩
  · rw [union_comm E]
    exact (irrelevant_action M dc hG hiU hei.symm hiS h.2.2.2.2.2.symm huS hes hs).symm
  · exact act_drop M dc hG hiU hei.symm hiS h.2.2.2.2.2.symm huS hes
      (noAncBar (noAncUnion hnc hnd) _) hs

theorem value_context_rule
    (he : Disjoint E (A ∪ (B ∪ (C ∪ (D ∪ (X ∪ U))))))
    (hb : Disjoint (B ∪ D) (A ∪ C))
    (hiU : Disjoint (A ∪ B ∪ X) U) (hiS : Disjoint (A ∪ B ∪ X) (C ∪ D))
    (huS : Disjoint U (C ∪ D))
    (hc : DSep (bar G (A ∪ B ∪ X)) U E ((A ∪ B ∪ X) ∪ (C ∪ D)) ∨
      P M E (A ∪ C) = act M (A ∪ B ∪ X) E (C ∪ D)) :
    value M X U A B (C ∪ E) D = value M X U A B C D := by
  rcases hc with hs | hw
  · apply value_contextIgnore M he
    have h := he
    simp only [disjoint_union_right] at h
    exact act_obs M dc hG hiU (dj (dj h.1 h.2.1) h.2.2.2.2.1).symm hiS
      h.2.2.2.2.2.symm huS (dj h.2.2.1 h.2.2.2.1) hs
  · exact value_context M he hb hw

end

noncomputable section
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D E F T : Finset ι}
variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem partWeightCore
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hEF : Disjoint E F)
    (hEC : Disjoint E C) (hAB : Disjoint A B) (hAF : Disjoint A F)
    (hAC : Disjoint A C) (hBF : Disjoint B F) (hBC : Disjoint B C)
    (hFC : Disjoint F C)
    (h₁ : DSep (under G A) E A C)
    (hn : ¬ ∃ i ∈ F, i ∈ ancestors (bar G A) C)
    (h₂ : DSep (bar G (A ∪ F)) E (B ∪ F) (C ∪ A)) :
    P M E (A ∪ C) = act M (A ∪ B ∪ F) E C := by
  have e₁ := exchange M dc hG h₁ hEA hEC hAC
  have e₂ := act_drop M dc hG hEA.symm hAF hAC hEF hEC hFC hn
    (by rw [union_comm F A]; exact sepFirst (A := F) (B := B) (by simpa only [union_comm B F, union_comm C A] using h₂))
  have s₂ : DSep (bar G (A ∪ F)) E B ((A ∪ F) ∪ C) := by
    exact sepPart h₂ subset_union_left (by intro i hi; simp only [mem_union] at hi ⊢; tauto)
      (by intro i hi; simp only [mem_union] at hi ⊢; tauto)
  have e₃ := irrelevant_action M dc hG (jd hEA.symm hEF.symm)
    (jd hAB hBF.symm) (jd hAC hFC) hEB hEC hBC s₂
  rw [e₁, ← e₂, union_comm F A, e₃, show (A ∪ F) ∪ B = A ∪ B ∪ F by ac_rfl]

theorem partWeightPost
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hEF : Disjoint E F)
    (hEC : Disjoint E C) (hED : Disjoint E D) (hET : Disjoint E T)
    (hAB : Disjoint A B) (hAF : Disjoint A F) (hAC : Disjoint A C)
    (hAD : Disjoint A D) (hAT : Disjoint A T)
    (hBF : Disjoint B F) (hBC : Disjoint B C) (hBD : Disjoint B D)
    (hBT : Disjoint B T) (hFC : Disjoint F C) (hFD : Disjoint F D)
    (hFT : Disjoint F T) (hCD : Disjoint C D) (hCT : Disjoint C T)
    (hDT : Disjoint D T)
    (h₁ : DSep (under G A) E A C)
    (hn : ¬ ∃ i ∈ F, i ∈ ancestors (bar G A) C)
    (h₂ : DSep (bar G (A ∪ F)) E (B ∪ F) (C ∪ A))
    (ht : ((¬ ∃ i ∈ T, i ∈ ancestors (bar G (A ∪ B ∪ F)) C) ∧
      DSep (bar G (A ∪ B ∪ F ∪ T)) E T (C ∪ A ∪ B ∪ F)) ∨
      DSep (bar G (A ∪ B ∪ F)) E T (C ∪ A ∪ B ∪ F))
    (h₃ : DSep (bar G (A ∪ B ∪ F ∪ T)) E D (C ∪ A ∪ B ∪ F ∪ T)) :
    P M E (A ∪ C) = act M (A ∪ (B ∪ F) ∪ T) E (C ∪ D) := by
  have e₁ := partWeightCore M dc hG hEA hEB hEF hEC hAB hAF hAC hBF hBC hFC h₁ hn h₂
  have e₂ : act M (A ∪ B ∪ F) E C = act M (A ∪ B ∪ F ∪ T) E C := by
    have hIE := jd (jd hEA.symm hEB.symm) hEF.symm
    have hIT := jd (jd hAT hBT) hFT
    have hIC := jd (jd hAC hBC) hFC
    rcases ht with ⟨hnt,hst⟩ | hst
    · rw [union_comm (A ∪ B ∪ F) T]
      exact (act_drop M dc hG hIE hIT hIC hET hEC hCT.symm hnt
        (by simpa only [union_comm T (A ∪ B ∪ F), show C ∪ A ∪ B ∪ F = (A ∪ B ∪ F) ∪ C by ac_rfl] using hst)).symm
    · exact irrelevant_action M dc hG hIE hIT hIC hET hEC hCT.symm
        (by simpa only [show C ∪ A ∪ B ∪ F = (A ∪ B ∪ F) ∪ C by ac_rfl] using hst)
  have e₃ := act_obs M dc hG (jd (jd (jd hEA.symm hEB.symm) hEF.symm) hET.symm)
    (jd (jd (jd hAD hBD) hFD) hDT.symm)
    (jd (jd (jd hAC hBC) hFC) hCT.symm) hED hEC hCD.symm
    (by simpa only [show C ∪ A ∪ B ∪ F ∪ T = (A ∪ B ∪ F ∪ T) ∪ C by ac_rfl] using h₃)
  rw [union_comm D C] at e₃
  rw [e₁,e₂,← e₃, show A ∪ (B ∪ F) ∪ T = A ∪ B ∪ F ∪ T by ac_rfl]

end

noncomputable section
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B E U T Y : Finset ι}
variable (M : Model G V)

def qObs (U A B : Finset ι) : Fn V := av M A ∅ (av M B ∅ (P M U (A ∪ B)))

theorem qObs_total (hAB : Disjoint A B) (U : Finset ι) :
    qObs M U A B = total (A ∪ B) (P M A ∅ * (P M B ∅ * P M U (A ∪ B))) := by
  unfold qObs av
  rw [← total_mul (Pfree M (by simpa using hAB.symm)), ← total_union hAB]

theorem qObs_swap (hAB : Disjoint A B) (U : Finset ι) :
    qObs M U A B = qObs M U B A := by
  unfold qObs
  rw [av_comm0 M hAB, union_comm A B]

theorem qObs_pos (U A B : Finset ι) (x : ∀ i, V i) : 0 < qObs M U A B x :=
  av_pos M _ _ (av_pos M _ _ (Ppos M _ _)) x

theorem total_qObs (hYT : Disjoint Y T) (hYA : Disjoint Y A) (hYB : Disjoint Y B) :
    total Y (qObs M (T ∪ Y) A B) = qObs M T A B := by
  unfold qObs av
  rw [total_comm hYA, total_mul (Pfree M (de hYA)),
    total_comm hYB, total_mul (Pfree M (de hYB))]
  simp only [P]
  rw [union_comm T Y, total_cond M.joint (dj hYT (dj hYA hYB))]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem qObs_drop
    (hEA : Disjoint E A) (hEB : Disjoint E B) (hEU : Disjoint E U)
    (hAB : Disjoint A B) (hUA : Disjoint U A) (hUB : Disjoint U B)
    (hc : DSep G U E (A ∪ B) ∨ DSep G E B A) :
    qObs M U (A ∪ E) B = qObs M U A B := by
  unfold qObs
  rw [av_split0 M hEA.symm, show (A ∪ E) ∪ B = E ∪ (B ∪ A) by ac_rfl,
    av_comm M (A := E) (B := B) (Z := A) (S := ∅) (de hEB) (by simpa using dj hEB.symm hAB.symm),
    collapse M dc hG (dj hEU (dj hEB hEA)) (dj hUB hUA) hAB.symm
      (by simpa only [union_comm A B] using hc), union_comm B A]

end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

private theorem eval_F {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y) :
    (F.bindSets R).eval M.joint =
      qObs M ({t} ∪ {y}) (R 2) (R 3) / qObs M {t} (R 2) (R 3) := by
  have hab := hr.disjoint 2 3 (by decide)
  have hya : Disjoint ({y} : Finset (Fin n)) (R 2) := by
    rw [← hr.outcome]; exact hr.disjoint 1 2 (by decide)
  have hyb : Disjoint ({y} : Finset (Fin n)) (R 3) := by
    rw [← hr.outcome]; exact hr.disjoint 1 3 (by decide)
  have hyt : Disjoint ({y} : Finset (Fin n)) {t} := by
    rw [← hr.treatment, ← hr.outcome]; exact hr.disjoint 1 0 (by decide)
  have num : (SetFormula.sum (R 2 ∪ R 3)
      (.mul (.prob (R 2) ∅) (.mul (.prob (R 3) ∅)
      (.mul (.prob {t} (R 2 ∪ R 3)) (.prob {y} ({t} ∪ (R 2 ∪ R 3))))))).eval M.joint =
      qObs M ({t} ∪ {y}) (R 2) (R 3) := by
    rw [qObs_total M hab]
    funext x
    simp only [SetFormula.eval, total, off, P, Pi.mul_apply]
    apply sum_congr rfl
    intro z hz
    rw [chain _ _ _ _ z (obs_pos M _ _)]
  have den : (SetFormula.sum ({y} ∪ (R 2 ∪ R 3))
      (.mul (.prob (R 2) ∅) (.mul (.prob (R 3) ∅)
      (.mul (.prob {t} (R 2 ∪ R 3)) (.prob {y} ({t} ∪ (R 2 ∪ R 3))))))).eval M.joint =
      qObs M {t} (R 2) (R 3) := by
    rw [← total_qObs M hyt hya hyb, ← num]
    change total ({y} ∪ (R 2 ∪ R 3)) _ = total {y} (total (R 2 ∪ R 3) _)
    exact total_union (dj hya hyb) _
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    biUnion_empty, union_empty, hr.treatment, hr.outcome]
  funext x
  change _ / _ = _
  rw [congrFun num x, congrFun den x]
  rfl

include dc hG in
private theorem outer_remove {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (U : Finset (Fin n)) (hu : U ⊆ {t} ∪ {y}) :
    qObs M U (R 2) (R 3) = qObs M U (remove R i v 2) (remove R i v 3) := by
  have hP := bind_isolate hr hv
  have d := hP.disjoint
  have hU (j : Fin 5) (hj : j ≠ 0) (hj' : j ≠ 1) : Disjoint U (isolateRole R i v j) := by
    apply disjoint_of_subset_left hu
    rw [disjoint_union_left, ← hP.treatment, ← hP.outcome]
    exact ⟨d 0 j hj.symm, d 1 j hj'.symm⟩
  have hs : DSep G U {v} (remove R i v 2 ∪ remove R i v 3) ∨
      DSep G (R (if i = 0 then 3 else 2)) {v} (remove R i v i.succ.succ) := by
    have shr (Z S : Finset (Fin n)) (h : DSep G ({t} ∪ {y}) Z S) : DSep G U Z S := by
      exact (sepPart h.symm hu Subset.rfl (union_subset_union hu Subset.rfl)).symm
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    all_goals
      simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Crit.HoldsSets,
        Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
        biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty,
        hP.treatment, hP.outcome] at hd
      exact hd.imp_left (shr _ _)
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change qObs M U (R 2) (R 3) = qObs M U (R 2 \ {v}) (R 3)
    have ea : (R 2 \ {v}) ∪ {v} = R 2 := sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    conv_lhs => rw [← ea]
    apply qObs_drop M dc hG
      (by exact d 4 2 (by decide)) (by exact d 4 3 (by decide))
      (hU 4 (by decide) (by decide)).symm (by exact d 2 3 (by decide))
      (hU 2 (by decide) (by decide)) (hU 3 (by decide) (by decide))
    exact hs.imp_right DSep.symm
  · change qObs M U (R 2) (R 3) = qObs M U (R 2) (R 3 \ {v})
    rw [qObs_swap M (hr.disjoint 2 3 (by decide)),
      qObs_swap M (disjoint_of_subset_right sdiff_subset (hr.disjoint 2 3 (by decide)))]
    have ea : (R 3 \ {v}) ∪ {v} = R 3 := sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    conv_lhs => rw [← ea]
    apply qObs_drop M dc hG
      (by exact d 4 3 (by decide)) (by exact d 4 2 (by decide))
      (hU 4 (by decide) (by decide)).symm (by exact d 3 2 (by decide))
      (hU 3 (by decide) (by decide)) (hU 2 (by decide) (by decide))
    change DSep G U {v} ((R 3 \ {v}) ∪ R 2) ∨ DSep G {v} (R 2) (R 3 \ {v})
    change DSep G U {v} (R 2 ∪ (R 3 \ {v})) ∨ DSep G (R 2) {v} (R 3 \ {v}) at hs
    exact hs.imp (fun h => by simpa only [union_comm] using h) DSep.symm

end

noncomputable section
set_option maxHeartbeats 2000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D U : Finset ι}
variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem qObs_to_value
    (huI : Disjoint U (A ∪ B)) (huS : Disjoint U (C ∪ D))
    (hiS : Disjoint (A ∪ B) (C ∪ D))
    (h : DSep (under G (A ∪ B)) U (A ∪ B) (C ∪ D)) :
    qObs M U (A ∪ C) (B ∪ D) = value M ∅ U A B C D := by
  unfold qObs value
  rw [union_empty, show (A ∪ C) ∪ (B ∪ D) = (A ∪ B) ∪ (C ∪ D) by ac_rfl,
    exchange M dc hG h huI huS hiS]

end

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

private theorem regroup_six (P : Fin 6 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3], [4], [5]] P = P := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by revert i; decide
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

include dc hG in
private theorem outer_step {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (hstep : ∀ (Q : Fin 6 → Finset (Fin n)), Binding Q t y → H_1 n G Q →
      value M ∅ ({t} ∪ {y}) (Q 2) (Q 3) (Q 4) (Q 5) =
        value M ∅ {t} (Q 2) (Q 3) (Q 4) (Q 5) * M.effect t y)
    (hc : GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3], [4], [5]] H_1 n G R) :
    qObs M ({t} ∪ {y}) (R 2) (R 3) = qObs M {t} (R 2) (R 3) * M.effect t y := by
  obtain ⟨S,hS,S',hS',hw,hm⟩ := hc
  let P := isolateSet (isolateSet R 0 S) 1 S'
  have hp : Binding P t y := bind_split (bind_split hr 0 hS) 1 hS'
  change W_1.HoldsSets G P at hw
  change H_1 n G (regroup ![[0],[1],[2],[3],[4],[5]] P) at hm
  rw [regroup_six] at hm
  have ea : P 2 ∪ P 4 = R 2 := by
    change (R 2 \ S) ∪ S = R 2
    exact sdiff_union_of_subset hS
  have eb : P 3 ∪ P 5 = R 3 := by
    change (R 3 \ S') ∪ S' = R 3
    exact sdiff_union_of_subset hS'
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    hp.treatment, hp.outcome] at hw
  have d := hp.disjoint
  have red (U : Finset (Fin n)) (hu : U ⊆ {t} ∪ {y}) :
      qObs M U (R 2) (R 3) = value M ∅ U (P 2) (P 3) (P 4) (P 5) := by
    rw [← ea, ← eb]
    apply qObs_to_value M dc hG
    · apply disjoint_of_subset_left hu
      rw [← hp.treatment, ← hp.outcome]
      exact jd (dj (d 0 2 (by decide)) (d 0 3 (by decide)))
        (dj (d 1 2 (by decide)) (d 1 3 (by decide)))
    · apply disjoint_of_subset_left hu
      rw [← hp.treatment, ← hp.outcome]
      exact jd (dj (d 0 4 (by decide)) (d 0 5 (by decide)))
        (dj (d 1 4 (by decide)) (d 1 5 (by decide)))
    · exact jd (dj (d 2 4 (by decide)) (d 2 5 (by decide)))
        (dj (d 3 4 (by decide)) (d 3 5 (by decide)))
    · exact (sepPart hw hu Subset.rfl (union_subset_union hu Subset.rfl)).symm
  rw [red _ Subset.rfl, red _ subset_union_left]
  exact hstep P hp hm

include dc hG in
theorem outer_pruned {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (hstep : ∀ (Q : Fin 6 → Finset (Fin n)), Binding Q t y → H_1 n G Q →
      value M ∅ ({t} ∪ {y}) (Q 2) (Q 3) (Q 4) (Q 5) =
        value M ∅ {t} (Q 2) (Q 3) (Q 4) (Q 5) * M.effect t y)
    (hc : H n G R) :
    qObs M ({t} ∪ {y}) (R 2) (R 3) = qObs M {t} (R 2) (R 3) * M.effect t y := by
  induction hc with
  | base R hc =>
    rcases hc with hfalse | hs
    · exact hfalse.elim
    · exact outer_step M dc hG hr hstep hs
  | step R i v hv hd _ ih =>
    rw [outer_remove M dc hG hr i v hv hd _ Subset.rfl,
      outer_remove M dc hG hr i v hv hd _ subset_union_left]
    exact ih (bind_remove hr i v)

/-- The remaining proof obligation is precisely the six-role interventional stage. -/
theorem sufficient_of_interventional_stage
    (hstage : DoCalculusAll → ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (Q : Fin 6 → Finset (Fin n)) (t y : Fin n), Binding Q t y → H_1 n G Q →
      ∀ (card : Fin n → ℕ) (M : Model G (fun i => Fin (card i))),
        value M ∅ ({t} ∪ {y}) (Q 2) (Q 3) (Q 4) (Q 5) =
          value M ∅ {t} (Q 2) (Q 3) (Q 4) (Q 5) * M.effect t y) :
    Formula.SetSufficient F H := by
  intro hdo n G hG R t y hr hc card M x
  have hs := outer_pruned M (hdo n card) hG hr
    (fun Q hQ hH => hstage hdo n G hG Q t y hQ hH card M) hc
  rw [congrFun (eval_F M hr) x]
  simp only [Pi.div_apply]
  rw [congrFun hs x]
  exact mul_div_cancel_left₀ _ (qObs_pos M _ _ _ x).ne'

end

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

include dc hG in
private theorem deep_remove {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (i : Fin 4) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : D_1_1_1 i n G (isolateRole R i v)) :
    value M {t} {y} (R 2) (R 3) (R 4) (R 5) =
      value M {t} {y} (remove R i v 2) (remove R i v 3)
        (remove R i v 4) (remove R i v 5) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · let Q := isolateRole R (0 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    change D_1_1_1 0 n G Q at hd
    simp only [D_1_1_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ,
      GraphCond.or, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, under_empty, bar_empty] at hd
    have ea : Q 2 ∪ Q 6 = R 2 := by
      change (R 2 \ {v}) ∪ {v} = R 2
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M {t} {y} (R 2) (R 3) (R 4) (R 5) =
      value M {t} {y} (Q 2) (Q 3) (Q 4) (Q 5)
    conv_lhs => rw [← ea]
    change value M {t} {y} (Q 2 ∪ Q 6) (Q 3) (Q 4) (Q 5) = _
    rw [← hq.treatment, ← hq.outcome]
    apply value_action_rule M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right,
        disjoint_empty_left, disjoint_empty_right]); repeat' first | apply And.intro | (apply d; decide) }
    simpa only [union_assoc, union_left_comm, union_comm] using hd
  · let Q := isolateRole R (1 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    change D_1_1_1 1 n G Q at hd
    simp only [D_1_1_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ,
      GraphCond.or, Crit.sets, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
      union_empty, under_empty, bar_empty] at hd
    have ea : Q 3 ∪ Q 6 = R 3 := by
      change (R 3 \ {v}) ∪ {v} = R 3
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M {t} {y} (R 2) (R 3) (R 4) (R 5) =
      value M {t} {y} (Q 2) (Q 3) (Q 4) (Q 5)
    rw [value_swap M _ _ _ _ _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hr.disjoint 2 3 (by decide), hr.disjoint 4 3 (by decide)⟩,
        ⟨hr.disjoint 2 5 (by decide), hr.disjoint 4 5 (by decide)⟩⟩),
      value_swap M _ _ (Q 2) (Q 3) _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨d 2 3 (by decide), d 4 3 (by decide)⟩,
        ⟨d 2 5 (by decide), d 4 5 (by decide)⟩⟩)]
    conv_lhs => rw [← ea]
    change value M {t} {y} (Q 3 ∪ Q 6) (Q 2) (Q 5) (Q 4) = _
    rw [← hq.treatment, ← hq.outcome]
    apply value_action_rule M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right,
        disjoint_empty_left, disjoint_empty_right]); repeat' first | apply And.intro | (apply d; decide) }
    rcases hd with hs | ⟨⟨h1,h2⟩,hs⟩
    · left; simpa only [union_assoc, union_left_comm, union_comm] using hs
    · right; refine ⟨⟨h2,h1⟩, ?_⟩
      simpa only [union_assoc, union_left_comm, union_comm] using hs
  · let Q := isolateRole R (2 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    change D_1_1_1 2 n G Q at hd
    simp only [D_1_1_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ,
      GraphCond.or, Crit.sets, GraphCond.somePart] at hd
    have ec : Q 4 ∪ Q 6 = R 4 := by
      change (R 4 \ {v}) ∪ {v} = R 4
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M {t} {y} (R 2) (R 3) (R 4) (R 5) =
      value M {t} {y} (Q 2) (Q 3) (Q 4) (Q 5)
    conv_lhs => rw [← ec]
    change value M {t} {y} (Q 2) (Q 3) (Q 4 ∪ Q 6) (Q 5) = _
    rw [← hq.treatment, ← hq.outcome]
    apply value_context_rule M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right,
        disjoint_empty_left, disjoint_empty_right]); repeat' first | apply And.intro | (apply d; decide) }
    rcases hd with hs | ⟨S, hS, hw⟩
    · left
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hs
      simpa only [union_assoc, union_left_comm, union_comm] using hs
    · right
      change S ⊆ Q 3 at hS
      let Qp := isolateSet Q (1 : Fin 5) S
      have hp : Binding Qp t y := bind_split hq _ hS
      have dp := hp.disjoint
      change Crit.HoldsSets G Qp _ at hw
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hw
      have weight : P M (Qp 6) (Qp 2 ∪ Qp 4) =
          act M (Qp 2 ∪ (Qp 3 ∪ Qp 7) ∪ Qp 0) (Qp 6) (Qp 4 ∪ Qp 5) := by
        apply partWeightPost M dc hG
        all_goals
          try { apply dp; decide }
        · simpa only [union_assoc] using hw.1
        · simpa only [union_assoc] using hw.2.1
        · simpa only [union_assoc] using hw.2.2.1
        · simpa only [union_assoc] using hw.2.2.2.1
        · simpa only [union_assoc] using hw.2.2.2.2
      change P M (Q 6) (Q 2 ∪ Q 4) =
        act M (Q 2 ∪ ((Q 3 \ S) ∪ S) ∪ Q 0) (Q 6) (Q 4 ∪ Q 5) at weight
      rw [sdiff_union_of_subset hS] at weight
      exact weight
  · let Q := isolateRole R (3 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    change D_1_1_1 3 n G Q at hd
    simp only [D_1_1_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_succ,
      GraphCond.or, Crit.sets, GraphCond.somePart] at hd
    have ec : Q 5 ∪ Q 6 = R 5 := by
      change (R 5 \ {v}) ∪ {v} = R 5
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M {t} {y} (R 2) (R 3) (R 4) (R 5) =
      value M {t} {y} (Q 2) (Q 3) (Q 4) (Q 5)
    rw [value_swap M _ _ _ _ _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hr.disjoint 2 3 (by decide), hr.disjoint 4 3 (by decide)⟩,
        ⟨hr.disjoint 2 5 (by decide), hr.disjoint 4 5 (by decide)⟩⟩),
      value_swap M _ _ (Q 2) (Q 3) _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨d 2 3 (by decide), d 4 3 (by decide)⟩,
        ⟨d 2 5 (by decide), d 4 5 (by decide)⟩⟩)]
    conv_lhs => rw [← ec]
    change value M {t} {y} (Q 3) (Q 2) (Q 5 ∪ Q 6) (Q 4) = _
    rw [← hq.treatment, ← hq.outcome]
    apply value_context_rule M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right,
        disjoint_empty_left, disjoint_empty_right]); repeat' first | apply And.intro | (apply d; decide) }
    rcases hd with hs | ⟨S, hS, hw⟩
    · left
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hs
      simpa only [union_assoc, union_left_comm, union_comm] using hs
    · right
      change S ⊆ Q 2 at hS
      let Qp := isolateSet Q (0 : Fin 5) S
      have hp : Binding Qp t y := bind_split hq _ hS
      have dp := hp.disjoint
      change Crit.HoldsSets G Qp _ at hw
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hw
      have weight : P M (Qp 6) (Qp 3 ∪ Qp 5) =
          act M (Qp 3 ∪ (Qp 2 ∪ Qp 7) ∪ Qp 0) (Qp 6) (Qp 5 ∪ Qp 4) := by
        apply partWeightPost M dc hG
        all_goals
          try { apply dp; decide }
        · simpa only [union_assoc] using hw.1
        · simpa only [union_assoc] using hw.2.1
        · simpa only [union_assoc] using hw.2.2.1
        · simpa only [union_assoc] using hw.2.2.2.1
        · simpa only [union_assoc] using hw.2.2.2.2
      change P M (Q 6) (Q 3 ∪ Q 5) =
        act M (Q 3 ∪ ((Q 2 \ S) ∪ S) ∪ Q 0) (Q 6) (Q 5 ∪ Q 4) at weight
      rw [sdiff_union_of_subset hS] at weight
      exact weight

include dc hG in
private theorem deep_pruned {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (hc : GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G R) :
    value M {t} {y} (R 2) (R 3) (R 4) (R 5) = M.effect t y := by
  induction hc with
  | base R hc => exact deep_base M hG hr hc
  | step R i v hv hd _ ih =>
    rw [deep_remove M dc hG hr i v hv hd]
    exact ih (bind_remove hr i v)

end

noncomputable section
set_option maxHeartbeats 200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D : Finset ι} {f g : Fn V}
variable (M : Model G V)

theorem av_independent (hab : Disjoint A B) (hw : P M B A = P M B ∅)
    (f : Fn V) : av M (A ∪ B) ∅ f = av M A ∅ (av M B ∅ f) := by
  rw [av_split0 M hab, av_change M hw]

theorem four_average
    (hab : Disjoint A B) (hcd : Disjoint C D) (hbc : Disjoint B C)
    (hw : P M B A = P M B ∅) (hv : P M D C = P M D ∅) (f : Fn V) :
    av M (A ∪ B) ∅ (av M (C ∪ D) ∅ f) =
      av M A ∅ (av M C ∅ (av M B ∅ (av M D ∅ f))) := by
  rw [av_independent M hab hw, av_independent M hcd hv, av_comm0 M hbc]

theorem four_product
    (hab : Disjoint A B) (hcd : Disjoint C D) (hbc : Disjoint B C)
    (hba : Disjoint B A) (hda : Disjoint D A) (hdc : Disjoint D C)
    (hac : Disjoint A C) (hbd : Disjoint B D)
    (hw : P M B A = P M B ∅) (hv : P M D C = P M D ∅)
    (hfA : Free A f) (hfC : Free C f) (hgB : Free B g) (hgD : Free D g) :
    av M (A ∪ B) ∅ (av M (C ∪ D) ∅ (f * g)) =
      av M (A ∪ B) ∅ (av M (C ∪ D) ∅ f) * av M A ∅ (av M C ∅ g) := by
  rw [four_average M hab hcd hbc hw hv,
    show f * g = g * f by exact mul_comm _ _,
    av_mul M hgD, av_mul M hgB,
    mul_comm g,
    av_mul M (av_free M (de hbc.symm)
      (av_free M (de hdc.symm) hfC)),
    av_mul M (av_free M (de hba.symm)
      (av_free M (de hda.symm) hfA)),
    four_average M hab hcd hbc hw hv,
    av_const M (disjoint_empty_right _) (av_free M (de hbc.symm)
      (av_free M (de hdc.symm) hfC)),
    av_const M (disjoint_empty_right _) (av_free M (de hba.symm)
      (av_free M (de hda.symm) hfA))]

end

noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

include dc hG in
private theorem joint_context_left {Q : Fin 7 → Finset (Fin n)}
    (hq : Binding Q t y) (hd : D_1 2 n G Q)
    (U : Finset (Fin n)) (hu : U ⊆ {t} ∪ {y}) :
    value M ∅ U (Q 2) (Q 3) (Q 4 ∪ Q 6) (Q 5) =
      value M ∅ U (Q 2) (Q 3) (Q 4) (Q 5) := by
  have d := hq.disjoint
  have hU (j : Fin 7) (hj : j ≠ 0) (hj' : j ≠ 1) : Disjoint U (Q j) := by
    apply disjoint_of_subset_left hu
    rw [← hq.treatment, ← hq.outcome]
    exact jd (d 0 j hj.symm) (d 1 j hj'.symm)
  simp only [D_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    GraphCond.or, Crit.sets, GraphCond.somePart] at hd
  refine value_context_rule (A := Q 2) (B := Q 3) (C := Q 4)
    (D := Q 5) (E := Q 6) (X := ∅) (U := U) M dc hG ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [empty_union]
    exact dj (d 6 2 (by decide)) (dj (d 6 3 (by decide))
      (dj (d 6 4 (by decide)) (dj (d 6 5 (by decide))
        (hU 6 (by decide) (by decide)).symm)))
  · exact jd (dj (d 3 2 (by decide)) (d 3 4 (by decide)))
      (dj (d 5 2 (by decide)) (d 5 4 (by decide)))
  · simp only [union_empty]
    exact jd (hU 2 (by decide) (by decide)).symm (hU 3 (by decide) (by decide)).symm
  · simp only [union_empty]
    exact jd (dj (d 2 4 (by decide)) (d 2 5 (by decide)))
      (dj (d 3 4 (by decide)) (d 3 5 (by decide)))
  · exact dj (hU 4 (by decide) (by decide)) (hU 5 (by decide) (by decide))
  · rcases hd with hs | ⟨S, hS, hw⟩
    · left
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty, hq.treatment, hq.outcome] at hs
      have hs' := (sepPart hs.symm hu Subset.rfl (union_subset_union hu Subset.rfl)).symm
      simpa only [empty_union, union_empty, union_assoc, union_left_comm, union_comm] using hs'
    · right
      change S ⊆ Q 3 at hS
      let Qp := isolateSet Q (1 : Fin 5) S
      have hp : Binding Qp t y := bind_split hq _ hS
      have dp := hp.disjoint
      change Crit.HoldsSets G Qp _ at hw
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hw
      have weight : P M (Qp 6) (Qp 2 ∪ Qp 4) =
          act M (Qp 2 ∪ Qp 3 ∪ Qp 7) (Qp 6) (Qp 4 ∪ Qp 5) := by
        apply partWeight (A := Qp 2) (B := Qp 3) (F := Qp 7) M dc hG
          (dp 6 2 (by decide)) (dp 6 3 (by decide)) (dp 6 7 (by decide))
          (dp 6 4 (by decide)) (dp 6 5 (by decide)) (dp 2 3 (by decide))
          (dp 2 7 (by decide)) (dp 2 4 (by decide)) (dp 2 5 (by decide))
          (dp 3 7 (by decide)) (dp 3 4 (by decide)) (dp 3 5 (by decide))
          (dp 7 4 (by decide)) (dp 7 5 (by decide)) (dp 4 5 (by decide))
        · simpa only [union_assoc] using hw.1
        · simpa only [union_assoc] using hw.2.1
        · simpa only [union_assoc] using hw.2.2.1
        · simpa only [union_assoc] using hw.2.2.2
      change P M (Q 6) (Q 2 ∪ Q 4) =
        act M (Q 2 ∪ (Q 3 \ S) ∪ S) (Q 6) (Q 4 ∪ Q 5) at weight
      rw [union_assoc, sdiff_union_of_subset hS] at weight
      simpa only [union_empty] using weight

include dc hG in
private theorem joint_context_right {Q : Fin 7 → Finset (Fin n)}
    (hq : Binding Q t y) (hd : D_1 3 n G Q)
    (U : Finset (Fin n)) (hu : U ⊆ {t} ∪ {y}) :
    value M ∅ U (Q 3) (Q 2) (Q 5 ∪ Q 6) (Q 4) =
      value M ∅ U (Q 3) (Q 2) (Q 5) (Q 4) := by
  have d := hq.disjoint
  have hU (j : Fin 7) (hj : j ≠ 0) (hj' : j ≠ 1) : Disjoint U (Q j) := by
    apply disjoint_of_subset_left hu
    rw [← hq.treatment, ← hq.outcome]
    exact jd (d 0 j hj.symm) (d 1 j hj'.symm)
  simp only [D_1, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    GraphCond.or, Crit.sets, GraphCond.somePart] at hd
  refine value_context_rule (A := Q 3) (B := Q 2) (C := Q 5)
    (D := Q 4) (E := Q 6) (X := ∅) (U := U) M dc hG ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [empty_union]
    exact dj (d 6 3 (by decide)) (dj (d 6 2 (by decide))
      (dj (d 6 5 (by decide)) (dj (d 6 4 (by decide))
        (hU 6 (by decide) (by decide)).symm)))
  · exact jd (dj (d 2 3 (by decide)) (d 2 5 (by decide)))
      (dj (d 4 3 (by decide)) (d 4 5 (by decide)))
  · simp only [union_empty]
    exact jd (hU 3 (by decide) (by decide)).symm (hU 2 (by decide) (by decide)).symm
  · simp only [union_empty]
    exact jd (dj (d 3 5 (by decide)) (d 3 4 (by decide)))
      (dj (d 2 5 (by decide)) (d 2 4 (by decide)))
  · exact dj (hU 5 (by decide) (by decide)) (hU 4 (by decide) (by decide))
  · rcases hd with hs | ⟨S, hS, hw⟩
    · left
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty, hq.treatment, hq.outcome] at hs
      have hs' := (sepPart hs.symm hu Subset.rfl (union_subset_union hu Subset.rfl)).symm
      simpa only [empty_union, union_empty, union_assoc, union_left_comm, union_comm] using hs'
    · right
      change S ⊆ Q 2 at hS
      let Qp := isolateSet Q (0 : Fin 5) S
      have hp : Binding Qp t y := bind_split hq _ hS
      have dp := hp.disjoint
      change Crit.HoldsSets G Qp _ at hw
      simp only [Crit.HoldsSets, Mut.graphSets, roleUnion,
        List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
        union_empty, under_empty, bar_empty] at hw
      have weight : P M (Qp 6) (Qp 3 ∪ Qp 5) =
          act M (Qp 3 ∪ Qp 2 ∪ Qp 7) (Qp 6) (Qp 5 ∪ Qp 4) := by
        apply partWeight (A := Qp 3) (B := Qp 2) (F := Qp 7) M dc hG
          (dp 6 3 (by decide)) (dp 6 2 (by decide)) (dp 6 7 (by decide))
          (dp 6 5 (by decide)) (dp 6 4 (by decide)) (dp 3 2 (by decide))
          (dp 3 7 (by decide)) (dp 3 5 (by decide)) (dp 3 4 (by decide))
          (dp 2 7 (by decide)) (dp 2 5 (by decide)) (dp 2 4 (by decide))
          (dp 7 5 (by decide)) (dp 7 4 (by decide)) (dp 5 4 (by decide))
        · simpa only [union_assoc] using hw.1
        · simpa only [union_assoc] using hw.2.1
        · simpa only [union_assoc] using hw.2.2.1
        · simpa only [union_assoc] using hw.2.2.2
      change P M (Q 6) (Q 3 ∪ Q 5) =
        act M (Q 3 ∪ (Q 2 \ S) ∪ S) (Q 6) (Q 5 ∪ Q 4) at weight
      rw [union_assoc, sdiff_union_of_subset hS] at weight
      simpa only [union_empty] using weight

include dc hG in
private theorem joint_remove {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (i : Fin 4) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : D_1 i n G (isolateRole R i v))
    (U : Finset (Fin n)) (hu : U ⊆ {t} ∪ {y}) :
    value M ∅ U (R 2) (R 3) (R 4) (R 5) =
      value M ∅ U (remove R i v 2) (remove R i v 3)
        (remove R i v 4) (remove R i v 5) := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
  · exact hd.elim
  · exact hd.elim
  · let Q := isolateRole R (2 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    have ec : Q 4 ∪ Q 6 = R 4 := by
      change (R 4 \ {v}) ∪ {v} = R 4
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M ∅ U (R 2) (R 3) (R 4) (R 5) =
      value M ∅ U (Q 2) (Q 3) (Q 4) (Q 5)
    conv_lhs => rw [← ec]
    change value M ∅ U (Q 2) (Q 3) (Q 4 ∪ Q 6) (Q 5) = _
    exact joint_context_left M dc hG hq hd U hu
  · let Q := isolateRole R (3 : Fin 4) v
    have hq : Binding Q t y := bind_isolate hr hv
    have d := hq.disjoint
    have ec : Q 5 ∪ Q 6 = R 5 := by
      change (R 5 \ {v}) ∪ {v} = R 5
      exact sdiff_union_of_subset (singleton_subset_iff.mpr hv)
    change value M ∅ U (R 2) (R 3) (R 4) (R 5) =
      value M ∅ U (Q 2) (Q 3) (Q 4) (Q 5)
    rw [value_swap M _ _ _ _ _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨hr.disjoint 2 3 (by decide), hr.disjoint 4 3 (by decide)⟩,
        ⟨hr.disjoint 2 5 (by decide), hr.disjoint 4 5 (by decide)⟩⟩),
      value_swap M _ _ (Q 2) (Q 3) _ _ (by
      simp only [disjoint_union_left, disjoint_union_right]
      exact ⟨⟨d 2 3 (by decide), d 4 3 (by decide)⟩,
        ⟨d 2 5 (by decide), d 4 5 (by decide)⟩⟩)]
    conv_lhs => rw [← ec]
    change value M ∅ U (Q 3) (Q 2) (Q 5 ∪ Q 6) (Q 4) = _
    exact joint_context_right M dc hG hq hd U hu

end

noncomputable section
set_option maxHeartbeats 200000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B X U S : Finset ι} {f : Fn V}

theorem Free.subset (hf : Free A f) (h : B ⊆ A) : Free B f := by
  intro x z hz
  exact hf x z (mem_filter.mpr ⟨mem_univ _, fun j hj => (mem_filter.mp hz).2 j (fun e => hj (h e))⟩)

theorem Free.union (hf : Free A f) (hg : Free B f) : Free (A ∪ B) f := by
  intro x z hz
  let w : ∀ j, V j := fun j => if j ∈ A then z j else x j
  have e₁ : w ∈ off A x := mem_filter.mpr ⟨mem_univ _, fun j hj => by simp [w, hj]⟩
  have e₂ : z ∈ off B w := by
    apply mem_filter.mpr
    refine ⟨mem_univ _, fun j hj => ?_⟩
    by_cases ha : j ∈ A
    · simp [w, ha]
    · simpa [w, ha] using (mem_filter.mp hz).2 j (by simp [ha,hj])
  exact (hg w z e₂).trans (hf x w e₁)

variable (M : Model G V) (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

theorem kernel_reduce
    (hAX : Disjoint A X) (hAU : Disjoint A U) (hAB : Disjoint A B)
    (hAS : Disjoint A S) (hXU : Disjoint X U) (hXB : Disjoint X B)
    (hXS : Disjoint X S) (hUB : Disjoint U B) (hUS : Disjoint U S)
    (hBS : Disjoint B S)
    (hs : DSep (bar G (A ∪ X)) U (A ∪ B) (X ∪ S)) :
    act M (A ∪ X) U (B ∪ S) = act M (A ∪ X) U S ∧
      Free A (act M (A ∪ X) U S) := by
  constructor
  · apply act_obs M dc hG (jd hAU hXU) (jd hAB hXB) (jd hAS hXS) hUB hUS hBS
    apply sepPart hs subset_union_right
    · intro i hi; simp only [mem_union] at hi ⊢; tauto
    · intro i hi; simp only [mem_union] at hi ⊢; tauto
  · apply action_free_subset M dc hG hAU hAX hAS hXU hXS hUS
    exact sepFirst hs

end

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

include dc hG in
private theorem cancellation_kernels {Q : Fin 10 → Finset (Fin n)}
    (hq : Binding Q t y) (hw : W_1_1_1.HoldsSets G Q) :
    let I := (Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)
    let f := act M I (Q 0) (Q 8 ∪ Q 9)
    let g := act M (I ∪ Q 0) (Q 1) (Q 4 ∪ Q 5)
    (act M I (Q 0 ∪ Q 1) ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9)) = f * g) ∧
    (act M I (Q 0) ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9)) = f) ∧
    Free (Q 2 ∪ Q 4) f ∧ Free (Q 3 ∪ Q 5) f ∧
    Free (Q 6 ∪ Q 8) g ∧ Free (Q 7 ∪ Q 9) g := by
  dsimp only
  have d := hq.disjoint
  simp only [W_1_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, under_empty, bar_empty] at hw
  have hF := hw.2.1
  have hK := hw.2.2.1
  have redF : act M ((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) (Q 0)
      ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9)) =
      act M ((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) (Q 0) (Q 8 ∪ Q 9) ∧
      Free (Q 2 ∪ Q 3)
        (act M ((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) (Q 0) (Q 8 ∪ Q 9)) := by
    apply kernel_reduce M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right]); repeat' first | apply And.intro | (apply d; decide) }
    simpa only [union_assoc, union_left_comm, union_comm] using hF
  have redK : act M ((Q 6 ∪ Q 7) ∪ (Q 2 ∪ Q 3 ∪ Q 0)) (Q 1)
      ((Q 8 ∪ Q 9) ∪ (Q 4 ∪ Q 5)) =
      act M ((Q 6 ∪ Q 7) ∪ (Q 2 ∪ Q 3 ∪ Q 0)) (Q 1) (Q 4 ∪ Q 5) ∧
      Free (Q 6 ∪ Q 7)
        (act M ((Q 6 ∪ Q 7) ∪ (Q 2 ∪ Q 3 ∪ Q 0)) (Q 1) (Q 4 ∪ Q 5)) := by
    apply kernel_reduce M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right]); repeat' first | apply And.intro | (apply d; decide) }
    simpa only [union_assoc, union_left_comm, union_comm] using hK
  have redK' : act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1)
      ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9)) =
      act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1) (Q 4 ∪ Q 5) := by
    simpa only [union_assoc, union_left_comm, union_comm] using redK.1
  have fg : act M ((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) (Q 1)
      (Q 0 ∪ ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9))) =
      act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1)
        ((Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9)) := by
    apply act_exchange M dc hG
    all_goals
      try { (try simp only [disjoint_union_left, disjoint_union_right]); repeat' first | apply And.intro | (apply d; decide) }
    simpa only [union_assoc, union_left_comm, union_comm] using hw.1.symm
  refine ⟨?_, redF.1, ?_, ?_, ?_, ?_⟩
  · rw [act_chain, redF.1, fg, redK']
  · apply Free.union (redF.2.subset subset_union_left)
    apply act_free M
    all_goals
      simp only [disjoint_union_left, disjoint_union_right]
      repeat' first | apply And.intro | (apply d; decide)
  · apply Free.union (redF.2.subset subset_union_right)
    apply act_free M
    all_goals
      simp only [disjoint_union_left, disjoint_union_right]
      repeat' first | apply And.intro | (apply d; decide)
  · have h : Free (Q 6)
        (act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1) (Q 4 ∪ Q 5)) := by
      simpa only [union_assoc, union_left_comm, union_comm] using redK.2.subset subset_union_left
    apply Free.union h
    apply act_free M
    all_goals
      simp only [disjoint_union_left, disjoint_union_right]
      repeat' first | apply And.intro | (apply d; decide)
  · have h : Free (Q 7)
        (act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1) (Q 4 ∪ Q 5)) := by
      simpa only [union_assoc, union_left_comm, union_comm] using redK.2.subset subset_union_right
    apply Free.union h
    apply act_free M
    all_goals
      simp only [disjoint_union_left, disjoint_union_right]
      repeat' first | apply And.intro | (apply d; decide)

end

noncomputable section
set_option maxHeartbeats 1000000
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {A B C D : Finset ι} {g : Fn V}
variable (M : Model G V)

theorem four_drop (hab : Disjoint A B) (hcd : Disjoint C D) (hbc : Disjoint B C)
    (hw : P M B A = P M B ∅) (hv : P M D C = P M D ∅)
    (hgB : Free B g) (hgD : Free D g) :
    av M (A ∪ B) ∅ (av M (C ∪ D) ∅ g) = av M A ∅ (av M C ∅ g) := by
  rw [four_average M hab hcd hbc hw hv,
    av_const M (disjoint_empty_right _) hgD,
    av_const M (disjoint_empty_right _) hgB]

end

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

include dc hG in
private theorem cancellation_value {Q : Fin 10 → Finset (Fin n)}
    (hq : Binding Q t y) (hw : W_1_1_1.HoldsSets G Q) :
    value M ∅ ({t} ∪ {y}) (Q 2 ∪ Q 6) (Q 3 ∪ Q 7) (Q 4 ∪ Q 8) (Q 5 ∪ Q 9) =
      value M ∅ {t} (Q 2 ∪ Q 6) (Q 3 ∪ Q 7) (Q 4 ∪ Q 8) (Q 5 ∪ Q 9) *
        value M {t} {y} (Q 2 ∪ Q 6) (Q 3 ∪ Q 7) (Q 4) (Q 5) := by
  have d := hq.disjoint
  have hk := cancellation_kernels M dc hG hq hw
  dsimp only at hk
  have hab := hw
  simp only [W_1_1_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty,
    union_empty, under_empty, bar_empty] at hab
  have w₁ : P M (Q 6 ∪ Q 8) (Q 2 ∪ Q 4) = P M (Q 6 ∪ Q 8) ∅ := by
    apply indep M dc hG hab.2.2.2.1.symm
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | (apply d; decide)
  have w₂ : P M (Q 7 ∪ Q 9) (Q 3 ∪ Q 5) = P M (Q 7 ∪ Q 9) ∅ := by
    apply indep M dc hG hab.2.2.2.2.symm
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | (apply d; decide)
  have w₃ : P M (Q 6) (Q 2 ∪ Q 4) = P M (Q 6) ∅ := by
    apply indep M dc hG (sepFirst hab.2.2.2.1).symm
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | (apply d; decide)
  have w₄ : P M (Q 7) (Q 3 ∪ Q 5) = P M (Q 7) ∅ := by
    apply indep M dc hG (sepFirst hab.2.2.2.2).symm
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | (apply d; decide)
  have drop : value M {t} {y} (Q 2 ∪ Q 6) (Q 3 ∪ Q 7) (Q 4) (Q 5) =
      av M (Q 2 ∪ Q 4) ∅ (av M (Q 3 ∪ Q 5) ∅
        (act M (((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0) (Q 1) (Q 4 ∪ Q 5))) := by
    rw [← hq.treatment, ← hq.outcome]
    unfold value
    rw [show (Q 2 ∪ Q 6) ∪ Q 4 = (Q 2 ∪ Q 4) ∪ Q 6 by ac_rfl,
      show (Q 3 ∪ Q 7) ∪ Q 5 = (Q 3 ∪ Q 5) ∪ Q 7 by ac_rfl,
      show (Q 2 ∪ Q 6) ∪ (Q 3 ∪ Q 7) ∪ Q 0 =
        ((Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7)) ∪ Q 0 by ac_rfl]
    apply four_drop M _ _ _ w₃ w₄ (hk.2.2.2.2.1.subset subset_union_left)
      (hk.2.2.2.2.2.subset subset_union_left)
    all_goals
      simp only [disjoint_union_left, disjoint_union_right]
      repeat' first | apply And.intro | (apply d; decide)
  rw [drop, ← hq.treatment, ← hq.outcome]
  unfold value
  rw [show (Q 2 ∪ Q 6) ∪ (Q 4 ∪ Q 8) = (Q 2 ∪ Q 4) ∪ (Q 6 ∪ Q 8) by ac_rfl,
    show (Q 3 ∪ Q 7) ∪ (Q 5 ∪ Q 9) = (Q 3 ∪ Q 5) ∪ (Q 7 ∪ Q 9) by ac_rfl,
    show (Q 2 ∪ Q 6) ∪ (Q 3 ∪ Q 7) ∪ ∅ = (Q 2 ∪ Q 3) ∪ (Q 6 ∪ Q 7) by simp only [union_empty]; ac_rfl,
    show (Q 4 ∪ Q 8) ∪ (Q 5 ∪ Q 9) = (Q 4 ∪ Q 5) ∪ (Q 8 ∪ Q 9) by ac_rfl,
    hk.1, hk.2.1]
  apply four_product M _ _ _ _ _ _ _ _ w₁ w₂ hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2.1 hk.2.2.2.2.2
  all_goals
    simp only [disjoint_union_left, disjoint_union_right]
    repeat' first | apply And.intro | (apply d; decide)

end

noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {n : ℕ} {t y : Fin n} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) (dc : DoCalculus (Fin n) V) (hG : Acyclic G)

private theorem bind_ten {Q : Fin 10 → Finset (Fin n)} (hq : Binding Q t y) :
    Binding (regroup ![[0], [1], [2, 6], [3, 7], [4], [5]] Q) t y := by
  constructor
  · simpa [regroup, roleUnion] using hq.treatment
  · simpa [regroup, roleUnion] using hq.outcome
  · intro i j hij
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by revert i j; decide) with
      rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by revert j; decide) with
        rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first | exact (hij rfl).elim |
        (try simp [regroup, roleUnion, disjoint_union_left, disjoint_union_right];
         repeat' first | apply And.intro | (apply hq.disjoint; decide))


include dc hG in
private theorem middle_base {R : Fin 8 → Finset (Fin n)} (hr : Binding R t y)
    (hc : GraphCond.viaTwo 2 3 W_1_1_1 ![[0], [1], [2, 6], [3, 7], [4], [5]]
      (GraphCond.PrunedBy C_1_1_1.sets D_1_1_1) n G R) :
    value M ∅ ({t} ∪ {y}) (R 2 ∪ R 6) (R 3 ∪ R 7) (R 4) (R 5) =
      value M ∅ {t} (R 2 ∪ R 6) (R 3 ∪ R 7) (R 4) (R 5) * M.effect t y := by
  obtain ⟨S,hS,S',hS',hw,hm⟩ := hc
  let Q := isolateSet (isolateSet R 2 S) 3 S'
  have hq : Binding Q t y := bind_split (bind_split hr 2 hS) 3 hS'
  change W_1_1_1.HoldsSets G Q at hw
  change GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G
    (regroup ![[0], [1], [2,6], [3,7], [4], [5]] Q) at hm
  have he := deep_pruned M dc hG (bind_ten hq) hm
  have he' : value M {t} {y} (Q 2 ∪ Q 6) (Q 3 ∪ Q 7) (Q 4) (Q 5) = M.effect t y := by
    simpa [regroup, roleUnion] using he
  have h := cancellation_value M dc hG hq hw
  rw [he'] at h
  have ea : Q 4 ∪ Q 8 = R 4 := by
    change (R 4 \ S) ∪ S = R 4
    exact sdiff_union_of_subset hS
  have eb : Q 5 ∪ Q 9 = R 5 := by
    change (R 5 \ S') ∪ S' = R 5
    exact sdiff_union_of_subset hS'
  rw [ea,eb] at h
  exact h

include dc hG in
private theorem middle_pruned {R : Fin 8 → Finset (Fin n)} (hr : Binding R t y)
    (hc : H_1_1 n G R) :
    value M ∅ ({t} ∪ {y}) (R 2 ∪ R 6) (R 3 ∪ R 7) (R 4) (R 5) =
      value M ∅ {t} (R 2 ∪ R 6) (R 3 ∪ R 7) (R 4) (R 5) * M.effect t y := by
  induction hc with
  | base R hc =>
    rcases hc with hf | hs
    · exact hf.elim
    · exact middle_base M dc hG hr hs
  | step R i v hv hd _ ih =>
    have hf : D_1_1 i = .ff := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hf] at hd
    exact hd.elim

private theorem regroup_eight (Q : Fin 8 → Finset (Fin n)) :
    regroup ![[0], [1], [2], [3], [4], [5], [6], [7]] Q = Q := by
  funext i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by revert i; decide) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [regroup, roleUnion]

include dc hG in
private theorem joint_base {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (hc : GraphCond.viaTwo 0 1 W_1_1 ![[0],[1],[2],[3],[4],[5],[6],[7]] H_1_1 n G R) :
    value M ∅ ({t} ∪ {y}) (R 2) (R 3) (R 4) (R 5) =
      value M ∅ {t} (R 2) (R 3) (R 4) (R 5) * M.effect t y := by
  obtain ⟨S,hS,S',hS',_,hm⟩ := hc
  let Q := isolateSet (isolateSet R 0 S) 1 S'
  have hq : Binding Q t y := bind_split (bind_split hr 0 hS) 1 hS'
  change H_1_1 n G (regroup ![[0],[1],[2],[3],[4],[5],[6],[7]] Q) at hm
  rw [regroup_eight] at hm
  have h := middle_pruned M dc hG hq hm
  have ea : Q 2 ∪ Q 6 = R 2 := by
    change (R 2 \ S) ∪ S = R 2
    exact sdiff_union_of_subset hS
  have eb : Q 3 ∪ Q 7 = R 3 := by
    change (R 3 \ S') ∪ S' = R 3
    exact sdiff_union_of_subset hS'
  rw [ea,eb] at h
  exact h

include dc hG in
private theorem joint_pruned {R : Fin 6 → Finset (Fin n)} (hr : Binding R t y)
    (hc : H_1 n G R) :
    value M ∅ ({t} ∪ {y}) (R 2) (R 3) (R 4) (R 5) =
      value M ∅ {t} (R 2) (R 3) (R 4) (R 5) * M.effect t y := by
  induction hc with
  | base R hc =>
    rcases hc with hf | hs
    · exact hf.elim
    · exact joint_base M dc hG hr hs
  | step R i v hv hd _ ih =>
    rw [joint_remove M dc hG hr i v hv hd _ Subset.rfl,
      joint_remove M dc hG hr i v hv hd _ subset_union_left]
    exact ih (bind_remove hr i v)

end

theorem sufficient : Formula.SetSufficient F H := by
  apply sufficient_of_interventional_stage
  intro hdo n G hG Q t y hq hc card M
  exact joint_pruned M (hdo n card) hG hq hc

end IdTheory.Discovered.Shape26

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape26.F IdTheory.Discovered.Shape26.H :=
  IdTheory.Discovered.Shape26.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape26.F IdTheory.Discovered.Shape26.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape26.sufficient

#print axioms IdTheory.Discovered.Shape26.sufficient
