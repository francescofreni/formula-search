import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetPart
import IdTheory.SetNecessity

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
/-
First prove that either of the two elementary deletions preserves
the ratio. The induction in necessary_of_reduced then leaves a binding
at which neither deletion is available.

For a positive model write V for the union of the two blocks. Weighting
its joint distribution by P(A) P(B) / P(V) gives a probability law.
Validity specifies its conditional outcome law given treatment. The
proof tests this identity on enlarged finite spaces and on subgraphs.
The resulting ancestor restrictions determine the parts to use in the
three successive viaTwo steps.
-/
noncomputable section

open IdTheory.SetTools

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

section Averaging

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

def score26 (P : (∀ i, V i) → ℝ) (A B X : Finset ι) (z : ∀ i, V i) : ℝ :=
  cond P A ∅ z * (cond P B ∅ z * cond P X (A ∪ B) z)

def sum26 (P : (∀ i, V i) → ℝ) (A B X S : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off S x, score26 P A B X z

theorem score26_swap (P : (∀ i, V i) → ℝ) (A B X : Finset ι) (z : ∀ i, V i) :
    score26 P A B X z = score26 P B A X z := by
  unfold score26
  rw [union_comm A B]
  ring

theorem sum26_swap (P : (∀ i, V i) → ℝ) (A B X S : Finset ι) (x : ∀ i, V i) :
    sum26 P A B X S x = sum26 P B A X S x := by
  unfold sum26
  exact sum_congr rfl (fun z _ => score26_swap P A B X z)

theorem score26_removeA (hG : Acyclic G) (M : Model G V)
    {A B X : Finset ι} {c : ι} (ha : c ∉ A) (hb : c ∉ B) (hx : c ∉ X)
    (hd : DSep G X {c} (A ∪ B) ∨ DSep G B {c} A) (z : ∀ i, V i) :
    (∑ u : V c, score26 M.joint (insert c A) B X (Function.update z c u)) =
      score26 M.joint A B X z := by
  have he := eliminatePair M (A := A) (D := ∅) (Y := X) (E := A ∪ B)
    (c := c) (by simp [ha]) (by simp [hx,ha,hb])
  have hc : (∀ w, cond M.joint X (insert c (A ∪ B)) w = cond M.joint X (A ∪ B) w) ∨
      (∀ w, cond M.joint {c} (A ∪ ∅) w = cond M.joint {c} (A ∪ B) w) := by
    rcases hd with hd | hd
    · left
      intro w
      simpa only [singleton_union] using markov hG M hd w
    · right
      intro w
      simpa only [union_empty, union_comm B A] using (markov hG M hd.symm w).symm
  have hbu (u : V c) : cond M.joint B ∅ (Function.update z c u) = cond M.joint B ∅ z :=
    condEq M.joint (by simpa using hb) z u
  unfold score26
  simp only [insert_union, hbu, mul_left_comm (cond M.joint (insert c A) ∅ _)
    (cond M.joint B ∅ z), ← mul_sum]
  rw [he hc z]
  ring

theorem sum26_removeA (hG : Acyclic G) (M : Model G V)
    {A B X S : Finset ι} {c : ι} (ha : c ∉ A) (hb : c ∉ B) (hx : c ∉ X)
    (hs : c ∉ S) (hd : DSep G X {c} (A ∪ B) ∨ DSep G B {c} A)
    (x : ∀ i, V i) :
    sum26 M.joint (insert c A) B X (insert c S) x = sum26 M.joint A B X S x := by
  unfold sum26
  rw [sum_off_insert hs]
  exact sum_congr rfl (fun z _ => score26_removeA hG M ha hb hx hd z)

theorem sum26_removeB (hG : Acyclic G) (M : Model G V)
    {A B X S : Finset ι} {c : ι} (ha : c ∉ A) (hb : c ∉ B) (hx : c ∉ X)
    (hs : c ∉ S) (hd : DSep G X {c} (A ∪ B) ∨ DSep G A {c} B)
    (x : ∀ i, V i) :
    sum26 M.joint A (insert c B) X (insert c S) x = sum26 M.joint A B X S x := by
  rw [sum26_swap M.joint A, sum26_swap M.joint A B]
  exact sum26_removeA hG M hb ha hx hs (by simpa only [union_comm B A] using hd) x

def ratio26 (P : (∀ i, V i) → ℝ) (A B : Finset ι) (t y : ι)
    (x : ∀ i, V i) : ℝ :=
  sum26 P A B {t,y} (A ∪ B) x / sum26 P A B {t,y} (insert y (A ∪ B)) x

theorem ratio26_removeA (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hd : DSep G {t,y} {c} (A ∪ B) ∨ DSep G B {c} A) (x : ∀ i, V i) :
    ratio26 M.joint (insert c A) B t y x = ratio26 M.joint A B t y x := by
  unfold ratio26
  simp only [insert_union, insert_comm y c]
  rw [sum26_removeA hG M ha hb (by simp [ht,hy]) (by simp [ha,hb]) hd,
    sum26_removeA hG M ha hb (by simp [ht,hy]) (by simp [ha,hb,hy]) hd]

theorem ratio26_removeB (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (ha : c ∉ A) (hb : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hd : DSep G {t,y} {c} (A ∪ B) ∨ DSep G A {c} B) (x : ∀ i, V i) :
    ratio26 M.joint A (insert c B) t y x = ratio26 M.joint A B t y x := by
  unfold ratio26
  simp only [union_insert, insert_comm y c]
  rw [sum26_removeB hG M ha hb (by simp [ht,hy]) (by simp [ha,hb]) hd,
    sum26_removeB hG M ha hb (by simp [ht,hy]) (by simp [ha,hb,hy]) hd]

theorem eval_ratio26 {n : ℕ} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hr : Binding R t y) {V : Fin n → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {G : Graph (Fin n)}
    (M : Model G V) (x : ∀ i, V i) :
    (F.bindSets R).eval M.joint x = ratio26 M.joint (R 2) (R 3) t y x := by
  have he (z : ∀ i, V i) :
      cond M.joint {t} (R 2 ∪ R 3) z * cond M.joint {y} ({t} ∪ (R 2 ∪ R 3)) z =
        cond M.joint {t,y} (R 2 ∪ R 3) z := by
    simpa only [singleton_union, pair_comm y t] using
      (condChain M {t} {y} (R 2 ∪ R 3) z).symm
  simp only [F, Formula.bindSets, SetFormula.eval, biUnion_insert, singleton_biUnion,
    biUnion_empty, hr.treatment, hr.outcome]
  simp only [he]
  rfl

end Averaging

section Bindings

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

theorem binding_removed {k n : ℕ} {R : Fin (k + 2) → Finset (Fin n)}
    {t y : Fin n} (hr : Binding R t y) (i : Fin k) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin (k + 2)) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j l hjl => (hr.disjoint j l hjl).mono (hsub j) (hsub l)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

theorem binding_apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [hr.treatment,hr.outcome] using hr.disjoint 0 1 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 2 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 3 (by decide)

theorem dropA_iff (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
      DSep G {t,y} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G (R 3) {v} (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := (binding_removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (binding_removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    simp
  have h4 : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem dropB_iff (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
      DSep G {t,y} {v} (R 2 ∪ (R 3 \ {v})) ∨ DSep G (R 2) {v} (R 3 \ {v}) := by
  have h0 : isolateRole R 1 v 0 = {t} := (binding_removed hr 1 v).treatment
  have h1 : isolateRole R 1 v 1 = {y} := (binding_removed hr 1 v).outcome
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    simp
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    {V : Fin n → Type*} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)]
    (M : Model G V) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_ratio26 hr, eval_ratio26 (binding_removed hr i v)]
  obtain ⟨_,htA,htB,hyA,hyB⟩ := binding_apart hr
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) i with rfl|rfl
  · change ratio26 _ (R 2) (R 3) t y x =
      ratio26 _ (Function.update R 2 (R 2 \ {v}) 2)
        (Function.update R 2 (R 2 \ {v}) 3) t y x
    simp only [Function.update_self, Function.update_of_ne (show (3 : Fin 4) ≠ 2 by decide)]
    have he := ratio26_removeA hG M (A := R 2 \ {v}) (B := R 3)
      (by simp) (fun h => disjoint_left.mp (hr.disjoint 2 3 (by decide)) hin h)
      (ne_of_mem_of_not_mem hin htA) (ne_of_mem_of_not_mem hin hyA)
      ((dropA_iff hr v).mp hd) x
    rwa [← erase_eq, insert_erase (show v ∈ R 2 from hin), erase_eq] at he
  · change ratio26 _ (R 2) (R 3) t y x =
      ratio26 _ (Function.update R 3 (R 3 \ {v}) 2)
        (Function.update R 3 (R 3 \ {v}) 3) t y x
    simp only [Function.update_self, Function.update_of_ne (show (2 : Fin 4) ≠ 3 by decide)]
    have he := ratio26_removeB hG M (A := R 2) (B := R 3 \ {v})
      (fun h => disjoint_left.mp (hr.disjoint 3 2 (by decide)) hin h) (by simp)
      (ne_of_mem_of_not_mem hin htB) (ne_of_mem_of_not_mem hin hyB)
      ((dropB_iff hr v).mp hd) x
    rwa [← erase_eq, insert_erase (show v ∈ R 3 from hin), erase_eq] at he

theorem removal_valid (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hin : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  intro card M x
  rw [← removal_preserves hG hr i v hin hd M x]
  exact hv card M x

def Reduced26 (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ i : Fin 2, ∀ v ∈ R i.succ.succ, ¬ (D i).HoldsSets G (isolateRole R i v)

def Core26 : GraphCond 4 :=
  GraphCond.or C.sets
    (GraphCond.viaTwo 0 1 W_1 ![[0], [1], [2], [3], [4], [5]] H_1)

theorem necessary_of_reduced
    (core : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y → Reduced26 G R → Core26 n G R) :
    Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hd : ∃ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ ∧
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := hd
      apply GraphCond.Pruned.step R i v hin hd
      have lt : (remove R i v 2).card + (remove R i v 3).card < m := by
        have hc := card_erase_lt_of_mem hin
        rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 from by decide) i with rfl|rfl <;> simp [remove, ← erase_eq] at hc ⊢ <;> omega
      exact ih _ lt (remove R i v) (binding_removed hr i v)
        (removal_valid hG hr i v hin hd hv) rfl
    · apply GraphCond.Pruned.base
      apply core n G hG R t y hr hv
      exact fun i v hin he => hd ⟨i,v,hin,he⟩

end Bindings

section OutcomeCancellation

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem sum26_outcome (M : Model G V) {A B : Finset ι} {t y : ι}
    (hy : y ∉ A ∪ B) (hyt : y ≠ t) (x : ∀ i, V i) :
    sum26 M.joint A B {t,y} (insert y (A ∪ B)) x =
      sum26 M.joint A B {t} (A ∪ B) x := by
  unfold sum26
  rw [sum_off_insert hy]
  refine sum_congr rfl fun z _ => ?_
  have ha : y ∉ A := fun h => hy (mem_union_left _ h)
  have hb : y ∉ B := fun h => hy (mem_union_right _ h)
  simp only [score26, condEq M.joint (U := A) (W := ∅) (by simpa using ha),
    condEq M.joint (U := B) (W := ∅) (by simpa using hb), ← mul_sum]
  congr 2
  simpa only [pair_comm t y] using
    sumCond M (A := {t}) (D := A ∪ B) (c := y) (by simp [hyt,hy]) z

theorem sum26_pos (M : Model G V) (A B X S : Finset ι) (x : ∀ i, V i) :
    0 < sum26 M.joint A B X S x := by
  have hmass (U : Finset ι) (z : ∀ i, V i) : 0 < marg M.joint U z :=
    marg_pos (fun w => (prod_pos fun i _ => M.pos i w (w i)).le) U
      (prod_pos fun i _ => M.pos i z (z i))
  have hp (z : ∀ i, V i) : 0 < score26 M.joint A B X z :=
    mul_pos (div_pos (hmass _ _) (hmass _ _))
      (mul_pos (div_pos (hmass _ _) (hmass _ _))
        (div_pos (hmass _ _) (hmass _ _)))
  exact sum_pos' (fun z _ => (hp z).le) ⟨x,by simp [off],hp x⟩

end OutcomeCancellation

section SeparationTools

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G K : Graph ι}

theorem sep_sub26 (hsub : K.Sub G) {X Y Z : Finset ι} (h : DSep G X Y Z) :
    DSep K X Y Z := by
  apply transferSep h
  have ha {S : Finset ι} : ancestors K S ⊆ ancestors G S := by
    intro i hi
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨j,hj,reaches_sub hsub p⟩
  intro i j _ _ he
  refine ⟨ha he.1,ha he.2.1,?_⟩
  rcases he.2.2 with e | e | ⟨c,hc,e,f⟩
  · exact Or.inl (hsub i e)
  · exact Or.inr (Or.inl (hsub j e))
  · exact Or.inr (Or.inr ⟨c,ha hc,hsub c e,hsub c f⟩)

end SeparationTools

end

section IndependentBlocks

open IdTheory.SetTools

variable {n : ℕ} {G : Graph (Fin n)}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- With independent blocks, the artificial product of their marginals
is their actual joint law. Summing the score then gives a marginal. -/
theorem sum26_independent (hG : Acyclic G) (M : Model G V)
    {A B X : Finset (Fin n)} (hs : DSep G A B ∅)
    (hd : Disjoint (A ∪ B) X) (x : ∀ i, V i) :
    sum26 M.joint A B X (A ∪ B) x = marg M.joint X x := by
  have hzero (z : ∀ i, V i) : marg M.joint ∅ z = 1 := by
    rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG]
  have hw (z : ∀ i, V i) :
      score26 M.joint A B X z = marg M.joint ((A ∪ B) ∪ X) z := by
    have h₁ := condChain M A B ∅ z
    have h₂ := markov hG M hs.symm z
    simp only [union_empty] at h₁ h₂
    rw [h₂, union_comm B A] at h₁
    have h₃ := condChain M (A ∪ B) X ∅ z
    simp only [union_empty] at h₃
    unfold score26
    rw [← mul_assoc, ← h₁, ← h₃]
    simp only [cond, union_empty, hzero, div_one, union_comm X (A ∪ B)]
  simp only [sum26, hw]
  exact sumMargSet M.joint hd x

theorem ratio26_independent (hG : Acyclic G) (M : Model G V)
    {A B : Finset (Fin n)} {t y : Fin n}
    (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B) (hyt : y ≠ t)
    (hs : DSep G A B ∅) (x : ∀ i, V i) :
    ratio26 M.joint A B t y x = cond M.joint {y} {t} x := by
  unfold ratio26
  rw [sum26_outcome M hy hyt,
    sum26_independent hG M hs (by simpa only [disjoint_insert_right,
      disjoint_singleton_right] using And.intro ht hy),
    sum26_independent hG M hs (disjoint_singleton_right.mpr ht)]
  simp only [cond, singleton_union, pair_comm y t]

/-- In particular, no back-door bias can survive when the two blocks
are independent and the ratio is valid. -/
theorem independent_forces_backdoor26 {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hG : Acyclic G) (hr : Binding R t y)
    (hs : DSep G (R 2) (R 3) ∅)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under G {t}) {t} {y} ∅ := by
  obtain ⟨hty,htA,htB,hyA,hyB⟩ := binding_apart hr
  apply noObsBias hG hty.symm
  intro M x
  have he := hv (fun _ => 2) M x
  rwa [eval_ratio26 hr, ratio26_independent hG M
    (by simp [htA,htB]) (by simp [hyA,hyB]) hty.symm hs] at he

end IndependentBlocks

section GraphObstructions

open IdTheory.SetTools

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι}

theorem ancestors_mono26 {S U : Finset ι} (h : S ⊆ U) :
    ancestors G S ⊆ ancestors G U := by
  intro i hi
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨j,h hj,p⟩

/-- Distinct blocks of root variables are independent, even if their
descendants overlap. -/
theorem sep_roots26 {A B : Finset ι} (hd : Disjoint A B)
    (hr : ∀ i ∈ A ∪ B, G i = ∅) : DSep G A B ∅ := by
  have ha : ancestors G (A ∪ B ∪ ∅) = A ∪ B := by
    apply Subset.antisymm
    · intro i hi
      obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
      simp only [union_empty] at hj
      rcases p.cases_tail with e | ⟨k,_,e⟩
      · simpa only [e] using hj
      · rw [hr j hj] at e
        exact (notMem_empty k e).elim
    · simpa only [union_empty] using ancSelf G (A ∪ B)
  have hn (i j : ι) : ¬ moralAdj G (A ∪ B) i j := by
    intro he
    rcases he.2.2 with e | e | ⟨c,hc,e,_⟩
    · rw [hr i he.1] at e; exact notMem_empty _ e
    · rw [hr j he.2.1] at e; exact notMem_empty _ e
    · rw [hr c hc] at e; exact notMem_empty _ e
  have step (S : Finset ι) : addNeighbours G (A ∪ B) ∅ S = S := by
    ext i
    simp [addNeighbours,hn]
  have it (k : ℕ) (S : Finset ι) :
      (addNeighbours G (A ∪ B) ∅)^[k] S = S := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih,step]
  constructor
  · simpa only [DSepDir,ha,sdiff_empty,it] using hd
  · simpa only [DSepDir,union_comm B A,ha,sdiff_empty,it] using hd.symm

end GraphObstructions

section CutBackdoors

open IdTheory.SetTools

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

/-- Cutting incoming edges to all summed variables is enough to expose
an obstruction; outgoing edges of the summed variables stay available. -/
theorem cut_backdoor_absent26 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep (under (bar G (R 2 ∪ R 3)) {t}) {t} {y} ∅ := by
  have sub : (bar G (R 2 ∪ R 3)).Sub G := by
    intro i j hj
    by_cases hi : i ∈ R 2 ∪ R 3
    · simp [bar,hi] at hj
    · simpa [bar,hi] using hj
  apply independent_forces_backdoor26 (acyclic_subgraph hG sub) hr
  · exact sep_roots26 (hr.disjoint 2 3 (by decide))
      (fun i hi => by simp [bar,hi])
  · exact fun card => (hv card).anti sub

theorem cut_common_source_absent26 (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (q : Fin n) :
    ¬ (Reaches (under (bar G (R 2 ∪ R 3)) {t}) q t ∧
       Reaches (under (bar G (R 2 ∪ R 3)) {t}) q y) := by
  rintro ⟨ht,hy⟩
  let J := under (bar G (R 2 ∪ R 3)) {t}
  exact not_sep_of_common_source J J (fun _ => Subset.rfl) t y ∅
    (notMem_empty _) (notMem_empty _) (by simp) q ht hy
    (cut_backdoor_absent26 hG hr hv)

end CutBackdoors

section RatioResponse

open IdTheory.SetTools

variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem valid_score_identity26 (_hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.Valid G V (F.bindSets R) t y) (M : Model G V) (x : ∀ i, V i) :
    sum26 M.joint (R 2) (R 3) {t,y} (R 2 ∪ R 3) x =
      M.effect t y x * sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by
  have he := hv M x
  obtain ⟨hty,_,_,hyA,hyB⟩ := binding_apart hr
  rw [eval_ratio26 hr] at he
  unfold ratio26 at he
  rw [sum26_outcome M (by simp [hyA,hyB]) hty.symm] at he
  exact (div_eq_iff (sum26_pos M _ _ _ _ x).ne').mp he

end RatioResponse

/- Finite model tests adapted from SetShape13. We test the unnormalized
joint law of the treatment and outcome, and sum out treatment only after
the signed outcome has vanished under every treatment intervention. -/
namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
section
def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

theorem inflate_iterate_fixed {n : ℕ}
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

theorem seed_mem_ancestors {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) : S ⊆ ancestors G S := by
  have h (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  simpa [ancestors] using h n

theorem ancestors_parent_closed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using
      inflate_iterate_fixed (addParents G) (fun _ => Finset.subset_union_left) S
  rw [← hf]
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨i, hi, hj⟩

theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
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

theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reach G i j := by
  rw [mem_ancestors_iff_reaches]
  simp

theorem reach_rank {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) : rank s ≤ rank v := by
  induction p with
  | refl => exact le_rfl
  | tail _ he ih => exact ih.trans (hRank _ _ he).le

theorem reach_rank_strict {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hRank : ∀ i, ∀ j ∈ G i, rank j < rank i)
    {s v : Fin n} (p : Reach G s v) (hsv : s ≠ v) : rank s < rank v := by
  cases p with
  | refl => exact (hsv rfl).elim
  | tail p he => exact (reach_rank hRank p).trans_lt (hRank _ _ he)

theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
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

theorem reach_under_of_rank {n : ℕ} {G : Graph (Fin n)}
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

theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

theorem reach_from_sink {n : ℕ} {G : Graph (Fin n)} {s v : Fin n}
    (hs : ∀ i, s ∉ G i) (p : Reach G s v) : s = v := by
  rcases p.cases_head with h | ⟨i, hi, _⟩
  · exact h
  · exact (hs i hi).elim

theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

variable {R : Fin 4 → Finset (Fin n)}

theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

end Sets
def agree {n : ℕ} {card : Fin n → ℕ} (S : Finset (Fin n))
    (z : ∀ i, Fin (card i)) : Finset (∀ i, Fin (card i)) :=
  univ.filter (fun w => ∀ i ∈ S, w i = z i)

theorem mem_agree {n : ℕ} {card : Fin n → ℕ}
    {S : Finset (Fin n)} {z w : ∀ i, Fin (card i)} :
    w ∈ agree S z ↔ ∀ i ∈ S, w i = z i := by
  simp [agree]

theorem marg_eq_agree {n : ℕ} {card : Fin n → ℕ}
    (P : (∀ i, Fin (card i)) → ℝ)
    (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
    marg P S z = ∑ w ∈ agree S z, P w := by
  unfold marg
  apply sum_congr ?_ (fun _ _ => rfl)
  ext w
  simp [agree]

theorem agree_anti {n : ℕ} {card : Fin n → ℕ}
    {S D : Finset (Fin n)} (h : S ⊆ D) (z : ∀ i, Fin (card i)) :
    agree D z ⊆ agree S z :=
  fun _ hw => mem_agree.mpr (fun i hi => mem_agree.mp hw i (h hi))

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

theorem weight_sum (P : (∀ i, Fin (card i)) → ℝ) (hp : ∀ w, 0 < P w)
    (ha : t ∉ A) (hab : Disjoint A B) (z : ∀ i, Fin (card i)) :
    ∑ w ∈ off (A ∪ B) z, cond P A ∅ w * cond P B ∅ w = 1 := by
  classical
  have hpos (H : Finset (Fin n)) : 0 < marg P H z := marg_pos (fun w => (hp w).le) H (hp z)
  induction A using Finset.induction_on with
  | empty =>
    have he (w : ∀ i, Fin (card i)) : cond P ∅ ∅ w = 1 := by
      simp only [cond, empty_union]
      exact div_self (marg_pos (fun v => (hp v).le) _ (hp w)).ne'
    simp only [he, one_mul, empty_union]
    clear he hab
    induction B using Finset.induction_on with
    | empty => simp [off_empty, cond, (hpos ∅).ne']
    | @insert v B hv ih =>
      rw [sum_off_insert hv]
      simp only [sum_cond_added P B ∅ hv (notMem_empty _)]
      exact ih
  | @insert v A hv ih =>
    rw [disjoint_insert_left] at hab
    have hvt : v ≠ t := by rintro rfl; exact ha (mem_insert_self _ _)
    rw [insert_union, sum_off_insert (by simp [hv,hab.1])]
    simp only [const_cond P hab.1 (notMem_empty v), ← sum_mul,
      sum_cond_added P A ∅ hv (notMem_empty _)]
    exact ih (fun h => ha (mem_insert_of_mem h)) hab.2

theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
    (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (he : ∀ c ∈ ancestors G (X ∪ Y ∪ Z),
      ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → (P i ↔ P j)) :
    DSep G X Y Z := by
  have step (A : Finset (Fin n)) (h : A = ancestors G (X ∪ Y ∪ Z))
      (i j : Fin n) (hi : i ∉ Z) (hj : j ∉ Z) (e : moralAdj G A i j) : P i ↔ P j := by
    subst A
    rcases e with ⟨iA,jA,hji|hij|⟨c,hc,hic,hjc⟩⟩
    · exact he i iA i (mem_insert_self _ _) hi j (mem_insert_of_mem hji) hj
    · exact he j jA i (mem_insert_of_mem hij) hi j (mem_insert_self _ _) hj
    · exact he c hc i (mem_insert_of_mem hic) hi j (mem_insert_of_mem hjc) hj
  have inv (U V : Finset (Fin n)) (h : U ∪ V = X ∪ Y)
      (k : ℕ) (i : Fin n)
      (hi : i ∈ (addNeighbours G (ancestors G (U ∪ V ∪ Z)) Z)^[k] (U \ Z)) :
      i ∉ Z ∧ ∃ u ∈ U, (P u ↔ P i) := by
    induction k generalizing i with
    | zero =>
      obtain ⟨hu,hz⟩ := mem_sdiff.mp hi
      exact ⟨hz, i, hu, Iff.rfl⟩
    | succ k ih =>
      simp only [Function.iterate_succ_apply', addNeighbours,mem_union,mem_filter,mem_univ,
        true_and] at hi
      rcases hi with hi | ⟨hz,j,hj,he⟩
      · exact ih i hi
      obtain ⟨hjz,u,hu,hp⟩ := ih j hj
      exact ⟨hz,u,hu,hp.trans (step _ (by rw [h]) j i hjz hz he)⟩
  constructor
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv X Y rfl _ i hi
    exact hy i (mem_sdiff.mp hj).1 (hp.mp (hx u hu))
  · apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨_,u,hu,hp⟩ := inv Y X (union_comm _ _) _ i hi
    exact hy u hu (hp.mpr (hx i (mem_sdiff.mp hj).1))

-- Elementary interpolation on a line of conditional probability tables.
def Degree : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ∀ x y, f x = f y
  | k+1, f => ∀ a, ∃ g, Degree k g ∧ ∀ x, f x - f a = (x-a)*g x

theorem deg_const (k : ℕ) (c : ℝ) : Degree k (fun _ => c) := by
  induction k generalizing c with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact fun _ => ⟨_,ih 0,fun _ => by ring⟩

theorem deg_succ {k : ℕ} {f : ℝ → ℝ} (h : Degree k f) : Degree (k+1) f := by
  induction k generalizing f with
  | zero =>
    exact fun a => ⟨_,deg_const 0 0,fun x => by rw [h x a]; ring⟩
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := h a
    exact ⟨g,ih hg,e⟩

theorem deg_mono {k l : ℕ} {f : ℝ → ℝ} (h : Degree k f) (e : k ≤ l) :
    Degree l f := by
  induction e with
  | refl => exact h
  | step _ ih => exact deg_succ ih

theorem deg_add {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g) :
    Degree k (fun x => f x + g x) := by
  induction k generalizing f g with
  | zero => exact fun x y => congrArg₂ (· + ·) (hf x y) (hg x y)
  | succ k ih =>
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    refine ⟨_,ih hp hq,fun x => ?_⟩
    rw [mul_add,← ep,← eq]
    ring

theorem deg_scale {k : ℕ} {f : ℝ → ℝ} (hf : Degree k f) (c : ℝ) :
    Degree k (fun x => c * f x) := by
  induction k generalizing f with
  | zero => exact fun x y => congrArg (c * ·) (hf x y)
  | succ k ih =>
    intro a
    obtain ⟨g,hg,e⟩ := hf a
    refine ⟨_,ih hg,fun x => ?_⟩
    rw [← mul_sub, e]
    ring

theorem deg_mul {k l : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree l g) :
    Degree (k+l) (fun x => f x * g x) := by
  induction k generalizing f with
  | zero =>
    rw [zero_add, show (fun x => f x * g x) = (fun x => f 0 * g x) from
      funext (fun x => congrArg (· * g x) (hf x 0))]
    exact deg_scale hg _
  | succ k ih =>
    rw [Nat.succ_add]
    intro a
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := deg_succ hg a
    refine ⟨_,deg_add (ih hp) (deg_mono (deg_scale hq (f a)) (by omega)),fun x => ?_⟩
    change f x * g x - f a * g a = (x-a)*(p x * g x + f a * q x)
    rw [mul_add, ← mul_assoc, ← ep, mul_left_comm (x-a) (f a), ← eq]
    ring

theorem deg_eq {k : ℕ} {f g : ℝ → ℝ} (hf : Degree k f) (hg : Degree k g)
    {b : ℝ} (hb : 0 < b) (h : ∀ x, 0 < x → x < b → f x = g x) : f = g := by
  induction k generalizing f g b with
  | zero =>
    funext x
    exact (hf x (b/2)).trans ((h _ (half_pos hb) (half_lt_self hb)).trans (hg _ _))
  | succ k ih =>
    let a := b/2
    have ha := h a (half_pos hb) (half_lt_self hb)
    obtain ⟨p,hp,ep⟩ := hf a
    obtain ⟨q,hq,eq⟩ := hg a
    have he : p = q := by
      apply ih hp hq (half_pos hb)
      intro x hx hxa
      apply mul_left_cancel₀ (sub_ne_zero.mpr (ne_of_lt hxa))
      rw [← ep,← eq,ha,h x hx (hxa.trans (half_lt_self hb))]
    funext x
    exact sub_left_inj.mp (by rw [← ha] at eq; rw [ep x, eq x, he] :
      f x - f a = g x - f a)

def Pol (f : ℝ → ℝ) := ∃ k, Degree k f

theorem pol_add {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z + g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨k+l,deg_add (deg_mono hk (by omega)) (deg_mono hl (by omega))⟩

theorem pol_mul {f g : ℝ → ℝ} (hf : Pol f) (hg : Pol g) :
    Pol (fun z => f z * g z) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  exact ⟨_,deg_mul hk hl⟩

theorem pol_sum {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∑ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 0) from ⟨0,deg_const 0 0⟩)
  | insert i S hi ih => simp only [sum_insert hi]; exact pol_add (h i) ih

theorem pol_prod {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (h : ∀ i, Pol (f i)) :
    Pol (fun z => ∏ i ∈ S, f i z) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (show Pol (fun _ => 1) from ⟨0,deg_const 0 1⟩)
  | insert i S hi ih => simp only [prod_insert hi]; exact pol_mul (h i) ih

theorem interpolate_sum {ι : Type} (S : Finset ι)
    (f g : ι → ℝ → ℝ) (q : ℝ → ℝ) (hf : ∀ i, Pol (f i)) (hg : ∀ i, Pol (g i))
    (hq : Pol q) (hn : ∀ i, ∀ z, 0 < z → z ≤ 1 → 0 < g i z)
    {b : ℝ} (hb : 0 < b) (hle : b ≤ 1)
    (h : ∀ z, 0 < z → z < b → ∑ i ∈ S, f i z / g i z = q z) :
    ∑ i ∈ S, f i 1 / g i 1 = q 1 := by
  classical
  let F (z : ℝ) := ∑ i ∈ S, f i z * ∏ j ∈ S.erase i, g j z
  let G (z : ℝ) := ∏ i ∈ S, g i z
  have eq (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1) :
      F z = (∑ i ∈ S, f i z / g i z) * G z := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    unfold G
    rw [← mul_prod_erase _ _ hi, ← mul_assoc, div_mul_cancel₀ _ (hn i z hz hz').ne']
  have hp : Pol F := pol_sum S (fun i x => f i x * ∏ j ∈ S.erase i, g j x)
    (fun i => pol_mul (hf i) (pol_prod _ _ hg))
  obtain ⟨k,hk⟩ := hp
  obtain ⟨l,hl⟩ := pol_mul hq (pol_prod S g hg)
  have e : F = fun z => q z * G z := by
    apply deg_eq (deg_mono hk (show k ≤ k+l by omega)) (deg_mono hl (by omega)) hb
    intro z hz hz'
    rw [eq z hz (hz'.le.trans hle), h z hz hz']
  have hG : 0 < G 1 := prod_pos (fun i _ => hn i 1 zero_lt_one le_rfl)
  exact mul_right_cancel₀ hG.ne' ((eq 1 zero_lt_one le_rfl).symm.trans (congrFun e 1))

end Obstacles

end

section
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- Testing the formula against any real function of the outcome.
theorem test_marginal (P : (∀ i, Fin (card i)) → ℝ)
    (y : Fin n) (g : Fin (card y) → ℝ) (hy : y ∉ A)
    (z : ∀ i, Fin (card i)) :
    ∑ v, g v * marg P (insert y A) (Function.update z y v) =
      marg (fun w => g (w y) * P w) A z := by
  classical
  simp only [marg, sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  have e (v : Fin (card y)) : (∀ i ∈ insert y A, w i = Function.update z y v i) ↔
      w y = v ∧ (∀ i ∈ A, w i = z i) := by
    simp only [forall_mem_insert,Function.update_self]
    exact and_congr_right fun _ => forall₂_congr fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hy)]
  simp only [e, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]

theorem weighted_valid (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i)) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (insert t (R 2 ∪ R 3)) z / marg M.joint (R 2 ∪ R 3) z))) =

      (∑ w, g (w y) * M.doJoint {t} x w) * sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by
  classical
  obtain ⟨ty,_,_,ya,yb,_⟩ := apart hr
  have yu : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  have yn : y ∉ (insert t (R 2 ∪ R 3)) := by simp [yu, Ne.symm ty]
  have eq (v : Fin (card y)) :
      (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
          (marg M.joint (insert y (insert t (R 2 ∪ R 3))) (Function.update z y v) /
            marg M.joint (R 2 ∪ R 3) z))) =
      marg (M.doJoint {t} x) (insert y ∅) (Function.update x y v) * sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by

    let d := sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3)
    have dy : d (Function.update x y v) = d x := by
      unfold d sum26
      symm
      apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at *
        intro i hi
        by_cases h : i = y
        · subst i; simp
        simp [Function.update_of_ne h,hz i hi]
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at *
        intro i hi
        by_cases h : i = y
        · subst i; simp
        simpa [Function.update_of_ne h] using hz i hi
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at hz
        have h := hz y yu
        simp [← h]
      · intro z hz
        simp only [off,mem_filter,mem_univ,true_and] at hz
        have h := hz y yu
        rw [Function.update_self] at h
        simp [← h]
      · intro z _
        have cm (S H) (h : y ∉ S ∪ H) :
            cond M.joint S H (Function.update z y v) = cond M.joint S H z :=
          cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _

        unfold score26
        rw [cm (R 2) _ (by simp [ya]),cm (R 3) _ (by simp [yb]),cm {t} _ (by simp [yu,ty.symm])]
    have e := valid_score_identity26 hG hr (hv card) M (Function.update x y v)
    unfold d at dy
    rw [dy,Model.effect,M.doJoint_congr {t} (x0' := x)
      (by simp [Function.update_of_ne ty])] at e
    rw [insert_empty,← e]
    unfold sum26 score26
    apply sum_nbij' (fun z => Function.update z y v) (fun z => Function.update z y (x y))
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simp [Function.update_of_ne h,hz i hi]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at *
      intro i hi
      by_cases h : i = y
      · subst i; simp
      simpa [Function.update_of_ne h] using hz i hi
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      simp [← h]
    · intro z hz
      simp only [off,mem_filter,mem_univ,true_and] at hz
      have h := hz y yu
      rw [Function.update_self] at h
      simp [← h]
    · intro z _
      have cm (S H) (h : y ∉ S ∪ H) :
          cond M.joint S H (Function.update z y v) = cond M.joint S H z :=
        cond_congr _ _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi h) _ _
      rw [cm (R 2) _ (by simp [ya]),cm (R 3) _ (by simp [yb])]

      simp only [cond, insert_union,singleton_union]
      rw [insert_comm t y,marg_congr M.joint (R 2 ∪ R 3) (z' := z)
        (z := Function.update z y v) (fun i hi => Function.update_of_ne
          (ne_of_mem_of_not_mem hi yu) _ _)]
  have e := congrArg (fun f : Fin (card y) → ℝ => ∑ v, g v * f v) (funext eq)

  simp only [← mul_assoc,← sum_mul] at e
  rw [test_marginal _ _ _ (notMem_empty _) _,marg_empty] at e
  rw [← e]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := off _ _)]
  apply sum_congr rfl
  intro z _
  rw [← test_marginal M.joint y g yn z, sum_div, mul_sum, mul_sum]
  apply sum_congr rfl
  intro v _
  ring

theorem weighted_zero (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ) (x : ∀ i, Fin (card i))
    (hz : ∀ u, (∑ w, g (w y) * M.doJoint {t} u w) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w) (R 2 ∪ R 3) z / marg M.joint (R 2 ∪ R 3) z))) = 0 := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  have ts : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have e (v : Fin (card t)) := weighted_valid hG hr hv M g (Function.update x t v)
  simp only [hz,zero_mul] at e
  refine Eq.trans ?_ ((sum_congr (s₁ := univ) rfl (fun v _ => e v)).trans (sum_const_zero))
  have point (f : (∀ i, Fin (card i)) → ℝ) :
      (∑ v, ∑ z ∈ off (R 2 ∪ R 3) (Function.update x t v), f z) =
      ∑ z ∈ off (insert t (R 2 ∪ R 3)) x, f z := by
    rw [← sum_biUnion]
    · congr 1
      ext z
      simp only [mem_biUnion,off,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨v,h⟩ i hi
        obtain ⟨ne,ns⟩ := not_or.mp (mt mem_insert.mpr hi)
        exact (h i ns).trans (Function.update_of_ne ne _ _)
      · intro h
        refine ⟨z t,fun i hi => ?_⟩
        by_cases eq : i = t
        · subst i; simp
        rw [Function.update_of_ne eq,h i (by simp [eq,hi])]
    intro v _ w _ ne
    exact disjoint_left.mpr fun z hv hw => ne (by
      simp only [off,mem_filter,mem_univ,true_and] at hv hw
      have h := (hv t ts).symm.trans (hw t ts)
      simpa only [Function.update_self] using h)
  rw [point,sum_off_insert ts]
  apply sum_congr rfl
  intro z _
  have et (v : Fin (card t)) :
      marg M.joint (R 2 ∪ R 3) (Function.update z t v) = marg M.joint (R 2 ∪ R 3) z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ts) _ _
  simp only [const_cond M.joint ta (notMem_empty _),const_cond M.joint tb (notMem_empty _),
    et,← mul_sum,← sum_div]
  rw [sum_marg_insert (fun w => g (w y) * M.joint w) ts z]

theorem test_transfer (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ R 3) z = 0)

    (target : ∀ x S, Disjoint S ({t} : Finset (Fin n)) →
      ∑ w, g (w y) * M.doJoint {t} x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) =
      0 := by
  let D : Finset (Fin n) := {t}
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (R 2 ∪ R 3) z
  let goal : ℝ := 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (R 2 ∪ R 3) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∀ x, (∑ w, g (w y) * N.doJoint {t} x w) = 0 := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    intro x
    change (∑ w, g (w y) * N.doJoint D x w) = 0
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro J hJ
    have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
    have h := congrArg ((1-s)^J.card * ·) (target x J dj)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let d : Finset (Fin n) := ∅
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z * q z)
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (a ∪ b) z)
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring
  have frac (z s) :
      numer z s / denom z s = cond (P s) a d z *
        (cond (P s) b ∅ z * (q z / marg (P s) (a ∪ b) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le

      have eq := weighted_zero hG hr hv N g x he
      rw [e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [show goal = 0 from rfl,mul_zero,← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b ∅ z * (_ / marg (P s) (a ∪ b) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

end
end
end Nets26

/- Each marked arrow carries an independent sign. Summing over its
two values cancels a product if the marked rows include just one end.
Connectivity leaves only the full product in the observational test. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
-- A set of marked tables, connected by arrows whose tails are outside
-- the conditioning set A. Each of these arrows will get an independent sign.
structure Network (G : Graph (Fin n)) (A : Finset (Fin n)) (t y : Fin n) where
  H : Finset (Fin n)
  E : Finset (Fin n × Fin n)
  start : y ∈ H
  edge : ∀ e ∈ E, e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ A ∧ e.1 ∈ G e.2
  exit : ∀ i ∈ H, i ∉ A → i ≠ y → ∃ j, (i,j) ∈ E
  connected : ∀ S ⊆ H, y ∈ S → (∀ e ∈ E, e.1 ∈ S ↔ e.2 ∈ S) → S = H

noncomputable def signs (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (i : Fin n) :=
    ∏ e ∈ E, ((if i = e.1 then bit e.1 e.2 else (1 : ℝ)) *
               (if i = e.2 then bit e.1 e.2 else (1 : ℝ)))

theorem signs_prod (E : Finset (Fin n × Fin n))
    (bit : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    (∏ i ∈ S, signs E bit i) =
    ∏ e ∈ E, ((if e.1 ∈ S then bit e.1 e.2 else (1 : ℝ)) *
               (if e.2 ∈ S then bit e.1 e.2 else (1 : ℝ))) := by
  unfold signs
  rw [prod_comm]
  simp only [prod_mul_distrib,prod_ite_eq']

theorem sign_cut {E : Finset (Fin n × Fin n)}
    {bit bit' : Fin n → Fin n → ℝ} {i j : Fin n} (S : Finset (Fin n))
    (e : (i,j) ∈ E) (cut : ¬ (i ∈ S ↔ j ∈ S))
    (diff : bit' i j = -bit i j)
    (same : ∀ a b, (a,b) ≠ (i,j) → bit' a b = bit a b) :
    (∏ k ∈ S, signs E bit' k) = -(∏ k ∈ S, signs E bit k) := by
  rw [signs_prod,signs_prod,← mul_prod_erase _ _ e,← mul_prod_erase _ _ e]
  let z (b : Fin n → Fin n → ℝ) (u : Fin n × Fin n) :=
    (if u.1 ∈ S then b u.1 u.2 else 1) * (if u.2 ∈ S then b u.1 u.2 else 1)
  have eq : ∏ u ∈ E.erase (i,j), z bit' u = ∏ u ∈ E.erase (i,j), z bit u := by
    refine prod_congr rfl fun u hu => ?_
    unfold z
    rw [same _ _ (ne_of_mem_erase hu)]
  change z bit' (i,j) * (∏ u ∈ E.erase (i,j), z bit' u) =
    -(z bit (i,j) * (∏ u ∈ E.erase (i,j), z bit u))
  rw [eq,← neg_mul]
  congr 1
  simp only [z,diff]
  split_ifs <;> first | ring1 | tauto

abbrev Shade (n : ℕ) := Fin n → Bool
abbrev Colors (n m : ℕ) := Fin (Fintype.card (Fin m × Shade n))

variable {m : ℕ}
noncomputable def paint (n m : ℕ) := Fintype.equivFin (Fin m × Shade n)
noncomputable def core (v : Colors n m) : Fin m := ((paint n m).symm v).1
noncomputable def tint (v : Colors n m) (j : Fin n) : ℝ :=
  if ((paint n m).symm v).2 j then 1 else -1
noncomputable def toggle (v : Colors n m) (j : Fin n) : Colors n m :=
  let z := (paint n m).symm v
  paint n m (z.1, Function.update z.2 j (!z.2 j))
theorem toggled (v : Colors n m) (j : Fin n) :
    toggle (toggle v j) j = v ∧ core (toggle v j) = core v ∧
    tint (toggle v j) j = -tint v j ∧
    (∀ i, i ≠ j → tint (toggle v j) i = tint v i) := by
  simp only [toggle,core,tint,Equiv.symm_apply_apply,Function.update_self,
    Function.update_idem,Bool.not_not,Function.update_eq_self,Prod.mk.eta,
    Equiv.apply_symm_apply,true_and]
  constructor
  · cases ((paint n m).symm v).2 j <;> simp
  intro i hi
  rw [Function.update_of_ne hi]

abbrev Scene (n m : ℕ) := Fin n → Colors n m

noncomputable def reverseBit (w : Scene n m) (i j : Fin n) : Scene n m :=
  Function.update w i (toggle (w i) j)

theorem reverse_prop (w : Scene n m) (i j : Fin n) :
    reverseBit (reverseBit w i j) i j = w ∧ core ∘ reverseBit w i j = core ∘ w ∧
    tint (reverseBit w i j i) j = -tint (w i) j ∧
    (∀ a b, (a,b) ≠ (i,j) → tint (reverseBit w i j a) b = tint (w a) b) := by
  have h := toggled (w i) j
  simp only [reverseBit,Function.update_self,Function.update_idem,h.1,Function.update_eq_self]
  refine ⟨trivial,?_,h.2.2.1,?_⟩
  · funext a
    by_cases e : a = i
    · subst a; simp [h.2.1]
    simp [e]
  intro a b ne
  by_cases e : a = i
  · subst a
    rw [Function.update_self]
    exact h.2.2.2 b (fun e => ne (by rw [e]))
  rw [Function.update_of_ne e]

theorem vanish {ι : Type} (s : Finset ι) (f : ι → ℝ)
    (u : ι → ι) (inv : ∀ w, u (u w) = w) (mem : ∀ w ∈ s, u w ∈ s)
    (neg : ∀ w, f (u w) = -f w) : ∑ w ∈ s, f w = 0 := by
  apply sum_involution (fun w _ => u w)
  · intro w _; rw [neg]; ring
  · intro w _ h e
    have he := neg w
    rw [e] at he
    exact h (by linarith)
  · exact mem
  · exact fun w _ => inv w

noncomputable def marked (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (i : Fin n) (w : Scene n m) : ℝ :=
  if i ∈ N.H then K i (core ∘ w) *
    ((if i = y then tint (w y) y else 1) * signs N.E (tint ∘ w) i) else 0

theorem marked_prod (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (hs : S ⊆ N.H)
    (w : Scene n m) :
    (∏ i ∈ S, marked N K i w) = (∏ i ∈ S, K i (core ∘ w)) *
    ((if y ∈ S then tint (w y) y else 1) * ∏ i ∈ S, signs N.E (tint ∘ w) i) := by
  unfold marked
  rw [prod_congr rfl (fun i hi => ite_eq_left (hs hi))]
  simp only [prod_mul_distrib,prod_ite_eq']

theorem marked_all (N : Network G A t y)
    (K : Fin n → (Fin n → Fin m) → ℝ) (w : Scene n m) :
    tint (w y) y * (∏ i ∈ N.H, marked N K i w) = ∏ i ∈ N.H, K i (core ∘ w) := by
  have sq (a b : Fin n) : tint (w a) b * tint (w a) b = 1 := by
    unfold tint; split <;> norm_num
  rw [marked_prod N K _ Subset.rfl,ite_eq_left N.start, signs_prod]
  have eq : (∏ e ∈ N.E,
    ((if e.1 ∈ N.H then tint (w e.1) e.2 else 1) *
    (if e.2 ∈ N.H then tint (w e.1) e.2 else 1))) = 1 := by
    apply prod_eq_one
    intro e he
    rw [ite_eq_left (N.edge e he).1,ite_eq_left (N.edge e he).2.1,sq]
  simp only [Function.comp_apply,eq,mul_one]
  rw [mul_left_comm, sq, mul_one]

theorem not_loop (hG : Acyclic G) (N : Network G A t y) (i : Fin n) :
    (i,i) ∉ N.E := by
  obtain ⟨r,hr⟩ := hG
  exact fun h => lt_irrefl _ (hr i i (N.edge _ h).2.2.2)

theorem marked_zero (hG : Acyclic G) (hy : y ∉ A)
    (N : Network G A t y) (K : Fin n → (Fin n → Fin m) → ℝ)

    (S : Finset (Fin n)) (ok : Fin n → Prop) (oy : ok y)
    (cut : S ⊆ N.H → y ∈ S → ∃ e ∈ N.E, ok e.1 ∧ ¬ (e.1 ∈ S ↔ e.2 ∈ S))
    (D : Finset (Scene n m)) (P : Scene n m → ℝ)
    (hD : ∀ i ∉ A, i ∈ N.H → ok i → ∀ j w, w ∈ D → reverseBit w i j ∈ D)
    (hP : ∀ i ∉ A, i ∈ N.H → ok i → ∀ j w, P (reverseBit w i j) = P w) :
    ∑ w ∈ D, tint (w y) y * P w * ∏ i ∈ S, marked N K i w = 0 := by
  classical
  by_cases sub : S ⊆ N.H
  case neg =>
    obtain ⟨i,hi,ni⟩ := not_subset.mp sub
    exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [marked,ni]),mul_zero]
  have nt (i) (h : i ∈ N.H) := h
  by_cases ys : y ∈ S

  · obtain ⟨⟨i,j⟩,e,oi,cut⟩ := cut sub ys
    have ia : i ∉ A := (N.edge _ e).2.2.1
    have it : i ∈ N.H := nt i (N.edge _ e).1
    apply vanish D _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1) (hD i ia it oi j)
    intro w
    have r := reverse_prop w i j
    have yy : (y,y) ≠ (i,j) := fun h => not_loop hG N y (h.symm ▸ e)
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP i ia it oi, r.2.1, r.2.2.2 _ _ yy,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r.2.2.1 r.2.2.2]
    ring
  · have yt := nt y N.start
    apply vanish D _ (fun w => reverseBit w y y) (fun w => (reverse_prop w y y).1) (hD y hy yt oy y)
    intro w
    have r := reverse_prop w y y
    rw [marked_prod _ _ _ sub,marked_prod N K S sub w, hP y hy yt oy, r.2.1, r.2.2.1,ite_eq_right ys]
    have eq (i : Fin n) : signs N.E (tint ∘ reverseBit w y y) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have h : (e.1,e.2) ≠ (y,y) := fun h => not_loop hG N y (h ▸ he)
      simp only [Function.comp_apply,r.2.2.2 _ _ h]
    simp only [eq,ys,ite_false]
    ring

theorem marked_local (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (i : Fin n) (w w' : Scene n m) (h : ∀ j ∈ insert i (G i), w j = w' j) :
    marked N K i w = marked N K i w' := by
  have s : signs N.E (tint ∘ w) i = signs N.E (tint ∘ w') i := by
    apply prod_congr rfl
    intro e he
    by_cases ei : i = e.1
    · rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert.mpr (Or.inl ei.symm))]
    by_cases ej : i = e.2
    · subst i
      rw [Function.comp_apply,Function.comp_apply,h e.1 (mem_insert_of_mem (N.edge _ he).2.2.2)]
    simp [ei,ej]
  unfold marked
  rw [s,loc i (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  by_cases e : i = y
  · subst i; rw [h y (mem_insert_self _ _)]
  simp [e]

theorem marked_bound (N : Network G A t y) {K : Fin n → (Fin n → Fin m) → ℝ}
    (bound : ∀ i w, |K i w| ≤ 1) (i : Fin n) (w : Scene n m) :
    -1 ≤ marked N K i w := by
  have abs (a b : Fin n) : |tint (w a) b| = 1 := by
    unfold tint; split <;> norm_num
  apply (abs_le.mp (show |marked N K i w| ≤ 1 from ?_)).1
  unfold marked
  split
  · rw [abs_mul,abs_mul]
    have h : |signs N.E (tint ∘ w) i| = 1 := by
      unfold signs
      rw [show ∀ (s : Finset (Fin n × Fin n)) (f : Fin n × Fin n → ℝ), |∏ i ∈ s, f i| = ∏ i ∈ s, |f i| by
        intro s f
        induction s using Finset.induction_on with
        | empty => simp
        | insert i s h ih => rw [prod_insert h,prod_insert h,abs_mul,ih]]
      apply prod_eq_one
      intro e _
      rw [abs_mul]
      split_ifs <;> simp [abs]
    rw [h]
    split <;> simpa [abs] using bound i (core ∘ w)
  · simp

noncomputable def wide (M : Model G (fun _ => Fin m)) :
    Model G (fun _ => Colors n m) where
  cpt i w v := M.cpt i (core ∘ w) (core v) / Fintype.card (Shade n)
  local_ i w w' h := by rw [M.local_ _ (core ∘ w) (core ∘ w') (fun j hj => congrArg core (h j hj))]
  pos i w v := div_pos (M.pos _ _ _) (Nat.cast_pos.mpr Fintype.card_pos)
  norm i w := by
    rw [← (paint n m).sum_comp, Fintype.sum_prod_type]
    have h : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ h,M.norm]

theorem core_update (w : Scene n m) (i : Fin n) (v : Colors n m) :
    core ∘ Function.update w i v = Function.update (core ∘ w) i (core v) := by
  funext j
  by_cases e : j = i <;> simp [e]

theorem marked_norm (hG : Acyclic G) (N : Network G A t y)
    (M : Model G (fun _ => Fin m)) (K : Fin n → (Fin n → Fin m) → ℝ)
    (norm : ∀ i ∈ N.H, i ∈ A → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)
    (i : Fin n) (w : Scene n m) :
    ∑ v, (wide M).cpt i w v * marked N K i (Function.update w i v) = 0 := by
  classical
  by_cases hi : i ∈ N.H
  case neg => simp [marked,hi]
  by_cases ha : i ∈ A ∧ i ≠ y
  · have sig (v) : signs N.E (tint ∘ Function.update w i v) i = signs N.E (tint ∘ w) i := by
      apply prod_congr rfl
      intro e he
      have ni : e.1 ≠ i := ne_of_mem_of_not_mem ha.1 (N.edge e he).2.2.1 |>.symm
      simp only [Function.comp_apply,Function.update_of_ne ni]
    simp only [marked,ite_eq_left hi,ite_eq_right ha.2,sig,wide,one_mul,core_update]
    rw [← (paint n m).sum_comp,Fintype.sum_prod_type]
    simp only [core,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul]
    have nn := norm i hi ha.1 (core ∘ w)
    have hs : (Fintype.card (Shade n) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    rw [← zero_mul (signs N.E (tint ∘ w) i),← nn,sum_mul]
    refine sum_congr rfl fun u _ => ?_
    rw [← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hs]
  obtain ⟨j,hj⟩ : ∃ j, (i = y ∧ j = y) ∨ ((i,j) ∈ N.E ∧ i ≠ y) := by
    by_cases e : i = y
    · exact ⟨y,Or.inl ⟨e,rfl⟩⟩
    obtain ⟨j,h⟩ := N.exit i hi (fun h => ha ⟨h,e⟩) e
    exact ⟨j,Or.inr ⟨h,e⟩⟩
  apply vanish _ _ (fun v => toggle v j) (fun v => (toggled v j).1) (fun _ _ => mem_univ _)
  intro v
  let z := Function.update w i v
  have eq : Function.update w i (toggle v j) = reverseBit z i j := by simp [reverseBit,z]
  have h := reverse_prop z i j
  have wideeq : (wide M).cpt i w (toggle v j) = (wide M).cpt i w v := by
    simp only [wide,(toggled v j).2.1]
  rw [wideeq,eq]
  change _ = -(_ * marked N K i z)
  simp only [marked,ite_eq_left hi,h.2.1]
  rcases hj with ⟨rfl,rfl⟩|⟨e,iy⟩
  · have sig : signs N.E (tint ∘ reverseBit z j j) j = signs N.E (tint ∘ z) j := by
      apply prod_congr rfl
      intro a he
      have ne : (a.1,a.2) ≠ (j,j) := fun h => not_loop hG N j (h ▸ he)
      simp only [Function.comp_apply,h.2.2.2 _ _ ne]
    rw [sig]; simp [h.2.2.1]
  · have ji : j ≠ i := fun e' => not_loop hG N i (e' ▸ e)
    have sig := sign_cut (bit' := tint ∘ reverseBit z i j) (bit := tint ∘ z) {i} e
      (by simp [ji]) h.2.2.1 h.2.2.2
    rw [prod_singleton,prod_singleton] at sig
    simp [iy,sig]

noncomputable def tagSet (S : Finset (Fin n)) : Finset (Fin n → Shade n) :=
  univ.filter fun b => ∀ i ∈ S, b i = fun _ => false

theorem expand_sum (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ agree S x, f (core ∘ z)) =
      ((tagSet S).card : ℝ) * marg f S (core ∘ x) := by
  classical
  let enc := paint n m
  let tag (z : Scene n m) (i : Fin n) := (enc.symm (z i)).2
  let pack (w : Fin n → Fin m) (b : Fin n → Shade n) (i : Fin n) :=
    enc (w i,if i ∈ S then tag x i else b i)
  let unpack (z : Scene n m) (i : Fin n) := if i ∈ S then (fun _ => false) else tag z i
  have cp (w b) : core ∘ pack w b = w := by funext i; simp [core,pack,enc]
  rw [marg_eq_agree,← nsmul_eq_mul,← sum_const,← sum_product']
  apply sum_nbij' (fun z => (unpack z,core ∘ z)) (fun p => pack p.2 p.1)
  · intro z hz
    refine mem_product.mpr ⟨by simp [tagSet,unpack]; intros; simp_all,?_⟩
    exact mem_agree.mpr fun i hi => congrArg core (mem_agree.mp hz i hi)
  · intro p hp
    refine mem_agree.mpr fun i hi => ?_
    have h : p.2 i = core (x i) := mem_agree.mp (mem_product.mp hp).2 _ hi
    simp [pack,h,hi,tag,core,enc]
  · intro z hz
    funext i
    by_cases h : i ∈ S
    · simp [pack,h,tag,core,enc,mem_agree.mp hz i h]
    · simp [pack,h,tag,core,enc,unpack]
  · intro p hp
    refine Prod.ext ?_ (cp _ _)
    funext i
    have ht := (mem_product.mp hp).1
    simp only [tagSet,mem_filter,mem_univ,true_and] at ht
    by_cases h : i ∈ S
    · exact (ite_eq_left h).trans (ht i h).symm
    simp [unpack,tag,pack,h]
  · intro z _; rfl

theorem wide_marg (M : Model G (fun _ => Fin m)) (S : Finset (Fin n))
    (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    marg (fun z => (wide M).joint z * f (core ∘ z)) S x =
      ((tagSet S).card / (Fintype.card (Shade n) : ℝ)^n) *
      marg (fun z => M.joint z * f z) S (core ∘ x) := by
  rw [marg_eq_agree,div_mul_eq_mul_div,← expand_sum, sum_div]
  apply sum_congr rfl
  intro w _
  simp only [wide,Model.joint,prod_div_distrib,prod_const,card_univ,Fintype.card_fin,div_mul_eq_mul_div]
  rfl

theorem expand_off (S : Finset (Fin n)) (x : Scene n m) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off S x, f (core ∘ z)) =
      ((tagSet Sᶜ).card : ℝ) * ∑ z ∈ off S (core ∘ x), f z := by
  have h := expand_sum Sᶜ x f
  simpa [agree,off,marg] using h

theorem projected_do (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (x : Scene n m) (D : Finset (Fin n)) (f : (Fin n → Fin m) → ℝ) :
    (∑ z, (wide M).doJoint D x z * f (core ∘ z)) =
      ∑ z, M.doJoint D (core ∘ x) z * f z := by
  let W := univ \ D
  let c := (tagSet D).card / (Fintype.card (Shade n) : ℝ)^W.card
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z, (wide M).doJoint D x z * g (core ∘ z)) =
        c * ∑ z, M.doJoint D (core ∘ x) z * g z := by
    let h (z : Fin n → Fin m) := (∏ i ∈ W, M.cpt i z (z i)) * g z
    have eq : (∑ z, M.doJoint D (core ∘ x) z * g z) = marg h D (core ∘ x) := by
      simp only [Model.doJoint,marg,h,W,sum_filter,ite_mul,zero_mul]
    rw [eq]
    unfold c
    rw [div_mul_eq_mul_div,← expand_sum,sum_div]
    simp only [wide,Model.doJoint,prod_div_distrib,prod_const,agree,sum_filter,h,W,
      ite_mul,zero_mul,div_mul_eq_mul_div]
    rfl
  have one := expand (fun _ => 1)
  simp only [mul_one, Model.sum_doJoint _ hG] at one
  rw [expand,← one,one_mul]

theorem projected_adjust (M : Model G (fun _ => Fin m))
    (x : Scene n m) (ha : t ∉ A) (hab : Disjoint A B) (f : (Fin n → Fin m) → ℝ) :
    (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
      (cond (wide M).joint B ∅ z * f (core ∘ z))) =
    ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
      (cond M.joint B ∅ z * f z) := by
  let r (S : Finset (Fin n)) := (tagSet S).card / (Fintype.card (Shade n) : ℝ)^n
  let c := (r (A ∪ ∅) / r ∅) * (r (B ∪ ∅) / r ∅) *
    (tagSet (A ∪ B)ᶜ).card
  have wc (z : Scene n m) (U V : Finset (Fin n)) :
      cond (wide M).joint U V z = r (U ∪ V) / r V * cond M.joint U V (core ∘ z) := by
    have e (S : Finset (Fin n)) : marg (wide M).joint S z = r S * marg M.joint S (core ∘ z) := by
      simpa only [mul_one] using wide_marg M S z (fun _ => 1)
    rw [cond,cond,e,e,div_mul_div_comm]
  have expand (g : (Fin n → Fin m) → ℝ) :
      (∑ z ∈ off (A ∪ B) x, cond (wide M).joint A ∅ z *
        (cond (wide M).joint B ∅ z * g (core ∘ z))) =
      c * ∑ z ∈ off (A ∪ B) (core ∘ x), cond M.joint A ∅ z *
        (cond M.joint B ∅ z * g z) := by
    unfold c
    rw [mul_assoc _ ((tagSet (A ∪ B)ᶜ).card : ℝ),← expand_off, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [wc,wc]
    ring
  have one := expand (fun _ => 1)
  simp only [mul_one,weight_sum _ (joint_pos _) ha hab] at one
  rw [expand,← one,one_mul]

theorem tagged_sum (S : Finset (Fin n)) (x : Scene n m)
    (f : (Fin n → Fin m) → ℝ) (g : (Fin n → Shade n) → ℝ)
    (hz : marg f S (core ∘ x) = 0) :
    (∑ z ∈ agree S x, f (core ∘ z) * g (fun i => ((paint n m).symm (z i)).2)) = 0 := by
  classical
  let enc := paint n m
  let tag (z : Scene n m) (i : Fin n) := (enc.symm (z i)).2
  let pack (w : Fin n → Fin m) (b : Fin n → Shade n) (i : Fin n) :=
    enc (w i,if i ∈ S then tag x i else b i)
  let unpack (z : Scene n m) (i : Fin n) := if i ∈ S then (fun _ => false) else tag z i
  have cp (w b) : core ∘ pack w b = w := by funext i; simp [core,pack,enc]

  let val (b : Fin n → Shade n) (i : Fin n) := if i ∈ S then tag x i else b i
  have zer : (∑ b ∈ tagSet S, ∑ u ∈ agree S (core ∘ x), f u * g (val b)) = 0 := by
    rw [marg_eq_agree] at hz
    simp only [← sum_mul,hz,zero_mul,sum_const_zero]
  rw [← zer,← sum_product']
  apply sum_nbij' (fun z => (unpack z,core ∘ z)) (fun p => pack p.2 p.1)
  · intro z hz
    refine mem_product.mpr ⟨by simp [tagSet,unpack]; intros; simp_all,?_⟩
    exact mem_agree.mpr fun i hi => congrArg core (mem_agree.mp hz i hi)
  · intro p hp
    refine mem_agree.mpr fun i hi => ?_
    have h : p.2 i = core (x i) := mem_agree.mp (mem_product.mp hp).2 _ hi
    simp [pack,h,hi,tag,core,enc]
  · intro z hz
    funext i
    by_cases h : i ∈ S
    · simp [pack,h,tag,core,enc,mem_agree.mp hz i h]
    · simp [pack,h,tag,core,enc,unpack]
  · intro p hp
    refine Prod.ext ?_ (cp _ _)
    funext i
    have ht := (mem_product.mp hp).1
    simp only [tagSet,mem_filter,mem_univ,true_and] at ht
    by_cases h : i ∈ S
    · exact (ite_eq_left h).trans (ht i h).symm
    simp [unpack,tag,pack,h]

  · intro z hz
    have eq : val (unpack z) = tag z := by
      funext i
      by_cases h : i ∈ S
      · simp [val,tag,h,mem_agree.mp hz i h]
      · simp [val,unpack,h]
    dsimp only
    rw [eq]

theorem tags_zero (N : Network G A t y) (M : Model G (fun _ => Fin m))
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (sub : S ⊆ N.H)
    (z : Scene n m)
    (hz : (∑ w, M.doJoint {t} (core ∘ z) w * ∏ i ∈ S, K i w) = 0) :
    (∑ w, tint (w y) y * (wide M).doJoint {t} z w * ∏ i ∈ S, marked N K i w) = 0 := by
  let U := univ \ ({t} : Finset (Fin n))
  let f (w : Fin n → Fin m) := (∏ i ∈ U, M.cpt i w (w i)) * ∏ i ∈ S, K i w
  have eq : marg f {t} (core ∘ z) = 0 := by
    simpa only [Model.doJoint,marg,f,U,sum_filter,ite_mul,zero_mul] using hz
  let q (b : Fin n → Shade n) (i j : Fin n) : ℝ := if b i j then 1 else -1
  let g (b : Fin n → Shade n) := q b y y *
    ((if y ∈ S then q b y y else 1) * ∏ i ∈ S, signs N.E (q b) i) /
        (Fintype.card (Shade n) : ℝ)^U.card
  have e := tagged_sum {t} z f g eq
  have qt (w : Scene n m) : q (fun i => ((paint n m).symm (w i)).2) = tint ∘ w := by rfl
  rw [← e]
  simp only [Model.doJoint,ite_mul,mul_ite,mul_zero,zero_mul,agree,sum_filter]
  apply sum_congr rfl
  intro w _
  split
  · rw [marked_prod _ _ _ sub]
    simp only [f,g,qt,U,wide,prod_div_distrib,prod_const,Function.comp_apply]
    ring
  rfl

/-- Every set of marked rows containing Y and closed along all arrows
except those leaving T must contain a marked summed variable. -/
def Contact (N : Network G A t y) :=
  ∀ S ⊆ N.H, y ∈ S → (∀ e ∈ N.E, e.1 ≠ t → (e.1 ∈ S ↔ e.2 ∈ S)) →
    ∃ a ∈ S, a ∈ A

theorem network_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ R 3) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (R 2 ∪ R 3) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)

    (meet : Contact N)
    (silence : ∀ S ⊆ N.H, ∀ a ∈ S, a ∈ R 2 ∪ R 3 → ∀ u,
      (∑ w, M.doJoint {t} u w * ∏ i ∈ S, K i w) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) =

      0 := by
  classical
  obtain ⟨ty,ta,_,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (R 2 ∪ R 3) := by simp [ya',yb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ R 3) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S
      (fun _ => True) trivial (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩))
    · intro i hi _ _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)

  have target (u : Scene n m) (S : Finset (Fin n)) (_ : Disjoint S ({t} : Finset (Fin n))) :
      ∑ w, g (w y) * (wide M).doJoint {t} u w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    by_cases h : S ⊆ N.H ∧ ∃ a ∈ S, a ∈ R 2 ∪ R 3
    · obtain ⟨sub,a,ha,aa⟩ := h
      exact tags_zero N M K S sub u (silence S sub a ha aa _)
    apply marked_zero hG ya N K S (· ≠ t) ty.symm _ _ _ (fun _ _ _ _ _ _ _ => mem_univ _)
    · intro i ni it ne j w
      have h : (∀ a ∈ ({t} : Finset (Fin n)), reverseBit w i j a = u a) ↔
          ∀ a ∈ ({t} : Finset (Fin n)), w a = u a :=
        forall₂_congr fun a ha => by
          rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ ({t} : Finset (Fin n)) by simp [ne]))]
      simp only [Model.doJoint,h,inv]
      split <;> rfl
    · intro sub ys
      by_contra hn
      exact h ⟨sub,meet S sub ys fun e he ne => by_contra fun n => hn ⟨e,he,ne,n⟩⟩
  have e := test_transfer hG hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (R 2 ∪ R 3) u / marg (wide M).joint (R 2 ∪ R 3) u =
        marg (fun w => M.joint w * k w) (R 2 ∪ R 3) (core ∘ u) / marg M.joint (R 2 ∪ R 3) (core ∘ u) := by
    have h := wide_marg M (R 2 ∪ R 3) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (R 2 ∪ R 3) v /
    marg M.joint (R 2 ∪ R 3) v),zx] at e
  exact e
-- Products of tests permit a different coordinate to center each marked row.
abbrev Vec (n m : ℕ) := Fin n → Fin m

structure Test (G : Graph (Fin n)) where
  k : ℕ
  M : Model G (fun _ => Fin k)
  x : Vec n k
  K : Fin n → Vec n k → ℝ
  loc : ∀ i z w, (∀ j ∈ insert i (G i), z j = w j) → K i z = K i w
  bd : ∀ i z, |K i z| ≤ 1

def Center (P : Test G) (a : Fin n) :=
  ∀ z, ∑ v, P.M.cpt a z v * P.K a (Function.update z a v) = 0

noncomputable def lhsV (H A B : Finset (Fin n)) (P : Test G) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A ∅ z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * ∏ i ∈ H, P.K i w) (A ∪ B) z / marg P.M.joint (A ∪ B) z))

noncomputable def rhsV (H D : Finset (Fin n)) (P : Test G) :=
  ∑ w, P.M.doJoint D P.x w * ∏ i ∈ H, P.K i w

noncomputable def zipVal (m k : ℕ) := Fintype.equivFin (Fin m × Fin k)
abbrev Zip (m k : ℕ) := Fin (Fintype.card (Fin m × Fin k))
variable {k : ℕ}

noncomputable def fstV (w : Fin n → Zip m k) : Vec n m :=
  fun i => ((zipVal m k).symm (w i)).1
noncomputable def sndV (w : Fin n → Zip m k) : Vec n k :=
  fun i => ((zipVal m k).symm (w i)).2
noncomputable def zipV (u : Vec n m) (v : Vec n k) : Fin n → Zip m k :=
  fun i => zipVal m k (u i,v i)

theorem fz (u : Vec n m) (v : Vec n k) : fstV (zipV u v) = u := by
  funext i; simp [fstV,zipV]
theorem sz (u : Vec n m) (v : Vec n k) : sndV (zipV u v) = v := by
  funext i; simp [sndV,zipV]

theorem zipSum (x : Fin n → Zip m k) (S : Finset (Fin n))
    (f : Vec n m → ℝ) (g : Vec n k → ℝ) :
    marg (fun w => f (fstV w) * g (sndV w)) S x =
    marg f S (fstV x) * marg g S (sndV x) := by
  simp only [marg_eq_agree, sum_mul_sum]
  rw [← sum_product']
  symm
  apply sum_nbij' (fun z => zipV z.1 z.2) (fun w => (fstV w,sndV w))
  · rintro ⟨u,v⟩ h
    obtain ⟨hu,hv⟩ := mem_product.mp h; dsimp only at hu hv
    refine mem_agree.mpr fun i hi => ?_
    simp only [zipV,mem_agree.mp hu i hi,mem_agree.mp hv i hi,fstV,sndV,
      Prod.mk.eta,Equiv.apply_symm_apply]
  · intro w h
    refine mem_product.mpr ⟨mem_agree.mpr ?_,mem_agree.mpr ?_⟩ <;>
      intro i hi <;> simp [fstV,sndV,mem_agree.mp h i hi]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]
  · intro w _
    funext i; simp [zipV,fstV,sndV]
  · rintro ⟨u,v⟩ _
    simp [fz,sz]

theorem zipOne (f : Fin m → ℝ) (g : Fin k → ℝ) :
    (∑ v : Zip m k, f ((zipVal m k).symm v).1 * g ((zipVal m k).symm v).2) =
    (∑ v, f v) * ∑ v, g v := by
  rw [← Equiv.sum_comp (zipVal m k)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_prod_type,← mul_sum,← sum_mul]

noncomputable abbrev pairTest (P Q : Test G) : Test G where
  k := Fintype.card (Fin P.k × Fin Q.k)
  M := {
    cpt := fun i z v => P.M.cpt i (fstV z) ((zipVal P.k Q.k).symm v).1 *
      Q.M.cpt i (sndV z) ((zipVal P.k Q.k).symm v).2
    local_ := by
      intro i z w h
      rw [P.M.local_ i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
        Q.M.local_ i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
    pos := fun _ _ _ => mul_pos (P.M.pos _ _ _) (Q.M.pos _ _ _)
    norm := by
      intro i z
      rw [zipOne, P.M.norm,Q.M.norm,one_mul]
  }
  x := zipV P.x Q.x
  K := fun i z => P.K i (fstV z) * Q.K i (sndV z)
  loc := by
    intro i z w h
    rw [P.loc i (fstV z) (fstV w) (by intro j hj; simp [fstV,h j hj]),
      Q.loc i (sndV z) (sndV w) (by intro j hj; simp [sndV,h j hj])]
  bd := by
    intro i z
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (P.bd _ _)).trans (Q.bd _ _)

theorem pair_center (P Q : Test G) (a) (h : Center P a ∨ Center Q a) :
    Center (pairTest P Q) a := by
  intro z
  change Fin n → Zip P.k Q.k at z
  have ef (v : Zip P.k Q.k) :
      fstV (Function.update z a v) =
      Function.update (fstV z) a ((zipVal P.k Q.k).symm v).1 := by
    funext j
    by_cases hj : j = a <;> simp [hj,fstV]
  have eg (v : Zip P.k Q.k) :
      sndV (Function.update z a v) =
      Function.update (sndV z) a ((zipVal P.k Q.k).symm v).2 := by
    funext j
    by_cases hj : j = a <;> simp [hj,sndV]
  simp only [pairTest,ef,eg]
  refine Eq.trans ?_ ((zipOne
    (fun v => P.M.cpt a (fstV z) v * P.K a (Function.update (fstV z) a v))
    (fun v => Q.M.cpt a (sndV z) v * Q.K a (Function.update (sndV z) a v))).trans ?_)
  · apply sum_congr rfl; intros; ring
  rcases h with h|h
  · rw [h,zero_mul]
  · rw [h,mul_zero]

theorem pair_lhs (P Q : Test G) (H : Finset (Fin n)) :
    lhsV H A B (pairTest P Q) = lhsV H A B P * lhsV H A B Q := by
  let f (U : Test G) (z : Vec n U.k) :=
    cond U.M.joint A ∅ z * (cond U.M.joint B ∅ z *
      (marg (fun w => U.M.joint w * ∏ i ∈ H, U.K i w) (A ∪ B) z / marg U.M.joint (A ∪ B) z))
  have e (U : Test G) : lhsV H A B U = marg (f U) (A ∪ B)ᶜ U.x := by
    unfold lhsV marg off
    simp [f,marg]
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :
      marg (fun z => (pairTest P Q).M.joint z * ∏ i ∈ H, (pairTest P Q).K i z) (A ∪ B) w =
      marg (fun z => P.M.joint z * ∏ i ∈ H, P.K i z) (A ∪ B) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (A ∪ B) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (A ∪ B) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib]
    ring
  have eq : f (pairTest P Q) = fun z => f P (fstV z) * f Q (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,← div_mul_div_comm]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

theorem pair_rhs (P Q : Test G) (H D : Finset (Fin n)) :
    rhsV H D (pairTest P Q) = rhsV H D P * rhsV H D Q := by
  let g (U : Test G) (z : Vec n U.k) :=
    (∏ i ∈ univ \ D, U.M.cpt i z (z i)) * ∏ i ∈ H, U.K i z
  have e (U : Test G) : rhsV H D U = marg (g U) D U.x := by
    simp only [rhsV,Model.doJoint,marg,g,sum_filter,ite_mul,zero_mul]
  have eq : g (pairTest P Q) = fun z => g P (fstV z) * g Q (sndV z) := by
    funext z
    simp only [g,pairTest,prod_mul_distrib,fstV,sndV]
    ring
  rw [e,e,e,eq,zipSum]
  simp [fz,sz]

end
end Nets26

/- A product of independent copies lets each row use a different
centering test. At least one row must then annihilate every such test.
Fixing the other arguments of the local tables compares the weights
at two assignments differing only in that row. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

def Quiet (P : Test G) (t a : Fin n) :=
  Center P a ∧ ∀ S : Finset (Fin n), a ∈ S → ∀ u,
    (∑ w, P.M.doJoint {t} u w * ∏ i ∈ S, P.K i w) = 0

theorem pair_quiet (P Q : Test G) (h : Quiet P t a ∨ Quiet Q t a) :
    Quiet (pairTest P Q) t a := by
  refine ⟨pair_center _ _ _ (h.imp And.left And.left),?_⟩
  intro S ha u
  let U : Test G := {P with x := fstV u}
  let W : Test G := {Q with x := sndV u}
  have he := pair_rhs U W S {t}
  have eq : zipV (fstV u) (sndV u) = u := by funext i; simp [zipV,fstV,sndV]
  change (∑ w, (pairTest P Q).M.doJoint {t} (zipV (fstV u) (sndV u)) w *
    ∏ i ∈ S, (pairTest P Q).K i w) = _ at he
  rw [eq] at he
  rw [he]
  rcases h with h|h
  · exact mul_eq_zero_of_left (h.2 S ha _) _
  · exact mul_eq_zero_of_right _ (h.2 S ha _)

def Muted (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t a : Fin n) :=
  ∀ P : Test G, Quiet P t a → lhsV H A B P = 0

theorem muted_exists (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ R 3) t y) (meet : Contact N) :
    ∃ a ∈ N.H ∩ (R 2 ∪ R 3), Muted G N.H (R 2) (R 3) t a := by
  by_contra non
  have hn (a) (ha : a ∈ N.H ∩ (R 2 ∪ R 3)) : ¬ Muted G N.H (R 2) (R 3) t a :=
    fun h => non ⟨a,ha,h⟩
  let L := lhsV (G := G) N.H (R 2) (R 3)
  let P : Test G := ⟨2,SetTools.Binary.fair G,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
  have work (S : Finset (Fin n)) (hs : S ⊆ N.H ∩ (R 2 ∪ R 3)) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Quiet Q t a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (R 2 ∪ R 3) x / marg P.M.joint (R 2 ∪ R 3) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_quiet
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)

  obtain ⟨Q,nq,cq⟩ := work _ Subset.rfl
  exact nq (network_identity hG hr hv N Q.M Q.x Q.K Q.loc Q.bd
    (fun a ha h => (cq a (mem_inter.mpr ⟨ha,h⟩)).1) meet
    (fun S sub a ha h => (cq a (mem_inter.mpr ⟨sub ha,h⟩)).2 S ha))

abbrev State (n : ℕ) := Fin n → Fin 4
theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

theorem sub_ac {J : Graph (Fin n)} (hG : Acyclic G) (s : J.Sub G) : Acyclic J := by
  obtain ⟨r,h⟩ := hG
  exact ⟨r, fun i j e => h i j (s _ e)⟩

theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := inflate_iterate_fixed L (fun _ => subset_union_left) _
  have hx : X \ Z ⊆ R := by
    have hh (k : ℕ) : X \ Z ⊆ L^[k] (X \ Z) := by
      induction k with
      | zero => exact Subset.rfl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans subset_union_left
    exact hh n
  have hy : Disjoint R (Y \ Z) := by simpa only [DSepDir, Fintype.card_fin] using hd.1
  refine ⟨fun i => i ∈ R,fun i h hz => hx (mem_sdiff.mpr ⟨h,hz⟩),
    fun i hi hz hr => disjoint_left.mp hy hr (mem_sdiff.mpr ⟨hi,hz⟩),?_⟩
  intro c hc i hi _ j hj jz hir
  by_cases he : i = j
  · exact he ▸ hir
  rw [← hr]
  simp only [L, addNeighbours, mem_union, mem_filter, mem_univ, true_and]
  have hu : insert c (G c) ⊆ S :=
    insert_subset hc (fun _ e => ancestors_parent_closed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

def scope (G : Graph (Fin n)) (H : Finset (Fin n)) :=
  H.biUnion fun c => insert c (G c)
theorem in_scope {i : Fin n} : i ∈ scope G H ↔ ∃ c ∈ H, i ∈ insert c (G c) :=
  mem_biUnion
theorem self_scope : H ⊆ scope G H :=
  fun i hi => in_scope.mpr ⟨i,hi,mem_insert_self _ _⟩

noncomputable def bias (M : Model G (fun _ => Fin m)) (A B : Finset (Fin n))
    (w : Vec n m) :=
  marg M.joint A w * marg M.joint B w / marg M.joint (A ∪ B) w

theorem mass_identity (hG : Acyclic G)
    (P : Test G) :
    lhsV H A B P =
    marg (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B w) ∅ P.x := by
  classical

  have splitM (f : Vec n P.k → ℝ) (S : Finset (Fin n)) :
      ∑ z ∈ off S P.x, marg f S z = marg f ∅ P.x := by
    simpa only [union_empty] using SetTools.sumMargSet f (A := ∅) (B := S) (by simp) P.x
  rw [← splitM (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B w) (A ∪ B),lhsV]
  apply sum_congr rfl
  intro z hz
  let V := A ∪ B
  have eq (w : Vec n P.k) (hw : w ∈ agree V z) : bias P.M A B w = bias P.M A B z := by
    have e (S : Finset (Fin n)) (s : S ⊆ V) : marg P.M.joint S w = marg P.M.joint S z :=
      marg_congr _ _ fun _ hi => mem_agree.mp hw _ (s hi)
    rw [bias,bias,e A subset_union_left,
      e B subset_union_right, e V Subset.rfl]
  have norm : marg P.M.joint ∅ z = 1 := by
    rw [marg_empty,← P.M.doJoint_empty z,P.M.sum_doJoint hG]
  rw [marg_eq_agree (fun w => (P.M.joint w * ∏ i ∈ H, P.K i w) * bias P.M A B w)]
  rw [sum_congr rfl (fun w hw => congrArg ((P.M.joint w * ∏ i ∈ H, P.K i w) * ·) (eq w hw)),
    ← sum_mul,← marg_eq_agree,cond,cond,union_empty,union_empty,norm,div_one,div_one]
  unfold V bias
  ring

theorem sep_out {X Y Z : Finset (Fin n)}
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (u : X ⊆ U) (v : Disjoint Y U) : DSep J X Y Z := by
  refine sep_coloring (· ∈ U) (fun _ h => u h) (fun _ h => disjoint_left.mp v h) ?_
  intro c _ i hi _ j hj _
  have step (i) (hi : i ∈ insert c (J c)) : i ∈ U ↔ c ∈ U := by
    rcases mem_insert.mp hi with rfl|e
    · rfl
    exact iff_of_true (sub _ _ e).2 (sub _ _ e).1
  exact (step _ hi).trans (step _ hj).symm

theorem bias_congr (hJ : Acyclic J) (M : Model J (fun _ => Fin m))
    (sub : ∀ i j, j ∈ J i → i ∈ U ∧ j ∈ U)
    (ab : Disjoint A B)
    {x z : Vec n m} (e : ∀ i ∈ U, x i = z i) : bias M A B x = bias M A B z := by
  let L := A
  have part (S : Finset (Fin n)) (w : Vec n m) :
      marg M.joint S w = marg M.joint (S ∩ U) w * marg M.joint (S \ U) w := by
    have ds : DSep J (S ∩ U) (S \ U) ∅ := sep_out sub inter_subset_right
      (disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2)
    have h := SetTools.markov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,show S ∩ U ∪ S \ U = S by ext; simp] at h
    exact (div_eq_iff (positive_margin _ _ _).ne').mp h
  have red (w : Vec n m) : bias M A B w =
      marg M.joint (L ∩ U) w * marg M.joint (B ∩ U) w / marg M.joint ((L ∪ B) ∩ U) w := by
    have ds : DSep J (L \ U) (B \ U) ∅ := by
      apply sep_coloring (· ∈ L \ U) (fun _ h => h)
      · exact fun i hi hh => disjoint_left.mp ab
          (mem_sdiff.mp hh).1 (mem_sdiff.mp hi).1
      intro c _ i hi _ j hj _
      have step (i) (hi : i ∈ insert c (J c)) : i ∈ L \ U ↔ c ∈ L \ U := by
        rcases mem_insert.mp hi with rfl|h
        · rfl
        exact iff_of_false (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).2)
          (fun h' => (mem_sdiff.mp h').2 (sub _ _ h).1)
      exact (step _ hi).trans (step _ hj).symm
    have h := SetTools.markov hJ M ds w
    have norm : marg M.joint ∅ w = 1 := by rw [marg_empty,← M.doJoint_empty w,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,← union_sdiff_distrib] at h
    change marg M.joint L w * marg M.joint B w / marg M.joint (A ∪ B) w = _
    rw [part L,part B,part ((L ∪ B)),(div_eq_iff (positive_margin _ _ _).ne').mp h,
      mul_mul_mul_comm, mul_div_mul_right _ _ (mul_pos (positive_margin _ _ _) (positive_margin _ _ _)).ne']
  have f (S : Finset (Fin n)) : marg M.joint (S ∩ U) x = marg M.joint (S ∩ U) z :=
    marg_congr _ _ fun _ h => e _ (mem_inter.mp h).2
  rw [red,red,f,f,f]

theorem quiet_sink (P : Test G) (ne : a ≠ t) (cen : Center P a)
    (localK : ∀ i, i ≠ a → ∀ w v, P.K i (Function.update w a v) = P.K i w)
    (localM : ∀ i w v, P.M.cpt i (Function.update w a v) = P.M.cpt i w) : Quiet P t a := by
  refine ⟨cen,?_⟩
  intro S ha u
  have ofu : off univ u = univ := by ext; simp [off]
  rw [← ofu]
  conv_lhs => arg 1; arg 1; rw [← insert_erase (mem_univ a)]
  rw [sum_off_insert (notMem_erase _ _)]
  apply sum_eq_zero
  intro z _
  let D := univ \ ({t} : Finset (Fin n))
  have ad : a ∈ D := by simp [D,ne]
  let c := (if z t = u t then ∏ i ∈ D.erase a, P.M.cpt i z (z i) else 0) *
    ∏ i ∈ S.erase a, P.K i z
  rw [← zero_mul c,← cen z,sum_mul]
  apply sum_congr rfl
  intro v _
  have p : (∏ i ∈ D.erase a, P.M.cpt i (Function.update z a v) (Function.update z a v i)) =
      ∏ i ∈ D.erase a, P.M.cpt i z (z i) :=
    prod_congr rfl fun i hi => by rw [localM,Function.update_of_ne (ne_of_mem_erase hi)]
  have q : (∏ i ∈ S.erase a, P.K i (Function.update z a v)) = ∏ i ∈ S.erase a, P.K i z :=
    prod_congr rfl fun i hi => localK i (ne_of_mem_erase hi) _ _
  simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne ne.symm]
  rw [← mul_prod_erase _ _ ad,← mul_prod_erase _ _ ha,p,q,localM,Function.update_self]
  unfold c
  split <;> ring

/- Pin all variables in the marked families except a, then contrast two
values of a. The two coefficients make the test centered in the row of a. -/

theorem pinned {M : Model J (fun _ => Fin m)} {x u : Vec n m}
    (hG : Acyclic G) (ha : a ∈ H) (e : ∀ i, i ≠ a → u i = x i)
    (sub : J.Sub G) (sink : ∀ i, a ∉ J i) (ne : a ≠ t) :
    ∃ P : Test G, Quiet P t a ∧
      ∀ A B : Finset (Fin n), lhsV H A B P =
        marg (fun w => M.joint w * bias M A B w) (scope G H) x * M.cpt a x (u a) -
        marg (fun w => M.joint w * bias M A B w) (scope G H) u * M.cpt a x (x a) := by
  classical
  let f (i : Fin n) (w : Vec n m) : ℝ :=
    if ∀ j ∈ insert i (G i), j ≠ a → w j = x j then 1 else 0
  let p := M.cpt a x
  let d (v : Fin m) := (if v = x a then p (u a) else 0) - (if v = u a then p (x a) else 0)
  let K (i : Fin n) (w : Vec n m) := f i w * (if i = a then d (w a) else 1)
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    have eq : f i w = f i z := by
      unfold f
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h _ hj])
    by_cases hi : i = a
    · subst i; simp only [K,eq,h _ (mem_insert_self _ _)]
    simp [K,hi,eq]
  have bd (i w) : |K i w| ≤ 1 := by
    have pos (v) : 0 < p v := M.pos _ _ _
    have le (v) : p v ≤ 1 := (single_le_sum (f := p) (fun _ _ => (pos _).le)
      (mem_univ v)).trans_eq (M.norm _ _)
    have b (v) : |d v| ≤ 1 := by
      rw [abs_le]; unfold d
      split_ifs <;> constructor <;> linarith [pos (x a),pos (u a),le (x a),le (u a)]
    unfold K f; split_ifs <;> simp [b]
  let P : Test G := ⟨m,M.lift sub,x,K,loc,bd⟩
  have cen : Center P a := by
    intro z
    change Vec n m at z
    change (∑ v, M.cpt a z v * K a (Function.update z a v)) = 0
    have fe (v : Fin m) : f a (Function.update z a v) = f a z := by
      unfold f; congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun h => by rw [Function.update_of_ne h])
    simp only [K,fe,ite_true,Function.update_self]
    by_cases h : ∀ j ∈ insert a (G a), j ≠ a → z j = x j
    · obtain ⟨r,hr⟩ := hG
      have he : M.cpt a z = p := M.local_ _ _ _ fun j hj =>
        h j (mem_insert_of_mem (sub a hj)) (ne_of_apply_ne r (hr _ _ (sub a hj)).ne)
      simp [show f a z = 1 from ite_eq_left h,he,d,mul_sub,mul_ite,sum_sub_distrib]; ring
    simp [show f a z = 0 from ite_eq_right h]

  refine ⟨P,quiet_sink P ne cen ?_ ?_,?_⟩
  · intro i hi w v
    change K i (Function.update w a v) = K i w
    simp only [K,ite_eq_right hi]
    have he : f i (Function.update w a v) = f i w := by
      unfold f
      congr 1
      exact propext (forall₂_congr fun j hj => forall_congr' fun h => by rw [Function.update_of_ne h])
    rw [he]
  · exact fun i w v => M.local_ _ _ _ fun j hj =>
      Function.update_of_ne (ne_of_mem_of_not_mem hj (sink _)) _ _
  · intro A B
    have prodK (w : Vec n m) :
        (∏ i ∈ H, K i w) =
          (if ∀ i ∈ scope G H, w i = x i then p (u a) else 0) -
          (if ∀ i ∈ scope G H, w i = u i then p (x a) else 0) := by
      simp only [K,prod_mul_distrib,prod_ite_eq',ite_eq_left ha]
      by_cases h : ∀ j ∈ scope G H, j ≠ a → w j = x j
      · have one : (∏ i ∈ H, f i w) = 1 := prod_eq_one fun i hi =>
          ite_eq_left fun j hj => h _ (in_scope.mpr ⟨_,hi,hj⟩)
        have eq (z : Vec n m) (ez : ∀ i, i ≠ a → z i = x i) :
            (∀ i ∈ scope G H, w i = z i) ↔ w a = z a := by
          refine ⟨fun k => k a (self_scope ha),fun k i hi => ?_⟩
          by_cases ne : i = a
          · exact ne.symm ▸ k
          exact (h i hi ne).trans (ez i ne).symm
        simp only [one,one_mul,eq x (fun _ _ => rfl),eq u e,d]
      obtain ⟨j,hj,nj,dj⟩ : ∃ j ∈ scope G H, j ≠ a ∧ w j ≠ x j := by
        by_contra hh; exact h (fun j hj nj => by_contra fun d => hh ⟨j,hj,nj,d⟩)
      obtain ⟨i,hi,ji⟩ := in_scope.mp hj
      rw [prod_eq_zero hi (show f i w = 0 from ite_eq_right (fun g => dj (g j ji nj))),
        zero_mul,ite_eq_right (fun g => dj (g j hj)),
        ite_eq_right (fun g => dj ((g j hj).trans (e j nj))),sub_zero]

    rw [mass_identity hG,marg_empty]
    change (∑ w, (M.joint w * ∏ i ∈ H, K i w) * bias M A B w) = _
    simp only [marg,sum_filter,prodK,sum_mul,← sum_sub_distrib]
    apply sum_congr rfl
    intro w _
    simp only [p]
    split_ifs <;> ring

theorem sink_prop (M : Model J (fun _ => Fin m))
    (sink : ∀ i, a ∉ J i) (ha : a ∈ U) (pa : J a ⊆ U)
    (D : Finset (Fin n)) (na : a ∉ D)
    {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    marg (M.doJoint D x) U x * M.cpt a x (u a) =
    marg (M.doJoint D x) U u * M.cpt a x (x a) := by
  classical
  let f (w : Vec n m) := Function.update w a (u a)
  let g (w : Vec n m) := Function.update w a (x a)
  rw [marg_eq_agree,marg_eq_agree,sum_mul,sum_mul]
  apply sum_nbij' f g
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [f,ia]
    rw [e i ia]; exact (Function.update_of_ne ia _ _).trans (mem_agree.mp hw _ hi)
  · intro w hw
    apply mem_agree.mpr; intro i hi
    by_cases ia : i = a
    · simp [g,ia]
    exact (Function.update_of_ne ia _ _).trans ((mem_agree.mp hw _ hi).trans (e _ ia))
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  · intro w hw; simp only [f,g,Function.update_idem,← mem_agree.mp hw _ ha,Function.update_eq_self]
  intro w hw
  have ec (i) : M.cpt i (f w) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (sink i)) _ _
  have act : (∀ i ∈ D, f w i = x i) ↔ ∀ i ∈ D, w i = x i :=
    forall₂_congr fun i hi => by rw [show f w i = w i from Function.update_of_ne (ne_of_mem_of_not_mem hi na) _ _]
  simp only [Model.doJoint,act]
  split
  · have ah : a ∈ univ \ D := by simp [na]
    have pr : (∏ i ∈ (univ \ D).erase a, M.cpt i (f w) (f w i)) =
        ∏ i ∈ (univ \ D).erase a, M.cpt i w (w i) :=
      prod_congr rfl fun i hi => by rw [ec]; unfold f; rw [Function.update_of_ne (ne_of_mem_erase hi)]
    rw [← mul_prod_erase _ _ ah,← mul_prod_erase (univ \ D) (fun i => M.cpt i (f w) (f w i)) ah,
      pr,ec,M.local_ a w x (fun j hj => mem_agree.mp hw j (pa hj)),
      mem_agree.mp hw _ ha,show f w a = u a from Function.update_self _ _ _]
    ring
  simp

/- If a has no children in the subgraph, the contrast cancels under
intervention. The observational contrast therefore forces the change
of weight to be constant as a varies. -/
theorem weak_bias (hG : Acyclic G) (_ta : t ∉ A) (_tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (at' : a ≠ t)
    (weak : Muted G H A B t a) (sub : J.Sub G)
    (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (M : Model J (fun _ => Fin m)) {x u : Vec n m} (e : ∀ i, i ≠ a → u i = x i) :
    bias M A B x = bias M A B u := by
  classical

  obtain ⟨P,c,l⟩ := pinned (M := M) hG ha e sub sink at'
  let U := scope G H
  have up : J a ⊆ scope G H := fun _ hj => in_scope.mpr ⟨_,ha,mem_insert_of_mem (sub a hj)⟩
  have q := l A B
  rw [weak P c,eq_comm,sub_eq_zero] at q
  have bb (w : Vec n m) :
      marg (fun v => M.joint v * bias M A B v) U w = marg M.joint U w * bias M A B w := by
    rw [marg_eq_agree,marg_eq_agree,sum_mul]
    apply sum_congr rfl; intro z hz
    congr 1

    apply bias_congr (sub_ac hG sub) M _ ab (mem_agree.mp hz)
    intro i j hj
    have hi := inside i j hj
    exact ⟨self_scope hi,in_scope.mpr ⟨_,hi,mem_insert_of_mem (sub _ hj)⟩⟩
  have q' := sink_prop M sink (self_scope ha) up ∅ (notMem_empty _) e
  rw [M.doJoint_empty] at q'
  change marg (fun v => M.joint v * bias M A B v) U x * M.cpt a x (u a) =
    marg (fun v => M.joint v * bias M A B v) U u * M.cpt a x (x a) at q
  rw [bb,bb,mul_right_comm,mul_right_comm (marg M.joint U u),q'] at q
  exact mul_left_cancel₀ (mul_pos (positive_margin M _ _) (M.pos _ _ _)).ne' q

end
end Nets26

/- Binary completeness turns constancy of the weight into separation.
A band is a connected component in the ancestors of V after deleting
arrows out of V. Its scope includes its observed parents. The conclusion
band_pure concerns every band that touches the outcome above V and T. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}

theorem completeSep (hg : Acyclic G) {Y Z : Finset (Fin n)} (ay : a ∉ Y)
    (yz : Disjoint Y Z)
    (hc : ∀ (M : Model G (fun _ => Fin 2)) (w : Vec n 2),
      cond M.joint {a} (Y ∪ Z) w = cond M.joint {a} Z w) :
    DSep G {a} Y Z := by
  apply SetTools.Binary.complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  let w : Vec n 2 := fun _ => 0
  have e (S : Finset (Fin n)) (hs : S ⊆ Y) (h : j ∈ S)
      (he : ∀ x, marg M.joint (insert i (S ∪ Z)) x * marg M.joint Z x =
        marg M.joint (insert i Z) x * marg M.joint (S ∪ Z) x) :
      marg M.joint (insert i (insert j Z)) w * marg M.joint Z w =
        marg M.joint (insert i Z) w * marg M.joint (insert j Z) w := by
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases eq : S = {j}
      · simpa only [eq,singleton_union] using he w
      obtain ⟨k,hk,ne⟩ : ∃ k ∈ S, k ≠ j := by
        by_contra hn
        exact eq (Subset.antisymm (fun k hk => mem_singleton.mpr
          (by_contra fun ne => hn ⟨k,hk,ne⟩)) (singleton_subset_iff.mpr h))
      apply ih (S.erase k) (erase_ssubset hk) ((erase_subset _ _).trans hs) (mem_erase.mpr ⟨ne.symm,h⟩)
      intro x
      have kz := disjoint_left.mp yz (hs hk)
      have ki := ne_of_mem_of_not_mem (hs hk) ay
      have m (T : Finset (Fin n)) (nt : k ∉ T) (v : Fin 2) :
          marg M.joint T (Function.update x k v) = marg M.joint T x :=
        marg_congr _ _ fun l hl => Function.update_of_ne (ne_of_mem_of_not_mem hl nt) _ _
      have q := sum_congr (s₁ := univ) rfl (fun v _ => he (Function.update x k v))
      simp only [m Z kz,m (insert i Z) (by simp [ki,kz]),← sum_mul,← mul_sum] at q
      have ks : k ∉ S.erase k ∪ Z := by simp [kz]
      have eqs : S ∪ Z = insert k (S.erase k ∪ Z) := by rw [← insert_union,insert_erase hk]
      rw [eqs,insert_comm i k,sum_marg_insert M.joint (by simp [ki,kz]),sum_marg_insert M.joint ks x] at q
      exact q
  apply sub_eq_zero.mpr
  apply e Y Subset.rfl hj
  intro x
  have q := hc M x
  rw [cond,cond,singleton_union,singleton_union,div_eq_div_iff
    (positive_margin _ _ _).ne' (positive_margin _ _ _).ne'] at q
  exact q

theorem flat_sep (hg : Acyclic J) {X Y : Finset (Fin n)} (ax : a ∈ X)
    (xy : Disjoint X Y)
    (eq : ∀ (M : Model J (fun _ => Fin 2)) (x u : Vec n 2), (∀ i, i ≠ a → u i = x i) →
      marg M.joint X x * marg M.joint Y x / marg M.joint (X ∪ Y) x =
      marg M.joint X u * marg M.joint Y u / marg M.joint (X ∪ Y) u) :
    DSep J Y {a} (X \ {a}) := by
  have ay := disjoint_left.mp xy ax
  apply DSep.symm
  apply completeSep hg ay (xy.symm.mono_right sdiff_subset)
  intro M w
  let p := marg M.joint
  have pos (S z) : 0 < p S z := positive_margin M _ _
  have e (v : Fin 2) :
      p X w * p (X ∪ Y) (Function.update w a v) =
      p (X ∪ Y) w * p X (Function.update w a v) := by
    have q := eq M w (Function.update w a v) (fun i ne => Function.update_of_ne ne _ _)
    rw [marg_congr M.joint Y (z := Function.update w a v) (z' := w)
        (fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ay) _ _),
      div_eq_div_iff (pos _ _).ne' (pos _ _).ne',mul_right_comm,mul_right_comm (marg _ _ (Function.update _ _ _))] at q
    rw [mul_comm (p (X ∪ Y) w)]
    exact mul_right_cancel₀ (pos _ _).ne' q
  have tot (S : Finset (Fin n)) (h : a ∈ S) :
      ∑ v, p S (Function.update w a v) = p (S \ {a}) w := by
    have q := sum_marg_insert M.joint (show a ∉ S.erase a by simp) w
    rw [insert_erase h,erase_eq] at q; exact q
  have q := sum_congr (s₁ := univ) rfl (fun v _ => e v)
  rw [← mul_sum,← mul_sum,tot X ax,tot _ (mem_union_left Y ax)] at q
  have e1 : Y ∪ (X \ {a}) = (X ∪ Y) \ {a} := by
    ext i
    have : i ∈ Y → i ≠ a := fun h => ne_of_mem_of_not_mem h ay
    simp only [mem_union,mem_sdiff,mem_singleton]; tauto
  rw [cond,cond,e1,singleton_union,singleton_union,← erase_eq,← erase_eq,insert_erase ax,
    insert_erase (mem_union_left Y ax),div_eq_div_iff (pos _ _).ne' (pos _ _).ne']
  simpa only [erase_eq] using q.symm

theorem flat_block (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Muted G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i)
    (aa : a ∈ A) : DSep J B {a} (A \ {a}) := by

  apply flat_sep (sub_ac hG sub) aa ab
  intro M x u e
  exact weak_bias hG ta tb ab ha (ne_of_mem_of_not_mem aa ta) weak sub inside sink M e

theorem weak_sep (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B)
    (ab : Disjoint A B) (ha : a ∈ H) (weak : Muted G H A B t a)
    (sub : J.Sub G) (inside : ∀ i j, j ∈ J i → i ∈ H) (sink : ∀ i, a ∉ J i) :
    (a ∈ A → DSep J B {a} (A \ {a})) ∧
    (a ∈ B → DSep J A {a} (B \ {a})) := by
  refine ⟨flat_block hG ta tb ab ha weak sub inside sink,?_⟩
  have sw : Muted G H B A t a := by
    intro P c
    have eq : lhsV H B A P = lhsV H A B P := by
      unfold lhsV
      rw [union_comm B A]
      exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
    rw [eq]
    exact weak P c
  exact flat_block hG tb ta ab.symm ha sw sub inside sink
variable {V : Finset (Fin n)} {h i j : Fin n}

/- These are the nodes that can reach Y without using an arrow out of
V. A tip is a variable in V with an arrow into this set. -/
def canopy (G : Graph (Fin n)) (V : Finset (Fin n)) (y : Fin n) :=
  ancestors (under G V) {y}

def Tip (G : Graph (Fin n)) (V : Finset (Fin n)) (y i : Fin n) :=
  i ∈ V ∧ ∃ c ∈ canopy G V y, i ∈ G c

theorem hidden_top (ny : y ∉ V) (hi : i ∈ canopy G V y) : i ∉ V := by
  intro iv
  have p := (mem_ancestors_singleton_iff _ _ _).mp hi
  exact ny ((reach_from_sink (fun _ e => (mem_sdiff.mp e).2 iv) p) ▸ iv)

theorem cut_anc (G : Graph (Fin n)) (V : Finset (Fin n)) :
    ancestors (under G V) V = ancestors G V := by
  apply Subset.antisymm
  · exact back_prop _ _ _ (fun _ h => seed_mem_ancestors _ _ h)
      (fun _ hi _ h => ancestors_parent_closed _ _ hi ((sub_under _ _) _ h))
  apply back_prop
  · exact fun _ h => seed_mem_ancestors _ _ h
  intro c hc i e
  by_cases h : i ∈ V
  · exact seed_mem_ancestors _ _ h
  exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨e,h⟩)

/- Two families in the ancestors of V belong to the same component
when they are joined by arrows whose tails are outside V. We express
connectivity by propagation of arbitrary predicates. -/
def Clan (G : Graph (Fin n)) (V : Finset (Fin n)) (h i : Fin n) :=
  ∀ P : Fin n → Prop, P h →
    (∀ c ∈ ancestors G V, ∀ p ∈ G c, p ∉ V → (P p ↔ P c)) → P i

theorem clan_self : Clan G V h h := fun _ h _ => h
theorem clan_edge (hc : j ∈ ancestors G V) (e : i ∈ G j) (ni : i ∉ V) :
    Clan G V h i ↔ Clan G V h j :=
  ⟨fun l P a b => (b _ hc _ e ni).mp (l P a b),fun l P a b => (b _ hc _ e ni).mpr (l P a b)⟩
theorem clan_sub (hh : h ∈ ancestors G V) (l : Clan G V h i) :
    i ∈ ancestors G V :=
  l _ hh (fun _ hc _ hp _ => iff_of_true (ancestors_parent_closed _ _ hc hp) hc)

noncomputable def band (G : Graph (Fin n)) (V : Finset (Fin n)) (h : Fin n) : Finset (Fin n) := by
  classical
  exact (univ : Finset (Fin n)).filter (Clan G V h)

theorem in_band : i ∈ band G V h ↔ Clan G V h i := by
  classical
  simp [band]

theorem band_child (hh : h ∈ ancestors G V) (hi : i ∈ band G V h)
    (ni : i ∉ V) : ∃ c ∈ band G V h, i ∈ G c := by
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp (clan_sub hh (in_band.mp hi))
  rcases p.cases_head with rfl|⟨c,e,q⟩
  · exact (ni hv).elim
  have hc := (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,q⟩
  exact ⟨c,in_band.mpr ((clan_edge hc e ni).mp (in_band.mp hi)),e⟩

theorem build_contact (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
    (start : y ∈ H) (out : ∀ i ∈ H, i ∉ V → i ≠ y → ∃ c ∈ H, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, P y →
      (∀ c ∈ H, ∀ i ∈ G c, i ∉ V → i ∈ H → (P i ↔ P c)) → ∀ i ∈ H, P i)
    (touch : ∀ P : Fin n → Prop, P y →
      (∀ c ∈ H, ∀ i ∈ G c, i ∉ V → i ∈ H → i ≠ t → (P i ↔ P c)) → ∃ a ∈ H, P a ∧ a ∈ V) :
    ∃ N : Network G V t y, N.H = H ∧ Contact N := by
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ V ∧ e.1 ∈ G e.2
  refine ⟨⟨H,E,start,fun e he => (mem_filter.mp he).2,?_,?_⟩,rfl,?_⟩
  · intro i hi ni ne
    obtain ⟨c,hc,e⟩ := out i hi ni ne
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩⟩
  · intro S ss sy se
    exact Subset.antisymm ss (fun i hi => conn (· ∈ S) sy
      (fun c hc i e ni hi => se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩)) i hi)

  intro S _ sy se
  obtain ⟨a,_,sa,va⟩ := touch (· ∈ S) sy (fun c hc i e ni hi ne =>
    se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩) ne)
  exact ⟨a,sa,va⟩

theorem clan_ind (_hh : h ∈ ancestors G V) (P : Fin n → Prop)
    (cl : ∀ c ∈ band G V h, ∀ p ∈ G c, p ∉ V → (P p ↔ P c))
    (hi : i ∈ band G V h) (hj : j ∈ band G V h) : P i ↔ P j := by
  have eq (c) (_hc : i ∈ band G V h) (b : c ∈ band G V h) : P h ↔ P c := by
    refine in_band.mp b (fun k => Clan G V h k → (P h ↔ P k)) (fun _ => Iff.rfl) ?_ (in_band.mp b)
    intro d hd p e np
    have link : Clan G V h p ↔ Clan G V h d := clan_edge hd e np
    exact ⟨fun f l => (f (link.mpr l)).trans (cl _ (in_band.mpr l) _ e np),
      fun f l => (f (link.mp l)).trans (cl _ (in_band.mpr (link.mp l)) _ e np).symm⟩
  exact (eq _ hi hi).symm.trans (eq _ hi hj)

theorem band_no {X Z : Finset (Fin n)} (hh : h ∈ ancestors G V)
    (ha : a ∈ band G V h) (av : a ∈ V) (az : a ∉ Z) (xz : Disjoint X Z)
    (ax : a ∉ X) (total : {a} ∪ X ∪ Z = V)
    (keep : ∀ c ∈ band G V h, ∀ p ∈ G c, p ≠ a → p ∈ J c)
    (sep : DSep J X {a} Z) : Disjoint (scope G (band G V h)) X := by
  have anc (c) (hc : c ∈ band G V h) : c ∈ ancestors J V := by
    have u := clan_sub hh (in_band.mp hc)
    rw [← cut_anc] at u
    obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp u
    have step (k) (p : Reach (under G V) c k) (q : Reach (under G V) k v) :
        k ∈ band G V h ∧ Reach J c k := by
      induction p with
      | refl => exact ⟨hc,.refl⟩
      | @tail i j r e ih =>
        obtain ⟨hi,p⟩ := ih (q.head e)
        obtain ⟨g,n⟩ := mem_sdiff.mp e
        have aj := (mem_ancestors_iff_reaches G V j).mpr ⟨v,hv,reach_mono (sub_under _ _) q⟩
        have b := in_band.mpr ((clan_edge aj g n).mp (in_band.mp hi))
        exact ⟨b,p.tail (keep _ b _ g (ne_of_mem_of_not_mem av n).symm)⟩
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,(step v r .refl).2⟩
  obtain ⟨P,pa,px,cl⟩ := moral_region _ sep.symm
  rw [total] at cl
  let Q (c : Fin n) := ∀ k ∈ insert c (J c), k ∉ Z → P k
  have edge (c) (hc : c ∈ band G V h) (p) (hp : p ∈ G c) (nv : p ∉ V) :
      Q p ↔ Q c := by
    have e := keep _ hc _ hp (ne_of_mem_of_not_mem av nv).symm
    have nz : p ∉ Z := fun h => nv (total ▸ mem_union_right _ h)
    exact ⟨fun f k hk nk => cl c (anc _ hc) _ (mem_insert_of_mem e) nz _ hk nk
        (f p (mem_insert_self _ _) nz),
      fun f k hk nk => cl p (ancestors_parent_closed _ _ (anc _ hc) e) _ (mem_insert_self _ _) nz
        _ hk nk (f p (mem_insert_of_mem e) nz)⟩
  have qa : Q a := fun k hk nk => cl _ (anc _ ha) a (mem_insert_self _ _) az _ hk nk
    (pa a (mem_singleton_self _) az)
  refine disjoint_left.mpr ?_
  intro i hi ix
  obtain ⟨c,hc,e⟩ := in_scope.mp hi
  apply px i ix (disjoint_left.mp xz ix)
  apply (clan_ind hh Q edge ha hc).mp qa i _ (disjoint_left.mp xz ix)
  exact mem_insert.mpr ((mem_insert.mp e).imp_right fun g =>
    keep _ hc _ g (ne_of_mem_of_not_mem ix ax))

theorem under_to_bar (p : Reach (under G (insert t V)) i j) (nj : j ∉ V) :
    Reach (under (bar G V) {t}) i j := by
  induction p with
  | refl => exact .refl
  | @tail a b _ e ih =>
    obtain ⟨g,n⟩ := mem_sdiff.mp e
    have na := not_or.mp (mt mem_insert.mpr n)
    exact (ih na.2).tail (by simp [under,bar,nj,g,na.1])

theorem touch_band (hh : h ∈ ancestors G V) (ht : h ∈ canopy G (insert t V) y)
    (nt : ¬ Reach (under G (insert t V)) h t) :
    ∃ N : Network G V t y, N.H = canopy G (insert t V) y ∪ band G V h ∧ Contact N := by
  let L := canopy G (insert t V) y
  let E := band G V h
  have top (P : Fin n → Prop) (py : P y)
      (cl : ∀ c ∈ L ∪ E, ∀ i ∈ G c, i ∉ V → i ∈ L ∪ E → i ≠ t → (P i ↔ P c)) :
      ∀ i ∈ L, P i := by
    intro i hi
    have aux (i) (p : Reach (under G (insert t V)) i y) : P i := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact py
      | head e q ih =>
        have hc := (mem_ancestors_singleton_iff _ _ _).mpr q
        obtain ⟨g,n⟩ := mem_sdiff.mp e
        obtain ⟨ne,nv⟩ := not_or.mp (mt mem_insert.mpr n)
        exact (cl _ (mem_union_left _ hc) _ g nv
          (mem_union_left _ (ancestors_parent_closed _ _ hc e)) ne).mpr ih
    exact aux _ ((mem_ancestors_singleton_iff _ _ _).mp hi)
  apply build_contact
  · exact mem_union_left _ (seed_mem_ancestors _ _ (mem_singleton_self _))
  · intro i hi ni ne
    rcases mem_union.mp hi with hi|hi
    · rcases ((mem_ancestors_singleton_iff _ _ _).mp hi).cases_head with e|⟨c,e,q⟩
      · exact (ne e).elim
      exact ⟨c,mem_union_left _ ((mem_ancestors_singleton_iff _ _ _).mpr q),(mem_sdiff.mp e).1⟩
    obtain ⟨c,hc,e⟩ := band_child hh hi ni
    exact ⟨c,mem_union_right _ hc,e⟩
  · intro P py cl i hi
    have f := top P py (fun c hc i e n b _ => cl c hc i e n b)
    rcases mem_union.mp hi with l|b
    · exact f i l
    exact (clan_ind hh P (fun c hc p e np => cl _ (mem_union_right _ hc) _ e np
      (mem_union_right _ (in_band.mpr ((clan_edge (clan_sub hh (in_band.mp hc)) e np).mpr
        (in_band.mp hc))))) (in_band.mpr clan_self) b).mp (f _ ht)
  · intro P py cl
    have ph := top P py cl h ht
    have hh' := hh
    rw [← cut_anc] at hh'
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh'
    have b (i) (r : Reach (under G V) h i) (q : Reach (under G V) i v) :
        i ∈ band G V h ∧ Reach (under G (insert t V)) h i ∧ P i := by
      induction r with
      | refl => exact ⟨in_band.mpr clan_self,.refl,ph⟩
      | @tail a d _ e ih =>
        obtain ⟨ba,ra,pa⟩ := ih (q.head e)
        obtain ⟨g,na⟩ := mem_sdiff.mp e
        have ne : a ≠ t := fun he => nt (he ▸ ra)
        have hc := (mem_ancestors_iff_reaches _ _ _).mpr
          ⟨v,hv,reach_mono (sub_under _ _) q⟩
        have bd := in_band.mpr ((clan_edge hc g na).mp (in_band.mp ba))
        exact ⟨bd,ra.tail (mem_sdiff.mpr ⟨g,by simp [na,ne]⟩),
          (cl _ (mem_union_right _ bd) _ g na (mem_union_right _ ba) ne).mp pa⟩
    exact ⟨v,mem_union_right _ (b v p .refl).1,(b v p .refl).2.2,hv⟩

/-- An ancestral component linked to the outcome without passing the
treatment or summed variables can involve only one of the two blocks.
The restriction includes the observed parents of that component. -/
theorem band_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ev : V = R 2 ∪ R 3) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G (insert t V) y) :
    Disjoint (scope G (band G V h)) (R 3) ∨
    Disjoint (scope G (band G V h)) (R 2) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ insert t V := by simp [ev,ty.symm,ya,yb]

  have nt : ¬ Reach (under G (insert t V)) h t := by
    intro p
    have e := cut_common_source_absent26 hG hr hv h
    rw [← ev] at e
    exact e ⟨under_to_bar p (by simp [ev,ta,tb]),
      under_to_bar ((mem_ancestors_singleton_iff _ _ _).mp ht) (by simp [ev,ya,yb])⟩
  obtain ⟨N,en,meet⟩ := touch_band hh ht nt
  subst V
  obtain ⟨a,h1,weak⟩ := muted_exists hG hr hv N meet
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top ny h (mem_insert_of_mem av))
  let E := band G (R 2 ∪ R 3) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have d := weak_sep hG ta tb ab (by rw [en]; exact ah) weak s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)

  rcases mem_union.mp av with aa|bb
  · left
    have dj := ab.symm
    refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
      ?_ keep (d.1 aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_sdiff]; tauto
  right
  have dj := ab
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (d.2 bb)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_sdiff]; tauto

end
end Nets26

/- Keep the treatment level fixed during the marked test. This retains
the denominator of the ratio and allows functions of the arguments of
outcome tables to replace functions of the outcome. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
theorem build_net (G : Graph (Fin n)) (V H : Finset (Fin n)) (t y : Fin n)
    (start : y ∈ H) (out : ∀ i ∈ H, i ∉ V → i ≠ y → ∃ c ∈ H, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, P y →
      (∀ c ∈ H, ∀ i ∈ G c, i ∉ V → i ∈ H → (P i ↔ P c)) → ∀ i ∈ H, P i) :
    ∃ N : Network G V t y, N.H = H := by
  let E := (univ : Finset (Fin n × Fin n)).filter fun e =>
    e.1 ∈ H ∧ e.2 ∈ H ∧ e.1 ∉ V ∧ e.1 ∈ G e.2
  refine ⟨⟨H,E,start,fun e he => (mem_filter.mp he).2,?_,?_⟩,rfl⟩
  · intro i hi ni ne
    obtain ⟨c,hc,e⟩ := out i hi ni ne
    exact ⟨c,mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩⟩
  intro S ss sy se
  exact Subset.antisymm ss (fun i hi => conn (· ∈ S) sy
    (fun c hc i e ni hi => se (i,c) (mem_filter.mpr ⟨mem_univ _,hi,hc,ni,e⟩)) i hi)

theorem top_net (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (E : Finset (Fin n))
    (out : ∀ i ∈ E, i ∉ V → ∃ c ∈ E, i ∈ G c)
    (conn : ∀ P : Fin n → Prop, (∀ i ∈ canopy G V y, P i) →
      (∀ c ∈ E, ∀ i ∈ G c, i ∉ V → i ∈ E → (P i ↔ P c)) → ∀ i ∈ E, P i) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ E := by
  let L := canopy G V y
  apply build_net
  · exact mem_union_left _ (seed_mem_ancestors _ _ (mem_singleton_self _))
  · intro i hi ni ne
    rcases mem_union.mp hi with hi|hi
    · rcases ((mem_ancestors_singleton_iff _ _ _).mp hi).cases_head with e|⟨c,e,q⟩
      · exact (ne e).elim
      exact ⟨c,mem_union_left _ ((mem_ancestors_singleton_iff _ _ _).mpr q),(mem_sdiff.mp e).1⟩
    obtain ⟨c,hc,e⟩ := out _ hi ni
    exact ⟨c,mem_union_right _ hc,e⟩
  intro P py cl
  have top : ∀ i ∈ L, P i := by
    intro i hi
    have aux (i) (p : Reach (under G V) i y) : P i := by
      induction p using Relation.ReflTransGen.head_induction_on with
      | refl => exact py
      | head e q ih =>
        have hc := (mem_ancestors_singleton_iff _ _ _).mpr q
        exact (cl _ (mem_union_left _ hc) _ (mem_sdiff.mp e).1 (mem_sdiff.mp e).2
          (mem_union_left _ (ancestors_parent_closed _ _ hc e))).mpr ih
    exact aux _ ((mem_ancestors_singleton_iff _ _ _).mp hi)
  exact fun i hi => (mem_union.mp hi).elim (top i) (conn P top
    (fun _ hc _ e ni hi => cl _ (mem_union_right _ hc) _ e ni (mem_union_right _ hi)) i)

theorem band_net (t : Fin n) (hh : h ∈ ancestors G V) (ht : h ∈ canopy G V y) :
    ∃ N : Network G V t y, N.H = canopy G V y ∪ band G V h := by
  apply top_net _ _ _ _ _ (fun _ => band_child hh)
  intro P top cl i hi
  refine (in_band.mp hi (fun j => Clan G V h j → P j) (fun _ => top h ht) ?_) (in_band.mp hi)
  -- restrict the propagation to this component
  intro c hc p e np
  by_cases b : Clan G V h c
  · have d := cl _ (in_band.mpr b) p e np (in_band.mpr ((clan_edge hc e np).mpr b))
    exact ⟨fun f _ => d.mp (f ((clan_edge hc e np).mpr b)),fun f _ => d.mpr (f b)⟩
  exact iff_of_true (fun k => (b ((clan_edge hc e np).mp k)).elim) (fun k => (b k).elim)

/-- Keep the treatment slice in the signed identity. The polynomial
numerator subtracts the target moment times the treatment mass. -/
theorem slice_transfer (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun i => Fin (card i))) (g : Fin (card y) → ℝ)
    (x : ∀ i, Fin (card i)) (H : Finset (Fin n))
    (L : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (D : Finset (Fin n))
    (hd : ∀ N : Model G (fun i => Fin (card i)),
      (∑ w, g (w y) * N.doJoint {t} x w) = ∑ w, g (w y) * N.doJoint D x w)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w y) * M.joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) z = 0)
    (target : ∀ S : Finset (Fin n), Disjoint S D → S ≠ H →
      ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, L i w (w i)) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (R 2 ∪ R 3) z))) =

      (if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, L i w (w i) else 0) *
        sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by
  classical
  let f (w : ∀ i, Fin (card i)) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : ∀ i, Fin (card i)) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : ∀ i, Fin (card i)) := M.joint w * ∏ i, K s w i
  let q (z : ∀ i, Fin (card i)) :=
    marg (fun w => g (w y) * M.joint w * ∏ i ∈ H, f w i) (insert t (R 2 ∪ R 3)) z
  let goal := if Disjoint H D then ∑ w, g (w y) * M.doJoint D x w * ∏ i ∈ H, f w i else 0
  have expn (s : ℝ) (w : ∀ i, Fin (card i)) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : ∀ i, Fin (card i)) :
      marg (fun w => g (w y) * P s w) (insert t (R 2 ∪ R 3)) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun i => Fin (card i)), N.joint = P s ∧
        ∑ w, g (w y) * N.doJoint D x w = (1-s)^H.card * goal := by
    let N : Model G (fun i => Fin (card i)) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]

    by_cases ht : Disjoint H D
    case neg =>
      rw [show goal = 0 by simp [goal, ht], mul_zero]
      apply sum_eq_zero
      intro J hJ
      have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
        (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
      have h := congrArg ((1-s)^J.card * ·) (target J dj (by rintro rfl; contradiction))
      simp only [mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
    have sub : H ⊆ U := fun i hi => mem_sdiff.mpr ⟨mem_univ _,
      disjoint_left.mp ht hi⟩
    rw [sum_eq_single_of_mem H (mem_powerset.mpr sub)]
    · simp only [goal,ite_eq_left ht,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    intro J hJ ne
    have h := congrArg ((1-s)^J.card * ·) (target J (disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2) ne)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let d : Finset (Fin n) := ∅
  let numer (z : ∀ i, Fin (card i)) (s : ℝ) :=

    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z *
      (q z + (-goal) * marg (P s) (insert t (a ∪ b)) z))
  let denom (z : ∀ i, Fin (card i)) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (a ∪ b) z)
  have pol (S : Finset (Fin n)) (z : ∀ i, Fin (card i)) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring

  have frac (z s) :
      numer z s / denom z s = cond (P s) a d z *
        (cond (P s) b ∅ z * (q z / marg (P s) (a ∪ b) z)) -
        goal * score26 (P s) a b {t} z := by
    simp only [numer,denom,score26,cond,div_mul_div_comm,singleton_union]
    ring
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = 0 := by
    apply interpolate_sum _ numer denom (fun _ => 0)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _)
        (pol_add ⟨0,deg_const _ _⟩ (pol_mul ⟨0,deg_const _ _⟩ (pol _ _)))))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le

      have eq := weighted_valid hG hr hv N g x
      rw [hd,he,e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [mul_zero,← sub_eq_zero.mpr eq]
      unfold sum26
      rw [mul_sum,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]

  simp only [frac,ep,sum_sub_distrib,← mul_sum] at h
  exact sub_eq_zero.mp h

theorem slice_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (insert t (R 2 ∪ R 3)) t y)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (insert t (R 2 ∪ R 3)) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (R 2 ∪ R 3) z))) =

      (if t ∈ N.H then 0 else ∑ w, M.doJoint {t} x w * ∏ i ∈ N.H, K i w) *
        sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by
  classical
  obtain ⟨ty,ta,_,ya',yb,ab⟩ := apart hr
  have ya : y ∉ (insert t (R 2 ∪ R 3)) := by simp [Ne.symm ty,ya',yb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v y
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w y) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (insert t (R 2 ∪ R 3)) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S
      (fun _ => True) trivial (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩))
    · intro i hi _ _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ _ j w
    exact prod_congr rfl (fun a _ => inv i j w a)
  let D : Finset (Fin n) := {t}
  have hd (W : Model G (fun _ => Colors n m)) :
      (∑ w, g (w y) * W.doJoint {t} z w) = ∑ w, g (w y) * W.doJoint D z w := rfl
  have target (S : Finset (Fin n)) (_ : Disjoint S D) (ne : S ≠ N.H) :
      ∑ w, g (w y) * (wide M).doJoint D z w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]
    apply marked_zero hG ya N K S (fun _ => True) trivial
      (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩))
      _ _ (fun _ _ _ _ _ _ _ => mem_univ _)
    intro i ni it _ j w
    have h : (∀ a ∈ D, reverseBit w i j a = z a) ↔ ∀ a ∈ D, w a = z a :=
      forall₂_congr fun a ha => by
        rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ D from fun h => ni (mem_insert.mpr (Or.inl (mem_singleton.mp h)))))]
    simp only [Model.doJoint,h,inv]
    split <;> rfl
  have e := slice_transfer hG hr hv (wide M) g z N.H L ll (marked_norm hG N M K norm)
    (fun i w v => marked_bound N bound i _) D hd zero target
  let k (w : Fin n → Fin m) := ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w y) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,mul_assoc]
    rw [mul_left_comm,marked_all]

  let S := R 2 ∪ R 3
  let V := insert t S
  let r (U : Finset (Fin n)) := (tagSet U).card / (Fintype.card (Shade n) : ℝ)^n
  let c := r V / r S
  have pos (U : Finset (Fin n)) : 0 < r U := by
    have h := wide_marg M U z (fun _ => 1)
    simp only [mul_one] at h
    exact pos_of_mul_pos_left (h ▸ positive_margin (wide M) U z :
      0 < r U * marg M.joint U (core ∘ z)) (positive_margin _ _ _).le
  have cp : 0 < c := div_pos (pos V) (pos S)
  let mass (P : (Fin n → Fin m) → ℝ) (u : Fin n → Fin m) :=
    marg P V u / marg M.joint S u
  have proj (f : (Fin n → Fin m) → ℝ) :
      (∑ u ∈ off S z, cond (wide M).joint (R 2) ∅ u *
        (cond (wide M).joint (R 3) ∅ u *
        (marg (fun w => (wide M).joint w * f (core ∘ w)) V u / marg (wide M).joint S u))) =
      c * ∑ u ∈ off S x, cond M.joint (R 2) ∅ u *
        (cond M.joint (R 3) ∅ u * mass (fun w => M.joint w * f w) u) := by
    have ratio (u : Scene n m) :
        marg (fun w => (wide M).joint w * f (core ∘ w)) V u / marg (wide M).joint S u =
        c * mass (fun w => M.joint w * f w) (core ∘ u) := by
      have h := wide_marg M S u (fun _ => 1)
      simp only [mul_one] at h
      rw [wide_marg,h]
      exact div_mul_div_comm _ _ _ _ |>.symm
    simp only [ratio,mul_left_comm (cond _ _ _ _) c,← mul_sum]
    rw [projected_adjust M z ta ab (mass (fun w => M.joint w * f w)),zx]
  have den : sum26 (wide M).joint (R 2) (R 3) {t} S z =
      c * sum26 M.joint (R 2) (R 3) {t} S x := by
    simpa only [sum26,score26,cond,singleton_union,mass,S,V,mul_one] using proj (fun _ => 1)
  simp only [e',projected_do hG,zx] at e
  rw [proj k,den,mul_left_comm] at e
  simpa only [D,disjoint_singleton_right,ite_not] using mul_left_cancel₀ cp.ne' e

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/-- Functions on any single variable feeding the outcome can be used
as tests in place of functions of the outcome itself. -/
theorem slice_one (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (M : Model G (fun _ => Fin m)) (f : Fin m → ℝ) (fb : ∀ v, |f v| ≤ 1)
    (x : Vec n m) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => f (w i) * M.joint w) (insert t (R 2 ∪ R 3)) z /
        marg M.joint (R 2 ∪ R 3) z))) =
      (∑ w, f (w i) * M.doJoint {t} x w) * sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) x := by
  let V := insert t (R 2 ∪ R 3)
  have ev : V = insert t (R 2 ∪ R 3) := rfl
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)

  obtain ⟨c,hc,ic⟩ := in_scope.mp hi
  let K (a : Fin n) (w : Vec n m) := if a = c then f (w i) else 1
  have loc (a w z) (h : ∀ j ∈ insert a (G a), w j = z j) : K a w = K a z := by
    by_cases e : a = c
    · subst a
      simp [K,h i ic]
    simp [K,e]
  have bd (a w) : |K a w| ≤ 1 := by unfold K; split <;> simp [fb]
  have e := slice_identity hG hr hv N M x K loc bd
    (fun a ha h => (avoid _ ha h).elim)
  have et : t ∉ N.H := fun h => avoid _ h (mem_insert_self _ _)
  have val (w : Vec n m) : (∏ i ∈ N.H, K i w) = f (w i) := by
    simp only [K,prod_ite_eq',ite_eq_left (show c ∈ N.H by rw [en]; exact hc)]
  simp only [val,ite_eq_right et,mul_comm _ (f _)] at e
  exact e

theorem inst_zero (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (M : Model G (fun _ => Fin m)) (f : Fin m → ℝ) (fb : ∀ v, |f v| ≤ 1)
    (g : Fin m → ℝ)
    (x : Vec n m) (hz : ∀ u, (∑ w, g (w t) * f (w i) * M.doJoint {t} u w) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w t) * f (w i) * M.joint w) (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) = 0 := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  have ts : t ∉ R 2 ∪ R 3 := by simp [ta,tb]

  have e (v : Fin m) :
      (∑ z ∈ off (R 2 ∪ R 3) (Function.update x t v), cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
        (marg (fun w => g (w t) * f (w i) * M.joint w) (insert t (R 2 ∪ R 3)) z /
          marg M.joint (R 2 ∪ R 3) z))) = 0 := by
    let u := Function.update x t v
    have q := congrArg (g (u t) * ·) (slice_one hG hr hv hi M f fb u)
    have d : g (u t) * (∑ w, f (w i) * M.doJoint {t} u w) = 0 := by
      rw [mul_sum,← hz u]
      apply sum_congr rfl
      intro w _
      by_cases ht : w t = u t
      · rw [ht,mul_assoc]
      simp [Model.doJoint,ht]
    rw [← mul_assoc,d,zero_mul,mul_sum] at q
    rw [← q]
    apply sum_congr rfl
    intro z hz
    have zt : z t = u t := by
      simp only [off,mem_filter,mem_univ,true_and] at hz
      exact hz _ ts
    have me : marg (fun w => g (w t) * f (w i) * M.joint w) (insert t (R 2 ∪ R 3)) z =
        g (u t) * marg (fun w => f (w i) * M.joint w) (insert t (R 2 ∪ R 3)) z := by
      rw [marg_eq_agree,marg_eq_agree,mul_sum]
      apply sum_congr rfl
      intro w hw
      rw [mem_agree.mp hw t (mem_insert_self _ _),zt,mul_assoc]
    rw [me]
    ring
  refine Eq.trans ?_ ((sum_congr (s₁ := univ) rfl (fun v _ => e v)).trans (sum_const_zero))
  have point (f : (Vec n m) → ℝ) :
      (∑ v, ∑ z ∈ off (R 2 ∪ R 3) (Function.update x t v), f z) =
      ∑ z ∈ off (insert t (R 2 ∪ R 3)) x, f z := by
    rw [← sum_biUnion]
    · congr 1
      ext z
      simp only [mem_biUnion,off,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨v,h⟩ i hi
        obtain ⟨ne,ns⟩ := not_or.mp (mt mem_insert.mpr hi)
        exact (h i ns).trans (Function.update_of_ne ne _ _)
      · intro h
        refine ⟨z t,fun i hi => ?_⟩
        by_cases eq : i = t
        · subst i; simp
        rw [Function.update_of_ne eq,h i (by simp [eq,hi])]
    intro v _ w _ ne
    exact disjoint_left.mpr fun z hv hw => ne (by
      simp only [off,mem_filter,mem_univ,true_and] at hv hw
      have h := (hv t ts).symm.trans (hw t ts)
      simpa only [Function.update_self] using h)
  rw [point,sum_off_insert ts]
  apply sum_congr rfl
  intro z _
  have et (v : Fin m) :
      marg M.joint (R 2 ∪ R 3) (Function.update z t v) = marg M.joint (R 2 ∪ R 3) z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ts) _ _
  simp only [const_cond M.joint ta (notMem_empty _),const_cond M.joint tb (notMem_empty _),
    et,← mul_sum,← sum_div]
  rw [sum_marg_insert (fun w => g (w t) * f (w i) * M.joint w) ts z]

theorem inst_transfer (hG : Acyclic G) (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (M : Model G (fun _ => Fin m)) (p g : Fin m → ℝ)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (pb : ∀ v, |p v| ≤ 1)
    (x : Vec n m) (H : Finset (Fin n))
    (L : (i : Fin n) → (Vec n m) → Fin m → ℝ)
    (loc : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w')
    (norm : ∀ i w, ∑ v, M.cpt i w v * L i w v = 0)
    (small : ∀ i w v, -1 ≤ L i w v)
    (zero : ∀ S : Finset (Fin n), S ≠ H → ∀ z,
      marg (fun w => g (w t) * p (w i) * M.joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ R 3) z = 0)

    (target : ∀ x S, Disjoint S ({t} : Finset (Fin n)) →
      ∑ w, g (w t) * p (w i) * M.doJoint {t} x w * ∏ i ∈ S, L i w (w i) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => g (w t) * p (w i) * M.joint w * ∏ i ∈ H, L i w (w i)) (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) =
      0 := by
  let D : Finset (Fin n) := {t}
  classical
  let f (w : Vec n m) (i : Fin n) := L i w (w i)
  let U := univ \ D
  let K (s : ℝ) (w : Vec n m) (i : Fin n) := (1-s) * f w i + 1
  let P (s : ℝ) (w : Vec n m) := M.joint w * ∏ i, K s w i
  let q (z : Vec n m) :=
    marg (fun w => g (w t) * p (w i) * M.joint w * ∏ i ∈ H, f w i) (R 2 ∪ R 3) z
  let goal : ℝ := 0
  have expn (s : ℝ) (w : Vec n m) (S : Finset (Fin n)) :
      (∏ i ∈ S, K s w i) =
        ∑ J ∈ S.powerset, (1-s)^J.card * ∏ i ∈ J, f w i := by
    simp only [K,prod_add,prod_const_one,mul_one,prod_mul_distrib,prod_const]
  have signed (s : ℝ) (z : Vec n m) :
      marg (fun w => g (w t) * p (w i) * P s w) (R 2 ∪ R 3) z = (1-s)^H.card * q z := by
    simp only [P,expn,marg,mul_sum]
    rw [sum_comm, sum_eq_single_of_mem H (mem_powerset.mpr (subset_univ _))]
    · simp only [q,marg,mul_sum]
      apply sum_congr rfl
      intro w _
      ring
    · intro J _ ne
      have h := congrArg ((1-s)^J.card * ·) (zero J ne z)
      simp only [marg,mul_sum,mul_zero] at h
      rw [← h]
      apply sum_congr rfl
      intro w _
      change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
      ring
  have ex (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) :
      ∃ N : Model G (fun _ => Fin m), N.joint = P s ∧
        ∀ x, (∑ w, g (w t) * p (w i) * N.doJoint {t} x w) = 0 := by
    let N : Model G (fun _ => Fin m) := {
      cpt := fun i w v => M.cpt i w v * ((1-s) * L i w v + 1)
      local_ := by intro i w w' h; rw [M.local_ _ _ _ h,loc _ _ _ h]
      pos := by
        intro i w v
        apply mul_pos (M.pos _ _ _)
        linarith [mul_le_mul_of_nonneg_left (small i w v) (sub_nonneg.mpr hs')]
      norm := by
        intro i w
        simp only [mul_add,mul_one,mul_left_comm (M.cpt i w _) (1-s),sum_add_distrib,
          ← mul_sum,norm,M.norm,mul_zero,zero_add]
    }
    refine ⟨N,?_,?_⟩
    · funext w
      simp only [N, P, Model.joint,prod_mul_distrib]
      rfl
    intro x
    change (∑ w, g (w t) * p (w i) * N.doJoint D x w) = 0
    have ed (w) : N.doJoint D x w = M.doJoint D x w * ∏ i ∈ U, K s w i := by
      simp only [Model.doJoint,N,prod_mul_distrib]
      split
      · rfl
      · rw [zero_mul]
    simp only [ed,expn,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro J hJ
    have dj : Disjoint J D := disjoint_left.mpr fun _ hi =>
      (mem_sdiff.mp (mem_powerset.mp hJ hi)).2
    have h := congrArg ((1-s)^J.card * ·) (target x J dj)
    simp only [mul_sum,mul_zero] at h
    rw [← h]
    apply sum_congr rfl
    intro w _
    change _ = _ * (_ * _ * ∏ i ∈ J, f w i)
    ring
  let a := R 2
  let b := R 3
  let d : Finset (Fin n) := ∅
  let numer (z : Vec n m) (s : ℝ) :=
    marg (P s) (a ∪ d) z * (marg (P s) (b ∪ ∅) z * q z)
  let denom (z : Vec n m) (s : ℝ) :=
    marg (P s) d z * (marg (P s) ∅ z * marg (P s) (a ∪ b) z)
  have pol (S : Finset (Fin n)) (z : Vec n m) :
      Pol (fun s => marg (P s) S z) := by
    apply pol_sum _ (fun w s => P s w)
    intro w
    refine pol_mul ⟨0,deg_const 0 _⟩ (pol_prod _ (fun i s => K s w i) ?_)
    intro i
    refine ⟨1,fun u => ⟨_,deg_const 0 (-f w i),?_⟩⟩
    intro s
    unfold K
    ring
  have frac (z s) :
      numer z s / denom z s = cond (P s) a d z *
        (cond (P s) b ∅ z * (q z / marg (P s) (a ∪ b) z)) := by
    simp only [numer,denom,cond,div_mul_div_comm]
  have h : ∑ z ∈ off (a ∪ b) x, numer z 1 / denom z 1 = goal := by
    apply interpolate_sum _ numer denom (fun _ => goal)
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) ⟨0,deg_const _ _⟩))
      (fun z => pol_mul (pol _ _) (pol_mul (pol _ _) (pol _ _)))
      ⟨0,deg_const 0 _⟩ _ zero_lt_one le_rfl
    · intro s hs hs'
      obtain ⟨N,e,he⟩ := ex s hs hs'.le

      have eq := inst_zero hG hr hv hi N p pb g x he
      rw [e] at eq
      apply mul_left_cancel₀ (pow_pos (sub_pos.mpr hs') H.card).ne'
      rw [show goal = 0 from rfl,mul_zero,← eq,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [frac,signed]
      change _ = cond (P s) a d z * (cond (P s) b ∅ z * (_ / marg (P s) (a ∪ b) z))
      ring
    · intro z s hs hs'
      obtain ⟨N,e,_⟩ := ex s hs hs'
      unfold denom
      rw [← e]
      exact mul_pos (positive_margin _ _ _) (mul_pos (positive_margin _ _ _) (positive_margin _ _ _))
  have ep : P 1 = M.joint := by funext w; simp [P,K]
  simp only [frac,ep] at h
  exact h

end
end Nets26

/- Mark treatment tables as well. Centering the outcome test under
every treatment intervention makes the treatment normalizer cancel. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
theorem probe_zero (N : Network G A t y) (M : Model G (fun _ => Fin m))
    (K : Fin n → (Fin n → Fin m) → ℝ) (S : Finset (Fin n)) (sub : S ⊆ N.H)
    (z : Scene n m) (p : Fin m → ℝ) (a : Fin n)
    (hz : (∑ w, p (w a) * M.doJoint {t} (core ∘ z) w * ∏ i ∈ S, K i w) = 0) :
    (∑ w, tint (w y) y * p (core (w a)) * (wide M).doJoint {t} z w * ∏ i ∈ S, marked N K i w) = 0 := by
  let U := univ \ ({t} : Finset (Fin n))
  let f (w : Fin n → Fin m) := p (w a) * (∏ i ∈ U, M.cpt i w (w i)) * ∏ i ∈ S, K i w
  have eq : marg f {t} (core ∘ z) = 0 := by
    simpa only [Model.doJoint,marg,f,U,sum_filter,ite_mul,zero_mul,mul_ite,mul_zero] using hz
  let q (b : Fin n → Shade n) (i j : Fin n) : ℝ := if b i j then 1 else -1
  let g (b : Fin n → Shade n) := q b y y *
    ((if y ∈ S then q b y y else 1) * ∏ i ∈ S, signs N.E (q b) i) /
        (Fintype.card (Shade n) : ℝ)^U.card
  have e := tagged_sum {t} z f g eq
  have qt (w : Scene n m) : q (fun i => ((paint n m).symm (w i)).2) = tint ∘ w := by rfl
  rw [← e]
  simp only [Model.doJoint,ite_mul,mul_ite,mul_zero,zero_mul,agree,sum_filter]
  apply sum_congr rfl
  intro w _
  split
  · rw [marked_prod _ _ _ sub]
    simp only [f,g,qt,U,wide,prod_div_distrib,prod_const,Function.comp_apply]
    ring
  rfl

/-- A treatment test can be paired with a response variable whose
mean under intervention is zero at each treatment level. -/
theorem probe_identity (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ R 3) t t)
    (M : Model G (fun _ => Fin m)) (x : Fin n → Fin m)
    (K : Fin n → (Fin n → Fin m) → ℝ)
    (loc : ∀ i w w', (∀ j ∈ insert i (G i), w j = w' j) → K i w = K i w')
    (bound : ∀ i w, |K i w| ≤ 1)
    (norm : ∀ i ∈ N.H, i ∈ (R 2 ∪ R 3) → ∀ z,
      ∑ v, M.cpt i z v * K i (Function.update z i v) = 0)

    (p : Fin m → ℝ) (pb : ∀ v, |p v| ≤ 1)
    (ha : a ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (cen : ∀ u, (∑ w, p (w a) * M.doJoint {t} u w) = 0)
    (silence : ∀ S ⊆ N.H, ∀ j ∈ S, j ∈ R 2 ∪ R 3 → ∀ u,
      (∑ w, p (w a) * M.doJoint {t} u w * ∏ i ∈ S, K i w) = 0) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg (fun w => M.joint w * (p (w a) * ∏ i ∈ N.H, K i w)) (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) =

      0 := by
  classical

  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have ya : t ∉ (R 2 ∪ R 3) := by simp [ta,tb]
  let z : Scene n m := fun i => paint n m (x i,fun _ => false)
  have zx : core ∘ z = x := by funext i; simp [core,z]
  let L (i : Fin n) (w : Scene n m) (v : Colors n m) := marked N K i (Function.update w i v)
  let g (v : Colors n m) := tint v t
  have ll : ∀ i w w', (∀ j ∈ G i, w j = w' j) → L i w = L i w' := by
    intro i w w' h
    funext v
    apply marked_local N loc
    intro j hj
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,Function.update_of_ne e,h j ((mem_insert.mp hj).resolve_left e)]
  have inv (i j : Fin n) (w : Scene n m) (a : Fin n) :
      (wide M).cpt a (reverseBit w i j) (reverseBit w i j a) = (wide M).cpt a w (w a) := by
    have e := (reverse_prop w i j).2.1
    have h : core (reverseBit w i j a) = core (w a) := congrFun e a
    simp only [wide,e,h]
  have zero (S : Finset (Fin n)) (ne : S ≠ N.H) (v : Scene n m) :
      marg (fun w => g (w t) * p (core (w a)) * (wide M).joint w * ∏ i ∈ S, L i w (w i)) (R 2 ∪ R 3) v = 0 := by
    rw [marg_eq_agree]
    simp only [L,Function.update_eq_self]

    simp only [mul_assoc (g _) (p _) ((wide M).joint _)]
    refine marked_zero hG ya N K S
      (fun _ => True) trivial (fun sub ys => by
        by_contra hn
        exact ne (N.connected _ sub ys fun e he => by_contra fun n => hn ⟨e,he,trivial,n⟩))
      _ (fun w => p (core (w a)) * (wide M).joint w) ?_ ?_
    · intro i hi _ _ j w hw
      refine mem_agree.mpr ?_
      intro k hk
      rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem hk hi),mem_agree.mp hw k hk]
    intro i _ _ _ j w

    rw [show core (reverseBit w i j a) = core (w a) from congrFun (reverse_prop w i j).2.1 a]
    exact congrArg (_ * ·) (prod_congr rfl (fun b _ => inv i j w b))
  have target (u : Scene n m) (S : Finset (Fin n)) (ds : Disjoint S ({t} : Finset (Fin n))) :
      ∑ w, g (w t) * p (core (w a)) * (wide M).doJoint {t} u w * ∏ i ∈ S, L i w (w i) = 0 := by
    simp only [L,Function.update_eq_self]

    by_cases sub : S ⊆ N.H
    case neg =>
      obtain ⟨i,hi,ni⟩ := not_subset.mp sub
      exact sum_eq_zero fun w _ => by rw [prod_eq_zero hi (by simp [marked,ni]),mul_zero]
    by_cases h : ∃ j ∈ S, j ∈ R 2 ∪ R 3
    · obtain ⟨j,hj,aj⟩ := h
      exact probe_zero N M K S sub u p a (silence S sub j hj aj _)
    rcases eq_empty_or_nonempty S with rfl|neS
    · exact probe_zero N M K _ sub u p a (by simpa using cen (core ∘ u))
    obtain ⟨r,hr⟩ := hG
    obtain ⟨i,hi,mx⟩ := exists_max_image S r neS
    have ne : i ≠ t := fun e => disjoint_left.mp ds hi (mem_singleton.mpr e)
    obtain ⟨j,e⟩ := N.exit i (sub hi) (fun h' => h ⟨_,hi,h'⟩) ne
    have cut : ¬ (i ∈ S ↔ j ∈ S) := fun f =>
      (hr _ _ (N.edge _ e).2.2.2).not_ge (mx _ (f.mp hi))
    apply vanish univ _ (fun w => reverseBit w i j) (fun w => (reverse_prop w i j).1)
      (fun _ _ => mem_univ _)
    intro w
    have eq : (wide M).doJoint {t} u (reverseBit w i j) = (wide M).doJoint {t} u w := by
      have h : (∀ a ∈ ({t} : Finset (Fin n)), reverseBit w i j a = u a) ↔
          ∀ a ∈ ({t} : Finset (Fin n)), w a = u a :=
        forall₂_congr fun a ha => by
          rw [reverseBit,Function.update_of_ne (ne_of_mem_of_not_mem ha (show i ∉ ({t} : Finset (Fin n)) by simp [ne]))]
      simp only [Model.doJoint,h,inv]
      split <;> rfl

    have r' := reverse_prop w i j
    have tt : (t,t) ≠ (i,j) := fun h => ne (congrArg Prod.fst h.symm)
    unfold g
    rw [eq,show core (reverseBit w i j a) = core (w a) from congrFun r'.2.1 a,
      marked_prod _ _ _ sub,marked_prod N K S sub w,r'.2.1,r'.2.2.2 _ _ tt,
      sign_cut (bit' := tint ∘ reverseBit w i j) (bit := tint ∘ w) S e cut r'.2.2.1 r'.2.2.2]
    ring
  have e := inst_transfer hG hr hv (wide M) (p ∘ core) g ha (fun v => pb _) z N.H L ll
    (marked_norm hG N M K norm) (fun i w v => marked_bound N bound i _) zero target
  let k (w : Fin n → Fin m) := p (w a) * ∏ i ∈ N.H, K i w
  have e' (P : Scene n m → ℝ) (w : Scene n m) :
      g (w t) * (p ∘ core) (w a) * P w * ∏ i ∈ N.H, L i w (w i) = P w * k (core ∘ w) := by
    simp only [g,L,Function.update_eq_self,k]
    rw [← marked_all N K w]
    simp only [Function.comp_apply]
    ring
  have ratio (u : Scene n m) :
      marg (fun w => (wide M).joint w * k (core ∘ w)) (R 2 ∪ R 3) u / marg (wide M).joint (R 2 ∪ R 3) u =
        marg (fun w => M.joint w * k w) (R 2 ∪ R 3) (core ∘ u) / marg M.joint (R 2 ∪ R 3) (core ∘ u) := by
    have h := wide_marg M (R 2 ∪ R 3) u (fun _ => 1)
    simp only [mul_one] at h
    rw [wide_marg,h]
    apply mul_div_mul_left
    intro hz
    rw [hz,zero_mul] at h
    exact (positive_margin _ _ _).ne' h
  simp only [e',ratio] at e
  rw [projected_adjust M z ta ab (fun v => marg (fun w => M.joint w * k w) (R 2 ∪ R 3) v /
    marg M.joint (R 2 ∪ R 3) v),zx] at e
  exact e

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

def moment (H A B : Finset (Fin n)) (P : Test G) (p : Vec n P.k → ℝ) :=
  ∑ z ∈ off (A ∪ B) P.x, cond P.M.joint A ∅ z * (cond P.M.joint B ∅ z *
    (marg (fun w => P.M.joint w * (p w * ∏ i ∈ H, P.K i w)) (A ∪ B) z / marg P.M.joint (A ∪ B) z))

theorem moment_pair (P Q : Test G) (H : Finset (Fin n)) (p : Vec n P.k → ℝ) :
    moment H A B (pairTest P Q) (p ∘ fstV) = moment H A B P p * lhsV H A B Q := by
  let f (U : Test G) (q : Vec n U.k → ℝ) (z : Vec n U.k) :=
    cond U.M.joint A ∅ z * (cond U.M.joint B ∅ z *
      (marg (fun w => U.M.joint w * (q w * ∏ i ∈ H, U.K i w)) (A ∪ B) z / marg U.M.joint (A ∪ B) z))
  have e (U : Test G) (q : Vec n U.k → ℝ) :
      moment H A B U q = marg (f U q) (A ∪ B)ᶜ U.x := by
    unfold moment marg off
    simp [f,marg]
  have eQ : lhsV H A B Q = marg (f Q (fun _ => 1)) (A ∪ B)ᶜ Q.x := by
    simp only [← e,moment,one_mul]; rfl
  have val (w : Fin n → Zip P.k Q.k) :
      (pairTest P Q).M.joint w = P.M.joint (fstV w) * Q.M.joint (sndV w) := by
    simp only [Model.joint,prod_mul_distrib,fstV,sndV]
  have mv (S) (w : Fin n → Zip P.k Q.k) :
      marg (pairTest P Q).M.joint S w =
      marg P.M.joint S (fstV w) * marg Q.M.joint S (sndV w) := by
    rw [← zipSum]
    exact congrArg (fun g => marg g S w) (funext val)
  have mk (w : Fin n → Zip P.k Q.k) :

      marg (fun z => (pairTest P Q).M.joint z * ((p ∘ fstV) z * ∏ i ∈ H, (pairTest P Q).K i z)) (A ∪ B) w =
      marg (fun z => P.M.joint z * (p z * ∏ i ∈ H, P.K i z)) (A ∪ B) (fstV w) *
      marg (fun z => Q.M.joint z * ∏ i ∈ H, Q.K i z) (A ∪ B) (sndV w) := by
    rw [← zipSum]
    refine congrArg (fun g => marg g (A ∪ B) w) (funext fun z => ?_)

    rw [val]
    simp only [prod_mul_distrib,Function.comp_apply]
    ring

  have eq : f (pairTest P Q) (p ∘ fstV) = fun z => f P p (fstV z) * f Q (fun _ => 1) (sndV z) := by
    funext z
    simp only [f,cond,mv,mk,one_mul,← div_mul_div_comm]
    ring
  rw [e,e,eQ,eq,zipSum]
  simp [fz,sz]

theorem moment_do (P Q : Test G) (H D : Finset (Fin n)) (p : Vec n P.k → ℝ)
    (x : Vec n (pairTest P Q).k) :
    (∑ w, p (fstV w) * (pairTest P Q).M.doJoint D x w * ∏ i ∈ H, (pairTest P Q).K i w) =
    (∑ w, p w * P.M.doJoint D (fstV x) w * ∏ i ∈ H, P.K i w) *
      ∑ w, Q.M.doJoint D (sndV x) w * ∏ i ∈ H, Q.K i w := by
  let g (U : Test G) (q : Vec n U.k → ℝ) (z : Vec n U.k) :=
    q z * (∏ i ∈ univ \ D, U.M.cpt i z (z i)) * ∏ i ∈ H, U.K i z
  have eq : g (pairTest P Q) (p ∘ fstV) =
      fun z => g P p (fstV z) * g Q (fun _ => 1) (sndV z) := by
    funext z
    simp only [g,pairTest,prod_mul_distrib,fstV,sndV,Function.comp_apply]
    ring
  have e := zipSum x D (g P p) (g Q (fun _ => 1))
  rw [← eq] at e
  simpa only [Model.doJoint,marg,g,sum_filter,ite_mul,mul_ite,mul_zero,zero_mul,
    one_mul,Function.comp_apply] using e

def Live (G : Graph (Fin n)) (H A B : Finset (Fin n)) (t : Fin n) :=
  ∀ a ∈ H ∩ (A ∪ B), ¬ Muted G H A B t a

theorem live_test (hr : Binding R t y) (hn : Live G H (R 2) (R 3) t) :
    ∃ Q : Test G, lhsV H (R 2) (R 3) Q ≠ 0 ∧ ∀ a ∈ H ∩ (R 2 ∪ R 3), Quiet Q t a := by
  let L := lhsV (G := G) H (R 2) (R 3)
  let P : Test G := ⟨2,SetTools.Binary.fair G,fun _ => 0,fun _ _ => 1,by intros; rfl,by intros; simp⟩
  have work (S : Finset (Fin n)) (hs : S ⊆ H ∩ (R 2 ∪ R 3)) :
      ∃ Q : Test G, L Q ≠ 0 ∧ ∀ a ∈ S, Quiet Q t a := by
    induction S using Finset.induction_on with
    | empty =>
      let Q : Test G := ⟨P.k,P.M,P.x,fun _ _ => 1,by intros; rfl,by intros; simp⟩
      refine ⟨Q,?_,by simp⟩
      have eq : L Q = 1 := by
        have h (x) : marg P.M.joint (R 2 ∪ R 3) x / marg P.M.joint (R 2 ∪ R 3) x = 1 :=
          div_self (positive_margin _ _ _).ne'
        simp only [L,Q,lhsV,prod_const_one,mul_one,h]
        exact weight_sum _ (joint_pos _) (apart hr).2.1 (apart hr).2.2.2.2.2 P.x
      exact eq ▸ one_ne_zero
    | @insert a S _ ih =>
      obtain ⟨ha,hS⟩ := insert_subset_iff.mp hs
      obtain ⟨Q,hQ,cQ⟩ := ih hS
      obtain ⟨U,hu⟩ := not_forall.mp (hn a ha)
      obtain ⟨cu,nu⟩ := not_imp.mp hu
      refine ⟨pairTest U Q,?_,?_⟩
      · unfold L; rw [pair_lhs]; exact mul_ne_zero nu hQ
      intro i hi
      apply pair_quiet
      rcases mem_insert.mp hi with rfl | hi
      · exact Or.inl cu
      exact Or.inr (cQ _ hi)

  exact work _ Subset.rfl

theorem live_probe (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ R 3) t t)
    (hn : Live G N.H (R 2) (R 3) t)
    (ha : a ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (P : Test G) (p : Fin P.k → ℝ) (pb : ∀ v, |p v| ≤ 1)
    (cen : ∀ u, (∑ w, p (w a) * P.M.doJoint {t} u w) = 0) :
    moment N.H (R 2) (R 3) P (fun w => p (w a)) = 0 := by
  obtain ⟨Q,nq,cq⟩ := live_test hr hn
  apply mul_right_cancel₀ nq
  rw [zero_mul]
  rw [← moment_pair]
  let U := pairTest P Q
  let f (v : Zip P.k Q.k) := p ((zipVal P.k Q.k).symm v).1
  refine probe_identity hG hr hv N U.M U.x U.K U.loc U.bd
    (fun i hi h => pair_center P Q i (Or.inr (cq i (mem_inter.mpr ⟨hi,h⟩)).1))
    f (fun v => pb _) ha ?_ ?_
  · intro u
    have e := moment_do P Q ∅ {t} (fun w => p (w a)) u
    simp only [prod_empty,mul_one,cen,zero_mul] at e
    exact e
  intro S sub i hi ia u
  have e := moment_do P Q S {t} (fun w => p (w a)) u
  rw [(cq i (mem_inter.mpr ⟨sub hi,ia⟩)).2 _ hi,mul_zero] at e
  exact e

end
end Nets26

/- Specialize the moment tests to binary events. The adjusted law
preserves the ordinary marginal on either block and on variables whose
conditional probabilities use just that block. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}
theorem sum_drop_nonancestors {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {card : Fin n → ℕ} (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    (S D : Finset (Fin n)) (hS : ∀ i ∈ S, G i ⊆ S) (hD : D ⊆ S)
    (x : ∀ j, Fin (card j)) (U : Finset (Fin n)) (hU : Disjoint S U) :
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
    have hterm (z : ∀ j, Fin (card j)) (u : Fin (card m)) :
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
theorem ancestral (hG : Acyclic G)
    (K : (i : Fin n) → (∀ j, Fin (card j)) → Fin (card i) → ℝ)
    (hK : ∀ i x x', (∀ j ∈ G i, x j = x' j) → K i x = K i x')
    (hn : ∀ i x, ∑ v, K i x v = 1)
    {S : Finset (Fin n)} (hS : ∀ i ∈ S, G i ⊆ S)
    (Z : Finset (Fin n)) (hz : Z ⊆ S) (x : ∀ j, Fin (card j)) :
    marg (fun z => ∏ i, K i z (z i)) Z x =
      ∑ z ∈ off (S \ Z) x, ∏ i ∈ S, K i z (z i) := by
  have hu : S \ Z ∪ (univ \ S) = univ \ Z := by
    ext i
    simp only [mem_union, mem_sdiff, mem_univ, true_and]
    have hh : i ∈ Z → i ∈ S := fun h => hz h
    tauto
  have h := sum_drop_nonancestors hG K hK hn S (S \ Z) hS sdiff_subset x (univ \ S)
    (disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 hi)
  rw [hu, show S ∪ (univ \ S) = univ by ext; simp] at h
  rw [← h]
  unfold marg off
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp

theorem marg_no_source (hG : Acyclic G) (M : Model G (fun _ => Fin m))
    (h : a ∉ ancestors G A) (x : Vec n m) :
    marg (M.doJoint {a} x) A x = marg M.joint A x := by
  let K (i : Fin n) (z : Vec n m) (v : Fin m) :=
    if i = a then (if v = x a then (1:ℝ) else 0) else M.cpt i z v
  have hK (i : Fin n) (z z' : Vec n m) (h : ∀ j ∈ G i, z j = z' j) :
      K i z = K i z' := by
    funext v
    simp [K, M.local_ i z z' h]
  have hn (i : Fin n) (z : Vec n m) : ∑ v, K i z v = 1 := by
    by_cases hi : i = a <;> simp [K, hi, M.norm]
  have e : M.doJoint {a} x = fun z => ∏ i, K i z (z i) := by
    funext z
    rw [Model.doJoint, ← erase_eq, ← mul_prod_erase _ _ (mem_univ a)]
    have hp : ∏ i ∈ univ.erase a, K i z (z i) = ∏ i ∈ univ.erase a, M.cpt i z (z i) :=
      prod_congr rfl (fun i hi => ite_eq_right (ne_of_mem_erase hi))
    simp only [hp,K,ite_eq_left rfl,mem_singleton,forall_eq]
    split_ifs <;> simp
  have hc : ∀ i ∈ ancestors G A, G i ⊆ ancestors G A :=
    fun _ hi _ hj => ancestors_parent_closed _ _ hi hj
  have sub := seed_mem_ancestors G A
  unfold Model.joint
  rw [e, ancestral hG K hK hn hc _ sub, ancestral hG M.cpt M.local_ M.norm hc _ sub]
  exact sum_congr rfl (fun z _ => prod_congr rfl (fun i hi =>
    ite_eq_right (show i ≠ a from fun e => h (e ▸ hi))))

theorem action_sink (hJ : Acyclic J) (M : Model J (fun _ => Fin 2))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x : Vec n 2) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  apply marg_no_source hJ
  intro h
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
  exact nt ((reach_from_sink sink p).symm ▸ hj)

theorem clash (hJ : Acyclic J) (h : ∀ (M : Model J (fun _ => Fin 2)) (x : Vec n 2),
    marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x)
    (ne : i ≠ j) (p : Reach J a i) (q : Reach J a j) : False := by
  have ds : DSep J {i} {j} ∅ := by
    apply completeSep hJ (by simp [ne]) (by simp)
    intro M x
    have norm : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint hJ]
    rw [cond,cond,union_empty,union_empty,norm,div_one,h,mul_div_cancel_right₀ _ (positive_margin _ _ _).ne']
  obtain ⟨P,pi,pj,cl⟩ := moral_region J ds
  let S : Finset (Fin n) := {i} ∪ {j} ∪ ∅
  have aux (v) (hv : v ∈ S) (u) (r : Reach J u v) : P u ↔ P v := by
    induction r using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head e r ih =>
      have m := (mem_ancestors_iff_reaches _ S _).mpr ⟨v,hv,r⟩
      exact Iff.trans ⟨cl _ m _ (mem_insert_of_mem e) (notMem_empty _)
        _ (mem_insert_self _ _) (notMem_empty _),cl _ m _ (mem_insert_self _ _) (notMem_empty _)
        _ (mem_insert_of_mem e) (notMem_empty _)⟩ ih
  exact pj j (by simp) (by simp) ((aux j (by simp [S]) _ q).mp
    ((aux i (by simp [S]) _ p).mpr (pi i (by simp) (by simp))))

theorem tip_scope (hi : Tip G V y i) : i ∈ scope G (canopy G V y) := by
  obtain ⟨_,c,hc,e⟩ := hi
  exact in_scope.mpr ⟨_,hc,mem_insert_of_mem e⟩

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

/-- Split off the inner sum over S, including when S is empty. -/
theorem split_sum {S R : Finset ι} (h : Disjoint S R)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (S ∪ R) x, f z = ∑ z ∈ off R x, ∑ w ∈ off S z, f w := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiR, hSR⟩ := disjoint_insert_left.mp h
    rw [insert_union, sum_off_insert (by simp [hi, hiR]), ih hSR]
    exact sum_congr rfl fun z _ => (sum_off_insert hi z f).symm

theorem sum_marg_set (f : (∀ i, V i) → ℝ) {S K : Finset ι}
    (h : Disjoint S K) (x : ∀ i, V i) :
    ∑ z ∈ off S x, marg f (S ∪ K) z = marg f K x := by
  induction S using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i S hi ih =>
    obtain ⟨hiK, hSK⟩ := disjoint_insert_left.mp h
    have hn : i ∉ S ∪ K := by simp [hi, hiK]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn, ih hSK]
end
noncomputable def restricted (P : Vec n 2 → ℝ) (X : Finset (Fin n)) (x w : Vec n 2) :=
  if ∀ i ∈ X, w i = x i then P w else 0

noncomputable def probAt (P : Vec n 2 → ℝ) (X : Finset (Fin n)) (x : Vec n 2)
    (S : Finset (Fin n)) (w : Vec n 2) :=
  marg (restricted P X x) S w / marg P S w

theorem event_product (M : Model J (fun _ => Fin 2)) (x z : Vec n 2)
    (X Y S : Finset (Fin n)) (h : X ⊆ S ∨ Y ⊆ S) :
    probAt M.joint (X ∪ Y) x S z =
      probAt M.joint X x S z * probAt M.joint Y x S z := by
  have aux (L D : Finset (Fin n)) (sub : L ⊆ S) :
      probAt M.joint (L ∪ D) x S z = probAt M.joint L x S z * probAt M.joint D x S z := by
    have eq (D : Finset (Fin n)) : probAt M.joint (L ∪ D) x S z =
        if ∀ i ∈ L, z i = x i then probAt M.joint D x S z else 0 := by
      simp only [probAt,marg_eq_agree]
      split
      · next hl =>
          congr 1
          apply sum_congr rfl
          intro w hw
          have e : ∀ i ∈ L, w i = x i := fun i hi => (mem_agree.mp hw i (sub hi)).trans (hl _ hi)
          simp only [restricted,forall_mem_union]; split_ifs <;> tauto
      next hl =>
        apply div_eq_zero_iff.mpr
        left; apply sum_eq_zero; intro w hw
        simp only [restricted,forall_mem_union]
        exact ite_eq_right fun e => hl (fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (e.1 _ hi))
    have e := eq ∅
    have z1 : probAt M.joint ∅ x S z = 1 := by
      rw [probAt,show restricted M.joint ∅ x = M.joint by funext w; simp [restricted],div_self (positive_margin M S z).ne']
    rw [union_empty,z1] at e
    rw [eq,e]; split <;> simp
  rcases h with h|h
  · exact aux X Y h
  rw [union_comm,mul_comm]; exact aux Y X h

theorem event_less (hJ : Acyclic J) (M : Model J (fun _ => Fin 2))
    {X S D : Finset (Fin n)} (h : X ⊆ S ∨ (Disjoint X (D ∪ S) ∧ DSep J X D S))
    (x z : Vec n 2) :
    probAt M.joint X x (D ∪ S) z = probAt M.joint X x S z := by
  classical
  rcases h with h|⟨dj,ds⟩
  · have aux (T) (sub : X ⊆ T) :
        probAt M.joint X x T z = if ∀ i ∈ X, z i = x i then 1 else 0 := by

      have m : marg (restricted M.joint X x) T z =
          if ∀ i ∈ X, z i = x i then marg M.joint T z else 0 := by
        rw [marg_eq_agree,marg_eq_agree]; split
        · next he => exact sum_congr rfl fun w hw => ite_eq_left fun i hi =>
            (mem_agree.mp hw _ (sub hi)).trans (he i hi)
        next he =>
          apply sum_eq_zero; intro w hw; unfold restricted; apply ite_eq_right; intro g; apply he
          exact fun i hi => (mem_agree.mp hw _ (sub hi)).symm.trans (g _ hi)
      rw [probAt,m]; split <;> simp [(positive_margin M _ _).ne']
    rw [aux _ (h.trans subset_union_right),aux _ h]
  let u (i : Fin n) := if i ∈ X then x i else z i
  have eq (T : Finset (Fin n)) (sub : T ⊆ D ∪ S) :
      probAt M.joint X x T z = cond M.joint X T u := by
    have eu (i) (hi : i ∈ T) : u i = z i := ite_eq_right (disjoint_right.mp dj (sub hi))
    rw [probAt,cond,marg_congr M.joint T eu]
    congr 1
    simp only [marg,sum_filter,restricted,forall_mem_union]
    apply sum_congr rfl; intro w _
    have a : (∀ i ∈ X, w i = u i) ↔ ∀ i ∈ X, w i = x i :=
      forall₂_congr fun i hi => by simp [u,hi]
    have b : (∀ i ∈ T, w i = u i) ↔ ∀ i ∈ T, w i = z i :=
      forall₂_congr fun i hi => by rw [eu _ hi]
    simp only [a,b]; split_ifs <;> tauto
  rw [eq _ Subset.rfl,eq _ subset_union_right,SetTools.markov hJ M ds]

/-- An event whose probability is computed after reweighting the two blocks. -/
def adjusted (M : Model J (fun _ => Fin 2)) (A B X : Finset (Fin n)) (x : Vec n 2) :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z * (cond M.joint B ∅ z *
    probAt M.joint X x (A ∪ B) z)

theorem adjusted_pair (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (ab : Disjoint A B) (x : Vec n 2) (X Y : Finset (Fin n))
    (one : X ⊆ A ∪ B ∨ Y ⊆ A ∪ B)
    (ex : ∀ z, probAt M.joint X x (A ∪ B) z = probAt M.joint X x A z)
    (ey : ∀ z, probAt M.joint Y x (A ∪ B) z = probAt M.joint Y x B z) :
    adjusted M A B (X ∪ Y) x = marg M.joint X x * marg M.joint Y x := by
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]

  have pair (z) : cond M.joint A ∅ z * (cond M.joint B ∅ z *
      probAt M.joint (X ∪ Y) x (A ∪ B) z) =
      marg (restricted M.joint X x) A z * marg (restricted M.joint Y x) B z := by
    rw [event_product _ _ _ _ _ _ one,ex,ey,probAt,probAt,cond,cond,union_empty,union_empty,norm,div_one,div_one]
    rw [mul_left_comm (marg M.joint B z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',
      ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have total (U S : Finset (Fin n)) :
      ∑ z ∈ off S x, marg (restricted M.joint U x) S z = marg M.joint U x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint U x) (show Disjoint S ∅ by simp) x
  unfold adjusted
  rw [split_sum ab,← total X A,← total Y B,mul_sum]
  simp only [pair]
  apply sum_congr rfl
  intro z hz
  rw [sum_mul]
  have e (w : Vec n 2) (hw : w ∈ off A z) :
      marg (restricted M.joint Y x) B w = marg (restricted M.joint Y x) B z := by
    simp only [off,mem_filter] at hw
    exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
  rw [sum_congr rfl (fun w hw => congrArg (marg (restricted M.joint X x) A w * ·) (e w hw))]
  have zs : ∑ w ∈ off A z, marg (restricted M.joint X x) A w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint A ∅ by simp) z
  rw [← sum_mul,← sum_mul,zs,total]

theorem adjusted_one (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (ab : Disjoint A B) (x : Vec n 2) (X : Finset (Fin n))
    (ex : ∀ z, probAt M.joint X x (A ∪ B) z = probAt M.joint X x A z) :
    adjusted M A B X x = marg M.joint X x := by
  have e := adjusted_pair ac M ab x X ∅ (.inr (empty_subset _)) ex
    (fun z => event_less ac M (.inl (empty_subset _)) _ _)
  rw [union_empty,marg_empty,← M.doJoint_empty x,M.sum_doJoint ac,mul_one,M.doJoint_empty] at e
  exact e

theorem adjusted_swap (M : Model J (fun _ => Fin 2)) (x : Vec n 2) :
    adjusted M A B H x = adjusted M B A H x := by
  unfold adjusted; rw [union_comm B]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem sum_slices (hr : Binding R t y) (M : Model J (fun _ => Fin m))
    (x : Vec n m) (P : Vec n m → ℝ) :
    (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z *
      (marg P (R 2 ∪ R 3) z /
        marg M.joint (R 2 ∪ R 3) z))) =
      ∑ v, ∑ z ∈ off (R 2 ∪ R 3) (Function.update x t v), cond M.joint (R 2) ∅ z *
        (cond M.joint (R 3) ∅ z *
        (marg P (insert t (R 2 ∪ R 3)) z /
          marg M.joint (R 2 ∪ R 3) z)) := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  have ts : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have point (f : (Vec n m) → ℝ) :
      (∑ v, ∑ z ∈ off (R 2 ∪ R 3) (Function.update x t v), f z) =
      ∑ z ∈ off (insert t (R 2 ∪ R 3)) x, f z := by
    rw [← sum_biUnion]
    · congr 1
      ext z
      simp only [mem_biUnion,off,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨v,h⟩ i hi
        obtain ⟨ne,ns⟩ := not_or.mp (mt mem_insert.mpr hi)
        exact (h i ns).trans (Function.update_of_ne ne _ _)
      · intro h
        refine ⟨z t,fun i hi => ?_⟩
        by_cases eq : i = t
        · subst i; simp
        rw [Function.update_of_ne eq,h i (by simp [eq,hi])]
    intro v _ w _ ne
    exact disjoint_left.mpr fun z hv hw => ne (by
      simp only [off,mem_filter,mem_univ,true_and] at hv hw
      have h := (hv t ts).symm.trans (hw t ts)
      simpa only [Function.update_self] using h)
  rw [point,sum_off_insert ts]
  apply sum_congr rfl
  intro z _
  have et (v : Fin m) :
      marg M.joint (R 2 ∪ R 3) (Function.update z t v) = marg M.joint (R 2 ∪ R 3) z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ts) _ _
  simp only [const_cond M.joint ta (notMem_empty _),const_cond M.joint tb (notMem_empty _),
    et,← mul_sum,← sum_div]
  rw [sum_marg_insert P ts z]

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem pre_margin (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (nt : t ∉ ancestors J A) (x u : Vec n 2) :
    marg (M.doJoint {t} u) A x = marg M.joint A x := by
  let z := Function.update x t (u t)
  have e (P : Vec n 2 → ℝ) : marg P A z = marg P A x :=
    marg_congr _ _ fun i hi => Function.update_of_ne
      (ne_of_mem_of_not_mem (seed_mem_ancestors J A hi) nt) _ _
  rw [M.doJoint_congr {t} (x0' := z) (by simp [z]),← e,marg_no_source ac M nt,e]

theorem sink_margin (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (sink : ∀ i, t ∉ J i) (nt : t ∉ A) (x u : Vec n 2) :
    marg (M.doJoint {t} u) A x = marg M.joint A x := by
  let z := Function.update x t (u t)
  have e (P : Vec n 2 → ℝ) : marg P A z = marg P A x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi nt) _ _
  rw [M.doJoint_congr {t} (x0' := z) (by simp [z]),← e,action_sink ac M sink nt,e]

theorem adj_top (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sj : J.Sub G) (sink : ∀ i, t ∉ J i)
    (M : Model J (fun _ => Fin 2)) (x : Vec n 2)
    (X : Finset (Fin n)) (cov : X ⊆ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (nt : t ∉ X) : adjusted M (R 2) (R 3) X x = marg M.joint X x := by
  classical
  let V := insert t (R 2 ∪ R 3)
  have ev : V = insert t (R 2 ∪ R 3) := rfl
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ny : y ∉ V := by simp [ev,ty.symm,ya,yb]
  obtain ⟨N,en⟩ := top_net G V t y ∅ (by simp) (by simp)
  rw [union_empty] at en
  have avoid (i) (hi : i ∈ N.H) := hidden_top ny (show i ∈ canopy G V y from en ▸ hi)
  let K (i : Fin n) (w : Vec n 2) : ℝ :=
    if ∀ j ∈ X, j ∈ insert i (G i) → w j = x j then 1 else 0
  have loc (i w z) (h : ∀ j ∈ insert i (G i), w j = z j) : K i w = K i z := by
    unfold K; congr 1
    exact propext (forall₂_congr fun j _ => forall_congr' fun e => by rw [h _ e])
  let P : Test G := ⟨2,M.lift sj,x,K,loc,by intro i w; unfold K; split <;> simp⟩
  have pe (f : Vec n 2 → ℝ) (w : Vec n 2) :
      f w * (∏ i ∈ N.H, K i w) = restricted f (X) x w := by
    unfold restricted
    split
    next h => rw [prod_eq_one (fun i _ => show K i w = 1 from ite_eq_left fun j hj _ => h j hj),mul_one]
    next h =>
      obtain ⟨i,hi,ne⟩ : ∃ i ∈ X, w i ≠ x i := by
        by_contra hn; exact h fun i hi => by_contra fun ne => hn ⟨i,hi,ne⟩
      obtain ⟨c,hc,e⟩ := in_scope.mp (cov hi)
      rw [prod_eq_zero (show c ∈ N.H by rw [en]; exact hc)
        (show K c w = 0 from ite_eq_right fun g => ne (g i hi e)),mul_zero]
  have et : t ∉ N.H := fun h => avoid _ h (by simp [ev])

  have ac := sub_ac hG sj
  have mass : (∑ v, sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) (Function.update x t v)) = 1 := by
    have h := sum_slices hr M x M.joint
    have e (z) : marg M.joint (R 2 ∪ R 3) z / marg M.joint (R 2 ∪ R 3) z = 1 :=
      div_self (positive_margin _ _ _).ne'
    simp only [e,mul_one,weight_sum _ (joint_pos _) ta ab] at h
    simpa only [sum26,score26,cond,singleton_union] using h.symm
  unfold adjusted probAt
  rw [sum_slices hr M x,← mul_one (marg M.joint X x),← mass,mul_sum]
  apply sum_congr rfl
  intro v _
  let u := Function.update x t v
  have k := slice_identity hG hr hv N (M.lift sj) u K loc P.bd
    (fun i hi h => (avoid _ hi h).elim)
  rw [ite_eq_right et] at k
  have ep (f : Vec n 2 → ℝ) :
      (fun w => f w * ∏ i ∈ N.H, K i w) = restricted f X x := funext (pe f)
  change (∑ z ∈ off (R 2 ∪ R 3) u, cond M.joint (R 2) ∅ z *
      (cond M.joint (R 3) ∅ z * (marg (fun w => M.joint w * ∏ i ∈ N.H, K i w)
        (insert t (R 2 ∪ R 3)) z / marg M.joint (R 2 ∪ R 3) z))) =
        (∑ w, M.doJoint {t} u w * ∏ i ∈ N.H, K i w) *
        sum26 M.joint (R 2) (R 3) {t} (R 2 ∪ R 3) u at k
  rw [ep,ep] at k
  have em : (∑ w, restricted (M.doJoint {t} u) X x w) = marg M.joint X x := by
    rw [← sink_margin ac M sink nt x u,marg,sum_filter]
    apply sum_congr rfl; intro w _; unfold restricted; split_ifs <;> rfl
  rw [em] at k
  exact k

theorem adj_live (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (sj : J.Sub G) (np : ¬ Reach J t i)
    (N : Network G (R 2 ∪ R 3) t t)
    (hn : Live G N.H (R 2) (R 3) t)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (hj : j ∈ scope G N.H)
    (M : Model J (fun _ => Fin 2)) (x : Vec n 2) :
    adjusted M (R 2) (R 3) ({i} ∪ {j}) x =
      marg M.joint {i} x * adjusted M (R 2) (R 3) {j} x := by
  classical
  obtain ⟨c,hc,jc⟩ := in_scope.mp hj
  let K (a : Fin n) (w : Vec n 2) : ℝ := if a = c then (if w j = x j then 1 else 0) else 1
  have loc (a w z) (h : ∀ k ∈ insert a (G a), w k = z k) : K a w = K a z := by
    by_cases e : a = c
    · subst a; simp [K,h j jc]
    simp [K,e]
  let P : Test G := ⟨2,M.lift sj,x,K,loc,by intro i w; unfold K; split_ifs <;> simp⟩
  let d := marg M.joint {i} x
  let p (v : Fin 2) : ℝ := (if v = x i then 1 else 0) - d
  have ac := sub_ac hG sj
  have norm : (∑ w, M.joint w) = 1 := by rw [← M.doJoint_empty x,M.sum_doJoint ac]
  have pb (v) : |p v| ≤ 1 := by
    have pos : 0 < d := positive_margin _ _ _
    have le : d ≤ 1 := by
      rw [← norm]
      unfold d
      rw [marg_eq_agree]
      apply sum_le_sum_of_subset_of_nonneg
      · exact subset_univ _
      exact (fun i _ _ => (joint_pos _ _).le)
    unfold p; rw [abs_le]; split <;> constructor <;> linarith
  have cen (u : Vec n 2) : (∑ w, p (w i) * M.doJoint {t} u w) = 0 := by
    simp only [p,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,← mul_sum,M.sum_doJoint ac,mul_one]
    have e := pre_margin ac M (show t ∉ ancestors J {i} by rwa [mem_ancestors_singleton_iff]) x u
    apply sub_eq_zero.mpr
    simpa only [marg,sum_filter,mem_singleton,forall_eq,d] using e
  have l := live_probe hG hr hv N hn hi P p pb cen
  have pr (w : Vec n 2) :
      M.joint w * (p (w i) * ∏ a ∈ N.H, K a w) =
      restricted M.joint ({i} ∪ {j}) x w - d * restricted M.joint {j} x w := by
    simp only [p,K,prod_ite_eq',ite_eq_left hc,restricted,forall_mem_union,mem_singleton,forall_eq]
    split_ifs <;> first | tauto | ring
  change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) ∅ z *
    (cond M.joint (R 3) ∅ z * (marg (fun w => M.joint w * (p (w i) * ∏ a ∈ N.H, K a w))
      (R 2 ∪ R 3) z / marg M.joint (R 2 ∪ R 3) z))) = 0 at l
  apply sub_eq_zero.mp
  rw [← l]
  unfold adjusted probAt
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  have r : marg (fun w => M.joint w * (p (w i) * ∏ a ∈ N.H, K a w)) (R 2 ∪ R 3) z =
      marg (restricted M.joint ({i} ∪ {j}) x) (R 2 ∪ R 3) z -
        d * marg (restricted M.joint {j} x) (R 2 ∪ R 3) z := by
    simp only [marg_eq_agree,pr,sum_sub_distrib,mul_sum]
  rw [r]
  change _ - d * _ = _
  rw [sub_div,mul_sub,mul_sub,mul_div_assoc,mul_left_comm _ d,mul_left_comm _ d]

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/-- Variables whose conditional distributions given both blocks can
be computed by conditioning only on the first block. -/
def Inner (G : Graph (Fin n)) (V B : Finset (Fin n)) (i : Fin n) :=
  i ∉ V ∧ ∃ h ∈ ancestors G V, i ∈ band G V h ∧ Disjoint (scope G (band G V h)) B

def Side (G : Graph (Fin n)) (V A B : Finset (Fin n)) (i : Fin n) :=
  i ∈ A ∨ Inner G V B i

theorem side_sep (ev : V = A ∪ B) (hx : ∀ i ∈ H, Inner G V B i) :
    DSep G H B A := by
  have sub : H ⊆ ancestors G V := by
    intro i hi
    obtain ⟨_,_,h,b,_⟩ := hx _ hi
    exact clan_sub h (in_band.mp b)
  apply sep_coloring (Inner G V B) hx (fun i hi h => h.1 (ev ▸ mem_union_right _ hi))
  intro c hc i hi ni j hj nj
  have ca : c ∈ ancestors G V := by
    apply back_prop G (H ∪ B ∪ A) (· ∈ ancestors G V) _ (fun _ ha _ e =>
      ancestors_parent_closed G _ ha e) c hc
    intro k hk
    rcases mem_union.mp hk with u|a
    · rcases mem_union.mp u with h|b
      · exact sub h
      exact seed_mem_ancestors _ _ (ev ▸ mem_union_right _ b)
    exact seed_mem_ancestors _ _ (ev ▸ mem_union_left _ a)
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) :
      Inner G V B k ↔ ∃ h ∈ ancestors G V, c ∈ band G V h ∧ Disjoint (scope G (band G V h)) B := by
    have eq (h) (nv : k ∉ V) : k ∈ band G V h ↔ c ∈ band G V h := by
      rcases mem_insert.mp hk with rfl|e
      · rfl
      rw [in_band,in_band]; exact clan_edge ca e nv
    constructor
    · rintro ⟨nv,h,ah,b,d⟩
      exact ⟨h,ah,(eq h nv).mp b,d⟩
    rintro ⟨h,ah,b,d⟩
    have nv : k ∉ V := by
      rw [ev]
      exact fun v => disjoint_left.mp d (in_scope.mpr ⟨_,b,hk⟩) ((mem_union.mp v).resolve_left nk)
    exact ⟨nv,h,ah,(eq h nv).mpr b,d⟩
  exact (aux i hi ni).trans (aux j hj nj).symm

theorem side_event (ac : Acyclic J) (sj : J.Sub G) (M : Model J (fun _ => Fin 2))
    (ev : V = A ∪ B) (hx : ∀ i ∈ H, Side G V A B i) (x z : Vec n 2) :
    probAt M.joint H x V z = probAt M.joint H x A z := by
  let D := H ∩ A
  let X := H \ A
  have da : D ⊆ A := inter_subset_right
  have dv : D ⊆ V := da.trans (ev ▸ subset_union_left)
  have inn (i) (hi : i ∈ X) := (hx i (mem_sdiff.mp hi).1).resolve_left (mem_sdiff.mp hi).2
  have ds := sep_sub26 sj (side_sep ev inn)
  have d : Disjoint X V := disjoint_left.mpr (fun i hi => (inn i hi).1)
  have f (Y) (hy : Y ⊆ A ∨ (Disjoint Y V ∧ DSep J Y B A)) :
      probAt M.joint Y x V z = probAt M.joint Y x A z := by
    have e : V = B ∪ A := ev.trans (union_comm _ _)
    rw [e] at hy ⊢
    exact event_less ac M hy _ _
  have e : H = D ∪ X := by ext i; simp only [D,X,mem_union,mem_inter,mem_sdiff]; tauto
  rw [e,event_product _ _ _ _ _ _ (.inl dv),event_product _ _ _ _ _ A (.inl da),
    f D (.inl da),f X (.inr ⟨d,ds⟩)]

theorem side_marg (ac : Acyclic J) (sj : J.Sub G) (M : Model J (fun _ => Fin 2))
    (ab : Disjoint A B) (ev : V = A ∪ B) (hx : ∀ i ∈ H, Side G V A B i) (x : Vec n 2) :
    adjusted M A B H x = marg M.joint H x :=
  adjusted_one ac M ab x H (fun z => ev ▸ side_event ac sj M ev hx x z)

theorem no_trek (ac : Acyclic J) (p : Reach J a i) (q : Reach J a j)
    (h : ∀ (M : Model J (fun _ => Fin 2)) (x : Vec n 2),
      marg M.joint ({i} ∪ {j}) x = marg M.joint {i} x * marg M.joint {j} x) : False := by
  by_cases e : i = j
  · subst j
    let M := SetTools.Binary.fair J
    let x : Vec n 2 := fun _ => 0
    have norm : marg M.joint ∅ x = 1 := by rw [marg_empty,← M.doJoint_empty x,M.sum_doJoint ac]
    apply SetTools.Binary.noSelf (notMem_empty i) M
    apply sub_eq_zero.mpr
    change marg M.joint (insert i (insert i ∅)) x * marg M.joint ∅ x =
      marg M.joint (insert i ∅) x * marg M.joint (insert i ∅) x
    rw [norm,mul_one,insert_idem]
    simpa only [union_self,insert_empty] using h M x
  exact clash ac h e p q

theorem sink_under (G : Graph (Fin n)) (t : Fin n) (i) : t ∉ under G {t} i := by
  simp [under]

def Oriented (R : Fin 4 → Finset (Fin n)) (A B : Finset (Fin n)) :=
  (A = R 2 ∧ B = R 3) ∨ (A = R 3 ∧ B = R 2)

theorem orient (hr : Binding R t y) (or : Oriented R A B) :
    R 2 ∪ R 3 = A ∪ B ∧ Disjoint A B ∧ t ∉ A ∧ t ∉ B := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  rcases or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,ab,ta,tb⟩
  exact ⟨union_comm _ _,ab.symm,tb,ta⟩

theorem swap_adjust (or : Oriented R A B) (M : Model J (fun _ => Fin 2)) (x : Vec n 2) :
    adjusted M (R 2) (R 3) H x = adjusted M A B H x := by
  rcases or with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  exact adjusted_swap _ _

theorem live_disjoint_sub (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (N : Network G (R 2 ∪ R 3) t t)
    (hn : Live G N.H (R 2) (R 3) t)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (hj : j ∈ scope G N.H) (o : Oriented R A B)
    (si : Side G (R 2 ∪ R 3) A B i) (sj : Side G (R 2 ∪ R 3) A B j)
    (sub : J.Sub G) (np : ¬ Reach J t i) (p : Reach J a i) (q : Reach J a j) : False := by
  obtain ⟨ev,ab,_⟩ := orient hr o
  have ac := sub_ac hG sub
  apply no_trek ac p q
  intro M x
  have e := adj_live hG hr hv sub np N hn hi hj M x
  have l : ∀ k ∈ ({i} ∪ {j} : Finset (Fin n)), Side G (R 2 ∪ R 3) A B k := by
    simp only [forall_mem_union,mem_singleton,forall_eq]; exact ⟨si,sj⟩
  have r : ∀ k ∈ ({j} : Finset (Fin n)), Side G (R 2 ∪ R 3) A B k := by simpa
  rw [swap_adjust o,swap_adjust o,side_marg ac sub M ab ev l,side_marg ac sub M ab ev r] at e
  exact e

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem band_of_mem (ha : a ∈ band G V h) : band G V a = band G V h := by
  ext i; rw [in_band,in_band]
  have ah : Clan G V a h :=
    (in_band.mp ha (fun j => Clan G V j h) clan_self fun c hc p e np =>
      ⟨fun f P pc cl => f P ((cl c hc p e np).mpr pc) cl,
       fun f P pp cl => f P ((cl c hc p e np).mp pp) cl⟩)
  exact ⟨fun f P ph cl => f P (in_band.mp ha _ ph cl) cl,
    fun f P pa cl => f P (ah _ pa cl) cl⟩

theorem band_hit (hh : h ∈ ancestors G V) : ∃ a ∈ V, a ∈ band G V h := by
  rw [← cut_anc] at hh
  obtain ⟨a,ha,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hh
  have f (j) (p : Reach (under G V) h j) (q : Reach (under G V) j a) : Clan G V h j := by
    induction p with
    | refl => exact clan_self
    | tail p e ih =>
      obtain ⟨g,n⟩ := mem_sdiff.mp e
      exact (clan_edge ((mem_ancestors_iff_reaches G V _).mpr
        ⟨_,ha,reach_mono (sub_under _ _) q⟩) g n).mp (ih (q.head e))
  exact ⟨a,ha,in_band.mpr (f a r .refl)⟩

theorem inner_sep (ev : V = A ∪ B) (u : Inner G V B i) (v : Inner G V A j) :
    DSep G {i} {j} V := by
  obtain ⟨ni,h,hh,ih,dh⟩ := u
  obtain ⟨nj,k,hk,jk,dk⟩ := v
  have n : j ∉ band G V h := by
    intro jh
    obtain ⟨a,ha,b⟩ := band_hit hh
    rw [← band_of_mem jk,band_of_mem jh] at dk
    exact (mem_union.mp (ev ▸ ha)).elim (disjoint_left.mp dk (self_scope b))
      (disjoint_left.mp dh (self_scope b))
  apply sep_coloring (· ∈ band G V h) (by simpa) (by simpa)
  intro c hc p hp np q hq nq
  have ca : c ∈ ancestors G V := by
    apply back_prop _ _ (· ∈ ancestors G V) _ (fun _ ha _ e =>
      ancestors_parent_closed _ _ ha e) c hc
    simp only [forall_mem_union,mem_singleton,forall_eq]
    exact ⟨⟨clan_sub hh (in_band.mp ih),clan_sub hk (in_band.mp jk)⟩,
      fun _ h => seed_mem_ancestors _ _ h⟩
  have aux (l) (hl : l ∈ insert c (G c)) (nl : l ∉ V) :
      l ∈ band G V h ↔ c ∈ band G V h := by
    rcases mem_insert.mp hl with rfl|e
    · rfl
    rw [in_band,in_band]; exact clan_edge ca e nl
  exact (aux _ hp np).trans (aux _ hq nq).symm

theorem event_sep (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (x z : Vec n 2) (ds : DSep J A B V) (av : Disjoint A V) (bv : Disjoint B V) :
    probAt M.joint (A ∪ B) x V z = probAt M.joint A x V z * probAt M.joint B x V z := by
  let u (i : Fin n) := if i ∈ V then z i else x i
  have eq (X) (d : Disjoint X V) : probAt M.joint X x V z = cond M.joint X V u := by
    have eu (i) (hi : i ∈ V) : u i = z i := ite_eq_left hi
    rw [probAt,cond,marg_congr M.joint V eu]
    congr 1
    simp only [marg,sum_filter,restricted,forall_mem_union]
    apply sum_congr rfl; intro w _
    have a : (∀ i ∈ X, w i = u i) ↔ ∀ i ∈ X, w i = x i :=
      forall₂_congr fun i hi => by simp [u,disjoint_left.mp d hi]
    have b : (∀ i ∈ V, w i = u i) ↔ ∀ i ∈ V, w i = z i :=
      forall₂_congr fun i hi => by rw [eu _ hi]
    simp only [a,b]; split_ifs <;> tauto
  rw [eq _ (disjoint_union_left.mpr ⟨av,bv⟩),eq _ av,eq _ bv,← SetTools.markov ac M ds]
  unfold cond
  rw [union_assoc,div_mul_div_cancel₀ (positive_margin _ _ _).ne']

theorem adjusted_both (ac : Acyclic J) (M : Model J (fun _ => Fin 2))
    (ab : Disjoint A B) (x : Vec n 2) (X Y : Finset (Fin n))
    (one : ∀ z, probAt M.joint (X ∪ Y) x (A ∪ B) z =
      probAt M.joint X x (A ∪ B) z * probAt M.joint Y x (A ∪ B) z)
    (ex : ∀ z, probAt M.joint X x (A ∪ B) z = probAt M.joint X x A z)
    (ey : ∀ z, probAt M.joint Y x (A ∪ B) z = probAt M.joint Y x B z) :
    adjusted M A B (X ∪ Y) x = marg M.joint X x * marg M.joint Y x := by
  have norm (z) : marg M.joint ∅ z = 1 := by rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint ac]

  have pair (z) : cond M.joint A ∅ z * (cond M.joint B ∅ z *
      probAt M.joint (X ∪ Y) x (A ∪ B) z) =
      marg (restricted M.joint X x) A z * marg (restricted M.joint Y x) B z := by
    rw [one,ex,ey,probAt,probAt,cond,cond,union_empty,union_empty,norm,div_one,div_one]
    rw [mul_left_comm (marg M.joint B z),mul_div_cancel₀ _ (positive_margin _ _ _).ne',
      ← mul_assoc,mul_div_cancel₀ _ (positive_margin _ _ _).ne']
  have total (U S : Finset (Fin n)) :
      ∑ z ∈ off S x, marg (restricted M.joint U x) S z = marg M.joint U x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint U x) (show Disjoint S ∅ by simp) x
  unfold adjusted
  rw [split_sum ab,← total X A,← total Y B,mul_sum]
  simp only [pair]
  apply sum_congr rfl
  intro z hz
  rw [sum_mul]
  have e (w : Vec n 2) (hw : w ∈ off A z) :
      marg (restricted M.joint Y x) B w = marg (restricted M.joint Y x) B z := by
    simp only [off,mem_filter] at hw
    exact marg_congr _ _ (fun i hi => hw.2 i (disjoint_right.mp ab hi))
  rw [sum_congr rfl (fun w hw => congrArg (marg (restricted M.joint X x) A w * ·) (e w hw))]
  have zs : ∑ w ∈ off A z, marg (restricted M.joint X x) A w = marg M.joint X x := by
    simpa [marg_empty,restricted,marg,sum_filter] using
      sum_marg_set (restricted M.joint X x) (show Disjoint A ∅ by simp) z

  rw [← sum_mul,← sum_mul,zs,total]

theorem opposite_disjoint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y)) (ne : t ≠ i)
    (hj : j ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y)) (nf : t ≠ j)
    (o : Oriented R A B)
    (si : Side G (R 2 ∪ R 3) A B i) (sj : Side G (R 2 ∪ R 3) B A j)
    (p : Reach (under G {t}) a i) (q : Reach (under G {t}) a j) : False := by
  obtain ⟨ev,ab,_⟩ := orient hr o
  have sub := sub_under G {t}
  have ac := sub_ac hG sub
  apply no_trek ac p q
  intro M x
  have cov : ({i} ∪ {j} : Finset _) ⊆ scope G (canopy G (insert t (R 2 ∪ R 3)) y) :=
    union_subset (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj)
  rw [← adj_top hG hr hv sub (sink_under _ _) M x _ cov (by simp [ne,nf]),swap_adjust o]
  apply adjusted_both ac M ab
  · intro z
    rcases si with ia|iu
    · exact event_product _ _ _ _ _ _ (.inl (singleton_subset_iff.mpr (mem_union_left _ ia)))
    rcases sj with jb|ju
    · exact event_product _ _ _ _ _ _ (.inr (singleton_subset_iff.mpr (mem_union_right _ jb)))
    rw [← ev]
    exact event_sep ac _ _ _ (sep_sub26 sub (inner_sep ev iu ju))
      (disjoint_singleton_left.mpr iu.1) (disjoint_singleton_left.mpr ju.1)
  · intro z
    rw [← ev]
    exact side_event ac sub M ev (by simpa) _ _
  intro z
  rw [← ev]
  exact side_event ac sub M (ev.trans (union_comm _ _)) (by simpa) _ _

end
end Nets26

/- An outcome input belongs to the scope of an outcome table above
the cut. The treatment tests also access whole mixed bands attached
to treatment. The next lemmas exclude shared ancestors of inputs. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

def MixedBand (G : Graph (Fin n)) (V A B : Finset (Fin n)) (h : Fin n) :=
  ¬ Disjoint (scope G (band G V h)) A ∧ ¬ Disjoint (scope G (band G V h)) B

def YInput (G : Graph (Fin n)) (V A B : Finset (Fin n)) (t y i : Fin n) :=
  i ∈ scope G (canopy G (insert t V) y) ∧ t ≠ i ∧ Side G V A B i

def TInput (G : Graph (Fin n)) (V A B : Finset (Fin n)) (t i : Fin n) :=
  Side G V A B i ∧ (i ∈ scope G (canopy G V t) ∨
    ∃ h ∈ canopy G V t, h ∈ ancestors G V ∧ MixedBand G V A B h ∧ i ∈ scope G (band G V h))

theorem Oriented.flip (o : Oriented R A B) : Oriented R B A :=
  Or.elim o (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)

theorem t_live (hG : Acyclic G) (hr : Binding R t y) (o : Oriented R A B)
    (ev : V = R 2 ∪ R 3) (hj : TInput G V A B t j) :
    ∃ N : Network G (R 2 ∪ R 3) t t, Live G N.H (R 2) (R 3) t ∧ j ∈ scope G N.H := by
  subst V
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have nt : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  rcases hj.2 with top|⟨h,ht,hh,mix,bj⟩
  · obtain ⟨N,en⟩ := top_net G (R 2 ∪ R 3) t t ∅ (by simp) (by simp)
    rw [union_empty] at en
    refine ⟨N,?_,by rw [en]; exact top⟩
    intro a ha
    rw [en] at ha
    exact (hidden_top nt (mem_inter.mp ha).1 (mem_inter.mp ha).2).elim
  obtain ⟨N,en⟩ := band_net t hh ht
  refine ⟨N,?_,?_⟩
  case refine_2 =>
    obtain ⟨c,hc,e⟩ := in_scope.mp bj
    exact in_scope.mpr ⟨c,by rw [en]; exact mem_union_right _ hc,e⟩
  intro a h1 weak
  obtain ⟨ah,av⟩ := mem_inter.mp h1
  rw [en] at ah
  have ha := (mem_union.mp ah).resolve_left (fun h => hidden_top nt h av)
  have contra : ¬ (Disjoint (scope G (band G (R 2 ∪ R 3) h)) (R 3) ∨
      Disjoint (scope G (band G (R 2 ∪ R 3) h)) (R 2)) := by
    unfold MixedBand at mix
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact not_or.mpr mix.symm
    exact not_or.mpr mix
  apply contra
  let E := band G (R 2 ∪ R 3) h
  let J : Graph (Fin n) := fun i => if i ∈ E then G i \ {a} else ∅
  have keep (i) (hi : i ∈ E) (p) (e : p ∈ G i) (n : p ≠ a) : p ∈ J i := by simp [J,hi,e,n]
  have s : J.Sub G := by intro i; unfold J; split; exact sdiff_subset; exact empty_subset _
  have d := weak_sep hG ta tb ab (by rw [en]; exact ah) weak s
    (by intro i j e; rw [en]; apply mem_union_right; by_contra ni; simp [J,show i ∉ E from ni] at e)
    (by intro i; unfold J; split <;> simp)

  rcases mem_union.mp av with aa|bb
  · left
    have dj := ab.symm
    refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj aa)
      ?_ keep (d.1 aa)
    ext i
    have : i = a → i ∈ R 2 := by rintro rfl; exact aa
    simp only [mem_union,mem_singleton,mem_sdiff]; tauto
  right
  have dj := ab
  refine band_no hh ha av (by simp) (dj.mono_right sdiff_subset) (disjoint_right.mp dj bb)
    ?_ keep (d.2 bb)
  ext i
  have : i = a → i ∈ R 3 := by rintro rfl; exact bb
  simp only [mem_union,mem_singleton,mem_sdiff]; tauto

theorem input_exclusion (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i) (hj : TInput G V A B t j)
    (sub : J.Sub G) (np : ¬ Reach J t i) (p : Reach J a i) (q : Reach J a j) : False := by
  subst V
  obtain ⟨N,hn,nj⟩ := t_live hG hr o rfl hj
  exact live_disjoint_sub hG hr hv N hn hi.1 nj o hi.2.2 hj.1 sub np p q

theorem input_exclusion_under (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i) (hj : TInput G V A B t j)
    (p : Reach (under G {t}) a i) (q : Reach (under G {t}) a j) : False :=
  input_exclusion hG hr hv o ev hi hj (sub_under G {t})
    (fun r => hi.2.1 (reach_from_sink (sink_under _ _) r)) p q

theorem y_exclusion_under (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i) (hj : YInput G V B A t y j)
    (p : Reach (under G {t}) a i) (q : Reach (under G {t}) a j) : False := by
  subst V
  exact opposite_disjoint hG hr hv hi.1 hi.2.1 hj.1 hj.2.1 o hi.2.2 hj.2.2 p q

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem adj_treat (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hi : i ∈ scope G (canopy G (insert t (R 2 ∪ R 3)) y))
    (s : J.Sub G) (M : Model J (fun _ => Fin 2)) (x : Vec n 2) :
    adjusted M (R 2) (R 3) ({i} ∪ {t}) x =
      marg (M.doJoint {t} x) {i} x * adjusted M (R 2) (R 3) {t} x := by
  let V := R 2 ∪ R 3
  obtain ⟨_,ta,tb,_⟩ := apart hr
  have nt : t ∉ V := by simp [V,ta,tb]
  let f (v : Fin 2) : ℝ := if v = x i then 1 else 0
  have e := slice_one hG hr hv hi (M.lift s) f (by intro v; unfold f; split <;> simp) x
  let P (w : Vec n 2) := f (w i) * M.joint w
  have et (z) (hz : z ∈ off V x) : z t = x t := by
    simp only [off,mem_filter] at hz
    exact hz.2 _ nt
  have z1 (z) (hz : z ∈ off V x) :
      marg (restricted M.joint ({i} ∪ {t}) x) V z = marg P (insert t V) z := by
    simp only [marg,sum_filter,restricted,forall_mem_union,mem_singleton,forall_eq,
      forall_mem_insert,et _ hz,P,f]
    apply sum_congr rfl; intro w _; split_ifs <;> first | tauto | simp only [zero_mul,one_mul]
  have z2 (z) (hz : z ∈ off V x) :
      marg (restricted M.joint {t} x) V z = marg M.joint (insert t V) z := by
    simp only [marg,sum_filter,restricted,mem_singleton,forall_eq,forall_mem_insert,et _ hz]
    apply sum_congr rfl; intro w _; split_ifs <;> tauto
  have q : adjusted M (R 2) (R 3) {t} x = sum26 M.joint (R 2) (R 3) {t} V x := by
    apply sum_congr rfl
    intro z hz
    unfold probAt score26 cond
    rw [singleton_union,z2 z hz]
  have r : marg (M.doJoint {t} x) {i} x = ∑ w, f (w i) * M.doJoint {t} x w := by
    simp only [marg,sum_filter,mem_singleton,forall_eq,f,ite_mul,one_mul,zero_mul]
  rw [q,r]
  refine Eq.trans ?_ e
  apply sum_congr rfl
  intro z hz
  unfold probAt
  rw [z1 z hz]
  rfl

theorem exclude_path (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i)
    (s : J.Sub G) (root : J t = ∅) (p : Reach J t i)
    (ds : DSep J {t} A B)
    (dt : DSep J {i} {t} V) : False := by
  subst V
  obtain ⟨ev,ab,ta,tb⟩ := orient hr o
  have ac := sub_ac hG s
  apply no_trek ac p (Relation.ReflTransGen.refl)
  intro M x
  have e := adj_treat hG hr hv hi.1 s M x
  have d (z) : probAt M.joint {t} x (A ∪ B) z = probAt M.joint {t} x B z :=
    event_less ac M (Or.inr ⟨by simp [ta,tb],ds⟩) _ _
  have obs : marg (M.doJoint {t} x) {i} x = marg M.joint {i} x := by
    rw [swap_adjust o,swap_adjust o] at e
    have u : ∀ k ∈ ({i} : Finset _), Side G (R 2 ∪ R 3) A B k := by simpa using hi.2.2
    have g : adjusted M A B {t} x = marg M.joint {t} x := by
      rw [adjusted_swap]
      exact adjusted_one ac M ab.symm _ _ (by rw [union_comm B]; exact d)
    have q : adjusted M A B ({i} ∪ {t}) x = marg M.joint {i} x * marg M.joint {t} x := by
      apply adjusted_both ac M ab
      · intro z
        by_cases ia : i ∈ A ∪ B
        · exact event_product _ _ _ _ _ _ (.inl (singleton_subset_iff.mpr ia))
        exact event_sep ac M x z (ev ▸ dt) (disjoint_singleton_left.mpr ia) (by simp [ta,tb])
      · intro z; rw [← ev]; exact side_event ac s M ev u x z
      exact d
    rw [q,g] at e
    exact mul_right_cancel₀ (positive_margin _ _ _).ne' e.symm
  have fac (w : Vec n 2) :
      (if ∀ k ∈ ({i} ∪ {t} : Finset _), w k = x k then M.joint w else 0) =
      (if ∀ k ∈ ({i} : Finset _), w k = x k then M.doJoint {t} x w else 0) * M.cpt t x (x t) := by
    have e := M.local_ t w x (by simp [root])
    by_cases h : w t = x t
    · simp only [Model.doJoint,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),
        forall_mem_union,mem_singleton,forall_eq,h,e,ite_true,and_true]
      split <;> simp [mul_comm]
    simp [Model.doJoint,h]
  have ft : marg M.joint {t} x = M.cpt t x (x t) := by
    have eq (w : Vec n 2) : (if ∀ j ∈ ({t} : Finset _), w j = x j then M.joint w else 0) =
        M.doJoint {t} x w * M.cpt t x (x t) := by
      by_cases e : w t = x t
      · have et := M.local_ t w x (by simp [root])
        simp [Model.doJoint,e,Model.joint,← erase_eq,← mul_prod_erase univ _ (mem_univ t),et,mul_comm]
      simp [Model.doJoint,e]
    rw [marg,sum_filter]
    simp only [mem_singleton,forall_eq] at eq ⊢
    simp only [eq,← sum_mul,M.sum_doJoint (sub_ac hG s),one_mul]
  rw [ft,← obs]
  simp only [marg,sum_filter,sum_mul]
  exact sum_congr rfl fun w _ => fac w

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem first_opposite (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i)
    (hb : j ∈ B) (r : Reach (under G V) t j) (q : Reach G j i) : False := by
  obtain ⟨vu,ab,ta,tb⟩ := orient hr o
  have vv := ev.trans vu
  have jv : j ∈ V := vv ▸ mem_union_right _ hb
  have tj := (ne_of_mem_of_not_mem hb tb).symm
  obtain ⟨rank,rk⟩ := id hG
  let U := canopy G V j
  let L := U.erase j
  have g (u) (hu : u ∈ U) : Reach G u j :=
    reach_mono (sub_under G V) ((mem_ancestors_singleton_iff _ _ _).mp hu)
  have nv (u) (hu : u ∈ L) : u ∉ V :=
    fun h => ne_of_mem_erase hu (reach_from_sink (fun _ e => (mem_sdiff.mp e).2 h)
      ((mem_ancestors_singleton_iff _ _ _).mp (mem_of_mem_erase hu)))
  have tl : t ∈ L := mem_erase.mpr ⟨tj,(mem_ancestors_singleton_iff _ _ _).mpr r⟩
  have ju : j ∈ U := seed_mem_ancestors _ _ (mem_singleton_self _)
  have ni : i ∉ L := fun e =>
    (reach_rank_strict rk (g _ (mem_of_mem_erase e)) (ne_of_mem_erase e)).not_ge (reach_rank rk q)
  let J : Graph (Fin n) := fun c =>
    if c = t then ∅ else if c ∈ U then G c ∩ L else G c \ L
  have sub : J.Sub G := by intro c; unfold J; split_ifs; exact empty_subset _; exact inter_subset_left; exact sdiff_subset
  have p : Reach J t j := by
    have aux (u) (p : Reach (under G V) t u) (d : Reach (under G V) u j) : Reach J t u := by
      induction p with
      | refl => exact .refl
      | @tail a b p e ih =>
        have bu : b ∈ U := (mem_ancestors_singleton_iff _ _ _).mpr d
        have au : a ∈ U := ancestors_parent_closed _ _ bu e
        obtain ⟨e',na⟩ := mem_sdiff.mp e
        have al : a ∈ L := mem_erase.mpr ⟨ne_of_mem_of_not_mem jv na |>.symm,au⟩
        have bt : b ≠ t := ne_of_apply_ne rank
          ((reach_rank rk (reach_mono (sub_under _ _) p)).trans_lt (rk _ _ e')).ne'
        exact (ih (d.head e)).tail (by simp [J,bt,bu,al,e'])
    exact aux _ r .refl
  have w : Reach J j i := by
    clear hi ni
    induction q with
    | refl => exact .refl
    | @tail a b q e ih =>
      have nu : b ∉ U := fun h => ((reach_rank rk q).trans_lt (rk _ _ e)).not_ge
        (reach_rank rk (g _ h))
      have bt := ne_of_mem_of_not_mem (mem_of_mem_erase tl) nu
      have al : a ∉ L := fun h =>
        (reach_rank_strict rk (g _ (mem_of_mem_erase h)) (ne_of_mem_erase h)).not_ge (reach_rank rk q)
      exact ih.tail (by simp [J,bt.symm,nu,al,e])
  have sep (X Z : Finset (Fin n)) (jz : j ∈ Z) (no : ∀ k ∈ X, k ∉ L) :
      DSep J {t} X Z := by
    apply sep_coloring (· ∈ L) (by simpa) no
    intro c _ k hk nk l hl nl
    have aux (a) (ha : a ∈ insert c (J c)) (nz : a ∉ Z) : a ∈ L ↔ c ∈ U := by
      rcases mem_insert.mp ha with rfl | e
      · simp [L,ne_of_mem_of_not_mem jz nz |>.symm]
      unfold J at e
      split_ifs at e with et ec
      · exact (notMem_empty _ e).elim
      · exact iff_of_true (mem_inter.mp e).2 ec
      exact iff_of_false (mem_sdiff.mp e).2 ec
    exact (aux _ hk nk).trans (aux _ hl nl).symm
  exact exclude_path hG hr hv o ev hi sub (by simp [J]) (p.trans w)
    (sep A B hb fun a ha h => nv _ h (vv ▸ mem_union_left _ ha))
    (sep {i} V jv (by simpa)).symm

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem first_hit (p : Reach G a i) :
    Reach (under G V) a i ∨ ∃ v ∈ V, Reach (under G V) a v ∧ Reach G v i := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail b c p e ih =>
    rcases ih with f|⟨u,hu,f,g⟩
    · by_cases bv : b ∈ V
      · exact Or.inr ⟨b,bv,f,.single e⟩
      exact Or.inl (f.tail (mem_sdiff.mpr ⟨e,bv⟩))
    exact Or.inr ⟨u,hu,f,g.tail e⟩

theorem band_path (p : Reach (under G V) a i) (hi : i ∈ ancestors G V) :
    i ∈ band G V a := by
  apply in_band.mpr
  induction p with
  | refl => exact clan_self
  | tail p e ih =>
    obtain ⟨g,n⟩ := mem_sdiff.mp e
    exact (clan_edge hi g n).mp (ih (ancestors_parent_closed _ _ hi g))

theorem under_after (hG : Acyclic G) (p : Reach G t j) (ne : t ≠ j)
    (q : Reach G j i) : Reach (under G {t}) j i := by
  obtain ⟨r,rk⟩ := hG
  apply reach_under_of_no_through _ q
  intro a ha h
  obtain rfl := mem_singleton.mp ha
  exact (reach_rank_strict rk p ne).not_ge (reach_rank rk h.1)

theorem post_pure (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i) (p : Reach G t i) :
    t ∈ ancestors G V ∧ Disjoint (scope G (band G V t)) B := by
  obtain ⟨vu,ab,ta,tb⟩ := orient hr o
  have vv := ev.trans vu
  have aux (j) (ha : j ∈ A) (r : Reach (under G V) t j) (q : Reach G j i) :
      t ∈ ancestors G V ∧ Disjoint (scope G (band G V t)) B := by
    have jv := show j ∈ V from vv ▸ mem_union_left _ ha
    have rt := reach_mono (sub_under _ _) r
    have ht := (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,jv,rt⟩
    have bj := self_scope (G := G) (band_path r (seed_mem_ancestors _ _ jv))
    refine ⟨ht,?_⟩
    by_contra nb
    have tj : TInput G V A B t j := ⟨Or.inl ha,Or.inr
      ⟨t,seed_mem_ancestors _ _ (mem_singleton_self _),ht,
        ⟨fun d => disjoint_left.mp d bj ha,nb⟩,bj⟩⟩
    exact input_exclusion_under hG hr hv o ev hi tj
      (under_after hG rt (ne_of_mem_of_not_mem ha ta).symm q) .refl
  rcases first_hit (V := V) p with r|⟨v,hv',r,q⟩
  · rcases hi.2.2 with ha|⟨_,h,ah,b,d⟩
    · exact aux _ ha r .refl
    have ai := clan_sub ah (in_band.mp b)
    have bt := band_path r ai
    rw [← band_of_mem b,band_of_mem bt] at d
    obtain ⟨v,hv',s⟩ := (mem_ancestors_iff_reaches _ _ _).mp ai
    exact ⟨(mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv',p.trans s⟩,d⟩
  rcases mem_union.mp (show v ∈ A ∪ B from vv ▸ hv') with ha|hb
  · exact aux _ ha r q
  exact (first_opposite hG hr hv o ev hi hb r q).elim

theorem same_band_t (ht : t ∈ ancestors G V) (h : i ∈ canopy G V t) :
    band G V i = band G V t :=
  (band_of_mem (band_path ((mem_ancestors_singleton_iff _ _ _).mp h) ht)).symm

theorem pure_t_block (ev : V = A ∪ B) (_nt : t ∉ V) (ht : t ∈ ancestors G V)
    (d : Disjoint (scope G (band G V t)) B) (hi : TInput G V B A t i) : False := by
  have no (c) (hc : c ∈ canopy G V t) : Disjoint (scope G (band G V c)) B := by
    rw [same_band_t ht hc]; exact d
  rcases hi.2 with s|⟨h,hh,_,m,_⟩
  · obtain ⟨c,hc,e⟩ := in_scope.mp s
    rcases hi.1 with b|⟨ni,h,ah,bi,di⟩
    · exact disjoint_left.mp (no _ hc) (in_scope.mpr ⟨_,in_band.mpr clan_self,e⟩) b
    have ti : i ∈ canopy G V t := by
      rcases mem_insert.mp e with rfl|e
      · exact hc
      exact ancestors_parent_closed _ _ hc (mem_sdiff.mpr ⟨e,ni⟩)
    obtain ⟨a,ha,ba⟩ := band_hit ah
    have eq : band G V h = band G V t := (band_of_mem bi).symm.trans (same_band_t ht ti)
    rw [eq] at di ba
    exact (mem_union.mp (ev ▸ ha)).elim (disjoint_left.mp di (self_scope ba))
      (disjoint_left.mp d (self_scope ba))
  exact m.1 (no _ hh)

end
end Nets26

/- When elementary deletions are exhausted, every remaining variable
is attached to a treatment or outcome table, possibly through a band.
A terminal variable in the ancestors of V must itself be an input. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

def Top (G : Graph (Fin n)) (V : Finset (Fin n)) (t y i : Fin n) :=
  i ∈ canopy G V t ∨ i ∈ canopy G (insert t V) y

def Zone (G : Graph (Fin n)) (V : Finset (Fin n)) (t y i : Fin n) :=
  Top G V t y i ∨ ∃ h, Top G V t y h ∧ h ∈ ancestors G V ∧ i ∈ band G V h

theorem head_top (hc : Top G V t y j) (e : i ∈ G j) (ni : i ∉ V) :
    Top G V t y i := by
  by_cases it : i = t
  · subst i; exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
  exact hc.imp (fun h => ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,ni⟩))
    (fun h => ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨e,by simp [ni,it]⟩))

theorem top_cover (hc : i ∈ ancestors G ({t,y} ∪ V)) :
    Top G V t y i ∨ i ∈ ancestors G V := by
  apply back_prop _ _ (fun i => Top G V t y i ∨ i ∈ ancestors G V) _ _ i hc
  · intro j hj
    rcases mem_union.mp hj with h|h
    · rcases mem_insert.mp h with rfl|e
      · exact Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)))
      obtain rfl := mem_singleton.mp e
      exact Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _)))
    exact Or.inr (seed_mem_ancestors _ _ h)
  intro j hj k e
  by_cases kv : k ∈ V
  · exact Or.inr (seed_mem_ancestors _ _ kv)
  exact hj.imp (fun h => head_top h e kv) (fun h => ancestors_parent_closed _ _ h e)

theorem zone_edge (hc : j ∈ ancestors G ({t,y} ∪ V)) (e : i ∈ G j)
    (ni : i ∉ V) : Zone G V t y i ↔ Zone G V t y j := by
  have top (h : Top G V t y j) := head_top h e ni
  rcases top_cover hc with h|h
  · exact iff_of_true (Or.inl (top h)) (Or.inl h)
  constructor
  · rintro (hi|⟨v,hv,av,bi⟩)
    · exact Or.inr ⟨i,hi,ancestors_parent_closed _ _ h e,
        in_band.mpr ((clan_edge h e ni).mp clan_self)⟩
    exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mp (in_band.mp bi))⟩
  rintro (hj|⟨v,hv,av,bj⟩)
  · exact Or.inl (top hj)
  exact Or.inr ⟨v,hv,av,in_band.mpr ((clan_edge h e ni).mpr (in_band.mp bj))⟩

theorem zone_cover (nt : t ∉ V) (ny : y ∉ V) (ha : a ∈ V)
    (sep : ¬ DSep G {t,y} {a} (V \ {a})) :
    ∃ c, Zone G V t y c ∧ a ∈ insert c (G c) := by
  by_contra hn
  apply sep
  apply sep_coloring (fun i => Zone G V t y i ∧ i ∉ V)
  · intro i hi
    rcases mem_insert.mp hi with rfl|e
    · exact ⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),nt⟩
    obtain rfl := mem_singleton.mp e
    exact ⟨Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))),ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => h.2 ha
  rw [union_assoc,singleton_union a,← erase_eq,insert_erase ha,erase_eq]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ {a}) :
      (Zone G V t y k ∧ k ∉ V) ↔ Zone G V t y c := by
    have f (z : Zone G V t y c) : k ∉ V := by
      intro kv
      have e : k = a := by_contra fun ne => nk (mem_sdiff.mpr ⟨kv,by simp [ne]⟩)
      exact hn ⟨c,z,e ▸ hk⟩
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    exact ⟨fun z => (zone_edge hc e z.2).mp z.1,fun z => ⟨(zone_edge hc e (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm
theorem sink_block {X : Finset (Fin n)}
    (_hh : h ∈ ancestors G V) (ha : a ∈ band G V h) (av : a ∈ V)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) (xv : X ⊆ V)
    (dis : Disjoint (scope G (band G V h)) X) :
    DSep G X {a} (V \ (insert a X)) := by
  apply DSep.symm
  apply sep_coloring (fun i => i ∈ band G V h ∧ (i = a ∨ i ∉ V))
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact ⟨ha,Or.inl rfl⟩
  · exact fun i hi p => disjoint_left.mp dis (self_scope p.1) hi
  have e : {a} ∪ X ∪ (V \ insert a X) = V := by
    ext i
    have x : i ∈ X → i ∈ V := fun h => xv h
    have a' : i = a → i ∈ V := by rintro rfl; exact av
    simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [e]
  intro c hc i hi ni j hj nj
  have aux (k) (hk : k ∈ insert c (G c)) (nk : k ∉ V \ insert a X) :
      (k ∈ band G V h ∧ (k = a ∨ k ∉ V)) ↔ c ∈ band G V h := by
    by_cases kv : k ∈ V
    · have vv : k = a ∨ k ∈ X := mem_insert.mp (by_contra fun e => nk (mem_sdiff.mpr ⟨kv,e⟩))
      rcases vv with rfl|x
      · have eq := (mem_insert.mp hk).resolve_right (sink _ hc)
        rw [← eq]; simp
      exact iff_of_false (fun z => disjoint_left.mp dis (self_scope z.1) x)
        (fun z => disjoint_left.mp dis (in_scope.mpr ⟨_,z,hk⟩) x)
    simp only [kv,not_false_eq_true,or_true,and_true,in_band]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    exact clan_edge hc e kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem red_facts (hr : Binding R t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3) (ha : a ∈ A) :
    (¬ DSep G {t,y} {a} (V \ {a})) ∧ ¬ DSep G B {a} (A \ {a}) := by
  obtain ⟨vu,ab,_⟩ := orient hr o
  have eq : V \ {a} = A \ {a} ∪ B := by
    ext k
    have : k ∈ B → k ≠ a := fun h => ne_of_mem_of_not_mem h (disjoint_left.mp ab ha)
    rw [ev,vu]; simp only [mem_union,mem_sdiff,mem_singleton]; tauto
  rw [eq]
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact not_or.mp fun u => red 0 a ha ((dropA_iff hr _).mpr u)
  rw [union_comm]
  exact not_or.mp fun u => red 1 a ha ((dropB_iff hr _).mpr u)

theorem red_terminal (hr : Binding R t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3) (ha : a ∈ A)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) :
    MixedBand G V A B a := by
  obtain ⟨vu,ab,_⟩ := orient hr o
  have av : a ∈ V := (ev.trans vu) ▸ mem_union_left _ ha
  have ba : a ∈ band G V a := in_band.mpr clan_self
  refine ⟨fun d => disjoint_left.mp d (self_scope ba) ha,fun d => (red_facts hr red o ev ha).2 ?_⟩
  have eq : A \ {a} = V \ insert a B := by
    ext k
    have : k ∈ A → k ∉ B := fun h => disjoint_left.mp ab h
    rw [ev,vu]; simp only [mem_union,mem_insert,mem_sdiff,mem_singleton]; tauto
  rw [eq]
  exact sink_block (seed_mem_ancestors _ _ av) ba av sink (by rw [ev,vu]; exact subset_union_right) d

theorem dates (hr : Binding R t y) (ev : V = R 2 ∪ R 3) : t ∉ V ∧ y ∉ insert t V := by
  obtain ⟨ty,ta,tb,ya,yb,_⟩ := apart hr
  simp [ev,ty.symm,ta,tb,ya,yb]

theorem attached (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3) (ha : a ∈ A) :
    YInput G V A B t y a ∨ TInput G V A B t a ∨
    ∃ h ∈ ancestors G V, a ∈ scope G (band G V h) ∧ Disjoint (scope G (band G V h)) B ∧
      (YInput G V A B t y h ∨ TInput G V A B t h) := by
  obtain ⟨vu,ab,ta,_⟩ := orient hr o
  obtain ⟨nt,ny⟩ := dates hr ev
  have av : a ∈ V := (ev.trans vu) ▸ mem_union_left _ ha
  obtain ⟨c,hc,e⟩ := zone_cover nt (fun h => ny (mem_insert_of_mem h)) av (red_facts hr red o ev ha).1
  rcases hc with (tc|yc)|⟨h,top,hh,b⟩
  · exact Or.inr (Or.inl ⟨Or.inl ha,Or.inl (in_scope.mpr ⟨_,tc,e⟩)⟩)
  · exact Or.inl ⟨in_scope.mpr ⟨_,yc,e⟩,(ne_of_mem_of_not_mem ha ta).symm,Or.inl ha⟩
  have sh := in_scope.mpr ⟨_,b,e⟩
  have na : ¬ Disjoint (scope G (band G V h)) A := fun d => disjoint_left.mp d sh ha
  rcases top with th|yh
  · by_cases d : Disjoint (scope G (band G V h)) B
    · exact Or.inr (Or.inr ⟨h,hh,sh,d,Or.inr
        ⟨Or.inr ⟨hidden_top nt th,h,hh,in_band.mpr clan_self,d⟩,Or.inl (self_scope th)⟩⟩)
    exact Or.inr (Or.inl ⟨Or.inl ha,Or.inr ⟨h,th,hh,⟨na,d⟩,sh⟩⟩)
  have d : Disjoint (scope G (band G V h)) B := by
    have dh := band_pure hG hr hv ev hh yh
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact dh.resolve_right na
    exact dh.resolve_left na
  have nh := hidden_top ny yh
  exact Or.inr (Or.inr ⟨h,hh,sh,d,Or.inl
    ⟨self_scope yh,ne_of_mem_of_not_mem (mem_insert_self _ _) nh,
      Or.inr ⟨fun v => nh (mem_insert_of_mem v),h,hh,in_band.mpr clan_self,d⟩⟩⟩)

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

def An (J : Graph (Fin n)) (P : Fin n → Prop) (i : Fin n) :=
  ∃ a, P a ∧ Reach J i a

theorem an_self {P : Fin n → Prop} (hi : P i) : An G P i := ⟨_,hi,.refl⟩

theorem an_up {P : Fin n → Prop} (r : Reach G i j) (h : An G P j) : An G P i := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨_,ha,r.trans p⟩

theorem an_mono {P : Fin n → Prop} (s : J.Sub G) (h : An J P i) : An G P i := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨_,ha,reach_mono s p⟩

theorem terminal_reach (hG : Acyclic G) (hi : i ∈ ancestors G V) :
    ∃ a ∈ V, Reach G i a ∧ ∀ c ∈ ancestors G V, a ∉ G c := by
  classical
  obtain ⟨r,rk⟩ := hG
  let S := V.filter (Reach G i)
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  obtain ⟨a,ha,mx⟩ := exists_max_image S r ⟨v,mem_filter.mpr ⟨hv,p⟩⟩
  obtain ⟨av,q⟩ := mem_filter.mp ha
  refine ⟨_,av,q,?_⟩
  intro c hc e
  obtain ⟨w,hw,d⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  exact ((rk _ _ e).trans_le (reach_rank rk d)).not_ge (mx w (mem_filter.mpr ⟨hw,(q.tail e).trans d⟩))

theorem term_input (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3) (ha : a ∈ A)
    (sink : ∀ c ∈ ancestors G V, a ∉ G c) :
    YInput G V A B t y a ∨ TInput G V A B t a := by
  rcases attached hG hr hv red o ev ha with e|e|⟨h,hh,sh,d,_⟩
  · exact Or.inl e
  · exact Or.inr e
  obtain ⟨c,hc,e⟩ := in_scope.mp sh
  obtain rfl := (mem_insert.mp e).resolve_right (sink c (clan_sub hh (in_band.mp hc)))
  rw [← band_of_mem hc] at d
  exact ((red_terminal hr red o ev ha sink).2 d).elim

theorem port_reach (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3) (hi : i ∈ ancestors G V) :
    An G (YInput G V A B t y) i ∨ An G (YInput G V B A t y) i ∨
    An G (TInput G V A B t) i ∨ An G (TInput G V B A t) i := by
  obtain ⟨a,ha,p,s⟩ := terminal_reach hG hi
  rw [ev,(orient hr o).1] at ha
  rcases mem_union.mp ha with aa|bb
  · rcases term_input hG hr hv red o ev aa s with y|t
    · exact Or.inl ⟨_,y,p⟩
    exact Or.inr (Or.inr (Or.inl ⟨_,t,p⟩))
  rcases term_input hG hr hv red o.flip ev bb s with y|t
  · exact Or.inr (Or.inl ⟨_,y,p⟩)
  exact Or.inr (Or.inr (Or.inr ⟨_,t,p⟩))

theorem under_self (hG : Acyclic G) (p : Reach G i t) : Reach (under G {t}) i t := by
  obtain ⟨r,rk⟩ := hG
  have aux (j) (q : Reach G i j) (s : Reach G j t) : Reach (under G {t}) i j := by
    induction q with
    | refl => exact .refl
    | tail q e ih =>
      have ne := ne_of_apply_ne r ((rk _ _ e).trans_le (reach_rank rk s)).ne
      exact (ih (s.head e)).tail (mem_sdiff.mpr ⟨e,by simp [ne]⟩)
  exact aux _ p .refl

theorem avoid_out {P : Fin n → Prop} (no : ¬ Reach G i t) (h : An G P i) :
    An (under G {t}) P i := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨_,ha,reach_under_of_no_through _ p (by simp [no])⟩

theorem pure_edge (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (ht : t ∈ ancestors G V) (d : Disjoint (scope G (band G V t)) B)

    {k c : Fin n} (et : Reach (under G {t}) k c) (hc : c ∈ ancestors G V) :
    An (under G {t}) (YInput G V A B t y) k ↔ An (under G {t}) (YInput G V A B t y) c := by
  have tain : TInput G V A B t t :=
    ⟨Or.inr ⟨(dates hr ev).1,t,ht,in_band.mpr clan_self,d⟩,
      Or.inl (self_scope (seed_mem_ancestors _ _ (mem_singleton_self _)))⟩
  refine ⟨?_,an_up et⟩
  rintro ⟨v,yv,p⟩
  have no : ¬ Reach G c t := fun q =>
    input_exclusion_under hG hr hv o ev yv tain p (et.trans (under_self hG q))
  rcases port_reach hG hr hv red o ev hc with ya|yb|ta|tb
  · exact avoid_out no ya
  · obtain ⟨w,yw,q⟩ := avoid_out no yb
    exact (y_exclusion_under hG hr hv o ev yv yw p (et.trans q)).elim
  · obtain ⟨w,tw,q⟩ := avoid_out no ta
    exact (input_exclusion_under hG hr hv o ev yv tw p (et.trans q)).elim
  obtain ⟨w,tw,_⟩ := tb
  exact (pure_t_block (ev.trans (orient hr o).1) (dates hr ev).1 ht d tw).elim
theorem pure_color (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (ht : t ∈ ancestors G V) (d : Disjoint (scope G (band G V t)) B)
    (hh : h ∈ ancestors G V) (nh : t ∉ band G V h)
    (bi : i ∈ band G V h) (bj : j ∈ band G V h) :
    An (under G {t}) (YInput G V A B t y) i ↔ An (under G {t}) (YInput G V A B t y) j := by
  refine clan_ind hh _ ?_ bi bj
  intro c hc k e nk
  have ck : k ∈ band G V h :=
    in_band.mpr ((clan_edge (clan_sub hh (in_band.mp hc)) e nk).mpr (in_band.mp hc))
  have et : Reach (under G {t}) k c :=
    .single (mem_sdiff.mpr ⟨e,by simp [ne_of_mem_of_not_mem ck nh]⟩)
  exact pure_edge hG hr hv red o ev ht d et (clan_sub hh (in_band.mp hc))

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem scope_lead (s : i ∈ scope G (band G V h)) (ne : i ≠ t) :
    ∃ c ∈ band G V h, Reach (under G {t}) i c := by
  obtain ⟨c,hc,e⟩ := in_scope.mp s
  refine ⟨c,hc,?_⟩
  rcases mem_insert.mp e with rfl|e
  · exact .refl
  exact .single (mem_sdiff.mpr ⟨e,by simp [ne]⟩)

theorem pure_no_other (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (ht : t ∈ ancestors G V) (d : Disjoint (scope G (band G V t)) B)
    (b : a ∈ B) (l : An (under G {t}) (YInput G V A B t y) a) : False := by
  obtain ⟨vu,_,ta,tb⟩ := orient hr o
  have f {i} (h : TInput G V B A t i) := pure_t_block (ev.trans vu) (dates hr ev).1 ht d h
  rcases attached hG hr hv red o.flip ev b with yb|bt|⟨h,hh,sh,_,yh|th⟩
  · obtain ⟨v,hv',p⟩ := l
    exact y_exclusion_under hG hr hv o ev hv' yb p .refl
  · exact f bt
  · have nh : t ∉ band G V h := fun e => disjoint_left.mp d (by rwa [band_of_mem e]) b
    obtain ⟨c,hc,q⟩ := scope_lead sh (ne_of_mem_of_not_mem b tb)
    have z := (pure_edge hG hr hv red o ev ht d q (clan_sub hh (in_band.mp hc))).mp l
    obtain ⟨v,hv',p⟩ := (pure_color hG hr hv red o ev ht d hh nh hc (in_band.mpr clan_self)).mp z
    exact y_exclusion_under hG hr hv o ev hv' yh p .refl
  exact f th

theorem top_before (hG : Acyclic G) (ne : t ≠ a)
    (s : a ∈ scope G (canopy G V t)) (p : Reach G t a) : False := by
  obtain ⟨c,hc,e⟩ := in_scope.mp s
  have q := reach_mono (sub_under _ _) ((mem_ancestors_singleton_iff _ _ _).mp hc)
  obtain ⟨r,rk⟩ := hG
  apply (reach_rank_strict rk p ne).not_ge
  apply reach_rank rk
  rcases mem_insert.mp e with rfl|e
  · exact q
  exact q.head e

theorem mixed_no_post (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (ht : t ∈ ancestors G V) (d : Disjoint (scope G (band G V t)) B)
    (av : a ∈ V) (p : Reach G t a) (sink : ∀ c ∈ ancestors G V, a ∉ G c) : False := by
  obtain ⟨vu,ab,ta,tb⟩ := orient hr o
  have vv := ev.trans vu
  rcases mem_union.mp (show a ∈ A ∪ B by rwa [← vv]) with aa|bb
  · rcases term_input hG hr hv red o ev aa sink with ya|⟨_,top|⟨h,th,_,m,_⟩⟩
    · obtain ⟨v,sh,b⟩ := not_disjoint_iff.mp (red_terminal hr red o ev aa sink).2
      have nh : t ∉ band G V a := fun e => disjoint_left.mp d (by rwa [band_of_mem e]) b
      obtain ⟨c,hc,q⟩ := scope_lead sh (ne_of_mem_of_not_mem b tb)
      have f := pure_color hG hr hv red o ev ht d (seed_mem_ancestors G V av) nh
        (in_band.mpr clan_self) hc
      exact pure_no_other hG hr hv red o ev ht d b (an_up q (f.mp (an_self ya)))
    · exact top_before hG (ne_of_mem_of_not_mem aa ta).symm top p
    exact m.2 (by rw [same_band_t ht th]; exact d)
  rcases term_input hG hr hv red o.flip ev bb sink with yb|bt
  · obtain ⟨_,da⟩ := post_pure hG hr hv o.flip ev yb p
    obtain ⟨v,hv',b⟩ := band_hit ht
    exact (mem_union.mp (vv ▸ hv')).elim (disjoint_left.mp da (self_scope b))
      (disjoint_left.mp d (self_scope b))
  exact pure_t_block vv (dates hr ev).1 ht d bt

/-- Every outcome input is a nondescendant of treatment at a reduced binding. -/
theorem y_pre (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (hi : YInput G V A B t y i) : ¬ Reach G t i := by
  intro p
  obtain ⟨ht,d⟩ := post_pure hG hr hv o ev hi p
  obtain ⟨a,ha,q,s⟩ := terminal_reach hG ht
  exact mixed_no_post hG hr hv red o ev ht d ha q s

theorem y_y_disjoint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (l : An G (YInput G V A B t y) a) (r : An G (YInput G V B A t y) a) : False := by
  obtain ⟨i,hi,p⟩ := l
  obtain ⟨j,hj,q⟩ := r
  exact y_exclusion_under hG hr hv o ev hi hj
    (reach_under_of_no_through _ p (by simp [y_pre hG hr hv red o ev hi]))
    (reach_under_of_no_through _ q (by simp [y_pre hG hr hv red o.flip ev hj]))

theorem y_t_disjoint (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced26 G R)
    (o : Oriented R A B) (ev : V = R 2 ∪ R 3)
    (l : An G (YInput G V A B t y) a) (r : An G (TInput G V A B t) a) : False := by
  obtain ⟨i,hi,p⟩ := l
  obtain ⟨j,hj,q⟩ := r
  exact input_exclusion hG hr hv o ev hi hj (fun _ => Subset.rfl)
    (y_pre hG hr hv red o ev hi) p q

end
end Nets26

/- We can now choose the parts for the graphical criterion.
For the first block, Y and T denote ancestry of an outcome or treatment
input on that side. The opposite orientation gives the second block.
The set key consists of variables in the block with property Y.
We keep both blocks' outcome ancestors and each block's own treatment
ancestors. The set act consists of the latter outside the active bands.
All other variables start as contexts. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

/-- The orientation just selects which block is under consideration. -/
structure Plan (G : Graph (Fin n)) (V : Finset (Fin n)) (t y : Fin n)
    (A B : Finset (Fin n)) : Prop where
  ac : Acyclic G
  data : ∃ R : Fin 4 → Finset (Fin n), Binding R t y ∧
    SetFormula.ValidAll G (F.bindSets R) t y ∧ Reduced26 G R ∧ Oriented R A B ∧ V = R 2 ∪ R 3

theorem sub_bar (G : Graph (Fin n)) (X : Finset (Fin n)) : (bar G X).Sub G := by
  intro i; unfold bar; split; exact empty_subset _; exact Subset.rfl

theorem bar_avoid {X : Finset (Fin n)} (e : i ∈ bar G X j) : j ∉ X := by
  intro h; simp [bar,h] at e

theorem anc_sub (s : J.Sub G) {X Z : Finset (Fin n)} (h : X ⊆ Z) :
    ancestors J X ⊆ ancestors G Z := by
  intro i hi
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,h hv,reach_mono s p⟩

theorem scope_band_self (G : Graph (Fin n)) (V : Finset (Fin n)) (i) :
    i ∈ scope G (band G V i) := self_scope (in_band.mpr clan_self)

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem flip : Plan G V t y B A := by
  obtain ⟨R,b,v,r,o,e⟩ := s.data
  exact ⟨s.ac,R,b,v,r,o.flip,e⟩

theorem facts : V = A ∪ B ∧ Disjoint A B ∧ t ∉ V ∧ y ∉ insert t V := by
  obtain ⟨R,b,_,_,o,e⟩ := s.data
  exact ⟨e.trans (orient b o).1,(orient b o).2.1,dates b e⟩

theorem eq : V = A ∪ B := s.facts.1
theorem ab : Disjoint A B := s.facts.2.1
theorem nt : t ∉ V := s.facts.2.2.1
theorem ny : y ∉ V := fun h => s.facts.2.2.2 (mem_insert_of_mem h)
theorem ty : t ≠ y := fun e => s.facts.2.2.2 (mem_insert.mpr (Or.inl e.symm))
theorem av : A ⊆ V := by rw [s.eq]; exact subset_union_left
theorem casesV (iv : i ∈ V) : i ∈ A ∨ i ∈ B := mem_union.mp (s.eq ▸ iv)

abbrev Y (_s : Plan G V t y A B) := An G (YInput G V A B t y)
abbrev T (_s : Plan G V t y A B) := An G (TInput G V A B t)

theorem yy (u : s.Y i) (v : s.flip.Y i) : False := by
  obtain ⟨R,b,h,r,o,e⟩ := s.data
  exact y_y_disjoint s.ac b h r o e u v

theorem yt (u : s.Y i) (v : s.T i) : False := by
  obtain ⟨R,b,h,r,o,e⟩ := s.data
  exact y_t_disjoint s.ac b h r o e u v

theorem pre : ¬ s.Y t := by
  obtain ⟨R,b,h,r,o,e⟩ := s.data
  rintro ⟨i,hi,p⟩
  exact y_pre s.ac b h r o e hi p

theorem cover (vi : i ∈ ancestors G V) :
    s.Y i ∨ s.flip.Y i ∨ s.T i ∨ s.flip.T i := by
  obtain ⟨R,b,h,r,o,e⟩ := s.data
  exact port_reach s.ac b h r o e vi

theorem no_both (u : i ∈ canopy G V t) (v : i ∈ canopy G (insert t V) y) : False := by
  obtain ⟨R,b,h,_,_,e⟩ := s.data
  have n := cut_common_source_absent26 s.ac b h i
  rw [← e] at n
  have p : Reach (under G (insert t V)) i t := by
    have r := (mem_ancestors_singleton_iff _ _ _).mp u
    have ac := sub_ac s.ac (sub_under G V)
    have h := under_self ac r
    apply reach_mono _ h
    intro i j hj
    simp only [under,mem_sdiff,mem_insert,mem_singleton] at hj ⊢
    tauto
  exact n ⟨under_to_bar p s.nt,under_to_bar ((mem_ancestors_singleton_iff _ _ _).mp v) s.ny⟩

theorem top_out (top : Top G V t y i) : i ∉ V :=
  top.elim (hidden_top s.nt) (fun h v => hidden_top s.facts.2.2.2 h (mem_insert_of_mem v))

/-- A mixed component that is connected to either top can only be a
treatment component. All its observed arguments are treatment inputs. -/
theorem mixed (zi : Zone G V t y i) (vi : i ∈ ancestors G V)
    (m : MixedBand G V A B i) (aA : a ∈ A) (as' : a ∈ scope G (band G V i)) : s.T a := by
  obtain ⟨R,b,h,r,o,e⟩ := s.data
  obtain ⟨j,top,hj,ij⟩ : ∃ j, Top G V t y j ∧ j ∈ ancestors G V ∧ i ∈ band G V j :=
    zi.elim (fun z => ⟨_,z,vi,in_band.mpr clan_self⟩) id
  rw [band_of_mem ij] at as'
  unfold MixedBand at m
  rw [band_of_mem ij] at m
  rcases top with tj|yj
  · exact an_self ⟨Or.inl aA,Or.inr ⟨_,tj,hj,m,as'⟩⟩
  have d := band_pure s.ac b h e hj yj
  exfalso
  rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact d.elim m.2 m.1
  exact d.elim m.1 m.2

omit s in
noncomputable def key (s : Plan G V t y A B) : Finset (Fin n) := by
  classical
  exact A.filter s.Y

omit s in
noncomputable def act (s : Plan G V t y A B) : Finset (Fin n) := by
  classical
  exact A.filter (fun i => s.T i ∧ ¬ Zone G V t y i)

omit s in
noncomputable def keep (s : Plan G V t y A B) : Finset (Fin n) := by
  classical
  exact V.filter (fun i => s.Y i ∨ s.flip.Y i ∨ (i ∈ A ∧ s.T i) ∨ (i ∈ B ∧ s.flip.T i))

omit s in
noncomputable def X (s : Plan G V t y A B) := s.act ∪ s.flip.act
omit s in
noncomputable def K (s : Plan G V t y A B) := s.key ∪ s.flip.key

theorem key_iff : i ∈ s.key ↔ i ∈ A ∧ s.Y i := by classical simp [key]
theorem act_iff : i ∈ s.act ↔ i ∈ A ∧ s.T i ∧ ¬ Zone G V t y i := by classical simp [act]
theorem keep_iff : i ∈ s.keep ↔ i ∈ V ∧
    (s.Y i ∨ s.flip.Y i ∨ (i ∈ A ∧ s.T i) ∨ (i ∈ B ∧ s.flip.T i)) := by classical simp [keep]
theorem flip_keep : s.flip.keep = s.keep := by
  ext i; rw [s.flip.keep_iff,s.keep_iff]
  change (i ∈ V ∧ (s.flip.Y i ∨ s.Y i ∨ (i ∈ B ∧ s.flip.T i) ∨ (i ∈ A ∧ s.T i))) ↔ _
  tauto
theorem flip_X : s.flip.X = s.X := union_comm _ _
theorem flip_K : s.flip.K = s.K := union_comm _ _
theorem keep_sub : s.keep ⊆ V := fun _ h => (s.keep_iff.mp h).1
theorem act_sub : s.act ⊆ A := fun _ h => (s.act_iff.mp h).1
theorem key_sub : s.key ⊆ A := fun _ h => (s.key_iff.mp h).1
theorem X_sub : s.X ⊆ s.keep := by
  intro i hi
  apply s.keep_iff.mpr
  rcases mem_union.mp hi with a|b
  · obtain ⟨ia,t,_⟩ := s.act_iff.mp a
    exact ⟨s.av ia,Or.inr (Or.inr (Or.inl ⟨ia,t⟩))⟩
  obtain ⟨ib,t,_⟩ := s.flip.act_iff.mp b
  exact ⟨s.flip.av ib,Or.inr (Or.inr (Or.inr ⟨ib,t⟩))⟩
theorem K_sub : s.K ⊆ s.keep := by
  intro i hi
  apply s.keep_iff.mpr
  rcases mem_union.mp hi with a|b
  · exact ⟨s.av (s.key_sub a),Or.inl (s.key_iff.mp a).2⟩
  exact ⟨s.flip.av (s.flip.key_sub b),Or.inr (Or.inl (s.flip.key_iff.mp b).2)⟩
theorem no_X (ix : i ∈ s.X) : ¬ Zone G V t y i :=
  (mem_union.mp ix).elim (fun h => (s.act_iff.mp h).2.2) (fun h => (s.flip.act_iff.mp h).2.2)
theorem keep_A (ai : i ∈ A) (ik : i ∈ s.keep) : s.Y i ∨ s.flip.Y i ∨ s.T i := by
  rcases (s.keep_iff.mp ik).2 with h|h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h.2)
  exact (disjoint_left.mp s.ab ai h.1).elim
theorem notkeep (ai : i ∈ A) (nk : i ∉ s.keep) : ¬s.Y i ∧ ¬s.flip.Y i ∧ ¬s.T i := by
  rw [s.keep_iff] at nk
  have := s.av ai
  tauto
theorem kA (ai : i ∈ A) : i ∈ s.K ↔ s.Y i := by
  rw [K,mem_union,s.key_iff,s.flip.key_iff]
  simp [ai,disjoint_left.mp s.ab ai]

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem mix_scoped (zi : Zone G V t y i) (vi : i ∈ ancestors G V)
    (aA : a ∈ A) (as' : a ∈ scope G (band G V i))
    (jB : j ∈ B) (js : j ∈ scope G (band G V i)) : s.T a :=
  s.mixed zi vi ⟨fun d => disjoint_left.mp d as' aA,fun d => disjoint_left.mp d js jB⟩ aA as'

theorem top_key (ai : i ∈ A) (hc : j ∈ canopy G (insert t V) y) (e : i ∈ G j) :
    s.Y i :=
  an_self ⟨in_scope.mpr ⟨j,hc,mem_insert_of_mem e⟩,(ne_of_mem_of_not_mem (s.av ai) s.nt).symm,
    Or.inl ai⟩

theorem top_t (ai : i ∈ A) (hc : j ∈ canopy G V t) (e : i ∈ G j) : s.T i :=
  an_self ⟨Or.inl ai,Or.inl (in_scope.mpr ⟨j,hc,mem_insert_of_mem e⟩)⟩

theorem top_keep (iv : i ∈ V) (hc : Top G V t y j) (e : i ∈ G j) : i ∈ s.keep := by
  apply s.keep_iff.mpr
  refine ⟨iv,?_⟩
  rcases s.casesV iv with a|b <;> rcases hc with f|g
  · exact Or.inr (Or.inr (Or.inl ⟨a,s.top_t a f e⟩))
  · exact Or.inl (s.top_key a g e)
  · exact Or.inr (Or.inr (Or.inr ⟨b,s.flip.top_t b f e⟩))
  exact Or.inr (Or.inl (s.flip.top_key b g e))

theorem ctx_keep_A (ai : i ∈ A) (hj : j ∈ s.keep) (nj : j ∉ s.X)
    (r : Reach G i j) (si : i ∈ scope G (band G V j)) : i ∈ s.keep := by
  by_contra n
  obtain ⟨ya,yb,ta⟩ := s.notkeep ai n
  rcases (s.keep_iff.mp hj).2 with u|u|u|⟨b,tb⟩
  · exact ya (an_up r u)
  · exact yb (an_up r u)
  · exact ta (an_up r u.2)
  have z : Zone G V t y j := by
    by_contra nz
    exact nj (mem_union_right _ (s.flip.act_iff.mpr ⟨b,tb,nz⟩))
  exact ta (s.mix_scoped z (seed_mem_ancestors _ _ (s.flip.av b)) ai si b (scope_band_self _ _ _))

theorem ctx_keep (iv : i ∈ V) (hj : j ∈ s.keep) (nj : j ∉ s.X)
    (r : Reach G i j) (si : i ∈ scope G (band G V j)) : i ∈ s.keep := by
  rcases s.casesV iv with a|b
  · exact s.ctx_keep_A a hj nj r si
  rw [← s.flip_keep]
  exact s.flip.ctx_keep_A b (by rwa [s.flip_keep]) (by rwa [s.flip_X]) r si

omit s in
def ToContext (s : Plan G V t y A B) (i : Fin n) :=
  ∃ v ∈ s.keep, v ∉ s.X ∧ Reach G i v ∧ i ∈ band G V v

theorem ctx_anc (h : s.ToContext i) : i ∈ ancestors G V := by
  obtain ⟨v,k,_,r,_⟩ := h
  exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨v,s.keep_sub k,r⟩

theorem ctx_up (h : s.ToContext j) (e : i ∈ G j) :
    i ∈ s.keep ∨ (i ∉ V ∧ s.ToContext i) := by
  have ca := s.ctx_anc h
  obtain ⟨v,k,n,r,b⟩ := h
  by_cases iv : i ∈ V
  · exact Or.inl (s.ctx_keep iv k n (r.head e) (in_scope.mpr ⟨j,b,mem_insert_of_mem e⟩))
  exact Or.inr ⟨iv,v,k,n,r.head e,in_band.mpr ((clan_edge ca e iv).mpr (in_band.mp b))⟩

theorem ctx_start (h : i ∈ s.keep) (nx : i ∉ s.X) : s.ToContext i :=
  ⟨i,h,nx,.refl,in_band.mpr clan_self⟩

theorem classify (sub : J.Sub (bar G s.X)) (hi : i ∈ ancestors J ({t,y} ∪ s.keep)) :
    i ∈ s.keep ∨ Top G V t y i ∨ (i ∉ V ∧ s.ToContext i) := by
  apply back_prop J _ (fun i => i ∈ s.keep ∨ Top G V t y i ∨ (i ∉ V ∧ s.ToContext i)) _ _ i hi
  · intro k h
    rcases mem_union.mp h with h|h
    · right; left; rcases mem_insert.mp h with rfl|e
      · exact Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))
      obtain rfl := mem_singleton.mp e
      exact Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))
    exact Or.inl h
  intro c hc k e
  have g := sub_bar _ _ _ (sub _ e)
  rcases hc with h|h|h
  · exact (s.ctx_up (s.ctx_start h (bar_avoid (sub _ e))) g).imp_right Or.inr
  · by_cases kv : k ∈ V
    · exact Or.inl (s.top_keep kv h g)
    exact Or.inr (Or.inl (head_top h g kv))
  exact (s.ctx_up h.2 g).imp_right Or.inr

theorem closed (iv : i ∈ V) (hi : i ∈ ancestors (bar G s.X) ({t,y} ∪ s.keep)) :
    i ∈ s.keep := by
  rcases s.classify (J := bar G s.X) (fun _ => Subset.rfl) hi with k|h|h
  · exact k
  · exact (s.top_out h iv).elim
  exact (h.1 iv).elim

theorem kx : Disjoint s.K s.X := by
  apply disjoint_left.mpr
  intro i k x
  rcases mem_union.mp k with k|k <;> rcases mem_union.mp x with x|x
  · exact s.yt (s.key_iff.mp k).2 (s.act_iff.mp x).2.1
  · exact disjoint_left.mp s.ab (s.key_sub k) (s.flip.act_sub x)
  · exact disjoint_left.mp s.ab (s.act_sub x) (s.flip.key_sub k)
  exact s.flip.yt (s.flip.key_iff.mp k).2 (s.flip.act_iff.mp x).2.1

theorem W1 :
    DSep (under G s.X) s.X {t,y} (V \ s.X) := by
  apply DSep.symm
  apply sep_coloring (fun i => Zone G V t y i ∧ i ∉ V)
  · intro k h; rcases mem_insert.mp h with rfl|e
    · exact ⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),s.nt⟩
    obtain rfl := mem_singleton.mp e
    exact ⟨Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))),s.ny⟩
  · exact fun i hi h => s.no_X hi h.1
  intro c hc i hi ni j hj nj
  have cg : c ∈ ancestors G ({t,y} ∪ V) := by
    refine anc_sub (sub_under _ _) ?_ hc
    exact union_subset (union_subset subset_union_left ((s.X_sub.trans s.keep_sub).trans subset_union_right))
      (sdiff_subset.trans subset_union_right)
  have aux (k) (hk : k ∈ insert c (under G s.X c)) (nk : k ∉ V \ s.X) :
      (Zone G V t y k ∧ k ∉ V) ↔ Zone G V t y c := by
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,fun v => nk (mem_sdiff.mpr ⟨v,fun x => s.no_X x z⟩)⟩⟩
    obtain ⟨e,nx⟩ := mem_sdiff.mp e
    have nv : k ∉ V := fun v => nk (mem_sdiff.mpr ⟨v,nx⟩)
    rw [and_iff_left nv]
    exact zone_edge cg e nv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

end Plan

end
end Nets26

/- Color the relevant families in the moral graphs for the innermost
split. Within an active band touching a retained context, an outcome
ancestor on the band's side cannot also lead to an input of the other
outcome side or the same treatment side. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

omit s in
def ShadeY (s : Plan G V t y A B) (i : Fin n) :=
  s.Y i ∧ Disjoint (scope G (band G V i)) B

omit s in
def Light (s : Plan G V t y A B) (i : Fin n) :=
  i ∈ canopy G (insert t V) y ∨ (i ∈ ancestors G V ∧ (s.ShadeY i ∨ s.flip.ShadeY i))

theorem pure_y (yc : i ∈ canopy G (insert t V) y) (ac : i ∈ ancestors G V) :
    s.ShadeY i ∨ s.flip.ShadeY i := by
  obtain ⟨R,b,h,_,o,e⟩ := s.data
  have p : Disjoint (scope G (band G V i)) B ∨ Disjoint (scope G (band G V i)) A := by
    have d := band_pure s.ac b h e ac yc
    rcases o with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact d
    exact d.symm
  have n := hidden_top s.facts.2.2.2 yc
  have ne : t ≠ i := ne_of_mem_of_not_mem (mem_insert_self _ _) n
  have nv : i ∉ V := fun v => n (mem_insert_of_mem v)
  rcases p with d|d
  · exact Or.inl ⟨an_self ⟨self_scope yc,ne,Or.inr ⟨nv,_,ac,in_band.mpr clan_self,d⟩⟩,d⟩
  exact Or.inr ⟨an_self ⟨self_scope yc,ne,Or.inr ⟨nv,_,ac,in_band.mpr clan_self,d⟩⟩,d⟩

theorem light_iff (ac : i ∈ ancestors G V) : s.Light i ↔ s.ShadeY i ∨ s.flip.ShadeY i :=
  ⟨fun h => h.elim (fun f => s.pure_y f ac) And.right,fun u => Or.inr ⟨ac,u⟩⟩

theorem dark (tc : i ∈ canopy G V t) : ¬ s.Light i := by
  rintro (yc|⟨ac,h|h⟩)
  · exact s.no_both tc yc
  · exact s.yt h.1 (an_self ⟨Or.inr ⟨hidden_top s.nt tc,_,ac,in_band.mpr clan_self,h.2⟩,
      Or.inl (self_scope tc)⟩)
  exact s.flip.yt h.1 (an_self ⟨Or.inr ⟨hidden_top s.nt tc,_,ac,in_band.mpr clan_self,h.2⟩,
      Or.inl (self_scope tc)⟩)

theorem shade_down (cj : s.ToContext j) (e : Reach G i j)
    (p : s.Y i) (d : Disjoint (scope G (band G V j)) B) : s.Y j := by
  obtain ⟨v,hv,_,r,b⟩ := cj
  rw [band_of_mem b] at d
  have a := (s.casesV (s.keep_sub hv)).resolve_right
    (disjoint_left.mp d (scope_band_self _ _ _))
  rcases s.keep_A a hv with q|q|q
  · exact an_up r q
  · exact (s.yy p (an_up (e.trans r) q)).elim
  exact (s.yt p (an_up (e.trans r) q)).elim

theorem ctx_flip (h : s.ToContext j) : s.flip.ToContext j := by
  unfold ToContext
  rw [s.flip_keep,s.flip_X]; exact h

theorem shade_edge (cj : s.ToContext j) (e : i ∈ G j) (ni : i ∉ V) :
    s.ShadeY i ↔ s.ShadeY j := by
  have bi : i ∈ band G V j := in_band.mpr ((clan_edge (s.ctx_anc cj) e ni).mpr clan_self)
  unfold ShadeY
  rw [band_of_mem bi]
  exact ⟨fun h => ⟨s.shade_down cj (.single e) h.1 h.2,h.2⟩,
    fun h => ⟨an_up (.single e) h.1,h.2⟩⟩

theorem light_edge (cj : s.ToContext j) (e : i ∈ G j) (ni : i ∉ V) :
    s.Light i ↔ s.Light j := by
  have aj := s.ctx_anc cj
  rw [s.light_iff (ancestors_parent_closed _ _ aj e),s.light_iff aj,
    s.shade_edge cj e ni,s.flip.shade_edge (s.ctx_flip cj) e ni]

theorem shade_adj (z : Zone G V t y j) (cj : s.ToContext j)
    (ai : i ∈ A) (e : i ∈ insert j (G j)) :
    s.ShadeY j ↔ s.Y i := by
  have r : Reach G i j := (mem_insert.mp e).elim (fun h => h ▸ Relation.ReflTransGen.refl)
    (fun e => .single e)
  have sh : i ∈ scope G (band G V j) := in_scope.mpr ⟨j,in_band.mpr clan_self,e⟩
  refine ⟨fun h => an_up r h.1,fun p => ?_⟩
  have d : Disjoint (scope G (band G V j)) B :=
    disjoint_left.mpr fun _ b hb => s.yt p (s.mix_scoped z (s.ctx_anc cj) ai sh hb b)
  exact ⟨s.shade_down cj r p d,d⟩

theorem light_adj (z : Zone G V t y j) (cj : s.ToContext j)
    (iv : i ∈ V) (e : i ∈ insert j (G j)) : s.Light j ↔ i ∈ s.K := by
  have sh : i ∈ scope G (band G V j) := in_scope.mpr ⟨j,in_band.mpr clan_self,e⟩
  rw [s.light_iff (s.ctx_anc cj)]
  rcases s.casesV iv with a|b
  · have n : ¬ s.flip.ShadeY j := fun h => disjoint_left.mp h.2 sh a
    rw [or_iff_left n,s.shade_adj z cj a e,s.kA a]
  have n : ¬ s.ShadeY j := fun h => disjoint_left.mp h.2 sh b
  rw [or_iff_right n,s.flip.shade_adj z (s.ctx_flip cj) b e,← s.flip_K,s.flip.kA b]

theorem top_col (top : Top G V t y j) (e : i ∈ G j) (ni : i ∉ V) (ne : i ≠ t) :
    s.Light i ↔ s.Light j := by
  rcases top with tc|yc
  · exact iff_of_false (s.dark (ancestors_parent_closed _ _ tc (mem_sdiff.mpr ⟨e,ni⟩))) (s.dark tc)
  exact iff_of_true (Or.inl (ancestors_parent_closed _ _ yc (mem_sdiff.mpr ⟨e,by simp [ni,ne]⟩)))
    (Or.inl yc)

theorem top_adj (top : Top G V t y j) (e : i ∈ G j) (iv : i ∈ V) :
    s.Light j ↔ i ∈ s.K := by
  rcases s.casesV iv with a|b
  · rw [s.kA a]
    rcases top with tc|yc
    · exact iff_of_false (s.dark tc) (fun l => s.yt l (s.top_t a tc e))
    exact iff_of_true (Or.inl yc) (s.top_key a yc e)
  rw [← s.flip_K,s.flip.kA b]
  rcases top with tc|yc
  · exact iff_of_false (s.dark tc) (fun l => s.flip.yt l (s.flip.top_t b tc e))
  exact iff_of_true (Or.inl yc) (s.flip.top_key b yc e)

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem split_sep {Z D L : Finset (Fin n)} (b : Prop) (sub : J.Sub (bar G s.X))
    (inc : L ∪ D ∪ Z ⊆ {t,y} ∪ s.keep)
    (start : ∀ i ∈ L, Zone G V t y i ∧ i ∉ V ∧ (s.Light i ↔ b))
    (stop : ∀ i ∈ D, ¬ (i ∉ V ∧ (s.Light i ↔ b)))
    (masked : ∀ i ∈ s.keep, (i ∈ s.K ↔ b) → i ∈ Z)
    (cut : ∀ c ∈ ancestors J (L ∪ D ∪ Z), t ∈ J c → t ∉ Z → ¬ s.Light c) :
    DSep J L D Z := by
  let P (i) := i ∉ V ∧ (s.Light i ↔ b)
  apply sep_coloring (fun i => Zone G V t y i ∧ P i) start (fun i hi h => stop _ hi h.2)
  intro c hc i hi ni j hj nj
  have sub' : J.Sub G := fun i => (sub i).trans (sub_bar _ _ _)
  have ac : c ∈ ancestors J ({t,y} ∪ s.keep) := anc_sub (fun _ => Subset.rfl) inc hc
  have cg := anc_sub sub' (union_subset_union Subset.rfl s.keep_sub) ac
  have member (k) (hk : k ∈ insert c (J c)) (kv : k ∈ V) : k ∈ s.keep := by
    apply s.closed kv
    apply anc_sub sub Subset.rfl
    rcases mem_insert.mp hk with rfl|e
    · exact ac
    exact ancestors_parent_closed _ _ ac e
  have tag (z : Zone G V t y c) : Top G V t y c ∨ s.ToContext c := by
    rcases s.classify sub ac with k|h|h
    · exact Or.inr (s.ctx_start k (fun x => s.no_X x z))
    · exact Or.inl h
    exact Or.inr h.2
  have aux (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      (Zone G V t y k ∧ P k) ↔ (Zone G V t y c ∧ (s.Light c ↔ b)) := by
    by_cases kv : k ∈ V
    · apply iff_of_false (fun u => u.2.1 kv)
      rintro ⟨zc,l⟩
      apply nk
      apply masked k (member _ hk kv)
      refine Iff.trans ?_ l
      symm
      have e : k ∈ insert c (G c) :=
        mem_insert.mpr ((mem_insert.mp hk).imp_right fun g => sub' _ g)
      rcases tag zc with top|a
      · exact s.top_adj top ((mem_insert.mp e).resolve_left (fun h => s.top_out top (h ▸ kv))) kv
      exact s.light_adj zc a kv e
    unfold P
    rw [and_iff_right kv]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    have g := sub' _ e
    rw [zone_edge cg g kv]
    apply and_congr_right
    intro z
    suffices l : s.Light k ↔ s.Light c by rw [l]
    by_cases kt : k = t
    · subst k
      exact iff_of_false (s.dark (seed_mem_ancestors _ _ (mem_singleton_self _))) (cut c hc e nk)
    rcases tag z with top|a
    · exact s.top_col top g kv kt
    exact s.light_edge a g kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem Wt :
    DSep (bar G s.X) {t} s.K (s.keep \ s.K) := by
  apply s.split_sep False (fun _ => Subset.rfl)
  · exact union_subset (union_subset (singleton_subset_iff.mpr (mem_union_left _ (by simp)))
      (s.K_sub.trans subset_union_right)) (sdiff_subset.trans subset_union_right)
  · intro i hi; obtain rfl := mem_singleton.mp hi
    have p : i ∈ canopy G V i := seed_mem_ancestors _ _ (mem_singleton_self _)
    exact ⟨Or.inl (Or.inl p),s.nt,iff_false_intro (s.dark p)⟩
  · exact fun _ k h => h.1 (s.keep_sub (s.K_sub k))
  · exact fun _ k l => mem_sdiff.mpr ⟨k,fun h => l.mp h⟩
  intro c hc e _ l
  have g := sub_bar _ _ _ e
  obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  have q := reach_mono (sub_bar _ _) p
  have av : c ∈ ancestors G V := by
    rcases mem_union.mp hv with u|k
    · rcases mem_union.mp u with z|k
      · have et := mem_singleton.mp z
        obtain ⟨r,rk⟩ := s.ac
        subst v
        exact ((rk _ _ g).not_ge (reach_rank rk q)).elim
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,s.keep_sub (s.K_sub k),q⟩
    exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨_,s.keep_sub (mem_sdiff.mp k).1,q⟩
  rcases (s.light_iff av).mp l with h|h
  · exact s.pre (an_up (.single g) h.1)
  exact s.flip.pre (an_up (.single g) h.1)

theorem Wy :
    DSep (bar G (insert t s.X)) {y} (s.keep \ s.K) (insert t s.K) := by
  have sb : (bar G (insert t s.X)).Sub (bar G s.X) := by
    intro i; by_cases it : i = t
    · simp [bar,it]
    simp [bar,it]
  apply s.split_sep True sb
  · exact union_subset (union_subset (singleton_subset_iff.mpr (mem_union_left _ (by simp)))
      (sdiff_subset.trans subset_union_right)) (insert_subset (mem_union_left _ (by simp))
        (s.K_sub.trans subset_union_right))
  · intro i hi; obtain rfl := mem_singleton.mp hi
    have p : i ∈ canopy G (insert t V) i := seed_mem_ancestors _ _ (mem_singleton_self _)
    exact ⟨Or.inl (Or.inr p),s.ny,iff_true_intro (Or.inl p)⟩
  · exact fun _ k h => h.1 (s.keep_sub (mem_sdiff.mp k).1)
  · exact fun _ _ l => mem_insert_of_mem (l.mpr trivial)
  exact fun _ _ _ n => (n (mem_insert_self _ _)).elim

theorem Wty :
    DSep (under (bar G s.X) {t}) {t} {y} s.keep := by
  apply s.split_sep False (sub_under _ _)
  · exact union_subset (union_subset (singleton_subset_iff.mpr (mem_union_left _ (by simp)))
      (singleton_subset_iff.mpr (mem_union_left _ (by simp)))) subset_union_right
  · intro i hi; obtain rfl := mem_singleton.mp hi
    have p : i ∈ canopy G V i := seed_mem_ancestors _ _ (mem_singleton_self _)
    exact ⟨Or.inl (Or.inl p),s.nt,iff_false_intro (s.dark p)⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => h.2.mp (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)))
  · exact fun _ h _ => h
  exact fun _ _ e => ((mem_sdiff.mp e).2 (mem_singleton_self _)).elim

end Plan

end
end Nets26

/- Disjoint ancestry gives the two unconditional separations and
the final context deletions. The actions from the first split remain
in the regrouped formula and have their own deletion proof. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem color_sep {X Y Z : Finset (Fin n)} (P Q : Fin n → Prop)
    (cp : ∀ i, P i → ∀ j ∈ G i, P j) (cq : ∀ i, Q i → ∀ j ∈ G i, Q j)
    (d : ∀ i, P i → Q i → False) (px : ∀ i ∈ X, P i) (qy : ∀ i ∈ Y, Q i)
    (z : ∀ i ∈ Z, P i ∨ Q i) : DSep G X Y Z := by
  apply sep_coloring P px (fun i h p => d i p (qy _ h))
  intro c hc i hi _ j hj _
  have f : P c ∨ Q c := by
    apply back_prop _ _ (fun i => P i ∨ Q i) _ _ c hc
    · intro k h
      rcases mem_union.mp h with x|x
      · exact (mem_union.mp x).imp (px _) (qy _)
      exact z k x
    exact fun i h j e => h.imp (fun p => cp _ p _ e) (fun q => cq _ q _ e)
  have aux (k) (h : k ∈ insert c (G c)) : P k ↔ P c := by
    rcases mem_insert.mp h with rfl|e
    · rfl
    exact ⟨fun p => f.resolve_right (fun q => d _ p (cq _ q _ e)),fun p => cp _ p _ e⟩
  exact (aux _ hi).trans (aux _ hj).symm

def roles4 (t y : Fin n) (A B C D : Finset (Fin n)) : Fin 6 → Finset (Fin n) :=
  ![{t},{y},A,B,C,D]

theorem isoC (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    isolateRole (roles4 t y A B C D) 2 a =
      ![{t},{y},A,B,C \ {a},D,{a}] := by
  funext i
  rcases (show ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem isoD (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    isolateRole (roles4 t y A B C D) 3 a =
      ![{t},{y},A,B,C,D \ {a},{a}] := by
  funext i
  rcases (show ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem remC (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    remove (roles4 t y A B C D) 2 a = roles4 t y A B (C \ {a}) D := by
  funext i
  rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem remD (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    remove (roles4 t y A B C D) 3 a = roles4 t y A B C (D \ {a}) := by
  funext i
  rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem ind (d : ∀ i ∈ H, i ∈ A ∧ i ∈ s.keep ∧ i ∉ s.key) :
    DSep G s.key H ∅ := by
  apply color_sep s.Y (fun i => s.flip.Y i ∨ s.T i)
  · exact fun _ h _ e => an_up (.single e) h
  · exact fun _ h _ e => h.imp (an_up (.single e)) (an_up (.single e))
  · exact fun _ p h => h.elim (s.yy p) (s.yt p)
  · exact fun _ h => (s.key_iff.mp h).2
  · intro i hi
    obtain ⟨ia,k,n⟩ := d _ hi
    exact (s.keep_A ia k).resolve_left (fun p => n (s.key_iff.mpr ⟨ia,p⟩))
  simp

variable {C D : Finset (Fin n)}

theorem last_terms (ak : a ∈ s.key) (ck : C ⊆ s.key) (dk : D ⊆ s.flip.key) :
    (t ∉ ancestors G C ∧ DSep (bar G {t}) {a} {t} C) ∧
      DSep (bar G {t}) {a} D (C ∪ {t}) := by
  have p : s.Y a := (s.key_iff.mp ak).2
  have pc (i) (ic : i ∈ C) : s.Y i := (s.key_iff.mp (ck ic)).2
  have q (i) (h : i ∈ D) : s.flip.Y i := (s.flip.key_iff.mp (dk h)).2
  let Q (i) := i = t ∨ s.flip.Y i
  have cp (i) (h : s.Y i) (j) (e : j ∈ bar G {t} i) := an_up (.single (sub_bar _ _ _ e)) h
  have cq (i) (h : Q i) (j) (e : j ∈ bar G {t} i) : Q j :=
    Or.inr (an_up (.single (sub_bar _ _ _ e))
      (h.resolve_left fun a => bar_avoid e (mem_singleton.mpr a)))
  have ds (i) (h : s.Y i) (l : Q i) : False :=
    l.elim (fun e => s.pre (e ▸ h)) (s.yy h)
  refine ⟨⟨?_,color_sep s.Y Q cp cq ds (by simpa) (by simp [Q]) (fun i h => Or.inl (pc i h))⟩,
    color_sep s.Y Q cp cq ds (by simpa) (fun i h => Or.inr (q i h)) ?_⟩
  · intro h
    obtain ⟨i,m,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact s.pre (an_up r (pc _ m))
  intro i h
  exact (mem_union.mp h).imp (pc _) (fun e => Or.inl (mem_singleton.mp e))

theorem last (ck : C ⊆ s.key) (dk : D ⊆ s.flip.key) :
    GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G (roles4 t y ∅ ∅ C D) := by
  induction C using Finset.induction_on with
  | @insert a C ha ih =>
    obtain ⟨ak,k⟩ := insert_subset_iff.mp ck
    apply GraphCond.PrunedBy.step _ 2 a (show a ∈ insert a C from mem_insert_self _ _)
    · rw [isoC]
      right
      refine ⟨∅,empty_subset _,?_⟩
      obtain ⟨⟨nt,dt⟩,dd⟩ := s.last_terms ak k dk
      have e : insert a C \ {a} = C := by rw [← erase_eq,erase_insert ha]
      simp [isolateSet,Crit.HoldsSets,Mut.graphSets,roleUnion,e,nt,SetTools.sepEmpty]
      exact ⟨Or.inl dt,by simpa using dd⟩
    rw [remC,← erase_eq,erase_insert ha]
    exact ih k
  | empty =>
    induction D using Finset.induction_on with
    | empty =>
      apply GraphCond.PrunedBy.base
      simp [Crit.sets,C_1_1_1,Crit.HoldsSets,roles4]
    | @insert a D ha ih =>
      obtain ⟨ak,k⟩ := insert_subset_iff.mp dk
      apply GraphCond.PrunedBy.step _ 3 a (show a ∈ insert a D from mem_insert_self _ _)
      · rw [isoD]
        right
        refine ⟨∅,empty_subset _,?_⟩
        obtain ⟨⟨nt,dt⟩,dd⟩ := s.flip.last_terms ak k (empty_subset _)
        have e : insert a D \ {a} = D := by rw [← erase_eq,erase_insert ha]
        simp [isolateSet,Crit.HoldsSets,Mut.graphSets,roleUnion,e,nt,SetTools.sepEmpty]
        exact Or.inl dt
      rw [remD,← erase_eq,erase_insert ha]
      exact ih k

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem anc_key_keep (iv : i ∈ V) (hi : i ∈ ancestors G s.K) : i ∈ s.keep := by
  obtain ⟨a,ha,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  refine s.keep_iff.mpr ⟨iv,?_⟩
  rcases mem_union.mp ha with h|h
  · exact Or.inl (an_up r (s.key_iff.mp h).2)
  exact Or.inr (Or.inl (an_up r (s.flip.key_iff.mp h).2))

theorem anc_key_ctx (z : Zone G V t y i) (hi : i ∈ ancestors G s.K) :
    s.ToContext i := by
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  obtain ⟨v,hv,r,q⟩ : ∃ v ∈ V, Reach (under G V) i v ∧ Reach G v a := by
    rcases first_hit (V := V) p with h|h
    · exact ⟨_,s.keep_sub (s.K_sub ha),h,.refl⟩
    exact h
  have bv := band_path r (seed_mem_ancestors G V hv)
  have nv : v ∉ s.X := by
    intro h
    apply s.no_X h
    rcases z with top|⟨u,t',au,b⟩
    · exact Or.inr ⟨_,top,(mem_ancestors_iff_reaches _ _ _).mpr
        ⟨_,hv,reach_mono (sub_under _ _) r⟩,bv⟩
    exact Or.inr ⟨u,t',au,by rwa [band_of_mem b] at bv⟩
  exact ⟨v,s.anc_key_keep hv ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,ha,q⟩),nv,
    reach_mono (sub_under _ _) r,by rw [band_of_mem bv]; exact in_band.mpr clan_self⟩

theorem key_parent (yc : j ∈ canopy G (insert t V) y) (e : i ∈ G j) (iv : i ∈ V) :
    i ∈ s.K := by
  rcases s.casesV iv with a|b
  · exact (s.kA a).mpr (s.top_key a yc e)
  rw [← s.flip_K]
  exact (s.flip.kA b).mpr (s.flip.top_key b yc e)

theorem action_sep (ai : a ∈ s.X) (hu : U ⊆ s.X)
    (cut : U ⊆ H) (ea : a ∈ H ∨ a ∈ ancestors G s.K) :
    DSep (bar G (insert t H)) {y} {a} (insert t (U ∪ s.K)) := by
  let J := bar G (insert t H)
  let Z := insert t (U ∪ s.K)
  let P (i : Fin n) := Zone G V t y i ∧ i ∉ V ∧ s.Light i
  have root (i) (hi : i ∈ insert t H) : J i = ∅ := by simp [J,bar,hi]
  have sub : J.Sub G := sub_bar _ _
  apply sep_coloring P
  · intro i hi; obtain rfl := mem_singleton.mp hi
    have h : i ∈ canopy G (insert t V) i := seed_mem_ancestors _ _ (mem_singleton_self _)
    exact ⟨Or.inl (Or.inr h),s.ny,Or.inl h⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact fun h => s.no_X ai h.1
  intro c hc i hi ni j hj nj
  by_cases r : c ∈ insert t H
  · change i ∈ insert c (J c) at hi
    change j ∈ insert c (J c) at hj
    simp [root c r] at hi hj
    rw [hi,hj]
  have ac : c ∈ canopy G (insert t V) y ∨ c ∈ ancestors G s.K := by
    have h : c ∈ insert t H ∨ c ∈ canopy G (insert t V) y ∨ c ∈ ancestors G s.K := by
      apply back_prop J _ (fun i => i ∈ insert t H ∨ i ∈ canopy G (insert t V) y ∨
        i ∈ ancestors G s.K) _ _ c hc
      · intro k hk
        rcases mem_union.mp hk with m|m
        · rcases mem_union.mp m with h|h
          · obtain rfl := mem_singleton.mp h
            exact Or.inr (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _)))
          obtain rfl := mem_singleton.mp h
          exact ea.imp mem_insert_of_mem Or.inr
        rcases mem_insert.mp m with rfl|m
        · exact Or.inl (mem_insert_self _ _)
        rcases mem_union.mp m with u|k
        · exact Or.inl (mem_insert_of_mem (cut u))
        exact Or.inr (Or.inr (seed_mem_ancestors _ _ k))
      intro d hd k e
      have g := sub _ e
      rcases hd with h|h|h
      · rw [root d h] at e; exact (notMem_empty _ e).elim
      · by_cases kv : k ∈ insert t V
        · rcases mem_insert.mp kv with rfl|kv
          · exact Or.inl (mem_insert_self _ _)
          exact Or.inr (Or.inr (seed_mem_ancestors _ _ (s.key_parent h g kv)))
        exact Or.inr (Or.inl (ancestors_parent_closed _ _ h (mem_sdiff.mpr ⟨g,kv⟩)))
      exact Or.inr (Or.inr (ancestors_parent_closed _ _ h g))
    exact h.resolve_left r
  have cg : c ∈ ancestors G ({t,y} ∪ V) := by
    rcases ac with h|h
    · exact anc_sub (sub_under _ _) (singleton_subset_iff.mpr (mem_union_left _ (by simp))) h
    exact ancestors_mono26 ((s.K_sub.trans s.keep_sub).trans subset_union_right) h
  have aux (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      P k ↔ (Zone G V t y c ∧ s.Light c) := by
    have e := mem_insert.mpr ((mem_insert.mp hk).imp_right (fun g => sub _ g))
    by_cases kv : k ∈ V
    · apply iff_of_false (fun h => h.2.1 kv)
      rintro ⟨z,l⟩
      apply nk; apply mem_insert_of_mem; apply mem_union_right
      rcases ac with h|h
      · exact s.key_parent h ((mem_insert.mp e).resolve_left
          (fun q => s.top_out (Or.inr h) (q ▸ kv))) kv
      exact (s.light_adj z (s.anc_key_ctx z h) kv e).mp l
    simp only [P,kv,not_false_eq_true,true_and]
    rcases mem_insert.mp e with rfl|g
    · rfl
    rw [zone_edge cg g kv]
    apply and_congr_right
    intro z
    rcases ac with h|h
    · exact s.top_col (Or.inr h) g kv (fun e => nk (mem_insert.mpr (Or.inl e)))
    exact s.light_edge (s.anc_key_ctx z h) g kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

theorem action_drop (ai : a ∈ s.X) (hu : U ⊆ s.X) :
    DSep (bar G (insert t U)) {y} {a} (insert t (U ∪ s.K)) ∨
    ((a ∉ ancestors G s.key ∧ a ∉ ancestors G s.flip.key) ∧
     DSep (bar G (insert t (insert a U))) {y} {a} (insert t (U ∪ s.K))) := by
  by_cases k : a ∈ ancestors G s.K
  · exact Or.inl (s.action_sep ai hu Subset.rfl (Or.inr k))
  exact Or.inr ⟨⟨fun h => k (ancestors_mono26 subset_union_left h),
    fun h => k (ancestors_mono26 subset_union_right h)⟩,
    s.action_sep ai hu (subset_insert _ _) (Or.inl (mem_insert_self _ _))⟩

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem isoA (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    isolateRole (roles4 t y A B C D) 0 a =
      ![{t},{y},A \ {a},B,C,D,{a}] := by
  funext i
  rcases (show ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem isoB (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    isolateRole (roles4 t y A B C D) 1 a =
      ![{t},{y},A,B \ {a},C,D,{a}] := by
  funext i
  rcases (show ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem remA (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    remove (roles4 t y A B C D) 0 a = roles4 t y (A \ {a}) B C D := by
  funext i
  rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem remB (t y : Fin n) (A B C D : Finset (Fin n)) (a : Fin n) :
    remove (roles4 t y A B C D) 1 a = roles4 t y A (B \ {a}) C D := by
  funext i
  rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem last_full (u : U ⊆ s.act) (v : H ⊆ s.flip.act) :
    GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G (roles4 t y U H s.key s.flip.key) := by
  induction U using Finset.induction_on with
  | @insert a U na ih =>
    obtain ⟨xa,u⟩ := insert_subset_iff.mp u
    apply GraphCond.PrunedBy.step _ 0 a (show a ∈ insert a U from mem_insert_self _ _)
    · rw [isoA]
      have h := s.action_drop (mem_union_left _ xa) (union_subset_union u v)
      have e : insert a U \ {a} = U := by rw [← erase_eq,erase_insert na]
      simpa [D_1_1_1,GraphCond.or,Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,e,
        K,union_assoc,insert_comm] using h
    rw [remA,← erase_eq,erase_insert na]
    exact ih u
  | empty =>
    induction H using Finset.induction_on with
    | empty => exact s.last Subset.rfl Subset.rfl
    | @insert a H na ih =>
      obtain ⟨xa,v⟩ := insert_subset_iff.mp v
      apply GraphCond.PrunedBy.step _ 1 a (show a ∈ insert a H from mem_insert_self _ _)
      · rw [isoB]
        have h := s.action_drop (mem_union_right _ xa) (v.trans subset_union_right)
        have e : insert a H \ {a} = H := by rw [← erase_eq,erase_insert na]
        simpa [D_1_1_1,GraphCond.or,Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,e,
          K,union_assoc,insert_comm] using h
      rw [remB,← erase_eq,erase_insert na]
      exact ih v

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem via_mid {C D E L : Finset (Fin n)} (de : Disjoint C E) (dl : Disjoint D L)
    (bt : DSep (under (bar G (A ∪ B)) {t}) {t} {y} ((C ∪ D) ∪ ((A ∪ B) ∪ (E ∪ L))))
    (ct : DSep (bar G (A ∪ B)) {t} (C ∪ D) ((A ∪ B) ∪ (E ∪ L)))
    (cy : DSep (bar G (insert t (A ∪ B))) {y} ((A ∪ B) ∪ (E ∪ L)) (insert t (C ∪ D)))
    (ia : DSep G C (A ∪ E) ∅) (ib : DSep G D (B ∪ L) ∅)
    (last : GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G (roles4 t y A B C D)) :
    H_1 n G (roles4 t y A B (C ∪ E) (D ∪ L)) := by
  let Q := roles4 t y A B (C ∪ E) (D ∪ L)
  let U : Fin 8 → Finset (Fin n) := ![{t},{y},∅,∅,C ∪ E,D ∪ L,A,B]
  let Z : Fin 10 → Finset (Fin n) := ![{t},{y},∅,∅,C,D,A,B,E,L]
  have hi : isolateSet (isolateSet Q 0 A) 1 B = U := by
    funext i
    rcases (show ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | (change A \ A = ∅; exact sdiff_self) | (change B \ B = ∅; exact sdiff_self)
  have hz : isolateSet (isolateSet U 2 E) 3 L = Z := by
    funext i
    rcases (show ∀ i : Fin 10, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | rfl | (change (C ∪ E) \ E = C; exact union_sdiff_cancel_right de) |
      (change (D ∪ L) \ L = D; exact union_sdiff_cancel_right dl)
  have rg : regroup ![[0],[1],[2],[3],[4],[5],[6],[7]] U = U := by
    funext i
    rcases (show ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion]
  have rg' : regroup ![[0],[1],[2,6],[3,7],[4],[5]] Z = roles4 t y A B C D := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion,Z,roles4]
  have w : W_1_1_1.HoldsSets G Z := by
    simpa [W_1_1_1,Crit.HoldsSets,Mut.graphSets,roleUnion,Z,union_assoc] using
      And.intro bt (And.intro ct (And.intro cy (And.intro ia ib)))
  have u : H_1_1 n G U := by
    apply GraphCond.Pruned.base
    right
    refine ⟨E,show E ⊆ C ∪ E from subset_union_right,L,show L ⊆ D ∪ L from subset_union_right,?_⟩
    dsimp only
    change W_1_1_1.HoldsSets G (isolateSet (isolateSet U 2 E) 3 L) ∧
      GraphCond.PrunedBy C_1_1_1.sets D_1_1_1 n G
        (regroup ![[0],[1],[2,6],[3,7],[4],[5]] (isolateSet (isolateSet U 2 E) 3 L))
    rw [hz,rg']
    exact ⟨w,last⟩
  apply GraphCond.PrunedBy.base
  right
  refine ⟨A,show A ⊆ A from Subset.rfl,B,show B ⊆ B from Subset.rfl,?_⟩
  dsimp only
  change W_1_1.HoldsSets G (isolateSet (isolateSet Q 0 A) 1 B) ∧
    H_1_1 n G (regroup ![[0],[1],[2],[3],[4],[5],[6],[7]]
      (isolateSet (isolateSet Q 0 A) 1 B))
  rw [hi,rg]
  exact ⟨trivial,u⟩

namespace Plan
variable (s : Plan G V t y A B)
include s

omit s in
noncomputable def ctx (s : Plan G V t y A B) (U : Finset (Fin n)) :=
  (A ∩ U) \ s.act

omit s in
noncomputable def rest (s : Plan G V t y A B) := s.ctx s.keep \ s.key

theorem act_keep : s.act ⊆ s.keep := subset_union_left.trans s.X_sub

theorem ctx_iff : i ∈ s.ctx U ↔ i ∈ A ∧ i ∈ U ∧ i ∉ s.act := by
  simp only [ctx,mem_sdiff,mem_inter,and_assoc]

theorem ctx_x (h : i ∈ s.ctx U) : i ∉ s.X := by
  obtain ⟨a,_,na⟩ := s.ctx_iff.mp h
  exact fun x => disjoint_left.mp s.ab a (s.flip.act_sub ((mem_union.mp x).resolve_left na))

theorem ctx_all (u : U ⊆ V) :
    s.ctx U ∪ s.flip.ctx U = U \ s.X := by
  ext i
  rw [mem_union,s.ctx_iff,s.flip.ctx_iff,mem_sdiff,X,mem_union]
  have av : i ∈ s.act → i ∈ A := fun h => s.act_sub h
  have bv : i ∈ s.flip.act → i ∈ B := fun h => s.flip.act_sub h
  have ab : i ∈ A → i ∉ B := fun h => disjoint_left.mp s.ab h
  have v : i ∈ U → i ∈ A ∨ i ∈ B := fun h => s.casesV (u h)
  tauto

theorem key_ctx : s.key ⊆ s.ctx s.keep := by
  intro i h
  have k : i ∈ s.K := mem_union_left _ h
  exact s.ctx_iff.mpr ⟨s.key_sub h,s.K_sub k,fun e => disjoint_left.mp s.kx k (mem_union_left _ e)⟩

theorem ctx_last : s.ctx s.keep = s.key ∪ s.rest := by
  ext i
  have k : i ∈ s.key → i ∈ s.ctx s.keep := fun h => s.key_ctx h
  simp only [rest,mem_union,mem_sdiff]; tauto

theorem ind_last : DSep G s.key (s.act ∪ s.rest) ∅ := by
  apply s.ind
  intro i hi
  rcases mem_union.mp hi with h|h
  · exact ⟨s.act_sub h,s.act_keep h,fun k => (s.ctx_iff.mp (s.key_ctx k)).2.2 h⟩
  obtain ⟨u,n⟩ := mem_sdiff.mp h
  obtain ⟨a,k,_⟩ := s.ctx_iff.mp u
  exact ⟨a,k,n⟩

theorem parts_eq : s.X ∪ (s.rest ∪ s.flip.rest) = s.keep \ s.K := by
  ext i
  have av : i ∈ s.act → i ∈ A := fun h => s.act_sub h
  have bv : i ∈ s.flip.act → i ∈ B := fun h => s.flip.act_sub h
  have ak : i ∈ s.key → i ∈ A := fun h => s.key_sub h
  have bk : i ∈ s.flip.key → i ∈ B := fun h => s.flip.key_sub h
  have ab : i ∈ A → i ∉ B := fun h => disjoint_left.mp s.ab h
  have f : i ∈ s.keep → i ∈ A ∨ i ∈ B := fun h => s.casesV (s.keep_sub h)
  have g : i ∈ s.X → i ∈ s.keep ∧ i ∉ s.K := fun h => ⟨s.X_sub h,disjoint_right.mp s.kx h⟩
  rw [X,mem_union] at g
  simp only [K,mem_union] at g
  simp only [X,K,rest,s.flip_keep,ctx,mem_union,mem_sdiff,mem_inter]
  tauto

theorem middle :
    H_1 n G (roles4 t y s.act s.flip.act (s.ctx s.keep) (s.flip.ctx s.keep)) := by
  rw [s.ctx_last,← s.flip_keep,s.flip.ctx_last]
  have de : Disjoint s.key s.rest := disjoint_left.mpr (fun _ k r => (mem_sdiff.mp r).2 k)
  have dl : Disjoint s.flip.key s.flip.rest := disjoint_left.mpr (fun _ k r => (mem_sdiff.mp r).2 k)
  refine via_mid de dl ?_ ?_ ?_ s.ind_last s.flip.ind_last (s.last_full Subset.rfl Subset.rfl)
  · change DSep (under (bar G s.X) {t}) {t} {y} (s.K ∪ (s.X ∪ (s.rest ∪ s.flip.rest)))
    rw [s.parts_eq,union_sdiff_of_subset s.K_sub]
    exact s.Wty
  · change DSep (bar G s.X) {t} s.K (s.X ∪ (s.rest ∪ s.flip.rest))
    rw [s.parts_eq]
    exact s.Wt
  change DSep (bar G (insert t s.X)) {y} (s.X ∪ (s.rest ∪ s.flip.rest)) (insert t s.K)
  rw [s.parts_eq]
  exact s.Wy

end Plan

end
end Nets26

/- The intermediate deletions run in reverse topological order
among variables outside keep. A stage records the remaining variables.
The barrier lemma checks the moral families of a variable that has no
children in the relevant ancestral graph. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

theorem no_emit (ac : Acyclic J) (no : a ∉ ancestors J H)
    (hc : i ∈ ancestors J (insert a H)) : a ∉ J i := by
  intro e
  obtain ⟨v,hv,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
  rcases mem_insert.mp hv with rfl|h
  · obtain ⟨k,f⟩ := ac
    exact (f _ _ e).not_ge (reach_rank f r)
  exact no ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,h,r.head e⟩)

theorem barrier {X Z : Finset (Fin n)} (ac : Acyclic G) (sub : J.Sub G)
    (av : a ∈ V) (ax : a ∉ X) (iv : X ∪ Z ⊆ V) (na : a ∉ ancestors J (X ∪ Z))
    (shield : ∀ c ∈ ancestors J (insert a (X ∪ Z)), c ∈ band G V a →
      ∀ i ∈ insert c (J c), i ∈ V → i ≠ a → i ∈ Z) :
    DSep J {a} X Z := by
  apply sep_coloring (fun i => i ∈ band G V a ∧ (i = a ∨ i ∉ V))
  · intro i hi; obtain rfl := mem_singleton.mp hi
    exact ⟨in_band.mpr clan_self,Or.inl rfl⟩
  · intro i hi p
    exact p.2.elim (ne_of_mem_of_not_mem hi ax) (fun n => n (iv (mem_union_left _ hi)))
  rw [union_assoc,singleton_union]
  intro c hc i hi ni j hj nj
  have cg := anc_sub sub (insert_subset av iv) hc
  have aux (k) (hk : k ∈ insert c (J c)) (nk : k ∉ Z) :
      (k ∈ band G V a ∧ (k = a ∨ k ∉ V)) ↔ c ∈ band G V a := by
    by_cases kv : k ∈ V
    · by_cases ka : k = a
      · subst k
        have e := (mem_insert.mp hk).resolve_right (no_emit (sub_ac ac sub) na hc)
        rw [← e]; simp
      exact iff_of_false (by simp [ka,kv]) (fun b => nk (shield _ hc b k hk kv ka))
    rw [or_iff_right (ne_of_mem_of_not_mem av kv).symm,and_iff_left kv]
    rcases mem_insert.mp hk with rfl|e
    · rfl
    rw [in_band,in_band]; exact clan_edge cg (sub _ e) kv
  exact (aux _ hi ni).trans (aux _ hj nj).symm

namespace Plan
variable (s : Plan G V t y A B)
include s

omit s in
structure Stage (s : Plan G V t y A B) (U : Finset (Fin n)) : Prop where
  lower : s.keep ⊆ U
  upper : U ⊆ V
  order : ∀ i ∈ V, i ∉ U → ∀ j ∈ U, j ∉ s.keep → ¬ Reach G i j

theorem stage_flip (q : s.Stage U) : s.flip.Stage U := by
  exact ⟨by rw [s.flip_keep]; exact q.lower,q.upper,by rw [s.flip_keep]; exact q.order⟩

theorem stage_anc (q : s.Stage U) (iv : i ∈ V)
    (hi : i ∈ ancestors (bar G s.X) ({t,y} ∪ U)) : i ∈ U := by
  by_contra ni
  obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  have f (k : j ∈ {t,y} ∪ s.keep) := ni (q.lower (s.closed iv
    ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,k,p⟩)))
  rcases mem_union.mp hj with m|m
  · exact f (mem_union_left _ m)
  exact q.order _ iv ni _ m (fun h => f (mem_union_right _ h)) (reach_mono (sub_bar _ _) p)

theorem stage_own (q : s.Stage U) (ai : i ∈ A) (ni : i ∉ U)
    (aj : j ∈ A) (ju : j ∈ U) (r : Reach G i j) : False := by
  by_cases k : j ∈ s.keep
  · obtain ⟨ya,yb,ta⟩ := s.notkeep ai (fun h => ni (q.lower h))
    rcases s.keep_A aj k with h|h|h
    · exact ya (an_up r h)
    · exact yb (an_up r h)
    exact ta (an_up r h)
  exact q.order _ (s.av ai) ni _ ju k r

theorem drop_inactive (q : s.Stage U) (q' : s.Stage (insert a U))
    (av : a ∈ V) (na : a ∉ U) (nz : ¬ Zone G V t y a) :
    DSep (bar G s.X) {t,y} {a} U := by
  apply sep_coloring (fun i => Zone G V t y i ∧ i ∉ V)
  · intro k h; rcases mem_insert.mp h with rfl|e
    · exact ⟨Or.inl (Or.inl (seed_mem_ancestors _ _ (mem_singleton_self _))),s.nt⟩
    obtain rfl := mem_singleton.mp e
    exact ⟨Or.inl (Or.inr (seed_mem_ancestors _ _ (mem_singleton_self _))),s.ny⟩
  · intro i hi; obtain rfl := mem_singleton.mp hi; exact fun h => nz h.1
  rw [union_assoc,singleton_union a,union_insert]
  intro c hc i hi ni j hj nj
  have no : a ∉ ancestors (bar G s.X) ({t,y} ∪ U) := fun h => na (s.stage_anc q av h)
  have sink := no_emit (sub_ac s.ac (sub_bar _ _)) no hc
  rw [← union_insert] at hc
  have cg := anc_sub (sub_bar _ _) (union_subset_union Subset.rfl q'.upper) hc
  have aux (k) (hk : k ∈ insert c (bar G s.X c)) (nk : k ∉ U) :
      (Zone G V t y k ∧ k ∉ V) ↔ Zone G V t y c := by
    have f (z : Zone G V t y c) : k ∉ V := by
      intro kv
      have h : k ∈ ancestors (bar G s.X) ({t,y} ∪ insert a U) := by
        rcases mem_insert.mp hk with rfl|e
        · exact hc
        exact ancestors_parent_closed _ _ hc e
      have e := (mem_insert.mp (s.stage_anc q' kv h)).resolve_right nk
      subst k
      have ec := (mem_insert.mp hk).resolve_right sink
      exact nz (ec.symm ▸ z)
    rcases mem_insert.mp hk with rfl|e
    · exact ⟨And.left,fun z => ⟨z,f z⟩⟩
    have g := sub_bar _ _ _ e
    exact ⟨fun z => (zone_edge cg g z.2).mp z.1,fun z => ⟨(zone_edge cg g (f z)).mpr z,f z⟩⟩
  exact (aux _ hi ni).trans (aux _ hj nj).symm

end Plan

end
end Nets26

/- For a variable in an active band, split off the opposite actions
outside the ancestors of the remaining contexts on its own side. This
choice supplies the witness for somePart in the deletion rule. -/

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem zone_band (av : a ∈ V) (z : Zone G V t y a) (b : i ∈ band G V a) :
    Zone G V t y i := by
  rcases z with top|⟨h,ht,ah,bh⟩
  · exact (s.top_out top av).elim
  exact Or.inr ⟨_,ht,ah,by rwa [band_of_mem bh] at b⟩

theorem active_sep {D Z : Finset (Fin n)} (q : s.Stage U) (q' : s.Stage (insert a U))
    (aa : a ∈ A) (na : a ∉ U) (z : Zone G V t y a)
    (sub : J.Sub G) (dv : D ∪ Z ⊆ V) (da : a ∉ D)
    (late : ∀ i ∈ A, i ∉ U → i ∉ ancestors J (D ∪ Z))
    (ctx : s.ctx U ⊆ Z) (act : s.act ⊆ Z ∨ J.Sub (under G s.act)) :
    DSep J {a} D Z := by
  have av := s.av aa
  have ev := seed_mem_ancestors G V av
  have nk : a ∉ s.keep := fun h => na (q.lower h)
  have d : Disjoint (scope G (band G V a)) B :=
    disjoint_left.mpr fun _ b ib => (s.notkeep aa nk).2.2
      (s.mix_scoped z ev aa (scope_band_self _ _ _) ib b)
  apply barrier s.ac sub av da dv (late a aa na)
  intro c hc bc k hk kv ne
  have ka := (s.casesV kv).resolve_right (disjoint_left.mp d (in_scope.mpr
    ⟨_,bc,mem_insert.mpr ((mem_insert.mp hk).imp_right fun e => sub _ e)⟩))
  have ku : k ∈ U := by
    by_contra nu
    have ha : k ∈ ancestors J (insert a (D ∪ Z)) := by
      rcases mem_insert.mp hk with rfl|e
      · exact hc
      exact ancestors_parent_closed _ _ hc e
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ha
    rcases mem_insert.mp hv with rfl|v'
    · exact q'.order k kv (by simp [nu,ne]) _ (mem_insert_self _ _) nk (reach_mono sub p)
    exact late _ ka nu ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,v',p⟩)
  by_cases ak : k ∈ s.act
  · rcases act with h|h
    · exact h ak
    rcases mem_insert.mp hk with rfl|e
    · exact ((s.act_iff.mp ak).2.2 (s.zone_band av z bc)).elim
    exact ((mem_sdiff.mp (h _ e)).2 ak).elim
  exact ctx (s.ctx_iff.mpr ⟨ka,ku,ak⟩)

theorem ctx_side : s.ctx U ⊆ A := fun _ h => (s.ctx_iff.mp h).1
theorem ctx_sub : s.ctx U ⊆ U := fun _ h => (s.ctx_iff.mp h).2.1

theorem act_ctx (q : s.Stage U) : s.act ∪ s.ctx U = A ∩ U := by
  ext i
  rw [mem_union,s.ctx_iff,mem_inter]
  have : i ∈ s.act → i ∈ A ∧ i ∈ U := fun h => ⟨s.act_sub h,q.lower (s.act_keep h)⟩
  tauto

theorem ctx_cover (q : s.Stage U) :
    s.X ∪ (s.ctx U ∪ s.flip.ctx U) = U := by
  rw [s.ctx_all q.upper,union_sdiff_of_subset (s.X_sub.trans q.lower)]

omit s in
def Drop (G : Graph (Fin n)) (t y a : Fin n) (A B C D : Finset (Fin n)) :=
  DSep (bar G (A ∪ B)) {t,y} {a} ((A ∪ B) ∪ (C ∪ D)) ∨
  ∃ F ⊆ B, DSep (under G A) {a} A C ∧
    (¬ ∃ i ∈ F, i ∈ ancestors (bar G A) C) ∧
    DSep (bar G (A ∪ F)) {a} B (C ∪ A) ∧
    DSep (bar G (A ∪ B)) {a} D (C ∪ (A ∪ B))

theorem drop (q : s.Stage U) (q' : s.Stage (insert a U)) (aa : a ∈ A) (na : a ∉ U) :
    Drop G t y a s.act s.flip.act (s.ctx U) (s.flip.ctx U) := by
  have av := s.av aa
  have nk : a ∉ s.keep := fun h => na (q.lower h)
  by_cases z : Zone G V t y a
  case neg =>
    left
    change DSep (bar G s.X) {t,y} {a} (s.X ∪ (s.ctx U ∪ s.flip.ctx U))
    rw [s.ctx_cover q]
    exact s.drop_inactive q q' av na z
  let F := s.flip.act \ ancestors G (s.ctx U)
  have ab : a ∉ B := disjoint_left.mp s.ab aa
  have iv : s.act ∪ s.ctx U ⊆ V := by rw [s.act_ctx q]; exact inter_subset_left.trans s.av
  have own (i) (ai : i ∈ A) (ni : i ∉ U) : i ∉ ancestors G (s.act ∪ s.ctx U) := by
    rw [s.act_ctx q]
    intro h
    obtain ⟨j,hj,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    exact s.stage_own q ai ni (mem_inter.mp hj).1 (mem_inter.mp hj).2 p
  right
  refine ⟨F,sdiff_subset,?_,?_,?_,?_⟩
  · apply s.active_sep q q' aa na z (sub_under _ _) iv
      (fun h => nk (s.act_keep h)) _ Subset.rfl (Or.inr (fun _ => Subset.rfl))
    exact fun i ai ni h => own i ai ni (anc_sub (sub_under _ _) Subset.rfl h)
  · rintro ⟨i,hf,h⟩
    exact (mem_sdiff.mp hf).2 (anc_sub (sub_bar _ _) Subset.rfl h)
  · have sub : s.flip.act ∪ (s.ctx U ∪ s.act) ⊆ V := by
      rw [union_comm (s.ctx U)]
      exact union_subset (s.flip.act_sub.trans s.flip.av) iv
    apply s.active_sep q q' aa na z (sub_bar _ _) sub (fun h => ab (s.flip.act_sub h))
      _ subset_union_left (Or.inl subset_union_right)
    intro i ai ni h
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp h
    have g := reach_mono (sub_bar _ _) p
    rcases mem_union.mp hv with b|c
    · have f : v ∈ F := by
        refine mem_sdiff.mpr ⟨b,?_⟩
        intro hv
        obtain ⟨j,hj,r⟩ := (mem_ancestors_iff_reaches _ _ _).mp hv
        exact s.stage_own q ai ni (s.ctx_side hj) (s.ctx_sub hj) (g.trans r)
      rcases p.cases_tail with e|⟨_,_,e⟩
      · exact disjoint_left.mp s.ab ai (e.symm ▸ s.flip.act_sub b)
      exact bar_avoid e (mem_union_right _ f)
    rw [union_comm] at c
    exact own i ai ni ((mem_ancestors_iff_reaches _ _ _).mpr ⟨_,c,g⟩)
  · have eq : s.flip.ctx U ∪ (s.ctx U ∪ s.X) = U := by
      exact (show s.flip.ctx U ∪ (s.ctx U ∪ s.X) = s.X ∪ (s.ctx U ∪ s.flip.ctx U) by ac_rfl).trans (s.ctx_cover q)
    unfold X at eq
    apply s.active_sep q q' aa na z (sub_bar _ _) (by rw [eq]; exact q.upper)
      (fun h => ab (s.flip.ctx_side h)) _ subset_union_left (Or.inl (subset_union_left.trans subset_union_right))
    intro i ai ni h
    rw [eq] at h
    exact ni (s.stage_anc q (s.av ai) (ancestors_mono26 subset_union_right h))

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable {C D : Finset (Fin n)}

theorem dropC (h : Drop G t y a A B (C \ {a}) D) :
    D_1 2 n G (isolateRole (roles4 t y A B C D) 2 a) := by
  rw [isoC]
  rcases h with h|⟨F,f,h⟩
  · left
    simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,union_assoc] using h
  right
  refine ⟨F,show F ⊆ B from f,?_⟩
  have e : B \ F ∪ F = B := sdiff_union_of_subset f
  simpa [Crit.HoldsSets,Mut.graphSets,roleUnion,isolateSet,union_assoc,e] using h

theorem dropD (h : Drop G t y a B A (D \ {a}) C) :
    D_1 3 n G (isolateRole (roles4 t y A B C D) 3 a) := by
  rw [isoD]
  rcases h with h|⟨F,f,h⟩
  · left
    rw [union_comm B A,union_comm (D \ {a}) C] at h
    simpa [Crit.sets,Crit.HoldsSets,Mut.graphSets,roleUnion,union_assoc] using h
  right
  refine ⟨F,show F ⊆ A from f,?_⟩
  have e : A \ F ∪ F = A := sdiff_union_of_subset f
  simpa [Crit.HoldsSets,Mut.graphSets,roleUnion,isolateSet,union_assoc,e] using h

variable (s : Plan G V t y A B)
include s

theorem stage_step (q : s.Stage U) (ne : U ≠ s.keep) :
    ∃ a ∈ U, a ∉ s.keep ∧ s.Stage (U.erase a) := by
  have h : (U \ s.keep).Nonempty := by
    obtain ⟨i,hi,k⟩ := not_subset.mp (show ¬ U ⊆ s.keep from fun e => ne (Subset.antisymm e q.lower))
    exact ⟨_,mem_sdiff.mpr ⟨hi,k⟩⟩
  obtain ⟨r,rk⟩ := s.ac
  obtain ⟨a,ha,mx⟩ := exists_max_image _ r h
  obtain ⟨au,ak⟩ := mem_sdiff.mp ha
  refine ⟨a,au,ak,⟨fun i hi => mem_erase.mpr ⟨ne_of_mem_of_not_mem hi ak,q.lower hi⟩,
    (erase_subset _ _).trans q.upper,?_⟩⟩
  intro i iv ni j hj jk p
  by_cases e : i = a
  · subst i
    exact (reach_rank_strict rk p (ne_of_mem_erase hj).symm).not_ge
      (mx j (mem_sdiff.mpr ⟨mem_of_mem_erase hj,jk⟩))
  exact q.order i iv (fun h => ni (mem_erase.mpr ⟨e,h⟩)) j (mem_of_mem_erase hj) jk p

theorem ctx_erase (U : Finset (Fin n)) (a : Fin n) :
    s.ctx (U.erase a) = s.ctx U \ {a} := by
  ext i; rw [s.ctx_iff,mem_sdiff,s.ctx_iff,mem_erase,mem_singleton]
  tauto

theorem ctx_other (U : Finset (Fin n)) (aa : a ∈ B) :
    s.ctx (U.erase a) = s.ctx U := by
  ext i; rw [s.ctx_iff,s.ctx_iff,mem_erase]
  have : i ∈ A → i ≠ a := fun h => ne_of_mem_of_not_mem h (disjoint_right.mp s.ab aa)
  tauto

theorem stage_done (q : s.Stage U) :
    H_1 n G (roles4 t y s.act s.flip.act (s.ctx U) (s.flip.ctx U)) := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases ne : U = s.keep
    · rw [ne]; exact s.middle
    obtain ⟨a,au,nk,p⟩ := s.stage_step q ne
    have q' : s.Stage (insert a (U.erase a)) := by rwa [insert_erase au]
    have h := ih _ (erase_ssubset au) p
    rcases s.casesV (q.upper au) with aa|bb
    · have ca := s.ctx_iff.mpr ⟨aa,au,fun x => nk (s.act_keep x)⟩
      apply GraphCond.PrunedBy.step _ 2 a ca
      · apply dropC
        have e := s.drop p q' aa (notMem_erase _ _)
        rwa [s.ctx_erase,s.flip.ctx_other U aa] at e
      rw [remC]
      rwa [s.ctx_erase,s.flip.ctx_other U aa] at h
    have cb := s.flip.ctx_iff.mpr ⟨bb,au,fun x => nk (by rw [← s.flip_keep]; exact s.flip.act_keep x)⟩
    apply GraphCond.PrunedBy.step _ 3 a cb
    · apply dropD
      have e := s.flip.drop (s.stage_flip p) (s.stage_flip q') bb (notMem_erase _ _)
      rw [s.flip.ctx_erase,s.flip.flip.ctx_other U bb] at e
      exact e
    rw [remD]
    rwa [s.ctx_other U bb,s.flip.ctx_erase] at h

end Plan

end
end Nets26

namespace Nets26
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
variable {m : ℕ}
variable {H U : Finset (Fin n)} {a : Fin n} {J : Graph (Fin n)}
variable {V : Finset (Fin n)} {h i j : Fin n}

namespace Plan
variable (s : Plan G V t y A B)
include s

theorem start : s.Stage V :=
  ⟨s.keep_sub,Subset.rfl,fun _ h n => (n h).elim⟩

theorem ctx_compl : A \ s.ctx V = s.act := by
  ext i
  rw [mem_sdiff,s.ctx_iff]
  have v : i ∈ A → i ∈ V := fun h => s.av h
  have a : i ∈ s.act → i ∈ A := fun h => s.act_sub h
  tauto

theorem solve (hr : Binding R t y) (a : R 2 = A) (b : R 3 = B) : Core26 n G R := by
  let Q := roles4 t y s.act s.flip.act (s.ctx V) (s.flip.ctx V)
  have hi : isolateSet (isolateSet R 0 (s.ctx V)) 1 (s.flip.ctx V) = Q := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl
    · change R 0 = {t}; exact hr.treatment
    · change R 1 = {y}; exact hr.outcome
    · change R 2 \ s.ctx V = s.act; rw [a,s.ctx_compl]
    · change R 3 \ s.flip.ctx V = s.flip.act; rw [b,s.flip.ctx_compl]
    · rfl
    · rfl
  have rg : regroup ![[0],[1],[2],[3],[4],[5]] Q = Q := by
    funext i
    rcases (show ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 from by decide) i with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [regroup,roleUnion]
  have w : W_1.HoldsSets G Q := by
    have h := s.W1
    rw [← s.ctx_all (U := V) Subset.rfl] at h
    simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,Q,roles4,X] using h
  right
  refine ⟨s.ctx V,show s.ctx V ⊆ R 2 by rw [a]; exact s.ctx_side,
    s.flip.ctx V,show s.flip.ctx V ⊆ R 3 by rw [b]; exact s.flip.ctx_side,?_⟩
  dsimp only
  change W_1.HoldsSets G (isolateSet (isolateSet R 0 (s.ctx V)) 1 (s.flip.ctx V)) ∧
    H_1 n G (regroup ![[0],[1],[2],[3],[4],[5]]
      (isolateSet (isolateSet R 0 (s.ctx V)) 1 (s.flip.ctx V)))
  rw [hi,rg]
  exact ⟨w,s.stage_done s.start⟩

end Plan

end
end Nets26

/-- Necessity for arbitrary finite disjoint blocks, including empty ones. -/
theorem necessary : Formula.SetNecessary F H := by
  apply necessary_of_reduced
  intro n G hG R t y hr hv red
  have s : Nets26.Plan G (R 2 ∪ R 3) t y (R 2) (R 3) :=
    ⟨hG,R,hr,hv,red,Or.inl ⟨rfl,rfl⟩,rfl⟩
  exact s.solve hr rfl rfl

end IdTheory.Discovered.Shape26

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape26.F IdTheory.Discovered.Shape26.H :=
  IdTheory.Discovered.Shape26.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape26.F IdTheory.Discovered.Shape26.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape26.necessary

#print axioms IdTheory.Discovered.Shape26.necessary
