import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape11

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) P(y | a, b)). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.prob 1 {2, 3}))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({Y} ⊥ {B} | {A} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({Y} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ (¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (({A} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A} in G[bar T,A]) ∧ ¬(A ∈ An(B) in G) ∧ ({Y} ⊥ {A} | {B} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [3] [2]))) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] []))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [1] [0] [3]) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0]) (.and (.dsep ⟨[0, 2], []⟩ [1] [0] [2]) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.dsep ⟨[], [2]⟩ [1] [2] [3]))))))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {A, B} in G) ∨ (({B} ⊥ {C} | {A} in G) ∧ ({T} ⊥ {C} | {A} in G))); from B: (({A} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [2, 3]) (.and (.dsep ⟨[], []⟩ [3] [4] [2]) (.dsep ⟨[], []⟩ [0] [4] [2]))), (.or (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3]))]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({Y} ⊥ {A} | {T, C} in G[bar T; under A]) ∧ ({Y} ⊥ {T} | {A, C} in G[bar A,T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ (((¬(A ∈ An(B) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({B} ⊥ {C} | {} in G) ∧ ({Y} ⊥ {A} | {B, C} in G[under A])) ∨ ((¬(A ∈ An(T) in G) ∧ ¬(A ∈ An(C) in G)) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G) ∧ ({Y} ⊥ {A} | {T, C} in G[under A])))). -/
def W_1 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], [2]⟩ [1] [2] [0, 4]) (.and (.dsep ⟨[2, 0], []⟩ [1] [0] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.or (.and (.and (.not (.anc ⟨[], []⟩ 2 3)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [3] [4] []) (.dsep ⟨[], [2]⟩ [1] [2] [3, 4]))) (.and (.and (.not (.anc ⟨[], []⟩ 2 0)) (.not (.anc ⟨[], []⟩ 2 4))) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4]) (.dsep ⟨[], [2]⟩ [1] [2] [0, 4])))))))))))

/-- Its criterion: true. -/
def C_1 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_1 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- A step to the effect: (¬(T ∈ An(C) in G) ∧ ({A} ⊥ {T} | {C} in G[under T]) ∧ ({T} ⊥ {Y} | {A, C} in G[bar T]) ∧ (({C} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {C} | {} in G[bar T])) ∧ ({T} ⊥ {C} | {} in G) ∧ ({T} ⊥ {A, C} | {B} in G) ∧ ({Y} ⊥ {B} | {A, T, C} in G)). -/
def W_2 : Crit 5 := (.and (.not (.anc ⟨[], []⟩ 0 4)) (.and (.dsep ⟨[], [0]⟩ [2] [0] [4]) (.and (.dsep ⟨[0], []⟩ [0] [1] [2, 4]) (.and (.or (.dsep ⟨[], []⟩ [4] [0] []) (.dsep ⟨[0], []⟩ [1] [4] [])) (.and (.dsep ⟨[], []⟩ [0] [4] []) (.and (.dsep ⟨[], []⟩ [0] [2, 4] [3]) (.dsep ⟨[], []⟩ [1] [3] [2, 0, 4])))))))

/-- Its criterion: true. -/
def C_2 : Crit 4 := .tt

/-- Its removals: false; false. -/
def D_2 : Fin 2 → Crit 5 := ![.ff, .ff]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.via 0 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))) D
set_option maxHeartbeats 1600000

open IdTheory.SetTools

noncomputable section

/- The formula and its removal rules, with arbitrary finite sets. -/
def setForm {ι : Type*} [DecidableEq ι] (A B : Finset ι) (t y : ι) : SetFormula ι :=
  .sum (A ∪ B) (.mul (.prob A {t}) (.mul (.prob B ∅) (.prob {y} (A ∪ B))))

section Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

theorem remove_set_A (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (hA : c ∉ A) (hB : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hd : DSep G {y} {c} (A ∪ B) ∨
      (DSep G B {c} A ∧ DSep G {t} {c} A)) (x : ∀ i, V i) :
    (setForm (insert c A) B t y).eval M.joint x =
      (setForm A B t y).eval M.joint x := by
  simp only [setForm, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, insert_union]
  have aux := sum_off_insert (show c ∉ A ∪ B by simp [hA,hB]) (V := V) x
  unfold off at aux
  rw [aux]
  refine sum_congr rfl fun z _ => ?_
  have hb (u : V c) := condEq M.joint (U := B) (W := ∅) (c := c)
    (by simp [hB]) z u
  simp only [hb]
  have rearrange (a b : ℝ) :
      a * (cond M.joint B ∅ z * b) = cond M.joint B ∅ z * (a * b) := by ring
  simp only [rearrange, ← mul_sum]
  apply congrArg (cond M.joint B ∅ z * ·)
  apply eliminatePair M (A := A) (D := {t}) (Y := {y}) (E := A ∪ B)
    (c := c) (by simp [hA,ht]) (by simp [hA,hB,hy])
  rcases hd with hd | ⟨hb,ht'⟩
  · left
    intro w
    simpa only [singleton_union] using markov hG M hd w
  · right
    intro w
    have et := markov hG M ht'.symm w
    have eb := markov hG M hb.symm w
    rw [union_comm A {t}, et, union_comm A B, eb]

theorem remove_set_B (hG : Acyclic G) (M : Model G V)
    {A B : Finset ι} {c t y : ι} (hA : c ∉ A) (hB : c ∉ B)
    (ht : c ≠ t) (hy : c ≠ y)
    (hd : DSep G A {c} B ∨ DSep G {y} {c} (A ∪ B)) (x : ∀ i, V i) :
    (setForm A (insert c B) t y).eval M.joint x =
      (setForm A B t y).eval M.joint x := by
  simp only [setForm, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, union_insert]
  have aux := sum_off_insert (show c ∉ A ∪ B by simp [hA,hB]) (V := V) x
  unfold off at aux
  rw [aux]
  refine sum_congr rfl fun z _ => ?_
  have ha (u : V c) := condEq M.joint (U := A) (W := {t}) (c := c)
    (by simp [hA,ht]) z u
  simp only [ha, ← mul_sum]
  apply congrArg (cond M.joint A {t} z * ·)
  apply eliminatePair M (A := B) (D := ∅) (Y := {y}) (E := A ∪ B)
    (c := c) (by simp [hB]) (by simp [hA,hB,hy])
  rcases hd with hd | hd
  · right
    intro w
    simpa only [union_empty] using (markov hG M hd.symm w).symm
  · left
    intro w
    simpa only [singleton_union] using markov hG M hd w

end Probability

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
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

theorem binding_apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ y ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  refine ⟨?_,?_,?_,?_,?_,hr.disjoint 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hr.disjoint 0 1 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 2 (by decide)
  · simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  · simpa [hr.outcome] using hr.disjoint 1 3 (by decide)

theorem eval_setForm {card : Fin n → ℕ} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = (setForm (R 2) (R 3) t y).eval P x := by
  simp [F, Formula.bindSets, SetFormula.eval, setForm, hr.treatment, hr.outcome]

theorem drop_A_iff (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G {y} {v} ((R 2 \ {v}) ∪ R 3) ∨
      (DSep G (R 3) {v} (R 2 \ {v}) ∧ DSep G {t} {v} (R 2 \ {v})) := by
  have h0 : isolateRole R 0 v 0 = {t} := (binding_removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (binding_removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

theorem drop_B_iff (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G (R 2) {v} (R 3 \ {v}) ∨
      DSep G {y} {v} (R 2 ∪ (R 3 \ {v})) := by
  have h1 : isolateRole R 1 v 1 = {y} := (binding_removed hr 1 v).outcome
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h1,h2,h3,h4]

theorem removal_preserves {card : Fin n → ℕ} (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun j => Fin (card j))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x =
      (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_setForm hr, eval_setForm (binding_removed hr i v)]
  obtain ⟨_,hta,hya,htb,hyb,hab⟩ := binding_apart hr
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
  · have hvA : v ∈ R 2 := hv
    have hvB : v ∉ R 3 := fun h => disjoint_left.mp hab hvA h
    have hh := remove_set_A hG M (A := R 2 \ {v}) (B := R 3)
      (by simp) hvB (ne_of_mem_of_not_mem hvA hta) (ne_of_mem_of_not_mem hvA hya)
      ((drop_A_iff hr v).mp hd) x
    simpa [remove, ← erase_eq, insert_erase hvA] using hh
  · have hvB : v ∈ R 3 := hv
    have hvA : v ∉ R 2 := fun h => disjoint_left.mp hab h hvB
    have hh := remove_set_B hG M (A := R 2) (B := R 3 \ {v})
      hvA (by simp) (ne_of_mem_of_not_mem hvB htb) (ne_of_mem_of_not_mem hvB hyb)
      ((drop_B_iff hr v).mp hd) x
    simpa [remove, ← erase_eq, insert_erase hvB] using hh

theorem removal_valid (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v)) :
    SetFormula.ValidAll G (F.bindSets R) t y ↔
      SetFormula.ValidAll G (F.bindSets (remove R i v)) t y := by
  constructor <;> intro h card M x
  · rw [← removal_preserves hG hr i v hv hd, h card M x]
  · rw [removal_preserves hG hr i v hv hd, h card M x]

def Reduced (G : Graph (Fin n)) (R : Fin 4 → Finset (Fin n)) : Prop :=
  ∀ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ →
    ¬ (D i).HoldsSets G (isolateRole R i v)

def Core : GraphCond 4 :=
  GraphCond.or C.sets
    (GraphCond.or (GraphCond.via 0 W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
      (GraphCond.via 0 W_2 ![[0], [1], [2], [3]] (C_2.pruned D_2)))

theorem core_iff : Core n G R ↔
    C.HoldsSets G R ∨
      (∃ S ⊆ R 2, W_1.HoldsSets G (isolateSet R 0 S)) ∨
      (∃ S ⊆ R 2, W_2.HoldsSets G (isolateSet R 0 S)) := by
  constructor
  · rintro (hc | (⟨S,hs,hw,_⟩ | ⟨S,hs,hw,_⟩))
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨S,hs,hw⟩)
    · exact Or.inr (Or.inr ⟨S,hs,hw⟩)
  · rintro (hc | (⟨S,hs,hw⟩ | ⟨S,hs,hw⟩))
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨S,hs,hw,Crit.Pruned.base _ trivial⟩)
    · exact Or.inr (Or.inr ⟨S,hs,hw,Crit.Pruned.base _ trivial⟩)

theorem necessary_of_reduced
    (hred : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R → Core n G R) :
    Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  change GraphCond.Pruned Core D n G R
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hd : ∃ (i : Fin 2) (v : Fin n),
        v ∈ R i.succ.succ ∧ (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := hd
      apply GraphCond.Pruned.step R i v hin hd
      have lt : (remove R i v 2).card + (remove R i v 3).card < m := by
        rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
        · have hh := card_erase_lt_of_mem (show v ∈ R 2 from hin)
          change (Function.update R 2 (R 2 \ {v}) 2).card +
            (Function.update R 2 (R 2 \ {v}) 3).card < m
          simp only [
            Function.update_self, Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),
            ← erase_eq]
          omega
        · have hh := card_erase_lt_of_mem (show v ∈ R 3 from hin)
          change (Function.update R 3 (R 3 \ {v}) 2).card +
            (Function.update R 3 (R 3 \ {v}) 3).card < m
          simp only [Function.update_self,
            Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3), ← erase_eq]
          omega
      exact ih _ lt (remove R i v) (binding_removed hr i v)
        ((removal_valid hG hr i v hin hd).mp hv) rfl
    · apply GraphCond.Pruned.base
      exact hred n G hG R t y hr hv (fun i v hin h => hd ⟨i,v,hin,h⟩)

end Bindings

section TrivialA

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
variable {t y : Fin n} {R : Fin 4 → Finset (Fin n)}

theorem formula_trivial_A (hG : Acyclic G) (hr : Binding R t y)
    (hA : ∀ i ∈ R 2, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = marg M.joint {y} x := by
  have same (i : Fin n) (hi : i ∈ R 2) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have he (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ R 2) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, or_imp, forall_and]
    exact and_iff_left fun i hi => same i hi _ _
  have hn (w : ∀ i, Fin (card i)) : marg M.joint ∅ w = 1 := by
    rw [marg_empty, ← M.doJoint_empty w, M.sum_doJoint hG]
  have ht (w : ∀ i, Fin (card i)) : cond M.joint (R 2) {t} w = 1 := by
    rw [cond, union_comm, he, div_self (massPos M _ _)]
  have hy (w : ∀ i, Fin (card i)) :
      cond M.joint {y} (R 2 ∪ R 3) w = cond M.joint {y} (R 3) w := by
    unfold cond
    rw [union_comm (R 2) (R 3), ← union_assoc, he, he]
  have hoff : off (R 2 ∪ R 3) x = off (R 3) x := by
    ext z
    simp only [off, mem_filter, mem_univ, true_and]
    constructor
    · intro h i hi
      by_cases ha : i ∈ R 2
      · exact same i ha _ _
      · exact h i (by simp [ha,hi])
    · intro h i hi
      exact h i (fun hb => hi (mem_union_right _ hb))
  rw [eval_setForm hr]
  change (∑ z ∈ off (R 2 ∪ R 3) x,
    cond M.joint (R 2) {t} z *
      (cond M.joint (R 3) ∅ z * cond M.joint {y} (R 2 ∪ R 3) z)) = _
  simp only [hoff,ht,hy,one_mul]
  have prod (w : ∀ i, Fin (card i)) :
      cond M.joint (R 3) ∅ w * cond M.joint {y} (R 3) w =
        cond M.joint ({y} ∪ R 3) ∅ w := by
    simpa only [union_empty] using (condChain M (R 3) {y} ∅ w).symm
  simp_rw [prod]
  simp only [cond, hn, div_one, union_empty]
  have disj : Disjoint (R 3) {y} := by
    simpa [hr.outcome] using hr.disjoint 3 1 (by decide)
  simpa only [union_comm] using sumMargSet M.joint disj x

end TrivialA

-- Finite, strictly positive copying witnesses, copied from SetShape14.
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

private structure CopyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n) (U : Finset (Fin n)) where
  card : Fin n → ℕ
  model : Model G (fun i => Fin (card i))
  x : Fin 2 → ∀ i, Fin (card i)
  oneCard : ∀ i ∈ U, card i = 1
  different : ∀ i ∉ U, Reaches G s i → x 0 i ≠ x 1 i
  rootMass : ∀ b, (15 / 16 : ℝ) < model.doJoint {s} (x b) (x b)
  obsMass : ∀ b, (15 / 32 : ℝ) < model.joint (x b)

private theorem copyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n)
    (U : Finset (Fin n)) (hs : s ∉ U) (hU : ∀ i j, i ∈ U → i ∉ G j) :
    Nonempty (CopyWitness G s U) := by
  classical
  let R (i : Fin n) : Prop := i ∉ U ∧ Reaches G s i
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
  refine ⟨⟨card, M, x, ?_, ?_, hroot, hobs⟩⟩
  · intro i hi
    exact ite_eq_right (fun h : R i => h.1 hi)
  · intro i hi hp e
    have he := congrArg Fin.val e
    simp [x, show R i from ⟨hi, hp⟩] at he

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

theorem no_directed_path_avoiding_A {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  obtain ⟨hty,hta,hya,_,_,_⟩ := binding_apart hr
  let A := R 2
  let J := under G A
  have hsub : J.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hJ : Acyclic J := acyclic_subgraph hG hsub
  obtain ⟨W⟩ := copyWitness J t A hta
    (fun i j hi hj => (mem_sdiff.mp hj).2 hi)
  let card := W.card
  let M := W.model
  let x := W.x
  have hm (b : Fin 2) : (1 / 2 : ℝ) < M.doJoint {t} (x b) (x b) :=
    (by norm_num : (1 / 2 : ℝ) < 15 / 16).trans (W.rootMass b)
  let z := Function.update (x 0) y (x 1 y)
  have hzy : z y = x 1 y := Function.update_self y (x 1 y) (x 0)
  have hzt : z t = x 0 t := Function.update_of_ne hty (x 1 y) (x 0)
  have hdiff : x 0 y ≠ x 1 y := by
    apply W.different y hya
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hpath
    simpa only [mem_singleton.mp hj] using p
  have hleft : (1 / 2 : ℝ) < M.effect t y (x 1) := by
    apply (hm 1).trans_le
    exact Finset.single_le_sum (f := M.doJoint {t} (x 1))
      (fun w _ => M.doJoint_nonneg _ _ w) (by simp)
  have hright : M.effect t y z < (1 / 2 : ℝ) := by
    unfold Model.effect
    rw [M.doJoint_congr {t} (x0' := x 0) (by simpa using hzt)]
    convert marginal_lt_of_outside (M.doJoint {t} (x 0)) (M.doJoint_nonneg _ _)
      (M.sum_doJoint hJ _ _) {y} z (x 0) (by simpa [hzy] using hdiff) (hm 0) using 1
    norm_num
  have hvalid0 := ((hv card).anti hsub) M z
  have hvalid1 := ((hv card).anti hsub) M (x 1)
  rw [formula_trivial_A hJ hr W.oneCard] at hvalid0 hvalid1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1
  linarith

theorem necessary_empty_A {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hA : R 2 = ∅) : H n G R := by
  have ht : t ∉ ancestors G {y} := by
    simpa [hA] using no_directed_path_avoiding_A hG hr hv
  apply GraphCond.Pruned.base
  apply Or.inl
  change C.HoldsSets G R
  apply Or.inl
  constructor
  · simpa [Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome] using ht
  · simpa [Crit.HoldsSets, Mut.graphSets, roleUnion, hr.outcome, hA] using
      sepEmpty G {y} (R 3)

end

-- The one-set argument from SetShape14 is used twice. It handles empty B
-- and supplies the obstruction no_color_bridge after B is detached.
namespace OneSet

/-- The shape: (sum_{a} P(a | t) P(y | a)). -/
def F : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) (.prob 1 {2})))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- When a variable `B` may be removed, from A: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]
-- The witness arguments are adapted from SetShape06.
private def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

private theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) (i : Fin n) :
    i ∈ ancestors G S ↔ ∃ j ∈ S, Reach G i j := anc_iff_reaches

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

private theorem reach_under_of_no_through {n : ℕ} {G : Graph (Fin n)}
    (S : Finset (Fin n)) {s v : Fin n} (p : Reach G s v)
    (hS : ∀ u ∈ S, ¬ (Reach G s u ∧ Reach G u v)) :
    Reach (under G S) s v := by
  rcases reach_under_or_through S p with ph | ⟨u, hu, hs, hv⟩
  · exact ph
  · exact (hS u hu ⟨hs, hv⟩).elim

private theorem reach_mono {n : ℕ} {G H : Graph (Fin n)} (h : G.Sub H)
    {s v : Fin n} (p : Reach G s v) : Reach H s v :=
  Relation.ReflTransGen.mono (fun _ j hj => h j hj) s v p

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off A x, cond P A {t} z * cond P {y} A z

private theorem eval_score {R : Fin 3 → Finset (Fin n)} (hr : Binding R t y)
    (P : (∀ i, Fin (card i)) → ℝ) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval P x = score P t y (R 2) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, singleton_biUnion,
    hr.treatment, hr.outcome, score]
  rfl

private theorem sum_cond_added (P : (∀ i, Fin (card i)) → ℝ)
    (S H : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) :
    ∑ u, cond P (insert v S) H (Function.update x v u) = cond P S H x := by
  have he (u : Fin (card v)) : marg P H (Function.update x v u) = marg P H x :=
    marg_congr _ _ fun i hi => Function.update_of_ne (by rintro rfl; exact hh hi) _ _
  simp only [cond, insert_union, he, ← sum_div]
  rw [sum_marg_insert P (by simp [hv,hh])]

private theorem chain (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    (v : Fin n) (x : ∀ i, Fin (card i)) :
    cond M.joint (insert v S) H x =
      cond M.joint {v} (S ∪ H) x * cond M.joint S H x := by
  simp only [cond, ← insert_eq, insert_union]
  rw [div_mul_div_cancel₀ (positive_margin M _ x).ne']

private theorem tot (M : Model G (fun i => Fin (card i))) (S H : Finset (Fin n))
    {v : Fin n} (hs : v ∉ S) (hh : v ∉ H) (x : ∀ i, Fin (card i)) :
    ∑ u, cond M.joint S (insert v H) (Function.update x v u) *
      cond M.joint {v} H (Function.update x v u) = cond M.joint S H x := by
  rw [← sum_cond_added M.joint S H hs hh x]
  apply sum_congr rfl
  intro u _
  simp only [cond, ← insert_eq, insert_union, union_insert]
  rw [div_mul_div_cancel₀ (positive_margin M _ _).ne']

private theorem const_cond (P : (∀ i, Fin (card i)) → ℝ)
    {S H : Finset (Fin n)} {v : Fin n} (hs : v ∉ S) (hh : v ∉ H)
    (x : ∀ i, Fin (card i)) (u : Fin (card v)) :
    cond P S H (Function.update x v u) = cond P S H x :=
  cond_congr _ _ _ fun i hi => Function.update_of_ne
    (fun e : i = v => (show v ∉ S ∪ H by simp [hs,hh]) (e ▸ hi)) _ _

-- Sum out v either by dropping it from the conditioning of Y or
-- by factoring out its conditional given the rest of A.
private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (ht : v ≠ t) (hy : v ≠ y)
    (hd : DSep G {t} {v} A ∨ DSep G {y} {v} A)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) x = score M.joint t y A x := by
  have hvt : v ∉ ({t} : Finset (Fin n)) := by simp [ht]
  have hyv : v ∉ ({y} : Finset (Fin n)) := by simp [hy]
  unfold score
  rw [sum_off_insert ha]
  refine sum_congr rfl fun z _ => ?_
  rcases hd with hd | hd
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {v} (A ∪ {t}) w = cond M.joint {v} A w := by
      rw [union_comm]
      exact markov hG M hd.symm w
    simp only [chain M A {t} v, he, const_cond M.joint ha hvt]
    rw [← tot M {y} A hyv ha z, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v A) w = cond M.joint {y} A w :=
      markov hG M hd w
    simp only [he, const_cond M.joint hyv ha, ← sum_mul]
    rw [sum_cond_added _ _ _ ha hvt]

variable {R : Fin 3 → Finset (Fin n)}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ y ∉ R 2 := by
  have hh (i j : Fin 3) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 1) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 3) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G {t} {v} (R 2 \ {v}) ∨ DSep G {y} {v} (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3]

private theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (v : Fin n) (hv : v ∈ R 2) (hd : (D 0).HoldsSets G (isolateRole R 0 v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R 0 v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr 0 v)]
  obtain ⟨_,hta,hya⟩ := apart hr
  change score _ _ _ _ _ = score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) _
  rw [Function.update_self]
  have hh := delA hG M (by simp : v ∉ R 2 \ {v})
    (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) ((dropA_iff G hr v).mp hd) x
  rwa [← erase_eq, insert_erase hv, erase_eq] at hh

private def Reduced (G : Graph (Fin n)) (t y : Fin n) (A : Finset (Fin n)) : Prop :=
  ∀ v ∈ A, ¬ DSep G {t} {v} (A \ {v}) ∧ ¬ DSep G {y} {v} (A \ {v})

end Sets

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

section Obstacles

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A : Finset (Fin n)} {R : Fin 3 → Finset (Fin n)}

private theorem score_trivial_A (hG : Acyclic G) (hr : Binding R t y)
    (hA : ∀ i ∈ R 2, card i = 1)
    (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = marg M.joint {y} x := by
  have same (i : Fin n) (hi : i ∈ R 2) (u v : Fin (card i)) : u = v :=
    (show Subsingleton (Fin (card i)) by rw [hA i hi]; infer_instance).elim _ _
  have he (S : Finset (Fin n)) (w : ∀ i, Fin (card i)) :
      marg M.joint (S ∪ R 2) w = marg M.joint S w := by
    unfold marg
    apply sum_congr _ (fun _ _ => rfl)
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_union, or_imp, forall_and]
    exact and_iff_left fun i hi => same i hi _ _
  have hz (w : ∀ i, Fin (card i)) : marg M.joint (R 2) w = 1 := by
    simpa [marg_empty, ← M.doJoint_empty w, M.sum_doJoint hG] using he ∅ w
  have off_eq : off (R 2) x = {x} := by
    ext z
    simp only [off,mem_filter,mem_univ,true_and,mem_singleton]
    constructor
    · intro h
      funext i
      by_cases hi : i ∈ R 2
      · exact same i hi _ _
      exact h i hi
    · rintro rfl i _
      rfl
  rw [eval_score hr, score, off_eq, sum_singleton, cond, union_comm, he,
    div_self (positive_margin M _ _).ne', one_mul, cond, he, hz, div_one]

private theorem no_directed_path_avoiding_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  classical
  intro hpath
  obtain ⟨hty,hta,hya⟩ := apart hr
  let A := R 2
  let H := under G A
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, h⟩ := hG
    exact ⟨rank, fun i j hj => h i j (hsub i hj)⟩
  obtain ⟨W⟩ := copyWitness H t A hta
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
    W.different y hya ((mem_ancestors_singleton_iff _ _ _).mp hpath)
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
  have hvalid0 := ((hv card).anti hsub) M z
  have hvalid1 := ((hv card).anti hsub) M (x 1)
  rw [score_trivial_A hH hr W.oneCard] at hvalid0 hvalid1
  have e : marg M.joint {y} z = marg M.joint {y} (x 1) :=
    marg_congr _ _ (by simpa using hzy)
  change _ = M.effect t y z at hvalid0
  change _ = M.effect t y (x 1) at hvalid1

  linarith

-- After cutting the arrows out of t, no single source may feed all
-- three of t, y and a member of A.
private theorem no_common_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (s : Fin n) :
    let H := under G {t}
    ¬ (s ∈ ancestors H {t} ∧ s ∈ ancestors H (R 2) ∧ s ∈ ancestors H {y}) := by
  classical
  dsimp only
  rintro ⟨ht, ha, hy⟩
  obtain ⟨hty,_,_⟩ := apart hr
  let A := R 2
  let H := under G {t}
  obtain ⟨a, haA, hpa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ha
  have hsub : H.Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hH : Acyclic H := by
    obtain ⟨rank, hrank⟩ := hG
    exact ⟨rank, fun i j hj => hrank i j (hsub i hj)⟩
  have htH (j : Fin n) : t ∉ H j := fun h => (mem_sdiff.mp h).2 (by simp)
  obtain ⟨W⟩ := copyWitness H s ∅ (notMem_empty _) (by simp)
  let card := W.card
  let M := W.model
  let x := W.x
  have hdt : x 0 t ≠ x 1 t :=
    W.different t (notMem_empty _) ((mem_ancestors_singleton_iff _ _ _).mp ht)
  have hda : x 0 a ≠ x 1 a :=
    W.different a (notMem_empty _) hpa
  have hdy : x 0 y ≠ x 1 y :=
    W.different y (notMem_empty _) ((mem_ancestors_singleton_iff _ _ _).mp hy)
  have hf (w : ∀ i, Fin (card i)) : 0 ≤ M.joint w :=
    Finset.prod_nonneg fun i _ => (M.pos i w (w i)).le
  have hn : ∑ w, M.joint w = 1 := by
    rw [← M.doJoint_empty (x 0), M.sum_doJoint hH]
  have hA : (3 / 4 : ℝ) < cond M.joint A {t} (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hdt (h t (by simp)))
  have hY : (3 / 4 : ℝ) < cond M.joint {y} A (x 1) :=
    cond_large_of_two_points M.joint hf hn _ _ _ _
      (W.obsMass 1) (W.obsMass 0) (fun h => hda (h a haA))
  have hformula : (9 / 16 : ℝ) < (F.bindSets R).eval M.joint (x 1) := by
    rw [eval_score hr, score]
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum (a := x 1) (f := fun w =>
      cond M.joint A {t} w * cond M.joint {y} A w) ?_ ?_)
    · have h := mul_lt_mul hA hY.le (by norm_num) (by linarith : 0 ≤ cond M.joint A {t} (x 1))
      linarith
    · intro w _
      have hnonneg (S D : Finset (Fin n)) : 0 ≤ cond M.joint S D w := by
        unfold cond
        exact div_nonneg (Finset.sum_nonneg fun v _ => hf v)
          (Finset.sum_nonneg fun v _ => hf v)
      exact mul_nonneg (hnonneg _ _) (hnonneg _ _)
    · simp [off]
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

-- High-weight entries have weight 1 and other entries have weight e.
-- The two assignments give at least eL mass to (A,t) and (A,y).
-- Every assignment contributing to either denominator or to the
-- interventional outcome needs a low-weight entry. Thus validity
-- would imply (eL)^2 ≤ (Ne)^3.
private abbrev State (n : ℕ) := Fin n → Fin 3

private theorem rare_obstruction (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 3 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 0)
    (w₁ w₂ : State n)
    (hA : ∀ i ∈ R 2, w₂ i = w₁ i)
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : ∀ x, (∀ i ∈ ({t} : Finset (Fin n)), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : ∀ x, (∀ i ∈ R 2, x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/3 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos hl hl) (mul_pos (mul_pos hn hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 3) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 0)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 3 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 3) := {
    cpt := fun i x v => f i x v / d i x
    local_ := by
      intro i x x' h
      simp only [d, f, hlocal i x x' h]
    pos := fun i x v => div_pos (fp i x v) (dp i x)
    norm := by
      intro i x
      rw [← sum_div]
      exact div_self (dp i x).ne'
  }
  have hi (i x) : M.cpt i x (x i) ≤ 1 :=
    (div_le_one (dp i x)).mpr ((fle _ _ _).trans (dlo i x))
  have low (i x) (h : good i x (x i)) : 1 / 3 ≤ M.cpt i x (x i) := by
    change _ ≤ f i x _ / d i x
    rw [show f i x (x i) = 1 from ite_eq_left h]
    exact one_div_le_one_div_of_le (dp _ _) (dhi _ _)
  have upper (x : State n) (S : Finset (Fin n)) (h : ¬ ∀ i ∈ S, good i x (x i)) :
      ∏ i ∈ S, M.cpt i x (x i) ≤ e := by
    obtain ⟨i, hin⟩ := not_forall.mp h
    obtain ⟨hiS,hbad⟩ := not_imp.mp hin
    rw [← mul_prod_erase _ _ hiS]
    apply le_trans (mul_le_of_le_one_right (M.pos i x _).le
      (prod_le_one₀ (fun j _ => (M.pos j x _).le) (fun j _ => hi j x)))
    change f i x _ / d i x ≤ e
    rw [show f i x (x i) = e from ite_eq_right hbad]
    exact div_le_self ep.le (dlo i x)
  have lower (x : State n) (k : Fin n) (h : ∀ i, i ≠ k → good i x (x i)) :
      e * L ≤ M.joint x := by
    have eq : L = ∏ _i : Fin n, (1/3 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨hty,_,hya⟩ := apart hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ R 2) := hz i (ne_of_mem_of_not_mem h hya)
  have zT (i) (h : i ∈ ({t} : Finset (Fin n))) : z i = w₁ i := by
    obtain rfl := mem_singleton.mp h
    exact ht
  have u₁ : marg M.joint {t} z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₁ w
      (fun i hi => (hw i hi).trans (zT _ hi)) (fun i => h i (mem_univ _))
  have u₂ : marg M.joint (R 2) z ≤ N * e :=
    up _ _ _ fun w hw => upper w univ fun h => c₂ w
      (fun i hi => (hw i hi).trans (zA _ hi)) (fun i => h i (mem_univ _))
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w ((hh t (by simp)).trans ht)
        ((hw y (by simp)).trans hy) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)
  have l₁ : e * L ≤ marg M.joint (R 2 ∪ {t}) z := by
    apply (lower w₁ p h₁).trans
    apply lm
    intro i hi
    exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (fun h => (zT i h).symm)
  have l₂ : e * L ≤ marg M.joint ({y} ∪ R 2) z := by
    apply (lower w₂ q h₂).trans
    apply lm
    intro i hi
    rcases mem_union.mp hi with h | h
    · obtain rfl := mem_singleton.mp h
      exact hy.symm
    · exact (hA i h).trans (zA i h).symm
  have hval := hv (fun _ => 3) M z
  rw [eval_score hr,score] at hval
  have one : cond M.joint (R 2) {t} z * cond M.joint {y} (R 2) z ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
    exact single_le_sum (fun w _ => mul_nonneg (nn _ _ w) (nn _ _ w)) (by simp [off])
  rw [cond,cond,div_mul_div_comm,
    div_le_iff₀ (mul_pos (positive_margin M _ _) (positive_margin M _ _))] at one
  have lo := mul_le_mul l₁ l₂ (mul_pos ep hl).le (positive_margin M _ _).le
  have up' := mul_le_mul_of_nonneg_left (mul_le_mul u₁ u₂
    (positive_margin M _ _).le (mul_pos hn ep).le) (mul_pos hn ep).le
  have bad := lo.trans (one.trans up')
  have hh := mul_lt_mul_of_pos_right small (mul_pos ep ep)
  linarith only [hh,bad]

private theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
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

private theorem reach_cut_last {Z : Finset (Fin n)} {u v : Fin n}
    (p : Reach G u v) : Reach (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr ((mem_ancestors_iff_reaches _ _ _).mpr ⟨i,hi,hui⟩)

private def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

private theorem out_bridge (hr : Binding R t y) (ht : t ∈ ancestors G (R 2))
    (hf : ¬ DSep G {y} {t} (R 2)) :
    ∃ u, u ∉ R 2 ∧ Reach (under G (R 2)) u y ∧
      ∀ P, P t → ClosedOn G (R 2) P → P u := by
  classical
  let A := R 2
  let L := ancestors G A
  let W (i : Fin n) := ∀ P, P t → ClosedOn G A P → P i
  let H (i : Fin n) := i ∈ L ∧ W i
  by_contra hn
  have hy : ∀ i, i ∉ A → Reach (under G A) i y → ¬ H i :=
    fun i h p hi => hn ⟨i,h,p,hi.2⟩
  have hj (c : Fin n) (hc : c ∈ ancestors G ({t} ∪ {y} ∪ A)) :
      c ∈ L ∨ Reach (under G A) c y := by
    obtain ⟨v,hv,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    simp only [mem_union, mem_singleton] at hv
    rcases hv with (rfl|rfl)|hv
    · left
      obtain ⟨a,ha,pa⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,p.trans pa⟩
    · exact (reach_cut_last p).symm
    · exact Or.inl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨v,hv,p⟩)
  apply hf
  apply DSep.symm
  refine sep_coloring H ?_ ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht, fun _ h _ => h⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact hy _ (apart hr).2.2 .refl
  · intro c hc i hi ia j hji ja
    rcases hj c hc with h | h
    · have hs : insert c (G c) ⊆ L :=
        insert_subset h (fun _ he => paClosed G _ h he)
      exact ⟨fun h' => ⟨hs hji, fun P hP hh => (hh c h i hi ia j hji ja).mp (h'.2 P hP hh)⟩,
        fun h' => ⟨hs hi, fun P hP hh => (hh c h i hi ia j hji ja).mpr (h'.2 P hP hh)⟩⟩
    · have neg (i) (hi : i ∈ insert c (G c)) (ha : i ∉ A) : ¬ H i := by
        apply hy i ha
        rcases mem_insert.mp hi with rfl | hi
        · exact h
        · exact h.head (mem_sdiff.mpr ⟨hi,ha⟩)
      exact iff_of_false (neg _ hi ia) (neg _ hji ja)

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := (mem_ancestors_iff_reaches _ _ _).mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- Conditioning on A forces a choice of 2 versus a different value to
-- agree across each ancestral family outside A. ClosedOn records this
-- propagation, including propagation between parents of a collider in A.
private theorem no_color_bridge (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    {p u : Fin n} (hp : p ∈ ancestors (under G (R 2)) {t})
    (hs : p ∈ ancestors G (R 2))
    (huy : Reach (under G (R 2)) u y)
    (hu : ∀ P, P p → ClosedOn G (R 2) P → P u) : False := by
  classical
  obtain ⟨_,htA,hyA⟩ := apart hr
  let A := R 2
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i ∈ A then 1 else 2
  let fits (i : Fin n) (x w : State n) (v : Fin 3) :=
    v = w i ∧ ∀ j ∈ G i, x j = w j
  let good (i : Fin n) (x : State n) (v : Fin 3) :=
    v = 0 ∨ (i ≠ p ∧ fits i x w₁ v) ∨ (i ≠ u ∧ fits i x w₂ v)
  have h₂ (i) : w₂ i = (if i ∈ A then 1 else 2) := rfl
  have aux : ∀ i ∈ ancestors (under G A) {t}, i ∉ A := by
    apply back_prop
    · simpa using htA
    exact fun _ _ _ hj => (mem_sdiff.mp hj).2
  have pa : p ∉ A := aux p hp
  have noT (x : State n) (h : good p x (x p)) : x p ≠ 1 := by
    rcases h with h | h | h
    · rw [h]
      decide
    · exact (h.1 rfl).elim
    · rw [h.2.1,h₂,ite_eq_right pa]
      decide
  have noU (x : State n) (i : Fin n) (h : good i x (x i)) (hh : x i = 2) :
      i ≠ u ∧ fits i x w₂ (x i) := by
    rcases h with h | h | h
    · exact (by rw [hh] at h; contradiction)
    · have e : (2 : Fin 3) = 1 := hh.symm.trans h.2.1
      contradiction
    · exact h
  apply rare_obstruction hr hv good _ (fun _ _ => Or.inl rfl) w₁ w₂
    (fun _ h => ite_eq_left h) p u
    (fun _ h => Or.inr (Or.inl ⟨h,rfl,fun _ _ => rfl⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,rfl,fun _ _ => rfl⟩))
  · intro x h hx
    apply noT x (hx p)
    have hs' : ∀ i ∈ ancestors (under G A) {t}, i ∉ A ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨htA,h _ (mem_singleton_self _)⟩
      intro i hi j hj
      obtain ⟨hj,hn⟩ := mem_sdiff.mp hj
      refine ⟨hn,?_⟩
      rcases hx i with hd | h1 | h2
      · rw [hi.2] at hd
        contradiction
      · exact h1.2.2 _ hj
      · have e := hi.2.symm.trans h2.2.1
        simp [w₂,hi.1] at e
    exact (hs' p hp).2
  · intro x h hx
    have nonzero : ∀ i ∈ ancestors G A, x i = 1 ∨ x i = 2 := by
      refine back_prop _ _ _ (fun i hi => Or.inl (h i hi)) ?_
      intro i hi j hj
      rcases hx i with hd | h1 | h2
      · rcases hi with hi|hi <;> rw [hd] at hi <;> contradiction
      · exact Or.inl (h1.2.2 j hj)
      · rw [h2.2.2 j hj,h₂]
        split <;> simp
    have xt : x p = 2 := (nonzero p hs).resolve_left (noT _ (hx p))
    have xp : ClosedOn G A (fun i => x i = 2) := by
      intro c hc i hi ia j hj ja
      change x i = 2 ↔ x j = 2
      have all (w : State n) (hw : fits c x w (x c)) :
          ∀ k ∈ insert c (G c), x k = w k := by
        intro k hk
        rcases mem_insert.mp hk with rfl | h
        · exact hw.1
        · exact hw.2 _ h
      rcases hx c with hd|h1|h2
      · rcases nonzero c hc with he|he <;> rw [hd] at he <;> contradiction
      · rw [all _ h1.2 _ hi, all _ h1.2 _ hj]
      · rw [all _ h2.2 _ hi, all _ h2.2 _ hj,h₂,h₂,ite_eq_right ia,ite_eq_right ja]
    exact (noU x u (hx u) (hu _ xt xp)).1 rfl
  · intro x hxt hxy hx
    have ht' : x t = 1 := hxt
    have step : ∀ i ∈ ancestors (under G A) {y}, i ∉ A ∧ x i = 2 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨hyA,hxy.trans (ite_eq_right hyA)⟩
      intro i hi j hj
      have hit : i ≠ t := by
        rintro rfl
        have e := ht'.symm.trans hi.2
        contradiction
      have hp := (noU x i (hx i hit) hi.2).2.2 j (mem_sdiff.mp hj).1
      exact ⟨(mem_sdiff.mp hj).2,hp.trans (ite_eq_right (mem_sdiff.mp hj).2)⟩
    have xu := (step u ((mem_ancestors_singleton_iff _ _ _).mpr huy)).2
    have hut : u ≠ t := by
      rintro rfl
      rw [ht'] at xu
      contradiction
    exact (noU x u (hx u hut) xu).1 rfl
  · intro i x x' h
    funext v
    have e (w : State n) : fits i x w v = fits i x' w v := by
      unfold fits
      congr 1
      exact propext (forall₂_congr fun j hj => by rw [h j hj])
    simp only [good,e]

-- At a sink a in A, a connection given the rest of A has to use a
-- parent of a. Follow its moral component to a directed path to v.
private theorem sink_contact {a v : Fin n} (ha : a ∈ A) (hv : v ∉ A)
    (sink : ∀ c ∈ ancestors G (insert v A), a ∉ G c)
    (h : ¬ DSep G {v} {a} (A \ {a})) :
    ∃ u, u ∉ A ∧ u ∈ ancestors G A ∧ Reach (under G A) u v ∧
      ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P u := by
  classical
  let W (i : Fin n) := ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P i
  let P (i : Fin n) := i = a ∨ (i ∈ ancestors G A ∧ W i)
  by_contra hn
  have neg (i) (ia : i ∉ A) (p : Reach (under G A) i v) : ¬ P i := by
    rintro (rfl|⟨hi,hw⟩)
    · exact ia ha
    exact hn ⟨i,ia,hi,p,hw⟩
  have hu : {a} ∪ {v} ∪ (A \ {a}) = insert v A := by
    rw [union_comm {a},union_assoc,← insert_eq,← insert_eq,← erase_eq,insert_erase ha]
  apply h
  apply DSep.symm
  refine sep_coloring P (fun _ hi => Or.inl (mem_singleton.mp hi)) ?_ ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact neg _ hv .refl
  rw [hu]
  intro c hc i hi ia j hj ja
  by_cases ce : c = a
  · subst c
    have yes (i) (hi : i ∈ insert a (G a)) (ia : i ∉ A \ {a}) : P i := by
      by_cases e : i = a
      · exact Or.inl e
      have hia : i ∉ A := fun hh => ia (mem_sdiff.mpr ⟨hh,by simp [e]⟩)
      have he := (mem_insert.mp hi).resolve_left e
      exact Or.inr ⟨paClosed G _ (ancSelf _ _ ha) he,
        fun _ _ hp => hp i he hia⟩
    exact iff_of_true (yes _ hi ia) (yes _ hj ja)
  have ne (i) (hi : i ∈ insert c (G c)) (ia : i ∉ A \ {a}) : i ≠ a ∧ i ∉ A := by
    have e : i ≠ a := by
      rintro rfl
      exact (mem_insert.mp hi).elim (Ne.symm ce) (sink _ hc)
    exact ⟨e, fun h => ia (mem_sdiff.mpr ⟨h,by simp [e]⟩)⟩
  obtain ⟨ei,ni⟩ := ne _ hi ia
  obtain ⟨ej,nj⟩ := ne _ hj ja
  by_cases hl : c ∈ ancestors G A
  · have hs : insert c (G c) ⊆ ancestors G A :=
      insert_subset hl (fun _ he => paClosed G _ hl he)
    simp only [P,ei,ej,hs hi,hs hj,true_and,false_or]
    exact ⟨fun ii Q hq q => (hq c hl i hi ni j hj nj).mp (ii Q hq q),
      fun jj Q hq q => (hq c hl i hi ni j hj nj).mpr (jj Q hq q)⟩
  · have hp : Reach (under G A) c v := by
      obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_insert.mp hz with rfl | hz
      · exact (reach_cut_last p).resolve_right hl
      · exact (hl ((mem_ancestors_iff_reaches _ _ _).mpr ⟨z,hz,p⟩)).elim
    have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ¬ P k := by
      apply neg k nk
      rcases mem_insert.mp hk with rfl | hk
      · exact hp
      · exact hp.head (mem_sdiff.mpr ⟨hk,nk⟩)
    exact iff_of_false (no _ hi ni) (no _ hj nj)

-- If a remaining variable is not an ancestor of either endpoint,
-- a maximal such variable is a sink in both relevant ancestral graphs.
-- Its contacts with t and y then give a forbidden moral connection.
private theorem reduced_ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2)) :
    ∀ i ∈ R 2, Reach G i t ∨ Reach G i y := by
  classical
  obtain ⟨r,le⟩ := hG
  obtain ⟨_,hta,hya⟩ := apart hr
  let K := (R 2).filter fun i => ¬ (Reach G i t ∨ Reach G i y)
  intro i hi
  by_contra hn
  obtain ⟨a,hk,hm⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp hk
  have sink (v) (he : v = t ∨ v = y) : ∀ c ∈ ancestors G (insert v (R 2)), a ∉ G c := by
    intro c hc e
    obtain ⟨z,hz,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    have q : Reach G a z := p.head e
    rcases mem_insert.mp hz with rfl|hz
    · apply ha'
      rcases he with rfl|rfl
      · exact Or.inl q
      · exact Or.inr q
    apply (not_lt_of_ge (hm z _)) ((le c a e).trans_le (reach_rank le p))
    exact mem_filter.mpr ⟨hz, fun h => ha' (h.imp (fun g => q.trans g) (fun g => q.trans g))⟩
  obtain ⟨ht,hy⟩ := red _ ha
  obtain ⟨p,_,ph,pt,pc⟩ := sink_contact ha hta (sink t (Or.inl rfl)) ht
  obtain ⟨u,_,_,uy,uc⟩ := sink_contact ha hya (sink y (Or.inr rfl)) hy
  apply no_color_bridge hr hv ((mem_ancestors_singleton_iff _ _ _).mpr pt) ph uy
  intro P hp hc
  apply uc P hc
  intro k hk ka
  by_contra hn
  apply pc (fun j => ¬ P j) (fun c h i hi ni j hj nj => not_congr (hc c h i hi ni j hj nj)) _ hp
  exact fun j hj ja hh => hn ((hc a (ancSelf _ _ ha) j
    (mem_insert_of_mem hj) ja k (mem_insert_of_mem hk) ka).mp hh)

end Obstacles

section GraphConclusion

variable {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    {R : Fin 3 → Finset (Fin n)} {A Z : Finset (Fin n)}

-- Color the ancestors of t. For separation it suffices that each
-- remaining ancestral family has only uncolored parents.
private theorem sep_by_ancestors
    (neg : ∀ i ∈ A, ¬ Reach G i t)
    (closed : ∀ c ∈ ancestors G (A ∪ Z), ¬ Reach G c t →
      ∀ i ∈ G c, ¬ Reach G i t) : DSep G {t} A Z := by
  refine sep_coloring (fun i => Reach G i t) ?_ neg ?_
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact .refl
  intro c hc i hi _ j hj _
  by_cases h : Reach G c t
  · have all (k) (hk : k ∈ insert c (G c)) : Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact h.head hk
    exact iff_of_true (all _ hi) (all _ hj)
  · have ca : c ∈ ancestors G (A ∪ Z) := by
      rw [union_assoc] at hc
      obtain ⟨u,hu,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
      rcases mem_union.mp hu with hu | hu
      · obtain rfl := mem_singleton.mp hu
        exact (h p).elim
      exact (mem_ancestors_iff_reaches _ _ _).mpr ⟨u,hu,p⟩
    have none (k) (hk : k ∈ insert c (G c)) : ¬ Reach G k t := by
      rcases mem_insert.mp hk with rfl | hk
      · exact h
      · exact closed c ca h k hk
    exact iff_of_false (none _ hi) (none _ hj)

-- The common-ancestor argument for marginal separation in Shape14,
-- with a set as the second endpoint.
private theorem marginal_sep (h : ∀ i, Reach G i t → i ∉ ancestors G A) :
    DSep G {t} A ∅ := by
  apply sep_by_ancestors
  · exact fun i hi p => h i p (ancSelf _ _ hi)
  rw [union_empty]
  exact fun c hc _ i hi p => h i p (paClosed _ _ hc hi)

private theorem no_directed_bar_sep (h : ¬ Reach G t y) :
    DSep (bar G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i hit hiy
  have eq : i = t := by
    rcases hit.cases_tail with he | ⟨j,_,e⟩
    · exact he.symm
    · simp [bar] at e
  subst i
  have sub : (bar G {t}).Sub G := by
    intro u v hv
    by_cases e : u = t
    · simp [bar,e] at hv
    · simpa [bar,e] using hv
  exact h (reach_mono sub ((mem_ancestors_singleton_iff _ _ _).mp hiy))

private theorem sub_under (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ hi => (mem_sdiff.mp hi).1

-- When t reaches A, any common source of t and y in G[under t]
-- either also reaches A there, or reaches both endpoints avoiding A.
-- In the latter case the source itself joins the two paths inside An(A).
private theorem under_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (ht : t ∈ ancestors G (R 2)) : DSep (under G {t}) {t} {y} ∅ := by
  apply marginal_sep
  intro i it' iy
  have no : i ∉ ancestors (under G {t}) (R 2) :=
    fun ia => no_common_source hG hr hv i
      ⟨(mem_ancestors_singleton_iff _ _ _).mpr it',ia,iy⟩
  have ia : i ∈ ancestors G (R 2) := by
    obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ht
    exact (mem_ancestors_iff_reaches _ _ _).mpr
      ⟨a,ha,(reach_mono (sub_under _ _) it').trans p⟩
  have avoid {v : Fin n} (p : Reach (under G {t}) i v) :
      Reach (under G (R 2)) i v := by
    have path := (reach_cut_last (Z := R 2) p).resolve_right no
    refine reach_mono ?_ path
    intro c j hj
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hj).1).1,(mem_sdiff.mp hj).2⟩
  exact no_color_bridge hr hv ((mem_ancestors_singleton_iff _ _ _).mpr (avoid it')) ia
    (avoid ((mem_ancestors_singleton_iff _ _ _).mp iy)) (fun _ h _ => h)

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

-- If t reaches no member of A, it cannot reach y either. In this
-- case the common-source obstruction applies in the original graph.
private theorem upstream_sep (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2))
    (ht : t ∉ ancestors G (R 2)) :
    DSep (bar G {t}) {t} {y} ∅ ∧ DSep G {t} (R 2) ∅ := by
  have ty : ¬ Reach G t y := by
    intro p
    exact no_directed_path_avoiding_A hG hr hv
      ((mem_ancestors_singleton_iff _ _ _).mpr ((reach_cut_last p).resolve_right ht))
  have no (i) (it' : Reach G i t) (ia : i ∈ ancestors G (R 2)) (iy : Reach G i y) :
      False := by
    obtain ⟨rank,le⟩ := hG
    apply no_common_source ⟨rank,le⟩ hr hv i
    refine ⟨(mem_ancestors_singleton_iff _ _ _).mpr ?_,?_,
      (mem_ancestors_singleton_iff _ _ _).mpr ?_⟩
    · exact reach_under_of_rank le _ it' (fun u hu => Or.inl (by rw [mem_singleton.mp hu]))
    · obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
      refine (mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,reach_under_of_no_through _ p ?_⟩
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ht ((mem_ancestors_iff_reaches _ _ _).mpr ⟨a,ha,q⟩)
    · apply reach_under_of_no_through _ iy
      rintro u hu ⟨_,q⟩
      obtain rfl := mem_singleton.mp hu
      exact ty q
  -- Every ancestor of A that cannot reach y must reach t. None of
  -- its parents can reach y, so a member of A outside An(y) could
  -- have been removed by the outcome clause of D.
  have ancestry := reduced_ancestry hG hr hv red
  have toY (a) (ha : a ∈ R 2) : Reach G a y := by
    by_contra hn
    apply (red a ha).2
    apply sep_by_ancestors
    · simpa using hn
    rw [← insert_eq, ← erase_eq, insert_erase ha]
    intro c hc cy i hi iy
    obtain ⟨b,hb,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp hc
    rcases ancestry b hb with q|q
    · exact no i ((p.trans q).head hi) (paClosed G _ hc hi) iy
    · exact cy (p.trans q)
  refine ⟨no_directed_bar_sep ty, marginal_sep ?_⟩
  intro i it' ia
  obtain ⟨a,ha,p⟩ := (mem_ancestors_iff_reaches _ _ _).mp ia
  exact no i it' ia (p.trans (toY a ha))

private theorem criterion_reduced (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G t y (R 2)) :
    C.HoldsSets G R := by
  simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome]
  by_cases ht : t ∈ ancestors G (R 2)
  · refine Or.inr (Or.inr ⟨under_sep hG hr hv ht, DSep.symm ?_⟩)
    by_contra hf
    obtain ⟨u,_,huy,hu⟩ := out_bridge hr ht hf
    exact no_color_bridge hr hv (ancSelf _ _ (mem_singleton_self t)) ht huy hu
  · exact Or.inl (upstream_sep hG hr hv red ht)

end GraphConclusion

theorem necessary : Formula.SetNecessary F (C.pruned D) := by
  intro n G hG R t y hr hv
  change Crit.Pruned C D G R
  classical
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases hd : ∃ v ∈ R 2, (D 0).HoldsSets G (isolateRole R 0 v)
    · obtain ⟨v,hin,hd⟩ := hd
      apply Crit.Pruned.step R 0 v hin hd
      have lt : (remove R 0 v 2).card < m := by
        change (Function.update R 2 (R 2 \ {v}) 2).card < m
        rw [Function.update_self, ← erase_eq]
        exact (card_erase_lt_of_mem hin).trans_eq hm
      refine ih _ lt (remove R 0 v) (removed hr 0 v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr v hin hd, hv card M x]
    · apply Crit.Pruned.base
      apply criterion_reduced hG hr hv
      intro v h
      exact not_or.mp (fun hh => hd ⟨v,h,(dropA_iff G hr v).mpr hh⟩)

end OneSet

noncomputable section

def withEmptyB {n : ℕ} (R : Fin 3 → Finset (Fin n)) : Fin 4 → Finset (Fin n) :=
  ![R 0, R 1, R 2, ∅]

theorem binding_withEmptyB {n : ℕ} {R : Fin 3 → Finset (Fin n)} {t y : Fin n}
    (hr : Binding R t y) : Binding (withEmptyB R) t y := by
  refine ⟨hr.treatment,hr.outcome,?_⟩
  intro i j hij
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl <;>
    rcases (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) j with rfl|rfl|rfl|rfl <;> try exact (hij rfl).elim
  all_goals simp only [withEmptyB, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  all_goals first | exact disjoint_empty_left _ | exact disjoint_empty_right _ |
    (apply hr.disjoint; decide)

theorem withEmptyB_remove {n : ℕ} (R : Fin 3 → Finset (Fin n)) (v : Fin n) :
    withEmptyB (remove R 0 v) = remove (withEmptyB R) 0 v := by
  funext i
  rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl <;> simp [withEmptyB, remove]

theorem eval_withEmptyB {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    (R : Fin 3 → Finset (Fin n)) (M : Model G (fun i => Fin (card i)))
    (x : ∀ i, Fin (card i)) :
    (F.bindSets (withEmptyB R)).eval M.joint x =
      (OneSet.F.bindSets R).eval M.joint x := by
  have he (w : ∀ i, Fin (card i)) : cond M.joint ∅ ∅ w = 1 := by
    rw [cond, empty_union, div_self (massPos M _ _)]
  simp [F, OneSet.F, Formula.bindSets, SetFormula.eval, withEmptyB, he]

theorem not_ancestor_of_bar_sep {n : ℕ} {G : Graph (Fin n)} {t y : Fin n}
    (hG : Acyclic G) (hs : DSep (bar G {t}) {t} {y} ∅) :
    t ∉ ancestors G {y} := by
  intro ha
  obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp ha
  have hj' : j = y := mem_singleton.mp hj
  subst j
  let J := bar G {t}
  have hp : Reaches J t y := bar_reaches_from hG p
  exact not_sep_of_common_source J J (fun _ => Subset.rfl) t y ∅
    (by simp) (by simp) (by simp) t .refl hp hs

theorem criterion_withEmptyB {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 3 → Finset (Fin n)} {t y : Fin n}
    (hG : Acyclic G) (hr : Binding R t y) (hc : OneSet.C.HoldsSets G R) :
    C.HoldsSets G (withEmptyB R) := by
  have hc' :
      (DSep (bar G {t}) {t} {y} ∅ ∧ DSep G {t} (R 2) ∅) ∨
      (DSep (bar G {t}) {t} {y} ∅ ∧ DSep G (R 2) {y} ∅) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {t} {y} (R 2)) := by
    simpa [OneSet.C, Crit.HoldsSets, Mut.graphSets, roleUnion,
      hr.treatment,hr.outcome] using hc
  rcases hc' with ⟨hTY,hTA⟩ | ⟨hTY,hAY⟩ | ⟨hTY,hTYA⟩
  · apply Or.inr
    apply Or.inl
    simpa [Crit.HoldsSets, Mut.graphSets, roleUnion, withEmptyB,
      hr.treatment,hr.outcome] using
      (show t ∉ ancestors G {y} ∧ DSep G (R 2) {t} ∅ ∧ DSep G {y} ∅ (R 2) from
        ⟨not_ancestor_of_bar_sep hG hTY,hTA.symm,sepEmpty G {y} (R 2)⟩)
  · apply Or.inl
    simpa [Crit.HoldsSets, Mut.graphSets, roleUnion, withEmptyB,
      hr.treatment,hr.outcome] using
      (show t ∉ ancestors G {y} ∧ DSep G {y} (R 2) ∅ from
        ⟨not_ancestor_of_bar_sep hG hTY,hAY.symm⟩)
  · apply Or.inr
    apply Or.inr
    apply Or.inr
    apply Or.inl
    simpa [Crit.HoldsSets, Mut.graphSets, roleUnion, withEmptyB,
      hr.treatment,hr.outcome] using
      (show DSep G {y} ∅ (R 2) ∧ DSep G {y} {t} (R 2) ∧
        DSep (under G {t}) {y} {t} ∅ from
        ⟨sepEmpty G {y} (R 2),hTYA.symm,hTY.symm⟩)

theorem drop_withEmptyB {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 3 → Finset (Fin n)} {t y v : Fin n} (hr : Binding R t y)
    (hd : (OneSet.D 0).HoldsSets G (isolateRole R 0 v)) :
    (D 0).HoldsSets G (isolateRole (withEmptyB R) 0 v) := by
  have hd' := (OneSet.dropA_iff G hr v).mp hd
  apply (drop_A_iff (binding_withEmptyB hr) v).mpr
  change DSep G {y} {v} ((R 2 \ {v}) ∪ ∅) ∨
    (DSep G ∅ {v} (R 2 \ {v}) ∧ DSep G {t} {v} (R 2 \ {v}))
  rw [union_empty]
  rcases hd' with ht | hy
  · exact Or.inr ⟨(sepEmpty G {v} (R 2 \ {v})).symm,ht⟩
  · exact Or.inl hy

theorem pruned_withEmptyB {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {R : Fin 3 → Finset (Fin n)} (hp : Crit.Pruned OneSet.C OneSet.D G R) :
    ∀ t y, Binding R t y → H n G (withEmptyB R) := by
  induction hp with
  | base R hc =>
    intro t y hr
    apply GraphCond.Pruned.base
    exact Or.inl (criterion_withEmptyB hG hr hc)
  | step R i v hin hd hp ih =>
    intro t y hr
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply GraphCond.Pruned.step (withEmptyB R) 0 v hin (drop_withEmptyB hr hd)
    have hh := ih t y (binding_removed hr 0 v)
    rw [withEmptyB_remove] at hh
    exact hh

theorem necessary_empty_B {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hB : R 3 = ∅) : H n G R := by
  let r : Fin 3 → Finset (Fin n) := ![R 0, R 1, R 2]
  have eqR : withEmptyB r = R := by
    funext i
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl <;> simp [withEmptyB, r, hB]
  have hr' : Binding r t y := by
    refine ⟨hr.treatment,hr.outcome,?_⟩
    intro i j hij
    rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl|rfl|rfl <;>
      rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with rfl|rfl|rfl <;> try exact (hij rfl).elim
    all_goals simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    all_goals (apply hr.disjoint; decide)
  have hv' : SetFormula.ValidAll G (OneSet.F.bindSets r) t y := by
    intro card M x
    rw [← eval_withEmptyB r M x, eqR]
    exact hv card M x
  have hp := OneSet.necessary n G hG r t y hr' hv'
  have hh := pruned_withEmptyB hG hp t y hr'
  rwa [eqR] at hh

theorem core_of_reduced {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} (hr : Reduced G R) (hh : H n G R) :
    Core n G R := by
  cases hh with
  | base R hc => exact hc
  | step R i v hin hd hp => exact (hr i v hin hd).elim

/-- It remains to establish the obstruction lemma only when both summed
sets are nonempty and every individual removal fails. -/
theorem necessary_of_nonempty_reduced
    (hred : ∀ (n : ℕ) (G : Graph (Fin n)), Acyclic G →
      ∀ (R : Fin 4 → Finset (Fin n)) (t y : Fin n), Binding R t y →
        SetFormula.ValidAll G (F.bindSets R) t y → Reduced G R →
          (R 2).Nonempty → (R 3).Nonempty → Core n G R) :
    Formula.SetNecessary F H := by
  apply necessary_of_reduced
  intro n G hG R t y hr hv red
  rcases (R 2).eq_empty_or_nonempty with ha | ha
  · exact core_of_reduced red (necessary_empty_A hG hr hv ha)
  rcases (R 3).eq_empty_or_nonempty with hb | hb
  · exact core_of_reduced red (necessary_empty_B hG hr hv hb)
  exact hred n G hG R t y hr hv red ha hb

end

noncomputable section

/-- Four alternatives of C require an observational independence that
would already remove a variable when both summed sets are nonempty. -/
theorem reduced_connections {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hr : Binding R t y) (red : Reduced G R)
    (ha : (R 2).Nonempty) (hb : (R 3).Nonempty) :
    (¬ DSep G {y} (R 2) (R 3)) ∧
    (¬ DSep G {y} (R 3) (R 2)) ∧
    (¬ DSep G (R 2) (R 3) ∅) := by
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  refine ⟨?_,?_,?_⟩
  · intro h
    apply red 0 a ha
    apply (drop_A_iff hr a).mpr
    exact Or.inl (by simpa only [erase_eq] using sepMove h ha)
  · intro h
    apply red 1 b hb
    apply (drop_B_iff hr b).mpr
    exact Or.inr (by simpa only [erase_eq,union_comm] using sepMove h hb)
  · intro h
    apply red 1 b hb
    apply (drop_B_iff hr b).mpr
    exact Or.inl (by simpa only [erase_eq,union_empty] using sepMove h hb)

/-- In the remaining nonempty case the first four alternatives of C
are impossible. Only the back-door and front-door alternatives remain. -/
theorem criterion_nonempty_reduced_iff {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hr : Binding R t y) (red : Reduced G R)
    (ha : (R 2).Nonempty) (hb : (R 3).Nonempty) :
    C.HoldsSets G R ↔
      (t ∉ ancestors G (R 3) ∧
        DSep (under G {t}) {y} {t} (R 3) ∧
        DSep G {y} {t} (R 2 ∪ R 3) ∧ DSep G (R 2) (R 3) {t}) ∨
      (DSep (under G {t}) (R 2) {t} ∅ ∧
        DSep (under (bar G {t}) (R 2)) {y} (R 2) {t} ∧
        DSep (bar G ({t} ∪ R 2)) {y} {t} (R 2) ∧
        (∀ a ∈ R 2, a ∉ ancestors G (R 3)) ∧
        DSep (under G (R 2)) {y} (R 2) (R 3)) := by
  obtain ⟨hya,hyb,hab⟩ := reduced_connections hr red ha hb
  simp [C, Crit.HoldsSets, Mut.graphSets, roleUnion,
    hr.treatment,hr.outcome, hya,hyb,hab]

end

namespace OrderedSet
noncomputable section

private theorem mem_off {n : ℕ} {card : Fin n → ℕ}
    {E : Finset (Fin n)} {z x : ∀ i, Fin (card i)} :
    z ∈ off E x ↔ ∀ i ∉ E, z i = x i := by
  simp only [off,mem_filter,mem_univ,true_and]

private theorem sum_off_update {n : ℕ} {card : Fin n → ℕ}
    {E : Finset (Fin n)} {b : Fin n} (hb : b ∉ E)
    (x : ∀ i, Fin (card i)) (v : Fin (card b))
    (f : (∀ i, Fin (card i)) → ℝ) :
    (∑ z ∈ off E x, f (Function.update z b v)) =
      ∑ z ∈ off E (Function.update x b v), f z := by
  classical
  apply sum_nbij' (fun z => Function.update z b v) (fun z => Function.update z b (x b))
  · intro z hz
    apply mem_off.mpr
    intro i hi
    by_cases h : i = b
    · subst i
      simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
      exact (mem_off.mp hz) i hi
  · intro z hz
    apply mem_off.mpr
    intro i hi
    by_cases h : i = b
    · subst i
      simp only [Function.update_self]
    · simpa only [Function.update_of_ne h] using (mem_off.mp hz) i hi
  · intro z hz
    rw [Function.update_idem,← (mem_off.mp hz) b hb,Function.update_eq_self]
  · intro z hz
    have e : z b = v := ((mem_off.mp hz) b hb).trans (Function.update_self _ _ _)
    rw [Function.update_idem,← e,Function.update_eq_self]
  · exact fun _ _ => rfl

end
end OrderedSet

noncomputable section

/-- Delete a set from all roles. Treatment and outcome are retained when
they are outside the deleted set. -/
def restrictRoles {n : ℕ} (R : Fin 4 → Finset (Fin n)) (E : Finset (Fin n)) :
    Fin 4 → Finset (Fin n) := fun j => R j \ E

theorem binding_restrictRoles {n : ℕ} {R : Fin 4 → Finset (Fin n)}
    {E : Finset (Fin n)} {t y : Fin n} (hr : Binding R t y)
    (ht : t ∉ E) (hy : y ∉ E) : Binding (restrictRoles R E) t y := by
  refine ⟨?_,?_,fun i j hij => (hr.disjoint i j hij).mono sdiff_subset sdiff_subset⟩
  · simp [restrictRoles,hr.treatment,ht]
  · simp [restrictRoles,hr.outcome,hy]

theorem restrictRoles_remove {n : ℕ} (R : Fin 4 → Finset (Fin n))
    (E : Finset (Fin n)) (i : Fin 2) {v : Fin n} (hv : v ∈ E) :
    restrictRoles (remove R i v) E = restrictRoles R E := by
  classical
  funext j
  by_cases h : j = i.succ.succ
  · subst j
    ext w
    simp only [restrictRoles,remove,Function.update_self,mem_sdiff,mem_singleton]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hw,hn⟩
      exact ⟨⟨hw,fun e => hn (e ▸ hv)⟩,hn⟩
  · simp [restrictRoles,remove,Function.update_of_ne h]

theorem detached_removal {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y v : Fin n}
    (hr : Binding R t y) (i : Fin 2) (hv : v ∈ R i.succ.succ)
    (hd : Detached G v) : (D i).HoldsSets G (isolateRole R i v) := by
  obtain ⟨_,ta,ya,tb,yb,ab⟩ := binding_apart hr
  rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
  · have va : v ∈ R 2 := hv
    have vb : v ∉ R 3 := disjoint_left.mp ab va
    apply (drop_A_iff hr v).mpr
    exact Or.inl (sepDetached hd (ne_of_mem_of_not_mem va ya).symm
      (by simp [ya,yb]) (by simp [vb]))
  · have vb : v ∈ R 3 := hv
    have va : v ∉ R 2 := disjoint_right.mp ab vb
    apply (drop_B_iff hr v).mpr
    exact Or.inr (sepDetached hd (ne_of_mem_of_not_mem vb yb).symm
      (by simp [ya,yb]) (by simp [va]))

/-- Arbitrarily many detached variables can be removed from the roles,
without changing validity. This uses the actual removal rules of F. -/
theorem valid_restrictRoles {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n} (hG : Acyclic G)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (E : Finset (Fin n)) (ht : t ∉ E) (hy : y ∉ E)
    (hd : ∀ v ∈ E, Detached G v) :
    SetFormula.ValidAll G (F.bindSets (restrictRoles R E)) t y := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases he : ∃ (i : Fin 2) (v : Fin n), v ∈ R i.succ.succ ∧ v ∈ E
    · obtain ⟨i,v,hin,hE⟩ := he
      have hdrop := detached_removal hr i hin (hd v hE)
      have lt : (remove R i v 2).card + (remove R i v 3).card < m := by
        rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
        · have hh := card_erase_lt_of_mem (show v ∈ R 2 from hin)
          change (Function.update R 2 (R 2 \ {v}) 2).card +
            (Function.update R 2 (R 2 \ {v}) 3).card < m
          simp only [Function.update_self,
            Function.update_of_ne (by decide : (3 : Fin 4) ≠ 2),← erase_eq]
          omega
        · have hh := card_erase_lt_of_mem (show v ∈ R 3 from hin)
          change (Function.update R 3 (R 3 \ {v}) 2).card +
            (Function.update R 3 (R 3 \ {v}) 3).card < m
          simp only [Function.update_self,
            Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3),← erase_eq]
          omega
      have h := ih _ lt (binding_removed hr i v)
        ((removal_valid hG hr i v hin hdrop).mp hv) rfl
      rwa [restrictRoles_remove R E i hE] at h
    · have eq : restrictRoles R E = R := by
        funext j
        apply sdiff_eq_self_of_disjoint
        apply disjoint_left.mpr
        intro v hv hE
        rcases (show ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by decide) j with rfl|rfl|rfl|rfl
        · change v ∈ R 0 at hv
          rw [hr.treatment] at hv
          exact ht (mem_singleton.mp hv ▸ hE)
        · change v ∈ R 1 at hv
          rw [hr.outcome] at hv
          exact hy (mem_singleton.mp hv ▸ hE)
        · exact he ⟨0,v,hv,hE⟩
        · exact he ⟨1,v,hv,hE⟩
      rwa [eq]

end

noncomputable section

/-- Isolate all vertices of E by removing both their incoming and their
outgoing edges. -/
def detachSet {n : ℕ} (G : Graph (Fin n)) (E : Finset (Fin n)) : Graph (Fin n) :=
  under (bar G E) E

theorem detachSet_sub {n : ℕ} (G : Graph (Fin n)) (E : Finset (Fin n)) :
    (detachSet G E).Sub G := by
  intro i j hj
  have h := (mem_sdiff.mp hj).1
  by_cases hi : i ∈ E
  · simp [bar,hi] at h
  · simpa [bar,hi] using h

theorem detached_detachSet {n : ℕ} (G : Graph (Fin n)) (E : Finset (Fin n))
    {v : Fin n} (hv : v ∈ E) : Detached (detachSet G E) v := by
  refine ⟨by simp [detachSet,under,bar,hv],?_⟩
  intro j hj
  exact (mem_sdiff.mp hj).2 hv

/-- The full one-set necessity theorem applies after isolating B. This
retains its set-level obstruction even when a path is opened by several
members of A together. -/
theorem valid_after_detaching_B {n : ℕ} {G : Graph (Fin n)}
    {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
    (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Binding ![R 0,R 1,R 2] t y ∧ SetFormula.ValidAll (detachSet G (R 3)) (OneSet.F.bindSets ![R 0,R 1,R 2]) t y := by
  classical
  obtain ⟨ty,ta,ya,tb,yb,ab⟩ := binding_apart hr
  let r : Fin 3 → Finset (Fin n) := ![R 0,R 1,R 2]
  have hr' : Binding r t y := by
    refine ⟨hr.treatment,hr.outcome,?_⟩
    intro i j hij
    rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl|rfl|rfl <;>
      rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with rfl|rfl|rfl <;> try exact (hij rfl).elim
    all_goals simp only [r,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
    all_goals (apply hr.disjoint; decide)
  let J := detachSet G (R 3)
  have hJ : Acyclic J := acyclic_subgraph hG (detachSet_sub _ _)
  have hv' := valid_restrictRoles hJ hr
    (fun card => (hv card).anti (detachSet_sub G (R 3))) (R 3) tb yb
    (fun v hv => detached_detachSet G (R 3) hv)
  have eq : withEmptyB r = restrictRoles R (R 3) := by
    funext i
    rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl
    · simpa [withEmptyB,r,restrictRoles] using
        (sdiff_eq_self_of_disjoint (hr.disjoint 0 3 (by decide))).symm
    · simpa [withEmptyB,r,restrictRoles] using
        (sdiff_eq_self_of_disjoint (hr.disjoint 1 3 (by decide))).symm
    · simpa [withEmptyB,r,restrictRoles] using (sdiff_eq_self_of_disjoint ab).symm
    · simp [withEmptyB,r,restrictRoles]
  refine ⟨hr',?_⟩
  intro card M x
  rw [← eval_withEmptyB r M x,eq]
  exact hv' card M x

end

/- Boundary tests and separation by ancestral families.
Adapted from SetShape40. Here the treatment is outside both sets.
Let U be the ancestors of A ∪ B. Expand the outcome test back to the
boundary of U. Averaging over treatment gives a polynomial identity.
The sink argument shows that each component meeting the boundary
outside A ∪ B can touch at most one of A and B. This splits the tests
into X and Z. The one-set obstruction excludes a connection from the
X components to the treatment. The joint tests then force separation
of X from Z and the treatment after cutting outgoing treatment edges. -/
namespace Boundary
namespace FD
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
abbrev X (n : ℕ) := Fin n → Fin 2

theorem total (hg : Acyclic G) (M : Net G) (x : X n) : marg M.joint ∅ x = 1 := by
  rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hg]

theorem pos (M : Net G) (S : Finset (Fin n)) (z : X n) : 0 < marg M.joint S z :=
  marg_pos (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) S (prod_pos (fun i _ => M.pos i z _))

theorem memOff {z w : X n} : z ∈ off Z w ↔ ∀ i ∉ Z, z i = w i := by simp [off]

theorem margFix (M : Net G) (hk : k ∉ B) (z : X n) (u : Fin 2) :
    marg M.joint (insert k B) (Function.update z k u) =
    ∑ a ∈ univ.filter (fun a : X n => ∀ i ∈ insert k B, a i = z i),
      M.joint (Function.update a k u) := by
  unfold marg
  simp only [sum_filter,mem_insert,forall_eq_or_imp,Function.update_self]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun a => Function.update a k (z k)) (fun a => Function.update a k u)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]

-- At a sink a constant shift in its table shifts each conditional
-- probability of zero by exactly the same amount.
theorem shift (M : Net G) (ho : ∀ i, k ∉ G i) (r : ℝ) :
    ∃ (N : Net G) (u : ℝ),
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z) ∧
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) S z = marg M.joint S z) := by
  obtain ⟨a,_,ha⟩ := univ.exists_min_image (fun z => M.cpt k z 0) ⟨nil _,mem_univ _⟩
  let d := M.cpt k a 0 / 2
  have hd : 0 < d := half_pos (M.pos k a 0)
  have h (z) : 0 < M.cpt k z 0 - d ∧ M.cpt k z 0 - d < 1 := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    unfold d
    constructor <;> linarith only [M.pos k a 0,ha z (mem_univ _),M.pos k z 1,e]
  let N := toss M k (fun z => M.cpt k z 0 - d)
    (fun z w e => by rw [M.local_ _ _ _ e]) h
  let u := r / d
  have en (z : X n) : blend u (M.cpt k z (z k)) (N.cpt k z (z k)) =
      M.cpt k z (z k) - (if z k = 0 then r else -r) := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    have ud : u * d = r := div_mul_cancel₀ _ hd.ne'
    simp only [N,toss,ite_true,blend]
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (z k) with h'|h'
    · rw [h',ite_eq_left rfl, ite_eq_left rfl]; linarith
    · rw [h',ite_eq_right (by decide),ite_eq_right (by decide)]
      linarith only [ud,congrArg (fun s => u*s) e]
  have ep (z : X n) : line M N u z = M.joint z -
      (if z k = 0 then r else -r) *
        (M.joint (Function.update z k 0) + M.joint (Function.update z k 1)) := by
    let q := ∏ i ∈ univ.erase k, M.cpt i z (z i)
    have f (b : Fin 2) : M.joint (Function.update z k b) = M.cpt k z b * q := by
      have e (i) : M.cpt i (Function.update z k b) = M.cpt i z :=
        M.local_ _ _ _ fun j hj => Function.update_of_ne
          (show j ≠ k by rintro rfl; exact ho _ hj) _ _
      rw [decomp M k,e,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
    have eq : (∏ i ∈ univ.erase k, blend u (M.cpt i z (z i)) (N.cpt i z (z i))) = q := by
      apply prod_congr rfl
      intro i hi
      simp [N,toss,ne_of_mem_erase hi,blend]
      ring
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    rw [line,← mul_prod_erase _ _ (mem_univ k),eq,en,f,f,← add_mul,e,one_mul,
      decomp M k,sub_mul]
  have main (S : Finset (Fin n)) (hs : k ∉ S) (z : X n) :
      marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z := by
    rw [← sum_marg_insert M.joint hs z,Fin.sum_univ_two,margFix M hs,margFix M hs]
    unfold marg
    simp only [sum_filter,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ i ∈ insert k S, w i = z i
    · simp only [ite_eq_left hw,ep,hw k (mem_insert_self _ _)]
    · simp only [ite_eq_right hw,add_zero,mul_zero,sub_zero]
  refine ⟨N,u,main,?_⟩
  intro S hs z
  rw [← sum_marg_insert (line M N u) hs,Fin.sum_univ_two,main _ hs,main _ hs]
  have e := sum_marg_insert M.joint hs z
  rw [Fin.sum_univ_two] at e
  simp only [Function.update_self,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,
    show ∀ b : Fin 2, marg M.joint S (Function.update z k b) = marg M.joint S z from
      fun b => marg_congr _ _ fun i hi => Function.update_of_ne
        (show i ≠ k by rintro rfl; contradiction) _ _]
  linarith only [e]

theorem underSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

end
end FD

open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

-- Ancestral moral graph and binding facts.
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

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
private theorem sep_coloring {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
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

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := anc_iff_reaches.mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

private theorem moral_region (G : Graph (Fin n)) {X Y Z : Finset (Fin n)}
    (hd : DSep G X Y Z) :
    ∃ P : Fin n → Prop, (∀ i ∈ X, i ∉ Z → P i) ∧ (∀ i ∈ Y, i ∉ Z → ¬ P i) ∧
    (∀ c ∈ ancestors G (X ∪ Y ∪ Z),
     ∀ i ∈ insert c (G c), i ∉ Z → ∀ j ∈ insert c (G c), j ∉ Z → P i → P j) := by
  let S := ancestors G (X ∪ Y ∪ Z)
  let L := addNeighbours G S Z
  let R := L^[n] (X \ Z)
  have hr : L R = R := by
    simpa only [Fintype.card_fin] using iterate_finset_fixed L (fun _ => subset_union_left) (X \ Z)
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
    insert_subset hc (fun _ e => paClosed G _ hc e)
  refine Or.inr ⟨jz,i,hir,hu hi,hu hj,?_⟩
  rcases mem_insert.mp hi with rfl | hi <;> rcases mem_insert.mp hj with rfl | hj
  · exact (he rfl).elim
  · exact Or.inl hj
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr ⟨c,hc,hi,hj⟩)

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

variable {S U X Z : Finset (Fin n)} {v a : Fin n}
abbrev State (n : ℕ) := Fin n → Fin 2
private noncomputable def event (E : Finset (Fin n)) (x : State n) (P : State n → ℝ)
    (w : State n) := if w ∈ agree E x then P w else 0

private theorem ev_marg (P : State n → ℝ) (E Z : Finset (Fin n)) (x z : State n)
    (h : ∀ i ∈ E, z i = x i) :
    marg (event E x P) Z z = marg P (E ∪ Z) z := by
  rw [marg_eq_agree,marg_eq_agree]
  unfold event
  rw [← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [mem_filter,mem_agree,mem_union,or_imp,forall_and]
  rw [and_comm]
  exact and_congr (forall₂_congr fun i hi => by rw [h i hi]) Iff.rfl

private theorem marg_free (F : State n → ℝ) (hv : v ∉ U) (z : State n) :
    marg F U z = ∑ w ∈ off (univ \ insert v U) z, ∑ b, F (Function.update w v b) := by
  rw [← sum_off_insert (by simp), show insert v (univ \ insert v U) = univ \ U by
    ext i; by_cases e : i = v <;> simp [e,hv]]
  unfold marg off
  simp

def wt (P : Law (Fin n)) (A : Finset (Fin n)) (t : Fin n) (x z : State n) :=
  marg P (insert t A) (Function.update z t (x t))

def score (P : Law (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) (x : State n) :=
  ∑ z ∈ off (A ∪ B) x, wt P A t x z * marg P B z * cond P {y} (A ∪ B) z

def ValidB (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (M : Net G) x, score M.joint t y A B x = marg M.joint {t} x * M.effect t y x

theorem start (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    ValidB G t y (R 2) (R 3) := by
  intro M x
  obtain ⟨_,ta,tb,_⟩ := apart hr
  rw [← hv (fun _ => 2) M x]
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob]
  rw [score,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have h : z t = x t := FD.memOff.mp hz t (by simp [ta,tb])
  have mt : marg M.joint {t} x = marg M.joint {t} z := marg_congr _ _ (by simp [h])
  rw [wt,← h,Function.update_eq_self,mt]
  simp only [cond,union_comm (R 2) {t},singleton_union,union_empty,FD.total hg,div_one]
  rw [← mul_assoc (marg _ {t} _),mul_div_cancel₀ _ (massPos M _ _),mul_assoc]

theorem sumWt (P : Law (Fin n)) (ta : t ∉ A) (x : State n) :
    ∑ z ∈ off A x, wt P A t x z = marg P {t} x := by
  rw [← sumMargSet P (show Disjoint A {t} by simp [ta]) x,union_comm,singleton_union]
  refine sum_congr rfl fun z hz => ?_
  rw [wt,← FD.memOff.mp hz t ta,Function.update_eq_self]

theorem sumProd (P Q : Law (Fin n)) (ta : t ∉ A) (ab : Disjoint A B) (x : State n) :
    ∑ z ∈ off (A ∪ B) x, wt P A t x z * marg Q B z =
      marg P {t} x * marg Q ∅ x := by
  rw [splitSum ab,← sumWt P ta x,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  have we (w) (hw : w ∈ off B z) : wt P A t x w = wt P A t x z := by
    apply marg_congr
    intro i hi
    by_cases e : i = t
    · simp [e]
    rw [Function.update_of_ne e,Function.update_of_ne e]
    exact FD.memOff.mp hw i (disjoint_left.mp ab ((mem_insert.mp hi).resolve_left e))
  have eq : marg Q ∅ x = marg Q ∅ z := by simp [marg_empty]
  rw [eq,← sumMargSet Q (disjoint_empty_right B) z,union_empty,mul_sum]
  exact sum_congr rfl fun w hw => by rw [we w hw]

def avg (M : Net G) (t : Fin n) (A B : Finset (Fin n))
    (x : State n) (g : State n → ℝ) :=
  ∑ z ∈ off (A ∪ B) x, wt M.joint A t x z * marg M.joint B z *
    (marg g (A ∪ B) z / marg M.joint (A ∪ B) z)

def Good (G : Graph (Fin n)) (t : Fin n) (A B X : Finset (Fin n)) :=
  ∀ (M : Net G) (x : State n) (E : Finset (Fin n)), E ⊆ X →
    avg M t A B x (event E x M.joint) =
      marg M.joint {t} x * marg (M.doJoint {t} x) E x

theorem singleAvg (M : Net G) (x : State n) (hy : y ∉ A ∪ B) :
    avg M t A B x (event {y} x M.joint) = score M.joint t y A B x := by
  apply sum_congr rfl
  intro z hz
  rw [ev_marg _ _ _ _ _ (by simpa using FD.memOff.mp hz y hy)]
  rfl

theorem good_start (hg : Acyclic G) (ta : t ∉ A) (ab : Disjoint A B)
    (hy : y ∉ A ∪ B) (hv : ValidB G t y A B) : Good G t A B {y} := by
  intro M x E he
  by_cases h : y ∈ E
  · rw [Subset.antisymm he (singleton_subset_iff.mpr h),singleAvg M x hy,hv]
    rfl
  have e : E = ∅ := eq_empty_of_forall_notMem fun i hi => h (mem_singleton.mp (he hi) ▸ hi)
  have ee : event E x M.joint = M.joint := by funext w; simp [event,e,mem_agree]
  rw [ee,e]
  simp only [avg,div_self (massPos M _ _),mul_one,sumProd _ _ ta ab,FD.total hg]
  rw [marg_empty _ x,M.sum_doJoint hg,mul_one]

/-- Replace one tested variable outside S by its parents. Set its table
to report the chosen parent event with probability 1/2 on the event and
1/4 off it. Subtract the identity for the other tested variables. -/
private theorem good_expand {X : Finset (Fin n)} (hg : Good G t A B X)
    (vt : v ∉ insert t (A ∪ B)) (vx : v ∈ X) (vg : v ∉ G v) :
    Good (under G {v}) t A B (X.erase v ∪ G v) := by
  classical
  intro M x E sub
  let C := E ∩ X.erase v
  let D := E ∩ G v
  have union : C ∪ D = E := by
    ext i
    have h (e : i ∈ E) := mem_union.mp (sub e)
    simp only [C,D,mem_union,mem_inter]; tauto
  have vc : v ∉ C := by simp [C]
  have vd : v ∉ D := by simp [D,vg]
  let val (w : State n) := if w ∈ agree D x then (1/2 : ℝ) else 1/4
  let N : Net G := {
    cpt := fun i w b => if i = v then
      (if b = x v then val w else (1-val w)) else M.cpt i w b
    local_ := by
      intro i w z e
      by_cases h : i = v
      · subst i
        have eq : w ∈ agree D x ↔ z ∈ agree D x := by
          simp only [mem_agree]
          exact forall₂_congr fun j hj => by rw [e _ (mem_inter.mp hj).2]
        simp only [val,eq,ite_true]
      simp only [ite_eq_right h,M.local_ i w z (fun _ hj => e _ (mem_sdiff.mp hj).1)]
    pos := by
      intro i w b
      unfold val
      split_ifs <;> norm_num
      exact M.pos _ _ _
    norm := by
      intro i w
      by_cases h : i = v
      · simp only [h,ite_true]
        have eq : ∀ a : Fin 2, ∑ b : Fin 2, (if b = a then val w else (1-val w)) = 1 := by
          intro a
          rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl <;>
            norm_num [Fin.sum_univ_succ]
        exact eq _
      simp [h,M.norm]
  }
  let f (w : State n) := ∏ j ∈ univ.erase v, M.cpt j w (w j)
  have fix (w : State n) (b : Fin 2) (i : Fin n) :
      M.cpt i (Function.update w v b) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (by simpa using (mem_sdiff.mp hj).2) _ _
  have keep (w : State n) (b : Fin 2) (i : Fin n) :
      N.cpt i (Function.update w v b) = N.cpt i w :=
    by
      by_cases e : i = v
      · subst i
        exact N.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj vg) _ _
      simp only [N,ite_eq_right e,fix]
  have jm (w : State n) (b : Fin 2) : M.joint (Function.update w v b) = M.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),fix,Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [fix,Function.update_of_ne (mem_erase.mp hj).1]
  have jn (w : State n) (b : Fin 2) : N.joint (Function.update w v b) = N.cpt v w b * f w := by
    rw [Model.joint,← mul_prod_erase _ _ (mem_univ v),keep,Function.update_self]
    congr 1
    apply prod_congr rfl
    intro j hj
    have e := (mem_erase.mp hj).1
    rw [keep,Function.update_of_ne e]
    simp [N,e]
  have same (Z : Finset (Fin n)) (hv : v ∉ Z) (z : State n) :
      marg N.joint Z z = marg M.joint Z z := by
    rw [marg_free _ hv,marg_free M.joint hv]
    simp only [jm,jn,← sum_mul,M.norm,N.norm]
  have ev (U : Finset (Fin n)) (hu : v ∉ U) (w : State n) (b : Fin 2) :
      Function.update w v b ∈ agree U x ↔ w ∈ agree U x := by
    simp only [mem_agree]
    exact forall₂_congr fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hu)]

  have trans (P Q : Law (Fin n)) (l : State n → ℝ)
      (pm : ∀ w b, P (Function.update w v b) = M.cpt v w b * l w)
      (qn : ∀ w b, Q (Function.update w v b) = N.cpt v w b * l w)
      (Z : Finset (Fin n)) (hv : v ∉ Z) (z : State n) :
      marg (event (insert v C) x Q) Z z =
        (marg (event E x P) Z z + marg (event C x P) Z z)/4 := by
    rw [marg_free _ hv,marg_free _ hv,marg_free _ hv,← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro w _
    have e (b : Fin 2) : Function.update w v b ∈ agree (insert v C) x ↔
        b = x v ∧ w ∈ agree C x := by
      rw [← ev C vc w b]; simp [mem_agree]
    have ec : w ∈ agree E x ↔ w ∈ agree C x ∧ w ∈ agree D x := by
      rw [← union]; simp [mem_agree,or_imp,forall_and]
    have ve : v ∉ E := by rw [← union]; simp [vc,vd]
    simp only [event,e,ev C vc,ev E ve,ec,pm,qn,ite_and]
    by_cases hc : w ∈ agree C x <;> by_cases hd : w ∈ agree D x <;>
      simp [hc,hd,← sum_mul,M.norm,N,val] <;> ring

  have ht : v ∉ ({t} : Finset (Fin n)) := fun e => vt (singleton_subset_iff.mpr (mem_insert_self t _) e)
  have one := hg N x (insert v C) (insert_subset vx (inter_subset_right.trans (erase_subset _ _)))
  have two := hg (M.lift (show (under G {v}).Sub G from fun _ _ e => (mem_sdiff.mp e).1))
      x C (inter_subset_right.trans (erase_subset _ _))

  change avg M t A B x (event C x M.joint) = marg M.joint {t} x * marg (M.doJoint {t} x) C x at two
  have vs : v ∉ A ∪ B := fun h => vt (mem_insert_of_mem h)
  have va : v ∉ insert t A := fun h => vt (insert_subset_insert _ subset_union_left h)
  have vb : v ∉ B := fun h => vs (mem_union_right _ h)
  have left : avg N t A B x (event (insert v C) x N.joint) =
      (avg M t A B x (event E x M.joint) + avg M t A B x (event C x M.joint))/4 := by
    unfold avg
    rw [← sum_add_distrib,sum_div]
    apply sum_congr rfl
    intro z _

    simp only [wt,same _ va,same _ vb,same _ vs,trans _ _ f jm jn _ vs]
    ring
  let l (w : State n) := if w t = x t then
    ∏ i ∈ (univ \ {t}).erase v, M.cpt i w (w i) else (0:ℝ)
  have mv : v ∈ (univ \ {t} : Finset (Fin n)) := mem_sdiff.mpr ⟨mem_univ _,ht⟩
  have tv : t ≠ v := (show v ≠ t by simpa using ht).symm
  have pm (w : State n) (b : Fin 2) :
      M.doJoint {t} x (Function.update w v b) = M.cpt v w b * l w := by
    simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne tv,l]
    split
    · rw [← mul_prod_erase _ _ mv,fix,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [fix,Function.update_of_ne (ne_of_mem_erase hi)]
    rw [mul_zero]
  have qn (w : State n) (b : Fin 2) :
      N.doJoint {t} x (Function.update w v b) = N.cpt v w b * l w := by
    simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_of_ne tv,l]
    split
    · rw [← mul_prod_erase _ _ mv,keep,Function.update_self]
      congr 1
      refine prod_congr rfl fun i hi => ?_
      rw [keep,Function.update_of_ne (ne_of_mem_erase hi)]
      simp [N,ne_of_mem_erase hi]
    rw [mul_zero]
  have right := trans _ _ l pm qn ∅ (notMem_empty _) x
  simp only [ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty] at right
  rw [left,right,same _ ht,two] at one
  linarith only [one]

private def Front (G : Graph (Fin n)) (U : Finset (Fin n)) (y : Fin n) :=
  U ∩ insert y ((ancestors G (insert y U) \ U).biUnion G)

/-- Repeatedly expand until all remaining tests lie in U. All the
tables in U retain their original parents. -/
private theorem good_front (hG : Acyclic G) (start : Good G t A B {y})
    (su : A ∪ B ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (nt : t ∉ ancestors (under G (A ∪ B)) {y}) :
    ∃ H : Graph (Fin n), Good H t A B (Front G U y) ∧ H.Sub G ∧ (∀ i ∈ U, H i = G i) ∧ ∀ i j, i ∈ G j → i ∉ H j → i ∈ ancestors G {y} ∧ i ∉ U := by
  classical
  obtain ⟨r,hr⟩ := hG
  let X (P : Finset (Fin n)) := insert y (P.biUnion G) \ P
  suffices work : ∀ P : Finset (Fin n), P ⊆ ancestors (under G (A ∪ B)) {y} → Disjoint P U → Good (under G P) t A B (X P) →
      ∃ H : Graph (Fin n), Good H t A B (Front G U y) ∧ H.Sub G ∧ (∀ i ∈ U, H i = G i) ∧ ∀ i j, i ∈ G j → i ∉ H j → i ∈ ancestors G {y} ∧ i ∉ U from
    work ∅ (empty_subset _) (by simp) (by simpa [X] using start)
  intro P
  induction hm : n - P.card using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    intro py pu ok
    by_cases sub : X P ⊆ U
    · have anc : ancestors G (insert y U) ⊆ P ∪ U := by
        have aux (i) (h : i ∈ insert y (P.biUnion G)) : i ∈ P ∪ U :=
          mem_union.mpr (or_iff_not_imp_left.mpr fun n => sub (mem_sdiff.mpr ⟨h,n⟩))
        exact fun i hi => back_prop G _ (fun i => i ∈ P ∪ U)
          (fun j hj => (mem_insert.mp hj).elim (fun e => aux j (mem_insert.mpr (Or.inl e)))
            (mem_union_right _))
          (fun j hj k hk => (mem_union.mp hj).elim (fun m => aux k
            (mem_insert_of_mem (mem_biUnion.mpr ⟨j,m,hk⟩))) (fun m => mem_union_right _ (cl _ m hk))) i hi
      refine ⟨under G P,fun M x E he => ok M x E (he.trans ?_),
        fun _ _ e => (mem_sdiff.mp e).1,?_,?_⟩
      · intro i hi
        obtain ⟨iu,h⟩ := mem_inter.mp hi
        refine mem_sdiff.mpr ⟨?_,disjoint_right.mp pu iu⟩
        rcases mem_insert.mp h with eq|h
        · exact mem_insert.mpr (Or.inl eq)
        obtain ⟨j,hj,e⟩ := mem_biUnion.mp h
        obtain ⟨ja,ju⟩ := mem_sdiff.mp hj
        exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,(mem_union.mp (anc ja)).resolve_right ju,e⟩)
      · intro i hi
        ext j
        exact mem_sdiff.trans (and_iff_left_of_imp (fun e => disjoint_right.mp pu (cl _ hi e)))
      · intro i j e h
        have ip : i ∈ P := by_contra fun n => h (mem_sdiff.mpr ⟨e,n⟩)
        obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp (py ip)
        exact ⟨anc_iff_reaches.mpr ⟨k,hk,reaches_sub (FD.underSub _ _) p⟩,disjoint_left.mp pu ip⟩
    obtain ⟨v,hv,nu⟩ := not_subset.mp sub
    have np := (mem_sdiff.mp hv).2
    have nv : v ∉ (under G P) v := fun e => lt_irrefl _ (hr v v (mem_sdiff.mp e).1)
    have vy : v ∈ ancestors (under G (A ∪ B)) {y} := by
      rcases mem_insert.mp (mem_sdiff.mp hv).1 with rfl|h
      · exact ancSelf _ _ (mem_singleton_self _)
      obtain ⟨j,hj,e⟩ := mem_biUnion.mp h
      exact paClosed _ _ (py hj) (mem_sdiff.mpr ⟨e,fun h => nu (su h)⟩)
    have hnxt := good_expand ok (fun h => (mem_insert.mp h).elim
      (fun e => nt (e ▸ vy)) (fun h => nu (su h))) hv nv
    have smaller : n - (insert v P).card < k := by
      have h := card_le_univ (insert v P)
      rw [Fintype.card_fin,card_insert_of_notMem np] at h
      rw [card_insert_of_notMem np]; omega
    refine ih _ smaller (insert v P) rfl (insert_subset vy py) (disjoint_insert_left.mpr ⟨nu,pu⟩) ?_
    have g : under (under G P) {v} = under G (insert v P) := by
      funext j; ext k; simp [under]; tauto
    have e : (X P).erase v ∪ (under G P) v = X (insert v P) := by
      ext j
      have ne (h : j ∈ G v) : j ≠ v := by rintro rfl; exact lt_irrefl _ (hr _ _ h)
      simp only [X,under,mem_union,mem_erase,mem_sdiff,mem_insert,biUnion_insert]; tauto
    rwa [g,e] at hnxt

-- Averaging out the external treatment gives the independent product
-- of the two block marginals. The right side is polynomial in the tables.
def productScore (P : Law (Fin n)) (y : Fin n) (A B : Finset (Fin n)) (x : State n) :=
  ∑ z ∈ off (A ∪ B) x, marg P A z * marg P B z * cond P {y} (A ∪ B) z

def target (M : Net G) (t y : Fin n) (x : State n) :=
  ∑ u, marg M.joint {t} (Function.update x t u) * M.effect t y (Function.update x t u)

theorem average (ta : t ∉ A) (tb : t ∉ B) (ty : t ≠ y) (hv : ValidB G t y A B)
    (M : Net G) (x : State n) : productScore M.joint y A B x = target M t y x := by
  have eq (u : Fin 2) : score M.joint t y A B (Function.update x t u) =
      ∑ z ∈ off (A ∪ B) x, marg M.joint (insert t A) (Function.update z t u) *
        marg M.joint B z * cond M.joint {y} (A ∪ B) z := by
    rw [score,← OrderedSet.sum_off_update (by simp [ta,tb])]
    refine sum_congr rfl fun z hz => ?_
    have b : marg M.joint B (Function.update z t u) = marg M.joint B z :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi tb) _ _
    rw [wt,Function.update_self,Function.update_idem,b,
      condEq _ (show t ∉ {y} ∪ (A ∪ B) by simp [ty,ta,tb])]
  simp only [target,← hv M,eq]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [← sum_mul,← sum_mul,sum_marg_insert M.joint ta]

theorem targetPoly (M N : Net G) (t y : Fin n) (x : State n) :
    ∃ c, Poly c ∧ ∀ s (hs : 0 ≤ s) (he : s ≤ 1), c s = target (along M N s hs he) t y x := by
  let E (w : State n) (s : ℝ) := marg (fun a : State n =>
    if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0) {y} w
  have ep (w) : Poly (E w) := by
    unfold E marg
    apply sumP _ (fun a s => if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0)
    intro a _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i a (a i)) (N.cpt i a (a i))) (fun _ _ => linear _ _)
    · exact const _
  refine ⟨_,sumP univ (fun u s => marg (line M N s) {t} (Function.update x t u) *
    E (Function.update x t u) s) (fun _ _ => (margPoly M N _ _).mul (ep _)),?_⟩
  intro s hs he
  refine sum_congr rfl fun u _ => ?_
  have d (w) : E w s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]
  rw [d]
  rfl

theorem productPole (hv : ∀ (M : Net G) x, productScore M.joint y A B x = target M t y x)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (A ∪ B) = 0)
    (hn : ∀ z ∈ (off (A ∪ B) (nil (Fin n))).erase (nil _),
      marg (line M N u) (A ∪ B) z ≠ 0) :
    mass (line M N u) A * mass (line M N u) B *
      mass (line M N u) (insert y (A ∪ B)) = 0 := by
  let x := nil (Fin n)
  obtain ⟨c,cp,he⟩ := targetPoly M N t y x
  refine isolateRatio (show x ∈ off (A ∪ B) x by simp [off])
    (fun z s => marg (line M N s) (A ∪ B) z)
    (fun z s => marg (line M N s) A z * marg (line M N s) B z *
      marg (line M N s) (insert y (A ∪ B)) z)
    c u cp (fun _ => margPoly M N _ _)
    (fun _ => ((margPoly M N _ _).mul (margPoly M N _ _)).mul (margPoly M N _ _))
    ?_ (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn
  intro s hs he'
  rw [he s hs he',← hv]
  refine sum_congr rfl fun z _ => ?_
  rw [cond,singleton_union,← mul_div_assoc]
  rfl

def toggle (v : Fin n) (z : State n) : State n :=
  fun i => if i = v then flipBit (z i) else z i

theorem toggleLaw (M : Net G) (v : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (toggle v (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (toggle v z) (if i = v then flipBit u else u)
    local_ := by
      intro i z w e
      have h : M.cpt i (toggle v z) = M.cpt i (toggle v w) :=
        M.local_ _ _ _ fun j hj => by simp [toggle,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (toggle v z)
      by_cases e : i = v
      · rw [Fin.sum_univ_two] at h ⊢
        simpa [e,flipBit,add_comm] using h
      simpa [e] using h }
  refine ⟨N,fun S => ?_⟩
  have iv : Function.Involutive (toggle v) := by
    intro z
    funext i
    by_cases e : i = v <;> simp [toggle,e,flipBit_flipBit]
  let E : State n ≃ State n := ⟨toggle v,toggle v,iv,iv⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv E
  intro z
  have eq : E z = toggle v z := rfl
  rw [eq]
  have same (i) : toggle v z i = toggle v (nil _) i ↔ z i = 0 := by
    by_cases e : i = v
    · simp only [toggle,e,ite_true,nil]
      exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
    simp [toggle,e,nil]
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl

theorem gapModel (hg : Acyclic G) (vs : v ∉ S) {i : Fin n} (hi : i ∈ S)
    (ni : i ∉ U) (bad : ¬ DSep G {v} {i} (S.erase i)) :
    ∃ M : Net G, cond M.joint {v} S (nil _) ≠ cond M.joint {v} U (nil _) := by
  by_contra! he
  apply bad
  apply distinguish hg vs hi (z := toggle i (nil _)) (by simp [toggle,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := toggleLaw M i
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ / mass N.joint _ at e
  rw [hn,hn,hn,hn] at e
  rw [he M,cond,cond,e]
  have eq (W : Finset (Fin n)) (ni : i ∉ W) :
      marg M.joint W (nil _) = marg M.joint W (toggle i (nil _)) :=
    marg_congr _ _ fun j hj => by simp [toggle,ne_of_mem_of_not_mem hj ni]
  rw [eq U ni,eq _ (by simp [ni,ne_of_mem_of_not_mem hi vs])]

theorem genGap (G : Graph (Fin n)) (v : Fin n) (S U : Finset (Fin n)) :
    Generic G (fun M => cond M.joint {v} S (nil _) ≠ cond M.joint {v} U (nil _)) := by
  apply genLaw _ (fun P => mass P ({v} ∪ S) * mass P U - mass P ({v} ∪ U) * mass P S)
  · intro M
    rw [cond,cond,ne_eq,div_eq_div_iff (massPos M _ _) (massPos M _ _),ne_eq,sub_eq_zero]
    rfl
  · exact fun M N => ((massPoly M N _).mul (massPoly M N _)).sub
      ((massPoly M N _).mul (massPoly M N _))

-- Shift a sink table to make precisely one joint assignment have zero
-- mass. The two block marginals and the mass including y stay nonzero
-- there, contradicting the polynomial identity of productPole.
theorem sink_obstruction (hg : Acyclic G) (ha : A.Nonempty) (hb' : B.Nonempty)
    (ab : Disjoint A B) (hS : S = A ∪ B) (ys : y ∉ S)
    (hv : v ∈ S) (ho : ∀ i, v ∉ G i)
    (conn : ∀ i ∈ S, i ≠ v → ¬ DSep G {v} {i} ((S.erase v).erase i))
    (cy : ¬ DSep G {v} {y} (S.erase v))
    (obs : ∀ (M : Net G) x, productScore M.joint y A B x = target M t y x) :
    False := by
  let D := S.erase v
  let W := if v ∈ A then A else B
  have ky := ne_of_mem_of_not_mem hv ys
  have hb : v ∉ D := notMem_erase _ _
  have he : S = insert v D := (insert_erase hv).symm
  have full (i) (hi : i ∈ D) := conn _ (mem_of_mem_erase hi) (ne_of_mem_erase hi)
  have gap : ∃ M : Net G, cond M.joint {v} D (nil _) ≠ cond M.joint {v} (W.erase v) (nil _) := by
    have ex : ∃ i ∈ S, i ∉ W := by
      by_cases av : v ∈ A
      · obtain ⟨i,hi⟩ := hb'
        exact ⟨i,by rw [hS]; exact mem_union_right _ hi,by simpa [W,av] using disjoint_right.mp ab hi⟩
      obtain ⟨i,hi⟩ := ha
      exact ⟨i,by rw [hS]; exact mem_union_left _ hi,by simpa [W,av] using disjoint_left.mp ab hi⟩
    obtain ⟨i,hi,ni⟩ := ex
    have vw : v ∈ W := by
      unfold W
      split
      · assumption
      · next h => exact (mem_union.mp (hS ▸ hv : v ∈ A ∪ B)).resolve_left h
    have h : i ∈ D := mem_erase.mpr ⟨(ne_of_mem_of_not_mem vw ni).symm,hi⟩
    exact gapModel hg hb h (fun p => ni (mem_of_mem_erase p)) (full i h)
  obtain ⟨M₀,hc₀,hd₀⟩ := separate hg hb full cy
  have g : Generic G (fun M => cross M.joint D v y ≠ 0) :=
    genLaw _ (fun P => cross P D v y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany ((off D (nil (Fin n))).erase (nil _)) (Different (G := G) D v)
    (fun _ _ => genDiff _ _ _ _) (fun i hi => ⟨M₀,hd₀ i hi⟩)
  obtain ⟨M,⟨hc,hd⟩,hm⟩ := meet (genAnd g e.1) (genGap G v D (W.erase v)) ⟨M₀,hc₀,hd₀⟩ gap
  let x := nil (Fin n)
  let r := cond M.joint {v} D x
  have er : r = marg M.joint (insert v D) x / marg M.joint D x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (FD.pos _ _ _) (FD.pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := FD.shift M ho r
  have zx : x v = 0 := rfl
  have h₀ : mass (line M N u) S = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : State n) (hz : z ∈ off S x) (hn : z ≠ x) :
      marg (line M N u) S z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z v = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off D x).erase x := by
        refine mem_erase.mpr ⟨hn,FD.memOff.mpr fun i hi => ?_⟩
        by_cases p : i = v
        · subst i; exact e
        · exact FD.memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (FD.pos M _ _) (mul_pos hr (FD.pos M _ _))).ne'

  have nz (L : Finset (Fin n)) (hw : v ∈ L → L = W) : mass (line M N u) L ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases h : v ∈ L
    · have q : marg (line M N u) L x = marg M.joint L x - r * marg M.joint (L.erase v) x := by
        simpa only [insert_erase h,ite_eq_left zx] using hs _ (notMem_erase v L) x
      rw [q,ne_eq,sub_eq_zero]
      intro eq
      apply hm
      change r = _
      rw [← hw h,cond,singleton_union,insert_erase h,eq_div_iff (massPos M _ _)]
      exact eq.symm
    rw [hu _ h]
    exact massPos _ _ _
  have h₂ := nz A (fun h => by simp [W,h])
  have h₃ := nz B (fun h => by simp [W,disjoint_right.mp ab h])
  have hz := productPole obs M N u (by rw [← hS]; exact h₀) (by
    rw [← hS]
    intro z hz
    exact h₁ z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
  rw [← hS] at hz
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ h₃)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y v,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

private theorem swap_prod (P : Law (Fin n)) (x : State n) :
    productScore P y A B x = productScore P y B A x := by
  unfold productScore
  rw [union_comm]
  exact sum_congr rfl fun z _ => by rw [mul_comm (marg P A _)]

private theorem iso_score (hG : Acyclic G) (ya : y ∉ A) (yb : y ∉ B)
    (ab : Disjoint A B) (W : Finset (Fin n))
    (iso : ∀ v ∈ A, v ∉ W → Detached G v)
    (M : Net G) (x : State n) :
    productScore M.joint y A B x = productScore M.joint y (A ∩ W) B x := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    by_cases h : A ⊆ W
    · rw [inter_eq_left.mpr h]
    obtain ⟨v,hv,nw⟩ := not_subset.mp h
    have eq : A.erase v ∩ W = A ∩ W := by
      ext i
      by_cases e : i = v <;> simp [e,nw]
    have vb := disjoint_left.mp ab hv
    have vy := ne_of_mem_of_not_mem hv ya
    rw [← eq,← ih _ (erase_ssubset hv) (fun h => ya (mem_of_mem_erase h))
        (ab.mono_left (erase_subset _ _)) (fun _ h => iso _ (mem_of_mem_erase h))]
    have sep := sepDetached (iso v hv nw) vy.symm
      (show y ∉ A.erase v ∪ B by simp [ya,yb]) (by simp [vb])
    have d (z) : cond M.joint {y} (A ∪ B) z = cond M.joint {y} (A.erase v ∪ B) z := by
      simpa only [singleton_union,← insert_union,insert_erase hv] using markov hG M sep z
    have b (w : State n) (u : Fin 2) :
        marg M.joint B (Function.update w v u) = marg M.joint B w :=
      marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi vb) _ _
    have p (z) : ∑ u : Fin 2, marg M.joint A (Function.update z v u) = marg M.joint (A.erase v) z :=
      by simpa only [insert_erase hv] using sum_marg_insert M.joint (notMem_erase v A) z
    have e : A ∪ B = insert v (A.erase v ∪ B) := by rw [← insert_union,insert_erase hv]
    unfold productScore
    rw [show off (A ∪ B) x = off (insert v (A.erase v ∪ B)) x by rw [← e],
      sum_off_insert (by simp [vb])]
    simp only [d,condEq _ (show v ∉ ({y} : Finset _) ∪ (A.erase v ∪ B) by simp [vy,vb]),
      b,← sum_mul,p]
/-- Connectivity of the families of the ancestral graph, joining a
parent's family to its child's when the parent is outside S. -/
private def Block (G : Graph (Fin n)) (S U : Finset (Fin n)) (x i : Fin n) :=
  ∀ P : Fin n → Prop, P x →
    (∀ c ∈ U, ∀ j ∈ G c, j ∉ S → (P j ↔ P c)) → P i

private def Touch (G : Graph (Fin n)) (S U : Finset (Fin n)) (x i : Fin n) :=
  ∃ c, Block G S U x c ∧ i ∈ insert c (G c)

variable {x c j : Fin n}

private theorem block_self : Block G S U x x := fun _ h _ => h

private theorem block_edge (hc : c ∈ U) (e : j ∈ G c) (nj : j ∉ S) :
    Block G S U x j ↔ Block G S U x c :=
  ⟨fun h P px cl => (cl _ hc _ e nj).mp (h P px cl),
    fun h P px cl => (cl _ hc _ e nj).mpr (h P px cl)⟩

private theorem block_in (xu : x ∈ U) (cl : ∀ i ∈ U, G i ⊆ U) (h : Block G S U x c) :
    c ∈ U := h (· ∈ U) xu (fun _ hc _ e _ => iff_of_true (cl _ hc e) hc)

private theorem block_same (h : Block G S U x c) : Block G S U c i ↔ Block G S U x i := by
  have sym : Block G S U c x := by
    intro P pc cl
    by_contra np
    exact h (fun i => ¬ P i) np (fun a ha b e nb => not_congr (cl _ ha _ e nb)) pc
  exact ⟨fun b P p l => b P (h P p l) l,fun b P p l => b P (sym P p l) l⟩

private theorem block_color {J : Graph (Fin n)} {Z : Finset (Fin n)}
    (zs : Z ⊆ S)
    (eq : ∀ i, Block G S U x i → J i = G i)
    (anc : ∀ i, Block G S U x i → i ∈ ancestors J ({v} ∪ {j} ∪ Z))
    (tv : Touch G S U x v) (tj : Touch G S U x j)
    (vz : v ∉ Z) (jz : j ∉ Z) : ¬ DSep J {v} {j} Z := by
  intro sep
  obtain ⟨P,pv,pj,step⟩ := moral_region J sep
  let Q (k) := ∀ u ∈ insert k (G k), u ∉ Z → P u
  have gen (k) (hk : Block G S U x k) (a) (e : a ∈ insert k (G k)) (na : a ∉ Z)
      (pa : P a) : Q k := by
    intro u hu nu
    rw [← eq _ hk] at e hu
    exact step k (anc _ hk) _ e na _ hu nu pa
  obtain ⟨b,hb,eb⟩ := tv
  obtain ⟨a,ha,ea⟩ := tj
  have qb := gen b hb _ eb vz (pv _ (mem_singleton_self _) vz)
  have qa : Q a := by
    refine ((block_same hb).mpr ha (fun k => Block G S U x k → Q k) (fun _ => qb) ?_) ha
    intro d hd u e ns
    have hl := block_edge (x := x) hd e ns
    have nz : u ∉ Z := fun h => ns (zs h)
    constructor
    · intro q l
      have lu := hl.mpr l
      exact gen _ l _ (mem_insert_of_mem e) nz (q lu _ (mem_insert_self _ _) nz)
    · intro q lu
      exact gen _ lu _ (mem_insert_self _ _) nz (q (hl.mp lu) _ (mem_insert_of_mem e) nz)
  exact pj _ (mem_singleton_self _) jz (qa _ ea jz)

/-- Keep only tables in the chosen component. Variables outside its
families become isolated and can be summed out. A last table in the
component then gives the sink required by the pole argument. -/
private theorem mono_block {H : Graph (Fin n)} {X : Finset (Fin n)}
    (hG : Acyclic G) (ta : t ∉ A) (tb : t ∉ B) (tx : t ≠ x) (ab : Disjoint A B)
    (hs : S = A ∪ B) (hu : U = ancestors G S)
    (good : Good H t A B X) (eq : ∀ i ∈ U, H i = G i)
    (xx : x ∈ X) (xu : x ∈ U) (xs : x ∉ S)
    (ha : ∃ a ∈ A, Touch G S U x a) (hb : ∃ b ∈ B, Touch G S U x b) : False := by
  classical
  let L := Block G S U x
  let W := univ.filter (Touch G S U x)
  let J : Graph (Fin n) := fun c => if L c then G c else ∅
  let A' := A ∩ W
  let B' := B ∩ W
  let S' := A' ∪ B'
  have sub : S' ⊆ S := by
    rw [hs]
    exact union_subset_union inter_subset_left inter_subset_left
  have cl : ∀ i ∈ U, G i ⊆ U := by
    rw [hu]; exact fun _ hi _ hj => paClosed _ _ hi hj
  have lu (i) (h : L i) := block_in xu cl h
  have jl (i) (h : L i) : J i = G i := ite_eq_left h
  have js : J.Sub H := by
    intro i
    by_cases hi : L i
    · rw [jl i hi,eq i (lu i hi)]
    simp [J,hi]
  obtain ⟨r,hr⟩ := hG
  have ac : Acyclic J := ⟨r,fun i j e => hr _ _ (by
    by_cases hi : L i
    · rwa [jl i hi] at e
    simp [J,hi] at e)⟩
  have anc (i) (h : L i) : i ∈ ancestors J S' := by
    have ii := lu i h
    rw [hu] at ii
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp ii
    have first (d) (hd : L d) (ds : d ∈ S) : d ∈ ancestors J S' := by
      have dw : d ∈ W := mem_filter.mpr ⟨mem_univ _,d,hd,mem_insert_self _ _⟩
      apply ancSelf
      rw [hs] at ds
      simp only [S',A',B',mem_union,mem_inter] at ds ⊢
      tauto
    clear ii
    revert h
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun h => first _ h hk
    | @head i j e p ih =>
      intro h
      by_cases is : i ∈ S
      · exact first _ h is
      have ju : j ∈ U := by rw [hu]; exact anc_iff_reaches.mpr ⟨k,hk,p⟩
      have lj := (block_edge ju e is).mp h
      exact paClosed J _ (ih lj) (by rw [jl _ lj]; exact e)
  obtain ⟨v,hv,mx⟩ := (univ.filter L).exists_max_image r
    ⟨x,mem_filter.mpr ⟨mem_univ _,block_self⟩⟩
  have lv := (mem_filter.mp hv).2
  have sink (i) : v ∉ J i := by
    by_cases hi : L i
    · rw [jl i hi]
      exact fun e => (not_lt_of_ge (mx i (mem_filter.mpr ⟨mem_univ _,hi⟩))) (hr _ _ e)
    simp [J,hi]
  have vs : v ∈ S' := by
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp (anc _ lv)
    rcases p.cases_head with rfl | ⟨j,e,_⟩
    · exact hk
    exact (sink j e).elim
  have tv : Touch G S U x v := ⟨v,lv,mem_insert_self _ _⟩
  have nx : x ∉ S' := fun h => xs (sub h)
  have xa : x ∉ A := fun h => xs (by rw [hs]; simp [h])
  have xb : x ∉ B := fun h => xs (by rw [hs]; simp [h])
  have iso (i) (ni : i ∉ W) : J i = ∅ ∧ ∀ j, i ∉ J j := by
    have ne : ¬ Touch G S U x i := fun e => ni (mem_filter.mpr ⟨mem_univ _,e⟩)
    refine ⟨ite_eq_right (fun h => ne ⟨i,h,mem_insert_self _ _⟩),?_⟩
    intro j
    by_cases hj : L j
    · rw [jl j hj]
      exact fun e => ne ⟨j,hj,mem_insert_of_mem e⟩
    simp [J,hj]
  obtain ⟨a,ha,wa⟩ := ha
  obtain ⟨b,hb,wb⟩ := hb
  refine sink_obstruction (G := J) (A := A') (B := B') (t := t) (y := x) ac
    ⟨a,mem_inter.mpr ⟨ha,mem_filter.mpr ⟨mem_univ _,wa⟩⟩⟩
    ⟨b,mem_inter.mpr ⟨hb,mem_filter.mpr ⟨mem_univ _,wb⟩⟩⟩
    (ab.mono inter_subset_left inter_subset_left)

    rfl nx vs sink ?_ ?_ ?_
  · intro j hj jv
    have jw : j ∈ W := (mem_union.mp hj).elim (fun h => (mem_inter.mp h).2)
      (fun h => (mem_inter.mp h).2)
    have js' : j ∈ S' := hj
    refine block_color ((erase_subset _ _).trans ((erase_subset _ _).trans sub))
      jl ?_ tv (mem_filter.mp jw).2 (by simp) (by simp)
    intro i hi
    rw [union_assoc,singleton_union j,insert_erase (mem_erase.mpr ⟨jv,js'⟩),
      singleton_union,insert_erase vs]
    exact anc i hi
  · refine block_color ((erase_subset _ _).trans sub) jl ?_ tv
      ⟨x,block_self,mem_insert_self _ _⟩ (by simp) (fun h => nx (mem_of_mem_erase h))
    intro i hi
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp (anc _ hi)
    apply anc_iff_reaches.mpr
    exact ⟨k,by
      by_cases e : k = v
      · simp [e]
      exact mem_union_right _ (mem_erase.mpr ⟨e,hk⟩),p⟩

  · have ok : ValidB J t x A B := by
      intro M z
      have e := good (M.lift js) z {x} (singleton_subset_iff.mpr xx)
      rw [singleAvg _ _ (by simp [xa,xb])] at e
      exact e
    intro M z
    have e := average ta tb tx ok M z
    rw [iso_score ac xa xb ab W (fun i _ => iso i),swap_prod,
      iso_score ac xb (fun h => xa (mem_inter.mp h).1) (ab.symm.mono_right inter_subset_left) W
        (fun i _ => iso i),swap_prod] at e
    exact e
private noncomputable def Side (G : Graph (Fin n)) (S U F A : Finset (Fin n)) : Finset (Fin n) := by
  classical
  exact F.filter (fun x => x ∈ A ∨ (x ∉ S ∧ ∃ a ∈ A, Touch G S U x a))

private theorem side_mem {T : Finset (Fin n)} :
    x ∈ Side G S U T A ↔ x ∈ T ∧ (x ∈ A ∨ (x ∉ S ∧ ∃ a ∈ A, Touch G S U x a)) := by
  classical
  exact mem_filter

private def Active (G : Graph (Fin n)) (S U X : Finset (Fin n)) (i : Fin n) :=
  ∃ x ∈ X, x ∉ S ∧ Block G S U x i

private theorem active_edge (hc : c ∈ U) (e : j ∈ G c) (nj : j ∉ S) :
    Active G S U X j ↔ Active G S U X c := by
  unfold Active
  exact exists_congr fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => block_edge hc e nj

private theorem active_family (hc : c ∈ U) (e : j ∈ insert c (G c)) (nj : j ∉ S) :
    Active G S U X j ↔ Active G S U X c := by
  rcases mem_insert.mp e with rfl|e
  · rfl
  exact active_edge hc e nj

private theorem anc_subset (cl : ∀ i ∈ U, G i ⊆ U) (su : S ⊆ U) :
    ancestors G S ⊆ U := fun _ hi =>
  back_prop G S (· ∈ U) (fun _ h => su h) (fun i h _ e => cl i h e) _ hi

private theorem separates_full {H : Graph (Fin n)} {T : Finset (Fin n)}
    (hs : S = A ∪ B) (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (eq : ∀ i ∈ U, H i = G i) (ab : Disjoint A B)
    (tu : T ⊆ U)
    (mono : ∀ x ∈ T, x ∉ S → (∃ a ∈ A, Touch G S U x a) →
      (∃ b ∈ B, Touch G S U x b) → False)
    (other : Z ⊆ Side G S U T B) :
    DSep H (Side G S U T A) (B ∪ Z) A := by
  classical
  let X := Side G S U T A
  let P (i) := i ∈ A ∨ (i ∉ S ∧ Active G S U X i)
  have bs (i) (hi : i ∈ B) : i ∈ S := by simp [hs,hi]
  have sa (i) (hi : i ∈ A) : i ∈ S := by simp [hs,hi]
  have bad (i) (hi : i ∈ B) : ¬ P i := fun h => h.elim
    (fun ha => disjoint_left.mp ab ha hi) (fun h => h.1 (bs i hi))
  apply sep_coloring P
  · intro i hi
    rcases (side_mem.mp hi).2 with h|h
    · exact Or.inl h
    exact Or.inr ⟨h.1,i,hi,h.1,block_self⟩
  · intro i hi
    rcases mem_union.mp hi with h|h
    · exact bad i h
    obtain ⟨it,hb|⟨ns,b,hb,e⟩⟩ := side_mem.mp (other h)
    · exact bad i hb
    intro hp
    obtain ⟨_,x,hx,nx,l⟩ := hp.resolve_left (fun ha => ns (sa i ha))
    obtain ⟨xt,q⟩ := side_mem.mp hx
    obtain ⟨d,ld,ed⟩ := e
    exact mono x xt nx ((q.resolve_left fun ha => nx (sa _ ha)).2)
      ⟨b,hb,d,(block_same l).mp ld,ed⟩
  have sub : ancestors H (X ∪ (B ∪ Z) ∪ A) ⊆ U := by
    apply anc_subset (fun i hi => by rw [eq _ hi]; exact cl _ hi)
    intro i hi
    simp only [mem_union] at hi
    rcases hi with (h|h|h)|h
    · exact tu (side_mem.mp h).1
    · exact su (bs _ h)
    · exact tu (side_mem.mp (other h)).1
    exact su (sa _ h)
  intro c hc
  have cu := sub hc
  rw [eq c cu]
  have one (j) (e : j ∈ insert c (G c)) (nj : j ∉ A) :
      P j ↔ Active G S U X c := by
    have na : j ∉ A := nj
    constructor
    · intro p
      obtain ⟨ns,q⟩ := p.resolve_left na
      exact (active_family cu e ns).mp q
    intro ac
    have ns : j ∉ S := by
      intro js
      rw [hs] at js
      have jb := (mem_union.mp js).resolve_left na
      obtain ⟨x,hx,nx,l⟩ := ac
      obtain ⟨xt,q⟩ := side_mem.mp hx
      exact mono x xt nx ((q.resolve_left fun ha => nx (sa _ ha)).2) ⟨j,jb,c,l,e⟩
    exact Or.inr ⟨ns,(active_family cu e ns).mpr ac⟩
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

/-- If a variable is connected to y given the rest of S, it either
belongs to the boundary or occurs in a family joined to the boundary
through variables outside S. -/
private theorem covered (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (ys : y ∉ S) (ha : a ∈ S) (conn : ¬ DSep G {y} {a} (S.erase a)) :
    a ∈ Front G U y ∨ ∃ x ∈ Front G U y, x ∉ S ∧ Touch G S U x a := by
  classical
  by_contra! hn
  let T := Front G U y
  let P (i) := i ∉ S ∧ (i ∉ U ∨ Active G S U T i)
  have front (i) (hi : i ∈ T) : P i ∨ i ∈ S := by
    by_cases h : i ∈ S
    · exact Or.inr h
    exact Or.inl ⟨h,Or.inr ⟨i,hi,h,block_self⟩⟩
  apply conn
  apply sep_coloring P
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    refine ⟨ys,or_iff_not_imp_left.mpr fun h => ?_⟩
    exact ⟨i,mem_inter.mpr ⟨not_not.mp h,mem_insert_self _ _⟩,ys,block_self⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => h.1 ha
  rw [union_assoc,singleton_union a,insert_erase ha,singleton_union]
  intro c hc
  by_cases cu : c ∈ U
  · have one (i) (e : i ∈ insert c (G c)) (ni : i ∉ S.erase a) :
        P i ↔ Active G S U T c := by
      have iu : i ∈ U := (insert_subset cu (cl c cu)) e
      constructor
      · intro p
        exact (active_family cu e p.1).mp (p.2.resolve_left (not_not.mpr iu))
      intro ac
      have ns : i ∉ S := by
        intro is
        have ia : i = a := by_contra fun h => ni (mem_erase.mpr ⟨h,is⟩)
        obtain ⟨x,hx,nx,l⟩ := ac
        exact hn.2 x hx nx ⟨c,l,ia ▸ e⟩
      exact ⟨ns,Or.inr ((active_family cu e ns).mpr ac)⟩
    exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm
  have cv : c ∈ ancestors G (insert y U) := by
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨j,insert_subset_insert _ su hj,p⟩
  have one (i) (e : i ∈ insert c (G c)) (ni : i ∉ S.erase a) : P i := by
    by_cases iu : i ∈ U
    case neg => exact ⟨fun h => iu (su h),Or.inl iu⟩
    have it : i ∈ T := mem_inter.mpr ⟨iu,mem_insert_of_mem (mem_biUnion.mpr
      ⟨c,mem_sdiff.mpr ⟨cv,cu⟩,(mem_insert.mp e).resolve_left (ne_of_mem_of_not_mem iu cu)⟩)⟩
    exact (front i it).resolve_right fun h => ni (mem_erase.mpr
      ⟨fun eq => hn.1 (eq ▸ it),h⟩)
  exact fun i hi ni j hj nj => iff_of_true (one i hi ni) (one j hj nj)

private def Covers (G : Graph (Fin n)) (S U X A : Finset (Fin n)) :=
  ∀ a ∈ A, a ∈ X ∨ ∃ x ∈ X, x ∉ S ∧ Touch G S U x a

private theorem cover_side (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (ys : y ∉ S) (sa : A ⊆ S)
    (conn : ∀ a ∈ A, ¬ DSep G {y} {a} (S.erase a)) :
    Covers G S U (Side G S U (Front G U y) A) A := by
  intro a ha
  rcases covered su cl ys (sa ha) (conn a ha) with h|⟨i,hi,ni,e⟩
  · exact Or.inl (side_mem.mpr ⟨h,Or.inl ha⟩)
  exact Or.inr ⟨i,side_mem.mpr ⟨hi,Or.inr ⟨ni,a,ha,e⟩⟩,ni,e⟩

private theorem sink_side (hs : S = A ∪ B) (su : S ⊆ U)
    (cl : ∀ i ∈ U, G i ⊆ U) (ab : Disjoint A B)
    (cov : Covers G S U X A) (xu : X ⊆ U)
    (mono : ∀ x ∈ X, x ∉ S → ∀ b ∈ B, ¬ Touch G S U x b)
    (ha : a ∈ A) (sink : ∀ c ∈ U, a ∉ G c)
    (link : ¬ DSep G B {a} (A \ {a})) : a ∈ X := by
  rcases cov a ha with h|⟨x,hx,nx,c,l,e⟩
  · exact h
  exfalso
  apply link
  apply DSep.symm
  have cu := block_in (xu hx) cl l
  have ac := (mem_insert.mp e).resolve_right (sink c cu)
  subst c
  let P (i) := i ∉ B ∧ Active G S U X i
  apply sep_coloring P
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨disjoint_left.mp ab ha,x,hx,nx,l⟩
  · exact fun i hi h => h.1 hi
  have eq : {a} ∪ B ∪ (A \ {a}) = S := by
    rw [hs]
    ext i
    by_cases h : i = a <;> simp [h,ha]
    tauto
  rw [eq]
  intro d hd
  have du := anc_subset cl su hd
  have one (i) (e : i ∈ insert d (G d)) (ni : i ∉ (A \ {a})) :
      P i ↔ Active G S U X d := by
    have aux (nb : i ∉ B) : Active G S U X i ↔ Active G S U X d := by
      by_cases ns : i ∈ S
      · have ia : i = a := by
          by_contra ne
          simp only [hs,mem_union] at ns
          simp only [mem_sdiff,mem_singleton] at ni
          tauto
        have id := (mem_insert.mp e).resolve_right (by rw [ia]; exact sink d du)
        rw [id]
      exact active_family du e ns
    constructor
    · exact fun p => (aux p.1).mp p.2
    intro ad
    have nb : i ∉ B := by
      obtain ⟨j,hj,nj,lj⟩ := ad
      exact fun ib => mono j hj nj i ib ⟨d,lj,e⟩
    exact ⟨nb,(aux nb).mpr ad⟩
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

private theorem smaller_sep {W : Finset (Fin n)} (h : DSep G X Z S)
    (ux : U ⊆ X) (wz : W ⊆ Z) (uw : Disjoint U W) :
    DSep G U W S := by
  obtain ⟨P,px,pz,e⟩ := moral_region _ h
  have ss : ancestors G (U ∪ W ∪ S) ⊆ ancestors G (X ∪ Z ∪ S) :=
    anc_subset (fun _ h => paClosed _ _ h)
      ((union_subset_union (union_subset_union ux wz) Subset.rfl).trans (ancSelf _ _))
  apply sep_coloring (fun i => if i ∈ S then i ∈ U else P i)
  · intro i hi
    split
    · exact hi
    · exact px _ (ux hi) (by assumption)
  · intro i hi
    split
    · exact disjoint_right.mp uw hi
    · exact pz _ (wz hi) (by assumption)
  intro c hc i hi ni j hj nj
  simp only [ni,nj,ite_false]
  exact ⟨e _ (ss hc) _ hi ni _ hj nj,e _ (ss hc) _ hj nj _ hi ni⟩

theorem action_sink (M : Net G) (sink : ∀ i, t ∉ G i) (nt : t ∉ A) (x : State n) :
    marg (M.doJoint {t} x) A x = marg M.joint A x := by
  rw [marg_free _ nt,marg_free M.joint nt]
  refine sum_congr rfl fun w _ => ?_
  let q := ∏ i ∈ univ.erase t, M.cpt i w (w i)
  have e (b : Fin 2) (i) : M.cpt i (Function.update w t b) = M.cpt i w :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (sink i)) _ _
  have p (b : Fin 2) : (∏ i ∈ univ.erase t, M.cpt i (Function.update w t b)
      (Function.update w t b i)) = q :=
    prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
  have z (b : Fin 2) : M.joint (Function.update w t b) = M.cpt t w b * q := by
    rw [decomp M t,e,p,Function.update_self]
  simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_self,← erase_eq,p,z,
    ← sum_mul,M.norm,one_mul]
  simp

private theorem ev_zero (P : State n → ℝ) (x z : State n)
    (h : ¬ ∀ i ∈ X, i ∈ S → z i = x i) : marg (event X x P) S z = 0 := by
  rw [marg_eq_agree]
  apply sum_eq_zero
  intro w hw
  exact ite_eq_right fun h' => h fun i hi si =>
    (mem_agree.mp hw i si).symm.trans (mem_agree.mp h' i hi)

private theorem ev_product (hG : Acyclic G) (M : Net G) (x z : State n)
    (hS : S = A ∪ B) (ab : Disjoint X B) (ba : Disjoint Z A)
    (sx : DSep G X (B ∪ Z) (A)) (sz : DSep G Z A (B)) :
    marg (event (X ∪ Z) x M.joint) S z / marg M.joint S z =
      marg (event X x M.joint) (A) z / marg M.joint (A) z *
      (marg (event Z x M.joint) (B) z / marg M.joint (B) z) := by
  by_cases ha : ∀ i ∈ X, i ∈ A → z i = x i
  case neg =>
    rw [ev_zero M.joint x z ha,ev_zero (X := X ∪ Z) (S := S) M.joint x z
      (fun h => ha fun i hi m => h i (mem_union_left _ hi) (by
        rw [hS]; simp only [mem_union] at *; tauto)),zero_div,zero_div,zero_mul]
  by_cases hb : ∀ i ∈ Z, i ∈ B → z i = x i
  case neg =>
    rw [ev_zero M.joint x z hb,ev_zero (X := X ∪ Z) (S := S) M.joint x z
      (fun h => hb fun i hi m => h i (mem_union_right _ hi) (by
        rw [hS]; simp only [mem_union] at *; tauto)),zero_div,zero_div,mul_zero]
  let u (i : Fin n) := if i ∈ X ∪ Z then x i else z i
  have eu (i) (hi : i ∈ X ∪ Z) : u i = x i := ite_eq_left hi
  have us (i) (hi : i ∈ S) : u i = z i := by
    unfold u; split
    next h =>
      symm
      rw [hS] at hi
      rcases mem_union.mp h with h|h
      · apply ha _ h
        have := disjoint_left.mp ab h
        simp only [mem_union] at hi ⊢; tauto
      apply hb _ h
      have := disjoint_left.mp ba h
      simp only [mem_union] at hi ⊢; tauto
    rfl
  have ez (E D : Finset (Fin n)) (he : E ⊆ X ∪ Z) (hd : D ⊆ S) :
      marg (event E x M.joint) D z / marg M.joint D z = cond M.joint E D u := by
    have du (i) (hi : i ∈ D) := (us _ (hd hi)).symm
    rw [marg_congr _ _ du, marg_congr M.joint _ du, ev_marg _ _ _ _ _ (fun i hi => eu i (he hi))]
    rfl
  rw [ez _ _ Subset.rfl Subset.rfl,
    ez _ _ subset_union_left (by rw [hS]; exact subset_union_left),
    ez _ _ subset_union_right (by rw [hS]; exact subset_union_right)]
  rw [← markov hG M sx u,← markov hG M sz u,
    show B ∪ Z ∪ A = Z ∪ S by rw [hS]; ext; simp; tauto,
    show A ∪ B = S by rw [hS]]
  simp only [cond,union_assoc]
  rw [div_mul_div_cancel₀ (massPos M _ _)]

-- Since the first side is separated from t given A, the ratio of
-- event mass to marginal mass on this side can use the external t.
private theorem ev_first (hg : Acyclic G) (M : Net G) (x z : State n)
    (ta : t ∉ A) (tx : t ∉ X) (sx : DSep G X {t} A) :
    marg (event X x M.joint) A z / marg M.joint A z =
      wt (event X x M.joint) A t x z / wt M.joint A t x z := by
  let w := Function.update z t (x t)
  have wa (i) (hi : i ∈ A) : w i = z i := Function.update_of_ne (ne_of_mem_of_not_mem hi ta) _ _
  unfold wt
  by_cases h : ∀ i ∈ X, i ∈ A → z i = x i
  case neg =>
    rw [ev_zero _ _ _ h,ev_zero (X := X) (S := insert t A) M.joint x w
      (fun e => h fun i hi ha => (wa _ ha).symm.trans (e _ hi (mem_insert_of_mem ha))),
      zero_div,zero_div]
  let u (i : Fin n) := if i ∈ X then x i else w i
  have ux (i) (hi : i ∈ X) : u i = x i := ite_eq_left hi
  have uw (i) (hi : i ∈ insert t A) : w i = u i := by
    unfold u
    split
    · next e =>
      have ia := (mem_insert.mp hi).resolve_left (ne_of_mem_of_not_mem e tx)
      exact (wa _ ia).trans (h _ e ia)
    rfl
  have zu (i) (hi : i ∈ A) : z i = u i := (wa _ hi).symm.trans (uw _ (mem_insert_of_mem hi))
  rw [marg_congr _ _ zu,marg_congr M.joint _ zu,marg_congr _ _ uw,marg_congr M.joint _ uw,
    ev_marg _ _ _ _ _ ux,ev_marg _ _ _ _ _ ux]
  simpa only [cond,singleton_union] using (markov hg M sx u).symm

private theorem boundary_eq (hg : Acyclic G) (good : Good G t A B U)
    (ta : t ∉ A) (st : DSep G X {t} A) (tx : t ∉ X) (ab : Disjoint A B)
    (xs : X ⊆ U) (zs : Z ⊆ U) (zt : t ∉ Z)
    (xb : Disjoint X B) (za : Disjoint Z A)
    (sx : DSep G X (B ∪ Z) A) (sz : DSep G Z A B)
    (M : Net (under G {t})) (x : State n) :
    marg M.joint (X ∪ {t}) x * marg M.joint Z x =
      marg M.joint {t} x * marg M.joint (X ∪ Z) x := by
  let N := M.lift (FD.underSub _ _)
  have h := good N x (X ∪ Z) (union_subset xs zs)
  have q : avg N t A B x (event (X ∪ Z) x N.joint) =
      marg N.joint (X ∪ {t}) x * marg N.joint Z x := by
    have prod := sumProd (event X x N.joint) (event Z x N.joint) ta ab x
    rw [ev_marg _ _ _ _ _ (fun _ _ => rfl),ev_marg _ _ _ _ _ (fun _ _ => rfl),union_empty] at prod
    rw [← prod]
    refine sum_congr rfl fun z _ => ?_
    rw [ev_product hg N x z rfl xb za sx sz,ev_first hg N x z ta tx st,mul_mul_mul_comm,
      mul_div_cancel₀ _ (show wt N.joint A t x z ≠ 0 from massPos N _ _),
      mul_div_cancel₀ _ (massPos N _ _)]
  rw [q] at h
  exact h.trans (congrArg (marg M.joint {t} x * ·)
    (action_sink M (by simp [under]) (by simp [tx,zt]) x))

-- Taking Z empty in boundary_eq first gives independence from t.
-- Keeping one variable on each side then gives the remaining pairs.
private theorem independent (hg : Acyclic G) (good : Good G t A B U)
    (ta : t ∉ A) (st : DSep G X {t} A) (tx : t ∉ X) (ab : Disjoint A B)
    (xs : X ⊆ U) (zs : Z ⊆ U) (zt : t ∉ Z)
    (xb : Disjoint X B) (za : Disjoint Z A) (xz : Disjoint X Z)
    (sx : DSep G X (B ∪ Z) A) (sz : DSep G Z A B) :
    DSep (under G {t}) X (insert t Z) ∅ := by
  have ac := acyclic_subgraph hg (FD.underSub G {t})
  apply complete ac
  intro i hi j hj M
  let x := nil (Fin n)
  have iu := singleton_subset_iff.mpr hi
  have iz := xb.mono_left iu
  have q (W : Finset (Fin n)) (hw : W ⊆ Z) :
      marg M.joint ({i} ∪ {t}) x * marg M.joint W x =
        marg M.joint {t} x * marg M.joint ({i} ∪ W) x :=
    boundary_eq hg good ta (smaller_sep st iu Subset.rfl (by simp [show i ≠ t from ne_of_mem_of_not_mem hi tx])) (fun h => tx (iu h)) ab (iu.trans xs) (hw.trans zs) (fun h => zt (hw h)) iz
      (za.mono_left hw)
      (smaller_sep sx iu (union_subset_union Subset.rfl hw)
        (disjoint_union_right.mpr ⟨iz,xz.mono iu hw⟩))
      (smaller_sep sz hw Subset.rfl (za.mono_left hw)) M x
  have it := q ∅ (empty_subset _)
  rw [FD.total ac,mul_one,union_empty] at it
  rw [cross,insert_empty_eq,insert_empty_eq,sub_eq_zero]
  change marg M.joint (insert i {j}) x * marg M.joint ∅ x =
    marg M.joint {i} x * marg M.joint {j} x
  rw [FD.total ac,mul_one,← singleton_union]
  rcases mem_insert.mp hj with rfl|hj
  · rw [it,mul_comm]
  have p := q {j} (singleton_subset_iff.mpr hj)
  rw [it,mul_assoc] at p
  exact (mul_left_cancel₀ (massPos M _ _) p).symm

variable {p i b : Fin n}

private theorem backReach (cl : ∀ i ∈ U, G i ⊆ U)
    (p : Reaches G i j) (h : j ∈ U) : i ∈ U := by
  induction p with
  | refl => exact h
  | tail q e ih => exact ih (cl _ h e)

private theorem front_path (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (hx : x ∈ Front G U y) (nx : x ∉ S) : Reaches (under G S) x y := by
  rcases mem_insert.mp (mem_inter.mp hx).2 with rfl|h
  · exact .refl
  obtain ⟨d,hd,e⟩ := mem_biUnion.mp h
  obtain ⟨ad,nd⟩ := mem_sdiff.mp hd
  obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp ad
  have ky := (mem_insert.mp hk).resolve_right (fun ku => nd (backReach cl q ku))
  subst k
  refine Relation.ReflTransGen.head (mem_sdiff.mpr ⟨e,nx⟩) ?_
  clear e ad hk hx h hd
  induction q with
  | refl => exact .refl
  | tail q e ih =>
    exact ih.tail (mem_sdiff.mpr ⟨e,fun h => nd (backReach cl q (su h))⟩)

private theorem active_in (xu : X ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (h : Active G S U X i) : i ∈ U := by
  obtain ⟨x,hx,_,l⟩ := h
  exact block_in (xu hx) cl l

/-- The one-set obstruction can be used on a whole component if none of
its families mentions B. All its vertices still lead to A after detaching B. -/
private theorem no_bridge (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hs : S = R 2 ∪ R 3) (hu : U = ancestors G S)
    (xf : X ⊆ Front G U y)
    (mono : ∀ x ∈ X, x ∉ S → ∀ b ∈ R 3, ¬ Touch G S U x b)
    (ip : Active G S U X p) (np : p ∉ S)
    (pt : Reaches (under (detachSet G (R 3)) (R 2)) p t) : False := by
  obtain ⟨x,hx,nx,l⟩ := ip
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := apart hr
  have su : S ⊆ U := hu.symm ▸ ancSelf G S
  have cl (i) (hi : i ∈ U) : G i ⊆ U := by
    rw [hu] at hi ⊢
    exact fun _ e => paClosed _ _ hi e
  let J := detachSet G (R 3)
  let L := Block G S U x
  have nb (c) (lc : L c) (i) (e : i ∈ insert c (G c)) : i ∉ R 3 :=
    fun h => mono _ hx nx i h ⟨c,lc,e⟩
  have eq (c) (lc : L c) : J c = G c := by
    have h := nb _ lc c (mem_insert_self _ _)
    simp only [J,detachSet,under,bar,ite_eq_right h]
    exact sdiff_eq_self_of_disjoint (disjoint_left.mpr fun i e => nb _ lc _ (mem_insert_of_mem e))
  have anc (i) (li : L i) : i ∈ ancestors J (R 2) := by
    have iu := block_in (mem_inter.mp (xf hx)).1 cl li
    rw [hu] at iu
    obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp iu
    clear iu
    revert li
    induction q using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro lk
      rw [hs] at hk
      exact ancSelf _ _ ((mem_union.mp hk).resolve_right (nb _ lk _ (mem_insert_self _ _)))
    | @head i j e q ih =>
      intro li
      by_cases is : i ∈ S
      · rw [hs] at is
        exact ancSelf _ _ ((mem_union.mp is).resolve_right (nb _ li _ (mem_insert_self _ _)))
      have ju : j ∈ U := by rw [hu]; exact anc_iff_reaches.mpr ⟨k,hk,q⟩
      have lj := (block_edge ju e is).mp li
      exact paClosed _ _ (ih lj) (by rw [eq j lj]; exact e)
  have xy : Reaches (under J (R 2)) x y := by
    have q := front_path su cl (xf hx) nx
    have h (i) (ni : i ∉ R 3) (q : Reaches (under G S) x i) :
        Reaches (under J (R 2)) x i := by
      induction q with
      | refl => exact .refl
      | @tail i j q e ih =>
        obtain ⟨e,ni'⟩ := mem_sdiff.mp e
        rw [hs,mem_union,not_or] at ni'
        exact (ih ni'.2).tail (mem_sdiff.mpr
          ⟨mem_sdiff.mpr ⟨by simpa [bar,ni] using e,ni'.2⟩,ni'.1⟩)
    exact h _ yb q
  obtain ⟨br,vr⟩ := valid_after_detaching_B hG hr hv
  apply OneSet.no_color_bridge br vr (p := p) (u := x)
    (anc_iff_reaches.mpr ⟨t,mem_singleton_self _,pt⟩) (anc _ l) xy
  intro P pp closed
  let Q (c) := L c → ∀ j ∈ insert c (G c), j ∉ S → P j
  have gen (c) (lc : L c) (i) (hi : i ∈ insert c (G c)) (ni : i ∉ S)
      (pi : P i) : Q c := by
    intro _ j hj nj
    rw [← eq _ lc] at hi hj
    exact (closed c (anc _ lc) _ hi (fun h => ni (by rw [hs]; exact mem_union_left _ h))
      _ hj (fun h => nj (by rw [hs]; exact mem_union_left _ h))).mp pi
  have qp := gen _ l _ (mem_insert_self _ _) np pp
  have qx : Q x := by
    apply ((block_same l).mpr block_self) Q qp
    intro d hd k e nk
    have hl := block_edge (x := x) hd e nk
    constructor
    · intro q ld
      exact gen _ ld _ (mem_insert_of_mem e) nk
        (q (hl.mpr ld) _ (mem_insert_self _ _) nk) ld
    · intro q lk
      exact gen _ lk _ (mem_insert_self _ _) nk
        (q (hl.mp lk) _ (mem_insert_of_mem e) nk) lk
  exact qx block_self x (mem_insert_self _ _) nx

/-- The treatment cannot lie in an A-side boundary component or
receive a directed path from it outside the ancestral set. -/
private theorem blocker (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hs : S = R 2 ∪ R 3) (hu : U = ancestors G S)
    (xf : X ⊆ Front G U y)
    (mono : ∀ x ∈ X, x ∉ S → ∀ b ∈ R 3, ¬ Touch G S U x b) :
    ¬ Active G S U X t ∧
    ∀ i, Active G S U X i → i ∉ S → ∀ c, c ∉ U → Reaches G c t → i ∉ G c := by
  have su : S ⊆ U := hu.symm ▸ ancSelf G S
  have cl (i) (hi : i ∈ U) : G i ⊆ U := by
    rw [hu] at hi ⊢
    exact fun _ e => paClosed _ _ hi e
  have ts : t ∉ S := by simp [hs,(apart hr).2.1,(apart hr).2.2.1]
  let J := under (detachSet G (R 3)) (R 2)
  have edge (i j) (e : i ∈ G j) (ni : i ∉ S) (nj : j ∉ U) : i ∈ J j := by
    have jb : j ∉ R 3 := fun h => nj (su (by rw [hs]; exact mem_union_right _ h))
    rw [hs,mem_union,not_or] at ni
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨by simpa [bar,jb] using e,ni.2⟩,ni.1⟩
  have keep {c d} (q : Reaches G c d) (nc : c ∉ U) : Reaches J c d := by
    induction q with
    | refl => exact .refl
    | @tail i j q e ih =>
      exact ih.tail (edge i j e (fun h => nc (backReach cl q (su h)))
        (fun h => nc (backReach cl (q.tail e) h)))
  have no {p} := no_bridge (p := p) hG hr hv hs hu xf mono
  refine ⟨fun h => no h ts .refl,?_⟩
  intro i hi ni c nc q e
  exact no hi ni ((keep q nc).head (edge i c e ni nc))

private theorem sep_to_t {J : Graph (Fin n)} {D E : Finset (Fin n)}
    (sub : J.Sub G) (hs : S = A ∪ B) (su : S ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (ta : t ∉ A) (xu : X ⊆ U)
    (mono : ∀ x ∈ X, x ∉ S → ∀ b ∈ B, ¬ Touch G S U x b)
    (nt : ¬ Active G S U X t)
    (out : ∀ i, Active G S U X i → i ∉ S → ∀ c, c ∉ U → Reaches G c t → i ∉ G c)
    (da : D ⊆ A) (eu : E ⊆ U)
    (free : ∀ i ∈ A, i ∉ D → Active G S U X i ∧
      (∀ c ∈ U, i ∉ G c) ∧ ¬ Reaches G i t)
    (src : ∀ i ∈ E, i ∉ D → i ∉ B ∧ Active G S U X i) :
    DSep J E {t} D := by
  let P (i) := i ∈ D ∨ (i ∉ B ∧ Active G S U X i)
  apply sep_coloring P
  · exact fun i hi => or_iff_not_imp_left.mpr (src _ hi)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => nt (h.resolve_left (fun hd => ta (da hd))).2
  intro c hc
  have fam (i) (e : i ∈ insert c (J c)) : i ∈ insert c (G c) :=
    insert_subset_insert _ (sub c) e
  by_cases cu : c ∈ U
  · have one (i) (e : i ∈ insert c (J c)) (ni : i ∉ D) :
        P i ↔ Active G S U X c := by
      have aux (nb : i ∉ B) : Active G S U X i ↔ Active G S U X c := by
        by_cases ia : i ∈ A
        · rw [(mem_insert.mp (fam _ e)).resolve_right ((free _ ia ni).2.1 c cu)]
        exact active_family cu (fam _ e) (by simp [hs,ia,nb])
      constructor
      · intro pi
        obtain ⟨nb,ac⟩ := pi.resolve_left ni
        exact (aux nb).mp ac
      intro ac
      have nb : i ∉ B := by
        obtain ⟨z,hz,nz,l⟩ := ac
        exact fun h => mono z hz nz _ h ⟨c,l,fam _ e⟩
      exact Or.inr ⟨nb,(aux nb).mpr ac⟩
    exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm
  have ct : Reaches G c t := by
    obtain ⟨d,hd,q⟩ := anc_iff_reaches.mp hc
    have q' := reaches_sub sub q
    rcases mem_union.mp hd with h|h
    · rcases mem_union.mp h with h|h
      · exact (cu (backReach cl q' (eu h))).elim
      rwa [mem_singleton.mp h] at q'
    exact (cu (backReach cl q' (su (by rw [hs]; exact mem_union_left _ (da h))))).elim
  have bad (i) (e : i ∈ insert c (J c)) (ni : i ∉ D) : ¬ P i := by
    intro pi
    obtain ⟨nb,ac⟩ := pi.resolve_left ni
    have iu := active_in xu cl ac
    have ic := (mem_insert.mp (fam _ e)).resolve_left (ne_of_mem_of_not_mem iu cu)
    by_cases ia : i ∈ A
    · exact (free _ ia ni).2.2 (ct.head ic)
    exact out _ ac (by simp [hs,ia,nb]) _ cu ct ic
  exact fun i hi ni j hj nj => iff_of_false (bad i hi ni) (bad j hj nj)

/-- A path leaving the ancestral set and meeting an expanded table
would already put its last vertex inside the set on the boundary. -/
private theorem keep_sink {J : Graph (Fin n)}
    (cut : ∀ i j, i ∈ G j → i ∉ J j → i ∈ ancestors G {y} ∧ i ∉ U)
    (au : a ∈ U) (sink : ∀ c ∈ U, a ∉ G c)
    (nf : a ∉ Front G U y) (at' : Reaches G a t) : Reaches J a t := by
  have ny : a ∉ ancestors G {y} := by
    intro h
    obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp h
    apply nf
    refine mem_inter.mpr ⟨au,?_⟩
    rcases q.cases_head with e|⟨j,e,q⟩
    · exact mem_insert.mpr (.inl (e.trans (mem_singleton.mp hk)))
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_sdiff.mpr
      ⟨anc_iff_reaches.mpr ⟨k,mem_insert.mpr (.inl (mem_singleton.mp hk)),q⟩,
        fun h => sink j h e⟩,e⟩)
  induction at' with
  | refl => exact .refl
  | @tail i j q e ih =>
    apply ih.tail
    by_contra no
    obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp (cut _ _ e no).1
    exact ny (anc_iff_reaches.mpr ⟨k,hk,q.trans p⟩)

/-- Every ancestral sink is tested on the boundary, except possibly
an A-sink feeding the treatment. That path is retained by expansion. -/
private theorem all_covered {J : Graph (Fin n)} (subJ : J.Sub G)
    (hG : Acyclic G) (hr : Binding R t y) (red : Reduced G R)
    (hs : S = R 2 ∪ R 3) (hu : U = ancestors G S)
    (xx : X = Side G S U (Front G U y) (R 2))
    (xu : X ⊆ U) (zu : Z ⊆ U)
    (mx : ∀ x ∈ X, x ∉ S → ∀ b ∈ R 3, ¬ Touch G S U x b)
    (mz : ∀ x ∈ Z, x ∉ S → ∀ a ∈ R 2, ¬ Touch G S U x a)
    (nt : ¬ Active G S U X t)
    (out : ∀ i, Active G S U X i → i ∉ S → ∀ c, c ∉ U → Reaches G c t → i ∉ G c)
    (ca : Covers G S U X (R 2)) (cb : Covers G S U Z (R 3))
    (eq : ∀ i ∈ U, J i = G i)
    (cut : ∀ i j, i ∈ G j → i ∉ J j → i ∈ ancestors G {y} ∧ i ∉ U) :
    U ⊆ ancestors (under J {t}) (X ∪ insert t Z ∪ ∅) := by
  classical
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  obtain ⟨r,rank⟩ := id hG
  let K := under J {t}
  let V := ancestors K (X ∪ insert t Z ∪ ∅)
  have su : S ⊆ U := hu.symm ▸ ancSelf G S
  have cl (i) (hi : i ∈ U) : G i ⊆ U := by
    rw [hu] at hi ⊢
    exact fun _ e => paClosed _ _ hi e
  have tv : t ∈ V := ancSelf _ _ (by simp)
  change U ⊆ V
  by_contra no
  obtain ⟨i,hi,ni⟩ := not_subset.mp no
  obtain ⟨a,ha,m⟩ := (U \ V).exists_max_image r ⟨i,mem_sdiff.mpr ⟨hi,ni⟩⟩
  obtain ⟨au,na⟩ := mem_sdiff.mp ha
  have at' : a ≠ t := (ne_of_mem_of_not_mem tv na).symm
  have sink (c) (cu : c ∈ U) (e : a ∈ G c) : False := by
    have nv : c ∉ V := fun h => na (paClosed K _ h
      (mem_sdiff.mpr ⟨by rw [eq c cu];exact e,by simp [at']⟩))
    exact (not_lt_of_ge (m c (mem_sdiff.mpr ⟨cu,nv⟩))) (rank _ _ e)
  have ass : a ∈ S := by
    rw [hu] at au
    obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp au
    rcases q.cases_head with e | ⟨k,e,q⟩
    · exact e.symm ▸ hj
    exact (sink k (by rw [hu]; exact anc_iff_reaches.mpr ⟨j,hj,q⟩) e).elim
  rw [hs] at ass
  rcases mem_union.mp ass with aa|ba
  · have ax : a ∉ X := fun h => na (ancSelf _ _ (by simp [h]))
    have nf : a ∉ Front G U y := by
      intro h
      exact ax (xx.symm ▸ side_mem.mpr ⟨h,Or.inl aa⟩)
    have nat' : ¬ Reaches G a t := by
      intro p
      have hv : Acyclic J := acyclic_subgraph hG subJ
      exact na (anc_iff_reaches.mpr ⟨t,by simp,under_into_t J hv _ _ (keep_sink cut au sink nf p)⟩)
    have ac : Active G S U X a := by
      obtain ⟨x,hx,nx,c,l,e⟩ := (ca a aa).resolve_left ax
      have cu := block_in (xu hx) cl l
      exact ⟨x,hx,nx,((mem_insert.mp e).resolve_right (sink _ cu)).symm ▸ l⟩
    have bad := red 0 a aa
    apply bad
    apply (drop_A_iff hr a).mpr
    refine .inr ⟨by_contra fun link => ax (sink_side hs su cl ab ca xu mx aa sink link),?_⟩
    apply DSep.symm
    apply sep_to_t (fun _ => Subset.rfl) hs su cl ta xu mx nt out sdiff_subset
      (singleton_subset_iff.mpr au)
    · intro i hi ni
      have ia : i = a := by_contra fun e => ni (mem_sdiff.mpr ⟨hi,by simp [e]⟩)
      subst i
      exact ⟨ac,sink,nat'⟩
    intro i hi _
    obtain rfl := mem_singleton.mp hi
    exact ⟨disjoint_left.mp ab aa,ac⟩
  have link : ¬ DSep G (R 2) {a} (R 3 \ {a}) :=
    fun h => red 1 a ba ((drop_B_iff hr a).mpr (.inl h))
  have az := sink_side (hs.trans (union_comm _ _)) su cl ab.symm cb zu mz ba sink link
  exact na (ancSelf _ _ (by simp [az]))

/-- Every vertex of a block has a first descendant in S, touched by the block. -/
private theorem block_exit (hu : U = ancestors G S) {x c : Fin n}
    (h : Block G S U x c) (hc : c ∈ U) :
    ∃ s ∈ S, Touch G S U x s ∧ Reaches G c s := by
  rw [hu] at hc
  obtain ⟨k,hk,p⟩ := anc_iff_reaches.mp hc
  clear hc
  induction p using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨k,hk,⟨k,h,mem_insert_self _ _⟩,.refl⟩
  | @head i j e p ih =>
    by_cases is : i ∈ S
    · exact ⟨i,is,⟨i,h,mem_insert_self _ _⟩,.refl⟩
    have ju : j ∈ U := by rw [hu]; exact anc_iff_reaches.mpr ⟨k,hk,p⟩
    obtain ⟨s,hs,ts,q⟩ := ih ((block_edge ju e is).mp h)
    exact ⟨s,hs,ts,q.head e⟩

private theorem along_active {P : Fin n → Prop}
    (nx : ¬ Active G S U X t)
    (col : ∀ c ∈ U, ∀ i ∈ G c, i ≠ t → (P i ↔ P c))
    (px : ∀ x ∈ X, P x) (ac : Active G S U X i) : P i := by
  obtain ⟨x,hx,ns,l⟩ := ac
  let L := Block G S U x
  refine l (fun j => L j → P j) (fun _ => px _ hx) ?_ l
  intro c hc j e nj
  have link := block_edge (x := x) hc e nj
  have step (h : L j) : P j ↔ P c :=
    col _ hc _ e (by rintro rfl; exact nx ⟨x,hx,ns,h⟩)
  exact ⟨fun q h => (step (link.mpr h)).mp (q (link.mpr h)),
    fun q h => (step h).mpr (q (link.mp h))⟩

private theorem on_side {P : Fin n → Prop}
    (ta : t ∉ A) (cl : ∀ i ∈ U, G i ⊆ U) (xu : X ⊆ U)
    (nx : ¬ Active G S U X t)
    (col : ∀ c ∈ U, ∀ i ∈ G c, i ≠ t → (P i ↔ P c))
    (px : ∀ x ∈ X, P x) (ca : Covers G S U X A) : ∀ a ∈ A, P a := by
  intro a ha
  rcases ca a ha with ax|⟨x,hx,ns,c,l,e⟩
  · exact px _ ax
  have ac : Active G S U X c := ⟨x,hx,ns,l⟩
  have pc := along_active nx col px ac
  rcases mem_insert.mp e with rfl|e
  · exact pc
  exact (col _ (active_in xu cl ac) _ e (ne_of_mem_of_not_mem ha ta)).mpr pc

/-- Separation on the boundary yields a coloring on all ancestral tables
once outgoing arrows of the treatment are cut. -/
private structure Frame (G : Graph (Fin n)) (t y : Fin n)
    (A B S U X Z : Finset (Fin n)) (P : Fin n → Prop) : Prop where
  hs : S = A ∪ B
  hu : U = ancestors G S
  su : S ⊆ U
  cl : ∀ i ∈ U, G i ⊆ U
  ts : t ∉ S
  ys : y ∉ S
  xu : X ⊆ U
  zu : Z ⊆ U
  front : Front G U y ⊆ X ∪ Z
  xs : ∀ i ∈ X, i ∉ A → i ∉ S
  zs : ∀ i ∈ Z, i ∉ B → i ∉ S
  cb : Covers G S U Z B
  mx : ∀ x ∈ X, x ∉ S → ∀ b ∈ B, ¬ Touch G S U x b
  mz : ∀ x ∈ Z, x ∉ S → ∀ a ∈ A, ¬ Touch G S U x a
  nt : ¬ Active G S U X t
  nt_of_z : t ∉ Z
  pt : ¬ P t
  px : ∀ x ∈ X, P x
  pz : ∀ z ∈ Z, ¬ P z
  pa : ∀ a ∈ A, P a
  col : ∀ c ∈ U, ∀ i ∈ G c, i ≠ t → (P i ↔ P c)
  child : ∀ c ∈ U, t ∈ G c → P c

private theorem treatment_child {J : Graph (Fin n)} {P : Fin n → Prop}
    (hG : Acyclic G) (ta : t ∉ A) (au : A ⊆ U) (cl : ∀ i ∈ U, G i ⊆ U)
    (sub : J.Sub G)
    (uv : U ⊆ ancestors (under J {t}) (X ∪ insert t Z ∪ ∅))
    (xu : X ⊆ U) (zu : Z ⊆ Front G U y)
    (px : ∀ x ∈ X, P x) (pa : ∀ a ∈ A, P a)
    (col : ∀ c ∈ U, ∀ i ∈ G c, i ≠ t → (P i ↔ P c))
    (no : t ∉ ancestors (under G A) {y}) :
    ∀ c ∈ U, t ∈ G c → P c := by
  intro c hc e
  by_contra nc
  let K := under J {t}
  have kg : K.Sub G := fun i => (FD.underSub J {t} i).trans (sub i)
  obtain ⟨d,hd,q⟩ := anc_iff_reaches.mp (uv hc)
  rw [union_empty] at hd
  have aux (i) (r : Reaches K c i) (iu : i ∈ U) :
      ¬ P i ∧ Reaches (under G A) c i := by
    induction r with
    | refl => exact ⟨nc,.refl⟩
    | @tail i j r f ih =>
      have ij := kg j f
      have it : i ≠ t := by simpa using (mem_sdiff.mp f).2
      obtain ⟨ni,p⟩ := ih (cl j iu ij)
      exact ⟨fun h => ni ((col j iu i ij it).mpr h),
        p.tail (mem_sdiff.mpr ⟨ij,fun h => ni (pa i h)⟩)⟩
  rcases mem_union.mp hd with dx|h
  · exact (aux _ q (xu dx)).1 (px d dx)
  rcases mem_insert.mp h with rfl|dz
  · exact mem_parent_no_reverse hG e (reaches_sub kg q)
  obtain ⟨nd,p⟩ := aux _ q (mem_inter.mp (zu dz)).1
  have dy := front_path au cl (zu dz) (fun h => nd (pa _ h))
  exact no (anc_iff_reaches.mpr ⟨y,mem_singleton_self _,
    (p.trans dy).head (mem_sdiff.mpr ⟨e,ta⟩)⟩)

private theorem make_frame (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R) :
    ∃ S U X Z P, Frame G t y (R 2) (R 3) S U X Z P := by
  classical
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let S := A ∪ B
  let U := ancestors G S
  let T := Front G U y
  let X := Side G S U T A
  let Z := Side G S U T B
  have su : S ⊆ U := ancSelf _ _
  have cl : ∀ i ∈ U, G i ⊆ U := fun _ h _ e => paClosed _ _ h e
  have ts : t ∉ S := by simp [S,A,B,ta,tb]
  have ys : y ∉ S := by simp [S,A,B,ya,yb]
  have no := no_directed_path_avoiding_A hG hr hv
  have no' : t ∉ ancestors (under G S) {y} := by
    intro h
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp h
    apply no
    refine anc_iff_reaches.mpr ⟨j,hj,reaches_sub ?_ p⟩
    exact fun _ _ e => mem_sdiff.mpr ⟨(mem_sdiff.mp e).1,
      fun ia => (mem_sdiff.mp e).2 (mem_union_left _ ia)⟩
  have tt : t ∉ T := fun h => no' (anc_iff_reaches.mpr
    ⟨y,mem_singleton_self _,front_path su cl h ts⟩)
  have xt : X ⊆ T := fun _ h => (side_mem.mp h).1
  have zt : Z ⊆ T := fun _ h => (side_mem.mp h).1
  have tu : T ⊆ U := inter_subset_left
  have xu := xt.trans tu
  have zu := zt.trans tu
  have front : T ⊆ X ∪ Z := by
    intro i hi
    apply mem_union.mpr
    by_cases h : i ∈ S
    · rcases mem_union.mp h with h|h
      · exact .inl (side_mem.mpr ⟨hi,.inl h⟩)
      exact .inr (side_mem.mpr ⟨hi,.inl h⟩)
    obtain ⟨j,hj,w,_⟩ := block_exit (G := G) (S := S) rfl (x := i) block_self (tu hi)
    rcases mem_union.mp hj with hj|hj
    · exact .inl (side_mem.mpr ⟨hi,.inr ⟨h,j,hj,w⟩⟩)
    exact .inr (side_mem.mpr ⟨hi,.inr ⟨h,j,hj,w⟩⟩)
  obtain ⟨J,good,sub,eq,cut⟩ := good_front hG (good_start hG ta ab ys (start hG hr hv)) su cl no'
  have mono (x) (hx : x ∈ T) (nx : x ∉ S) :=
    mono_block hG ta tb (ne_of_mem_of_not_mem hx tt).symm ab rfl rfl good eq hx (tu hx) nx
  have mx (x) (hx : x ∈ X) (nx : x ∉ S) (b) (hb : b ∈ B) (h : Touch G S U x b) : False :=
    mono x (xt hx) nx (((side_mem.mp hx).2.resolve_left fun e => nx (mem_union_left _ e)).2) ⟨b,hb,h⟩
  have mz (x) (hx : x ∈ Z) (nx : x ∉ S) (a) (ha : a ∈ A) (h : Touch G S U x a) : False :=
    mono x (zt hx) nx ⟨a,ha,h⟩ (((side_mem.mp hx).2.resolve_left fun e => nx (mem_union_right _ e)).2)
  have xs (i) (hi : i ∈ X) (na : i ∉ A) := ((side_mem.mp hi).2.resolve_left na).1
  have zs (i) (hi : i ∈ Z) (nb : i ∉ B) := ((side_mem.mp hi).2.resolve_left nb).1
  have xb : Disjoint X B := disjoint_left.mpr fun i hi h =>
    xs i hi (disjoint_right.mp ab h) (mem_union_right _ h)
  have za : Disjoint Z A := disjoint_left.mpr fun i hi h =>
    zs i hi (disjoint_left.mp ab h) (mem_union_left _ h)
  have xz : Disjoint X Z := by
    refine disjoint_left.mpr fun i hi hz => ?_
    rcases (side_mem.mp hz).2 with h|⟨ns,b,hb,e⟩
    · exact disjoint_left.mp xb hi h
    exact mx i hi ns b hb e
  have ca : Covers G S U X A := by
    apply cover_side su cl ys subset_union_left
    intro a ha
    have q : S.erase a = (R 2 \ {a}) ∪ R 3 := by
      have nb := disjoint_left.mp ab ha
      ext i
      by_cases h : i = a <;> simp [S,A,B,h,nb]
    rw [q]
    exact fun h => red 0 a ha ((drop_A_iff hr a).mpr (.inl h))
  have cb : Covers G S U Z B := by
    apply cover_side su cl ys subset_union_right
    intro b hb
    have q : S.erase b = R 2 ∪ (R 3 \ {b}) := by
      have na := disjoint_right.mp ab hb
      ext i
      by_cases h : i = b <;> simp [S,A,B,h,na]
    rw [q]
    exact fun h => red 1 b hb ((drop_B_iff hr b).mpr (.inr h))
  obtain ⟨nt,out⟩ := blocker hG hr hv rfl rfl xt mx
  have st : DSep J X {t} A := by
    apply sep_to_t sub rfl su cl ta xu mx nt out Subset.rfl xu
    · exact fun _ h n => (n h).elim
    exact fun i hi ni => ⟨disjoint_left.mp xb hi,i,hi,xs i hi ni,block_self⟩
  have sx : DSep J X (B ∪ Z) A := separates_full rfl su cl eq ab tu mono Subset.rfl
  have sz : DSep J Z A B := by
    have e := separates_full (union_comm A B) su cl eq ab.symm tu
      (fun x h n b a => mono x h n a b) (empty_subset _)
    rwa [union_empty] at e
  have indep := independent (acyclic_subgraph hG sub) good ta st (fun h => tt (xt h))
    ab xt zt (fun h => tt (zt h)) xb za xz sx sz
  have uv := all_covered sub hG hr red rfl rfl rfl xu zu mx mz nt out ca cb eq cut
  obtain ⟨P,px,pz,step⟩ := moral_region _ indep
  have col (c) (hc : c ∈ U) (i) (e : i ∈ G c) (ne : i ≠ t) : P i ↔ P c := by
    have edge : i ∈ insert c (under J {t} c) :=
      mem_insert_of_mem (mem_sdiff.mpr ⟨by rw [eq c hc]; exact e,by simp [ne]⟩)
    exact ⟨step _ (uv hc) _ edge (notMem_empty _) _ (mem_insert_self _ _) (notMem_empty _),
      step _ (uv hc) _ (mem_insert_self _ _) (notMem_empty _) _ edge (notMem_empty _)⟩
  have px' (i) (h : i ∈ X) := px i h (notMem_empty _)
  have pa := on_side ta cl xu nt col px' ca
  have child := treatment_child hG ta (subset_union_left.trans su) cl sub uv xu zt px' pa col no
  exact ⟨S,U,X,Z,P,rfl,rfl,su,cl,ts,ys,xu,zu,front,xs,zs,cb,mx,mz,nt,fun h => tt (zt h),
    pz t (mem_insert_self _ _) (notMem_empty _),px',
    fun i h => pz _ (mem_insert_of_mem h) (notMem_empty _),pa,col,child⟩

variable {P : Fin n → Prop}

private theorem lift_sep {J : Graph (Fin n)} {D E : Finset (Fin n)}
    (sub : J.Sub G) (eu : E ⊆ U) (du : D ⊆ U) (yd : y ∉ D)
    (Q : Fin n → Prop)
    (onE : ∀ i ∈ E, Q i) (offF : ∀ i ∈ Front G U y, i ∉ D → ¬ Q i)
    (step : ∀ c ∈ U, ∀ i ∈ insert c (J c), i ∉ D →
      ∀ j ∈ insert c (J c), j ∉ D → (Q i ↔ Q j))
    (cl : ∀ i ∈ U, G i ⊆ U) : DSep J E {y} D := by
  apply sep_coloring (fun i => i ∈ U ∧ Q i)
  · exact fun i h => ⟨eu h,onE i h⟩
  · intro i hi h
    obtain rfl := mem_singleton.mp hi
    exact offF _ (mem_inter.mpr ⟨h.1,mem_insert_self _ _⟩) yd h.2
  intro c hc
  by_cases cu : c ∈ U
  · have mem : insert c (J c) ⊆ U := insert_subset cu ((sub c).trans (cl c cu))
    intro i hi ni j hj nj
    exact (and_iff_right (mem hi)).trans ((step _ cu i hi ni j hj nj).trans
      (and_iff_right (mem hj)).symm)
  have cv : c ∈ ancestors G (insert y U) := by
    obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp hc
    refine anc_iff_reaches.mpr ⟨j,?_,reaches_sub sub q⟩
    rcases mem_union.mp hj with h|h
    · rcases mem_union.mp h with h|h
      · exact mem_insert_of_mem (eu h)
      exact mem_insert.mpr (Or.inl (mem_singleton.mp h))
    exact mem_insert_of_mem (du h)
  have off (i) (hi : i ∈ insert c (J c)) (ni : i ∉ D) : ¬ (i ∈ U ∧ Q i) := by
    rintro ⟨iu,qi⟩
    have e := sub c ((mem_insert.mp hi).resolve_left (ne_of_mem_of_not_mem iu cu))
    exact offF _ (mem_inter.mpr ⟨iu,mem_insert_of_mem
      (mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨cv,cu⟩,e⟩)⟩) ni qi
  exact fun i hi ni j hj nj => iff_of_false (off i hi ni) (off j hj nj)

namespace Frame

variable (f : Frame G t y A B S U X Z P)
include f

private theorem sa : A ⊆ S := by rw [f.hs]; exact subset_union_left
private theorem sb : B ⊆ S := by rw [f.hs]; exact subset_union_right
private theorem ta : t ∉ A := fun h => f.ts (f.sa h)
private theorem tb : t ∉ B := fun h => f.ts (f.sb h)

private theorem family (hc : c ∈ U) (hi : i ∈ insert c (G c)) (ni : i ≠ t) :
    P i ↔ P c := by
  rcases mem_insert.mp hi with rfl|e
  · rfl
  exact f.col c hc i e ni

private theorem under_family (hc : c ∈ U) (hi : i ∈ insert c (under G {t} c)) :
    P i ↔ P c := by
  rcases mem_insert.mp hi with rfl|e
  · rfl
  exact f.col c hc i (mem_sdiff.mp e).1 (by simpa using (mem_sdiff.mp e).2)

private theorem ax (hc : Active G S U X c) (e : i ∈ insert c (G c)) : i ∉ B := by
  obtain ⟨x,hx,nx,l⟩ := hc
  exact fun h => f.mx x hx nx i h ⟨c,l,e⟩

private theorem az (hc : Active G S U Z c) (e : i ∈ insert c (G c)) : i ∉ A := by
  obtain ⟨x,hx,nx,l⟩ := hc
  exact fun h => f.mz x hx nx i h ⟨c,l,e⟩

private theorem b_inactive (nt : ¬ Active G S U Z t) :
    ∀ b ∈ B, ¬ P b :=
  on_side f.tb f.cl f.zu nt (fun c hc i e n => not_congr (f.col c hc i e n)) f.pz f.cb

private theorem treatment_in (hab : ¬ DSep G A B ∅) : t ∈ U := by
  by_contra tu
  have nt : ¬ Active G S U Z t := fun h => tu (active_in f.zu f.cl h)
  apply hab
  apply sep_coloring P f.pa (f.b_inactive nt)
  rw [union_empty,← f.hs,← f.hu]
  intro c hc i hi _ j hj _
  have fam : insert c (G c) ⊆ U := insert_subset hc (f.cl c hc)
  exact (f.family hc hi (ne_of_mem_of_not_mem (fam hi) tu)).trans
    (f.family hc hj (ne_of_mem_of_not_mem (fam hj) tu)).symm

private theorem passive_no_ancestor (nt : ¬ Active G S U Z t) :
    t ∉ ancestors G B := by
  intro h
  obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp h
  have yes (i) (iu : i ∈ U) (it : i ≠ t) (q : Reaches G t i) : P i := by
    induction q with
    | refl => exact (it rfl).elim
    | @tail i j q e ih =>
      by_cases h : i = t
      · exact f.child j iu (h ▸ e)
      exact (f.col j iu i e h).mp (ih (f.cl j iu e) h)
  exact f.b_inactive nt b hb (yes b (f.su (f.sb hb)) (ne_of_mem_of_not_mem hb f.tb) p)

private theorem passive_AB (tu : t ∈ U) (nt : ¬ Active G S U Z t) : DSep G A B {t} := by
  apply sep_coloring P f.pa (f.b_inactive nt)
  have sub : ancestors G (A ∪ B ∪ {t}) ⊆ U :=
    anc_subset f.cl (union_subset (by rw [← f.hs]; exact f.su) (singleton_subset_iff.mpr tu))
  intro c hc i hi ni j hj nj
  exact (f.family (sub hc) hi (by simpa using ni)).trans
    (f.family (sub hc) hj (by simpa using nj)).symm

private theorem passive_full (tu : t ∈ U) (nt : ¬ Active G S U Z t) :
    DSep G {y} {t} (A ∪ B) := by
  rw [← f.hs]
  apply DSep.symm
  apply lift_sep (fun _ => Subset.rfl) (singleton_subset_iff.mpr tu) f.su f.ys
    (fun i => ¬ Active G S U X i ∧ ¬ Active G S U Z i) _ _ _ f.cl
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨f.nt,nt⟩
  · intro i hi ni h
    rcases mem_union.mp (f.front hi) with e|e
    · exact h.1 ⟨i,e,ni,block_self⟩
    exact h.2 ⟨i,e,ni,block_self⟩
  intro c hc i hi ni j hj nj
  exact and_congr
    (not_congr ((active_family hc hi ni).trans (active_family hc hj nj).symm))
    (not_congr ((active_family hc hi ni).trans (active_family hc hj nj).symm))

private theorem passive_backdoor (tu : t ∈ U) (nt : ¬ Active G S U Z t) :
    DSep (under G {t}) {y} {t} B := by
  apply DSep.symm
  apply lift_sep (FD.underSub G {t}) (singleton_subset_iff.mpr tu) (f.sb.trans f.su)
    (fun h => f.ys (f.sb h)) (fun i => ¬ P i ∧ ¬ Active G S U Z i) _ _ _ f.cl
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨f.pt,nt⟩
  · intro i hi ni h
    rcases mem_union.mp (f.front hi) with e|e
    · exact h.1 (f.px i e)
    exact h.2 ⟨i,e,f.zs _ e ni,block_self⟩
  intro c hc
  have one (i) (hi : i ∈ insert c (under G {t} c)) (ni : i ∉ B) :
      (¬ P i ∧ ¬ Active G S U Z i) ↔ (¬ P c ∧ ¬ Active G S U Z c) := by
    have pc := f.under_family hc hi
    by_cases ia : i ∈ A
    · simp [f.pa i ia,pc.mp (f.pa i ia)]
    exact and_congr (not_congr pc) (not_congr (active_family hc
      (insert_subset_insert _ (FD.underSub G {t} c) hi) (by simp [f.hs,ia,ni])))
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

/-- When the treatment belongs to a B-side component, every
unremovable B vertex is on the same side of the coloring as A. -/
private theorem active_b (atZ : Active G S U Z t)
    (rb : ∀ b ∈ B, ¬ DSep G A {b} (B \ {b})) : ∀ b ∈ B, P b := by
  intro b hb
  by_contra nb
  apply rb b hb
  let Q (i) := P i ∧ ¬ Active G S U Z i
  apply sep_coloring Q
  · exact fun i hi => ⟨f.pa i hi,fun h => f.az h (mem_insert_self _ _) hi⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => nb h.1
  rw [union_assoc,singleton_union,← erase_eq,insert_erase hb,← f.hs,← f.hu]
  intro c hc
  have one (i) (hi : i ∈ insert c (G c)) (ni : i ∉ B.erase b) : Q i ↔ Q c := by
    by_cases it : i = t
    · subst i
      have zc := (active_family hc hi f.ts).mp atZ
      exact iff_of_false (fun h => h.2 atZ) (fun h => h.2 zc)
    have pc := f.family hc hi it
    by_cases ib : i ∈ B
    · have e : i = b := by_contra fun h => ni (mem_erase.mpr ⟨h,ib⟩)
      have nn : ¬ P i := e.symm ▸ nb
      exact iff_of_false (fun h => nn h.1) (fun h => nn (pc.mpr h.1))
    by_cases ia : i ∈ A
    · exact and_congr pc (not_congr (iff_of_false
        (fun h => f.az h (mem_insert_self _ _) ia) (fun h => f.az h hi ia)))
    exact and_congr pc (not_congr (active_family hc hi (by simp [f.hs,ia,ib])))
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

private theorem active_ta (tu : t ∈ U) (atZ : Active G S U Z t) :
    DSep G {t} A B := by
  apply sep_coloring (fun i => i ∉ B ∧ Active G S U Z i)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨f.tb,atZ⟩
  · exact fun i hi h => f.az h.2 (mem_insert_self _ _) hi
  rw [union_assoc,← f.hs]
  have sub := anc_subset f.cl (union_subset (singleton_subset_iff.mpr tu) f.su)
  intro c hc
  have one (i) (e : i ∈ insert c (G c)) (nb : i ∉ B) :
      (i ∉ B ∧ Active G S U Z i) ↔ Active G S U Z c := by
    rw [and_iff_right nb]
    by_cases ia : i ∈ A
    · exact iff_of_false (fun h => f.az h (mem_insert_self _ _) ia) (fun h => f.az h e ia)
    exact active_family (sub hc) e (by simp [f.hs,ia,nb])
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

private theorem under_ta (tu : t ∈ U) : DSep (under G {t}) A {t} ∅ := by
  apply sep_coloring P f.pa
  · intro i h
    obtain rfl := mem_singleton.mp h
    exact f.pt
  rw [union_empty]
  have sub : ancestors (under G {t}) (A ∪ {t}) ⊆ U :=
    anc_subset (fun i hi => (FD.underSub G {t} i).trans (f.cl _ hi))
      (union_subset (f.sa.trans f.su) (singleton_subset_iff.mpr tu))
  exact fun c h i hi _ j hj _ =>
    (f.under_family (sub h) hi).trans (f.under_family (sub h) hj).symm

private theorem on_family (hc : c ∈ U) (e : i ∈ insert c (G c)) (na : i ∉ A) (it : i ≠ t) :
    (P i ∧ ¬ Active G S U X i) ↔ (P c ∧ ¬ Active G S U X c) := by
  refine and_congr (f.family hc e it) (not_congr ?_)
  by_cases ib : i ∈ B
  · exact iff_of_false (fun h => f.ax h (mem_insert_self _ _) ib) (fun h => f.ax h e ib)
  exact active_family hc e (by simp [f.hs,na,ib])

private theorem off_front (hi : i ∈ Front G U y) (na : i ∉ A) :
    ¬ (P i ∧ ¬ Active G S U X i) := by
  intro h
  rcases mem_union.mp (f.front hi) with e|e
  · exact h.2 ⟨i,e,f.xs i e na,block_self⟩
  exact f.pz _ e h.1

private theorem active_out (tu : t ∈ U) (ty : t ≠ y)
    (pb : ∀ b ∈ B, P b) : DSep G {y} B (A ∪ {t}) := by
  apply DSep.symm
  apply lift_sep (fun _ => Subset.rfl) (f.sb.trans f.su)
    (union_subset (f.sa.trans f.su) (singleton_subset_iff.mpr tu))
    (by simp [ty.symm,show y ∉ A from fun h => f.ys (f.sa h)])
    (fun i => P i ∧ ¬ Active G S U X i) _ _ _ f.cl
  · exact fun i hi => ⟨pb i hi,fun h => f.ax h (mem_insert_self _ _) hi⟩
  · exact fun i hi ni => f.off_front hi (fun h => ni (mem_union_left _ h))
  intro c hc i hi ni j hj nj
  simp only [mem_union,mem_singleton,not_or] at ni nj
  exact (f.on_family hc hi ni.1 ni.2).trans (f.on_family hc hj nj.1 nj.2).symm

private theorem active_bar (tu : t ∈ U) :
    DSep (bar G {t}) {t} {y} A := by
  have sub : (bar G {t}).Sub G := by
    intro i
    unfold bar
    split <;> simp
  let Q (i) := i = t ∨ (P i ∧ ¬ Active G S U X i)
  apply lift_sep sub (singleton_subset_iff.mpr tu) (f.sa.trans f.su)
    (fun h => f.ys (f.sa h)) Q _ _ _ f.cl
  · exact fun i h => Or.inl (mem_singleton.mp h)
  · intro i hi na h
    rcases h with rfl|h
    · rcases mem_union.mp (f.front hi) with e|e
      · exact f.pt (f.px _ e)
      exact f.nt_of_z e
    exact f.off_front hi na h
  intro c hc
  by_cases ct : c = t
  · subst c
    intro i hi _ j hj _
    simp [bar] at hi hj
    rw [hi,hj]
  have one (i) (hi : i ∈ insert c (bar G {t} c)) (na : i ∉ A) :
      Q i ↔ (P c ∧ ¬ Active G S U X c) := by
    have e := insert_subset_insert c (sub c) hi
    by_cases it : i = t
    · subst i
      have tc := (mem_insert.mp e).resolve_left (Ne.symm ct)
      exact iff_of_true (.inl rfl)
        ⟨f.child c hc tc,fun h => f.nt ((active_edge hc tc f.ts).mpr h)⟩
    exact (or_iff_right it).trans (f.on_family hc e na it)
  exact fun i hi ni j hj nj => (one i hi ni).trans (one j hj nj).symm

end Frame

private theorem empty_step (hr : Binding R t y)
    (h1 : DSep (under G {t}) (R 2) {t} ∅)
    (h2 : DSep (bar G {t}) {t} {y} (R 2))
    (h3 : DSep G {t} (R 2) (R 3))
    (h4 : DSep G {y} (R 3) (R 2 ∪ {t})) :
    W_2.HoldsSets G (isolateSet R 0 ∅) := by
  have h0 : isolateSet R 0 ∅ 0 = {t} := hr.treatment
  have hy : isolateSet R 0 ∅ 1 = {y} := hr.outcome
  have ha : isolateSet R 0 ∅ 2 = R 2 := by
    change Function.update R 2 (R 2 \ ∅) 2 = _
    simp
  have hb : isolateSet R 0 ∅ 3 = R 3 := by
    change Function.update R 2 (R 2 \ ∅) 3 = _
    rw [Function.update_of_ne (by decide)]
  have hc : isolateSet R 0 ∅ 4 = ∅ := Fin.snoc_last _ _
  simp [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,h0,hy,ha,hb,hc,h1,h2,h3,
    sepEmpty G {t} ∅,(sepEmpty G {t} ∅).symm]
  simpa using h4

/-- A reduced nonempty binding needs only two cases. If the treatment
lies in a Z component, W_2 applies with an empty part. Otherwise the
fifth disjunct of C holds. -/
theorem classify (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (red : Reduced G R)
    (ha : (R 2).Nonempty) (hb : (R 3).Nonempty) : Core n G R := by
  obtain ⟨S,U,X,Z,P,f⟩ := make_frame hG hr hv red
  have tu := f.treatment_in (reduced_connections hr red ha hb).2.2
  apply core_iff.mpr
  by_cases h : Active G S U Z t
  · have rb (b) (bh : b ∈ R 3) : ¬ DSep G (R 2) {b} (R 3 \ {b}) :=
      fun link => red 1 b bh ((drop_B_iff hr b).mpr (.inl link))
    have ty := (apart hr).1
    exact .inr (.inr ⟨∅,empty_subset _,empty_step hr (f.under_ta tu)
      (f.active_bar tu) (f.active_ta tu h) (f.active_out tu ty (f.active_b h rb))⟩)
  exact .inl ((criterion_nonempty_reduced_iff hr red ha hb).mpr
    (.inl ⟨f.passive_no_ancestor h,f.passive_backdoor tu h,
      f.passive_full tu h,f.passive_AB tu h⟩))

end
end Boundary

theorem necessary : Formula.SetNecessary F H := by
  apply necessary_of_nonempty_reduced
  intro n G hG R t y hr hv red ha hb
  exact Boundary.classify hG hr hv red ha hb

end IdTheory.Discovered.Shape11

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape11.F IdTheory.Discovered.Shape11.H :=
  IdTheory.Discovered.Shape11.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape11.F IdTheory.Discovered.Shape11.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape11.necessary

#print axioms IdTheory.Discovered.Shape11.necessary
