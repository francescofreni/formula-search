import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape18

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) [Σ_{t'} P(t' | b) P(y | a, b, t')]: ({T} ⊥ {C} | {B} in G). -/
def W_2 : Crit 5 := (.dsep ⟨[], []⟩ [0] [4] [3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A])) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {A} in G[bar T])) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_2 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3]))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[0], []⟩ [0] [1] [2]))) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({A} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G))). -/
def D_2 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b) P(y | a, b): ({Y} ⊥ {T} | {A, B} in G). -/
def W_2_1 : Crit 4 := (.dsep ⟨[], []⟩ [1] [0] [2, 3])

/-- Its criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {A} | {B} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ ((T ∈ An(Y) in G) ∧ (T ∈ An(B) in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G) ∧ ({B} ⊥ {A, Y} | {T} in G))). -/
def C_2_1 : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [2] [3])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [1] [2] [3])) (.or (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])))) (.and (.anc ⟨[], []⟩ 0 1) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], []⟩ [3] [2, 1] [0]))))))))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {A, B} in G)); ((({A} ⊥ {C} | {B} in G) ∧ ({A} ⊥ {C} | {T, B} in G)) ∨ (({A} ⊥ {C} | {T, B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {A, B} in G))). -/
def D_2_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [2] [4] [0, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [0, 3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [2, 3])))))]

/-- After removals, the criterion or one of the steps holds. -/
def H_2 : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C_2.sets
    (GraphCond.viaWhole W_2_1 ![[0], [1], [2], [3]] (C_2_1.pruned D_2_1))) D_2

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.via 0 W_2 ![[0], [1], [2], [3, 4]] H_2))) D
set_option maxHeartbeats 1200000
open SetTools

private theorem mem_ancestors_singleton_iff {n : ℕ} (G : Graph (Fin n)) (i j : Fin n) :
    i ∈ ancestors G {j} ↔ Reaches G i j := by
  rw [anc_iff_reaches]
  simp

private theorem reach_under_or_through {n : ℕ} {G : Graph (Fin n)} (S : Finset (Fin n))
    {s v : Fin n} (p : Reaches G s v) :
    Reaches (under G S) s v ∨ ∃ u ∈ S, Reaches G s u ∧ Reaches G u v := by
  induction p with
  | refl => exact Or.inl .refl
  | @tail i j p he ih =>
    rcases ih with ph | ⟨u, hu, hp, hq⟩
    · by_cases hi : i ∈ S
      · exact Or.inr ⟨i, hi, p, .single he⟩
      · exact Or.inl (ph.tail (mem_sdiff.mpr ⟨he, hi⟩))
    · exact Or.inr ⟨u, hu, hp, hq.tail he⟩

section Sets

variable {n : ℕ} {G : Graph (Fin n)} {card : Fin n → ℕ}
    {t y : Fin n} {A B : Finset (Fin n)}

private theorem joint_pos (M : Model G (fun i => Fin (card i)))
    (x : ∀ j, Fin (card j)) : 0 < M.joint x :=
  prod_pos (fun i _ => M.pos i x (x i))

private theorem positive_margin (M : Model G (fun i => Fin (card i)))
    (S : Finset (Fin n)) (x : ∀ j, Fin (card j)) : 0 < marg M.joint S x :=
  marg_pos (fun w => (joint_pos M w).le) S (joint_pos M x)

private noncomputable def score (P : (∀ i, Fin (card i)) → ℝ) (t y : Fin n)
    (A B : Finset (Fin n)) (x : ∀ i, Fin (card i)) : ℝ :=
  ∑ z ∈ off (A ∪ B) x,
    ∑ u : Fin (card t),
      cond P A (insert t B) z *
        (marg P (insert t B) (Function.update z t u) *
          cond P {y} (insert t (A ∪ B)) (Function.update z t u))

private theorem eval_score {R : Fin 4 → Finset (Fin n)} (hr : Binding R t y)
    (hG : Acyclic G) (M : Model G (fun i => Fin (card i))) (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = score M.joint t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, score, singleton_union]
  have ht : t ∉ R 3 := by simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  refine sum_congr rfl fun z _ => ?_
  have eq (f : (∀ i, Fin (card i)) → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  have nm : marg M.joint ∅ z = 1 := by rw [marg_empty, ← M.doJoint_empty z, M.sum_doJoint hG]
  unfold off at eq
  rw [eq,mul_sum,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have e : marg M.joint (R 3) (Function.update z t u) = marg M.joint (R 3) z :=
    marg_congr _ _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _
  rw [← mul_assoc (cond _ (R 3) _ _)]
  simp only [cond,union_empty,nm,div_one,
      singleton_union,e,mul_div_cancel₀ _ (massPos M _ _)]

private def dropB (G : Graph (Fin n)) (t y v : Fin n) (A B : Finset (Fin n)) :=
  DSep G A {v} (insert t B) ∨
  (DSep G {t} {v} (A ∪ B) ∧ DSep G {t} {v} B) ∨
  (DSep G {t} {v} B ∧ DSep G {y} {v} (insert t (A ∪ B)))

private theorem delA (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hts : t ∉ A ∪ B) (hd : DSep G {t} {v} (A ∪ B) ∨ DSep G {y} {v} (insert t (A ∪ B)))
    (x : ∀ i, Fin (card i)) :
    score M.joint t y (insert v A) B x = score M.joint t y A B x := by
  unfold score
  rw [insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let w := Function.update z t u
  have e (a : Fin (card v)) : Function.update (Function.update z v a) t u =
      Function.update w v a := Function.update_comm ht _ _ _
  have m (a : Fin (card v)) :
      marg M.joint (insert t B) (Function.update w v a) = marg M.joint (insert t B) w :=
    marg_congr _ _ fun i hi => Function.update_of_ne
      (ne_of_mem_of_not_mem hi (by simp [ht,hb] : v ∉ insert t B)) _ _
  have hv : v ∉ A ∪ insert t B := by simp [ht,ha,hb]
  have hy' : v ∉ ({y} : Finset _) ∪ insert t (A ∪ B) := by simp [hy,ht,ha,hb]
  simp only [e,m,insert_comm t v]
  rcases hd with d|d
  · have ec (a : Fin (card v)) :
        cond M.joint (insert v A) (insert t B) (Function.update z v a) =
          cond M.joint A (insert t B) z *
            cond M.joint {v} (insert t (A ∪ B)) (Function.update w v a) := by
      rw [← singleton_union,condChain M,condEq _ hv,union_insert,← e,
        ← singleton_union t (A ∪ B),markov hG M d.symm,markov hG M d.symm,
        condEq _ (show t ∉ ({v} : Finset _) ∪ (A ∪ B) from by
          simp [Ne.symm ht, hts])]
    have pair (s : ∀ i, Fin (card i)) :
        cond M.joint {v} (insert t (A ∪ B)) s *
        cond M.joint {y} (insert v (insert t (A ∪ B))) s =
        cond M.joint (insert v {y}) (insert t (A ∪ B)) s := by
      simpa only [union_comm {y} {v},singleton_union] using
        (condChain M {v} {y} (insert t (A ∪ B)) s).symm
    simp only [ec,mul_assoc,mul_left_comm (cond M.joint {v} _ _) (marg _ _ _),
      pair,← mul_sum,sumCond M hy']
    rfl
  · have ey (s) : cond M.joint {y} (insert v (insert t (A ∪ B))) s =
        cond M.joint {y} (insert t (A ∪ B)) s := markov hG M d s
    simp only [ey,condEq _ hy',← sum_mul,sumCond M hv]
    rfl

private theorem delB (hG : Acyclic G) (M : Model G (fun i => Fin (card i)))
    {v : Fin n} (ha : v ∉ A) (hb : v ∉ B) (ht : v ≠ t) (hy : v ≠ y)
    (hts : t ∉ A ∪ B) (hd : dropB G t y v A B)
    (x : ∀ i, Fin (card i)) :
    score M.joint t y A (insert v B) x = score M.joint t y A B x := by
  rcases hd with d|d
  · unfold score
    rw [union_insert, sum_off_insert (by simp [ha,hb])]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    let w := Function.update z t u
    have e (a : Fin (card v)) : Function.update (Function.update z v a) t u =
        Function.update w v a := Function.update_comm ht _ _ _
    have da (s) : cond M.joint A (insert v (insert t B)) s =
        cond M.joint A (insert t B) s := markov hG M d s
    have mv (s : ∀ i, Fin (card i)) :
        marg M.joint (insert v (insert t B)) s =
          marg M.joint (insert t B) s * cond M.joint {v} (insert t B) s := by
      rw [cond,singleton_union,mul_div_cancel₀ _ (massPos M _ _)]
    have m (a : Fin (card v)) :
        marg M.joint (insert t B) (Function.update w v a) = marg M.joint (insert t B) w :=
      marg_congr _ _ fun i hi => Function.update_of_ne
        (ne_of_mem_of_not_mem hi (by simp [ht,hb] : v ∉ insert t B)) _ _
    have cv (s) : cond M.joint {v} (insert t B) s =
        cond M.joint {v} (insert t (A ∪ B)) s := by
      rw [← union_insert,markov hG M d.symm]
    have hv : v ∉ A ∪ insert t B := by simp [ht,ha,hb]
    have hy' : v ∉ ({y} : Finset _) ∪ insert t (A ∪ B) := by simp [hy,ht,ha,hb]
    have pair (s : ∀ i, Fin (card i)) :
        cond M.joint {v} (insert t (A ∪ B)) s *
        cond M.joint {y} (insert v (insert t (A ∪ B))) s =
        cond M.joint (insert v {y}) (insert t (A ∪ B)) s := by
      simpa only [union_comm {y} {v},singleton_union] using
        (condChain M {v} {y} (insert t (A ∪ B)) s).symm
    simp only [insert_comm t v,e,da,condEq _ hv,mv,m,cv,mul_assoc,pair,← mul_sum,sumCond M hy']
    rfl
  · have dt : DSep G {t} {v} B := d.elim And.right And.left
    have dv : DSep G {t} {v} (A ∪ B) ∨ DSep G {y} {v} (insert t (A ∪ B)) :=
      d.imp And.left And.right
    rw [← delA hG M ha hb ht hy hts dv]
    unfold score
    rw [union_insert,insert_union]
    refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => ?_
    let w := Function.update z t u
    have e : marg M.joint (insert t (insert v B)) w =
        marg M.joint (insert t B) w * cond M.joint {v} (insert t B) z := by
      have eq : cond M.joint {v} (insert t B) z = cond M.joint {v} (insert t B) w := by
        rw [← singleton_union,markov hG M dt.symm,markov hG M dt.symm]
        exact (condEq _ (by simp [Ne.symm ht,(not_or.mp (mt mem_union.mpr hts)).2] :
          t ∉ ({v} : Finset _) ∪ B) z u).symm
      rw [eq,insert_comm,cond,singleton_union,mul_div_cancel₀ _ (massPos M _ _)]
    have c := condChain M {v} A (insert t B) z
    rw [union_comm A {v},singleton_union,singleton_union] at c
    rw [c,e,insert_comm t v]
    ring

variable {R : Fin 4 → Finset (Fin n)}

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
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
    DSep G {t} {v} ((R 2 \ {v}) ∪ R 3) ∨ DSep G {y} {v} (insert t ((R 2 \ {v}) ∪ R 3)) := by
  have h0 : isolateRole R 0 v 0 = {t} := by
    change remove R 0 v 0 = _
    exact (removed hr 0 v).treatment
  have h1 : isolateRole R 0 v 1 = {y} := (removed hr 0 v).outcome
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    dropB G t y v (R 2) (R 3 \ {v}) := by
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D,dropB,h1, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

-- Every alternative for either role gives equality for every
-- model, even when the set left after deleting the variable is empty.
private theorem removal_preserves (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score hr hG M, eval_score (removed hr i v) hG M]
  obtain ⟨_,hta,htb,hya,hyb,hab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delA hG M (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hv)
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya) (by simp [hta,htb]) ((dropA_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self,Function.update_of_ne (by decide)]
    have hh := delB hG M (disjoint_left.mp hab.symm hv) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv htb) (ne_of_mem_of_not_mem hv hyb) (by simp [hta,htb]) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

private def Reduced (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) : Prop :=
  (∀ v ∈ A, ¬ DSep G {t} {v} ((A \ {v}) ∪ B) ∧ ¬ DSep G {y} {v} (insert t ((A \ {v}) ∪ B))) ∧
  (∀ v ∈ B, ¬ dropB G t y v A (B \ {v}))

private theorem size_remove (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ) :
    (remove R i v 2).card + (remove R i v 3).card < (R 2).card + (R 3).card := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change (Function.update R 2 (R 2 \ {v}) 2).card +
      (Function.update R 2 (R 2 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_right (card_erase_lt_of_mem hv) _
  · change v ∈ R 3 at hv
    change (Function.update R 3 (R 3 \ {v}) 2).card +
      (Function.update R 3 (R 3 \ {v}) 3).card < _
    rw [Function.update_self, Function.update_of_ne (by decide), ← erase_eq]
    exact Nat.add_lt_add_left (card_erase_lt_of_mem hv) _

private theorem reduce_necessary (hG : Acyclic G)
    (base : ∀ R : Fin 4 → Finset (Fin n), Binding R t y →
      SetFormula.ValidAll G (F.bindSets R) t y →
      Reduced G t y (R 2) (R 3) → C.HoldsSets G R)
    (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Crit.Pruned C D G R := by
  classical
  induction hm : (R 2).card + (R 3).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    by_cases rem : ∃ i : Fin 2, ∃ v ∈ R i.succ.succ,
        (D i).HoldsSets G (isolateRole R i v)
    · obtain ⟨i,v,hin,hd⟩ := rem
      apply Crit.Pruned.step R i v hin hd
      refine ih _ ((size_remove i v hin).trans_eq hm) (removed hr i v) ?_ rfl
      intro card M x
      rw [← removal_preserves hG hr i v hin hd, hv card M x]
    · apply Crit.Pruned.base
      refine base R hr hv ⟨?_,?_⟩
      · intro v h
        exact not_or.mp (fun hh => rem ⟨0,v,h,(dropA_iff G hr v).mpr hh⟩)
      · intro v h
        exact fun hh => rem ⟨1,v,h,(dropB_iff G hr v).mpr hh⟩

end Sets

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
    {t y : Fin n} {A B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}

private abbrev State (n : ℕ) := Fin n → Fin 4

-- Use three assignments, one for each numerator. If a numerator
-- requires one unlikely table entry, so must its denominator.
private theorem rare_obstruction (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (good : Fin n → State n → Fin 4 → Prop)
    (hlocal : ∀ i x x', (∀ j ∈ G i, x j = x' j) → good i x = good i x')
    (hd : ∀ i x, good i x 3)
    (w₀ w₁ w₂ : State n)
    (hcopy : w₀ t = w₂ t)
    (hB : ∀ i ∈ R 3, w₀ i = w₁ i)
    (hA : ∀ i ∈ R 2 ∪ R 3, w₂ i = w₁ i)
    (h₀ : ∀ i, good i w₀ (w₀ i))
    (p q : Fin n)
    (h₁ : ∀ i, i ≠ p → good i w₁ (w₁ i))
    (h₂ : ∀ i, i ≠ q → good i w₂ (w₂ i))
    (c₁ : good p w₁ (w₁ p) ∨ ∀ x, (∀ i ∈ insert t (R 3), x i = w₁ i) → (∀ i, good i x (x i)) → False)
    (c₂ : good q w₂ (w₂ q) ∨ ∀ x, (∀ i ∈ insert t (R 2 ∪ R 3), x i = w₂ i) → (∀ i, good i x (x i)) → False)
    (c₃ : ∀ x, x t = w₁ t → x y = w₂ y → (∀ i, i ≠ t → good i x (x i)) → False) :
    False := by
  classical
  let N : ℝ := Fintype.card (State n)
  let L : ℝ := (1/4 : ℝ)^n
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hl : 0 < L := pow_pos (by norm_num) _
  let e := min 1 ((L*L*L) / (N*N*N) / 2)
  have ep : 0 < e := lt_min zero_lt_one (half_pos (div_pos
    (mul_pos (mul_pos hl hl) hl) (mul_pos (mul_pos hn hn) hn)))
  have es : e ≤ 1 := min_le_left _ _
  have small : N*N*N*e < L*L*L := by
    rw [mul_comm, ← lt_div_iff₀ (mul_pos (mul_pos hn hn) hn)]
    exact (min_le_right _ _).trans_lt (half_lt_self (by
      exact div_pos (mul_pos (mul_pos hl hl) hl) (mul_pos (mul_pos hn hn) hn)))
  let f (i : Fin n) (x : State n) (v : Fin 4) : ℝ := if good i x v then 1 else e
  have fp (i x v) : 0 < f i x v := by unfold f; split <;> first | exact zero_lt_one | exact ep
  have fle (i x v) : f i x v ≤ 1 := by unfold f; split <;> first | exact le_rfl | exact es
  let d (i : Fin n) (x : State n) := ∑ v, f i x v
  have dlo (i x) : 1 ≤ d i x := by
    have hh := single_le_sum (s := univ) (f := f i x) (fun v _ => (fp i x v).le) (mem_univ 3)
    simpa only [f, ite_eq_left (hd i x)] using hh
  have dhi (i x) : d i x ≤ 4 := by
    have hh := sum_le_sum (s := univ) (fun v _ => fle i x v)
    simpa [d] using hh
  have dp (i x) : 0 < d i x := zero_lt_one.trans_le (dlo i x)
  let M : Model G (fun _ => Fin 4) := {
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
  have low (i x) (h : good i x (x i)) : 1 / 4 ≤ M.cpt i x (x i) := by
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
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq, ← mul_prod_erase _ _ (mem_univ k), Model.joint,
      ← mul_prod_erase _ _ (mem_univ k), ← mul_assoc]
    refine mul_le_mul ?_ (prod_le_prod₀ (by intros; norm_num)
      (fun i hi => low i x (h i (ne_of_mem_erase hi)))) (prod_nonneg (by intros; norm_num)) (M.pos _ _ _).le
    change _ ≤ f k x _ / d k x
    rw [← mul_div_assoc, mul_one]
    exact div_le_div₀ (fp _ _ _).le (by unfold f; split; exact es; exact le_rfl)
      (dp _ _) (dhi _ _)
  have lo₀ : L ≤ M.joint w₀ := by
    have eq : L = ∏ _i : Fin n, (1/4 : ℝ) := by simp [L]
    rw [eq]
    exact prod_le_prod₀ (by intros; norm_num) (fun i _ => low i w₀ (h₀ i))
  have up (P : State n → ℝ) (S : Finset (Fin n)) (z : State n)
      (h : ∀ w, (∀ i ∈ S, w i = z i) → P w ≤ e) : marg P S z ≤ N * e := by
    rw [marg_eq_agree]
    calc
      _ ≤ ∑ _w ∈ agree S z, e := sum_le_sum fun w hw => h w (mem_agree.mp hw)
      _ ≤ ∑ _w : State n, e := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => ep.le)
      _ = _ := by simp [N]
  obtain ⟨hty,_,_,hya,hyb,_⟩ := apart hr
  let z := Function.update w₁ y (w₂ y)
  have hz (i : Fin n) (h : i ≠ y) : z i = w₁ i := Function.update_of_ne h _ _
  have ht : z t = w₁ t := hz t hty
  have hy : z y = w₂ y := Function.update_self _ _ _
  have zA (i) (h : i ∈ R 2) := hz i (ne_of_mem_of_not_mem h hya)
  have zB (i) (h : i ∈ R 3) := hz i (ne_of_mem_of_not_mem h hyb)
  have zT (i) (h : i ∈ insert t (R 3)) : z i = w₁ i := by
    rcases mem_insert.mp h with rfl | h
    · exact ht
    · exact zB _ h

  have zS (i) (h : i ∈ R 2 ∪ R 3) : z i = w₁ i :=
    (mem_union.mp h).elim (zA i) (zB i)
  have u₃ : M.effect t y z ≤ N * e := by
    apply up
    intro w hw
    unfold Model.doJoint
    split
    next hh =>
      exact upper w _ fun h => c₃ w ((hh t (by simp)).trans ht)
        ((hw y (by simp)).trans hy) (fun i hi => h i (by simp [hi]))
    next => exact ep.le
  have lm (z : State n) (S : Finset (Fin n)) (w : State n) (h : ∀ i ∈ S, w i = z i) :
      M.joint w ≤ marg M.joint S z := by
    rw [marg_eq_agree]
    exact single_le_sum (fun w _ => (joint_pos M w).le) (mem_agree.mpr h)

  have bound (z : State n) (U W : Finset (Fin n)) (w : State n) (k : Fin n)
      (hw : ∀ i ∈ U ∪ W, w i = z i) (hk : ∀ i, i ≠ k → good i w (w i))
      (hc : good k w (w k) ∨ ∀ x, (∀ i ∈ W, x i = z i) → (∀ i, good i x (x i)) → False) :
      L / N ≤ cond M.joint U W z := by
    rw [cond,div_le_div_iff₀ hn (positive_margin M _ _)]
    rcases hc with h|h
    · have low' : L ≤ M.joint w := by
        rw [show L = ∏ _i : Fin n, (1/4 : ℝ) by simp [L]]
        refine prod_le_prod₀ (by intros; norm_num) fun i _ => low i w ?_
        by_cases e : i = k
        · exact e.symm ▸ h
        exact hk i e
      have hu : marg M.joint W z ≤ N := by
        rw [marg_eq_agree]
        calc
          _ ≤ ∑ _w ∈ agree W z, (1:ℝ) := sum_le_sum fun x _ =>
            prod_le_one₀ (fun i _ => (M.pos _ _ _).le) (fun i _ => hi i x)
          _ ≤ ∑ _w : State n, (1:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; norm_num)
          _ = _ := by simp [N]
      exact mul_le_mul (low'.trans (lm z _ _ hw)) hu (positive_margin _ _ _).le (positive_margin _ _ _).le
    have hu := up M.joint W z fun x hx => upper x univ fun g => h x hx (fun i => g i (mem_univ _))
    calc
      _ ≤ L * (N * e) := mul_le_mul_of_nonneg_left hu hl.le
      _ = (e * L) * N := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((lower w k hk).trans (lm z _ _ hw)) hn.le
  have l₁ : L / N ≤ cond M.joint (R 2) (insert t (R 3)) z := by
    refine bound z _ _ w₁ p ?_ h₁ (c₁.imp_right ?_)
    · intro i hi
      exact (mem_union.mp hi).elim (fun h => (zA i h).symm) (fun h => (zT i h).symm)
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (zT _ hi)
  let z' := Function.update z t (w₂ t)
  have ez (i) (hi : i ∈ insert t (R 2 ∪ R 3)) : z' i = w₂ i := by
    by_cases e : i = t
    · simp [z',e]
    have his := (mem_insert.mp hi).resolve_left e
    rw [show z' i = z i from Function.update_of_ne e _ _,zS i his,hA i his]
  have l₂ : L / N ≤ cond M.joint {y} (insert t (R 2 ∪ R 3)) z' := by
    refine bound z' _ _ w₂ q ?_ h₂ (c₂.imp_right ?_)
    · intro i hi
      rcases mem_union.mp hi with h|h
      · obtain rfl := mem_singleton.mp h
        exact (Eq.trans (Function.update_of_ne hty.symm _ _) hy).symm
      exact (ez i h).symm
    · exact fun h w hw => h w fun i hi => (hw i hi).trans (ez _ hi)
  have l₀ : L ≤ marg M.joint (insert t (R 3)) z' := by
    apply lo₀.trans (lm z' _ _ ?_)
    intro i hi
    rw [ez i (insert_subset_insert t (show R 3 ⊆ R 2 ∪ R 3 from subset_union_right) hi)]
    rcases mem_insert.mp hi with rfl|h
    · exact hcopy
    exact (hB i h).trans (hA i (mem_union_right _ h)).symm
  have hval := hv (fun _ => 4) M z
  rw [eval_score hr hG M,score] at hval
  have one : cond M.joint (R 2) (insert t (R 3)) z *
      (marg M.joint (insert t (R 3)) z' * cond M.joint {y} (insert t (R 2 ∪ R 3)) z') ≤ N * e := by
    apply le_trans _ u₃
    rw [← hval]
    have nn (S H : Finset (Fin n)) (w : State n) : 0 ≤ cond M.joint S H w :=
      (div_pos (positive_margin _ _ _) (positive_margin _ _ _)).le
    let f (w : State n) (u : Fin 4) := cond M.joint (R 2) (insert t (R 3)) w *
        (marg M.joint (insert t (R 3)) (Function.update w t u) *
          cond M.joint {y} (insert t (R 2 ∪ R 3)) (Function.update w t u))
    have nnf (w : State n) (u : Fin 4) (_ : u ∈ univ) : 0 ≤ f w u :=
      mul_nonneg (nn _ _ _) (mul_nonneg (positive_margin M _ _).le (nn _ _ _))
    have ll := single_le_sum (f := f z) (nnf z) (mem_univ (w₂ t))
    exact ll.trans (single_le_sum (f := fun w => ∑ u, f w u)
      (fun w _ => sum_nonneg (nnf w)) (show z ∈ off (R 2 ∪ R 3) z by simp [off]))
  have lower' := mul_le_mul l₁ (mul_le_mul l₀ l₂ (div_pos hl hn).le (positive_margin _ _ _).le)
    (mul_pos hl (div_pos hl hn)).le ((div_pos hl hn).le.trans l₁)
  have bad := lower'.trans one
  rw [← mul_div_assoc,div_mul_div_comm,div_le_iff₀ (mul_pos hn hn)] at bad
  linarith only [small,bad]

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
    (p : Reaches G u v) : Reaches (under G Z) u v ∨ u ∈ ancestors G Z := by
  rcases reach_under_or_through Z p with h | ⟨i,hi,hui,_⟩
  · exact Or.inl h
  · exact Or.inr (anc_iff_reaches.mpr ⟨i,hi,hui⟩)

private def ClosedOn (G : Graph (Fin n)) (A : Finset (Fin n)) (P : Fin n → Prop) :=
  ∀ c ∈ ancestors G A, ∀ i ∈ insert c (G c), i ∉ A →
    ∀ j ∈ insert c (G c), j ∉ A → (P i ↔ P j)

private theorem back_prop (G : Graph (Fin n)) (S : Finset (Fin n))
    (P : Fin n → Prop) (hs : ∀ i ∈ S, P i)
    (he : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  intro i hi
  obtain ⟨k,hk,h⟩ := anc_iff_reaches.mp hi
  exact Relation.ReflTransGen.head_induction_on h (hs k hk) (fun e _ ih => he _ ih _ e)

-- The treatment component in the ancestors of t and B, avoiding B.
private def Linked (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, P t → (∀ c ∈ ancestors G (insert t B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

private theorem link_step {c i j : Fin n} (hc : c ∈ ancestors G (insert t B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Linked G t B i) : Linked G t B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

private theorem link_self (G : Graph (Fin n)) (t : Fin n) (B : Finset (Fin n)) :
    Linked G t B t := fun _ ht _ => ht

-- Components of the moral graph on the ancestors of A and B, avoiding B.
-- We mark the components meeting A.
private def Active (G : Graph (Fin n)) (A B : Finset (Fin n)) (u : Fin n) :=
  ∀ P : Fin n → Prop, (∀ a ∈ A, P a) → (∀ c ∈ ancestors G (A ∪ B),
    ∀ i ∈ insert c (G c), i ∉ B → ∀ j ∈ insert c (G c), j ∉ B → (P i ↔ P j)) → P u

private theorem active_step {c i j : Fin n} (hc : c ∈ ancestors G (A ∪ B))
    (hi : i ∈ insert c (G c)) (ib : i ∉ B) (hj : j ∈ insert c (G c)) (jb : j ∉ B)
    (h : Active G A B i) : Active G A B j :=
  fun P ht he => (he c hc i hi ib j hj jb).mp (h P ht he)

private theorem active_of_mem {i : Fin n} (hi : i ∈ A) : Active G A B i :=
  fun _ h _ => h _ hi

private theorem active_ancestor {i : Fin n} (hi : i ∈ ancestors (under G B) A)
    (ab : Disjoint A B) : Active G A B i := by
  have go : ∀ k ∈ ancestors (under G B) A,
      k ∈ ancestors G (A ∪ B) ∧ k ∉ B ∧ Active G A B k := by
    apply back_prop
    · exact fun _ h => ⟨ancSelf _ _ (mem_union_left _ h),
        disjoint_left.mp ab h,active_of_mem h⟩
    intro k hk j hj
    obtain ⟨e,nj⟩ := mem_sdiff.mp hj
    exact ⟨paClosed _ _ hk.1 e,nj,
      active_step hk.1 (mem_insert_self _ _) hk.2.1 (mem_insert_of_mem e) nj hk.2.2⟩
  exact (go _ hi).2.2


-- Each good family (other than the default value 3) must agree with
-- one of three assignments, including all its parents.
private def Fits (G : Graph (Fin n)) (w : State n) (i : Fin n) (x : State n) (v : Fin 4) :=
  v = w i ∧ ∀ j ∈ G i, x j = w j

private theorem family {w x : State n} {i : Fin n} (h : Fits G w i x (x i))
    (j : Fin n) (hj : j ∈ insert i (G i)) : x j = w j := by
  rcases mem_insert.mp hj with rfl|hj
  · exact h.1
  exact h.2 _ hj

private theorem fits_local {i : Fin n} {x x' : State n} (h : ∀ j ∈ G i, x j = x' j)
    (v : Fin 4) (w : State n) : Fits G w i x v = Fits G w i x' v := by
  unfold Fits
  congr 1
  exact propext (forall₂_congr fun j hj => by rw [h j hj])

private theorem no_linked_source (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (hl : Linked G t (R 3) u)
    (ha : Active G (R 2) (insert t (R 3)) u) (hu : u ∉ insert t (R 3))
    (hy : u ∈ ancestors (under G (insert t (R 3))) {y}) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let B := R 3
  let X := insert t B
  let w₀ : State n := fun i => if i ∈ B then 1 else 0
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i = t then 0 else 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ Fits G w₀ i x v ∨ (i ≠ u ∧ (Fits G w₁ i x v ∨ Fits G w₂ i x v))
  have val (x : State n) (i : Fin n) (hi : i ∉ X) (he : x i = 1)
      (hg : good i x (x i)) : i ≠ u ∧ ∀ j ∈ G i, j ∉ X → x j = 1 := by
    rcases hg with hd|h|⟨hne,h|h⟩
    · rw [he] at hd; contradiction
    · have e := h.1
      simp [he,w₀,show i ∉ B from fun k => hi (mem_insert_of_mem k)] at e
    · exact ⟨hne,fun j hj _ => h.2 j hj⟩
    · exact ⟨hne,fun j hj nj => (h.2 j hj).trans (ite_eq_right
        (show j ≠ t from fun e => nj (mem_insert.mpr (Or.inl e))))⟩
  have clean (x : State n) (hx : ∀ i, good i x (x i)) (S : Finset (Fin n))
      (h : ∀ i ∈ S, x i ≠ 3) : ∀ i ∈ ancestors G S, x i ≠ 3 := by
    apply back_prop _ _ _ h
    intro i hi j hj
    rcases hx i with hd|h|⟨_,h|h⟩
    · exact (hi hd).elim
    · rw [h.2 _ hj]; unfold w₀; split <;> decide
    · rw [h.2 _ hj]; decide
    · rw [h.2 _ hj]; unfold w₂; split <;> decide
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) w₀ w₁ w₂
    (by simp [w₀,w₂,B,htB]) (fun _ h => ite_eq_left h)
    (fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi (by simp [htA,htB] : t ∉ R 2 ∪ R 3)))
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) u u
    (fun _ h => Or.inr (Or.inr ⟨h,Or.inl ⟨rfl,fun _ _ => rfl⟩⟩))
    (fun _ h => Or.inr (Or.inr ⟨h,Or.inr ⟨rfl,fun _ _ => rfl⟩⟩)) ?_ ?_ ?_
  · intro i x x' h
    funext v
    simp only [good,fits_local h]
  · right; intro x h hx
    have nd := clean x hx X (fun i hi => by rw [h i hi]; decide)
    refine (val x u hu (hl (fun i => x i = 1) (h _ (mem_insert_self _ _)) ?_) (hx u)).1 rfl
    intro c hc i hi ib j hj jb
    rcases hx c with hd|h0|⟨_,h1|h2⟩
    · exact (nd c hc hd).elim
    · rw [family h0 _ hi,family h0 _ hj]; simp [w₀,B,ib,jb]
    · rw [family h1 _ hi,family h1 _ hj]
    · have ne (k) (hk : k ∈ insert c (G c)) : k ≠ t := by
        rintro rfl
        have eq := (h _ (mem_insert_self _ _)).symm.trans (family h2 _ hk)
        simp [w₁,w₂] at eq
      rw [family h2 _ hi,family h2 _ hj]
      simp [w₂,ne i hi,ne j hj]
  · right; intro x h hx
    have nd := clean x hx (R 2 ∪ X) (by
      intro i hi
      rw [show R 2 ∪ X = insert t (R 2 ∪ R 3) by rw [union_insert]] at hi
      rw [h i hi]; unfold w₂; split <;> decide)
    have seed (i) (hi : i ∈ R 2) : x i = 1 :=
      (h i (mem_insert_of_mem (mem_union_left _ hi))).trans
        (ite_eq_right (ne_of_mem_of_not_mem hi htA))
    refine (val x u hu (ha (fun i => x i = 1) seed ?_) (hx u)).1 rfl
    intro c hc i hi ib j hj jb
    simp only [mem_insert,not_or] at ib jb
    rcases hx c with hd|h0|⟨_,h1|h2⟩
    · exact (nd c hc hd).elim
    · rw [family h0 _ hi,family h0 _ hj]; simp [w₀,B,ib,jb]
    · rw [family h1 _ hi,family h1 _ hj]
    · rw [family h2 _ hi,family h2 _ hj]; simp [w₂,ib,jb]
  · intro x _ hxy hx
    have hs : ∀ i ∈ ancestors (under G X) {y}, i ∉ X ∧ x i = 1 := by
      apply back_prop
      · intro i hi
        obtain rfl := mem_singleton.mp hi
        exact ⟨by simp [X,B,hty.symm,hyB],hxy.trans (ite_eq_right hty.symm)⟩
      intro i hi j hj
      obtain ⟨e,nj⟩ := mem_sdiff.mp hj
      exact ⟨nj,(val x i hi.1 hi.2 (hx i (fun h => hi.1 (mem_insert.mpr (Or.inl h))))).2 _ e nj⟩
    exact (val x u hu (hs _ hy).2 (hx u (fun h => hu (mem_insert.mpr (Or.inl h))))).1 rfl

-- Start in a family containing t, and continue off the observed set Z
-- in its ancestral moral graph.
private def Touch (G : Graph (Fin n)) (t : Fin n) (Z : Finset (Fin n)) (i : Fin n) :=
  ∃ c ∈ ancestors G Z, t ∈ insert c (G c) ∧
    ∃ p ∈ insert c (G c), p ∉ Z ∧
      ∀ P, P p → ClosedOn G Z P → P i

private theorem touch_seed {Z : Finset (Fin n)} {c i : Fin n}
    (hc : c ∈ ancestors G Z) (ht : t ∈ insert c (G c))
    (hi : i ∈ insert c (G c)) (ni : i ∉ Z) : Touch G t Z i :=
  ⟨c,hc,ht,i,hi,ni,fun _ h _ => h⟩

private theorem touch_step {Z : Finset (Fin n)} {c i j : Fin n}
    (hc : c ∈ ancestors G Z) (hi : i ∈ insert c (G c)) (ni : i ∉ Z)
    (hj : j ∈ insert c (G c)) (nj : j ∉ Z)
    (h : Touch G t Z i) : Touch G t Z j := by
  obtain ⟨k,hk,ht,p,hp,np,l⟩ := h
  exact ⟨k,hk,ht,p,hp,np,fun P hP cl => (cl c hc i hi ni j hj nj).mp (l P hP cl)⟩

private theorem active_closed (G : Graph (Fin n)) (A B : Finset (Fin n)) (t : Fin n) :
    ClosedOn G (insert t (A ∪ B)) (Active G A (insert t B)) := by
  intro c hc i hi ni j hj nj
  rw [← union_insert] at hc
  have sub : insert t B ⊆ insert t (A ∪ B) := insert_subset_insert _ subset_union_right
  exact ⟨active_step hc hi (fun e => ni (sub e)) hj (fun e => nj (sub e)),
         active_step hc hj (fun e => nj (sub e)) hi (fun e => ni (sub e))⟩

-- When the two contacts are in one component, the treatment value
-- read by the outcome is chosen to differ from the intervention.
private theorem no_touch (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {u : Fin n}
    (ha : Active G (R 2) (insert t (R 3)) u)
    (hy : Reaches (under G (insert t (R 2 ∪ R 3))) u y)
    (h : Touch G t (insert t (R 2 ∪ R 3)) u) : False := by
  classical
  obtain ⟨hty,htA,htB,hyA,hyB,hab⟩ := apart hr
  let A := R 2
  let B := R 3
  let X := insert t B
  let Z := insert t (A ∪ B)
  obtain ⟨c,hc,tc,p,pc,np,link⟩ := h
  have ap : Active G A X p := by
    by_contra hn
    exact link (fun i => ¬ Active G A X i) hn
      (fun d hd i hi ni j hj nj => not_congr (active_closed G A B t d hd i hi ni j hj nj)) ha
  let w₀ : State n := fun i => if i ∈ B then 1 else 0
  let w₁ : State n := fun _ => 1
  let w₂ : State n := fun i => if i = t then 0 else if i ∈ A ∪ B then 1 else 2
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ Fits G w₀ i x v ∨ Fits G w₁ i x v ∨
      (i ≠ u ∧ Fits G w₂ i x v)
  have z0 (i) (hi : i ∉ Z) : w₀ i = 0 :=
    ite_eq_right (fun h => hi (mem_insert_of_mem (mem_union_right _ h)))
  have z2 (i) (hi : i ∉ Z) : w₂ i = 2 := by
    simp [Z,not_or] at hi
    simp [w₂,hi]
  have only2 (x : State n) (i : Fin n) (hg : good i x (x i)) (e : x i = 2) :
      i ≠ u ∧ Fits G w₂ i x (x i) := by
    rcases hg with h|h|h|h
    · rw [e] at h; contradiction
    · have he := e.symm.trans h.1
      unfold w₀ at he; split at he <;> contradiction
    · have he : (2 : Fin 4) = 1 := e.symm.trans h.1
      contradiction
    · exact h
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) w₀ w₁ w₂
    (by simp [w₀,w₂,B,htB]) (fun _ h => ite_eq_left h)
    (fun i hi => by
      have ne := ne_of_mem_of_not_mem hi (by simp [htA,htB] : t ∉ R 2 ∪ R 3)
      simp only [w₂,w₁,ite_eq_right ne,ite_eq_left (show i ∈ A ∪ B from hi)])
    (fun _ => Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)) p u
    (fun _ e => Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)))
    (fun _ e => Or.inr (Or.inr (Or.inr ⟨e,rfl,fun _ _ => rfl⟩))) ?_ ?_ ?_
  · intro i x x' h
    funext v
    simp only [good,fits_local h]
  · exact Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)))
  · right; intro x h hx
    have xt : x t = 0 := (h t (mem_insert_self _ _)).trans (by simp [w₂])
    have nd : ∀ i ∈ ancestors G Z, x i ≠ 3 := by
      apply back_prop
      · intro i hi; rw [h i hi]; unfold w₂; split_ifs <;> decide
      intro i hi j hj
      rcases hx i with hd|h0|h1|h2
      · exact (hi hd).elim
      · rw [h0.2 _ hj]; unfold w₀; split <;> decide
      · rw [h1.2 _ hj]; decide
      · rw [h2.2.2 _ hj]; unfold w₂; split_ifs <;> decide
    have nz : x p ≠ 0 := by
      apply ap (fun i => x i ≠ 0)
      · intro a ha
        rw [h a (mem_insert_of_mem (mem_union_left _ ha))]
        simp [w₂,ne_of_mem_of_not_mem ha htA,A,B,ha]
      intro d hd i hi ni j hj nj
      unfold X at hd; rw [union_insert] at hd
      simp only [X,mem_insert,not_or] at ni nj
      rcases hx d with hd'|h0|h1|h2
      · exact (nd d hd hd').elim
      · rw [family h0 _ hi,family h0 _ hj]; simp [w₀,ni,nj]
      · rw [family h1 _ hi,family h1 _ hj]
      · rw [family h2.2 _ hi,family h2.2 _ hj]
        simp only [w₂,ite_eq_right ni.1,ite_eq_right nj.1]; split_ifs <;> decide
    have xp : x p = 2 := by
      rcases hx c with hd|h0|h1|h2
      · exact (nd c hc hd).elim
      · exact (nz ((family h0 _ pc).trans (z0 p np))).elim
      · have e : (0 : Fin 4) = 1 := xt.symm.trans (family h1 _ tc)
        contradiction
      · exact (family h2.2 _ pc).trans (z2 p np)
    have cl : ClosedOn G Z (fun i => x i = 2) := by
      intro d hd i hi ni j hj nj
      change x i = 2 ↔ x j = 2
      rcases hx d with hd'|h0|h1|h2
      · exact (nd d hd hd').elim
      · rw [family h0 _ hi,family h0 _ hj,z0 i ni,z0 j nj]
      · rw [family h1 _ hi,family h1 _ hj]
      · rw [family h2.2 _ hi,family h2.2 _ hj,z2 i ni,z2 j nj]
    exact (only2 x u (hx u) (link _ xp cl)).1 rfl
  · intro x hxt hxy hx
    have step : ∀ i ∈ ancestors (under G Z) {y}, i ∉ Z ∧ x i = 2 := by
      apply back_prop
      · intro i hi
        have e : i = y := mem_singleton.mp hi
        subst i
        have n : y ∉ Z := by simp [Z,A,B,hty.symm,hyA,hyB]
        exact ⟨n,hxy.trans (z2 _ n)⟩
      intro i hi j hj
      have it : i ≠ t := fun h => hi.1 (mem_insert.mpr (Or.inl h))
      obtain ⟨e,nj⟩ := mem_sdiff.mp hj
      exact ⟨nj,((only2 x i (hx i it) hi.2).2.2 j e).trans (z2 j nj)⟩
    obtain ⟨nu,xu⟩ := step u ((mem_ancestors_singleton_iff _ _ _).mpr hy)
    exact (only2 x u (hx u (fun h => nu (mem_insert.mpr (Or.inl h)))) xu).1 rfl

private theorem no_B_path (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) {b : Fin n}
    (hb' : b ∈ R 3) (pt : Reaches G t b) (pa : Reaches G b y) : False := by
  classical
  rcases pt.cases_head with rfl|⟨s,ts,sb⟩
  · exact (apart hr).2.2.1 hb'
  let w₀ : State n := fun i => if i = t then 0 else 1
  let w₁ : State n := fun _ => 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = w₀ i ∧ ∀ j ∈ G i, x j = w₀ j) ∨
      (i ≠ s ∧ v = 1 ∧ ∀ j ∈ G i, x j = 1)
  obtain ⟨r,h⟩ := hG
  have block (x : State n) (xt : x t = 1) (hg : ∀ i, i ≠ t → good i x (x i))
      {u} (p : Reaches G s u) (xu : x u = 1) : False := by
    induction p with
    | refl =>
      have ne : s ≠ t := fun e => lt_irrefl _ (e ▸ h s t ts : r t < r t)
      rcases hg s ne with hd|hd|hd
      · rw [xu] at hd; contradiction
      · have e := hd.2 _ ts; simp [xt,w₀] at e
      · exact hd.1 rfl
    | @tail i j p e ih =>
      have hi : r t < r i := (h s t ts).trans_le (rank_le_reaches h p)
      have hj := hi.trans (h j i e)
      apply ih
      rcases hg j (ne_of_apply_ne r (ne_of_gt hj)) with hd|hd|hd
      · rw [xu] at hd; contradiction
      · exact (hd.2 i e).trans (ite_eq_right (ne_of_apply_ne r (ne_of_gt hi)))
      · exact hd.2.2 _ e

  obtain ⟨ty,ta,tb,_⟩ := apart hr
  have ts' : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have ok (i) : good i w₀ (w₀ i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  refine rare_obstruction ⟨r,h⟩ hr hv good ?_ (fun _ _ => Or.inl rfl) w₀ w₁ w₀ rfl
    (fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi tb))
    (fun i hi => ite_eq_right (ne_of_mem_of_not_mem hi ts')) ok s t
    (fun i hi => Or.inr (Or.inr ⟨hi,rfl,fun _ _ => rfl⟩)) (fun i _ => ok i)
    (Or.inr ?_) (Or.inl (ok t)) ?_
  · intro i x x' h
    funext v
    have e (w : State n) : (∀ j ∈ G i, x j = w j) = (∀ j ∈ G i, x' j = w j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e, show (∀ j ∈ G i, x j = 1) = (∀ j ∈ G i, x' j = 1) from e w₁]
  · intro x hx hg
    exact block x (hx _ (mem_insert_self _ _)) (fun i _ => hg i) sb (hx _ (mem_insert_of_mem hb'))

  intro x hx hY hg
  exact block x hx hg (sb.trans pa) (hY.trans (ite_eq_right ty.symm))

-- A path avoiding S transmits different values in two assignments
-- that agree everywhere on S.
private theorem no_free_path (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (path : Reaches (under G (R 2 ∪ R 3)) t y) : False := by
  classical
  let S := R 2 ∪ R 3
  obtain ⟨ty,ta,tb,ya,yb,_⟩ := apart hr
  have ys : y ∉ S := by simp [S,ya,yb]
  let w₀ : State n := fun _ => 0
  let w₁ : State n := fun i => if i ∈ S then 0 else 1
  let good (i : Fin n) (x : State n) (v : Fin 4) :=
    v = 3 ∨ (v = 0 ∧ ∀ j ∈ G i, x j = 0) ∨
      (v = w₁ i ∧ ∀ j ∈ G i, x j = w₁ j)
  have ok (i) : good i w₀ (w₀ i) := Or.inr (Or.inl ⟨rfl,fun _ _ => rfl⟩)
  have ok' (i) : good i w₁ (w₁ i) := Or.inr (Or.inr ⟨rfl,fun _ _ => rfl⟩)
  refine rare_obstruction hG hr hv good ?_ (fun _ _ => Or.inl rfl) w₀ w₁ w₀ rfl
    (fun i hi => (ite_eq_left (mem_union_right _ hi)).symm)
    (fun i hi => (ite_eq_left hi).symm) ok t t
    (fun i _ => ok' i) (fun i _ => ok i) (Or.inl (ok' t)) (Or.inl (ok t)) ?_
  · intro i x x' h
    funext v
    have e (w : State n) : (∀ j ∈ G i, x j = w j) = (∀ j ∈ G i, x' j = w j) :=
      propext (forall₂_congr fun j hj => by rw [h j hj])
    unfold good
    rw [e w₀,e w₁]
  intro x hx hY hg
  have xt : x t = 1 := hx.trans (ite_eq_right (by simp [S,ta,tb]))
  have go : ∀ i ∈ ancestors (under G S) {y}, i ∉ S ∧ x i = 0 := by
    apply back_prop
    · intro i hi
      obtain rfl := mem_singleton.mp hi
      exact ⟨ys,hY⟩
    intro i hi j hj
    have it : i ≠ t := fun e => by have h := hi.2; rw [e,xt] at h; contradiction
    refine ⟨(mem_sdiff.mp hj).2,?_⟩
    rcases hg i it with h|h|h
    · rw [hi.2] at h; contradiction
    · exact h.2 _ (mem_sdiff.mp hj).1
    · have e := h.1; rw [hi.2,show w₁ i = 1 from ite_eq_right hi.1] at e; contradiction
  have e := (go t ((mem_ancestors_singleton_iff _ _ _).mpr path)).2
  rw [xt] at e
  contradiction

private theorem sink_contact {a v : Fin n} (ha : a ∈ A) (hv : v ∉ A)
    (sink : ∀ c ∈ ancestors G (insert v A), a ∉ G c)
    (h : ¬ DSep G {v} {a} (A \ {a})) :
    ∃ u, u ∉ A ∧ u ∈ ancestors G A ∧ Reaches (under G A) u v ∧
      ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P u := by
  classical
  let W (i : Fin n) := ∀ P, ClosedOn G A P → (∀ k ∈ G a, k ∉ A → P k) → P i
  let P (i : Fin n) := i = a ∨ (i ∈ ancestors G A ∧ W i)
  by_contra hn
  have neg (i) (ia : i ∉ A) (p : Reaches (under G A) i v) : ¬ P i := by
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
  · have hp : Reaches (under G A) c v := by
      obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp hc
      rcases mem_insert.mp hz with rfl | hz
      · exact (reach_cut_last p).resolve_right hl
      · exact (hl (anc_iff_reaches.mpr ⟨z,hz,p⟩)).elim
    have no (k) (hk : k ∈ insert c (G c)) (nk : k ∉ A) : ¬ P k := by
      apply neg k nk
      rcases mem_insert.mp hk with rfl | hk
      · exact hp
      · exact hp.head (mem_sdiff.mpr ⟨hk,nk⟩)
    exact iff_of_false (no _ hi ni) (no _ hj nj)

private theorem eraseA {a : Fin n} (ab : Disjoint A B) (ha : a ∈ A) :
    (A \ {a}) ∪ B = (A ∪ B) \ {a} := by
  have h := disjoint_left.mp ab ha
  ext i
  by_cases e : i = a <;> simp [e,h]

private theorem eraseB {b : Fin n} (ab : Disjoint A B) (hb : b ∈ B) :
    A ∪ (B \ {b}) = (A ∪ B) \ {b} := by
  rw [union_comm, eraseA ab.symm hb, union_comm B A]

private theorem anc_trans {i j : Fin n} (p : Reaches G i j) (h : j ∈ ancestors G A) :
    i ∈ ancestors G A := by
  obtain ⟨k,hk,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨k,hk,p.trans q⟩

private theorem anc_sub {i : Fin n} (h : i ∈ ancestors G A) (ab : A ⊆ B) :
    i ∈ ancestors G B := by
  obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp h
  exact anc_iff_reaches.mpr ⟨j,ab hj,q⟩

private theorem linked_separation {H : Graph (Fin n)} (sub : H.Sub G)
    (_htB : t ∉ B) (_htA : t ∉ A) (_hab : Disjoint A B)
    (hn : ∀ i, Linked G t B i → i ∉ ancestors (under H B) A) :
    DSep H A {t} B := by
  classical
  let L := ancestors G (insert t B)
  have hA (i) (hi : i ∈ A) : ¬ Linked G t B i :=
    fun h => hn i h (ancSelf _ _ hi)
  apply DSep.symm
  apply sep_coloring (Linked G t B) _ hA
  · intro c hc i hi ib j hj jb
    by_cases h : c ∈ L
    · have hs : insert c (H c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
      exact ⟨link_step h (hs hi) ib (hs hj) jb,link_step h (hs hj) jb (hs hi) ib⟩
    have hc' : c ∈ ancestors (under H B) A := by
      obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
      have neg (hv : v ∈ insert t B) : False :=
        h (anc_iff_reaches.mpr ⟨v,hv,reaches_sub sub p⟩)
      simp only [mem_union,mem_singleton] at hv
      rcases hv with (rfl|hv)|hv
      · exact (neg (mem_insert_self _ _)).elim
      · rcases reach_cut_last (Z := B) p with q | q
        · exact anc_iff_reaches.mpr ⟨v,hv,q⟩
        obtain ⟨b,hb,hcb⟩ := anc_iff_reaches.mp q
        exact (h (anc_iff_reaches.mpr
          ⟨b,mem_insert_of_mem hb,reaches_sub sub hcb⟩)).elim
      · exact (neg (mem_insert_of_mem hv)).elim
    have neg (k) (hk : k ∈ insert c (H c)) (kb : k ∉ B) : ¬ Linked G t B k := by
      intro hl
      apply hn k hl
      rcases mem_insert.mp hk with rfl | hk
      · exact hc'
      exact paClosed _ _ hc' (mem_sdiff.mpr ⟨hk,kb⟩)
    exact iff_of_false (neg _ hi ib) (neg _ hj jb)

  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact link_self _ _ _

private theorem desc_sink (hG : Acyclic G) (htB : t ∉ B) (h : t ∈ ancestors G B) :
    ∃ b ∈ B, Reaches G t b ∧ ∀ c ∈ ancestors G (insert t B), b ∉ G c := by
  classical
  obtain ⟨r,hr⟩ := hG
  let K := B.filter (Reaches G t)
  obtain ⟨b,hb,hmax⟩ := K.exists_max_image r (by
    obtain ⟨b,hb,p⟩ := anc_iff_reaches.mp h
    exact ⟨b,mem_filter.mpr ⟨hb,p⟩⟩)
  obtain ⟨hb,p⟩ := mem_filter.mp hb
  refine ⟨b,hb,p,?_⟩
  intro c hc he
  obtain ⟨d,hd,q⟩ := anc_iff_reaches.mp hc
  have hlt := (hr c b he).trans_le (rank_le_reaches hr q)
  rcases mem_insert.mp hd with rfl | hd
  · exact (not_lt_of_ge (rank_le_reaches hr p)) hlt
  · exact (not_lt_of_ge (hmax d (mem_filter.mpr ⟨hd,(p.tail he).trans q⟩))) hlt

private theorem sink_parent {b : Fin n} (hb : b ∈ B) (ht : t ∉ B)
    (hs : ∀ c ∈ ancestors G (insert t B), b ∉ G c)
    (h : ¬ DSep G {t} {b} (B \ {b})) :
    ∃ p ∈ G b, p ∉ B ∧ Linked G t B p := by
  classical
  have hu : {t} ∪ {b} ∪ (B \ {b}) = insert t B := by
    rw [union_assoc, ← insert_eq, ← insert_eq, ← erase_eq, insert_erase hb]
  by_contra hn
  apply h
  apply sep_coloring (fun i => i ∉ B ∧ Linked G t B i)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact ⟨ht,link_self _ _ _⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun hi => hi.1 hb
  · rw [hu]
    intro c hc i hi ib j hj jb
    have step (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
        (jb : j ∉ B \ {b}) (ip : i ∉ B ∧ Linked G t B i) : j ∉ B ∧ Linked G t B j := by
      by_cases he : j = b
      · subst j
        rcases mem_insert.mp hj with rfl | hj
        · rcases mem_insert.mp hi with rfl | hi
          · exact (ip.1 hb).elim
          exact (hn ⟨_,hi,ip⟩).elim
        exact (hs _ hc hj).elim
      · have nb : j ∉ B := fun h => jb (mem_sdiff.mpr ⟨h,by simp [he]⟩)
        exact ⟨nb,link_step hc hi ip.1 hj nb ip.2⟩
    exact ⟨step i j hi hj jb,step j i hj hi ib⟩

private theorem sink_separation {b : Fin n} (hb : b ∈ B) (ht : t ∉ B)
    (hs : ∀ c ∈ ancestors G (insert t B), b ∉ G c)
    (hp : ∃ p ∈ G b, p ∉ B ∧ Linked G t B p)
    (hba : b ∉ ancestors G A)
    (hn : ∀ i, Linked G t B i → i ∉ ancestors (under G (insert t B)) A) :
    DSep G A {b} (insert t (B \ {b})) := by
  classical
  let L := ancestors G (insert t B)
  let Z := insert t (B \ {b})
  let P (i : Fin n) := i = b ∨ (i ∉ B ∧ Linked G t B i)
  have hbt : b ≠ t := ne_of_mem_of_not_mem hb ht
  have hu : {b} ∪ A ∪ Z = insert t B ∪ A := by
    ext i
    simp only [Z,mem_union,mem_insert,mem_sdiff,mem_singleton]
    have hh : i = b → i ∈ B := fun e => e ▸ hb
    tauto
  have hA (i) (hi : i ∈ A) : ¬ P i := by
    rintro (rfl | ⟨_,h⟩)
    · exact hba (ancSelf _ _ hi)
    exact hn _ h (ancSelf _ _ hi)
  apply DSep.symm
  refine sep_coloring P (fun i hi => Or.inl (mem_singleton.mp hi)) hA ?_
  rw [hu]
  intro c hc i hi ib j hj jb
  by_cases hl : c ∈ L
  · by_cases hcb : c = b
    · subst c
      obtain ⟨p,hp,nb,lo⟩ := hp
      have all (i) (hi : i ∈ insert b (G b)) (hz : i ∉ Z) : P i := by
        by_cases e : i = b
        · exact Or.inl e
        have ni : i ∉ B := fun h => hz (mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simp [e]⟩))
        exact Or.inr ⟨ni,link_step hl (mem_insert_of_mem hp) nb hi ni lo⟩
      exact iff_of_true (all _ hi ib) (all _ hj jb)
    · have ne (i) (hi : i ∈ insert c (G c)) (hz : i ∉ Z) : i ≠ b ∧ i ∉ B := by
        have e : i ≠ b := by
          rintro rfl
          exact (mem_insert.mp hi).elim (Ne.symm hcb) (hs c hl)
        exact ⟨e,fun h => hz (mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simp [e]⟩))⟩
      obtain ⟨ei,ni⟩ := ne _ hi ib
      obtain ⟨ej,nj⟩ := ne _ hj jb
      simp only [P,ei,ej,ni,nj,not_false_eq_true,true_and,false_or]
      exact ⟨link_step hl hi ni hj nj,link_step hl hj nj hi ni⟩
  · obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    have ha := (mem_union.mp hv).resolve_left (fun h =>
      hl (anc_iff_reaches.mpr ⟨v,h,p⟩))
    have pc := (reach_cut_last (Z := insert t B) p).resolve_right hl
    have neg (i) (hi : i ∈ insert c (G c)) (hz : i ∉ Z) : ¬ P i := by
      rintro (rfl | ⟨nb,h⟩)
      · apply hba
        apply anc_iff_reaches.mpr
        refine ⟨v,ha,?_⟩
        rcases mem_insert.mp hi with rfl|he
        · exact p
        · exact p.head he
      · apply hn _ h
        apply anc_iff_reaches.mpr
        refine ⟨v,ha,?_⟩
        rcases mem_insert.mp hi with rfl | hi
        · exact pc
        · exact pc.head (mem_sdiff.mpr ⟨hi,fun h => (mem_insert.mp h).elim
            (fun e => hz (mem_insert.mpr (Or.inl e))) nb⟩)
    exact iff_of_false (neg _ hi ib) (neg _ hj jb)


private theorem touch_closed (G : Graph (Fin n)) (t : Fin n) (Z : Finset (Fin n)) :
    ClosedOn G Z (Touch G t Z) := by
  intro c hc i hi ni j hj nj
  exact ⟨touch_step hc hi ni hj nj, touch_step hc hj nj hi ni⟩

private theorem touch_or_self_closed (G : Graph (Fin n)) (t : Fin n)
    (S : Finset (Fin n)) :
    ClosedOn G S (fun i => i = t ∨ Touch G t (insert t S) i) := by
  intro c hc i hi ni j hj nj
  have hc' : c ∈ ancestors G (insert t S) := anc_sub hc (subset_insert _ _)
  have go (i j : Fin n) (hi : i ∈ insert c (G c)) (ni : i ∉ S)
      (hj : j ∈ insert c (G c)) (nj : j ∉ S)
      (h : i = t ∨ Touch G t (insert t S) i) :
      j = t ∨ Touch G t (insert t S) j := by
    by_cases jt : j = t
    · exact Or.inl jt
    right
    rcases h with rfl | h
    · exact touch_seed hc' hi hj (by simp [jt,nj])
    by_cases it : i = t
    · exact touch_seed hc' (it ▸ hi) hj (by simp [jt,nj])
    exact touch_step hc' hi (by simp [it,ni]) hj (by simp [jt,nj]) h
  exact ⟨go i j hi ni hj nj,go j i hj nj hi ni⟩

private theorem touch_of_path (hG : Acyclic G) {S : Finset (Fin n)}
    {p : Fin n} (h : Reaches (under G S) p t) :
    p = t ∨ Touch G t (insert t S) p := by
  obtain ⟨r,hr⟩ := hG
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head p i he path ih =>
    obtain ⟨he,np⟩ := mem_sdiff.mp he
    have rank := (hr i p he).trans_le
      (rank_le_reaches hr (reaches_sub (fun _ _ h => (mem_sdiff.mp h).1) path))
    have pt : p ≠ t := ne_of_apply_ne r (ne_of_lt rank)
    have hc : i ∈ ancestors G (insert t S) := anc_iff_reaches.mpr
      ⟨t,mem_insert_self _ _,reaches_sub (fun _ _ h => (mem_sdiff.mp h).1) path⟩
    right
    rcases ih with rfl | ih
    · exact touch_seed hc (mem_insert_self _ _) (mem_insert_of_mem he) (by simp [pt,np])
    by_cases it : i = t
    · exact touch_seed hc (it ▸ mem_insert_self i (G i))
        (mem_insert_of_mem he) (by simp [pt,np])
    have ni : i ∉ S := by
      rcases path.cases_head with e | ⟨j,e,_⟩
      · exact (it e).elim
      exact (mem_sdiff.mp e).2
    exact touch_step hc (mem_insert_self _ _) (by simp [it,ni])
      (mem_insert_of_mem he) (by simp [pt,np]) ih

-- Maximal summed variables outside the relevant ancestors have contacts
-- on both sides of their own family. Those contacts violate no_touch.
private theorem reduced_ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    ∀ i ∈ R 2 ∪ R 3, i ∈ ancestors G (insert t (insert y (R 3))) := by
  classical
  obtain ⟨r,rank⟩ := hG
  obtain ⟨_,ta,tb,ya,yb,ab⟩ := apart hr
  let S := R 2 ∪ R 3
  let Z := insert t S
  let E := insert t (insert y (R 3))
  let K := S.filter fun i => i ∉ ancestors G E
  intro i hi
  by_contra hn
  obtain ⟨a,hk,hm⟩ := K.exists_max_image r ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  obtain ⟨ha,ha'⟩ := mem_filter.mp hk
  have nb : a ∉ R 3 := fun h => ha' (ancSelf _ _
    (mem_insert_of_mem (mem_insert_of_mem h)))
  have haA := (mem_union.mp ha).resolve_right nb
  have hat : a ≠ t := ne_of_mem_of_not_mem ha (by simp [S,ta,tb])
  have sink (v) (he : v ∈ E) : ∀ c ∈ ancestors G (insert v S), a ∉ G c := by
    intro c hc e
    obtain ⟨z,hz,p⟩ := anc_iff_reaches.mp hc
    have q : Reaches G a z := p.head e
    rcases mem_insert.mp hz with rfl|hz
    · exact ha' (anc_trans q (ancSelf _ _ he))
    exact (not_lt_of_ge (hm z (mem_filter.mpr ⟨hz, fun h => ha' (anc_trans q h)⟩)))
      ((rank c a e).trans_le (rank_le_reaches rank p))
  obtain ⟨ht,hy⟩ := red.1 _ haA
  rw [eraseA ab haA] at ht hy
  have eZ : insert t (S \ {a}) = Z \ {a} := by
    ext j
    by_cases e : j = a <;> simp [Z,e,hat]
  rw [eZ] at hy
  obtain ⟨p,_,_,pt,pc⟩ := sink_contact ha (by simp [S,ta,tb])
    (sink t (by simp [E])) ht
  have sy : ∀ c ∈ ancestors G (insert y Z), a ∉ G c := by
    intro c hc he
    obtain ⟨j,hj,q⟩ := anc_iff_reaches.mp hc
    rcases mem_insert.mp hj with rfl | hj
    · exact ha' (anc_trans (q.head he) (ancSelf _ _ (by simp [E])))
    exact sink t (by simp [E]) c (anc_iff_reaches.mpr ⟨j,hj,q⟩) he
  obtain ⟨u,nu,_,uy,uc⟩ := sink_contact (mem_insert_of_mem ha)
    (by simp [S,ya,yb,(apart hr).1.symm]) sy hy
  let P (i : Fin n) := i = t ∨ Touch G t Z i
  have clP : ClosedOn G S P := touch_or_self_closed G t S
  have pp : P p := touch_of_path ⟨r,rank⟩ pt
  have parents (k : Fin n) (hk : k ∈ G a) (nk : k ∉ S) : P k := by
    by_contra hn
    apply pc (fun j => ¬ P j)
      (fun c hc i hi ni j hj nj => not_congr (clP c hc i hi ni j hj nj)) ?_ pp
    intro j hj nj h
    exact hn ((clP a (ancSelf _ _ ha) j (mem_insert_of_mem hj) nj
      k (mem_insert_of_mem hk) nk).mp h)
  have tu : Touch G t Z u := by
    apply uc _ (touch_closed G t Z)
    intro k hk nk
    exact (parents k hk (fun h => nk (mem_insert_of_mem h))).resolve_left
      (fun e => nk (mem_insert.mpr (Or.inl e)))
  have au : Active G (R 2) (insert t (R 3)) u := by
    apply uc _ (active_closed G (R 2) (R 3) t)
    intro k hk nk
    exact active_step (ancSelf _ _ (mem_union_left _ haA))
      (mem_insert_self _ _) (by simp [hat,nb]) (mem_insert_of_mem hk)
      (fun h => nk ((insert_subset_insert t subset_union_right) h)) (active_of_mem haA)
  exact no_touch ⟨r,rank⟩ hr hv au uy tu

-- Every relevant family is either an ancestor of t or B, or has a
-- path to y avoiding both t and B.
private theorem family_partition (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    {c : Fin n} (hc : c ∈ ancestors G (insert t (insert y (R 2 ∪ R 3)))) :
    c ∈ ancestors G (insert t (R 3)) ∨
      Reaches (under G (insert t (R 3))) c y := by
  let X := insert t (R 3)
  have aux (p : Reaches G c y) :
      c ∈ ancestors G X ∨ Reaches (under G X) c y := by
    rcases reach_under_or_through X p with h | ⟨v,hv',cv,_⟩
    · exact Or.inr h
    exact Or.inl (anc_trans cv (ancSelf _ _ hv'))
  obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp hc
  rcases mem_insert.mp hv' with he | hv'
  · subst v
    exact Or.inl (anc_iff_reaches.mpr ⟨t,mem_insert_self _ _,p⟩)
  rcases mem_insert.mp hv' with rfl | hs
  · exact aux p
  obtain ⟨u,hu,q⟩ := anc_iff_reaches.mp
    (anc_trans p (reduced_ancestry hG hr hv red _ hs))
  by_cases e : u = y
  · subst u
    exact aux q
  have hx : u ∈ X := by simpa [X,e] using hu
  exact Or.inl (anc_trans q (ancSelf _ _ hx))

private theorem no_linked_A (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    {a : Fin n} (ha : a ∈ R 2) (hl : Linked G t (R 3) a) : False := by
  obtain ⟨hty,ta,tb,ya,yb,ab⟩ := apart hr
  let S := R 2 ∪ R 3
  let X := insert t (R 3)
  let P (i : Fin n) := Linked G t (R 3) i ∧ Active G (R 2) X i
  have pa : P a := ⟨hl,active_of_mem ha⟩
  have py : ¬ P y := fun ⟨l,h⟩ => no_linked_source hG hr hv l h
    (by simp [X,hty.symm,yb] : y ∉ X) (ancSelf _ _ (mem_singleton_self _))
  apply (red.1 a ha).2
  rw [eraseA ab ha]
  apply DSep.symm
  refine sep_coloring P (fun i h => (mem_singleton.mp h).symm ▸ pa)
    (fun i h => (mem_singleton.mp h).symm ▸ py) ?_
  have hu : {a} ∪ {y} ∪ insert t (S \ {a}) = insert t (insert y S) := by
    ext j
    have hh : j = a → j ∈ S := fun e => e ▸ mem_union_left _ ha
    simp only [mem_union,mem_singleton,mem_insert,mem_sdiff]
    tauto
  rw [hu]
  intro c hc i hi ni j hj nj
  have go (i j : Fin n) (hi : i ∈ insert c (G c)) (ni : i ∉ insert t (S \ {a}))
      (hj : j ∈ insert c (G c)) (nj : j ∉ insert t (S \ {a})) (pi : P i) : P j := by
    have free (k) (nk : k ∉ insert t (S \ {a})) : k ∉ X := by
      intro h
      rcases mem_insert.mp h with e | h
      · exact nk (mem_insert.mpr (Or.inl e))
      exact nk (mem_insert_of_mem (mem_sdiff.mpr ⟨mem_union_right _ h,by
        simp [ne_of_mem_of_not_mem h (disjoint_left.mp ab ha)]⟩))
    rcases family_partition hG hr hv red hc with ct | p
    · exact ⟨link_step ct hi (fun h => free _ ni (mem_insert_of_mem h))
        hj (fun h => free _ nj (mem_insert_of_mem h)) pi.1,
        active_step (anc_sub ct subset_union_right)
          hi (free _ ni) hj (free _ nj) pi.2⟩
    exfalso
    apply no_linked_source hG hr hv pi.1 pi.2 (free _ ni)
    apply (mem_ancestors_singleton_iff _ _ _).mpr
    rcases mem_insert.mp hi with rfl | hi
    · exact p
    exact p.head (mem_sdiff.mpr ⟨hi,free _ ni⟩)
  exact ⟨go i j hi ni hj nj,go j i hj nj hi ni⟩

-- Exclude the treatment component by backward induction from A.
-- The only special case is a treatment parent, which is either cut or
-- creates a causal path to the outcome.
private theorem no_inputs (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3))
    {J : Graph (Fin n)} (sub : J.Sub G)
    (cut : t ∈ ancestors G {y} → ∀ i, t ∉ J i) :
    ∀ i, Linked G t (R 3) i → i ∉ ancestors (under J (R 3)) (R 2) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let X := insert t (R 3)
  have go : ∀ k ∈ ancestors (under J (R 3)) (R 2),
      k ∈ ancestors G (R 2 ∪ X) ∧ k ∉ X ∧
      Active G (R 2) X k ∧ ¬ Linked G t (R 3) k := by
    apply back_prop
    · exact fun _ h => ⟨ancSelf _ _ (mem_union_left _ h),
        by simp [X,ne_of_mem_of_not_mem h ta,disjoint_left.mp ab h],
        active_of_mem h,no_linked_A hG hr hv red h⟩
    intro k hk j hj
    obtain ⟨e,nj⟩ := mem_sdiff.mp hj
    have ej := sub k e
    have hc : k ∈ ancestors G (insert t (insert y (R 2 ∪ R 3))) :=
      anc_sub hk.1 (by
        intro i hi
        simp only [X,mem_union,mem_insert] at hi ⊢
        tauto)
    have jt : j ≠ t := by
      rintro rfl
      rcases family_partition hG hr hv red hc with h | p
      · exact hk.2.2.2 (link_step h (mem_insert_of_mem ej) tb (mem_insert_self _ _)
          (fun h => hk.2.1 (mem_insert_of_mem h)) (link_self _ _ _))
      apply cut ((mem_ancestors_singleton_iff _ _ _).mpr
        ((reaches_sub (fun _ _ h => (mem_sdiff.mp h).1) p).head ej)) k e
    have jx : j ∉ X := by simp [X,jt,nj]
    have act := active_step hk.1 (mem_insert_self _ _) hk.2.1
      (mem_insert_of_mem ej) jx hk.2.2.1
    refine ⟨paClosed _ _ hk.1 ej,jx,act,?_⟩
    intro l
    rcases family_partition hG hr hv red hc with h | p
    · exact hk.2.2.2 (link_step h (mem_insert_of_mem ej) nj (mem_insert_self _ _)
        (fun h => hk.2.1 (mem_insert_of_mem h)) l)
    exact no_linked_source hG hr hv l act jx
      ((mem_ancestors_singleton_iff _ _ _).mpr (p.head (mem_sdiff.mpr ⟨ej,jx⟩)))
  exact fun i l h => (go i h).2.2.2 l

private theorem treatment_separation (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    DSep (under G {t}) {t} (R 2) (R 3) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have sub : (under G {t}).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  exact (linked_separation sub tb ta ab
    (no_inputs hG hr hv red sub (fun _ i => by simp [under]))).symm

private theorem noncausal_criterion (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) (nt : t ∉ ancestors G {y}) :
    C.HoldsSets G R := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  have sep : DSep G (R 2) {t} (R 3) := linked_separation (fun _ => Subset.rfl) tb ta ab
    (no_inputs hG hr hv red (fun _ => Subset.rfl) (fun h => (nt h).elim))
  have nanc : ¬ (∃ i ∈ R 0, i ∈ ancestors G (R 1)) := by
    simpa only [hr.treatment,hr.outcome,mem_singleton,exists_eq_left] using nt
  exact Or.inl ⟨by simpa [Crit.HoldsSets,Mut.graphSets,roleUnion] using nanc,Or.inl (by
    simpa [Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment] using sep)⟩

-- Every directed treatment-to-outcome path has to pass through A.
-- Otherwise it either avoids B as well, or gives a forbidden B path.
private theorem mediation_ancestry (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    t ∉ ancestors (under G (R 2)) {y} := by
  intro h
  have p := (mem_ancestors_singleton_iff _ _ _).mp h
  rcases reach_under_or_through (R 3) p with q | ⟨b,hb,tb,by'⟩
  · have eq : under (under G (R 2)) (R 3) = under G (R 2 ∪ R 3) := by
      funext i
      ext j
      simp [under]
      tauto
    rw [eq] at q
    exact no_free_path hG hr hv q
  have sub : (under G (R 2)).Sub G := fun _ _ he => (mem_sdiff.mp he).1
  exact no_B_path hG hr hv hb (reaches_sub sub tb) (reaches_sub sub by')

end Obstacles

section TerminalB
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem sink_active_parent (hr : Binding R t y) {b : Fin n}
    (hb : b ∈ R 3)
    (hs : ∀ c ∈ ancestors G (insert t (R 2 ∪ R 3)), b ∉ G c)
    (hd : ¬ DSep G (R 2) {b} (insert t (R 3 \ {b}))) :
    ∃ p ∈ G b, p ∉ insert t (R 3) ∧ Active G (R 2) (insert t (R 3)) p := by
  classical
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  let X := insert t (R 3)
  let Z := insert t (R 3 \ {b})
  let P (i : Fin n) := i ∉ X ∧ Active G (R 2) X i
  have bt : b ≠ t := ne_of_mem_of_not_mem hb tb
  have hu : R 2 ∪ {b} ∪ Z = insert t (R 2 ∪ R 3) := by
    ext i
    have hh : i = b → i ∈ R 3 := fun e => e ▸ hb
    simp only [Z,mem_union,mem_insert,mem_sdiff,mem_singleton]
    tauto
  by_contra hn
  apply hd
  refine sep_coloring P ?_ ?_ ?_
  · intro a ha
    exact ⟨by simp [X,ne_of_mem_of_not_mem ha ta,disjoint_left.mp ab ha],active_of_mem ha⟩
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    exact fun h => h.1 (mem_insert_of_mem hb)
  · rw [hu]
    intro c hc i hi ni j hj nj
    have step (i j) (hi : i ∈ insert c (G c)) (hj : j ∈ insert c (G c))
        (nj : j ∉ Z) (ip : P i) : P j := by
      by_cases e : j = b
      · subst j
        rcases mem_insert.mp hj with rfl | hj
        · rcases mem_insert.mp hi with rfl | hi
          · exact (ip.1 (mem_insert_of_mem hb)).elim
          exact (hn ⟨i,hi,ip⟩).elim
        exact (hs c hc hj).elim
      have nx : j ∉ X := by
        intro h
        rcases mem_insert.mp h with h | h
        · exact nj (mem_insert.mpr (Or.inl h))
        exact nj (mem_insert_of_mem (mem_sdiff.mpr ⟨h,by simp [e]⟩))
      refine ⟨nx,active_step ?_ hi ip.1 hj nx ip.2⟩
      simpa only [X,union_insert] using hc
    exact ⟨step i j hi hj nj,step j i hj hi ni⟩

private theorem terminal_B_drop (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) {b : Fin n} (hb : b ∈ R 3)
    (hs : ∀ c ∈ ancestors G (insert t (insert y (R 2 ∪ R 3))), b ∉ G c) :
    dropB G t y b (R 2) (R 3 \ {b}) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let A := R 2
  let B := R 3
  let S := A ∪ B
  let Z := insert t S
  have hbs : b ∈ S := mem_union_right _ hb
  have bt : b ≠ t := ne_of_mem_of_not_mem hb tb
  have tS : t ∉ S := by simp [S,A,B,ta,tb]
  have yZ : y ∉ Z := by simp [Z,S,A,B,ty.symm,ya,yb]
  have sinkt : ∀ c ∈ ancestors G (insert t S), b ∉ G c := by
    intro c hc
    exact hs c (anc_sub hc (insert_subset_insert _ (subset_insert y S)))
  have sinky : ∀ c ∈ ancestors G (insert y Z), b ∉ G c := by
    simpa only [Z,insert_comm y t] using hs
  have sinkB : ∀ c ∈ ancestors G (insert t B), b ∉ G c := by
    intro c hc
    exact sinkt c (anc_sub hc (insert_subset_insert _ subset_union_right))
  have ba : b ∉ ancestors G A := by
    intro h
    obtain ⟨a,ha,q⟩ := anc_iff_reaches.mp h
    rcases q.cases_head with rfl | ⟨c,e,p⟩
    · exact disjoint_left.mp ab ha hb
    exact hs c (anc_iff_reaches.mpr
      ⟨a,mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ ha)),p⟩) e
  by_cases dt : DSep G {t} {b} (B \ {b})
  · by_cases ds : DSep G {t} {b} (S \ {b})
    · exact Or.inr (Or.inl ⟨by simpa only [eraseB ab hb] using ds,dt⟩)
    by_cases dy : DSep G {y} {b} (Z \ {b})
    · refine Or.inr (Or.inr ⟨dt,?_⟩)
      have eq : insert t (S \ {b}) = Z \ {b} := by
        ext i
        by_cases e : i = b <;> simp [Z,e,bt]
      change DSep G {y} {b} (insert t (A ∪ (B \ {b})))
      rw [eraseB ab hb]
      change DSep G {y} {b} (insert t (S \ {b}))
      rw [eq]
      exact dy
    obtain ⟨p,hp,np,pt,pc⟩ := sink_contact hbs tS sinkt ds
    obtain ⟨u,hu,nu,uy,uc⟩ := sink_contact (mem_insert_of_mem hbs) yZ sinky dy
    have ad : ¬ DSep G A {b} (insert t (B \ {b})) := by
      intro h
      exact red.2 b hb (Or.inl h)
    obtain ⟨a,ha,na,aa⟩ := sink_active_parent hr hb sinkt ad
    have all_active (k) (hk : k ∈ G b) (nk : k ∉ Z) :
        Active G A (insert t B) k := by
      have nz : k ∉ insert t B := fun h => nk ((insert_subset_insert t subset_union_right) h)
      exact active_step (ancSelf _ _ (mem_union_right _ (mem_insert_of_mem hb)))
        (mem_insert_of_mem ha) na (mem_insert_of_mem hk) nz aa
    have au : Active G A (insert t B) u := uc _ (active_closed G A B t) all_active
    let P (i : Fin n) := i = t ∨ Touch G t Z i
    have clP : ClosedOn G S P := touch_or_self_closed G t S
    have pp : P p := touch_of_path hG pt
    have all_touch (k) (hk : k ∈ G b) (nk : k ∉ Z) : Touch G t Z k := by
      have pk : P k := by
        by_contra hn
        apply pc (fun j => ¬ P j)
          (fun c hc i hi ni j hj nj => not_congr (clP c hc i hi ni j hj nj)) ?_ pp
        intro j hj nj h
        exact hn ((clP b (ancSelf _ _ hbs) j (mem_insert_of_mem hj) nj
          k (mem_insert_of_mem hk) (fun h => nk (mem_insert_of_mem h))).mp h)
      exact pk.resolve_left (fun e => nk (mem_insert.mpr (Or.inl e)))
    have tu : Touch G t Z u := uc _ (touch_closed G t Z) all_touch
    exact (no_touch hG hr hv au uy tu).elim
  · have cut : ∀ i, Linked G t B i →
        i ∉ ancestors (under G (insert t B)) A := by
      have eq : under G (insert t B) = under (under G {t}) B := by
        funext i
        ext j
        simp [under]
        tauto
      rw [eq]
      exact no_inputs hG hr hv red
        (show (under G {t}).Sub G from fun _ _ h => (mem_sdiff.mp h).1)
        (fun _ i => by simp [under])
    exact Or.inl (sink_separation hb tb sinkB (sink_parent hb tb sinkB dt) ba cut)

private theorem reduced_B_nondescendant (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : t ∉ ancestors G (R 3) := by
  obtain ⟨_,ta,tb,_,_,ab⟩ := apart hr
  intro h
  obtain ⟨b,hb,p,hs⟩ := desc_sink hG tb h
  apply red.2 b hb
  apply terminal_B_drop hG hr hv red hb
  intro c hc e
  obtain ⟨v,hv',cv⟩ := anc_iff_reaches.mp hc
  have ca : c ∈ ancestors G (insert t (insert y (R 3))) := by
    apply anc_trans cv
    rcases mem_insert.mp hv' with rfl | hv'
    · exact ancSelf _ _ (mem_insert_self _ _)
    rcases mem_insert.mp hv' with rfl | hv'
    · exact ancSelf _ _ (mem_insert_of_mem (mem_insert_self _ _))
    exact reduced_ancestry hG hr hv red v hv'
  obtain ⟨v,hv',q⟩ := anc_iff_reaches.mp ca
  by_cases eq : v = y
  · subst v
    exact no_B_path hG hr hv hb p (q.head e)
  exact hs c (anc_iff_reaches.mpr ⟨v,by simpa [eq] using hv',q⟩) e

end TerminalB

section BarSeparation
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}

private theorem causal_family_active (hG : Acyclic G) (hr : Binding R t y)
    (ntB : t ∉ ancestors G (R 3)) {c : Fin n} (ct : t ∈ G c)
    (hc : c ∈ ancestors G (insert t (R 2 ∪ R 3))) :
    c ∉ insert t (R 3) ∧ Active G (R 2) (insert t (R 3)) c := by
  obtain ⟨r,rank⟩ := hG
  have nc : c ∉ ancestors G (insert t (R 3)) := by
    intro h
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp h
    rcases mem_insert.mp hv with e | hv
    · subst v
      exact (not_lt_of_ge (rank_le_reaches rank p)) (rank c t ct)
    exact ntB (anc_iff_reaches.mpr ⟨v,hv,p.head ct⟩)
  have path : c ∈ ancestors (under G (insert t (R 3))) (R 2) := by
    obtain ⟨v,hv,p⟩ := anc_iff_reaches.mp hc
    have va : v ∈ R 2 := by
      rcases mem_insert.mp hv with e | hv
      · subst v
        exact (nc (anc_iff_reaches.mpr ⟨t,mem_insert_self _ _,p⟩)).elim
      rcases mem_union.mp hv with hv | hv
      · exact hv
      exact (nc (anc_iff_reaches.mpr ⟨v,mem_insert_of_mem hv,p⟩)).elim
    exact anc_iff_reaches.mpr ⟨v,va,(reach_cut_last p).resolve_right nc⟩
  have ab : Disjoint (R 2) (insert t (R 3)) := by
    obtain ⟨_,ta,_,_,_,ab⟩ := apart hr
    simpa only [disjoint_insert_right] using And.intro ta ab
  exact ⟨fun h => nc (ancSelf _ _ h),active_ancestor path ab⟩

private theorem reduced_bar_separation (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) :
    DSep (bar G {t}) {t} {y} (R 2 ∪ R 3) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ntB := reduced_B_nondescendant hG hr hv red
  let A := R 2
  let B := R 3
  let S := A ∪ B
  let X := insert t B
  let Z := insert t S
  let J := bar G {t}
  let P (i : Fin n) := i = t ∨ (Active G A X i ∧ Touch G t Z i)
  have sub : J.Sub G := by
    intro i j hj
    by_cases it : i = t
    · simp [J,bar,it] at hj
    simpa [J,bar,it] using hj
  have tS : t ∉ S := by simp [S,A,B,ta,tb]
  have yS : y ∉ S := by simp [S,A,B,ya,yb]
  have free (i) (ni : i ∉ S) (it : i ≠ t) : i ∉ Z := by simp [Z,it,ni]
  apply sep_coloring P
  · intro i hi
    exact Or.inl (mem_singleton.mp hi)
  · intro i hi
    obtain rfl := mem_singleton.mp hi
    rintro (e | ⟨ha,ht⟩)
    · exact ty e.symm
    exact no_touch hG hr hv ha .refl ht
  intro c hc i hi ni j hj nj
  have hcG : c ∈ ancestors G (insert t (insert y S)) := by
    obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp hc
    refine anc_iff_reaches.mpr ⟨v,?_,reaches_sub sub p⟩
    simpa only [singleton_union,insert_union] using hv'
  have hs : insert c (J c) ⊆ insert c (G c) := insert_subset_insert _ (sub c)
  by_cases cz : c ∈ ancestors G Z
  · by_cases tc : t ∈ insert c (J c)
    · by_cases ce : c = t
      · subst c
        have eq (k) (hk : k ∈ insert t (J t)) : k = t := by
          simpa [J,bar] using hk
        exact iff_of_true (Or.inl (eq i hi)) (Or.inl (eq j hj))
      have edge : t ∈ G c := (mem_insert.mp (hs tc)).resolve_left (Ne.symm ce)
      obtain ⟨cx,ac⟩ := causal_family_active hG hr ntB edge cz
      have all (k) (hk : k ∈ insert c (J c)) (nk : k ∉ S) : P k := by
        by_cases kt : k = t
        · exact Or.inl kt
        have nz := free k nk kt
        refine Or.inr ⟨?_,touch_seed cz (hs tc) (hs hk) nz⟩
        apply active_step (by simpa only [X,union_insert] using cz)
          (mem_insert_self _ _) cx (hs hk) ?_ ac
        exact fun h => nz ((insert_subset_insert t subset_union_right) h)
      exact iff_of_true (all i hi ni) (all j hj nj)
    · have it : i ≠ t := fun e => tc (e ▸ hi)
      have jt : j ≠ t := fun e => tc (e ▸ hj)
      have iz := free i ni it
      have jz := free j nj jt
      have ix : i ∉ X := fun h => iz ((insert_subset_insert t subset_union_right) h)
      have jx : j ∉ X := fun h => jz ((insert_subset_insert t subset_union_right) h)
      have ac (i j) (hi : i ∈ insert c (J c)) (hj : j ∈ insert c (J c))
          (ix : i ∉ X) (jx : j ∉ X) : Active G A X i → Active G A X j :=
        active_step (by simpa only [X,union_insert] using cz) (hs hi) ix (hs hj) jx
      have tt := touch_closed G t Z c cz i (hs hi) iz j (hs hj) jz
      simp only [P,it,jt,false_or]
      exact and_congr ⟨ac i j hi hj ix jx,ac j i hj hi jx ix⟩ tt
  · have path : Reaches (under G Z) c y := by
      obtain ⟨v,hv',p⟩ := anc_iff_reaches.mp hcG
      have vy : v = y := by
        rcases mem_insert.mp hv' with e | hv'
        · subst v
          exact (cz (anc_iff_reaches.mpr ⟨t,mem_insert_self _ _,p⟩)).elim
        rcases mem_insert.mp hv' with h | h
        · exact h
        exact (cz (anc_iff_reaches.mpr ⟨v,mem_insert_of_mem h,p⟩)).elim
      subst v
      exact (reach_cut_last p).resolve_right cz
    have neg (k) (hk : k ∈ insert c (J c)) (nk : k ∉ S) : ¬ P k := by
      rintro (rfl | ⟨ak,tk⟩)
      · apply no_free_path hG hr hv
        have p : Reaches (under G S) c y := reaches_sub
          (fun _ _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,
            fun h' => (mem_sdiff.mp h).2 (mem_insert_of_mem h')⟩) path
        rcases mem_insert.mp hk with rfl | he
        · exact p
        exact p.head (mem_sdiff.mpr ⟨sub c he,tS⟩)
      by_cases kt : k = t
      · apply no_free_path hG hr hv
        have p : Reaches (under G S) c y := reaches_sub
          (fun _ _ h => mem_sdiff.mpr ⟨(mem_sdiff.mp h).1,
            fun h' => (mem_sdiff.mp h).2 (mem_insert_of_mem h')⟩) path
        subst k
        rcases mem_insert.mp hk with rfl | he
        · exact p
        exact p.head (mem_sdiff.mpr ⟨sub c he,tS⟩)
      apply no_touch hG hr hv ak ?_ tk
      rcases mem_insert.mp hk with rfl | hk
      · exact path
      exact path.head (mem_sdiff.mpr ⟨sub c hk,free k nk kt⟩)
    exact iff_of_false (neg i hi ni) (neg j hj nj)

private theorem reduced_final_criterion (hG : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (red : Reduced G t y (R 2) (R 3)) : C.HoldsSets G R := by
  have nb := reduced_B_nondescendant hG hr hv red
  have asept := treatment_separation hG hr hv red
  have by' := reduced_bar_separation hG hr hv red
  apply Or.inr
  apply Or.inr
  apply Or.inr
  apply Or.inr
  simpa [Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
    using And.intro nb (And.intro asept by')

end BarSeparation

theorem necessary : Formula.SetNecessary F H := by
  intro n G hG R t y hr hv
  have h := reduce_necessary hG (fun R hr hv red => reduced_final_criterion hG hr hv red) hr hv
  clear hr hv
  induction h with
  | base R hc => exact GraphCond.Pruned.base R (Or.inl hc)
  | step R i v hin hd _ ih => exact GraphCond.Pruned.step R i v hin hd ih

end IdTheory.Discovered.Shape18

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape18.F IdTheory.Discovered.Shape18.H :=
  IdTheory.Discovered.Shape18.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape18.F IdTheory.Discovered.Shape18.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape18.necessary

#print axioms IdTheory.Discovered.Shape18.necessary
