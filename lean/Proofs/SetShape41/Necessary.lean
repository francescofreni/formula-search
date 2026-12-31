import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape41

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: (({T} ⊥ {Y} | {} in G[bar T,B]) ∧ (((({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {} in G))))). -/
def C : Crit 4 := (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0])))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [])))))

/-- When a variable `C` may be removed, from A: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); from B: ((({A} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({T} ⊥ {C} | {A, B} in G) ∧ ({T} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({Y} ⊥ {C} | {T, A, B} in G)) ∨ (({A} ⊥ {C} | {B} in G) ∧ ({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G)) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G) ∧ ({T, Y, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [0] [4] [3])) (.or (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])) (.or (.and (.dsep ⟨[], []⟩ [2] [4] [3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.and (.dsep ⟨[], []⟩ [0, 2] [4] [3]) (.dsep ⟨[], []⟩ [0, 1, 2] [4] [3])))))))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({A} ⊥ {T} | {B} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [2] [0] [3])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- A step to Σ_{a} P(a | t) P(y | a): ({T} ⊥ {Y} | {A, B} in G). -/
def W_2 : Crit 4 := (.dsep ⟨[], []⟩ [0] [1] [2, 3])

/-- Its criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C_2 : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- Its removals: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D_2 : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.or (GraphCond.viaWhole W_1 ![[0], [1], [2], [3]] (C_1.pruned D_1))
    (GraphCond.viaWhole W_2 ![[0], [1], [3]] (C_2.pruned D_2)))) D
/-
The necessity argument uses only removals from A and the two whole-set steps.

* The auxiliary result in Small is the set theorem for Shape 14.
* Averaging over the external treatment turns the outer weights into
  P(A,B). At a treatment root or sink the result must equal P(Y).
  The polynomial argument adapted from Shape 17 tests this equality
  on binary models, separating a single term by a zero of its denominator.
* Write Z = A ∪ B. The tests imply separation of T and Y given Z
  after cutting incoming treatment arrows. Either this separation holds
  on G itself (step 2), or T and Z are marginally separated after
  cutting outgoing treatment arrows.
* In the latter case Shape 14 gives separation also given B on the
  treatment-root graph. Comparing colorings of ancestral families for
  B and Z supplies a removable member of A if A is nonempty. With A
  empty the two cut-graph separations suffice for step 1.
-/
namespace Small
def F : Formula (Fin 3) := (.sum {2} (.mul (.prob 2 {0}) (.prob 1 {2})))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))

/-- When a variable `B` may be removed, from A: (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {A} in G)). -/
def D : Fin 1 → Crit 4 := ![(.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [2]))]
-- The reachability, Markov and witness arguments below are adapted from
-- SetShape06. Here every sum and removal acts on a single set A.
set_option maxHeartbeats 1600000
private def Reach {n : ℕ} (G : Graph (Fin n)) (s i : Fin n) : Prop :=
  Relation.ReflTransGen (fun p c => p ∈ G c) s i

private theorem inflate_iterate_fixed {n : ℕ}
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

private theorem seed_mem_ancestors {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) : S ⊆ ancestors G S := by
  have h (k : ℕ) : S ⊆ (addParents G)^[k] S := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans Finset.subset_union_left
  simpa [ancestors] using h n

private theorem ancestors_parent_closed {n : ℕ} (G : Graph (Fin n))
    (S : Finset (Fin n)) {i j : Fin n}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have hf : addParents G (ancestors G S) = ancestors G S := by
    simpa [ancestors] using
      inflate_iterate_fixed (addParents G) (fun _ => Finset.subset_union_left) S
  rw [← hf]
  simp only [addParents, mem_union, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨i, hi, hj⟩

private theorem mem_ancestors_iff_reaches {n : ℕ} (G : Graph (Fin n))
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
      exact SetTools.markov hG M hd.symm w
    simp only [chain M A {t} v, he, const_cond M.joint ha hvt]
    rw [← tot M {y} A hyv ha z, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  · have he (w : ∀ i, Fin (card i)) :
        cond M.joint {y} (insert v A) w = cond M.joint {y} A w :=
      SetTools.markov hG M hd w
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

theorem removed (hr : Binding R t y) (i : Fin 1) (v : Fin n) :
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

theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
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

-- Noisy binary copying in a subgraph, with one-point spaces on U.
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
  different : ∀ i ∉ U, Reach G s i → x 0 i ≠ x 1 i
  rootMass : ∀ b, (15 / 16 : ℝ) < model.doJoint {s} (x b) (x b)
  obsMass : ∀ b, (15 / 32 : ℝ) < model.joint (x b)

private theorem copyWitness {n : ℕ} (G : Graph (Fin n)) (s : Fin n)
    (U : Finset (Fin n)) (hs : s ∉ U) (hU : ∀ i j, i ∈ U → i ∉ G j) :
    Nonempty (CopyWitness G s U) := by
  classical
  let R (i : Fin n) : Prop := i ∉ U ∧ Reach G s i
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
        insert_subset h (fun _ he => ancestors_parent_closed G _ h he)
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
      exact Or.inr ⟨ancestors_parent_closed G _ (seed_mem_ancestors _ _ ha) he,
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
      insert_subset hl (fun _ he => ancestors_parent_closed G _ hl he)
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
  exact fun j hj ja hh => hn ((hc a (seed_mem_ancestors _ _ ha) j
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
  · exact fun i hi p => h i p (seed_mem_ancestors _ _ hi)
  rw [union_empty]
  exact fun c hc _ i hi p => h i p (ancestors_parent_closed _ _ hc hi)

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
    · exact no i ((p.trans q).head hi) (ancestors_parent_closed G _ hc hi) iy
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
    exact no_color_bridge hr hv (seed_mem_ancestors _ _ (mem_singleton_self t)) ht huy hu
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

end Small

open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
abbrev X (n : ℕ) := Fin n → Fin 2
theorem total (hg : Acyclic G) (M : Net G) (x : X n) : marg M.joint ∅ x = 1 := by
  rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hg]

theorem margT (hg : Acyclic G) (M : Net G) (i : Fin n) (x : X n) :
    cond M.joint {i} ∅ x = marg M.joint {i} x := by
  rw [cond, union_empty, total hg, div_one]

def oneAt (t : Fin n) (x : X n) := Function.update x t 1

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

-- Composition and contraction for singleton endpoints.
theorem unite {a b c : Fin n}
    (hg : Acyclic G) (h : DSep G {a} {b} Z) (e : DSep G {a} {c} Z) :
    DSep G {a} {b,c} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  have d : DSep G {i} {j} Z := by
    rcases mem_insert.mp hj with rfl|p
    · exact h
    · rwa [mem_singleton.mp p]
  have q := markov hg M d (nil (Fin n))
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem byCond {a b : Fin n} (hg : Acyclic G)
    (h : ∀ M : Net G, cond M.joint {a} (insert b Z) (nil _) =
        cond M.joint {a} Z (nil _)) : DSep G {a} {b} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  have q := h M
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem addCond {a b c : Fin n} (hg : Acyclic G)
    (h : DSep G {a} {b} Z)
    (e : DSep G {a} {c} Z ∨ DSep G {a} {c} (insert b Z)) :
    DSep G {a} {b} (insert c Z) := by
  rcases e with e|e
  · have s := unite hg h e
    apply byCond hg
    intro M
    have p := markov hg M s (nil _)
    have q := markov hg M e (nil _)
    simp only [insert_union,singleton_union] at p q
    exact p.trans q.symm
  · have d : DSep G {a} {c} Z := by
      apply byCond hg
      intro M
      have eq (x : X n) : cond M.joint {a} (insert b (insert c Z)) x =
          cond M.joint {a} Z x := by
        rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
      by_cases hb : b ∈ insert c Z
      · simpa only [insert_eq_of_mem hb] using eq (nil _)
      by_cases ba : b = a
      · subst b
        by_cases ha : a ∈ Z
        · simp [cond,ha,massPos M,div_self]
        exact (noSelf ha M (by
          have hh := markov hg M h (nil _)
          simp only [cond,singleton_union] at hh
          exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp hh))).elim
      have u := cond_total M.joint (v := a) hb (Ne.symm ba) (nil _) (fun _ => pos M _ _)
      have hb' := (not_or.mp (mt mem_insert.mpr hb)).2
      simp only [eq,condEq M.joint (show b ∉ ({a} : Finset _) ∪ Z by simp [ba,hb']),
        ← sum_mul,sum_cond_one M.joint hb _ (pos M _ _),one_mul] at u
      exact u
    apply byCond hg
    intro M
    rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
    exact (by simpa only [singleton_union] using (markov hg M d (nil _)).symm)

theorem barSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

theorem underSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem rootEffect (hg : Acyclic G) (h : G t = ∅) (M : Net G) (x : X n) :
    M.effect t y x = cond M.joint {y} {t} x := by
  have eq (S : Finset (Fin n)) : marg M.joint (insert t S) x =
      M.cpt t x (x t) * marg (M.doJoint {t} x) S x := by
    unfold marg
    rw [mul_sum]
    simp only [sum_filter, mem_insert, forall_eq_or_imp]
    refine sum_congr rfl fun w _ => ?_
    by_cases hs : ∀ i ∈ S, w i = x i
    · by_cases ht : w t = x t
      · have e := M.local_ t w x (by simp [h])
        simp only [ht,true_and,ite_true,Model.doJoint,mem_singleton,forall_eq,
          ← erase_eq,decomp M t w,e]
      · simp [ht,Model.doJoint]
    · simp [hs]
  have e := eq ∅
  rw [insert_empty_eq,marg_empty,M.sum_doJoint hg,mul_one] at e
  rw [cond,union_comm,singleton_union,eq,e,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  rfl

theorem flipLaw (M : Net G) (t : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (flipAt t (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (flipAt t z) (if i = t then u else flipBit u)
    local_ := by
      intro i z w e
      have h : M.cpt i (flipAt t z) = M.cpt i (flipAt t w) :=
        M.local_ _ _ _ fun j hj => by simp [flipAt,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (flipAt t z)
      by_cases e : i = t
      · simpa [e] using h
      rw [Fin.sum_univ_two] at h ⊢
      simpa [e,flipBit,add_comm] using h }
  refine ⟨N,fun S => ?_⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (flipEquiv t)
  intro z
  have eq : flipEquiv t z = flipAt t z := rfl
  rw [eq]
  have same (i) : flipAt t z i = flipAt t (nil _) i ↔ z i = 0 := by
    by_cases e : i = t
    · simp [e,flipAt,nil]
    simp only [flipAt,e,ite_false,nil]
    exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl

theorem differs (hg : Acyclic G) (ht : t ∉ Z) (hk : k ∈ Z)
    (h : ¬ DSep G {t} {k} (Z.erase k)) :
    ∃ M : Net G, cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _) := by
  by_contra! he
  have kt : k ≠ t := by rintro rfl; contradiction
  apply h
  apply distinguish hg ht hk (z := flipAt t (nil _)) (by simp [kt,flipAt,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := flipLaw M t
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ at e
  rw [hn,hn,hn] at e
  rw [he M,cond,e]
  exact marg_congr _ _ (by simp [flipAt,nil])

theorem genMarg (G : Graph (Fin n)) (Z : Finset (Fin n)) (t : Fin n) :
    Generic G (fun M => cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _)) := by
  apply genLaw _ (fun p => mass p ({t} ∪ Z) - mass p {t} * mass p Z)
  · intro M
    rw [cond, ne_eq,div_eq_iff (massPos M _ _),ne_eq,sub_eq_zero]
    rfl
  · exact fun M N => (massPoly M N _).sub ((massPoly M N _).mul (massPoly M N _))

theorem constantCond (hg : Acyclic G) (ht : t ∉ Z)
    (h : ∀ (M : Net G) (x : X n), cond M.joint {t} Z x = cond M.joint {t} ∅ x) :
    DSep G {t} Z ∅ := by
  apply complete hg
  intro i hi v hv M
  obtain rfl := mem_singleton.mp hi
  let x := nil (Fin n)
  have iv : i ≠ v := by rintro rfl; contradiction
  have d : Disjoint (Z.erase v) ({v} : Finset _) := by simp
  have d' : Disjoint (Z.erase v) (insert i {v}) := by simp [ht]
  have e := sumMargSet M.joint d x
  have a := sumMargSet M.joint d' x
  have ev : Z.erase v ∪ {v} = Z := by rw [union_comm,singleton_union,insert_erase hv]
  rw [union_insert,ev] at a
  rw [ev] at e
  have b : marg M.joint (insert i {v}) x =
      marg M.joint {i} x * marg M.joint {v} x := by
    rw [← a,← e,mul_sum]
    apply sum_congr rfl
    intro z hz
    have p := h M z
    rw [margT hg,cond,singleton_union,div_eq_iff (massPos M _ _)] at p
    rw [p]
    congr 1
    exact marg_congr _ _ (fun j hj => memOff.mp hz _ (by rw [mem_singleton.mp hj]; simp [ht]))
  rw [cross,insert_empty_eq,insert_empty_eq]
  change marg _ _ x * marg _ ∅ x - marg _ _ x * marg _ _ x = 0
  rw [total hg,b,mul_one,sub_self]

theorem restore (S : Finset (Fin n)) (hs : S ⊆ Z)
    (h : DSep (under G S) {t} {y} Z) : DSep G {t} {y} Z := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert k S hk ih =>
    have eq : under G (insert k S) = under (under G S) {k} := by
      funext i
      ext j
      simp [under]
      tauto
    rw [eq] at h
    exact ih (fun i hi => hs (mem_insert_of_mem hi)) (uncutCond (hs (mem_insert_self _ _)) h)

-- Hold every use of the treatment fixed at its observed value.
def freeze (M : Net G) (t : Fin n) (x : X n) : Net (under G {t}) where
  cpt i z := M.cpt i (Function.update z t (x t))
  local_ i z w e := M.local_ _ _ _ fun j hj => by
    by_cases h : j = t
    · simp [h]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
      exact e j (mem_sdiff.mpr ⟨hj,by simp [h]⟩)
  pos := fun _ _ _ => M.pos _ _ _
  norm := fun _ _ => M.norm _ _

theorem frozen (hg : Acyclic G) (h : DSep (under G {t}) {t} {y} Z)
    (M : Net G) (x : X n) :
    cond M.joint {y} (insert t Z) x = cond (freeze M t x).joint {y} Z x := by
  have e (S : Finset (Fin n)) (ht : t ∈ S) :
      marg M.joint S x = marg (freeze M t x).joint S x := by
    unfold marg
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    · next p =>
      have eq : Function.update z t (x t) = z := by rw [← p t ht,Function.update_eq_self]
      simp only [Model.joint,freeze,eq]
    · rfl
  have d := markov (acyclic_subgraph hg (underSub _ _)) (freeze M t x) h.symm x
  rw [singleton_union] at d
  rw [← d,cond,cond,e _ (by simp),e _ (by simp)]

theorem combine (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z)
    (h : DSep (under G {t}) {t} {y} Z) (p : DSep (bar G {t}) {t} {y} Z) :
    DSep G {t} {y} Z := by
  apply DSep.symm
  apply byCond hg
  intro M
  let N : Net (bar G {t}) := {
    cpt := (reset M t).cpt
    pos := (reset M t).pos
    norm := (reset M t).norm
    local_ := by
      intro i z w e
      by_cases k : i = t
      · simp [reset,toss,k]
      · exact (reset M t).local_ _ _ _ (by simpa [bar,k] using e) }
  have a := acyclic_subgraph hg (underSub G {t})
  have s (x : X n) : cond M.joint {y} (insert t Z) x = cond N.joint {y} Z x := by
    have q := markov (acyclic_subgraph hg (barSub _ _)) N p.symm x
    rw [singleton_union] at q
    rw [← q]
    change _ = cond (reset M t).joint {y} (insert t Z) x
    rw [frozen hg h,frozen hg h]
    have same := sameMarginSink a (t := t) (by simp [under]) (freeze (reset M t) t x)
      (freeze M t x) (fun i hi => by simp [freeze,reset,toss,hi])
    rw [cond,cond,same _ (by simp [ty,ht]),same _ ht]
  rw [s,cond_total M.joint ht ty.symm _ (fun _ => pos M _ _)]
  simp only [s,condEq N.joint (show t ∉ ({y} : Finset _) ∪ Z by simp [ht,ty]),← sum_mul,
    sum_cond_one M.joint ht _ (pos M _ _),one_mul]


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


/- The average over the external treatment has weight P(A,B).
   When the treatment is a root or a sink the right hand side
   of the averaged identity is the observational margin of Y. -/
def score (P : Law (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) (x : X n) :=
  ∑ z ∈ off (insert t Z) x, cond P Z ∅ z * (cond P {t} ∅ z *
    cond P {y} (insert t Z) z)

def Good (G : Graph (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) :=
  ∀ (M : Net G) x, score M.joint t y Z x = cond M.joint {y} ∅ x

theorem drop (hg : Acyclic G) (_ht : t ∉ Z) (_hy : y ∉ Z)
    (hk : k ∉ Z) (kt : k ≠ t) (ky : k ≠ y)
    (hd : DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z))
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  intro M x
  rw [← hv M x,score,score,insert_comm t k,sum_off_insert (by simp [kt,hk] : k ∉ insert t Z)]
  refine sum_congr rfl fun z _ => ?_
  have e := eliminatePair M (A := Z) (D := ∅) (Y := {y}) (E := insert t Z)
    (c := k) (by simp [hk]) (by simp [ky,kt,hk]) (by
      rcases hd with d|d
      · right
        intro w
        rw [union_empty,← singleton_union,markov hg M d.symm]
      · left
        intro w
        rw [← singleton_union,markov hg M d]) z
  simp only [condEq _ (show k ∉ ({t} : Finset _) ∪ (∅ : Finset _) by simp [kt]),
    mul_left_comm _ (cond M.joint {t} ∅ z),← mul_sum,e]

theorem pole (hg : Acyclic G) (hv : Good G t y Z)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t Z) = 0)
    (hn : ∀ z ∈ (off (insert t Z) (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t Z) z ≠ 0) :
    mass (line M N u) Z * mass (line M N u) {t} *
      mass (line M N u) (insert y (insert t Z)) = 0 := by
  let D := insert t Z
  let x := nil (Fin n)
  refine isolateRatio (show x ∈ off D x by simp [off])
    (fun z s => marg (line M N s) D z)
    (fun z s => marg (line M N s) Z z * marg (line M N s) {t} z *
      marg (line M N s) (insert y D) z)
    (fun s => mass (line M N s) {y}) u (massPoly M N _) (fun _ => margPoly M N _ _)
    (fun _ => ((margPoly M N _ _).mul (margPoly M N _ _)).mul (margPoly M N _ _))
    ?_ (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn
  intro s hs he
  have eq := hv (along M N s hs he) x
  simp only [score,cond,union_empty,total hg,div_one,singleton_union,← mul_assoc,
    ← mul_div_assoc] at eq
  exact eq

-- One isolated zero contradicts the averaged equation whenever
-- the outcome still depends on the selected sink.
theorem exclude (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y)
    (hb : k ∉ B) (he : insert t Z = insert k B)
    (M : Net G) (hc : cross M.joint B k y ≠ 0)
    (hd : ∀ z ∈ (off B (nil (Fin n))).erase (nil _), Different B k z M)
    (hm : k = t → cond M.joint {k} B (nil _) ≠ marg M.joint {k} (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {k} B x
  have er : r = marg M.joint (insert k B) x / marg M.joint B x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
  have zx : x k = 0 := rfl
  have h₀ : mass (line M N u) (insert t Z) = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert t Z) z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z k = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off B x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = k
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'
  have h₂ : marg (line M N u) (insert t Z) (oneAt t x) ≠ 0 := by
    apply h₁
    · refine memOff.mpr fun i hi => Function.update_of_ne ?_ _ _
      exact fun e => hi (e.symm ▸ mem_insert_self _ _)
    · intro e
      have := congrFun e t
      simp [oneAt,x,nil] at this
  have h₃ : mass (line M N u) {t} ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases e : k = t
    · subst t
      rw [← insert_empty_eq,hs _ (notMem_empty _),ite_eq_left zx,total hg,mul_one,insert_empty_eq]
      exact sub_ne_zero.mpr (Ne.symm (hm rfl))
    · rw [hu _ (by simp [e])]
      exact massPos _ _ _
  have ez : Function.update x t 0 = x := by
    exact Function.update_eq_self t x
  have em := sum_marg_insert (line M N u) ht x
  change marg _ _ x = 0 at h₀
  rw [Fin.sum_univ_two,ez,h₀,zero_add] at em
  have hz := pole hg hv M N u h₀ (fun z hz =>
    h₁ z (mem_of_mem_erase hz) (ne_of_mem_erase hz))
  have nz : mass (line M N u) Z ≠ 0 := by
    change marg _ _ x ≠ 0
    rw [← em]
    exact h₂
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero nz h₃)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y k,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

theorem subGood {H : Graph (Fin n)} (hs : H.Sub G) (hv : Good G t y Z) :
    Good H t y Z := fun M x => hv (M.lift hs) x

-- Other sink variables can be ignored in tests by making them independent.
theorem smaller (hg : Acyclic G) (rt : G t = ∅)
    (ht : t ∉ insert k Z) (hy : y ∉ insert k Z)
    (hk : k ∉ Z) (ho : ∀ i, k ∉ G i)
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  simp only [mem_insert,not_or] at ht hy
  let H := bar G {k}
  have hs : H.Sub G := barSub _ _
  have ha := acyclic_subgraph hg hs
  have hh : H t = ∅ := by simp [H,bar,ht.1,rt]
  have hd : Detached H k :=
    ⟨by simp [H,bar],fun j h => ho j (hs _ h)⟩
  have hv' := drop ha ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1)
    (.inl (sepDetached hd ht.1 ht.2 hk)) (subGood hs hv)
  intro M x
  let N : Net H := {
    cpt := (reset M k).cpt
    norm := (reset M k).norm
    pos := (reset M k).pos
    local_ := by
      intro i z w h
      by_cases e : i = k
      · simp [reset,toss,e]
      · exact (reset M k).local_ _ _ _ (by simpa [H,bar,e] using h) }
  have e (S : Finset (Fin n)) (hk : k ∉ S) (z : X n) :
      marg M.joint S z = marg N.joint S z :=
    (sameMarginSink hg ho M (reset M k) (fun i hi => by simp [reset,toss,hi]) S hk z).symm
  have c (U W : Finset (Fin n)) (hu : k ∉ U) (hw : k ∉ W) (z : X n) :
      cond M.joint U W z = cond N.joint U W z := by
    rw [cond,cond,e W hw,e _ (by simp [hu,hw])]
  have kt : k ∉ ({t} : Finset _) := by simp [Ne.symm ht.1]
  have ky : k ∉ ({y} : Finset _) := by simp [Ne.symm hy.1]
  simp only [score,c Z ∅ hk (notMem_empty _),c {t} ∅ kt (notMem_empty _),
    c {y} (insert t Z) ky (by simp [Ne.symm ht.1,hk]),c {y} ∅ ky (notMem_empty _)]
  exact hv' N x

def Sinks (G : Graph (Fin n)) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j, i ∉ G j

-- If a second sink cannot distinguish the chosen sink's conditional
-- probabilities, delete that second sink and apply induction.
theorem sinkDrop (hg : Acyclic G) (rt : G t = ∅) (kt : k ≠ t) (ky : k ≠ y)
    (ho : ∀ i, k ∉ G i) (ht : t ∉ Z) (hy : y ∉ Z) (hk : k ∉ Z)
    (hs : Sinks G Z) (hv : Good G t y (insert k Z)) :
    DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z) := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ v ∈ Z, DSep G {k} {v} (insert t (Z.erase v))
    · obtain ⟨v,hvZ,hd⟩ := h
      have ne : v ≠ k := by rintro rfl; contradiction
      have e : insert v (insert k (Z.erase v)) = insert k Z := by rw [insert_comm,insert_erase hvZ]
      have g : Good G t y (insert k (Z.erase v)) :=
        smaller hg rt (by rw [e]; simp [Ne.symm kt,ht]) (by rw [e]; simp [Ne.symm ky,hy])
          (by simp [ne]) (hs v hvZ) (by rw [e]; exact hv)
      rcases ih _ (erase_ssubset hvZ) (fun h => ht (mem_of_mem_erase h))
        (fun h => hy (mem_of_mem_erase h)) (fun h => hk (mem_of_mem_erase h))
        (fun i hi => hs i (mem_of_mem_erase hi)) g with d|d
      · left
        simpa only [insert_erase hvZ] using (addCond hg d.symm (.inr hd)).symm
      · right
        simpa only [insert_comm v t,insert_erase hvZ] using (addCond hg d.symm (.inl hd)).symm
    by_cases h₁ : DSep G {t} {k} Z
    · exact .inl h₁
    right
    by_contra h₂
    have hb : k ∉ insert t Z := by simp [kt,hk]
    have full : ∀ v ∈ insert t Z, ¬ DSep G {k} {v} ((insert t Z).erase v) := by
      intro v he
      rcases mem_insert.mp he with rfl|he
      · rw [erase_insert ht]
        exact fun p => h₁ p.symm
      · have vt : v ≠ t := by rintro rfl; contradiction
        rw [erase_insert_of_ne vt.symm]
        exact fun p => h ⟨_,he,p⟩
    obtain ⟨M,hc,hd⟩ := separate (y := y) hg hb full (fun e => h₂ e.symm)
    exact exclude hg (by simp [Ne.symm kt,ht]) hv ho ky hb (insert_comm _ _ _) M hc hd
      (fun e => (kt e).elim)

theorem rootSep (hg : Acyclic G) (rt : G t = ∅) (_ty : t ≠ y) (h0 : DSep G {t} {y} ∅)
    (ht : t ∉ Z) (hy : y ∉ Z) (hs : Sinks G Z) (hv : Good G t y Z) :
    DSep G {t} {y} Z := by
  induction Z using Finset.induction_on with
  | empty => exact h0
  | @insert k Z hk ih =>
    simp only [mem_insert,not_or] at ht hy
    have sk := hs k (mem_insert_self _ _)
    have s : Sinks G Z := fun i hi => hs i (mem_insert_of_mem hi)
    have d := sinkDrop hg rt (Ne.symm ht.1) (Ne.symm hy.1) sk ht.2 hy.2 hk s hv
    have a := ih ht.2 hy.2 s (drop hg ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1) d hv)
    rcases d with d|d
    · exact addCond hg a (.inl d)
    · exact (addCond hg a.symm (.inr d)).symm

theorem sinkT (hg : Acyclic G) (ht : t ∉ Z) (ty : t ≠ y)
    (ho : ∀ i, t ∉ G i) (hv : Good G t y Z)
    (full : ∀ v ∈ Z, ¬ DSep G {t} {v} (Z.erase v)) (ne : Z.Nonempty) :
    DSep G {t} {y} Z := by
  by_contra bad
  obtain ⟨v,hvZ⟩ := ne
  let S := (off Z (nil (Fin n))).erase (nil _)
  obtain ⟨M,hc,hd⟩ := separate hg ht full bad
  have g : Generic G (fun M => cross M.joint Z t y ≠ 0) :=
    genLaw _ (fun P => cross P Z t y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany S (Different (G := G) Z t) (fun _ _ => genDiff _ _ _ _)
    (fun i hi => ⟨M,hd i hi⟩)
  obtain ⟨N,⟨c,d⟩,p⟩ := meet (genAnd g e.1) (genMarg G Z t) ⟨M,hc,hd⟩
    (differs hg ht hvZ (full v hvZ))
  exact exclude hg ht hv ho ty ht rfl N c d (fun _ => p)

theorem underCase (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z) (hy : y ∉ Z)
    (ho : ∀ i, t ∉ G i) (hv : Good G t y Z) :
    (∀ (M : Net G) (x : X n), cond M.joint {t} Z x = cond M.joint {t} ∅ x) ∨
    DSep G {t} {y} Z := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ k ∈ Z, DSep G {t} {k} (Z.erase k)
    · obtain ⟨k,hk,hd⟩ := h
      have ht' : t ∉ Z.erase k := fun h => ht (mem_of_mem_erase h)
      have hy' : y ∉ Z.erase k := fun h => hy (mem_of_mem_erase h)
      have g := drop hg ht' hy' (notMem_erase k Z) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction) (.inl hd) (by rwa [insert_erase hk])
      rcases ih _ (erase_ssubset hk) ht' hy' g with p|p
      · left
        intro M x
        have a := markov hg M hd x
        rw [singleton_union,insert_erase hk] at a
        exact a.trans (p M x)
      · exact .inr (by simpa only [insert_erase hk] using addCond hg p (.inl hd))
    by_cases he : Z.Nonempty
    · have d := sinkT hg ht ty ho hv (fun i hi hi' => h ⟨i,hi,hi'⟩) he
      exact .inr d
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact .inl (fun _ _ => rfl)

variable {A : Finset (Fin n)} {card : Fin n → ℕ}

abbrev Asn (card : Fin n → ℕ) := ∀ j, Fin (card j)

def inner (P : Asn card → ℝ) (t y : Fin n) (Z : Finset (Fin n)) (x : Asn card) :=
  ∑ u, cond P {t} ∅ (Function.update x t u) *
    cond P {y} (insert t Z) (Function.update x t u)

def actual (P : Asn card → ℝ) (t y : Fin n) (A B : Finset (Fin n)) (x : Asn card) :=
  ∑ z ∈ off (A ∪ B) x, cond P A B z * (cond P B {t} z * inner P t y (A ∪ B) z)

theorem readF (hr : Binding R t y) (P : Asn card → ℝ) (x : Asn card) :
    (F.bindSets R).eval P x = actual P t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, singleton_union, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob]
  unfold actual
  refine sum_congr rfl fun z _ => ?_
  have eq (f : Asn card → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  exact congrArg _ (congrArg _ (eq (fun w => cond P {t} ∅ w *
    cond P {y} (insert t (R 2 ∪ R 3)) w)))

theorem avgFormula (hr : Binding R t y) (M : Net G) (x : X n) :
    (∑ u, cond M.joint {t} ∅ (Function.update x t u) *
      (F.bindSets R).eval M.joint (Function.update x t u)) =
      score M.joint t y (R 2 ∪ R 3) x := by
  obtain ⟨_,ta,tb,_,_,_⟩ := apart hr
  let Z := R 2 ∪ R 3
  have ht : t ∉ Z := by simp [Z,ta,tb]
  let f := fun z : X n => cond M.joint (R 2) (R 3) z *
    (cond M.joint (R 3) {t} z * inner M.joint t y Z z)
  have h : (∑ u, cond M.joint {t} ∅ (Function.update x t u) *
      (F.bindSets R).eval M.joint (Function.update x t u)) =
      ∑ z ∈ off (insert t Z) x, cond M.joint {t} ∅ z * f z := by
    rw [← singleton_union,splitSum (by simp [ht] : Disjoint ({t} : Finset _) Z),
      ← insert_empty_eq,sum_off_insert (notMem_empty _),off_empty,sum_singleton]
    refine sum_congr rfl fun u _ => ?_
    rw [readF hr,actual,mul_sum]
    refine sum_congr rfl fun w hw => ?_
    have hc : cond M.joint {t} ∅ (Function.update x t u) = cond M.joint {t} ∅ w :=
      cond_congr _ _ _ (by simp only [union_empty,mem_singleton,forall_eq]; exact
        ((memOff.mp hw) t ht).symm)
    rw [insert_empty_eq,hc]
  rw [h,score,sum_off_insert ht,sum_off_insert ht]
  refine sum_congr rfl fun z _ => ?_
  have prod (w : X n) : cond M.joint {t} ∅ w * f w =
      cond M.joint (R 2) (R 3) w * (cond M.joint (insert t (R 3)) ∅ w *
        inner M.joint t y Z w) := by
    have e := condChain M {t} (R 3) ∅ w
    rw [union_empty,union_comm,singleton_union] at e
    rw [e]
    unfold f
    ring
  have inn (u : Fin 2) :
      inner M.joint t y Z (Function.update z t u) = inner M.joint t y Z z := by
    simp only [inner,Function.update_idem]
  have eq : cond M.joint Z ∅ z =
      cond M.joint (R 3) ∅ z * cond M.joint (R 2) (R 3) z := by
    simpa only [union_empty] using condChain M (R 3) (R 2) ∅ z
  simp only [prod,inn,condEq _ ht,condEq _ (show t ∉ (R 2 ∪ R 3) ∪ ∅ by simp [ta,tb]),
    ← mul_sum,← sum_mul,sumCond M (show t ∉ R 3 ∪ ∅ by simp [tb])]
  change _ = cond _ Z ∅ z * inner M.joint t y Z z
  rw [eq]
  ring

theorem sinkEffect (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (ty : t ≠ y)
    (M : Net G) (x : X n) : M.effect t y x = cond M.joint {y} ∅ x := by
  have ht : t ∉ ({y} : Finset _) := by simp [ty]
  rw [margT hg,← sum_marg_insert _ ht]
  simp only [margFix M ht]
  rw [sum_comm,Model.effect,marg]
  simp only [sum_filter,mem_insert,forall_eq_or_imp,mem_singleton,forall_eq,Model.doJoint]
  refine sum_congr rfl fun a _ => ?_
  by_cases hy : a y = x y
  · by_cases ha : a t = x t
    · simp only [ha,hy,ite_true,true_and,← erase_eq]
      have f (b : Fin 2) : M.joint (Function.update a t b) =
          M.cpt t a b * ∏ i ∈ univ.erase t, M.cpt i a (a i) := by
        have e (i) : M.cpt i (Function.update a t b) = M.cpt i a :=
          M.local_ _ _ _ fun j hj => Function.update_of_ne
            (show j ≠ t by rintro rfl; exact ho _ hj) _ _
        rw [decomp M t,e,Function.update_self]
        congr 1
        exact prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
      simp only [f,← sum_mul,M.norm,one_mul]
    · simp [ha,hy]
  · simp [hy]

theorem averaged (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : G t = ∅ ∨ ∀ i, t ∉ G i) : Good G t y (R 2 ∪ R 3) := by
  intro M x
  have ty := (apart hr).1
  rw [← avgFormula hr]
  simp only [hv (fun _ => 2) M]
  rcases h with h|h
  · simp only [rootEffect hg h]
    exact (cond_total M.joint (notMem_empty t) ty.symm x (fun _ => pos M _ _)).symm
  · simp only [sinkEffect hg h ty,condEq _ (show t ∉ ({y} : Finset _) ∪ ∅ by simp [ty]),
      ← sum_mul,sum_cond_one M.joint (notMem_empty _) _ (pos M _ _),one_mul]

theorem sepOfPaint {X Y : Finset (Fin n)}
    (h : Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z) : DSep G X Y Z := by
  refine ⟨paintedSep h,paintedSep ?_⟩
  rw [union_comm Y]
  exact mirror h

theorem rootZero (hg : Acyclic G) (rt : G t = ∅) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) (hs : Sinks G (R 2 ∪ R 3)) :
    DSep G {t} {y} ∅ := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  let Z := R 2 ∪ R 3
  have ht : t ∉ Z := by simp [Z,ta,tb]
  have hy : y ∉ Z := by simp [Z,ya,yb]
  let K := bar G Z
  have sub : K.Sub G := barSub _ _
  have ac := acyclic_subgraph hg sub
  have root : K t = ∅ := by simp [K,bar,ht,rt]
  have good := averaged ac hr (fun card => (hv card).anti sub) (.inl root)
  have sep : DSep K (R 3) {t} ∅ := by
    apply sepOfPaint
    refine ⟨fun i => i ∈ Z,fun _ h _ => mem_union_right _ h,by simpa using ht,?_⟩
    intro c hc i hi j hj _ _
    by_cases e : c ∈ Z
    · simp [K,bar,e] at hi hj
      rw [hi,hj]
    have no (u) (hu : u ∈ insert c (K c)) : u ∉ Z := by
      rcases mem_insert.mp hu with rfl|hu
      · exact e
      exact fun p => hs _ p c (sub c hu)
    exact iff_of_false (no _ hi) (no _ hj)
  have d : DSep K {t} {y} ∅ := by
    apply DSep.symm
    apply byCond ac
    intro M
    let x := nil (Fin n)
    rw [insert_empty_eq,← rootEffect ac root,← ((hv (fun _ => 2)).anti sub) M,readF hr,
      ← good M,score,sum_off_insert ht,actual]
    refine sum_congr rfl fun z _ => ?_
    have p := markov ac M sep z
    rw [union_empty] at p
    have q := condChain M (R 3) (R 2) ∅ z
    rw [union_empty] at q
    simp only [condEq _ (show t ∉ (R 2 ∪ R 3) ∪ ∅ by simp [ta,tb]),← mul_sum,p,q]
    unfold inner
    ring
  let S := ({t} : Finset _) ∪ {y} ∪ (∅ : Finset (Fin n))
  have avoid (i) (hi : i ∈ ancestors G S) : i ∉ Z := by
    intro h
    obtain ⟨w,hw,e⟩ := anc_iff_reaches.mp hi
    have eq := no_out_reaches (hs _ h) e
    subst w
    simp [S] at hw
    rcases hw with rfl|rfl <;> contradiction
  have anc : ancestors G S ⊆ ancestors K S := by
    intro i hi
    obtain ⟨w,hw,e⟩ := anc_iff_reaches.mp hi
    refine anc_iff_reaches.mpr ⟨w,hw,?_⟩
    induction e using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl
    | @head a b p r ih =>
      have h : b ∈ ancestors G S := anc_iff_reaches.mpr ⟨w,hw,r⟩
      exact (ih h).head (by simpa [K,bar,avoid b h] using p)
  apply transferSep d
  intro i j _ _ e
  refine ⟨anc e.1,anc e.2.1,?_⟩
  rcases e.2.2 with p|p|⟨c,hc,p,q⟩
  · exact .inl (by simpa [K,bar,avoid i e.1] using p)
  · exact .inr (.inl (by simpa [K,bar,avoid j e.2.1] using p))
  · exact .inr (.inr ⟨c,anc hc,by simpa [K,bar,avoid c hc] using p,by simpa [K,bar,avoid c hc] using q⟩)

theorem cuts (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    DSep G {t} {y} (R 2 ∪ R 3) ∨
    (DSep (under G {t}) {t} (R 2 ∪ R 3) ∅ ∧
      DSep (bar G {t}) {t} {y} (R 2 ∪ R 3)) := by
  obtain ⟨ty,ta,tb,ya,yb,_⟩ := apart hr
  let Z := R 2 ∪ R 3
  have ht : t ∉ Z := by simp [Z,ta,tb]
  have hy : y ∉ Z := by simp [Z,ya,yb]
  have hb : DSep (bar G {t}) {t} {y} Z := by
    let K := under (bar G {t}) Z
    have hs : K.Sub G := fun i => (underSub _ _ i).trans (barSub _ _ i)
    have sink : Sinks K Z := fun _ hi _ e => (mem_sdiff.mp e).2 hi
    have v : SetFormula.ValidAll K (F.bindSets R) t y := fun c => (hv c).anti hs
    have rt : K t = ∅ := by simp [K,under,bar]
    have ac := acyclic_subgraph hg hs
    exact restore Z Subset.rfl (rootSep ac rt ty (rootZero ac rt hr v sink)
      ht hy sink (averaged ac hr v (.inl rt)))
  have hu := acyclic_subgraph hg (underSub G {t})
  have ho : ∀ i, t ∉ under G {t} i := by simp [under]
  have g := averaged hu hr (fun c => (hv c).anti (underSub _ _)) (.inr ho)
  rcases underCase hu ty ht hy ho g with h|h
  · exact .inr ⟨constantCond hu ht h,hb⟩
  · exact .inl (combine hg ty ht h hb)

-- When Y ignores the inner treatment, marginalize the whole of A.
def regroupB (R : Fin 4 → Finset (Fin n)) : Fin 3 → Finset (Fin n) :=
  regroup ![[0], [1], [3]] R

theorem bindB (hr : Binding R t y) : Binding (regroupB R) t y := by
  constructor
  · simp [regroupB,regroup,roleUnion,hr.treatment]
  · simp [regroupB,regroup,roleUnion,hr.outcome]
  · intro i j hij
    have eq (k : Fin 3) : regroupB R k = R (![0,1,3] k) := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl|rfl|rfl <;> simp [regroupB,regroup,roleUnion]
    rw [eq,eq]
    apply hr.disjoint
    exact (show Function.Injective (![0,1,3] : Fin 3 → Fin 4) by
      unfold Function.Injective
      decide).ne hij

theorem viaB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : DSep G {t} {y} (R 2 ∪ R 3)) :
    SetFormula.ValidAll G (Small.F.bindSets (regroupB R)) t y := by
  intro card M x
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have e (z : Asn card) :
      inner M.joint t y (R 2 ∪ R 3) z = cond M.joint {y} (R 2 ∪ R 3) z := by
    have d (w : Asn card) : cond M.joint {y} (insert t (R 2 ∪ R 3)) w =
        cond M.joint {y} (R 2 ∪ R 3) w := by
      simpa only [singleton_union] using markov hg M h.symm w
    simp only [inner,d,condEq _ (show t ∉ ({y} : Finset _) ∪ (R 2 ∪ R 3) by simp [ty,ta,tb]),
      ← sum_mul]
    rw [sum_cond_one M.joint (notMem_empty _) _ (by
      rw [marg_empty,← M.doJoint_empty z,M.sum_doJoint hg]
      norm_num),one_mul]
  rw [← hv card M, readF hr,actual]
  have q : regroupB R 2 = R 3 := by simp [regroupB,regroup,roleUnion]
  have eval : (Small.F.bindSets (regroupB R)).eval M.joint x =
      ∑ z ∈ off (R 3) x, cond M.joint (R 3) {t} z * cond M.joint {y} (R 3) z := by
    simp only [Small.F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
      SetFormula.eval_prob,singleton_biUnion,(bindB hr).treatment,(bindB hr).outcome,q]
    rfl
  rw [eval,union_comm (R 2) (R 3),splitSum ab.symm]
  refine sum_congr rfl fun z _ => ?_
  have d : Disjoint (R 2) ({y} ∪ R 3) := by simp [ya,ab]
  have m := sumMargSet M.joint d z
  rw [cond,cond,← m, sum_div,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have offw : ∀ i ∉ R 2, w i = z i := by simpa [off] using hw
  have ee : cond M.joint (R 3) {t} w = cond M.joint (R 3) {t} z := by
    apply cond_congr
    intro i hi
    apply offw
    rcases mem_union.mp hi with p|p
    · exact disjoint_right.mp ab p
    · rwa [mem_singleton.mp p]
  have ez : marg M.joint (R 3) z = marg M.joint (R 3) w :=
    marg_congr _ _ (fun i hi => (offw i (disjoint_right.mp ab hi)).symm)
  rw [union_comm (R 3) (R 2),e,ee,mul_left_comm (cond M.joint (R 2) _ _),
    ← condChain M,cond,cond,union_comm {y} (R 2),union_assoc,ez]


section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
open Function
-- Shrinking either side and moving some of its nodes to the conditioning
-- set can only shrink the ancestral graph and the set of reachable nodes.
private theorem restrictDir {X Y Z X' Y' Z' : Finset ι} (h : DSepDir G X Y Z)
    (hx : X' ⊆ X) (hy : Y' ⊆ Y) (hz : Z ⊆ Z')
    (hs : X' ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z) : DSepDir G X' Y' Z' := by
  have ha : ancestors G (X' ∪ Y' ∪ Z') ⊆ ancestors G (X ∪ Y ∪ Z) := by
    unfold ancestors
    induction Fintype.card ι with
    | zero => exact hs
    | succ k ih =>
      rw [iterate_succ_apply', iterate_succ_apply']
      refine union_subset_union ih ?_
      intro j hj
      obtain ⟨hu, i, hi, e⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨hu, i, ih hi, e⟩
  unfold DSepDir at h ⊢
  dsimp only at h ⊢
  refine Finset.disjoint_of_subset_right (sdiff_subset_sdiff hy hz)
    (Finset.disjoint_of_subset_left ?_ h)
  induction Fintype.card ι with
  | zero => exact sdiff_subset_sdiff hx hz
  | succ k ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    refine union_subset_union ih ?_
    intro j hj
    obtain ⟨hu, hjz, i, hi, hiA, hjA, he⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hu, fun h' => hjz (hz h'), i, ih hi, ha hiA, ha hjA, ?_⟩
    rcases he with e | e | ⟨c, hc, e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr ⟨c, ha hc, e⟩)

private theorem restrictSep {X Y Z Y' Z' : Finset ι} (h : DSep G X Y Z)
    (hy : Y' ⊆ Y) (hz : Z ⊆ Z') (hs : Z' ⊆ Y ∪ Z) : DSep G X Y' Z' := by
  have sub : X ∪ Y' ∪ Z' ⊆ X ∪ Y ∪ Z := by
    rw [union_assoc, union_assoc]
    exact union_subset_union Subset.rfl (union_subset (hy.trans subset_union_left) hs)
  refine ⟨restrictDir h.1 Subset.rfl hy hz sub, restrictDir h.2 hy Subset.rfl hz ?_⟩
  rwa [union_comm Y' X, union_comm Y X]
end

theorem extendMarg (hg : Acyclic G) (h : DSep G {t} {y} ∅)
    (d : DSep G {t} B ∅) : DSep G {t} {y} B := by
  induction B using Finset.induction_on with
  | empty => exact h
  | @insert b B hb ih =>
    have p := ih (restrictSep d (subset_insert _ _) Subset.rfl (empty_subset _))
    have q := sepMove d (mem_insert_self b B)
    rw [erase_insert hb,union_empty] at q
    exact addCond hg p (.inl q)

-- On a root treatment graph every branch of the smaller criterion
-- separates T and Y given the full set, even before its pruning.
theorem smallRoot {S : Fin 3 → Finset (Fin n)} (hg : Acyclic G) (rt : G t = ∅)
    (hr : Binding S t y) (p : Crit.Pruned Small.C Small.D G S) :
    DSep G {t} {y} (S 2) := by
  induction p with
  | base S h =>
    have eq : bar G {t} = G := by
      funext i
      by_cases e : i = t <;> simp [bar,e,rt]
    simp [Small.C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,eq] at h
    rcases h with ⟨d,e⟩|⟨d,e⟩|⟨_,d⟩
    · exact extendMarg hg d e
    · exact (extendMarg hg d.symm e.symm).symm
    · exact d
  | step S i v hv hd _ ih =>
    obtain rfl : i = 0 := by omega
    change v ∈ S 2 at hv
    have q := ih (Small.removed hr 0 v)
    change DSep G {t} {y} (Function.update S 2 (S 2 \ {v}) 2) at q
    rw [Function.update_self] at q
    have e : insert v (S 2 \ {v}) = S 2 := by rw [← erase_eq,insert_erase hv]
    rcases (Small.dropA_iff G hr v).mp hd with d|d
    · exact e ▸ addCond hg q (.inl d)
    · exact e ▸ (addCond hg q.symm (.inl d)).symm

theorem rootB (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (h : DSep (bar G {t}) {t} {y} (R 2 ∪ R 3)) :
    DSep (bar G {t}) {t} {y} (R 3) := by
  have ha := acyclic_subgraph hg (barSub G {t})
  have v := viaB ha hr (fun c => (hv c).anti (barSub _ _)) h
  have q := smallRoot ha (by simp [bar]) (bindB hr)
    (Small.necessary _ _ ha _ _ _ (bindB hr) v)
  simpa [regroupB,regroup,roleUnion] using q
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
  have hx : X \ Z ⊆ R := subset_iterate_finset L (fun _ => subset_union_left) _ _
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

theorem colors {X Y : Finset (Fin n)} (d : DSep G X Y Z) :
    Painting G (ancestors G (X ∪ Y ∪ Z)) X Y Z := by
  obtain ⟨P,p,q,s⟩ := moral_region G d
  exact ⟨P,p,q,fun c hc i hi j hj ni nj =>
    ⟨s c hc i hi ni j hj nj,s c hc j hj nj i hi ni⟩⟩

theorem ancMono (h : A ⊆ B) : ancestors G A ⊆ ancestors G B := by
  intro i hi
  obtain ⟨w,hw,p⟩ := anc_iff_reaches.mp hi
  exact anc_iff_reaches.mpr ⟨w,h hw,p⟩

theorem ancAlong {i j : Fin n} (p : Reaches G i j) (hj : j ∈ ancestors G Z) :
    i ∈ ancestors G Z := by
  obtain ⟨w,hw,q⟩ := anc_iff_reaches.mp hj
  exact anc_iff_reaches.mpr ⟨w,hw,p.trans q⟩

-- At a treatment sink, ancestors of the treatment are disjoint from
-- ancestors of Z. Cutting its incoming arrows therefore cannot hide
-- an association of a member of Z with Y given the treatment and the rest.
theorem liftOutcome {a : Fin n} (ty : t ≠ y) (ht : t ∉ insert a Z)
    (hy : y ∉ insert a Z)
    (u : DSep (under G {t}) {t} (insert a Z) ∅)
    (d : DSep (bar G {t}) {y} {a} (insert t Z)) :
    DSep G {y} {a} (insert t Z) := by
  let U := under G {t}
  let K := bar G {t}
  let L := insert a Z
  let S := ({y} : Finset _) ∪ {a} ∪ insert t Z
  have se : S = insert y (insert t L) := by
    simp only [S,L,singleton_union,insert_union]
    rw [insert_comm a t]
  have yS : y ∈ S := by simp [S]
  have ho : ∀ i, t ∉ U i := by simp [U,under]
  have no (i) (p : Reaches U i t) (h : i ∈ ancestors U L) : False := by
    obtain ⟨w,hw,r⟩ := anc_iff_reaches.mp h
    exact not_sep_of_common_source U U (fun _ => Subset.rfl) t w ∅
      (notMem_empty _) (notMem_empty _) (fun _ _ _ => notMem_empty _) i p r
      (restrictSep u (singleton_subset_iff.mpr hw) Subset.rfl (empty_subset _))
  have move (i j) (p : Reaches U i j) (ne : j ≠ t) : Reaches K i j :=
    reaches_sub (isolate_sub _ _) (under_reaches_isolate_bar ne p)
  obtain ⟨P,yes,neg,cl⟩ := colors d
  have nP (i) (p : Reaches U i y) (ni : i ∉ ancestors U L) : P i := by
    induction p using Relation.ReflTransGen.head_induction_on with
    | refl => exact yes _ (mem_singleton_self _) (by simp [ty.symm,(not_or.mp (mt mem_insert.mpr hy)).2])
    | @head b c bc cy ih =>
      have nc : c ∉ ancestors U L := fun h => ni (paClosed _ _ h bc)
      have bt : b ≠ t := by rintro rfl; exact ho _ bc
      have ct : c ≠ t := by rintro rfl; exact ty (no_out_reaches ho cy).symm
      have bz : b ∉ Z := fun h => ni (ancSelf _ _ (mem_insert_of_mem h))
      have cz : c ∉ Z := fun h => nc (ancSelf _ _ (mem_insert_of_mem h))
      have bc' : b ∈ K c := by simpa [K,bar,ct] using (underSub G {t} c bc)
      exact (cl c (anc_iff_reaches.mpr ⟨y,yS,move c y cy ty.symm⟩)
        b (mem_insert_of_mem bc') c (mem_insert_self _ _) (by simp [bt,bz]) (by simp [ct,cz])).mpr (ih nc)
  apply uncutCond (mem_insert_self t Z)
  apply sepOfPaint
  refine ⟨fun i => P i ∨ Reaches U i t,fun i hi e => .inl (yes i hi e),?_,?_⟩
  · intro i hi e
    exact not_or.mpr ⟨neg i hi e,fun p => no i p (ancSelf U L
      (by rw [mem_singleton.mp hi]; exact mem_insert_self _ _))⟩
  intro c hc i hi j hj ei ej
  change c ∈ ancestors U S at hc
  by_cases ct : Reaches U c t
  · have all (b) (h : b ∈ insert c (U c)) : Reaches U b t := by
      rcases mem_insert.mp h with rfl|h
      · exact ct
      exact ct.head h
    exact iff_of_true (.inr (all _ hi)) (.inr (all _ hj))
  have ne : c ≠ t := by rintro rfl; exact ct .refl
  have cf : insert c (U c) ⊆ insert c (K c) := by
    simp only [K,bar,mem_singleton,ne,ite_false]
    exact insert_subset_insert _ (underSub G {t} c)
  have ck : c ∈ ancestors K S := by
    obtain ⟨w,hw,r⟩ := anc_iff_reaches.mp hc
    exact anc_iff_reaches.mpr ⟨w,hw,move c w r (by rintro rfl; exact ct r)⟩
  by_cases h : c ∈ ancestors U L
  · have all (b) (hb : b ∈ insert c (U c)) : ¬ Reaches U b t :=
      fun p => no b p ((insert_subset h (paClosed U L h)) hb)
    change (P i ∨ Reaches U i t) ↔ (P j ∨ Reaches U j t)
    rw [or_iff_left (all i hi),or_iff_left (all j hj)]
    exact cl c ck i (cf hi) j (cf hj) ei ej
  · have cy : Reaches U c y := by
      obtain ⟨w,hw,r⟩ := anc_iff_reaches.mp hc
      rw [se] at hw
      rcases mem_insert.mp hw with rfl|hw
      · exact r
      rcases mem_insert.mp hw with rfl|hw
      · exact (ct r).elim
      exact (h (anc_iff_reaches.mpr ⟨w,hw,r⟩)).elim
    have nz : c ∉ insert t Z := fun p => (mem_insert.mp p).elim ne
      (fun e => h (ancSelf _ _ (mem_insert_of_mem e)))
    have all (b) (hb : b ∈ insert c (U c)) (nb : b ∉ insert t Z) : P b :=
      (cl c ck c (mem_insert_self _ _) b (cf hb) nz nb).mp (nP c cy h)
    exact iff_of_true (.inl (all i hi ei)) (.inl (all j hj ej))

-- A conditioned sink can be given the common color of its parents.
theorem openSink {L : Finset (Fin n)} {a : Fin n}
    (ht : t ∉ insert a Z) (hy : y ∉ insert a Z)
    (s : Tip G L a) (h : Painting G L {t} {y} (insert a Z)) :
    Painting G L {t} {y} Z := by
  obtain ⟨P,p,q,h⟩ := h
  simp only [mem_insert,not_or] at ht hy
  let b := ∃ i ∈ insert a (G a), i ∉ insert a Z ∧ P i
  let Q := fun i => if i = a then b else P i
  have old (i) (e : i ≠ a) : Q i ↔ P i := by simp [Q,e]
  refine ⟨Q,?_,?_,?_⟩
  · intro i hi _
    obtain rfl := mem_singleton.mp hi
    exact (old _ ht.1).mpr (p _ (mem_singleton_self _) (by simp [ht]))
  · intro j hj _
    obtain rfl := mem_singleton.mp hj
    exact fun e => q _ (mem_singleton_self _) (by simp [hy]) ((old _ hy.1).mp e)
  intro c hc i hi j hj ei ej
  by_cases ca : c = a
  · subst c
    have all (k) (hk : k ∈ insert a (G a)) (ek : k ∉ Z) : Q k ↔ b := by
      by_cases ka : k = a
      · simp [Q,ka]
      have kn : k ∉ insert a Z := by simp [ka,ek]
      rw [old k ka]
      refine ⟨fun e => ⟨k,hk,kn,e⟩,?_⟩
      rintro ⟨l,hl,ln,e⟩
      exact (h a hc l hl k hk ln kn).mp e
    exact (all _ hi ei).trans (all _ hj ej).symm
  have ne (k) (hk : k ∈ insert c (G c)) : k ≠ a := by
    rintro rfl
    exact (mem_insert.mp hk).elim (Ne.symm ca) (s.last c hc)
  exact (old i (ne _ hi)).trans ((h c hc i hi j hj (by simp [ne _ hi,ei])
    (by simp [ne _ hj,ej])).trans (old j (ne _ hj)).symm)

-- If the two separations with and without A hold, we can release
-- at least one member of A while retaining a coloring of all ancestors.
theorem release (hg : Acyclic G) (ht : t ∉ A ∪ B) (hy : y ∉ A ∪ B)
    (h : DSep G {t} {y} (A ∪ B)) (d : DSep G {t} {y} B) (abD : Disjoint A B) (ha : A.Nonempty) :
    ∃ a ∈ A, Painting G (ancestors G ({t} ∪ {y} ∪ (A ∪ B)))
      {t} {y} ((A ∪ B).erase a) := by
  let S := ({t} : Finset _) ∪ {y} ∪ (A ∪ B)
  let S₀ := ({t} : Finset _) ∪ {y} ∪ B
  let L := ancestors G S
  let K := ancestors G S₀
  by_cases sub : L ⊆ K
  · obtain ⟨a,aa⟩ := ha
    have ab := disjoint_left.mp abD aa
    have le : B ⊆ (A ∪ B).erase a := fun i hi =>
      mem_erase.mpr ⟨ne_of_mem_of_not_mem hi ab,mem_union_right _ hi⟩
    obtain ⟨P,p,q,u⟩ := colors d
    exact ⟨a,aa,P,fun i hi e => p i hi (fun r => e (le r)),
      fun i hi e => q i hi (fun r => e (le r)),
      fun c hc i hi j hj ei ej => u c (sub hc) i hi j hj (fun r => ei (le r)) (fun r => ej (le r))⟩
  have ne : (L \ K).Nonempty := by
    by_contra e
    exact sub fun i hi => Classical.byContradiction (fun p => e ⟨i,mem_sdiff.mpr ⟨hi,p⟩⟩)
  obtain ⟨rank,lt⟩ := hg
  obtain ⟨a,aa,mx⟩ := exists_max_image (L \ K) rank ne
  obtain ⟨al,ak⟩ := mem_sdiff.mp aa
  have tip : Tip G L a := by
    refine ⟨al,fun _ hi => paClosed G S hi,?_⟩
    intro j hj e
    have nj : j ∉ K := fun p => ak (paClosed G S₀ p e)
    exact (not_lt_of_ge (mx j (mem_sdiff.mpr ⟨hj,nj⟩))) (lt _ _ e)
  have am : a ∈ S := (ancShrink (S := S) rfl tip).1
  have ma : a ∈ A := by
    rcases mem_union.mp am with p|p
    · exact (ak (ancSelf G S₀ (mem_union_left _ p))).elim
    exact (mem_union.mp p).resolve_right (fun q => ak (ancSelf G S₀ (mem_union_right _ q)))
  have e : insert a ((A ∪ B).erase a) = A ∪ B := insert_erase (mem_union_left _ ma)
  exact ⟨a,ma,openSink (by rwa [e]) (by rwa [e]) tip (by rw [e]; exact colors h)⟩

theorem side {a : Fin n} (_ht : t ∉ insert a Z) (_hy : y ∉ insert a Z)
    (h : Painting G (ancestors G ({t} ∪ {y} ∪ insert a Z)) {t} {y} Z) :
    DSep G {t} {a} Z ∨ DSep G {y} {a} (insert t Z) := by
  obtain ⟨P,p,q,h⟩ := h
  by_cases pa : P a
  · right
    apply DSep.symm
    apply sepOfPaint
    have eq : ({a} : Finset _) ∪ {y} ∪ insert t Z = {t} ∪ {y} ∪ insert a Z := by
      ext i
      simp only [mem_union,mem_singleton,mem_insert]
      tauto
    rw [eq]
    exact ⟨P,by simpa using (fun _ : a ∉ insert t Z => pa),
      fun i hi e => q i hi (fun r => e (mem_insert_of_mem r)),
      fun c hc i hi j hj ei ej => h c hc i hi j hj (fun r => ei (mem_insert_of_mem r))
        (fun r => ej (mem_insert_of_mem r))⟩
  · left
    apply sepOfPaint
    have sub : ({t} : Finset _) ∪ {a} ∪ Z ⊆ {t} ∪ {y} ∪ insert a Z := by
      intro i hi
      simp only [mem_union,mem_singleton,mem_insert] at hi ⊢
      tauto
    exact ⟨P,p,by simpa using (fun _ : a ∉ Z => pa),fun c hc => h c (ancMono sub hc)⟩

theorem findDrop (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (u : DSep (under G {t}) {t} (R 2 ∪ R 3) ∅)
    (h : DSep (bar G {t}) {t} {y} (R 2 ∪ R 3))
    (ha : (R 2).Nonempty) : ∃ a ∈ R 2, (D 0).HoldsSets G (isolateRole R 0 a) := by
  obtain ⟨ty,ta,tb,ya,yb,ab⟩ := apart hr
  have ht : t ∉ R 2 ∪ R 3 := by simp [ta,tb]
  have hy : y ∉ R 2 ∪ R 3 := by simp [ya,yb]
  obtain ⟨a,aa,m⟩ := release (acyclic_subgraph hg (barSub _ _)) ht hy h (rootB hg hr hv h) ab ha
  refine ⟨a,aa,(dropA_iff G hr a).mpr ?_⟩
  let Z := (R 2 ∪ R 3).erase a
  have e : insert a Z = R 2 ∪ R 3 := insert_erase (mem_union_left _ aa)
  have eq : R 2 \ {a} ∪ R 3 = Z := by
    have na : a ∉ R 3 := disjoint_left.mp ab aa
    ext i
    by_cases p : i = a <;> simp [p,na,Z]
  rw [eq]
  have ht' : t ∉ insert a Z := by rwa [e]
  have hy' : y ∉ insert a Z := by rwa [e]
  rcases side (G := bar G {t}) ht' hy' (by rw [e]; exact m) with p|p
  · left
    have k := sepMove u (mem_union_left (R 3) aa)
    rw [union_empty] at k
    exact combine hg (ne_of_mem_of_not_mem aa ta).symm
      (fun q => ht (mem_of_mem_erase q)) k p
  · right
    exact liftOutcome ty ht' hy' (by rwa [e]) p

-- Only the removal rules for A are needed. First hold the internal
-- treatment value fixed, then sum out the selected variable.
theorem dropA (hg : Acyclic G) (M : Model G (fun i => Fin (card i)))
    (hk : k ∉ A ∪ B) (kt : k ≠ t) (ky : k ≠ y) (ht : t ∉ A ∪ B)
    (hd : DSep G {t} {k} (A ∪ B) ∨ DSep G {y} {k} (insert t (A ∪ B)))
    (x : Asn card) :
    actual M.joint t y (insert k A) B x = actual M.joint t y A B x := by
  rw [actual,actual,insert_union,sum_off_insert hk]
  refine sum_congr rfl fun z _ => ?_
  have kb : k ∉ B := fun e => hk (mem_union_right _ e)
  have h₁ : k ∉ B ∪ ({t} : Finset _) := by simp [kb,kt]
  have h₂ : k ∉ ({y} : Finset _) ∪ insert t (A ∪ B) := by simp [hk,kt,ky]
  have h₃ : k ∉ ({t} : Finset _) ∪ (∅ : Finset _) := by simp [kt]
  have h₅ : t ∉ ({k} : Finset _) ∪ (A ∪ B) := by simp [kt.symm,ht]
  have chain (v : Fin (card k)) :
      cond M.joint (insert k A) B (Function.update z k v) =
      cond M.joint A B z * cond M.joint {k} (A ∪ B) (Function.update z k v) := by
    rw [← singleton_union,condChain M,condEq _ hk]
  simp only [inner,mul_sum,condEq _ h₁]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let w := Function.update z t u
  have e (v : Fin (card k)) : Function.update (Function.update z k v) t u =
      Function.update w k v := Function.update_comm kt _ _ _
  simp only [e,condEq _ h₃,insert_comm t k]
  rcases hd with d|d
  · have ec (v : Fin (card k)) : cond M.joint {k} (A ∪ B) (Function.update z k v) =
        cond M.joint {k} (insert t (A ∪ B)) (Function.update w k v) := by
      rw [← e,← singleton_union t,markov hg M d.symm,condEq _ h₅]
    have combineY (a : Asn card) :
        cond M.joint {k} (insert t (A ∪ B)) a * cond M.joint {y} (insert k (insert t (A ∪ B))) a =
        cond M.joint (insert k {y}) (insert t (A ∪ B)) a := by
      simpa only [singleton_union, pair_comm k y] using
        (condChain M {k} {y} (insert t (A ∪ B)) a).symm
    simp only [chain,ec,mul_assoc,mul_left_comm (cond M.joint {k} _ _) (cond M.joint B _ _),
      mul_left_comm (cond M.joint {k} _ _) (cond M.joint {t} ∅ _),
      combineY,← mul_sum,sumCond M h₂]
    rfl
  · have ec (a : Asn card) : cond M.joint {y} (insert k (insert t (A ∪ B))) a =
        cond M.joint {y} (insert t (A ∪ B)) a := by
      simpa only [singleton_union] using markov hg M d a
    simp only [ec,condEq _ h₂,← sum_mul,sumCond M hk]
    rfl

theorem removeValid (hg : Acyclic G) (hr : Binding R t y)
    (hv : SetFormula.ValidAll G (F.bindSets R) t y)
    (hk : k ∈ R 2) (d : (D 0).HoldsSets G (isolateRole R 0 k)) :
    SetFormula.ValidAll G (F.bindSets (remove R 0 k)) t y := by
  intro card M x
  obtain ⟨_,ta,tb,ya,_,ab⟩ := apart hr
  have p := dropA hg M (A := R 2 \ {k}) (B := R 3)
    (by simp [disjoint_left.mp ab hk]) (ne_of_mem_of_not_mem hk ta) (ne_of_mem_of_not_mem hk ya)
    (by simp [ta,tb]) ((dropA_iff G hr k).mp d) x
  rw [← erase_eq,insert_erase hk,erase_eq] at p
  rw [← hv card M x,readF hr,readF (removed hr 0 k),p]
  change actual _ _ _ (Function.update R 2 (R 2 \ {k}) 2)
      (Function.update R 2 (R 2 \ {k}) 3) _ = _
  rw [Function.update_self,Function.update_of_ne (by decide)]

theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  induction hm : (R 2).card using Nat.strong_induction_on generalizing R with
  | ind m ih =>
    rcases cuts hg hr hv with w|⟨u,p⟩
    · apply GraphCond.Pruned.base
      refine Or.inr (Or.inr ⟨?_,?_⟩)
      · simpa [W_2,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome] using w
      · exact Small.necessary n G hg (regroupB R) t y (bindB hr) (viaB hg hr hv w)
    by_cases ha : (R 2).Nonempty
    · obtain ⟨a,aa,d⟩ := findDrop hg hr hv u p ha
      apply GraphCond.Pruned.step R 0 a aa d
      have lt : (remove R 0 a 2).card < m := by
        change (Function.update R 2 (R 2 \ {a}) 2).card < m
        rw [Function.update_self,← erase_eq]
        exact (card_erase_lt_of_mem aa).trans_eq hm
      exact ih _ lt _ (removed hr 0 a) (removeValid hg hr hv aa d) rfl
    · have empty := not_nonempty_iff_eq_empty.mp ha
      apply GraphCond.Pruned.base
      refine Or.inr (Or.inl ⟨?_,?_⟩)
      · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,empty]
          using (sepEmpty G {t} (R 3)).symm
      · apply Crit.Pruned.base
        have eq : regroup ![[0], [1], [2], [3]] R = R := by
          funext i
          rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl|rfl|rfl|rfl <;>
            simp [regroup,roleUnion]
        rw [eq]
        simp only [C_1,Crit.HoldsSets,Mut.graphSets,roleUnion,List.toFinset_cons,List.toFinset_nil,
          biUnion_insert,biUnion_empty,union_empty,hr.treatment,hr.outcome,under_empty,bar_empty]
        exact Or.inr ⟨u,p⟩

end

end IdTheory.Discovered.Shape41

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape41.F IdTheory.Discovered.Shape41.H :=
  IdTheory.Discovered.Shape41.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape41.F IdTheory.Discovered.Shape41.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape41.necessary

#print axioms IdTheory.Discovered.Shape41.necessary
