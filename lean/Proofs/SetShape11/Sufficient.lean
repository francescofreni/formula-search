import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia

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
/-- Iterating an extensive map for the number of vertices reaches a fixed point. -/
private theorem closure_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Finset ι → Finset ι) (hsub : ∀ U, U ⊆ f U) (S : Finset ι) :
    f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S := by
  let U : ℕ → Finset ι := fun i => f^[i] S
  have step (i : ℕ) : U (i + 1) = f (U i) :=
    Function.iterate_succ_apply' _ _ _
  let N := Fintype.card ι
  change f (U N) = U N
  by_contra h
  have strict (i : ℕ) (hi : i ≤ N) : U i ⊂ U (i + 1) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨by rw [step]; exact hsub _, ?_⟩
    intro he
    have fixed : f (U i) = U i := (step i).symm.trans he.symm
    have e : U N = U i := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hi
      rw [hj, Nat.add_comm]
      exact (Function.iterate_add_apply _ _ _ _).trans (Function.iterate_fixed fixed j)
    exact h (e ▸ fixed)
  have lower (i : ℕ) (hi : i ≤ N + 1) : i ≤ (U i).card := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have hlt := Finset.card_lt_card (strict i (by omega))
      have hle := ih (by omega)
      omega
  have hle := lower (N + 1) le_rfl
  have hu : (U (N + 1)).card ≤ N := Finset.card_le_univ _
  omega

private theorem ancestors_closed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Graph ι) (S : Finset ι) : addParents G (ancestors G S) = ancestors G S :=
  closure_fixed (addParents G) (fun _ => subset_union_left) S

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

private theorem paClosed (G : Graph ι) (S : Finset ι)
    {i : ι} (hi : i ∈ ancestors G S) : G i ⊆ ancestors G S := by
  intro j hj
  rw [← ancestors_closed G S]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem ancSelf (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  suffices ∀ k : ℕ, S ⊆ (addParents G)^[k] S from this _
  intro k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun i hi => mem_union_left _ (ih hi)

private theorem anc_le {U S : Finset ι} {K : Graph ι} (hs : S ⊆ U)
    (hp : ∀ i ∈ U, K i ⊆ U) : ancestors K S ⊆ U := by
  suffices ∀ n : ℕ, (addParents K)^[n] S ⊆ U from this _
  intro n
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact ih h
    obtain ⟨j,hj,hij⟩ := (mem_filter.mp h).2
    exact hp j (ih hj) hij

/-- Cutting the incoming edges of a set of non-ancestors isolates all of them
in the moral graph on the relevant ancestors. -/
private theorem separated_after_cut {X Y : Finset ι}
    (h : ¬ ∃ i ∈ X, i ∈ ancestors G Y) : DSep (bar G X) Y X ∅ := by
  let A := ancestors G Y
  let H := bar G X
  let B := ancestors H (Y ∪ X ∪ ∅)
  have subY : Y ⊆ A := ancSelf G Y
  have sub : B ⊆ A ∪ X := by
    apply anc_le (by rw [union_empty]; exact union_subset_union subY Subset.rfl)
    intro i hi
    by_cases hit : i ∈ X
    · simp [H,bar,hit]
    · have hiA := (mem_union.mp hi).resolve_right hit
      simpa [H,bar,hit] using (paClosed G Y hiA).trans (subset_union_left (s₂ := X))
  have noParent {i t : ι} (ht : t ∈ X) (hi : i ∈ B) : t ∉ H i := by
    by_cases hit : i ∈ X
    · simp [H, bar, hit]
    · have hiA := (mem_union.mp (sub hi)).resolve_right hit
      intro hti
      exact h ⟨t, ht, paClosed G Y hiA (by simpa [H, bar, hit] using hti)⟩
  have noEdge {i t : ι} (ht : t ∈ X) : ¬ moralAdj H B t i := by
    rintro ⟨_, hi, he | he | ⟨c, hc, ht', _⟩⟩
    · simp [H, bar, ht] at he
    · exact noParent ht hi he
    · exact noParent ht hc ht'
  have noEdge' {i t : ι} (ht : t ∈ X) : ¬ moralAdj H B i t := by
    rintro ⟨hi, _, he | he | ⟨c, hc, _, ht'⟩⟩
    · exact noParent ht hi he
    · simp [H, bar, ht] at he
    · exact noParent ht hc ht'
  have dis : Disjoint Y X := disjoint_left.mpr fun i hi ht => h ⟨i, ht, subY hi⟩
  have avoid (k : ℕ) : Disjoint ((addNeighbours H B ∅)^[k] Y) X := by
    induction k with
    | zero => exact dis
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply disjoint_left.mpr
      intro t ht hx
      rcases mem_union.mp ht with ht | ht
      · exact disjoint_left.mp ih ht hx
      obtain ⟨_, i, _, he⟩ := (mem_filter.mp ht).2
      exact noEdge' hx he
  have fixed : addNeighbours H B ∅ X = X := by
    apply Subset.antisymm _ subset_union_left
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · exact hj
    obtain ⟨_, i, hi, he⟩ := (mem_filter.mp hj).2
    exact (noEdge hi he).elim
  constructor
  · simpa only [DSepDir, sdiff_empty] using avoid (Fintype.card ι)
  · simp only [DSepDir, Finset.union_comm X Y, sdiff_empty]
    change Disjoint ((addNeighbours H B ∅)^[Fintype.card ι] X) Y
    rw [Function.iterate_fixed fixed]
    exact dis.symm

/-- In the graph with T cut, conditioning on T preserves a marginal
separation. The only new ancestors can be roots in T, so they cannot
create moral edges between vertices outside T. -/
private theorem given_roots_dir {T Y Z : Finset ι}
    (hs : DSepDir (bar G T) Y Z ∅) : DSepDir (bar G T) Y Z T := by
  let K := bar G T
  let A := ancestors K (Y ∪ Z)
  let U := ancestors K (Y ∪ Z ∪ T)
  have sub : U ⊆ A ∪ T := by
    apply anc_le (union_subset_union (ancSelf K (Y ∪ Z)) Subset.rfl)
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact (paClosed K _ h).trans subset_union_left
    · simp [K,bar,h]
  have old {i : ι} (hi : i ∈ U) (ht : i ∉ T) : i ∈ A :=
    (mem_union.mp (sub hi)).resolve_right ht
  have edge {i j : ι} (hi : i ∉ T) (hj : j ∉ T) (e : moralAdj K U i j) :
      moralAdj K A i j := by
    refine ⟨old e.1 hi, old e.2.1 hj, ?_⟩
    rcases e.2.2 with h | h | ⟨c, hc, h1, h2⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hct : c ∉ T := by
        intro h
        simp [K,bar,h] at h1
      exact Or.inr (Or.inr ⟨c, old hc hct, h1, h2⟩)
  have reach (k : ℕ) : (addNeighbours K U T)^[k] (Y \ T) ⊆
      ((addNeighbours K A ∅)^[k] Y) \ T := by
    induction k with
    | zero => exact Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h | h
      · obtain ⟨hj',hjt⟩ := mem_sdiff.mp (ih h)
        exact mem_sdiff.mpr ⟨mem_union_left _ hj',hjt⟩
      obtain ⟨hjt,i,hi,e⟩ := (mem_filter.mp h).2
      obtain ⟨hi',hit⟩ := mem_sdiff.mp (ih hi)
      exact mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _,notMem_empty _,i,hi',edge hit hjt e⟩),hjt⟩
  simp only [DSepDir, union_empty, sdiff_empty] at hs
  exact disjoint_of_subset_left ((reach _).trans sdiff_subset)
    (disjoint_of_subset_right sdiff_subset hs)

variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

private theorem off_union_sum {A B : Finset ι} (hab : Disjoint A B)
    (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ z ∈ off A x, ∑ w ∈ off B z, f w := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert i B hi ih =>
    obtain ⟨hia, hab⟩ := disjoint_insert_right.mp hab
    rw [union_insert, sum_off_insert (by simp [hia, hi]), ih hab]
    simp only [sum_off_insert hi]

private theorem off_marg_sum (f : (∀ j, V j) → ℝ) {A B : Finset ι}
    (hab : Disjoint A B) (x : ∀ j, V j) :
    ∑ z ∈ off A x, marg f (A ∪ B) z = marg f B x := by
  induction A using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert i A hi ih =>
    obtain ⟨hib, hab⟩ := disjoint_insert_left.mp hab
    have hn : i ∉ A ∪ B := by simp [hi, hib]
    rw [insert_union, sum_off_insert hi]
    simp only [sum_marg_insert f hn]
    exact ih hab

/-- A conditional after intervention on X at the current values. -/
private noncomputable def q (M : Model G V) (X U W : Finset ι) (x : ∀ j, V j) : ℝ :=
  cond (M.doJoint X x) U W x

/-- Average a function of assignments with a specified weight. -/
private noncomputable def avg (A : Finset ι) (p f : (∀ j, V j) → ℝ)
    (x : ∀ j, V j) : ℝ := ∑ z ∈ off A x, p z * f z

variable (M : Model G V) {X Y Z W A B : Finset ι}

private theorem q_chain (X A B W : Finset ι) (z : ∀ j, V j) :
    q M X A W z * q M X B (A ∪ W) z = q M X (A ∪ B) W z := by
  unfold q cond
  rw [Finset.union_left_comm B A W, Finset.union_assoc, div_mul_div_comm,
    mul_comm (marg _ W z), mul_div_mul_left _ _ (M.marg_doJoint_pos _ _ _).ne']

private theorem off_agree {x z : ∀ j, V j} (hz : z ∈ off A x)
    (hd : Disjoint A B) : ∀ i ∈ B, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp hd.symm hi)

private theorem q_off {x z : ∀ j, V j} (hz : z ∈ off A x)
    (hx : Disjoint A X) (hy : Disjoint A Y) (hw : Disjoint A W) :
    q M X Y W z = q M X Y W x := by
  unfold q
  rw [M.doJoint_congr X (off_agree hz hx)]
  exact cond_congr _ _ _ (off_agree hz (disjoint_union_right.mpr ⟨hy, hw⟩))

private theorem sum_q (hx : Disjoint A X) (hy : Disjoint A Y)
    (hw : Disjoint A W) (x : ∀ j, V j) :
    ∑ z ∈ off A x, q M X (A ∪ Y) W z = q M X Y W x := by
  unfold q cond
  rw [Finset.union_assoc, ← off_marg_sum (M.doJoint X x)
    (disjoint_union_right.mpr ⟨hy, hw⟩) x, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [M.doJoint_congr X (off_agree hz hx),
    marg_congr (M.doJoint X x) W (off_agree hz hw)]

private theorem avg_total (hx : Disjoint A X) (hy : Disjoint A Y)
    (hw : Disjoint A W) :
    avg A (q M X A W) (q M X Y (A ∪ W)) = q M X Y W := by
  funext x
  unfold avg
  simp only [q_chain]
  exact sum_q M hx hy hw x

private theorem avg_uncond (hx : Disjoint A X) (hy : Disjoint A Y) :
    avg A (q M X A ∅) (q M X Y A) = q M X Y ∅ := by
  simpa only [union_empty] using avg_total M hx hy (disjoint_empty_right _)

private theorem avg_ignore (hx : Disjoint A X) (hw : Disjoint A W) (hy : Disjoint A Y)
    (hb : Disjoint A B) :
    avg A (q M ∅ A W) (q M X Y B) = q M X Y B := by
  funext x
  have one : ∑ z ∈ off A x, q M ∅ A W z = 1 := by
    have e := sum_q M (X := ∅) (Y := ∅) (disjoint_empty_right _) (disjoint_empty_right _) hw x
    rw [union_empty] at e
    rw [e]
    unfold q cond
    rw [empty_union, div_self (M.marg_doJoint_pos _ _ _).ne']
  calc
    _ = ∑ z ∈ off A x, q M ∅ A W z * q M X Y B x := by
        refine sum_congr rfl fun z hz => ?_
        rw [q_off M hz hx hy hb]
    _ = _ := by rw [← Finset.sum_mul, one, one_mul]

private theorem avg_pair (hab : Disjoint A B) (hbw : Disjoint B W)
    (p f : (∀ j, V j) → ℝ) (x : ∀ j, V j) :
    avg A (q M ∅ A W) (avg B p f) x =
      ∑ z ∈ off (A ∪ B) x, q M ∅ A W z * (p z * f z) := by
  unfold avg
  rw [off_union_sum hab]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [q_off M hw (disjoint_empty_right _) hab.symm hbw]

private theorem avg_split (hab : Disjoint A B) (hbw : Disjoint B W)
    (f : (∀ j, V j) → ℝ) :
    avg (A ∪ B) (q M ∅ (A ∪ B) W) f =
      avg A (q M ∅ A W) (avg B (q M ∅ B (A ∪ W)) f) := by
  funext x
  rw [avg_pair M hab hbw]
  simp only [← mul_assoc, q_chain, avg]

section
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem obs (hyz : Disjoint Y Z) (hyw : Disjoint Y W)
    (hzw : Disjoint Z W) (h : DSep G Y Z W) :
    q M ∅ Y (Z ∪ W) = q M ∅ Y W := by
  funext x
  exact dc.rule1 G hG M ∅ Y Z W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyz hyw hzw (by simpa using h)

private theorem obs_empty (hyz : Disjoint Y Z) (h : DSep G Y Z ∅) :
    q M ∅ Y Z = q M ∅ Y ∅ := by
  simpa only [union_empty] using obs M dc hG hyz (disjoint_empty_right _) (disjoint_empty_right _) h

private theorem exchange (hyz : Disjoint Y Z) (hyw : Disjoint Y W)
    (hzw : Disjoint Z W) (h : DSep (under G Z) Y Z W) :
    q M ∅ Y (Z ∪ W) = q M Z Y W := by
  funext x
  have e := dc.rule2 G hG M ∅ Y Z W x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyz hyw hzw (by simpa using h)
  rw [empty_union] at e
  exact e

private theorem exchange_empty (hyz : Disjoint Y Z) (h : DSep (under G Z) Y Z ∅) :
    q M ∅ Y Z = q M Z Y ∅ := by
  simpa only [union_empty] using
    exchange M dc hG hyz (disjoint_empty_right _) (disjoint_empty_right _) h

private theorem no_effect (hyz : Disjoint Y Z)
    (h : ¬ ∃ i ∈ Z, i ∈ ancestors G Y) : q M Z Y ∅ = q M ∅ Y ∅ := by
  funext x
  have e := dc.rule3 G hG M ∅ Y Z ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) hyz (by simp) (by simp)
    (by simpa using separated_after_cut h)
  rw [empty_union] at e
  exact e

private theorem mediate (hxy : Disjoint X Y) (hxz : Disjoint X Z)
    (hyz : Disjoint Y Z) (h₂ : DSep (under (bar G X) Z) Y Z X)
    (h₃ : DSep (bar G (X ∪ Z)) Y X Z) : q M X Y Z = q M Z Y ∅ := by
  funext x
  have hbar : bar (bar G Z) X = bar G (X ∪ Z) := by
    funext i
    by_cases hi : i ∈ X <;> simp [bar, hi]
  have e₂ := dc.rule2 G hG M X Y Z ∅ x x (fun _ _ => rfl)
    hxy hxz (by simp) hyz (by simp) (by simp) (by simpa using h₂)
  have e₃ := dc.rule3 G hG M Z Y X ∅ x x (fun _ _ => rfl)
    hyz.symm hxz.symm (by simp) hxy.symm (by simp) (by simp) (by simpa [hbar] using h₃)
  rw [union_empty, Finset.union_comm X Z] at e₂
  exact e₂.trans e₃

end

variable {T : Finset ι}

/-- The two sums can be taken in either order, since each weight is
constant over the other summed role. -/
private noncomputable def value (M : Model G V) (T Y A B : Finset ι) :=
  avg A (q M ∅ A T) (avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ B)))

private theorem value_rev (hab : Disjoint A B) (htb : Disjoint T B) :
    value M T Y A B =
      avg B (q M ∅ B ∅) (avg A (q M ∅ A T) (q M ∅ Y (A ∪ B))) := by
  funext x
  unfold value
  rw [avg_pair M hab htb.symm, avg_pair M hab.symm (disjoint_empty_right _),
    Finset.union_comm B A]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem eval_value (R : Fin 4 → Finset ι)
    (hab : Disjoint (R 2) (R 3)) (htb : Disjoint (R 0) (R 3)) (x : ∀ j, V j) :
    (F.bindSets R).eval M.joint x = value M (R 0) (R 1) (R 2) (R 3) x := by
  unfold value
  rw [avg_pair M hab htb.symm]
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_prob,
    SetFormula.eval_mul, biUnion_insert, singleton_biUnion, biUnion_empty, off,
    q, M.doJoint_empty]

private theorem base_case (dc : DoCalculus ι V) (hG : Acyclic G)
    (R : Fin 4 → Finset ι) (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (hc : C.HoldsSets G R) :
    value M (R 0) (R 1) (R 2) (R 3) = q M (R 0) (R 1) ∅ := by
  simp only [C, Crit.HoldsSets, Mut.graphSets, roleUnion, List.toFinset_cons,
    List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty, bar_empty,
    under_empty] at hc
  set T := R 0
  set Y := R 1
  set A := R 2
  set B := R 3
  have hty : Disjoint T Y := hd 0 1 (by decide)
  have hta : Disjoint T A := hd 0 2 (by decide)
  have htb : Disjoint T B := hd 0 3 (by decide)
  have hya : Disjoint Y A := hd 1 2 (by decide)
  have hyb : Disjoint Y B := hd 1 3 (by decide)
  have hab : Disjoint A B := hd 2 3 (by decide)
  have ea : Disjoint A (∅ : Finset ι) := disjoint_empty_right _
  have eb : Disjoint B (∅ : Finset ι) := disjoint_empty_right _
  rcases hc with ⟨hnt, hyab⟩ | ⟨hnt, hat, hyba⟩ | ⟨hnt, hat, habs⟩ |
    ⟨hyba, hyta, hyt⟩ | ⟨hnt, hytb, hytab, habt⟩ | ⟨hat, hyat, hyta, hna, hyab⟩
  · rw [value_rev M hab htb, obs M dc hG hya hyb hab hyab,
      avg_ignore M (disjoint_empty_right _) hta.symm hya.symm hab, avg_uncond M eb hyb.symm,
      no_effect M dc hG hty.symm hnt]
  · unfold value
    rw [Finset.union_comm A B, obs M dc hG hyb hya hab.symm hyba,
      avg_ignore M (disjoint_empty_right _) eb hyb.symm hab.symm, obs_empty M dc hG hta.symm hat,
      avg_uncond M ea hya.symm, no_effect M dc hG hty.symm hnt]
  · rw [value_rev M hab htb, obs_empty M dc hG hta.symm hat,
      ← obs_empty M dc hG hab habs, avg_total M ea hya.symm hab,
      avg_uncond M eb hyb.symm, no_effect M dc hG hty.symm hnt]
  · unfold value
    rw [Finset.union_comm A B, obs M dc hG hyb hya hab.symm hyba,
      avg_ignore M (disjoint_empty_right _) eb hyb.symm hab.symm, ← obs M dc hG hty.symm hya hta hyta,
      Finset.union_comm T A, avg_total M ea hya.symm hta.symm,
      exchange_empty M dc hG hty.symm hyt]
  · have h1 := obs M dc hG hty.symm (disjoint_union_right.mpr ⟨hya, hyb⟩)
      (disjoint_union_right.mpr ⟨hta, htb⟩) hytab
    have h2 := obs M dc hG hab hta.symm htb.symm habt
    rw [value_rev M hab htb, ← h1, ← h2, Finset.union_left_comm T A B,
      Finset.union_comm T B, avg_total M ea hya.symm (disjoint_union_right.mpr ⟨hab, hta.symm⟩),
      Finset.union_comm B T, exchange M dc hG hty.symm hyb htb hytb,
      ← no_effect M dc hG htb.symm hnt, avg_uncond M htb.symm hyb.symm]
  · unfold value
    rw [exchange M dc hG hya hyb hab hyab, ← no_effect M dc hG hab.symm hna,
      avg_uncond M hab.symm hyb.symm, ← mediate M dc hG hty hta hya hyat hyta,
      exchange_empty M dc hG hta.symm hat, avg_uncond M hta.symm hya.symm]

/-- After splitting off Z, either the outcome conditional ignores Z or
the conditional weight of Z is precisely the one needed to marginalize it. -/
private theorem avg_prune (dc : DoCalculus ι V) (hG : Acyclic G)
    {S : Finset ι} (haz : Disjoint A Z) (hzw : Disjoint Z W)
    (hyz : Disjoint Y Z) (hys : Disjoint Y S) (hzs : Disjoint Z S)
    (h : DSep G Y Z S ∨ q M ∅ Z (A ∪ W) = q M ∅ Z S) :
    avg (A ∪ Z) (q M ∅ (A ∪ Z) W) (q M ∅ Y (Z ∪ S)) =
      avg A (q M ∅ A W) (q M ∅ Y S) := by
  rw [avg_split M haz hzw]
  rcases h with h | h
  · rw [obs M dc hG hyz hys hzs h,
      avg_ignore M (disjoint_empty_right _) (disjoint_union_right.mpr ⟨haz.symm, hzw⟩) hyz.symm hzs]
  · rw [h, avg_total M (disjoint_empty_right _) hyz.symm hzs]

private theorem prune_a (dc : DoCalculus ι V) (hG : Acyclic G)
    (hta : Disjoint T A) (htb : Disjoint T B) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hzt : Disjoint Z T) (hzy : Disjoint Z Y) (hza : Disjoint Z A)
    (hzb : Disjoint Z B)
    (h : DSep G Y Z (A ∪ B) ∨ DSep G B Z A ∧ DSep G T Z A) :
    value M T Y (A ∪ Z) B = value M T Y A B := by
  have hs : DSep G Y Z (A ∪ B) ∨ q M ∅ Z (A ∪ T) = q M ∅ Z (A ∪ B) := by
    rcases h with h | ⟨hb, ht⟩
    · exact Or.inl h
    right
    rw [Finset.union_comm A T, Finset.union_comm A B,
      obs M dc hG hzt hza hta ht.symm, obs M dc hG hzb hza hab.symm hb.symm]
  rw [value_rev M (disjoint_union_left.mpr ⟨hab, hzb⟩) htb,
    value_rev M hab htb, Finset.union_assoc, Finset.union_left_comm A Z B,
    avg_prune M dc hG hza.symm hzt hzy.symm
      (disjoint_union_right.mpr ⟨hya, hyb⟩) (disjoint_union_right.mpr ⟨hza, hzb⟩) hs]

private theorem prune_b (dc : DoCalculus ι V) (hG : Acyclic G)
    (hya : Disjoint Y A) (hyb : Disjoint Y B) (hab : Disjoint A B)
    (hzy : Disjoint Z Y) (hza : Disjoint Z A) (hzb : Disjoint Z B)
    (h : DSep G A Z B ∨ DSep G Y Z (A ∪ B)) :
    value M T Y A (B ∪ Z) = value M T Y A B := by
  have hs : DSep G Y Z (A ∪ B) ∨ q M ∅ Z (B ∪ ∅) = q M ∅ Z (A ∪ B) := by
    rcases h with h | h
    · right
      rw [union_empty, obs M dc hG hza hzb hab h.symm]
    · exact Or.inl h
  unfold value
  rw [Finset.union_comm B Z, Finset.union_left_comm A Z B,
    Finset.union_comm Z B,
    avg_prune M dc hG hzb.symm (disjoint_empty_right _) hzy.symm
      (disjoint_union_right.mpr ⟨hya, hyb⟩) (disjoint_union_right.mpr ⟨hza, hzb⟩) hs]

private theorem removal (dc : DoCalculus ι V) (hG : Acyclic G)
    (R : Fin 4 → Finset ι) (hd : ∀ i j, i ≠ j → Disjoint (R i) (R j))
    (i : Fin 2) (v : ι) (hv : v ∈ R i.succ.succ)
    (hr : (D i).HoldsSets G (isolateRole R i v)) :
    value M (R 0) (R 1) (R 2) (R 3) =
      value M (R 0) (R 1) (remove R i v 2) (remove R i v 3) := by
  have hta := hd 0 2 (by decide)
  have htb := hd 0 3 (by decide)
  have hya := hd 1 2 (by decide)
  have hyb := hd 1 3 (by decide)
  have hab := hd 2 3 (by decide)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · have hv' : {v} ⊆ R 2 := singleton_subset_iff.mpr hv
    have hs : R 2 \ {v} ⊆ R 2 := sdiff_subset
    simp only [D, Matrix.cons_val_zero, Crit.HoldsSets, Mut.graphSets, roleUnion,
      List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
      bar_empty, under_empty] at hr
    have e := prune_a M dc hG (disjoint_of_subset_right hs hta) htb
      (disjoint_of_subset_right hs hya) hyb (disjoint_of_subset_left hs hab)
      (disjoint_of_subset_left hv' hta.symm) (disjoint_of_subset_left hv' hya.symm)
      disjoint_sdiff (disjoint_of_subset_left hv' hab) hr
    rw [sdiff_union_of_subset hv'] at e
    exact e
  · have hv' : {v} ⊆ R 3 := singleton_subset_iff.mpr hv
    have hs : R 3 \ {v} ⊆ R 3 := sdiff_subset
    simp only [D, Matrix.cons_val_one, Matrix.cons_val_zero, Crit.HoldsSets,
      Mut.graphSets, roleUnion, List.toFinset_cons, List.toFinset_nil,
      biUnion_insert, biUnion_empty, union_empty, bar_empty, under_empty] at hr
    have e := prune_b M (T := R 0) dc hG hya (disjoint_of_subset_right hs hyb)
      (disjoint_of_subset_right hs hab) (disjoint_of_subset_left hv' hyb.symm)
      (disjoint_of_subset_left hv' hab.symm) disjoint_sdiff hr
    rw [sdiff_union_of_subset hv'] at e
    exact e

end

/-- The removal induction applies to any valid base condition. -/
private theorem sufficient_pruned {P : GraphCond 4} (hp : Formula.SetSufficient F P) :
    Formula.SetSufficient F (GraphCond.Pruned P D) := by
  intro dc n G hG R t y hR hc card M x
  induction hc with
  | base R h => exact hp dc n G hG R t y hR h card M x
  | step R i v hv hr _ ih =>
    have sub (j : Fin 4) : remove R i v j ⊆ R j := by
      unfold remove
      by_cases hj : j = i.succ.succ
      · rw [hj, Function.update_self]
        exact sdiff_subset
      · rw [Function.update_of_ne hj]
    have h0 := (by decide : ∀ j : Fin 2, (0 : Fin 4) ≠ j.succ.succ) i
    have h1 := (by decide : ∀ j : Fin 2, (1 : Fin 4) ≠ j.succ.succ) i
    have rt : remove R i v 0 = R 0 := Function.update_of_ne h0 _ _
    have ry : remove R i v 1 = R 1 := Function.update_of_ne h1 _ _
    have hb : Binding (remove R i v) t y :=
      ⟨rt.trans hR.treatment, ry.trans hR.outcome, fun j k hjk =>
        disjoint_of_subset_left (sub j) (disjoint_of_subset_right (sub k) (hR.disjoint j k hjk))⟩
    have e := ih hb
    rw [eval_value M _ (hb.disjoint 2 3 (by decide)) (hb.disjoint 0 3 (by decide)),rt,ry] at e
    rw [eval_value M R (hR.disjoint 2 3 (by decide)) (hR.disjoint 0 3 (by decide)),
      removal M (dc n card) hG R hR.disjoint i v hv hr,e]

/-! The steps to the effect. Z denotes the part split off from role A. -/
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {T Y A B Z : Finset ι}

variable (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)

include dc hg

private theorem cut_independent (hty : Disjoint T Y) (htz : Disjoint T Z)
    (hyz : Disjoint Y Z) (hs : DSep (bar G T) Y Z ∅) :
    q M T Y Z = q M T Y ∅ := by
  have h : DSep (bar G T) Y Z T := ⟨given_roots_dir hs.1, given_roots_dir hs.2⟩
  funext x
  simpa only [q, union_empty] using dc.rule1 G hg M T Y Z ∅ x x (fun _ _ => rfl)
    hty htz (by simp) hyz (by simp) (by simp) (by simpa only [union_empty] using h)

/-- Adjust for the split set Z and mediate through A. -/
private theorem mediate_given (hty : Disjoint T Y) (hta : Disjoint T A)
    (htz : Disjoint T Z) (hya : Disjoint Y A) (hyz : Disjoint Y Z)
    (haz : Disjoint A Z) (hnt : ¬ ∃ i ∈ T, i ∈ ancestors G Z)
    (h2 : DSep (under (bar G T) A) Y A (T ∪ Z))
    (h3 : DSep (bar G (A ∪ T)) Y T (A ∪ Z)) :
    q M T Y (A ∪ Z) = q M A Y Z := by
  have sub : ancestors (bar G A) Z ⊆ ancestors G Z := by
    apply anc_le (ancSelf G Z)
    intro i hi
    by_cases h : i ∈ A
    · simp [bar,h]
    · simpa [bar,h] using paClosed G Z hi
  have hd : Disjoint T (ancestors (bar G A) Z) :=
    disjoint_left.mpr fun i hi h => hnt ⟨i,hi,sub h⟩
  have hb : bar (bar G A) T = bar G (A ∪ T) := by
    funext i
    by_cases h : i ∈ T <;> simp [bar,h]
  funext x
  have e2 := dc.rule2 G hg M T Y A Z x x (fun _ _ => rfl) hty hta htz hya hyz haz h2
  have e3 := dc.rule3 G hg M A Y T Z x x (fun _ _ => rfl)
    hya.symm hta.symm haz hty.symm hyz htz (by rw [sdiff_eq_self_of_disjoint hd,hb]; exact h3)
  rw [Finset.union_comm T A] at e2
  exact e2.trans e3

/-- If A affects neither B nor Z and B is independent of Z,
the B weight for adjustment given Z is just its marginal. -/
private theorem weight_given (hab : Disjoint A B) (haz : Disjoint A Z)
    (hbz : Disjoint B Z) (hnb : ¬ ∃ i ∈ A, i ∈ ancestors G B)
    (hnz : ¬ ∃ i ∈ A, i ∈ ancestors G Z) (h : DSep G B Z ∅) :
    q M A B Z = q M ∅ B ∅ := by
  have sub : ancestors G (Z ∪ B) ⊆ ancestors G Z ∪ ancestors G B := by
    apply anc_le (union_subset_union (ancSelf _ _) (ancSelf _ _))
    intro i hi
    rcases mem_union.mp hi with e | e
    · exact (paClosed G Z e).trans subset_union_left
    · exact (paClosed G B e).trans subset_union_right
  have hn : ¬ ∃ i ∈ A, i ∈ ancestors G (Z ∪ B) := by
    rintro ⟨i,hi,e⟩
    exact (mem_union.mp (sub e)).elim (fun hz => hnz ⟨i,hi,hz⟩)
      (fun hb => hnb ⟨i,hi,hb⟩)
  rw [← obs_empty M dc hg hbz h]
  funext x
  have pos : 0 < q M A Z ∅ x :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  apply mul_left_cancel₀ pos.ne'
  have e := q_chain M A Z B ∅ x
  have e' := q_chain M ∅ Z B ∅ x
  rw [union_empty] at e e'
  rw [e, no_effect M dc hg (disjoint_union_right.mpr ⟨haz,hab⟩).symm hn,
    no_effect M dc hg haz.symm hnz,e']

/-- Expand the outcome conditional over T. The joint separation from
A and Z given B makes its weight P(T | B). Summing over B then gives
the marginal P(T). -/
private theorem average_treatment (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (htz : Disjoint T Z) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyz : Disjoint Y Z) (hab : Disjoint A B)
    (hbz : Disjoint B Z)
    (htazb : DSep G T (A ∪ Z) B) (hyb' : DSep G Y B (A ∪ (T ∪ Z))) :
    avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ (B ∪ Z))) =
      avg T (q M ∅ T ∅) (q M ∅ Y (A ∪ (T ∪ Z))) := by
  have ht : q M ∅ T (A ∪ (B ∪ Z)) = q M ∅ T B := by
    rw [Finset.union_comm B Z, ← Finset.union_assoc]
    exact obs M dc hg (disjoint_union_right.mpr ⟨hta,htz⟩) htb
      (disjoint_union_left.mpr ⟨hab,hbz.symm⟩) htazb
  have ey := obs M dc hg hyb
    (disjoint_union_right.mpr ⟨hya,disjoint_union_right.mpr ⟨hty.symm,hyz⟩⟩)
    (disjoint_union_right.mpr ⟨hab.symm,disjoint_union_right.mpr ⟨htb.symm,hbz⟩⟩) hyb'
  have hy : q M ∅ Y (T ∪ (A ∪ (B ∪ Z))) = q M ∅ Y (A ∪ (T ∪ Z)) := by
    rw [Finset.union_left_comm T A,Finset.union_left_comm T B,
      Finset.union_left_comm A B,ey]
  have e := avg_total M (disjoint_empty_right _) hty
    (disjoint_union_right.mpr ⟨hta,disjoint_union_right.mpr ⟨htb,htz⟩⟩)
  rw [ht,hy] at e
  let f := q M ∅ Y (A ∪ (T ∪ Z))
  have swap : avg B (q M ∅ B ∅) (avg T (q M ∅ T B) f) = avg T (q M ∅ T ∅) f := by
    have e1 := avg_split M htb.symm (disjoint_empty_right _) f
    have e2 := avg_split M htb (disjoint_empty_right _) f
    rw [union_empty] at e1 e2
    rw [← e1,Finset.union_comm B T,e2]
    unfold f
    rw [avg_ignore M (disjoint_empty_right _) htb.symm hyb.symm
      (disjoint_union_right.mpr ⟨hab.symm,disjoint_union_right.mpr ⟨htb.symm,hbz⟩⟩)]
  rw [← e,swap]

private theorem second_adjust (hty : Disjoint T Y) (hta : Disjoint T A)
    (htb : Disjoint T B) (htz : Disjoint T Z) (hya : Disjoint Y A)
    (hyb : Disjoint Y B) (hyz : Disjoint Y Z) (hab : Disjoint A B)
    (haz : Disjoint A Z) (hbz : Disjoint B Z)
    (hnt : ¬ ∃ i ∈ A, i ∈ ancestors G T) (hnz : ¬ ∃ i ∈ A, i ∈ ancestors G Z)
    (htz0 : DSep G T Z ∅) (htazb : DSep G T (A ∪ Z) B)
    (hyb' : DSep G Y B (A ∪ (T ∪ Z))) (hya' : DSep (under G A) Y A (T ∪ Z)) :
    avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ (B ∪ Z))) = q M A Y Z := by
  rw [average_treatment M dc hg hty hta htb htz hya hyb hyz hab hbz htazb hyb']
  rw [exchange M dc hg hya (disjoint_union_right.mpr ⟨hty.symm,hyz⟩)
      (disjoint_union_right.mpr ⟨hta.symm,haz⟩) hya',
    ← weight_given M dc hg hta.symm haz htz hnt hnz htz0, avg_total M hta hty htz]

set_option maxHeartbeats 800000 in
private theorem via_case (R : Fin 5 → Finset ι)
    (hty : Disjoint (R 0) (R 1)) (hta : Disjoint (R 0) (R 2))
    (htb : Disjoint (R 0) (R 3)) (htz : Disjoint (R 0) (R 4))
    (hya : Disjoint (R 1) (R 2)) (hyb : Disjoint (R 1) (R 3))
    (hyz : Disjoint (R 1) (R 4)) (hab : Disjoint (R 2) (R 3))
    (haz : Disjoint (R 2) (R 4)) (hbz : Disjoint (R 3) (R 4))
    (hs : W_1.HoldsSets G R) :
    value M (R 0) (R 1) (R 2 ∪ R 4) (R 3) = q M (R 0) (R 1) ∅ := by
  simp only [W_1, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hs
  set T := R 0
  set Y := R 1
  set A := R 2
  set B := R 3
  set Z := R 4
  obtain ⟨hnt,hat,h2,h3,hout,halts⟩ := hs
  have inner : avg B (q M ∅ B ∅) (q M ∅ Y (A ∪ (B ∪ Z))) = q M A Y Z := by
    rcases halts with ⟨⟨hnb,hnz⟩,hbz0,hyab⟩ | ⟨⟨hna,hnz⟩,htz0,htazb,hyb',hya'⟩
    · rw [exchange M dc hg hya (disjoint_union_right.mpr ⟨hyb,hyz⟩)
        (disjoint_union_right.mpr ⟨hab,haz⟩) hyab,
        ← weight_given M dc hg hab haz hbz hnb hnz hbz0, avg_total M hab.symm hyb.symm hbz]
    · exact second_adjust M dc hg hty hta htb htz hya hyb hyz hab haz hbz
          hna hnz htz0 htazb hyb' hya'
  unfold value
  rw [Finset.union_assoc A Z B, Finset.union_comm Z B,inner,
    Finset.union_comm A Z, avg_split M haz.symm hta.symm, Finset.union_comm Z T,
    exchange M dc hg hta.symm haz htz hat,
    ← mediate_given M dc hg hty hta htz hya hyz haz hnt h2 h3,
    avg_total M hta.symm hya.symm haz]
  rcases hout with h | h
  · rw [obs_empty M dc hg htz.symm h, ← no_effect M dc hg htz.symm hnt,
      avg_uncond M htz.symm hyz.symm]
  · rw [cut_independent M dc hg hty htz hyz h,
      avg_ignore M htz.symm htz.symm hyz.symm (disjoint_empty_right _)]

end

/-! In the second step we need separation also from the parents of the
treatment. We use the region reachable from one side in the moral graph. -/
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {X Y Z P : Finset ι}

private theorem region (hx : Disjoint X Z) (hy : Disjoint Y Z)
    (h : DSep G X Y Z) :
    ∃ R : Finset ι, X ⊆ R ∧ Disjoint R Y ∧ Disjoint R Z ∧
      R ⊆ ancestors G (X ∪ Y ∪ Z) ∧
      (∀ i ∈ R, ∀ j ∉ Z, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → j ∈ R) ∧
      (∀ W : Finset ι, Z ⊆ W → ancestors G (Y ∪ W) ⊆
        (ancestors G (X ∪ Y ∪ Z) \ R) ∪ ancestors G W) := by
  let K := ancestors G (X ∪ Y ∪ Z)
  let f := addNeighbours G K Z
  let R := f^[Fintype.card ι] X
  have hxK : X ⊆ K := (subset_union_left.trans subset_union_left).trans (ancSelf _ _)
  have hyK : Y ⊆ K := (subset_union_right.trans subset_union_left).trans (ancSelf _ _)
  have bounds (k : ℕ) : X ⊆ f^[k] X ∧ f^[k] X ⊆ K ∧ Disjoint (f^[k] X) Z := by
    induction k with
    | zero => exact ⟨Subset.rfl, hxK, hx⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      refine ⟨ih.1.trans subset_union_left, union_subset ih.2.1 ?_,
        disjoint_union_left.mpr ⟨ih.2.2, disjoint_left.mpr ?_⟩⟩
      · intro j hj
        obtain ⟨_, i, _, e⟩ := (mem_filter.mp hj).2
        exact e.2.1
      · exact fun _ hj => (mem_filter.mp hj).2.1
  have hyR : Disjoint R Y := by
    simpa only [DSepDir, sdiff_eq_self_of_disjoint hx, sdiff_eq_self_of_disjoint hy] using h.1
  obtain ⟨hxr,hrk,hrz⟩ := bounds (Fintype.card ι)
  have step (i : ι) (hi : i ∈ R) (j : ι) (hj : j ∉ Z)
      (e : moralAdj G K i j) : j ∈ R := by
    have hf : f R = R := closure_fixed f (fun _ => subset_union_left) X
    rw [← hf]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hj,i,hi,e⟩)
  refine ⟨R,hxr,hyR,hrz,hrk,step,?_⟩
  intro W hzw
  apply anc_le
  · apply union_subset _ ((ancSelf G W).trans subset_union_right)
    intro i hi
    exact mem_union_left _ (mem_sdiff.mpr ⟨hyK hi, disjoint_left.mp hyR.symm hi⟩)
  intro i hi j hj
  rcases mem_union.mp hi with h | h
  · obtain ⟨hik, hir⟩ := mem_sdiff.mp h
    by_cases hiz : i ∈ Z
    · exact mem_union_right _ (paClosed G W (ancSelf G W (hzw hiz)) hj)
    have hjk := paClosed G _ hik hj
    exact mem_union_left _ (mem_sdiff.mpr ⟨hjk,fun hjr =>
      hir (step j hjr i hiz ⟨hjk,hik,Or.inr (Or.inl hj)⟩)⟩)
  · exact mem_union_right _ (paClosed G W h hj)

/-- Separation with no ancestors shared with the conditioning set
implies disjointness from the ancestors of the whole other side. -/
private theorem disjoint_anc (hx : Disjoint X Z) (hy : Disjoint Y Z)
    (h : DSep G X Y Z) (ha : Disjoint (ancestors G X) (ancestors G Z)) :
    Disjoint (ancestors G X) (ancestors G (Y ∪ Z)) := by
  obtain ⟨R,hxr,_,_,hrk,step,bound⟩ := region hx hy h
  have sub : ancestors G X ⊆ R := by
    suffices ancestors G X ⊆ R ∩ ancestors G X from this.trans inter_subset_left
    apply anc_le (subset_inter hxr (ancSelf _ _))
    intro i hi j hj
    obtain ⟨hir,hix⟩ := mem_inter.mp hi
    have hjx := paClosed G X hix hj
    exact mem_inter.mpr ⟨step i hir j (fun h => disjoint_left.mp ha hjx (ancSelf G Z h))
      ⟨hrk hir,paClosed G _ (hrk hir) hj,Or.inl hj⟩,hjx⟩
  apply disjoint_left.mpr
  intro i hi hj
  rcases mem_union.mp (bound Z Subset.rfl hj) with e | e
  · exact (mem_sdiff.mp e).2 (sub hi)
  · exact disjoint_left.mp ha hi e

private theorem sep_by_region {R : Finset ι}
    (hx : X ⊆ R) (hy : Disjoint R Y)
    (step : ∀ i ∈ R, ∀ j ∉ Z, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → j ∈ R) :
    DSep G X Y Z := by
  let K := ancestors G (X ∪ Y ∪ Z)
  let f := addNeighbours G K Z
  have left (k : ℕ) : f^[k] (X \ Z) ⊆ R := by
    induction k with
    | zero => exact sdiff_subset.trans hx
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply union_subset ih
      intro j hj
      obtain ⟨hjz,i,hi,e⟩ := (mem_filter.mp hj).2
      exact step i (ih hi) j hjz e
  have right (k : ℕ) : Disjoint (f^[k] (Y \ Z)) (R ∪ Z) := by
    induction k with
    | zero =>
      exact disjoint_union_right.mpr ⟨disjoint_of_subset_left sdiff_subset hy.symm,sdiff_disjoint⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      apply disjoint_union_left.mpr
      refine ⟨ih,disjoint_left.mpr ?_⟩
      intro j hj h
      obtain ⟨hjz,i,hi,e⟩ := (mem_filter.mp hj).2
      have hi' := disjoint_left.mp ih hi
      have e' : moralAdj G K j i := by
        refine ⟨e.2.1,e.1,?_⟩
        rcases e.2.2 with h | h | ⟨c,hc,hi,hj⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr ⟨c,hc,hj,hi⟩)
      exact hi' (mem_union_left _ (step j ((mem_union.mp h).resolve_right hjz)
        i (fun h => hi' (mem_union_right _ h)) e'))
  constructor
  · exact disjoint_of_subset_left (left _) (disjoint_of_subset_right sdiff_subset hy)
  · simp only [DSepDir, Finset.union_comm Y X]
    exact disjoint_of_subset_right ((sdiff_subset.trans hx).trans subset_union_left) (right _)

/-- Enlarging the second side by nodes with no common ancestors with
the first side or the conditioning set preserves the separation. -/
private theorem extend_sep (hx : Disjoint X Z) (hy : Disjoint Y Z)
    (h : DSep G X Y Z) (ha : Disjoint (ancestors G (X ∪ Z)) (ancestors G P)) :
    DSep G X (P ∪ Y) Z := by
  obtain ⟨R,hxr,hry,_,hrk,step,bound⟩ := region hx hy h
  let K := ancestors G (X ∪ Y ∪ Z)
  have hrp : Disjoint R (ancestors G P) := by
    apply disjoint_of_subset_left _ ha
    intro i hi
    have hi' := hrk hi
    rw [Finset.union_comm X Y, Finset.union_assoc] at hi'
    exact (mem_union.mp (bound (X ∪ Z) subset_union_right hi')).resolve_left
      (fun e => (mem_sdiff.mp e).2 hi)
  have sub : ancestors G (X ∪ (P ∪ Y) ∪ Z) ⊆ K ∪ ancestors G P := by
    apply anc_le
    · rw [Finset.union_left_comm X P,
        Finset.union_assoc P, Finset.union_comm P]
      exact union_subset_union (ancSelf _ _) (ancSelf _ _)
    intro i hi
    rcases mem_union.mp hi with e | e
    · exact (paClosed G _ e).trans subset_union_left
    · exact (paClosed G _ e).trans subset_union_right
  apply sep_by_region hxr (disjoint_union_right.mpr
    ⟨disjoint_of_subset_right (ancSelf G P) hrp,hry⟩)
  intro i hi j hj e
  apply step i hi j hj
  have old {k : ι} (hk : k ∈ ancestors G (X ∪ (P ∪ Y) ∪ Z)) (hik : i ∈ G k) : k ∈ K :=
    (mem_union.mp (sub hk)).resolve_right (fun hp =>
      disjoint_left.mp hrp hi (paClosed G P hp hik))
  rcases e.2.2 with h | h | ⟨c,hc,hic,hjc⟩
  · exact ⟨hrk hi,paClosed G _ (hrk hi) h,Or.inl h⟩
  · exact ⟨hrk hi,old e.2.1 h,Or.inr (Or.inl h)⟩
  · have hc' := old hc hic
    exact ⟨hrk hi,paClosed G _ hc' hjc,Or.inr (Or.inr ⟨c,hc',hic,hjc⟩)⟩

/-- In the graph with outgoing edges of t removed, t has no common
ancestor with A or Z. After cutting incoming edges instead, every
ancestor of the original parents lies strictly before t and is still
an ancestor of t in the former graph. Thus we can use `extend_sep`. -/
private theorem parent_sep {t : ι} {A : Finset ι} (hg : Acyclic G)
    (hta : Disjoint {t} A) (htz : Disjoint {t} Z) (haz : Disjoint A Z)
    (hys : Disjoint Y (A ∪ Z)) (htz0 : DSep G {t} Z ∅)
    (hat : DSep (under G {t}) A {t} Z)
    (hty : DSep (bar G {t}) {t} Y (A ∪ Z)) (hp : P ⊆ G t) :
    DSep (bar G {t}) {t} (P ∪ Y) (A ∪ Z) := by
  let H := under G {t}
  let K := bar G {t}
  have sub (U : Finset ι) : ancestors H U ⊆ ancestors G U := by
    apply anc_le (ancSelf G U)
    exact fun i hi => sdiff_subset.trans (paClosed G U hi)
  have hd : Disjoint (ancestors G {t}) (ancestors G Z) := by
    simpa only [union_empty] using disjoint_anc (disjoint_empty_right _)
      (disjoint_empty_right _) htz0 (by simp)
  have hs : Disjoint (ancestors H {t}) (ancestors H (A ∪ Z)) :=
    disjoint_anc htz haz hat.symm
      (disjoint_of_subset_left (sub _) (disjoint_of_subset_right (sub _) hd))
  have sk : ancestors K ({t} ∪ (A ∪ Z)) ⊆ {t} ∪ ancestors H (A ∪ Z) := by
    apply anc_le (union_subset_union Subset.rfl (ancSelf H _))
    intro i hi j hj
    by_cases hit : i ∈ ({t} : Finset ι)
    · simp [K,bar,hit] at hj
    by_cases hjt : j ∈ ({t} : Finset ι)
    · exact mem_union_left _ hjt
    exact mem_union_right _ (paClosed H _ ((mem_union.mp hi).resolve_left hit)
      (mem_sdiff.mpr ⟨by simpa [K,bar,hit] using hj,hjt⟩))
  obtain ⟨r,hr⟩ := hg
  let U := (ancestors H {t}).filter fun i => r i < r t
  have sp : ancestors K P ⊆ U := by
    apply anc_le
    · intro i hi
      have hri := hr t i (hp hi)
      exact mem_filter.mpr ⟨paClosed H _ (ancSelf H _ (mem_singleton_self t))
        (mem_sdiff.mpr ⟨hp hi,fun h => (ne_of_lt hri) (congrArg r (mem_singleton.mp h))⟩),hri⟩
    intro i hi j hj
    obtain ⟨hi,hri⟩ := mem_filter.mp hi
    have hit : i ≠ t := fun he => (ne_of_lt hri) (congrArg r he)
    have hj' : j ∈ G i := by simpa [K,bar,hit] using hj
    have hrj := lt_trans (hr i j hj') hri
    exact mem_filter.mpr ⟨paClosed H _ hi (mem_sdiff.mpr
      ⟨hj',fun h => (ne_of_lt hrj) (congrArg r (mem_singleton.mp h))⟩),hrj⟩
  apply extend_sep (disjoint_union_right.mpr ⟨hta,htz⟩) hys hty
  apply disjoint_of_subset_left sk
  apply disjoint_of_subset_right sp
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨hanc,hri⟩ := mem_filter.mp hj
  rcases mem_union.mp hi with hi | hi
  · exact (ne_of_lt hri) (congrArg r (mem_singleton.mp hi))
  · exact disjoint_left.mp hs hanc hi
end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) {t : ι} {U S P T Y A Z : Finset ι}

/-- Randomize treatment using a fixed row of its original table. -/
private noncomputable def randomized (t : ι) (x : ∀ i, V i) : Model (bar G {t}) V where
  cpt i w := if i = t then M.cpt i x else M.cpt i w
  local_ i w w' e := by
    by_cases h : i = t
    · simp [h]
    · simp only [ite_eq_right h]
      exact M.local_ i w w' (by simpa [bar,h] using e)
  pos i w v := by split <;> exact M.pos _ _ _
  norm i w := by split <;> exact M.norm _ _

private theorem randomized_do (t : ι) (x z : ∀ i, V i) :
    (randomized M t x).doJoint {t} z = M.doJoint {t} z := by
  funext w
  unfold Model.doJoint
  split
  · apply prod_congr rfl
    intro i hi
    have hit : i ≠ t := by simpa using (mem_sdiff.mp hi).2
    simp [randomized,hit]
  · rfl

/-- In the randomized model Rule 3 removes the intervention even
when S contains descendants of t, since t is already a root. -/
private theorem constant_do (dc : DoCalculus ι V) (hg : Acyclic G)
    (htu : Disjoint {t} U) (hts : Disjoint {t} S) (hus : Disjoint U S)
    (hs : DSep (bar G {t}) {t} U S) {x z : ∀ i, V i} (hz : z ∈ off {t} x) :
    q M {t} U S z = q M {t} U S x := by
  let K := bar G {t}
  let N := randomized M t x
  have hk : Acyclic K := by
    obtain ⟨r,hr⟩ := hg
    refine ⟨r,fun i j hj => hr i j ?_⟩
    by_cases hi : i = t <;> simp [K,bar,hi] at hj
    exact hj
  have cut : bar K ({t} \ ancestors K S) = K := by
    funext i
    by_cases hi : i = t <;> simp [K,bar,hi]
  have eq : q M {t} U S = q N ∅ U S := by
    funext w
    have e := dc.rule3 K hk N ∅ U {t} S w w (fun _ _ => rfl)
      (by simp) (by simp) (by simp) htu.symm hus hts (by
        rw [bar_empty,cut,empty_union]
        exact hs.symm)
    rw [empty_union,show N.doJoint {t} w = M.doJoint {t} w from randomized_do M t x w] at e
    exact e
  rw [eq]
  exact q_off N hz (disjoint_empty_right _) htu hts

/-- If the parents of t have specified values, its original table
can be factored out of the observational marginal. -/
private theorem factor_table (hg : Acyclic G) (hp : G t ⊆ U) (x : ∀ i, V i) :
    q M ∅ ({t} ∪ U) ∅ x = M.cpt t x (x t) * q M {t} U ∅ x := by
  unfold q cond
  rw [union_empty,union_empty,M.doJoint_empty, ← mul_div_assoc]
  have total : marg M.joint ∅ x = marg (M.doJoint {t} x) ∅ x := by
    rw [← M.doJoint_empty x,marg_empty,marg_empty]
    exact (M.sum_doJoint hg ∅ x).trans (M.sum_doJoint hg {t} x).symm
  rw [total]
  congr 1
  unfold marg
  rw [sum_filter,sum_filter,mul_sum]
  apply sum_congr rfl
  intro w _
  by_cases hu : ∀ i ∈ U, w i = x i
  · by_cases ht : w t = x t
    · have e : ∀ i ∈ {t} ∪ U, w i = x i := by
        intro i hi
        rcases mem_union.mp hi with h | h
        · rwa [mem_singleton.mp h]
        · exact hu i h
      rw [ite_eq_left e,ite_eq_left hu,Model.doJoint,ite_eq_left (by simpa using ht)]
      have row := M.local_ t w x (fun i hi => hu i (hp hi))
      rw [← row,← ht,sdiff_singleton_eq_erase]
      exact (mul_prod_erase _ (fun i => M.cpt i w (w i)) (mem_univ t)).symm
    · have hn : ¬ ∀ i ∈ {t} ∪ U, w i = x i :=
        fun h => ht (h t (mem_union_left _ (mem_singleton_self t)))
      rw [ite_eq_right hn,ite_eq_left hu,Model.doJoint,ite_eq_right (by simpa using ht),mul_zero]
  · have hn : ¬ ∀ i ∈ {t} ∪ U, w i = x i :=
      fun h => hu (fun i hi => h i (mem_union_right _ hi))
    rw [ite_eq_right hn,ite_eq_right hu,mul_zero]

private theorem chain0 (X U W : Finset ι) (x : ∀ i, V i) :
    q M X U ∅ x * q M X W U x = q M X (U ∪ W) ∅ x := by
  simpa only [union_empty] using q_chain M X U W ∅ x

private theorem table_weight (hg : Acyclic G) (hp : G t ⊆ S ∪ U)
    (he : q M ∅ S {t} = q M {t} S ∅) (x : ∀ i, V i) :
    q M ∅ {t} ∅ x * q M ∅ U ({t} ∪ S) x = M.cpt t x (x t) * q M {t} U S x := by
  have pos : 0 < q M ∅ S {t} x :=
    div_pos (M.marg_doJoint_pos _ _ _) (M.marg_doJoint_pos _ _ _)
  apply mul_left_cancel₀ pos.ne'
  rw [mul_left_comm,Finset.union_comm {t} S,q_chain,chain0,
    factor_table M hg hp,mul_left_comm _ (M.cpt t x (x t)),he,chain0]

/-- Averaging the observational conditional over the treatment restores
the interventional conditional when U includes the remaining parents. -/
private theorem recover_joint (dc : DoCalculus ι V) (hg : Acyclic G)
    (htu : Disjoint {t} U) (hts : Disjoint {t} S) (hus : Disjoint U S)
    (hs : DSep (bar G {t}) {t} U S) (hp : G t ⊆ S ∪ U)
    (he : q M ∅ S {t} = q M {t} S ∅) :
    avg {t} (q M ∅ {t} ∅) (q M ∅ U ({t} ∪ S)) = q M {t} U S := by
  have htp : Disjoint {t} (G t) :=
    disjoint_of_subset_right hp (disjoint_union_right.mpr ⟨hts,htu⟩)
  funext x
  calc
    _ = ∑ w ∈ off {t} x, M.cpt t x (w t) * q M {t} U S x := by
      apply sum_congr rfl
      intro w hw
      rw [table_weight M hg hp he,constant_do M dc hg htu hts hus hs hw,
        M.local_ t w x (off_agree hw htp)]
    _ = _ := by
      rw [← sum_mul]
      have one : ∑ w ∈ off {t} x, M.cpt t x (w t) = 1 := by
        simpa only [off_empty,sum_singleton,Function.update_self,M.norm,
          LawfulSingleton.insert_empty_eq] using
          sum_off_insert (notMem_empty t) x (fun w => M.cpt t x (w t))
      rw [one,one_mul]

private theorem sum_parents (htp : Disjoint T P) (hpy : Disjoint P Y)
    (hps : Disjoint P S)
    (eq : avg T (q M ∅ T ∅) (q M ∅ (P ∪ Y) (T ∪ S)) = q M T (P ∪ Y) S) :
    avg T (q M ∅ T ∅) (q M ∅ Y (T ∪ S)) = q M T Y S := by
  funext x
  rw [← sum_q M htp.symm hpy hps x, ← eq]
  unfold avg
  rw [← off_union_sum htp.symm,Finset.union_comm P T,off_union_sum htp]
  apply sum_congr rfl
  intro w _
  rw [← sum_q M (disjoint_empty_right _) hpy
    (disjoint_union_right.mpr ⟨htp.symm,hps⟩) w,mul_sum]
  apply sum_congr rfl
  intro u hu
  rw [q_off M hu (disjoint_empty_right _) htp.symm (disjoint_empty_right _)]

/-- Combine the two observational weights as the joint distribution of
the whole first role under intervention on T. -/
private theorem joint_weight (dc : DoCalculus ι V) (hg : Acyclic G)
    (hta : Disjoint T A) (htz : Disjoint T Z) (haz : Disjoint A Z)
    (hnt : ¬ ∃ i ∈ T, i ∈ ancestors G Z) (hat : DSep (under G T) A T Z)
    (htz0 : DSep G T Z ∅) : q M ∅ (A ∪ Z) T = q M T (A ∪ Z) ∅ := by
  funext x
  rw [Finset.union_comm A Z, ← q_chain M ∅ Z A T, ← chain0 M T Z A,
    Finset.union_comm Z T, exchange M dc hg hta.symm haz htz hat,
    obs_empty M dc hg htz.symm htz0.symm, no_effect M dc hg htz.symm hnt]

/-- Include each parent of t missing from the outcome and conditioning
sets. This makes the treatment table available in each summand. After
averaging over t we can marginalize the extra parents again. -/
private theorem recover_outcome (dc : DoCalculus ι V) (hg : Acyclic G)
    (hty : Disjoint {t} Y) (hta : Disjoint {t} A) (htz : Disjoint {t} Z)
    (hys : Disjoint Y (A ∪ Z)) (haz : Disjoint A Z)
    (hat : DSep (under G {t}) A {t} Z) (htz0 : DSep G {t} Z ∅)
    (hs : DSep (bar G {t}) {t} Y (A ∪ Z))
    (he : q M ∅ (A ∪ Z) {t} = q M {t} (A ∪ Z) ∅) :
    avg {t} (q M ∅ {t} ∅) (q M ∅ Y ({t} ∪ (A ∪ Z))) = q M {t} Y (A ∪ Z) := by
  let P := G t \ (Y ∪ (A ∪ Z))
  have hp : P ⊆ G t := sdiff_subset
  have htp : Disjoint {t} P := by
    obtain ⟨r,hr⟩ := hg
    exact disjoint_singleton_left.mpr (fun ht => lt_irrefl _ (hr t t (hp ht)))
  have dp : Disjoint P (Y ∪ (A ∪ Z)) := sdiff_disjoint
  obtain ⟨hpy,hps⟩ := disjoint_union_right.mp dp
  have cover : G t ⊆ (A ∪ Z) ∪ (P ∪ Y) := by
    intro i hi
    by_cases h : i ∈ Y ∪ (A ∪ Z)
    · rcases mem_union.mp h with h | h
      · exact mem_union_right _ (mem_union_right _ h)
      · exact mem_union_left _ h
    · exact mem_union_right _ (mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩))
  exact sum_parents M htp hpy hps (recover_joint M dc hg
    (disjoint_union_right.mpr ⟨htp,hty⟩) (disjoint_union_right.mpr ⟨hta,htz⟩)
    (disjoint_union_left.mpr ⟨hps,hys⟩) (parent_sep hg hta htz haz hys htz0 hat hs hp)
    cover he)

set_option maxHeartbeats 800000 in
private theorem via_second (M : Model G V) (dc : DoCalculus ι V) (hg : Acyclic G)
    (R : Fin 5 → Finset ι)
    (hty : Disjoint (R 0) (R 1)) (hta : Disjoint (R 0) (R 2))
    (htb : Disjoint (R 0) (R 3)) (htz : Disjoint (R 0) (R 4))
    (hya : Disjoint (R 1) (R 2)) (hyb : Disjoint (R 1) (R 3))
    (hyz : Disjoint (R 1) (R 4)) (hab : Disjoint (R 2) (R 3))
    (haz : Disjoint (R 2) (R 4)) (hbz : Disjoint (R 3) (R 4))
    {t : ι} (ht : R 0 = {t}) (hs : W_2.HoldsSets G R) :
    value M (R 0) (R 1) (R 2 ∪ R 4) (R 3) = q M (R 0) (R 1) ∅ := by
  simp only [W_2, Crit.HoldsSets, Mut.graphSets, roleUnion,
    List.toFinset_cons, List.toFinset_nil, biUnion_insert, biUnion_empty, union_empty,
    bar_empty, under_empty] at hs
  set T := R 0
  set Y := R 1
  set A := R 2
  set B := R 3
  set Z := R 4

  obtain ⟨hnt,hat,hs,_,htz0,htazb,hyb'⟩ := hs
  have hys := disjoint_union_right.mpr ⟨hya,hyz⟩
  have he := joint_weight M dc hg hta htz haz hnt hat htz0
  have inner : avg T (q M ∅ T ∅) (q M ∅ Y (T ∪ (A ∪ Z))) = q M T Y (A ∪ Z) := by
    rw [ht] at hty hta htz hat htz0 hs he ⊢
    exact recover_outcome M dc hg hty hta htz hys haz hat htz0 hs he
  unfold value
  rw [Finset.union_assoc A Z B,Finset.union_comm Z B,
    average_treatment M dc hg hty hta htb htz hya hyb hyz hab hbz htazb hyb',
    Finset.union_left_comm A T Z,inner,he,
    avg_uncond M (disjoint_union_left.mpr ⟨hta.symm,htz.symm⟩) hys.symm]

end

theorem sufficient : Formula.SetSufficient F H := by
  apply sufficient_pruned
  intro hdo n G hG R t y hR h card M x
  let dc := hdo n card
  have hd := hR.disjoint
  rw [eval_value M R (hd 2 3 (by decide)) (hd 0 3 (by decide))]
  suffices value M (R 0) (R 1) (R 2) (R 3) = q M (R 0) (R 1) ∅ by
    rw [this,hR.treatment,hR.outcome,M.effect_eq_cond hG]
    rfl
  have via (S : Finset (Fin n)) (hS : S ⊆ R 2)
      (hs : W_1.HoldsSets G (isolateSet R 0 S) ∨ W_2.HoldsSets G (isolateSet R 0 S)) :
      value M (R 0) (R 1) (R 2) (R 3) = q M (R 0) (R 1) ∅ := by
    have sub : R 2 \ S ⊆ R 2 := sdiff_subset
    have ht := hd 0 2 (by decide)
    have hy := hd 1 2 (by decide)
    have hb := hd 3 2 (by decide)
    have e : value M (R 0) (R 1) (R 2 \ S ∪ S) (R 3) = q M (R 0) (R 1) ∅ := by
      rcases hs with hs | hs
      · exact via_case M dc hG (isolateSet R 0 S)
          (hd 0 1 (by decide)) (disjoint_of_subset_right sub ht)
          (hd 0 3 (by decide)) (disjoint_of_subset_right hS ht)
          (disjoint_of_subset_right sub hy) (hd 1 3 (by decide))
          (disjoint_of_subset_right hS hy) (disjoint_of_subset_left sub hb.symm)
          sdiff_disjoint (disjoint_of_subset_right hS hb) hs
      · exact via_second M dc hG (isolateSet R 0 S)
          (hd 0 1 (by decide)) (disjoint_of_subset_right sub ht)
          (hd 0 3 (by decide)) (disjoint_of_subset_right hS ht)
          (disjoint_of_subset_right sub hy) (hd 1 3 (by decide))
          (disjoint_of_subset_right hS hy) (disjoint_of_subset_left sub hb.symm)
          sdiff_disjoint (disjoint_of_subset_right hS hb) hR.treatment hs
    rwa [sdiff_union_of_subset hS] at e
  rcases h with h | ⟨S,hS,hs,_⟩ | ⟨S,hS,hs,_⟩
  · exact base_case M dc hG R hd h
  · exact via S hS (Or.inl hs)
  · exact via S hS (Or.inr hs)

end IdTheory.Discovered.Shape11

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape11.F IdTheory.Discovered.Shape11.H :=
  IdTheory.Discovered.Shape11.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape11.F IdTheory.Discovered.Shape11.H :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape11.sufficient

#print axioms IdTheory.Discovered.Shape11.sufficient
