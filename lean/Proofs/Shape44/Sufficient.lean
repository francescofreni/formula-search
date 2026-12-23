import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape44

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (((({T} ⊥ {B} | {A} in G) ∨ ({T} ⊥ {Y} | {A, B} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ (({Y} ⊥ {A} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {} in G))))) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[bar T; under B]) ∧ ({T} ⊥ {Y} | {B} in G[bar T,B]) ∧ (({A} ⊥ {B} | {} in G) ∨ ({A} ⊥ {Y} | {B} in G[bar B])) ∧ ({B} ⊥ {T, A} | {} in G[bar B]) ∧ ({B} ⊥ {Y} | {T, A} in G[under B]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] []))) (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.or (.dsep ⟨[], []⟩ [1] [2] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [])))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[0], [3]⟩ [3] [1] [0]) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] [3]) (.and (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[3], []⟩ [2] [1] [3])) (.and (.dsep ⟨[3], []⟩ [3] [0, 2] []) (.dsep ⟨[], [3]⟩ [3] [1] [0, 2]))))))))
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}

-- Iterating an extensive operation on a finite set reaches a fixed point.
private theorem closure_fixed (f : Finset ι → Finset ι)
    (hf : ∀ S, S ⊆ f S) (S : Finset ι) :
    f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S := by
  have grow : ∀ k : ℕ, f (f^[k] S) ≠ f^[k] S → k < (f (f^[k] S)).card := by
    intro k
    induction k with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _)
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have prev : f (f^[k] S) ≠ f^[k] S := by
        intro he
        exact h (congrArg f he)
      exact lt_of_le_of_lt (Nat.succ_le_of_lt (ih prev))
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
  by_contra h
  exact (not_lt_of_ge (card_le_univ _)) (grow _ h)

omit [Fintype ι] [DecidableEq ι] in
private theorem iterate_invariant (f : Finset ι → Finset ι)
    (P : Finset ι → Prop) (step : ∀ S, P S → P (f S))
    {S : Finset ι} (start : P S) (k : ℕ) : P (f^[k] S) := by
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

-- After cutting incoming edges to t, it is isolated in the ancestral
-- moral graph whenever it is not an ancestor of y.
private theorem separated_of_nonancestor {t y : ι} (hty : t ≠ y)
    (hna : t ∉ ancestors G {y}) : DSep (bar G {t}) {t} {y} ∅ := by
  let A := ancestors G {y}
  let H := bar G {t}
  let U := ancestors H {t, y}
  have hy : y ∈ A :=
    iterate_invariant (addParents G) (fun S => y ∈ S)
      (fun _ h => mem_union_left _ h) (mem_singleton_self y) _
  have closed : addParents G A = A :=
    closure_fixed (addParents G) (fun _ _ h => mem_union_left _ h) _
  have parent : ∀ {i j}, i ∈ A → j ∈ H i → j ∈ A := by
    intro i j hi hj
    have hi' : i ≠ t := fun e => hna (e ▸ hi)
    have hj' : j ∈ G i := by simpa [H, bar, hi'] using hj
    exact closed ▸ (show j ∈ addParents G A from
      mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj'⟩))
  have root : H t = ∅ := by simp [H, bar]
  have sub : U ⊆ insert t A := by
    apply iterate_invariant (addParents H) (fun S => S ⊆ insert t A)
    · intro S hS j hj
      rcases mem_union.mp hj with h | h
      · exact hS h
      obtain ⟨_, i, hi, hp⟩ := mem_filter.mp h
      rcases mem_insert.mp (hS hi) with rfl | hi'
      · simp [root] at hp
      exact mem_insert_of_mem (parent hi' hp)
    · simp [hy]
  have out : ∀ i ∈ U, t ∉ H i := by
    intro i hi ht
    rcases mem_insert.mp (sub hi) with rfl | hi'
    · simp [root] at ht
    exact hna (parent hi' ht)
  have iso : ∀ i j, moralAdj H U i j → i ≠ t ∧ j ≠ t := by
    rintro i j ⟨hi, hj, h⟩
    constructor
    · rintro rfl
      rcases h with h | h | ⟨c, hc, ht, _⟩
      · simp [root] at h
      · exact out _ hj h
      · exact out c hc ht
    · rintro rfl
      rcases h with h | h | ⟨c, hc, _, ht⟩
      · exact out _ hi h
      · simp [root] at h
      · exact out c hc ht
  have avoid : ∀ (i j : ι), i ≠ j → (i = t ∨ j = t) →
      j ∉ (addNeighbours H U ∅)^[Fintype.card ι] {i} := by
    intro i j hij h
    rcases h with rfl | rfl
    · have fix : addNeighbours H U ∅ {i} = {i} := by
        ext k
        simp [addNeighbours]
        exact fun e => ((iso i k e).1 rfl).elim
      rw [Function.iterate_fixed fix]
      exact fun e => hij (mem_singleton.mp e).symm
    · apply iterate_invariant (addNeighbours H U ∅) (fun S => j ∉ S)
      · intro S hS hj
        rcases mem_union.mp hj with h | h
        · exact hS h
        obtain ⟨_, _, k, _, e⟩ := mem_filter.mp h
        exact (iso k j e).2 rfl
      · simp [Ne.symm hij]
  unfold DSep DSepDir
  simp only [union_empty, sdiff_empty, singleton_union, disjoint_singleton_right]
  rw [show ({y, t} : Finset ι) = {t, y} by ext; simp [or_comm]]
  exact ⟨avoid t y hty (.inl rfl), avoid y t hty.symm (.inr rfl)⟩

end GraphFacts

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

-- Express all the identities as equalities of functions of the assignment.
private def p (X : Finset ι) (v : ι) (D : Finset ι) (x : ∀ j, V j) : ℝ :=
  IdTheory.cond (M.doJoint X x) {v} D x

private def avg (w : ι) (weight f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ u : V w, weight (Function.update x w u) * f (Function.update x w u)

private theorem obs (v : ι) (D : Finset ι) (x : ∀ j, V j) :
    p M ∅ v D x = IdTheory.cond M.joint {v} D x := by
  rw [p, M.doJoint_empty]

private theorem avg_total {X D : Finset ι} {w v : ι}
    (hwX : w ∉ X) (hwD : w ∉ D) (hvw : v ≠ w) :
    avg w (p M X w D) (p M X v (insert w D)) = p M X v D := by
  funext x
  have fixed : ∀ u : V w, M.doJoint X (Function.update x w u) = M.doJoint X x :=
    fun _ => M.doJoint_congr X fun i hi =>
      Function.update_of_ne (by rintro rfl; exact hwX hi) _ _
  simp only [avg, p, fixed]
  symm
  exact cond_total _ hwD hvw x fun u => by
    rw [← fixed u]
    exact M.marg_doJoint_pos _ _ _

private theorem avg_const {X C D : Finset ι} {w v : ι}
    (hwC : w ∉ C) (hw : w ∉ X ∪ insert v D) :
    avg w (p M ∅ w C) (p M X v D) = p M X v D := by
  funext x
  have const : ∀ u : V w, p M X v D (Function.update x w u) = p M X v D x :=
    fun _ => Factor.sem_congr M ⟨X, v, D⟩ fun i hi =>
      Function.update_of_ne (by rintro rfl; exact hw hi) _ _
  have pos : 0 < marg M.joint C x := by
    rw [← M.doJoint_empty x]
    exact M.marg_doJoint_pos _ _ _
  simp only [avg, const, obs M w C, ← Finset.sum_mul, sum_cond_one _ hwC x pos, one_mul]

-- Reverse the two factorizations of the joint distribution of a and b.
private theorem avg_reverse {a b : ι} (hab : a ≠ b) (f : (∀ j, V j) → ℝ) :
    avg b (p M ∅ b ∅) (avg a (p M ∅ a {b}) f) =
    avg a (p M ∅ a ∅) (avg b (p M ∅ b {a}) f) := by
  funext x
  have swap (z : ∀ j, V j) : p M ∅ b ∅ z * p M ∅ a {b} z =
      p M ∅ a ∅ z * p M ∅ b {a} z := by
    have chain (u w : ι) := cond_mul_cond (M.doJoint ∅ z) u w ∅ z
      (M.marg_doJoint_pos ∅ _ z).ne'
    unfold p
    simpa only [LawfulSingleton.insert_empty_eq] using
      (chain b a).trans ((congrArg (fun S => marg (M.doJoint ∅ z) S z /
        marg (M.doJoint ∅ z) ∅ z) (Finset.insert_comm a b ∅)).trans (chain a b).symm)
  have ignore {i j : ι} (h : i ≠ j) (z : ∀ j, V j) (u : V j) :
      p M ∅ i ∅ (Function.update z j u) = p M ∅ i ∅ z := by
    rw [obs, obs]
    apply cond_congr
    simpa using Function.update_of_ne h u z
  simp only [avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← mul_assoc, ← ignore hab.symm (Function.update x b v) u,
    ← ignore hab (Function.update x a u) v, Function.update_comm hab u v, swap]

-- Extract the nested averages from the formula's simultaneous outer sum.
private def expression (t y a b : ι) :=
  avg b (p M ∅ b {t})
    (avg a (p M ∅ a {b}) (avg t (p M ∅ t {a}) (p M ∅ y {t, a, b})))

private theorem eval_expression (r : Fin 4 → ι) (hr : Function.Injective r) (x : ∀ j, V j) :
    (F.map r).eval M.joint x = expression M (r 0) (r 1) (r 2) (r 3) x := by
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have hat : r 2 ≠ r 0 := hr.ne (by decide)
  have single (w : ι) (z : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
      ∑ q ∈ off {w} z, f q = ∑ u : V w, f (Function.update z w u) := by
    have h := sum_off_insert (S := ∅) (notMem_empty w) z f
    simpa only [LawfulSingleton.insert_empty_eq, off_empty, Finset.sum_singleton] using h
  have ignore (z : ∀ j, V j) (u : V (r 2)) :
      p M ∅ (r 3) {r 0} (Function.update z (r 2) u) = p M ∅ (r 3) {r 0} z :=
    Factor.sem_congr M ⟨∅, r 3, {r 0}⟩ fun i hi =>
      Function.update_of_ne (by rintro rfl; simp [Factor.deps, hab, hat] at hi) _ _
  simp only [F, Formula.map, image_insert, image_singleton, Formula.eval_sum,
    Formula.eval_mul, Formula.eval_prob, ← obs]
  change (∑ z ∈ off {r 2, r 3} x, p M ∅ (r 2) {r 3} z * (p M ∅ (r 3) {r 0} z *
    (∑ q ∈ off {r 0} z, p M ∅ (r 0) {r 2} q * p M ∅ (r 1) {r 0, r 2, r 3} q))) = _
  rw [sum_off_insert (show r 2 ∉ ({r 3} : Finset ι) by simp [hab])]
  simp only [single, ignore, expression, avg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- Rule 1 for observations and rule 2 for a single action.
private theorem drop_obs {v w : ι} {D : Finset ι} (sep : DSep G {v} {w} D)
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D) :
    p M ∅ v (insert w D) = p M ∅ v D := by
  funext z
  simpa only [p, singleton_union] using
    dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
      (by simpa using sep)

private theorem exchange {w v : ι} {D : Finset ι} (sep : DSep (under G {w}) {w} {v} D)
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D) :
    p M ∅ v (insert w D) = p M {w} v D := by
  funext z
  simpa only [p, singleton_union, empty_union] using
    dc.rule2 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
      (by simpa using sep.symm)

private theorem independent {v w : ι} (sep : DSep G {v} {w} ∅) (hvw : v ≠ w) :
    p M ∅ v {w} = p M ∅ v ∅ := by
  simpa only [LawfulSingleton.insert_empty_eq] using
    drop_obs M dc hG sep hvw (notMem_empty _) (notMem_empty _)

private theorem unadjusted {w v : ι} (sep : DSep (under G {w}) {w} {v} ∅) (hvw : v ≠ w) :
    p M ∅ v {w} = p M {w} v ∅ := by
  simpa only [LawfulSingleton.insert_empty_eq] using
    exchange M dc hG sep hvw (notMem_empty _) (notMem_empty _)

-- Rule 3 for an arbitrary vector of outcomes.
private theorem drop_action {w : ι} {S : Finset ι} (sep : DSep (bar G {w}) {w} S ∅)
    (hw : w ∉ S) (z : ∀ j, V j) :
    IdTheory.cond (M.doJoint {w} z) S ∅ z = IdTheory.cond (M.doJoint ∅ z) S ∅ z := by
  simpa only [empty_union] using
    dc.rule3 G hG M ∅ S {w} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [hw]) (by simp) (by simp)
      (by simpa using sep.symm)

-- The invariance of the joint law of (t,a) gives both factors needed
-- to apply total probability twice in the law under do(b).
private theorem invariant_pair {t a b : ι}
    (sep : DSep (bar G {b}) {b} {t, a} ∅) (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b) :
    p M {b} a ∅ = p M ∅ a ∅ ∧ p M {b} t {a} = p M ∅ t {a} := by
  have joint (z : ∀ j, V j) :
      marg (M.doJoint {b} z) {t, a} z = marg (M.doJoint ∅ z) {t, a} z := by
    have h := drop_action M dc hG sep (by simp [htb.symm, hab.symm]) z
    simpa only [IdTheory.cond, union_empty, marg_empty, M.sum_doJoint hG, div_one] using h
  have first (z : ∀ j, V j) :
      marg (M.doJoint {b} z) {a} z = marg (M.doJoint ∅ z) {a} z := by
    have ht : t ∉ ({a} : Finset ι) := by simp [hta]
    rw [← sum_marg_insert _ ht z, ← sum_marg_insert (M.doJoint ∅ z) ht z]
    refine Finset.sum_congr rfl fun u _ => ?_
    have eq : M.doJoint {b} (Function.update z t u) = M.doJoint {b} z := by
      apply M.doJoint_congr
      simpa using Function.update_of_ne htb.symm u z
    simpa only [eq, M.doJoint_empty] using joint (Function.update z t u)
  constructor
  · funext z
    simp only [p, IdTheory.cond, union_empty, first, marg_empty, M.sum_doJoint hG]
  · funext z
    simp only [p, IdTheory.cond, singleton_union, joint, first]

-- Remove the direct action on t once b is set, by rules 2 and 3.
private theorem mediator {t y b : ι}
    (h2 : DSep (under (bar G {t}) {b}) {b} {y} {t})
    (h3 : DSep (bar G {t, b}) {t} {y} {b})
    (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b) :
    p M {t} y {b} = p M {b} y ∅ := by
  funext z
  have cut : bar (bar G {b}) {t} = bar G {t, b} := by
    funext i
    by_cases hi : i = t <;> simp [bar, hi]
  have pair : ({b, t} : Finset ι) = {t, b} := by ext; simp [or_comm]
  have step2 := dc.rule2 G hG M {t} {y} {b} ∅ z z (fun _ _ => rfl)
    (by simp [hty]) (by simp [htb]) (by simp) (by simp [hyb]) (by simp) (by simp)
    (by simpa using h2.symm)
  have step3 := dc.rule3 G hG M {b} {y} {t} ∅ z z (fun _ _ => rfl)
    (by simp [hyb.symm]) (by simp [htb.symm]) (by simp) (by simp [hty.symm])
    (by simp) (by simp) (by simpa [cut] using h3.symm)
  simp only [singleton_union, union_empty, pair] at step2 step3
  exact step2.trans step3

private theorem drop_given_action {a b y : ι}
    (sep : DSep (bar G {b}) {a} {y} {b}) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) :
    p M {b} y {a} = p M {b} y ∅ := by
  funext z
  simpa only [p, union_empty] using
    dc.rule1 G hG M {b} {y} {a} ∅ z z (fun _ _ => rfl)
      (by simp [hyb.symm]) (by simp [hab.symm]) (by simp) (by simp [hya])
      (by simp) (by simp) (by simpa using sep.symm)


-- In two branches the inner average is P(y | a,b), which can then be
-- averaged over a to give P(y | b).
private theorem reduce_to_b {t y a b : ι}
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h : DSep G {t} {b} {a} ∨ DSep G {t} {y} {a, b}) :
    expression M t y a b = avg b (p M ∅ b {t}) (p M ∅ y {b}) := by
  have inner : avg t (p M ∅ t {a}) (p M ∅ y {t, a, b}) = p M ∅ y {a, b} := by
    rcases h with h | h
    · have weight := drop_obs M dc hG h htb (by simp [hta]) (by simp [hab.symm])
      rw [show ({b, a} : Finset ι) = {a, b} by ext; simp [or_comm]] at weight
      rw [← weight]
      exact avg_total M (by simp) (by simp [hta, htb]) hty.symm
    · rw [drop_obs M dc hG h.symm hty.symm (by simp [hya, hyb]) (by simp [hta, htb])]
      apply avg_const <;> simp [hta, htb, hty]
  unfold expression
  rw [inner, avg_total M (notMem_empty a) (show a ∉ ({b} : Finset ι) by simp [hab]) hya]

-- If y is independent of b given t,a, averaging over t gives P(y | a).
private theorem reduce_via_a {t y a b : ι}
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (sep : DSep G {y} {b} {t, a})
    (h : DSep G {y} {a} ∅ ∨ DSep G {a} {b} ∅ ∨ DSep G {t} {b} ∅) :
    expression M t y a b = p M ∅ y ∅ := by
  have perm : ({t, a, b} : Finset ι) = {b, t, a} := by
    ext
    simp only [Finset.mem_insert, mem_singleton]
    tauto
  rw [expression, perm, drop_obs M dc hG sep hyb (by simp [hty.symm, hya])
    (by simp [htb.symm, hab.symm]),
    avg_total M (notMem_empty t) (show t ∉ ({a} : Finset ι) by simp [hta]) hty.symm]
  have ca : avg a (p M ∅ a ∅) (p M ∅ y {a}) = p M ∅ y ∅ :=
    avg_total M (by simp) (by simp) hya
  have cb : avg b (p M ∅ b {t}) (p M ∅ y ∅) = p M ∅ y ∅ := by
    apply avg_const <;> simp [htb.symm, hyb.symm]
  rcases h with h | h | h
  · have e : avg a (p M ∅ a {b}) (p M ∅ y ∅) = p M ∅ y ∅ := by
      apply avg_const <;> simp [hab, hya.symm]
    rw [independent M dc hG h hya, e, cb]
  · rw [independent M dc hG h hab, ca, cb]
  · have e : avg b (p M ∅ b {a}) (p M ∅ y {a}) = p M ∅ y {a} := by
      apply avg_const <;> simp [hab.symm, hyb.symm]
    rw [independent M dc hG h.symm htb.symm, avg_reverse M hab, e, ca]

private theorem via_mediator {t y a b : ι}
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h1 : DSep (under G {t}) {t} {b} ∅)
    (h2 : DSep (under (bar G {t}) {b}) {b} {y} {t})
    (h3 : DSep (bar G {t, b}) {t} {y} {b})
    (h4 : DSep G {a} {b} ∅ ∨ DSep (bar G {b}) {a} {y} {b})
    (h5 : DSep (bar G {b}) {b} {t, a} ∅)
    (h6 : DSep (under G {b}) {b} {y} {t, a}) :
    expression M t y a b = p M {t} y ∅ := by
  obtain ⟨ea, et⟩ := invariant_pair M dc hG h5 hta htb hab
  have inner : avg t (p M ∅ t {a}) (p M ∅ y {t, a, b}) = p M {b} y {a} := by
    have perm : ({t, a, b} : Finset ι) = {b, t, a} := by
      ext
      simp only [Finset.mem_insert, mem_singleton]
      tauto
    rw [perm, exchange M dc hG h6 hyb (by simp [hty.symm, hya])
      (by simp [htb.symm, hab.symm]), ← et]
    exact avg_total M (by simp [htb]) (by simp [hta]) hty.symm
  have middle : avg a (p M ∅ a {b}) (p M {b} y {a}) = p M {b} y ∅ := by
    rcases h4 with h | h
    · rw [independent M dc hG h hab, ← ea]
      exact avg_total M (by simp [hab]) (by simp) hya
    · rw [drop_given_action M dc hG h hya hyb hab]
      apply avg_const <;> simp [hab, hya.symm]
  rw [expression, inner, middle, unadjusted M dc hG h1 htb.symm,
    ← mediator M dc hG h2 h3 hty htb hyb]
  exact avg_total M (by simp [htb.symm]) (by simp) hyb

end

theorem sufficient : Formula.Sufficient F C := by
  intro allDC n G hG r hr hc card M x
  have dc := allDC n card
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  rw [eval_expression M r hr, M.effect_eq_cond hG]
  suffices expression M (r 0) (r 1) (r 2) (r 3) = p M {r 0} (r 1) ∅ from
    congrFun this x
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  generalize r 0 = t, r 1 = y, r 2 = a, r 3 = b at hc hty hta htb hya hyb hab ⊢
  have reduce := reduce_to_b M dc hG hty hta htb hya hyb hab
  rcases hc with ⟨hna, h⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
  · have noEffect : p M {t} y ∅ = p M ∅ y ∅ := by
      funext z
      exact drop_action M dc hG (separated_of_nonancestor hty hna) (by simp [hty]) z
    rw [noEffect]
    rcases h with ⟨inner, outer⟩ | ⟨sep, alt⟩
    · rw [reduce inner]
      rcases outer with ht | hy
      · rw [independent M dc hG ht.symm htb.symm]
        exact avg_total M (by simp) (by simp) hyb
      · rw [independent M dc hG hy hyb]
        apply avg_const <;> simp [htb.symm, hyb.symm]
    · exact reduce_via_a M dc hG hty hta htb hya hyb hab sep alt
  · rw [reduce (.inr h3), ← unadjusted M dc hG h1 hty.symm]
    have e := drop_obs M dc hG h2.symm hty.symm (by simp [hyb]) (by simp [htb])
    rw [show ({t, b} : Finset (Fin n)) = {b, t} by ext; simp [or_comm]] at e
    rw [← e]
    exact avg_total M (by simp) (by simp [htb.symm]) hyb
  · exact via_mediator M dc hG hty hta htb hya hyb hab h1 h2 h3 h4 h5 h6

end IdTheory.Discovered.Shape44

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape44.F IdTheory.Discovered.Shape44.C :=
  IdTheory.Discovered.Shape44.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape44.F IdTheory.Discovered.Shape44.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape44.sufficient

#print axioms IdTheory.Discovered.Shape44.sufficient
