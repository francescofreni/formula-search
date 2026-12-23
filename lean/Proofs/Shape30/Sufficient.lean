import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape30

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | a) P(t | a, b, y) P(y | b))) / ((sum_{b, y} P(b | a) P(t | a, b, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))) (.sum {1, 3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {3})))))))

/-- The criterion: ((({A} ⊥ {Y} | {B} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({A} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G)) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {T} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ (({T} ⊥ {B} | {A} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ¬(T ∈ An(Y) in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [0]))) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [1] [3] [0]))) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [3] [])) (.not (.anc ⟨[], []⟩ 0 1)))))))
section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Each strict step adds at least one vertex, so the iteration reaches
-- a fixed point within as many steps as there are vertices.
omit [DecidableEq ι] in
private theorem saturated (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s)
    (s : Finset ι) :
    f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s := by
  have grow : ∀ k : ℕ, f (f^[k] s) ≠ f^[k] s → k < (f (f^[k] s)).card := by
    intro k
    induction k with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _)
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have prev : f (f^[k] s) ≠ f^[k] s := by
        intro e
        exact h (congrArg f e)
      exact lt_of_le_of_lt (ih prev)
        (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩))
  by_contra h
  exact (not_lt_of_ge (card_le_univ _)) (grow _ h)

omit [Fintype ι] [DecidableEq ι] in
private theorem iter_invariant (f : Finset ι → Finset ι) (P : Finset ι → Prop)
    (s : Finset ι) (hs : P s) (step : ∀ u, P u → P (f u)) (k : ℕ) :
    P (f^[k] s) := by
  induction k with
  | zero => exact hs
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

-- In the ancestral moral graph after cutting incoming edges, t is isolated.
private theorem cut_sep {G : Graph ι} {t v : ι} (htv : t ≠ v)
    (h : t ∉ ancestors G {v}) : DSep (bar G {t}) {v} {t} ∅ := by
  let H := bar G {t}
  let A := ancestors G {v}
  let B := ancestors H ({v} ∪ {t})
  have hv : v ∈ A :=
    iter_invariant (addParents G) (fun u => v ∈ u) {v} (mem_singleton_self _)
      (fun _ hu => mem_union_left _ hu) _
  have closed : ∀ i ∈ A, ∀ j ∈ G i, j ∈ A := by
    have e : addParents G A = A := saturated (addParents G)
      (fun _ _ hi => mem_union_left _ hi) {v}
    intro i hi j hj
    rw [← e]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)
  have ht : H t = ∅ := by simp [H, bar]
  have sub : B ⊆ insert t A := by
    refine iter_invariant (addParents H) (fun u => u ⊆ insert t A) ({v} ∪ {t})
      (by simp [Finset.subset_iff, hv]) ?_ _
    intro u hu j hj
    rcases mem_union.mp hj with hj | hj
    · exact hu hj
    obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
    rcases mem_insert.mp (hu hi) with rfl | hiA
    · rw [ht] at hji
      exact (notMem_empty _ hji).elim
    · have hg : j ∈ G i := by
        simpa [H, bar, show i ≠ t from fun e => h (e ▸ hiA)] using hji
      exact mem_insert_of_mem (closed i hiA j hg)
  have nochild : ∀ i ∈ B, t ∉ H i := by
    intro i hi
    by_cases e : i = t
    · rw [e, ht]
      exact notMem_empty _
    have hiA := (mem_insert.mp (sub hi)).resolve_left e
    simpa [H, bar, e] using (show t ∉ G i from fun ht' => h (closed i hiA t ht'))
  have iso : ∀ i, ¬ moralAdj H B i t ∧ ¬ moralAdj H B t i := by
    intro i
    constructor
    · rintro ⟨hi, _, hi' | hi' | ⟨c, hc, _, hc'⟩⟩
      · exact nochild i hi hi'
      · rw [ht] at hi'
        exact notMem_empty _ hi'
      · exact nochild c hc hc'
    · rintro ⟨_, hi, hi' | hi' | ⟨c, hc, hc', _⟩⟩
      · rw [ht] at hi'
        exact notMem_empty _ hi'
      · exact nochild i hi hi'
      · exact nochild c hc hc'
  change DSep H {v} {t} ∅
  unfold DSep DSepDir
  simp only [union_empty, sdiff_empty, union_comm ({t} : Finset ι) {v}]
  constructor
  · rw [disjoint_singleton_right]
    refine iter_invariant (addNeighbours H B ∅) (fun u => t ∉ u) {v}
      (by simp [htv]) ?_ _
    intro u hu hm
    obtain ⟨i, _, hi⟩ := (mem_filter.mp ((mem_union.mp hm).resolve_left hu)).2.2
    exact (iso i).1 hi
  · rw [disjoint_singleton_right]
    have sub' : (addNeighbours H B ∅)^[Fintype.card ι] {t} ⊆ {t} := by
      refine iter_invariant (addNeighbours H B ∅) (fun u => u ⊆ {t}) {t}
        (Subset.refl _) ?_ _
      intro u hu i hi
      rcases mem_union.mp hi with hi | hi
      · exact hu hi
      obtain ⟨j, hj, hj'⟩ := (mem_filter.mp hi).2.2
      have e := mem_singleton.mp (hu hj)
      rw [e] at hj'
      exact ((iso i).2 hj').elim
    exact fun hmem => htv (mem_singleton.mp (sub' hmem)).symm

end GraphFacts

noncomputable section

open Function

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι}

-- Sums and averages rebind only the indicated coordinate.
private def sumAt (i : ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ u : V i, f (update x i u)

private def ignores (i : ι) (f : (∀ j, V j) → ℝ) : Prop :=
  ∀ (x : ∀ j, V j) (u : V i), f (update x i u) = f x

private theorem sum_single (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = sumAt i f x := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton, sumAt]
    using sum_off_insert (notMem_empty i) x f

private theorem sum_pair {i j : ι} (h : i ≠ j) (x : ∀ k, V k)
    (f : (∀ k, V k) → ℝ) :
    ∑ z ∈ off {i,j} x, f z = sumAt j (sumAt i f) x := by
  rw [sum_off_insert (show i ∉ ({j} : Finset ι) by simp [h]), sum_single]
  rfl

variable (M : Model G V)

private def p (v : ι) (D : Finset ι) : (∀ j, V j) → ℝ := cond M.joint {v} D

private def avg (v : ι) (D : Finset ι) (f : (∀ j, V j) → ℝ) : (∀ j, V j) → ℝ :=
  sumAt v (fun z => p M v D z * f z)

private theorem mpos (D : Finset ι) (x : ∀ j, V j) : 0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private theorem ppos (v : ι) (D : Finset ι) (x : ∀ j, V j) : 0 < p M v D x :=
  div_pos (mpos M _ _) (mpos M _ _)

private theorem p_ignore {i v : ι} {D : Finset ι} (hi : i ≠ v) (hd : i ∉ D) :
    ignores i (p M v D) := by
  intro x u
  apply cond_congr
  intro j hj
  apply update_of_ne
  rintro rfl
  simp [hi, hd] at hj

private theorem p_one {v : ι} {D : Finset ι} (hv : v ∉ D) (x : ∀ j, V j) :
    sumAt v (p M v D) x = 1 := sum_cond_one _ hv x (mpos M D x)

private theorem p_total {v w : ι} {D : Finset ι} (hw : w ∉ D) (hvw : v ≠ w) :
    avg M w D (p M v (insert w D)) = p M v D := by
  funext x
  exact (cond_total _ hw hvw x (fun _ => mpos M _ _)).symm

private theorem p_swap (u w : ι) (D : Finset ι) (x : ∀ j, V j) :
    p M u D x * p M w (insert u D) x =
      p M w D x * p M u (insert w D) x := by
  unfold p
  rw [cond_mul_cond _ _ _ _ _ (mpos M _ _).ne',
      cond_mul_cond _ _ _ _ _ (mpos M _ _).ne', Finset.insert_comm]

private theorem avg_fixed {v : ι} {D : Finset ι} (hv : v ∉ D)
    {f : (∀ j, V j) → ℝ} (hf : ignores v f) : avg M v D f = f := by
  funext x
  unfold avg sumAt
  simp only [hf x, ← Finset.sum_mul]
  rw [show (∑ u : V v, p M v D (update x v u)) = 1 from p_one M hv x, one_mul]

-- Averaging over a and then b gives the marginal average over b,
-- provided the integrand does not use a.
private theorem avg_collapse {a b : ι} (hab : a ≠ b)
    {f : (∀ j, V j) → ℝ} (hf : ignores a f) :
    avg M a ∅ (avg M b {a} f) = avg M b ∅ f := by
  funext x
  have hpa := p_ignore M hab.symm (notMem_empty b)
  have htot := p_total M (notMem_empty a) hab.symm
  simp only [LawfulSingleton.insert_empty_eq] at htot
  unfold avg sumAt
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← congrFun htot (update x b u)]
  unfold avg sumAt
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  dsimp only
  rw [update_comm hab, hf, update_comm hab.symm, hpa, mul_assoc]

-- Normalize the sum over b by its total over y.
private def normalize (b y : ι) (f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  sumAt b f x / sumAt b (sumAt y f) x

private theorem normalized_weight {b y : ι} {D : Finset ι}
    {w f : (∀ j, V j) → ℝ} (hy : y ∉ D) (hw : ignores y w)
    (e : ∀ z, f z = w z * p M y D z) (x : ∀ j, V j) :
    normalize b y f x = sumAt b (fun z => w z * p M y D z) x / sumAt b w x := by
  have den : sumAt y f = w := by
    funext z
    unfold sumAt
    simp only [e, hw z, ← Finset.mul_sum]
    rw [show (∑ u : V y, p M y D (update z y u)) = 1 from p_one M hy z, mul_one]
  unfold normalize
  rw [den, funext e]

-- A common positive multiplier independent of both summed variables cancels.
private theorem normalized_avg {b y : ι} {E D : Finset ι}
    {c f : (∀ j, V j) → ℝ} (hyb : y ≠ b) (hb : b ∉ E) (hye : y ∉ E)
    (hyd : y ∉ D) (hc : ∀ z, 0 < c z) (hcb : ignores b c) (hcy : ignores y c)
    (e : ∀ z, f z = c z * p M b E z * p M y D z) :
    normalize b y f = avg M b E (p M y D) := by
  have hw : ignores y (fun z => c z * p M b E z) := by
    intro x u
    dsimp only
    rw [hcy, p_ignore M hyb hye]
  funext x
  rw [normalized_weight M hyd hw e]
  unfold sumAt avg
  simp only [sumAt, hcb x, mul_assoc, ← Finset.mul_sum]
  rw [show (∑ u : V b, p M b E (update x b u)) = 1 from p_one M hb x,
      mul_one, mul_div_cancel_left₀ _ (hc x).ne']

-- If the outcome conditional ignores b, even nonconstant weights cancel.
private theorem normalized_fixed {b y : ι} {D : Finset ι}
    {w f : (∀ j, V j) → ℝ} (hy : y ∉ D) (hby : b ≠ y) (hb : b ∉ D)
    (hw : ignores y w) (hp : ∀ z, 0 < w z)
    (e : ∀ z, f z = w z * p M y D z) : normalize b y f = p M y D := by
  funext x
  have hpos : 0 < sumAt b w x :=
    Finset.sum_pos (fun _ _ => hp _) ⟨x b, mem_univ _⟩
  rw [normalized_weight M hy hw e]
  unfold sumAt
  simp only [p_ignore M hby hb x, ← Finset.sum_mul]
  exact mul_div_cancel_left₀ _ hpos.ne'

private def termProb (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  p M b {a} z * (p M t {y,a,b} z * p M y {b} z)

private def innerRatio (t y a b : ι) :=
  normalize b y (termProb M t y a b)

private theorem eval_shape (r : Fin 4 → ι) (hyb : r 1 ≠ r 3) (x : ∀ j, V j) :
    (F.map r).eval M.joint x =
      avg M (r 2) ∅ (innerRatio M (r 0) (r 1) (r 2) (r 3)) x := by
  simp only [F, Formula.map, image_empty, image_insert, image_singleton,
    Formula.eval_mul, Formula.eval_sum, Formula.eval_div, Formula.eval_prob]
  change (∑ z ∈ off {r 2} x, p M (r 2) ∅ z *
    ((∑ u ∈ off {r 3} z, termProb M (r 0) (r 1) (r 2) (r 3) u) /
     (∑ u ∈ off {r 1,r 3} z, termProb M (r 0) (r 1) (r 2) (r 3) u))) = _
  simp only [sum_single, sum_pair hyb]
  rfl

section Rules

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem obs_ci {v w : ι} {D : Finset ι} (hs : DSep G {v} {w} D)
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D) :
    p M v (insert w D) = p M v D := by
  funext x
  have e := dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (by simpa using hs)
  simpa only [p, M.doJoint_empty, ← Finset.insert_eq] using e

private theorem obs_indep {v w : ι} (hs : DSep G {v} {w} ∅) (hvw : v ≠ w) :
    p M v {w} = p M v ∅ := by
  simpa only [LawfulSingleton.insert_empty_eq] using
    obs_ci M dc hG hs hvw (notMem_empty _) (notMem_empty _)

private theorem exchange {t y : ι} {D : Finset ι}
    (hs : DSep (under G {t}) {t} {y} D) (hty : t ≠ y)
    (ht : t ∉ D) (hy : y ∉ D) (x : ∀ j, V j) :
    p M y (insert t D) x = cond (M.doJoint {t} x) {y} D x := by
  have e := dc.rule2 G hG M ∅ {y} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hty.symm]) (by simp [hy]) (by simp [ht])
    (by simpa using hs.symm)
  simpa only [p, M.doJoint_empty, empty_union, ← Finset.insert_eq] using e

private theorem no_ancestor {t v : ι} (htv : t ≠ v) (hna : t ∉ ancestors G {v})
    (x : ∀ j, V j) :
    cond (M.doJoint {t} x) {v} ∅ x = p M v ∅ x := by
  have e := dc.rule3 G hG M ∅ {v} {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [htv.symm]) (by simp) (by simp)
    (by simpa using cut_sep htv hna)
  simpa only [p, M.doJoint_empty, empty_union] using e

private theorem direct_effect {t y : ι} (hty : t ≠ y)
    (hs : DSep (under G {t}) {t} {y} ∅) (x : ∀ j, V j) :
    p M y {t} x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  exact exchange M dc hG hs hty (notMem_empty _) (notMem_empty _) x

private theorem adjust_effect {t y a : ι} (hty : t ≠ y) (hta : t ≠ a)
    (hya : y ≠ a) (hna : t ∉ ancestors G {a})
    (hs : DSep (under G {t}) {t} {y} {a}) (x : ∀ j, V j) :
    avg M a ∅ (p M y {t,a}) x = M.effect t y x := by
  have hx : ∀ u : V a, M.doJoint {t} (update x a u) = M.doJoint {t} x := by
    intro u
    apply M.doJoint_congr
    simp [update_of_ne hta]
  have ht := cond_total (M.doJoint {t} x) (notMem_empty a) hya x (fun u => by
    rw [← hx u]
    exact M.marg_doJoint_pos _ _ _)
  rw [M.effect_eq_cond hG, ht]
  unfold avg sumAt
  refine Finset.sum_congr rfl fun u _ => ?_
  dsimp only
  rw [← hx u, no_ancestor M dc hG hta hna,
      exchange M dc hG hs hty (by simp [hta]) (by simp [hya])]
  rfl

end Rules

private theorem avg_change {v : ι} {D E : Finset ι} (h : p M v D = p M v E)
    (f : (∀ j, V j) → ℝ) : avg M v D f = avg M v E f := by
  unfold avg
  rw [h]

section Cases

variable {t y a b : ι}
variable (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)

-- Cases 1, 2 and 4 share the factors P(b|a)P(t|a,b).
-- Swap the two conditionals and cancel P(t|a).
include hty htb hya hyb hab in
private theorem ratio_given_ta {D : Finset ι} (hD : y ∉ D)
    (e : ∀ z, termProb M t y a b z =
        p M b {a} z * (p M t {a,b} z * p M y D z)) :
    innerRatio M t y a b = avg M b {t,a} (p M y D) := by
  refine normalized_avg M hyb (by simp [htb.symm, hab.symm])
    (by simp [hty.symm, hya]) hD (ppos M t {a})
    (p_ignore M htb.symm (by simp [hab.symm]))
    (p_ignore M hty.symm (by simp [hya])) ?_
  intro z
  rw [e, ← mul_assoc, Finset.pair_comm a b, p_swap M b t {a}]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- Cases 1 and 2. Independence given B reconstructs P(y|t,a).
include hty htb hya hyb hab in
private theorem ratio_adjust (hs : DSep G {a} {y} {b}) :
    innerRatio M t y a b = p M y {t,a} := by
  have e := obs_ci M dc hG hs.symm hya (by simp [hyb]) (by simp [hab])
  have he : innerRatio M t y a b = avg M b {t,a} (p M y {b,t,a}) := by
    refine ratio_given_ta M hty htb hya hyb hab
      (by simp [hty.symm, hya, hyb]) ?_
    intro z
    unfold termProb
    rw [← e, mul_comm (p M t _ z), p_swap M y t {a,b}, Finset.pair_comm a b,
      Finset.insert_comm t b]
  exact he.trans (p_total M (by simp [htb.symm, hab.symm]) hyb)

-- Case 3. The common factorization has weight P(b|a)P(t|b).
-- The first two alternatives turn it into a conditional times P(t).
-- In the third, the conditional of Y is constant in b.
include hty hta htb hya hyb hab in
private theorem case_three (hs : DSep G {t} {a} {b,y})
    (halt : DSep G {t} {b} ∅ ∨ DSep G {a} {b} ∅ ∨ DSep G {y} {b} {t}) :
    avg M a ∅ (innerRatio M t y a b) = p M y {t} := by
  rw [Finset.pair_comm b y] at hs
  have e := obs_ci M dc hG hs hta (by simp [hty, htb]) (by simp [hya.symm, hab])
  have eqn : ∀ z, termProb M t y a b z =
      p M b {a} z * p M t {b} z * p M y {b,t} z := by
    intro z
    unfold termProb
    rw [Finset.insert_comm y a, e, mul_comm (p M t _ z), p_swap M y t {b},
      Finset.pair_comm t b, mul_assoc]
  have tot : avg M b {t} (p M y {b,t}) = p M y {t} :=
    p_total M (by simp [htb.symm]) hyb
  have fixed : avg M a ∅ (p M y {t}) = p M y {t} :=
    avg_fixed M (notMem_empty _) (p_ignore M hya.symm (by simp [hta.symm]))
  rcases halt with h | h | h
  · have et : p M t {b} = p M t ∅ :=
      obs_indep M dc hG h htb
    have eb : p M b {t} = p M b ∅ :=
      obs_indep M dc hG h.symm htb.symm
    have er : innerRatio M t y a b = avg M b {a} (p M y {b,t}) := by
      refine normalized_avg M hyb (by simp [hab.symm]) (by simp [hya])
        (by simp [hyb, hty.symm]) (ppos M t ∅)
        (p_ignore M htb.symm (notMem_empty _)) (p_ignore M hty.symm (notMem_empty _)) ?_
      intro z
      rw [eqn, et, mul_comm (p M b _ z)]
    rw [er, avg_collapse M hab (p_ignore M (D := {b,t}) hya.symm (by simp [hab, hta.symm])),
        avg_change M eb.symm, tot]
  · have eb : p M b {a} = p M b ∅ :=
      obs_indep M dc hG h.symm hab.symm
    have er : innerRatio M t y a b = avg M b {t} (p M y {b,t}) := by
      refine normalized_avg M hyb (by simp [htb.symm]) (by simp [hty.symm])
        (by simp [hyb, hty.symm]) (ppos M t ∅)
        (p_ignore M htb.symm (notMem_empty _)) (p_ignore M hty.symm (notMem_empty _)) ?_
      intro z
      have swap : p M b ∅ z * p M t {b} z = p M t ∅ z * p M b {t} z :=
        by simpa only [LawfulSingleton.insert_empty_eq] using p_swap M b t ∅ z
      rw [eqn, eb, swap]
    rw [er, tot, fixed]
  · have ey := obs_ci M dc hG h hyb (by simp [hty.symm]) (by simp [htb.symm])
    have er : innerRatio M t y a b = p M y {t} := by
      refine normalized_fixed M (w := fun z => p M b {a} z * p M t {b} z)
        (by simp [hty.symm]) hyb.symm (by simp [htb.symm]) ?_
        (fun z => mul_pos (ppos M _ _ z) (ppos M _ _ z)) ?_
      · intro x u
        dsimp only
        rw [p_ignore M (D := {a}) hyb (by simp [hya]),
          p_ignore M (D := {b}) hty.symm (by simp [hyb])]
      · intro z
        rw [eqn, ey]
    rw [er, fixed]

-- Case 4. Dropping y from the treatment conditional leaves P(y|b)
-- averaged against P(b|t,a).
include hty hta htb hya hyb hab in
private theorem case_four (hs : DSep G {t} {y} {a,b})
    (halt : DSep G {t} {b} {a} ∨ DSep G {y} {b} ∅) :
    avg M a ∅ (innerRatio M t y a b) = p M y ∅ := by
  have et := obs_ci M dc hG hs hty (by simp [hta, htb]) (by simp [hya, hyb])
  have er : innerRatio M t y a b = avg M b {t,a} (p M y {b}) := by
    refine ratio_given_ta M hty htb hya hyb hab (by simp [hyb]) ?_
    intro z
    unfold termProb
    rw [et]
  rw [er]
  rcases halt with h | h
  · have eb := obs_ci M dc hG h.symm htb.symm (by simp [hab.symm]) (by simp [hta])
    rw [avg_change M eb, avg_collapse M hab
      (p_ignore M (D := {b}) hya.symm (by simp [hab]))]
    simpa only [LawfulSingleton.insert_empty_eq] using p_total M (notMem_empty b) hyb
  · have ey := obs_indep M dc hG h hyb
    rw [ey, avg_fixed M (show b ∉ ({t,a} : Finset ι) by simp [htb.symm, hab.symm])
          (p_ignore M hyb.symm (notMem_empty _)),
        avg_fixed M (notMem_empty _) (p_ignore M hya.symm (notMem_empty _))]

end Cases
end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have rules := dc n card
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  rw [eval_shape M r hyb x]
  rcases hc with ⟨h, hna, hs⟩ | ⟨h, hs, hat⟩ | ⟨h, halt, hs⟩ | ⟨h, halt, hna⟩
  · rw [ratio_adjust M hty htb hya hyb hab rules hG h]
    exact adjust_effect M rules hG hty hta hya hna hs x
  · have ey := obs_ci M rules hG hat.symm hya (by simp [hty.symm]) (by simp [hta.symm])
    rw [ratio_adjust M hty htb hya hyb hab rules hG h, Finset.pair_comm (r 0) (r 2), ey,
      avg_fixed M (notMem_empty _)
        (p_ignore M (D := {r 0}) hya.symm (by simp [hta.symm]))]
    exact direct_effect M rules hG hty hs x
  · rw [case_three M hty hta htb hya hyb hab rules hG h halt]
    exact direct_effect M rules hG hty hs x
  · rw [case_four M hty hta htb hya hyb hab rules hG h halt, M.effect_eq_cond hG]
    exact (no_ancestor M rules hG hty hna x).symm

end IdTheory.Discovered.Shape30

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape30.F IdTheory.Discovered.Shape30.C :=
  IdTheory.Discovered.Shape30.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape30.F IdTheory.Discovered.Shape30.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape30.sufficient

#print axioms IdTheory.Discovered.Shape30.sufficient
