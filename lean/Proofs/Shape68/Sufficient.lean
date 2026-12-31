import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape68

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b | a) P(t | a, y) P(y | b))) / ((sum_{b, y} P(b | a) P(t | a, y) P(y | b)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2}) (.prob 1 {3})))) (.sum {1, 3} (.mul (.prob 3 {2}) (.mul (.prob 0 {1, 2}) (.prob 1 {3})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A} in G)) ∨ (({A} ⊥ {Y} | {B} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])))) ∨ (({T} ⊥ {A} | {Y} in G) ∧ (({A} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G)) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2])) (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], []⟩ [2] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] [])))) (.and (.dsep ⟨[], []⟩ [0] [2] [1]) (.and (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [1] [3] [])) (.dsep ⟨[], [0]⟩ [0] [1] [])))))
section GraphFacts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

/-- The bounded iteration in the definition of ancestors reaches a fixed point. -/
private theorem parents_fixed (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have grows (U : Finset ι) (h : f U ≠ U) : U.card < (f U).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_union_left, Ne.symm h⟩)
  have bound (k : ℕ) : f (f^[k] S) ≠ f^[k] S → k < (f (f^[k] S)).card := by
    induction k with
    | zero =>
      intro h
      exact lt_of_le_of_lt (Nat.zero_le _) (grows _ h)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have h' : f (f^[k] S) ≠ f^[k] S := fun he => h (congrArg f he)
      exact lt_of_le_of_lt (ih h') (grows _ h)
  by_contra h
  exact (Nat.not_lt_of_le (card_le_univ _)) (bound (Fintype.card ι) h)

/-- If every moral edge preserves membership in {t}, reachability does too. -/
private theorem reach_side (H : Graph ι) (S : Finset ι) (t u : ι)
    (he : ∀ i j, moralAdj H S i j → (i = t ↔ j = t)) (k : ℕ) :
    ∀ v ∈ (addNeighbours H S ∅)^[k] {u}, (u = t ↔ v = t) := by
  induction k with
  | zero =>
    intro v hv
    have : v = u := mem_singleton.mp hv
    rw [this]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro v hv
    rcases mem_union.mp hv with h | h
    · exact ih v h
    obtain ⟨i, hi, hi'⟩ := (mem_filter.mp h).2.2
    exact (ih i hi).trans (he i v hi')

/-- Cutting the incoming edges of a nonancestor isolates it in the
ancestral moral graph for the two endpoints. -/
private theorem sep_bar {t y : ι} (hty : t ≠ y) (hn : t ∉ ancestors G {y}) :
    DSep (bar G {t}) {y} {t} ∅ := by
  let H := bar G {t}
  let S := ancestors H ({y} ∪ {t})
  have hy : y ∈ ancestors G {y} := by
    unfold ancestors
    generalize Fintype.card ι = k
    induction k with
    | zero => exact mem_singleton_self y
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact mem_union_left _ ih
  have parents (i : ι) (hi : i = t ∨ i ∈ ancestors G {y}) (j : ι) (hj : j ∈ H i) :
      j ∈ ancestors G {y} := by
    by_cases e : i = t
    · simp [H, bar, e] at hj
    have hij : j ∈ G i := by simpa [H, bar, e] using hj
    rw [← parents_fixed G {y}]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi.resolve_left e, hij⟩)
  have hs : ∀ i ∈ S, i = t ∨ i ∈ ancestors G {y} := by
    unfold S
    rw [ancestors]
    generalize Fintype.card ι = k
    induction k with
    | zero =>
      intro i hi
      rcases mem_union.mp hi with h | h
      · exact Or.inr (by rwa [mem_singleton.mp h])
      · exact Or.inl (mem_singleton.mp h)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with h | h
      · exact ih _ h
      obtain ⟨j, hj, hji⟩ := (mem_filter.mp h).2
      exact Or.inr (parents j (ih j hj) i hji)
  have out (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ H i) : j ≠ t :=
    fun e => hn (e ▸ parents i (hs i hi) j hj)
  have into (i j : ι) (hj : j ∈ H i) : i ≠ t := by
    intro e
    simp [H, bar, e] at hj
  have he : ∀ i j, moralAdj H S i j → (i = t ↔ j = t) := by
    rintro i j ⟨hi, hj, hij | hji | ⟨c, hc, hci, hcj⟩⟩
    · exact iff_of_false (into i j hij) (out i hi j hij)
    · exact iff_of_false (out j hj i hji) (into j i hji)
    · exact iff_of_false (out c hc i hci) (out c hc j hcj)
  constructor
  · simp only [DSepDir, union_empty, sdiff_empty, disjoint_singleton_right]
    exact fun h => hty.symm ((reach_side H S t y he _ t h).mpr rfl)
  · simp only [DSepDir, union_empty, sdiff_empty, disjoint_singleton_right]
    rw [union_comm ({t} : Finset ι) {y}]
    exact fun h => hty.symm ((reach_side H S t t he _ y h).mp rfl)

end GraphFacts

noncomputable section

open Function (update)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V) {t y a b : ι}

/-- Average a function over a variable with its observational conditional law. -/
private def avg (w : ι) (D : Finset ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ u : V w, cond M.joint {w} D (update x w u) * f (update x w u)

/-- R_a(y) is the mixture of the conditional laws of Y given B. -/
private def mix (a b y : ι) : (∀ i, V i) → ℝ :=
  avg M b {a} (cond M.joint {y} {b})

private def score (t y a b : ι) (x : ∀ i, V i) : ℝ :=
  cond M.joint {t} {y, a} x * mix M a b y x

private def normalize (y : ι) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  f x / ∑ u : V y, f (update x y u)

private theorem pos_marg (D : Finset ι) (x : ∀ i, V i) : 0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private theorem cond_update (v : ι) (D : Finset ι) {w : ι} (hw : w ≠ v) (hd : w ∉ D)
    (x : ∀ i, V i) (u : V w) :
    cond M.joint {v} D (update x w u) = cond M.joint {v} D x := by
  apply cond_congr
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  simp [hw, hd] at hi

private theorem cond_sum (v : ι) (D : Finset ι) (hv : v ∉ D) (x : ∀ i, V i) :
    ∑ u : V v, cond M.joint {v} D (update x v u) = 1 :=
  sum_cond_one _ hv _ (pos_marg M _ _)

private theorem avg_total {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hw : w ∉ D)
    (x : ∀ i, V i) :
    avg M w D (cond M.joint {v} (insert w D)) x = cond M.joint {v} D x :=
  (cond_total M.joint hw hvw x (fun _ => pos_marg M _ _)).symm

private theorem avg_ignore {v w : ι} {D E : Finset ι} (hvw : v ≠ w)
    (hw : w ∉ D) (he : w ∉ E) (x : ∀ i, V i) :
    avg M w D (cond M.joint {v} E) x = cond M.joint {v} E x := by
  unfold avg
  simp only [cond_update M v E hvw.symm he, ← Finset.sum_mul, cond_sum M w D hw, one_mul]

private theorem mix_sum (hya : y ≠ a) (hyb : y ≠ b) (hba : b ≠ a) (x : ∀ i, V i) :
    ∑ u : V y, mix M a b y (update x y u) = 1 := by
  unfold mix avg
  rw [Finset.sum_comm]
  simp only [Function.update_comm hyb,
    cond_update M b {a} hyb (by simp [hya]), ← Finset.mul_sum,
    cond_sum M y {b} (by simp [hyb]), mul_one, cond_sum M b {a} (by simp [hba])]

/-- Multiplication by a strictly positive factor independent of the
outcome disappears upon normalization. -/
private theorem normalize_factor {D : Finset ι} {f g : (∀ i, V i) → ℝ}
    (hty : t ≠ y) (hy : y ∉ D)
    (hf : ∀ z, f z = cond M.joint {t} D z * g z)
    (hg : ∀ z, ∑ u : V y, g (update z y u) = 1) :
    normalize y f = g := by
  funext x
  have hp : 0 < cond M.joint {t} D x := div_pos (pos_marg M _ _) (pos_marg M _ _)
  unfold normalize
  simp only [hf, cond_update M t D hty.symm hy, ← Finset.mul_sum, hg, mul_one]
  exact mul_div_cancel_left₀ _ hp.ne'

/-- The same normalization gives Bayes' rule for any conditioning set D. -/
private theorem normalize_bayes {D : Finset ι} {f : (∀ i, V i) → ℝ}
    (hty : t ≠ y) (hy : y ∉ D)
    (hf : ∀ z, f z = cond M.joint {t} (insert y D) z * cond M.joint {y} D z) :
    normalize y f = cond M.joint {y} (insert t D) := by
  apply normalize_factor M (D := D) hty hy
  · intro z
    rw [hf, mul_comm, cond_mul_cond _ _ _ _ _ (pos_marg M _ _).ne',
      cond_mul_cond _ _ _ _ _ (pos_marg M _ _).ne', Finset.insert_comm]
  · exact cond_sum M y _ (by simp [hty.symm, hy])

/-- Marginalizing the mixture first recovers P(b), then P(y). -/
private theorem avg_mix (hab : a ≠ b) (hya : y ≠ a) (hyb : y ≠ b) (x : ∀ i, V i) :
    avg M a ∅ (mix M a b y) x = cond M.joint {y} ∅ x := by
  refine Eq.trans ?_ (avg_total M hyb (notMem_empty b) x)
  unfold mix avg
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [cond_total M.joint (notMem_empty a) hab.symm (update x b v)
    (fun _ => pos_marg M _ _), Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Function.update_comm hab.symm,
    cond_update M a ∅ hab.symm (notMem_empty b), mul_assoc]
  rw [Function.update_comm hab, cond_update M y {b} hya.symm (by simp [hab])]
  rfl

/- Convert the sums over whole assignments in Formula.eval to sums over values. -/

private theorem off_one (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = ∑ u : V i, f (update x i u) := by
  simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
    sum_off_insert (notMem_empty i) x f

private def summand (t y a b : ι) (z : ∀ j, V j) : ℝ :=
  cond M.joint {b} {a} z * (cond M.joint {t} {y, a} z * cond M.joint {y} {b} z)

private theorem sum_b (hbt : b ≠ t) (hby : b ≠ y) (hba : b ≠ a) (x : ∀ j, V j) :
    ∑ z ∈ off {b} x, summand M t y a b z = score M t y a b x := by
  rw [off_one]
  unfold summand score mix avg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [cond_update M t {y, a} hbt (by simp [hby, hba]), mul_left_comm]

private theorem sum_yb (hbt : b ≠ t) (hby : b ≠ y) (hba : b ≠ a) (x : ∀ j, V j) :
    ∑ z ∈ off {y, b} x, summand M t y a b z =
    ∑ u : V y, score M t y a b (update x y u) := by
  have eq : ({y, b} : Finset ι) = insert b {y} := Finset.insert_comm y b ∅
  rw [eq, sum_off_insert (show b ∉ ({y} : Finset ι) by simp [hby]), off_one]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (off_one b _ _).symm.trans (sum_b M hbt hby hba _)

private theorem eval_shape (r : Fin 4 → ι) (hr : Function.Injective r) (x : ∀ j, V j) :
    (F.map r).eval M.joint x =
      avg M (r 2) ∅ (normalize (r 1) (score M (r 0) (r 1) (r 2) (r 3))) x := by
  have hbt : r 3 ≠ r 0 := hr.ne (by decide)
  have hby : r 3 ≠ r 1 := hr.ne (by decide)
  have hba : r 3 ≠ r 2 := hr.ne (by decide)
  simp only [F, Formula.map, image_empty, image_insert, image_singleton,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, Formula.eval_div]
  change ∑ z ∈ off {r 2} x, cond M.joint {r 2} ∅ z *
    ((∑ w ∈ off {r 3} z, summand M (r 0) (r 1) (r 2) (r 3) w) /
     (∑ w ∈ off {r 1, r 3} z, summand M (r 0) (r 1) (r 2) (r 3) w)) = _
  rw [off_one]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sum_b M hbt hby hba, sum_yb M hbt hby hba]
  rfl

section Rules

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem drop_obs {v w : ι} {D : Finset ι} (hvw : v ≠ w)
    (hv : v ∉ D) (hw : w ∉ D) (hs : DSep G {v} {w} D) :
    cond M.joint {v} (insert w D) = cond M.joint {v} D := by
  funext z
  simpa only [M.doJoint_empty, Finset.singleton_union] using
    dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hvw)
      (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hw) (by simpa using hs)

private theorem exchange {D : Finset ι} (hty : t ≠ y)
    (ht : t ∉ D) (hy : y ∉ D) (hs : DSep (under G {t}) {t} {y} D) (z : ∀ i, V i) :
    cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
  simpa only [M.doJoint_empty, Finset.singleton_union, empty_union] using
    dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hty.symm)
      (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
      (by simpa using hs.symm)

private theorem drop_do (hty : t ≠ y) (hn : t ∉ ancestors G {y}) (z : ∀ i, V i) :
    cond (M.doJoint {t} z) {y} ∅ z = cond M.joint {y} ∅ z := by
  simpa only [M.doJoint_empty, empty_union] using
    dc.rule3 G hG M ∅ {y} {t} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (disjoint_singleton.mpr hty.symm)
      (by simp) (by simp) (by simpa using sep_bar hty hn)

private theorem direct (hty : t ≠ y) (hs : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ i, V i) : cond M.joint {y} {t} x = M.effect t y x := by
  rw [M.effect_eq_cond hG]
  exact exchange M dc hG hty (notMem_empty t) (notMem_empty y) hs x

private theorem adjust (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hn : t ∉ ancestors G {a}) (hs : DSep (under G {t}) {t} {y} {a}) (x : ∀ i, V i) :
    avg M a ∅ (cond M.joint {y} {t, a}) x = M.effect t y x := by
  have hdo (u : V a) : M.doJoint {t} (update x a u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi, Function.update_of_ne hta]
  rw [M.effect_eq_cond hG, cond_total _ (notMem_empty a) hya x (fun u => by
    rw [← hdo u]
    exact M.marg_doJoint_pos _ _ _)]
  unfold avg
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← hdo u, drop_do M dc hG hta hn,
    exchange M dc hG hty (by simp [hta]) (by simp [hya]) hs]
  rfl

private theorem mix_cond (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {a} {y} {b}) :
    mix M a b y = cond M.joint {y} {a} := by
  have he : cond M.joint {y} (insert b {a}) = cond M.joint {y} {b} := by
    rw [show insert b ({a} : Finset ι) = insert a {b} from Finset.insert_comm b a ∅]
    exact drop_obs M dc hG hya (by simp [hyb]) (by simp [hab]) hs.symm
  unfold mix
  rw [← he]
  exact funext (avg_total M hyb (by simp [hab.symm]))

private theorem mix_marg (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {a} {b} ∅ ∨ DSep G {y} {b} ∅) :
    mix M a b y = cond M.joint {y} ∅ := by
  rcases hs with hs | hs
  · have he := drop_obs M dc hG hab.symm (notMem_empty b) (notMem_empty a) hs.symm
    rw [LawfulSingleton.insert_empty_eq] at he
    funext x
    simpa only [mix, avg, he, LawfulSingleton.insert_empty_eq] using
      avg_total M hyb (notMem_empty b) x
  · have he := drop_obs M dc hG hyb (notMem_empty y) (notMem_empty b) hs
    rw [LawfulSingleton.insert_empty_eq] at he
    unfold mix
    rw [he]
    exact funext (avg_ignore M (D := {a}) hyb (by simp [hab.symm]) (notMem_empty b))

/-- In the first branch the normalized score is the mixture itself. -/
private theorem norm_mix (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hyb : y ≠ b) (hab : a ≠ b) (hs : DSep G {t} {y} {a}) :
    normalize y (score M t y a b) = mix M a b y := by
  apply normalize_factor M (D := {a}) hty (by simp [hya])
  · intro z
    unfold score
    rw [drop_obs M dc hG hty (by simp [hta]) (by simp [hya]) hs]
  · exact mix_sum M hya hyb hab.symm

/-- Both adjustment branches recover the conditional law given T and A. -/
private theorem norm_cond (hty : t ≠ y) (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hs : DSep G {a} {y} {b}) :
    normalize y (score M t y a b) = cond M.joint {y} {t, a} := by
  apply normalize_bayes M (D := {a}) hty (by simp [hya])
  intro z
  unfold score
  rw [mix_cond M dc hG hya hyb hab hs]

/-- In the last branch both factors reduce to the ones for Bayes' rule
with no background conditioning. -/
private theorem norm_direct (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hyb : y ≠ b) (hab : a ≠ b) (hs : DSep G {t} {a} {y})
    (hi : DSep G {a} {b} ∅ ∨ DSep G {y} {b} ∅) :
    normalize y (score M t y a b) = cond M.joint {y} {t} := by
  apply normalize_bayes M (D := ∅) hty (notMem_empty y)
  intro z
  unfold score
  rw [show ({y, a} : Finset ι) = insert a {y} from Finset.insert_comm y a ∅,
    drop_obs M dc hG hta (by simp [hty]) (by simp [hya.symm]) hs,
    mix_marg M dc hG hyb hab hi]
  rfl

end Rules

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have rules := dc n card
  rw [eval_shape M r hr]
  rcases hc with ⟨hn, hs⟩ | ⟨hs, h⟩ | ⟨hs, hi, hu⟩
  · rw [norm_mix M rules hG hty hta hya hyb hab hs, avg_mix M hab hya hyb,
      M.effect_eq_cond hG, drop_do M rules hG hty hn]
  · rw [norm_cond M rules hG hty hya hyb hab hs]
    rcases h with ⟨hn, hu⟩ | ⟨ha, hu⟩
    · exact adjust M rules hG hty hta hya hn hu x
    · rw [show ({r 0, r 2} : Finset (Fin n)) = insert (r 2) {r 0} from
        Finset.insert_comm (r 0) (r 2) ∅,
        drop_obs M rules hG hya (by simp [hty.symm]) (by simp [hta.symm]) ha.symm,
        avg_ignore M hya (notMem_empty _) (by simp [hta.symm])]
      exact direct M rules hG hty hu x
  · rw [norm_direct M rules hG hty hta hya hyb hab hs hi,
      avg_ignore M hya (notMem_empty _) (by simp [hta.symm])]
    exact direct M rules hG hty hu x

end IdTheory.Discovered.Shape68

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape68.F IdTheory.Discovered.Shape68.C :=
  IdTheory.Discovered.Shape68.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape68.F IdTheory.Discovered.Shape68.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape68.sufficient

#print axioms IdTheory.Discovered.Shape68.sufficient
