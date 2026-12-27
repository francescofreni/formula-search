import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape62

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b) (P(t | b, y) P(y | a, b)) / ((sum_{y} P(t | b, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({Y} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({Y} ⊥ {A} | {B} in G) ∧ (T ∈ An(B) in G) ∧ ({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [3])) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.and (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] []))))))
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}

private lemma iterate_preserves {α : Type} (f : α → α) (P : α → Prop)
    (s : α) (hs : P s) (step : ∀ r, P r → P (f r)) (n : ℕ) :
    P (f^[n] s) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

-- An increasing iteration can grow strictly at most once per vertex.
private lemma ancestors_closed (G : Graph ι) (S : Finset ι) :
    addParents G (ancestors G S) = ancestors G S := by
  let f := addParents G
  have growth : ∀ n : ℕ, f (f^[n] S) ≠ f^[n] S → n < (f (f^[n] S)).card := by
    intro n
    induction n with
    | zero =>
      intro h
      exact Nat.lt_of_le_of_lt (Nat.zero_le _)
        (card_lt_card ⟨subset_union_left, fun he => h (Subset.antisymm he subset_union_left)⟩)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro h
      have hp : f (f^[n] S) ≠ f^[n] S := fun he => h (congrArg f he)
      exact Nat.lt_of_le_of_lt (ih hp)
        (card_lt_card ⟨subset_union_left, fun he => h (Subset.antisymm he subset_union_left)⟩)
  by_contra h
  exact (not_lt_of_ge (card_le_univ _)) (growth (Fintype.card ι) h)

-- Cutting the incoming edges leaves T isolated in the ancestral moral graph.
private lemma sep_of_nonancestor {t y : ι} (hty : t ≠ y)
    (h : t ∉ ancestors G {y}) : DSep (bar G {t}) {y} {t} ∅ := by
  let H := bar G {t}
  let A := ancestors H ({y} ∪ {t})
  have hy : y ∈ ancestors G {y} :=
    iterate_preserves (addParents G) (fun S => y ∈ S) {y} (by simp)
      (fun _ hi => mem_union_left _ hi) _
  have hA : ∀ i ∈ A, i = t ∨ i ∈ ancestors G {y} := by
    apply iterate_preserves (addParents H) (fun S => ∀ i ∈ S, i = t ∨ i ∈ ancestors G {y})
    · simp [hy]
    · intro S ih i hi
      rcases mem_union.mp hi with hi | hi
      · exact ih _ hi
      obtain ⟨j, hj, hij⟩ := (mem_filter.mp hi).2
      by_cases hjt : j = t
      · simp [H, bar, hjt] at hij
      have hj' := (ih j hj).resolve_left hjt
      right
      rw [← ancestors_closed G {y}]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, j, hj',
        by simpa [H, bar, hjt] using hij⟩)
  have noChild : ∀ i ∈ A, t ∉ H i := by
    intro i hi hti
    by_cases hit : i = t
    · simp [H, bar, hit] at hti
    apply h
    rw [← ancestors_closed G {y}]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, (hA i hi).resolve_left hit,
      by simpa [H, bar, hit] using hti⟩)
  have noParent : ∀ i, i ∉ H t := by simp [H, bar]
  have edge : ∀ i j, moralAdj H A i j → (i = t ↔ j = t) := by
    rintro i j ⟨hi, hj, hij | hji | ⟨c, hc, hic, hjc⟩⟩
    · exact iff_of_false (fun e => noParent j (e ▸ hij)) (fun e => noChild i hi (e ▸ hij))
    · exact iff_of_false (fun e => noChild j hj (e ▸ hji)) (fun e => noParent i (e ▸ hji))
    · exact iff_of_false (fun e => noChild c hc (e ▸ hic)) (fun e => noChild c hc (e ▸ hjc))
  have reach (u : ι) : ∀ i ∈ (addNeighbours H A ∅)^[Fintype.card ι] {u},
      i = t ↔ u = t := by
    apply iterate_preserves (addNeighbours H A ∅) (fun R => ∀ i ∈ R, i = t ↔ u = t)
    · simp
    · intro R ih j hj
      rcases mem_union.mp hj with hj | hj
      · exact ih _ hj
      obtain ⟨i, hi, hij⟩ := (mem_filter.mp hj).2.2
      exact (edge i j hij).symm.trans (ih i hi)
  constructor
  · unfold DSepDir
    simp only [union_empty, sdiff_empty, disjoint_singleton_right]
    exact fun ht => hty ((reach y t ht).mp rfl).symm
  · unfold DSepDir
    rw [union_comm ({t} : Finset ι) {y}]
    simp only [union_empty, sdiff_empty, disjoint_singleton_right]
    exact fun hy' => hty ((reach t y hy').mpr rfl).symm

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V) {t y a b : ι}

private lemma pos_marg (D : Finset ι) (x : ∀ i, V i) : 0 < marg M.joint D x := by
  rw [← M.doJoint_empty x]
  exact M.marg_doJoint_pos _ _ _

private lemma sum_single (v : ι) (x : ∀ i, V i) (g : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {v} x, g z = ∑ u : V v, g (Function.update x v u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty v) x g

private lemma cond_unchanged {v w : ι} {D : Finset ι} (hvw : v ≠ w) (hwD : w ∉ D)
    (x : ∀ i, V i) (u : V w) :
    cond M.joint {v} D (Function.update x w u) = cond M.joint {v} D x := by
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by
    rintro rfl
    exact (show i ∉ ({v} : Finset ι) ∪ D by simp [hvw.symm, hwD]) hi) _ _

-- A weighted sum over the values of a single variable.
private noncomputable def mix (v : ι) (D : Finset ι) (g : (∀ i, V i) → ℝ)
    (x : ∀ i, V i) : ℝ :=
  ∑ u : V v, cond M.joint {v} D (Function.update x v u) * g (Function.update x v u)

private lemma mix_total {w : ι} {D : Finset ι} (hyw : y ≠ w) (hwD : w ∉ D) :
    mix M w D (cond M.joint {y} (insert w D)) = cond M.joint {y} D := by
  funext x
  exact (cond_total M.joint hwD hyw x fun _ => pos_marg M _ _).symm

private lemma mix_drop {w : ι} {D E : Finset ι}
    (hyw : y ≠ w) (hwD : w ∉ D) (hwE : w ∉ E) :
    mix M w D (cond M.joint {y} E) = cond M.joint {y} E := by
  funext x
  simp only [mix, cond_unchanged M hyw hwE, ← Finset.sum_mul,
    sum_cond_one M.joint hwD x (pos_marg M _ _), one_mul]

private lemma mix_pair (hab : a ≠ b) (g : (∀ i, V i) → ℝ) (x : ∀ i, V i) :
    (∑ z ∈ off {a, b} x, cond M.joint {a} {b} z * (cond M.joint {b} ∅ z * g z)) =
      mix M b ∅ (mix M a {b} g) x := by
  rw [sum_off_insert (show a ∉ ({b} : Finset ι) by simp [hab]), sum_single]
  unfold mix
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [cond_unchanged M hab.symm (notMem_empty a), mul_left_comm]

private noncomputable def weight (t y a b : ι) (z : ∀ i, V i) : ℝ :=
  cond M.joint {t} {y, b} z * cond M.joint {y} {a, b} z

private noncomputable def ratio (t y a b : ι) (z : ∀ i, V i) : ℝ :=
  weight M t y a b z / ∑ u ∈ off {y} z, weight M t y a b u

-- In each case the weight factors into P(t | b) times a conditional law of Y.
private lemma normalize_weight (hty : t ≠ y) (hyb : y ≠ b) {D : Finset ι}
    (hyD : y ∉ D)
    (hw : ∀ z, weight M t y a b z = cond M.joint {t} {b} z * cond M.joint {y} D z) :
    ratio M t y a b = cond M.joint {y} D := by
  funext x
  have hp : 0 < cond M.joint {t} {b} x :=
    div_pos (pos_marg M _ _) (pos_marg M _ _)
  unfold ratio
  rw [sum_single]
  simp only [hw, cond_unchanged M hty (show y ∉ ({b} : Finset ι) by simp [hyb]),
    ← Finset.mul_sum, sum_cond_one M.joint hyD x (pos_marg M _ _), mul_one]
  exact mul_div_cancel_left₀ _ hp.ne'

private lemma bayes_weight
    (h : cond M.joint {y} {a, b} = cond M.joint {y} {b}) (z : ∀ i, V i) :
    weight M t y a b z = cond M.joint {t} {b} z * cond M.joint {y} {t, b} z := by
  unfold weight
  rw [h, mul_comm, cond_mul_cond _ _ _ _ _ (pos_marg M _ _).ne',
    cond_mul_cond _ _ _ _ _ (pos_marg M _ _).ne', Finset.insert_comm]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private lemma observation {v w d : ι} (hvw : v ≠ w) (hvd : v ≠ d) (hwd : w ≠ d)
    (hs : DSep G {v} {w} {d}) :
    cond M.joint {v} {w, d} = cond M.joint {v} {d} := by
  funext x
  have e := dc.rule1 G hG M ∅ {v} {w} {d} x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hvw)
    (disjoint_singleton.mpr hvd) (disjoint_singleton.mpr hwd) (by simpa using hs)
  simpa only [M.doJoint_empty, singleton_union] using e

private lemma exchange {D : Finset ι} (hty : t ≠ y) (htD : t ∉ D) (hyD : y ∉ D)
    (hs : DSep (under G {t}) {t} {y} D) (x : ∀ i, V i) :
    cond M.joint {y} (insert t D) x = cond (M.doJoint {t} x) {y} D x := by
  have e := dc.rule2 G hG M ∅ {y} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hty.symm)
    (disjoint_singleton_left.mpr hyD) (disjoint_singleton_left.mpr htD)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using e

private lemma remove_intervention (hty : t ≠ y) (hn : t ∉ ancestors G {y})
    (x : ∀ i, V i) :
    cond (M.doJoint {t} x) {y} ∅ x = cond M.joint {y} ∅ x := by
  have e := dc.rule3 G hG M ∅ {y} {t} ∅ x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hty.symm)
    (by simp) (by simp) (by simpa using sep_of_nonancestor hty hn)
  simpa only [M.doJoint_empty, empty_union] using e

private lemma adjust (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hn : t ∉ ancestors G {b}) (hs : DSep (under G {t}) {t} {y} {b})
    (x : ∀ i, V i) :
    mix M b ∅ (cond M.joint {y} {t, b}) x = M.effect t y x := by
  have fixed (u : V b) : M.doJoint {t} (Function.update x b u) = M.doJoint {t} x := by
    apply M.doJoint_congr
    intro i hi
    rw [mem_singleton.mp hi, Function.update_of_ne htb]
  have tot := cond_total (M.doJoint {t} x) (notMem_empty b) hyb x fun u => by
    rw [← fixed u]
    exact M.marg_doJoint_pos _ _ _
  rw [M.effect_eq_cond hG, tot]
  unfold mix
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← fixed u, remove_intervention M dc hG htb hn, LawfulSingleton.insert_empty_eq,
    exchange M dc hG hty (by simp [htb]) (by simp [hyb]) hs]

private lemma adjust_marginal (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hi : DSep G {y} {b} {t}) (hs : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ i, V i) :
    mix M b ∅ (cond M.joint {y} {t, b}) x = M.effect t y x := by
  have swap : ({t, b} : Finset ι) = {b, t} := by ext i; simp [or_comm]
  rw [swap, observation M dc hG hyb hty.symm htb.symm hi,
    mix_drop M hyb (notMem_empty b) (by simp [htb.symm]), M.effect_eq_cond hG]
  simpa only [LawfulSingleton.insert_empty_eq] using
    exchange M dc hG hty (notMem_empty t) (notMem_empty y) hs x

end

theorem sufficient : Formula.Sufficient F C := by
  intro dcAll n G hG r hr hc card M x
  have dc := dcAll n card
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, Formula.eval_div]
  refine (mix_pair M hab (ratio M (r 0) (r 1) (r 2) (r 3)) x).trans ?_
  -- Both adjustment cases have the same normalized law, independent of A.
  have reduceA (hs : DSep G {r 1} {r 2} {r 3}) :
      mix M (r 2) {r 3} (ratio M (r 0) (r 1) (r 2) (r 3)) =
        cond M.joint {r 1} {r 0, r 3} := by
    have he := observation M dc hG hya hyb hab hs
    rw [normalize_weight M hty hyb (D := {r 0, r 3}) (by simp [hty.symm, hyb])
      (bayes_weight M he)]
    exact mix_drop M hya (by simp [hab]) (by simp [hta.symm, hab])
  rcases hc with ⟨hn, hs⟩ | ⟨hi, hn, hs⟩ | ⟨hi, _, hb, hs⟩
  · -- Here P(t | y,b) is constant in y, leaving the original law of Y.
    have he := observation M dc hG hty htb hyb hs
    have norm : ratio M (r 0) (r 1) (r 2) (r 3) = cond M.joint {r 1} {r 2, r 3} := by
      apply normalize_weight M hty hyb (by simp [hya, hyb])
      intro z
      rw [weight, he]
    have total := mix_total M hyb (notMem_empty (r 3))
    rw [LawfulSingleton.insert_empty_eq] at total
    rw [norm, mix_total M hya (show r 2 ∉ ({r 3} : Finset (Fin n)) by simp [hab]),
      total, M.effect_eq_cond hG, remove_intervention M dc hG hty hn]
  · rw [reduceA hi]
    exact adjust M dc hG hty htb hyb hn hs x
  · rw [reduceA hi]
    exact adjust_marginal M dc hG hty htb hyb hb hs x

end IdTheory.Discovered.Shape62

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape62.F IdTheory.Discovered.Shape62.C :=
  IdTheory.Discovered.Shape62.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape62.F IdTheory.Discovered.Shape62.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape62.sufficient

#print axioms IdTheory.Discovered.Shape62.sufficient
