import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape22

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({Y} ⊥ {T} | {} in G[under T]) ∧ ({Y} ⊥ {T} | {A, B} in G) ∧ (({Y} ⊥ {A} | {B, T} in G) ∨ ({Y} ⊥ {B} | {A, T} in G) ∨ ({A} ⊥ {B} | {T} in G))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({Y} ⊥ {B} | {A, T} in G) ∧ (({A} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({B} ⊥ {T} | {} in G) ∧ (({Y} ⊥ {A} | {B} in G) ∨ (({A} ⊥ {T} | {} in G) ∧ ({A} ⊥ {B} | {} in G)))) ∨ (({T} ⊥ {Y} | {} in G[bar T,B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {} in G[bar T; under B]) ∧ ({B} ⊥ {Y} | {T, A} in G[under B]) ∧ ({B} ⊥ {A, T} | {} in G[bar B]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {Y} | {} in G[bar B])))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [1] [0] []) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.or (.dsep ⟨[], []⟩ [1] [2] [3, 0]) (.or (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.dsep ⟨[], []⟩ [2] [3] [0]))))) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.and (.dsep ⟨[], []⟩ [3] [0] []) (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] [])))))) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] []) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[0], [3]⟩ [3] [1] []) (.and (.dsep ⟨[], [3]⟩ [3] [1] [0, 2]) (.and (.dsep ⟨[3], []⟩ [3] [2, 0] []) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[3], []⟩ [2] [1] []))))))))))
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}

private theorem roots_anc {k : ι} (hk : G k = ∅) (S : Finset ι) :
    ancestors G (S ∪ {k}) ⊆ ancestors G S ∪ {k} := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with hj | hj
    · rcases mem_union.mp (ih hj) with hj | hj
      · exact mem_union_left _ (mem_union_left _ hj)
      · exact mem_union_right _ hj
    · obtain ⟨i, hi, hji⟩ := (mem_filter.mp hj).2
      rcases mem_union.mp (ih hi) with hi | hi
      · exact mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_univ _, i, hi, hji⟩))
      · rw [mem_singleton.mp hi, hk] at hji
        exact (notMem_empty j hji).elim

private theorem roots_dir {k : ι} (hk : G k = ∅) {X Y : Finset ι}
    (hs : DSepDir G X Y ∅) : DSepDir G X Y {k} := by
  unfold DSepDir at hs ⊢
  simp only [union_empty, sdiff_empty] at hs
  let A := ancestors G (X ∪ Y)
  let A' := ancestors G (X ∪ Y ∪ {k})
  have ha : A' ⊆ A ∪ {k} := roots_anc hk _
  have sub : ∀ n : ℕ, (addNeighbours G A' {k})^[n] (X \ {k}) ⊆
      ((addNeighbours G A ∅)^[n] X) \ {k} := by
    intro n
    induction n with
    | zero => exact Subset.rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with hj | hj
      · obtain ⟨hj, hjk⟩ := mem_sdiff.mp (ih hj)
        exact mem_sdiff.mpr ⟨mem_union_left _ hj, hjk⟩
      · obtain ⟨hjk, i, hi, hiA, hjA, hadj⟩ := (mem_filter.mp hj).2
        obtain ⟨hi, hik⟩ := mem_sdiff.mp (ih hi)
        refine mem_sdiff.mpr ⟨mem_union_right _ (mem_filter.mpr
          ⟨mem_univ _, notMem_empty _, i, hi, (mem_union.mp (ha hiA)).resolve_right hik,
            (mem_union.mp (ha hjA)).resolve_right hjk, ?_⟩), hjk⟩
        rcases hadj with h | h | ⟨c, hc, hic, hjc⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · rcases mem_union.mp (ha hc) with hc | hc
          · exact Or.inr (Or.inr ⟨c, hc, hic, hjc⟩)
          · rw [mem_singleton.mp hc, hk] at hic
            exact (notMem_empty i hic).elim
  apply Finset.disjoint_of_subset_right sdiff_subset
  refine Finset.disjoint_of_subset_left ?_ hs
  exact fun _ hi => (mem_sdiff.mp (sub (Fintype.card ι) hi)).1

private theorem roots_sep {k : ι} (hk : G k = ∅) {X Y : Finset ι}
    (hs : DSep G X Y ∅) : DSep G X Y {k} :=
  ⟨roots_dir hk hs.1, roots_dir hk hs.2⟩

variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable (M : Model G V)

/-- Conditional probability with interventions and observations both read at z. -/
private noncomputable def P (X : Finset ι) (v : ι) (D : Finset ι)
    (z : ∀ j, V j) : ℝ :=
  cond (M.doJoint X z) {v} D z

/-- Average f over values of w using the weight g. -/
private noncomputable def mix (w : ι) (g f : (∀ j, V j) → ℝ) (z : ∀ j, V j) : ℝ :=
  ∑ u : V w, g (Function.update z w u) * f (Function.update z w u)

variable {v w : ι} {D X : Finset ι}

private theorem do_update (hwX : w ∉ X) (z : ∀ j, V j) (u : V w) :
    M.doJoint X (Function.update z w u) = M.doJoint X z :=
  M.doJoint_congr X fun i hi => Function.update_of_ne (by rintro rfl; exact hwX hi) _ _

private theorem P_update (hwX : w ∉ X) (hwv : w ≠ v) (hwD : w ∉ D)
    (z : ∀ j, V j) (u : V w) :
    P M X v D (Function.update z w u) = P M X v D z := by
  unfold P
  rw [do_update M hwX]
  apply cond_congr
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  exact (show i ∉ ({v} : Finset ι) ∪ D by simp [hwv, hwD]) hi

private theorem mix_skip {Z W : Finset ι} (hwX : w ∉ X) (hwD : w ∉ D)
    (hwZ : w ∉ Z) (hwv : w ≠ v) (hwW : w ∉ W) :
    mix w (P M X w D) (P M Z v W) = P M Z v W := by
  funext z
  unfold mix
  simp only [P_update M hwZ hwv hwW, ← Finset.sum_mul]
  have one := sum_cond_one (M.doJoint X z) hwD z (M.marg_doJoint_pos X D z)
  simp only [P, do_update M hwX, one, one_mul]

private theorem mix_total (hwX : w ∉ X) (hwD : w ∉ D) (hvw : v ≠ w) :
    mix w (P M X w D) (P M X v (insert w D)) = P M X v D := by
  funext z
  simp only [mix, P, do_update M hwX]
  symm
  apply cond_total _ hwD hvw
  intro u
  rw [← do_update M hwX z u]
  exact M.marg_doJoint_pos _ _ _

private theorem mix_swap {a b : ι} (hab : a ≠ b) (ha : a ∉ D) (hb : b ∉ D)
    (f : (∀ j, V j) → ℝ) :
    mix b (P M ∅ b D) (mix a (P M ∅ a D) f) =
      mix a (P M ∅ a D) (mix b (P M ∅ b D) f) := by
  funext z
  simp only [mix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← P_update M (notMem_empty a) hab ha (Function.update z b s) u,
      ← P_update M (notMem_empty b) hab.symm hb (Function.update z a u) s,
      Function.update_comm hab.symm, mul_left_comm]

private noncomputable def expr (t y a b : ι) :=
  mix b (P M ∅ b {t}) (mix a (P M ∅ a {t})
    (mix t (P M ∅ t {a}) (P M ∅ y {t, a, b})))

private theorem eval_expr (r : Fin 4 → ι) (hr : Function.Injective r) (x : ∀ j, V j) :
    (F.map r).eval M.joint x = expr M (r 0) (r 1) (r 2) (r 3) x := by
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have hat : r 2 ≠ r 0 := hr.ne (by decide)
  have single : ∀ (i : ι) (z : ∀ j, V j) (f : (∀ j, V j) → ℝ),
      ∑ w ∈ off {i} z, f w = ∑ u : V i, f (Function.update z i u) := by
    intro i z f
    simpa only [off_empty, sum_singleton, LawfulSingleton.insert_empty_eq] using
      sum_off_insert (notMem_empty i) z f
  simp only [F, Formula.map, image_insert, image_singleton, Formula.eval_sum,
    Formula.eval_mul, Formula.eval_prob]
  change (∑ z ∈ off {r 2, r 3} x, cond M.joint {r 2} {r 0} z *
     (cond M.joint {r 3} {r 0} z * ∑ w ∈ off {r 0} z,
       cond M.joint {r 0} {r 2} w * cond M.joint {r 1} {r 0, r 2, r 3} w)) = _
  rw [sum_off_insert (show r 2 ∉ ({r 3} : Finset ι) by simp [hab]), single]
  simp only [single, expr, mix, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ => ?_
  rw [← P_update M (notMem_empty (r 2)) hab (show r 2 ∉ ({r 0} : Finset ι) by simp [hat])
    (Function.update x (r 3) s) u]
  simp only [P, Model.doJoint_empty]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- Observational instances of the three rules.
private theorem ci (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (h : DSep G {v} {w} D) :
    P M ∅ v (insert w D) = P M ∅ v D := by
  funext z
  exact dc.rule1 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (by simpa using h)

private theorem exchange (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (h : DSep (under G {w}) {v} {w} D) :
    P M ∅ v (insert w D) = P M {w} v D := by
  funext z
  have e := dc.rule2 G hG M ∅ {v} {w} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (by simpa using h)
  rw [empty_union] at e
  exact e

private theorem drop_action {S : Finset ι} (hw : w ∉ S)
    (h : DSep (bar G {w}) S {w} ∅) (z : ∀ j, V j) :
    cond (M.doJoint {w} z) S ∅ z = cond (M.doJoint ∅ z) S ∅ z := by
  have e := dc.rule3 G hG M ∅ S {w} ∅ z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hw]) (by simp) (by simp)
    (by simpa using h)
  rwa [empty_union] at e

private theorem no_effect (hvw : v ≠ w) (h : DSep (bar G {w}) {w} {v} ∅) :
    P M {w} v ∅ = P M ∅ v ∅ := by
  funext z
  exact drop_action M dc hG (by simp [hvw.symm]) h.symm z

variable {t y a b : ι}

/-- The joint law of (A,T) is unchanged by acting on B. Summing T out
also gives the marginal equality needed for the conditional of T given A. -/
private theorem stable (hta : t ≠ a) (htb : t ≠ b) (hab : a ≠ b)
    (h : DSep (bar G {b}) {b} {a,t} ∅) :
    P M {b} a ∅ = P M ∅ a ∅ ∧ P M {b} t {a} = P M ∅ t {a} := by
  have joint (z : ∀ j, V j) :
      marg (M.doJoint {b} z) {t,a} z = marg (M.doJoint ∅ z) {t,a} z := by
    have e := drop_action M dc hG (by simp [htb.symm, hab.symm]) h.symm z
    simp only [cond, union_empty, marg_empty, M.sum_doJoint hG, div_one] at e
    rw [Finset.pair_comm t a]
    exact e
  have ma (z : ∀ j, V j) :
      marg (M.doJoint {b} z) {a} z = marg (M.doJoint ∅ z) {a} z := by
    have ht : t ∉ ({a} : Finset ι) := by simp [hta]
    rw [← sum_marg_insert _ ht, ← sum_marg_insert (M.doJoint ∅ z) ht]
    refine Finset.sum_congr rfl fun u _ => ?_
    simpa only [do_update M (show t ∉ ({b} : Finset ι) by simp [htb]),
      do_update M (notMem_empty t)] using joint (Function.update z t u)
  constructor
  · funext z
    simp only [P, cond, union_empty, marg_empty, M.sum_doJoint hG, ma]
  · funext z
    simp only [P, cond, ← Finset.insert_eq, ma, joint]

private theorem mediation (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (h1 : DSep (bar G {t,b}) {t} {y} ∅)
    (h2 : DSep (under G {t}) {t} {b} ∅)
    (h3 : DSep (under (bar G {t}) {b}) {b} {y} ∅) :
    mix b (P M ∅ b {t}) (P M {b} y ∅) = P M {t} y ∅ := by
  have pb : P M ∅ b {t} = P M {t} b ∅ :=
    by simpa only [LawfulSingleton.insert_empty_eq] using
        exchange M dc hG htb.symm (notMem_empty _) (notMem_empty _) h2.symm
  have py : P M {t} y {b} = P M {b} y ∅ := by
    funext z
    have hs := roots_sep (k := t) (by simp [under, bar]) h3.symm
    have e := dc.rule2 G hG M {t} {y} {b} ∅ z z (fun _ _ => rfl)
      (by simp [hty]) (by simp [htb]) (by simp) (by simp [hyb])
      (by simp) (by simp) (by simpa using hs)
    have hb : bar (bar G {b}) {t} = bar G {t,b} := by
      funext i
      by_cases hi : i = t <;> simp [bar, hi]
    have hs' := roots_sep (k := b) (by simp [bar]) h1.symm
    have d := dc.rule3 G hG M {b} {y} {t} ∅ z z (fun _ _ => rfl)
      (by simp [hyb.symm]) (by simp [htb.symm]) (by simp) (by simp [hty.symm])
      (by simp) (by simp) (by simpa [hb] using hs')
    rw [union_comm] at d
    rw [union_empty] at e
    exact e.trans d
  rw [pb, ← py]
  simpa only [LawfulSingleton.insert_empty_eq] using
    mix_total M (X := {t}) (by simp [htb.symm]) (notMem_empty _) hyb

private theorem ci_empty (hvw : v ≠ w) (h : DSep G {v} {w} ∅) :
    P M ∅ v {w} = P M ∅ v ∅ :=
  by simpa only [LawfulSingleton.insert_empty_eq] using
       ci M dc hG hvw (notMem_empty _) (notMem_empty _) h

omit dc hG in
/-- If the conditional is constant in A under the intervention, or the
weight agrees with the interventional A marginal, averaging recovers Y. -/
private theorem average_a (hya : y ≠ a) (hta : t ≠ a) (haX : a ∉ X)
    (h : P M ∅ a {t} = P M X a ∅ ∨ P M X y {a} = P M X y ∅) :
    mix a (P M ∅ a {t}) (P M X y {a}) = P M X y ∅ := by
  rcases h with h | h
  · rw [h]
    simpa only [LawfulSingleton.insert_empty_eq] using mix_total M haX (notMem_empty _) hya
  · rw [h]
    exact mix_skip M (notMem_empty _) (by simp [hta.symm]) haX hya.symm (notMem_empty _)

omit dc hG in
private theorem total_empty (hw : w ∉ X) (hvw : v ≠ w) :
    mix w (P M X w ∅) (P M X v {w}) = P M X v ∅ := by
  simpa only [LawfulSingleton.insert_empty_eq] using mix_total M hw (notMem_empty _) hvw

private theorem case_one
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h1 : DSep (under G {t}) {y} {t} ∅)
    (h2 : DSep G {y} {t} {a,b})
    (h3 : DSep G {y} {a} {b,t} ∨ DSep G {y} {b} {a,t} ∨ DSep G {a} {b} {t}) :
    expr M t y a b = P M {t} y ∅ := by
  have at' : a ∉ ({t} : Finset ι) := by simp [hta.symm]
  have bt : b ∉ ({t} : Finset ι) := by simp [htb.symm]
  have e := ci M dc hG hty.symm (by simp [hya, hyb]) (by simp [hta, htb]) h2
  have inner : mix t (P M ∅ t {a}) (P M ∅ y {t,a,b}) = P M ∅ y {t,a,b} := by
    rw [e]
    exact mix_skip M (notMem_empty _) (by simp [hta]) (notMem_empty _) hty
      (by simp [hta, htb])
  have target : P M ∅ y {t} = P M {t} y ∅ := by
    simpa only [LawfulSingleton.insert_empty_eq] using
      exchange M dc hG hty.symm (notMem_empty _) (notMem_empty _) h1
  rw [expr, inner, ← target, insert_comm t a, Finset.pair_comm t b]
  rcases h3 with h | h | h
  · rw [ci M dc hG hya (by simp [hyb, hty.symm]) (by simp [hab, hta.symm]) h]
    rw [mix_skip M (notMem_empty a) at' (notMem_empty _) hya.symm (by simp [hab, hta.symm])]
    exact mix_total M (notMem_empty _) bt hyb
  · rw [mix_swap M hab at' bt, insert_comm a b,
      ci M dc hG hyb (by simp [hya, hty.symm]) (by simp [hab.symm, htb.symm]) h]
    rw [mix_skip M (notMem_empty b) bt (notMem_empty _) hyb.symm (by simp [hab.symm, htb.symm])]
    exact mix_total M (notMem_empty _) at' hya
  · rw [← ci M dc hG hab at' bt h,
      mix_total M (notMem_empty a) (show a ∉ ({b,t} : Finset ι) by simp [hab, hta.symm]) hya]
    exact mix_total M (notMem_empty _) bt hyb

private theorem case_two
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h1 : DSep (bar G {t}) {t} {y} ∅)
    (h2 : DSep G {y} {b} {a,t})
    (h3 : DSep G {a} {t} ∅ ∨ DSep G {y} {a} ∅) :
    expr M t y a b = P M {t} y ∅ := by
  have e : P M ∅ y {t,a,b} = P M ∅ y {t,a} := by
    rw [Finset.pair_comm a b, insert_comm t b, Finset.pair_comm t a]
    exact ci M dc hG hyb (by simp [hya, hty.symm]) (by simp [hab.symm, htb.symm]) h2
  rw [expr, e, mix_total M (notMem_empty t)
    (show t ∉ ({a} : Finset ι) by simp [hta]) hty.symm, no_effect M dc hG hty.symm h1]
  have ea : mix a (P M ∅ a {t}) (P M ∅ y {a}) = P M ∅ y ∅ := by
    apply average_a M hya hta (notMem_empty _)
    exact h3.imp (ci_empty M dc hG hta.symm) (ci_empty M dc hG hya)
  rw [ea]
  exact mix_skip M (notMem_empty _) (by simp [htb.symm]) (notMem_empty _) hyb.symm
    (notMem_empty _)

private theorem case_three
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h1 : DSep (bar G {t}) {t} {y} ∅)
    (h2 : DSep G {t} {b} {a})
    (h3 : DSep G {b} {t} ∅)
    (h4 : DSep G {y} {a} {b} ∨ (DSep G {a} {t} ∅ ∧ DSep G {a} {b} ∅)) :
    expr M t y a b = P M {t} y ∅ := by
  have et : P M ∅ t {a,b} = P M ∅ t {a} := by
    rw [Finset.pair_comm a b]
    exact ci M dc hG htb (by simp [hta]) (by simp [hab.symm]) h2
  rw [expr, ← et, mix_total M (notMem_empty t)
    (show t ∉ ({a,b} : Finset ι) by simp [hta, htb]) hty.symm,
    ci_empty M dc hG htb.symm h3, no_effect M dc hG hty.symm h1]
  have ea : mix a (P M ∅ a {t}) (P M ∅ y {a,b}) = P M ∅ y {b} := by
    rcases h4 with h | ⟨ha, hab'⟩
    · rw [ci M dc hG hya (by simp [hyb]) (by simp [hab]) h]
      exact mix_skip M (notMem_empty _) (by simp [hta.symm]) (notMem_empty _)
        hya.symm (by simp [hab])
    · rw [ci_empty M dc hG hta.symm ha, ← ci_empty M dc hG hab hab']
      exact mix_total M (notMem_empty _) (by simp [hab]) hya
  rw [ea]
  exact total_empty M (notMem_empty _) hyb

private theorem case_four
    (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (h1 : DSep (bar G {t,b}) {t} {y} ∅)
    (h2 : DSep (under G {t}) {t} {b} ∅)
    (h3 : DSep (under (bar G {t}) {b}) {b} {y} ∅)
    (h4 : DSep (under G {b}) {b} {y} {t,a})
    (h5 : DSep (bar G {b}) {b} {a,t} ∅)
    (h6 : DSep G {a} {t} ∅ ∨ DSep (bar G {b}) {a} {y} ∅) :
    expr M t y a b = P M {t} y ∅ := by
  obtain ⟨ma, ta⟩ := stable M dc hG hta htb hab h5
  have ey : P M ∅ y {t,a,b} = P M {b} y {t,a} := by
    rw [Finset.pair_comm a b, insert_comm t b]
    exact exchange M dc hG hyb (by simp [hty.symm, hya])
      (by simp [htb.symm, hab.symm]) h4.symm
  have ea : mix a (P M ∅ a {t}) (P M {b} y {a}) = P M {b} y ∅ := by
    apply average_a M hya hta (by simp [hab])
    rcases h6 with h | h
    · exact Or.inl ((ci_empty M dc hG hta.symm h).trans ma.symm)
    · right
      funext z
      have hs := roots_sep (k := b) (by simp [bar]) h.symm
      have e := dc.rule1 G hG M {b} {y} {a} ∅ z z (fun _ _ => rfl)
        (by simp [hyb.symm]) (by simp [hab.symm]) (by simp) (by simp [hya])
        (by simp) (by simp) (by simpa using hs)
      rw [union_empty] at e
      exact e
  rw [expr, ey, ← ta, mix_total M (show t ∉ ({b} : Finset ι) by simp [htb])
    (show t ∉ ({a} : Finset ι) by simp [hta]) hty.symm, ea]
  exact mediation M dc hG hty htb hyb h1 h2 h3

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  rw [eval_expr M r hr x, M.effect_eq_cond hG]
  change expr M (r 0) (r 1) (r 2) (r 3) x = P M {r 0} (r 1) ∅ x
  apply congrFun
  rcases hc with ⟨p,q,s⟩ | ⟨p,q,s⟩ | ⟨p,q,s,u⟩ | ⟨p,q,s,u,v,w⟩
  · exact case_one M (dc n card) hG hty hta htb hya hyb hab p q s
  · exact case_two M (dc n card) hG hty hta htb hya hyb hab p q s
  · exact case_three M (dc n card) hG hty hta htb hya hyb hab p q s u
  · exact case_four M (dc n card) hG hty hta htb hya hyb hab p q s u v w

end IdTheory.Discovered.Shape22

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape22.F IdTheory.Discovered.Shape22.C :=
  IdTheory.Discovered.Shape22.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape22.F IdTheory.Discovered.Shape22.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape22.sufficient

#print axioms IdTheory.Discovered.Shape22.sufficient
