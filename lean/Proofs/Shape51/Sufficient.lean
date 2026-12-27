import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape51

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) (sum_{t} P(b | a, t) P(t) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.sum {0} (.mul (.prob 3 {0, 2}) (.mul (.prob 0 ∅) (.prob 1 {0, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({A} ⊥ {B} | {T} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G[bar A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {Y} | {B, T} in G))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [3] [1] [0])))) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [1] [3, 0])))))
section GraphFacts

variable {ι : Type*}

-- The two closures in the definition of separation use extensive maps.
private theorem iter_base (f : Finset ι → Finset ι) (h : ∀ s, s ⊆ f s)
    (s : Finset ι) (n : ℕ) : s ⊆ f^[n] s := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (h _)

private theorem iter_closed [Fintype ι] (f : Finset ι → Finset ι) (h : ∀ s, s ⊆ f s)
    (s : Finset ι) (n : ℕ) (hn : Fintype.card ι ≤ s.card + n) :
    f (f^[n] s) = f^[n] s := by
  induction n generalizing s with
  | zero =>
    exact (eq_of_subset_of_card_le (h s) (by simpa using (card_le_univ (f s)).trans hn)).symm
  | succ n ih =>
    by_cases he : f s = s
    · rw [Function.iterate_fixed he]
      exact he
    have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h s, Ne.symm he⟩)
    rw [Function.iterate_succ_apply]
    exact ih _ (by omega)

private theorem iter_compare (f g : Finset ι → Finset ι)
    (h : ∀ s s', s ⊆ s' → f s ⊆ g s') (s : Finset ι) (n : ℕ) :
    f^[n] s ⊆ g^[n] s := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact h _ _ ih

private theorem iter_inv (f : Finset ι → Finset ι) (P : ι → Prop)
    (step : ∀ s, (∀ i ∈ s, P i) → ∀ i ∈ f s, P i)
    (s : Finset ι) (base : ∀ i ∈ s, P i) (n : ℕ) :
    ∀ i ∈ f^[n] s, P i := by
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact step _ ih

variable [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {t y a : ι} {X Y Z : Finset ι}

private theorem anc_base (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  iter_base (addParents G) (fun _ => subset_union_left) S _

private theorem anc_parent {S : Finset ι} {i j : ι}
    (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  have h : addParents G (ancestors G S) = ancestors G S :=
    iter_closed _ (fun _ => subset_union_left) S _ (by omega)
  rw [← h]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

private theorem anc_ind (G : Graph ι) (S : Finset ι) (P : ι → Prop)
    (base : ∀ i ∈ S, P i) (step : ∀ i, P i → ∀ j ∈ G i, P j) :
    ∀ i ∈ ancestors G S, P i := by
  refine iter_inv (addParents G) P ?_ S base _
  intro s hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact hs j hj
  obtain ⟨_, i, hi, e⟩ := mem_filter.mp hj
  exact step i (hs i hi) j e

-- Edge deletion can only shrink the ancestral set and the moral reachability set.
private theorem dir_sub (h : G.Sub H) (d : DSepDir H X Y Z) : DSepDir G X Y Z := by
  let S := X ∪ Y ∪ Z
  have ha : ancestors G S ⊆ ancestors H S := by
    intro i hi
    exact anc_ind G S (fun j => j ∈ ancestors H S)
      (fun _ hj => anc_base H S hj) (fun k hk _ e => anc_parent hk (h k e)) i hi
  apply Finset.disjoint_of_subset_left _ d
  apply iter_compare
  intro s s' hs j hj
  rcases mem_union.mp hj with hj | hj
  · exact mem_union_left _ (hs hj)
  obtain ⟨_, hz, i, hi, ai, aj, e⟩ := mem_filter.mp hj
  refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hz, i, hs hi, ha ai, ha aj, ?_⟩)
  rcases e with e | e | ⟨c, hc, p, q⟩
  · exact Or.inl (h i e)
  · exact Or.inr (Or.inl (h j e))
  · exact Or.inr (Or.inr ⟨c, ha hc, h c p, h c q⟩)

private theorem sep_sub (h : G.Sub H) (d : DSep H X Y Z) : DSep G X Y Z :=
  ⟨dir_sub h d.1, dir_sub h d.2⟩

-- A predicate preserved along moral edges separates opposite sides.
private theorem dir_cut (P : ι → Prop) (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (he : ∀ i j, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → P i → P j) :
    DSepDir G X Y Z := by
  apply disjoint_left.mpr
  intro j hj hj'
  apply hy j (mem_sdiff.mp hj').1
  refine iter_inv (addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z) P ?_
    (X \ Z) (fun i hi => hx i (mem_sdiff.mp hi).1) _ j hj
  intro s hs k hk
  rcases mem_union.mp hk with hk | hk
  · exact hs k hk
  obtain ⟨_, _, i, hi, e⟩ := mem_filter.mp hk
  exact he i k e (hs i hi)

-- Cutting all incoming edges to t isolates it in the relevant moral graph
-- if it cannot reach y and the conditioning variables are already roots.
private theorem root_sep (h : t ∉ ancestors G {y})
    (hz : ∀ i ∈ Z, G i = ∅) : DSep (bar G {t}) {y} {t} Z := by
  let K := bar G {t}
  let S : Finset ι := {y} ∪ {t} ∪ Z
  have ne : y ≠ t := fun e => h (anc_base G _ (mem_singleton.mpr e.symm))
  have rt : K t = ∅ := by simp [K, bar]
  have hk : ∀ i ∈ ancestors K S, i = t ∨ i ∈ Z ∨ i ∈ ancestors G {y} := by
    apply anc_ind
    · intro i hi
      simp only [S, mem_union, mem_singleton] at hi
      rcases hi with (rfl | rfl) | hi
      · exact Or.inr (Or.inr (anc_base G _ (mem_singleton_self _)))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl hi)
    · intro i hi j e
      by_cases hit : i = t
      · simp [hit, rt] at e
      have ej : j ∈ G i := by simpa [K, bar, hit] using e
      rcases hi with hi | hi | hi
      · exact (hit hi).elim
      · simp [hz i hi] at ej
      · exact Or.inr (Or.inr (anc_parent hi ej))
  have noChild : ∀ i ∈ ancestors K S, t ∉ K i := by
    intro i hi e
    by_cases hit : i = t
    · simp [hit, rt] at e
    have ej : t ∈ G i := by simpa [K, bar, hit] using e
    rcases hk i hi with he | he | he
    · exact hit he
    · simp [hz i he] at ej
    · exact h (anc_parent he ej)
  have iso : ∀ i j, moralAdj K (ancestors K S) i j → (i = t ↔ j = t) := by
    rintro i j ⟨ai, aj, e⟩
    constructor
    · rintro rfl
      rcases e with e | e | ⟨c, hc, p, _⟩
      · simp [rt] at e
      · exact (noChild j aj e).elim
      · exact (noChild c hc p).elim
    · rintro rfl
      rcases e with e | e | ⟨c, hc, _, q⟩
      · exact (noChild i ai e).elim
      · simp [rt] at e
      · exact (noChild c hc q).elim
  constructor
  · exact dir_cut (fun i => i ≠ t) (by simpa using ne) (by simp)
      (fun i j e hne => mt (iso i j e).mpr hne)
  · refine dir_cut (fun i => i = t) (by simp) (by simpa using ne) ?_
    intro i j e
    rw [union_comm ({t} : Finset ι) {y}] at e
    exact (iso i j e).mp

-- Starting at t, all its ancestors are reachable even when t's
-- outgoing edges are deleted.
private theorem no_reverse (d : DSep (under G {t}) {t} {a} ∅) :
    a ∉ ancestors G {t} := by
  let H := under G {t}
  let S : Finset ι := {t} ∪ {a} ∪ ∅
  let A := ancestors H S
  let f := addNeighbours H A ∅
  let R := f^[Fintype.card ι] ({t} \ ∅)
  have hf : ∀ s, s ⊆ f s := fun s => subset_union_left
  have hr : f R = R := iter_closed f hf _ _ (by omega)
  have bt : t ∈ A ∧ t ∈ R :=
    ⟨anc_base H S (by simp [S]), iter_base f hf _ _ (by simp)⟩
  have reach : ∀ i ∈ ancestors G {t}, i ∈ A ∧ i ∈ R := by
    apply anc_ind
    · simpa using bt
    · rintro i ⟨ai, ri⟩ j e
      by_cases h : j = t
      · exact h.symm ▸ bt
      have ej : j ∈ H i := mem_sdiff.mpr ⟨e, by simpa using h⟩
      have aj : j ∈ A := anc_parent ai ej
      refine ⟨aj, ?_⟩
      rw [← hr]
      exact mem_union_right _ (mem_filter.mpr
        ⟨mem_univ _, notMem_empty _, i, ri, ai, aj, Or.inl ej⟩)
  intro ha
  have dis : Disjoint R ({a} \ (∅ : Finset ι)) := d.1
  exact disjoint_left.mp dis (reach a ha).2 (by simp)

end GraphFacts

noncomputable section

variable {ι : Type*} [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)]

-- Sum over one coordinate using the weight and integrand at the updated assignment.
private def mix (i : ι) (p f : (∀ j, V j) → ℝ) (x : ∀ j, V j) : ℝ :=
  ∑ u : V i, p (Function.update x i u) * f (Function.update x i u)

private def Ignores (i : ι) (f : (∀ j, V j) → ℝ) : Prop :=
  ∀ (x : ∀ j, V j) (u : V i), f (Function.update x i u) = f x

private theorem mix_swap {i j : ι} {p q : (∀ k, V k) → ℝ}
    (hij : i ≠ j) (hp : Ignores j p) (hq : Ignores i q) (f : (∀ k, V k) → ℝ) :
    mix i p (mix j q f) = mix j q (mix i p f) := by
  funext x
  simp only [mix, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Function.update_comm hij u v, hq, Function.update_comm hij.symm v u, hp,
    Function.update_comm hij u v, mul_left_comm]

-- Marginalize the first weight into the second when the integrand ignores i.
private theorem mix_contract {i j : ι} {p f : (∀ k, V k) → ℝ}
    (hij : i ≠ j) (hp : Ignores j p) (hf : Ignores i f) (q : (∀ k, V k) → ℝ) :
    mix i p (mix j q f) = mix j (mix i p q) f := by
  funext x
  simp only [mix, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  rw [Function.update_comm hij u v, hf, Function.update_comm hij.symm v u, hp, mul_assoc]

variable [Fintype ι] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} {t y a b : ι}

private theorem ignores_cond (P : (∀ k, V k) → ℝ) {v w : ι} {D : Finset ι}
    (h : v ≠ w) (hw : w ∉ D) : Ignores w (cond P {v} D) := by
  intro x u
  apply cond_congr
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  exact (show i ∉ ({v} : Finset ι) ∪ D by simp [hw, h.symm]) hi

-- Use the same assignment for the intervention and for the conditional.
private def probDo (M : Model G V) (X : Finset ι) (v : ι) (D : Finset ι)
    (z : ∀ i, V i) : ℝ := cond (M.doJoint X z) {v} D z

private theorem prob_obs (M : Model G V) (v : ι) (D : Finset ι) :
    probDo M ∅ v D = cond M.joint {v} D := by
  funext z
  simp only [probDo, M.doJoint_empty]

private theorem mix_total_do (M : Model G V) {v w : ι} {X D : Finset ι}
    (hvw : v ≠ w) (hwX : w ∉ X) (hwD : w ∉ D) :
    mix w (probDo M X w D) (probDo M X v (insert w D)) = probDo M X v D := by
  funext z
  have same : ∀ u, M.doJoint X (Function.update z w u) = M.doJoint X z :=
    fun u => M.doJoint_congr X fun i hi =>
      Function.update_of_ne (by rintro rfl; exact hwX hi) _ _
  simp only [mix, probDo, same]
  exact (cond_total (M.doJoint X z) hwD hvw z fun u => by
    rw [← same u]
    exact M.marg_doJoint_pos _ _ _).symm

private theorem mix_total (M : Model G V) {v w : ι} {D : Finset ι}
    (hvw : v ≠ w) (hwD : w ∉ D) :
    mix w (cond M.joint {w} D) (cond M.joint {v} (insert w D)) =
      cond M.joint {v} D := by
  simpa only [prob_obs] using mix_total_do M hvw (notMem_empty w) hwD

private theorem mix_cancel (M : Model G V) {w : ι} {D : Finset ι}
    {f : (∀ j, V j) → ℝ} (hw : w ∉ D) (hf : Ignores w f) :
    mix w (cond M.joint {w} D) f = f := by
  funext z
  have pos : 0 < marg M.joint D z := by
    rw [← M.doJoint_empty z]
    exact M.marg_doJoint_pos _ _ _
  unfold Ignores at hf
  simp only [mix, hf, ← Finset.sum_mul, sum_cond_one M.joint hw z pos, one_mul]

private theorem sum_one_off (i : ι) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {i} x, f z = ∑ u : V i, f (Function.update x i u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton]
    using sum_off_insert (notMem_empty i) x f

private theorem sum_two_off (hab : a ≠ b) (x : ∀ j, V j) (f : (∀ j, V j) → ℝ) :
    ∑ z ∈ off {a, b} x, f z =
      ∑ u : V a, ∑ v : V b, f (Function.update (Function.update x a u) b v) := by
  have h : ({a,b} : Finset ι) = insert b {a} := by ext; simp [or_comm]
  rw [h, sum_off_insert (show b ∉ ({a} : Finset ι) by simp [hab.symm]), sum_one_off]

-- With the copy of t summed before b, both cases use the same three sums.
private def nested (P : (∀ j, V j) → ℝ) (t y a b : ι) :=
  mix a (cond P {a} {t}) (mix t (cond P {t} ∅)
    (mix b (cond P {b} {a,t}) (cond P {y} {b,t})))

private theorem eval_nested (P : (∀ j, V j) → ℝ) (r : Fin 4 → ι)
    (hr : Function.Injective r) (x : ∀ j, V j) :
    (F.map r).eval P x = nested P (r 0) (r 1) (r 2) (r 3) x := by
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have ha : Ignores (r 3) (cond P {r 2} {r 0}) :=
    ignores_cond P hab (by simp [htb.symm])
  have ht : Ignores (r 3) (cond P {r 0} ∅) := ignores_cond P htb (notMem_empty _)
  have hat : ({r 0, r 2} : Finset ι) = {r 2, r 0} := by ext; simp [or_comm]
  have hbt : ({r 0, r 3} : Finset ι) = {r 3, r 0} := by ext; simp [or_comm]
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob, hat, hbt]
  change (∑ z ∈ off {r 2, r 3} x, cond P {r 2} {r 0} z *
    ∑ u ∈ off {r 0} z, cond P {r 3} {r 2, r 0} u *
      (cond P {r 0} ∅ u * cond P {r 1} {r 3, r 0} u)) = _
  rw [sum_two_off hab]
  simp only [nested, mix, sum_one_off, Finset.mul_sum]
  refine Finset.sum_congr rfl fun va _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun vt _ => Finset.sum_congr rfl fun vb _ => ?_
  rw [ha, Function.update_comm htb.symm vb vt, ht, mul_left_comm
    (cond P {r 3} {r 2, r 0} _) (cond P {r 0} ∅ _)]

section Rules

variable (dc : DoCalculus ι V) (hG : Acyclic G) (M : Model G V)
include dc hG

private theorem obs_remove {v z : ι} {D : Finset ι}
    (hvz : v ≠ z) (hv : v ∉ D) (hz : z ∉ D) (d : DSep G {v} {z} D) :
    cond M.joint {v} (insert z D) = cond M.joint {v} D := by
  funext x
  have e := dc.rule1 G hG M ∅ {v} {z} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hvz)
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr hz)
    (by simpa using d)
  simpa only [M.doJoint_empty, singleton_union] using e

private theorem exchange {v z : ι} {X D : Finset ι}
    (hvz : v ≠ z) (hvX : v ∉ X) (hzX : z ∉ X) (hXD : Disjoint X D)
    (hv : v ∉ D) (hz : z ∉ D) (d : DSep (under (bar G X) {z}) {v} {z} (X ∪ D)) :
    probDo M X v (insert z D) = probDo M (X ∪ {z}) v D := by
  funext x
  have e := dc.rule2 G hG M X {v} {z} D x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hvX) (disjoint_singleton_right.mpr hzX) hXD
    (disjoint_singleton.mpr hvz) (disjoint_singleton_left.mpr hv)
    (disjoint_singleton_left.mpr hz) d
  simpa only [probDo, singleton_union] using e

private theorem obs_exchange {v z : ι} {D : Finset ι}
    (hvz : v ≠ z) (hv : v ∉ D) (hz : z ∉ D)
    (d : DSep (under G {z}) {v} {z} D) :
    cond M.joint {v} (insert z D) = probDo M {z} v D := by
  simpa only [prob_obs, empty_union] using
    exchange dc hG M hvz (notMem_empty _) (notMem_empty _) (by simp) hv hz
      (by simpa using d)

private theorem remove_do {X : Finset ι} (hyt : y ≠ t) (hy : y ∉ X) (ht : t ∉ X)
    (h : t ∉ ancestors (bar G X) {y}) :
    probDo M (X ∪ {t}) y ∅ = probDo M X y ∅ := by
  have hs : DSep (bar (bar G X) {t}) {y} {t} X :=
    root_sep h (fun i hi => by simp [bar, hi])
  funext x
  exact dc.rule3 G hG M X {y} {t} ∅ x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hy) (disjoint_singleton_right.mpr ht) (by simp)
    (disjoint_singleton.mpr hyt) (by simp) (by simp) (by simpa using hs)

private theorem no_effect (hyt : y ≠ t) (h : t ∉ ancestors G {y}) :
    probDo M {t} y ∅ = cond M.joint {y} ∅ := by
  simpa only [prob_obs, empty_union] using
    remove_do dc hG M hyt (notMem_empty _) (notMem_empty _) (by simpa using h)

variable (hyt : y ≠ t) (hat : a ≠ t) (hbt : b ≠ t)
  (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
include hyt hat hbt hya hyb hab

private theorem observational_case (hn : t ∉ ancestors G {y})
    (hd : DSep G {t} {a} ∅ ∨ DSep G {a} {b} {t} ∨ DSep G {b} {y} {t}) :
    nested M.joint t y a b = probDo M {t} y ∅ := by
  have sumT : mix t (cond M.joint {t} ∅) (cond M.joint {y} {t}) =
      cond M.joint {y} ∅ := by
    simpa only [LawfulSingleton.insert_empty_eq] using mix_total M hyt (notMem_empty t)
  have sumB := mix_total M hyb (show b ∉ ({t} : Finset ι) by simp [hbt])
  have sumA := mix_cancel M (show a ∉ ({t} : Finset ι) by simp [hat])
    (ignores_cond M.joint hya (notMem_empty a))
  rw [no_effect dc hG M hyt hn]
  unfold nested
  rcases hd with d | d | d
  · -- T and A are independent, so their weights can be interchanged.
    have hA : cond M.joint {a} {t} = cond M.joint {a} ∅ := by
      simpa only [LawfulSingleton.insert_empty_eq] using
        obs_remove dc hG M hat (notMem_empty a) (notMem_empty t) d.symm
    have sumAB := mix_total M hab.symm (show a ∉ ({t} : Finset ι) by simp [hat])
    rw [hA, mix_swap hat (ignores_cond M.joint hat (notMem_empty t))
      (ignores_cond M.joint hat.symm (notMem_empty a)), ← hA]
    rw [mix_contract hab
      (ignores_cond M.joint hab (show b ∉ ({t} : Finset ι) by simp [hbt]))
      (ignores_cond M.joint hya (show a ∉ ({b,t} : Finset ι) by simp [hab, hat])),
      sumAB, sumB, sumT]
  · -- B's conditional does not depend on A.
    rw [obs_remove dc hG M hab.symm (by simp [hbt]) (by simp [hat]) d.symm,
      sumB, sumT, sumA]
  · -- Y's conditional does not depend on B.
    rw [obs_remove dc hG M hyb (by simp [hyt]) (by simp [hbt]) d.symm,
      mix_cancel M (show b ∉ ({a,t} : Finset ι) by simp [hab.symm, hbt])
        (ignores_cond M.joint hyb (show b ∉ ({t} : Finset ι) by simp [hbt])),
      sumT, sumA]

private theorem mediated_case (hn : t ∉ ancestors (bar G {a}) {y})
    (hta : DSep (under G {t}) {t} {a} ∅)
    (hay : DSep (under G {a}) {a} {y} {t})
    (habty : DSep G {a} {y} {b,t}) :
    nested M.joint t y a b = probDo M {t} y ∅ := by
  -- Inside the sum over t, first sum out b to recover P(y | a,t).
  have outcome : cond M.joint {y} (insert b {a,t}) = cond M.joint {y} {b,t} := by
    rw [Finset.insert_comm]
    exact obs_remove dc hG M hya (by simp [hyb, hyt]) (by simp [hab, hat]) habty.symm
  have sumB := mix_total M hyb (show b ∉ ({a,t} : Finset ι) by simp [hab.symm, hbt])
  have actA := obs_exchange dc hG M hya (by simp [hyt]) (by simp [hat]) hay.symm
  have keepT := no_effect dc hG M hat.symm (no_reverse hta)
  have sumT : mix t (probDo M {a} t ∅) (probDo M {a} y {t}) =
      probDo M {a} y ∅ := by
    simpa only [LawfulSingleton.insert_empty_eq] using
      mix_total_do M hyt (show t ∉ ({a} : Finset ι) by simp [hat.symm]) (notMem_empty t)
  -- Given do(t), exchanging a for do(a) is still allowed after edge deletion.
  have sub : (under (bar G {t}) {a}).Sub (under G {a}) := by
    intro i j hj
    obtain ⟨he, hj⟩ := mem_sdiff.mp hj
    refine mem_sdiff.mpr ⟨?_, hj⟩
    by_cases hi : i ∈ ({t} : Finset ι)
    · simp [bar, hi] at he
    · simpa [bar, hi] using he
  have givenT : probDo M {t} y {a} = probDo M {a} y ∅ := by
    have ex := exchange dc hG M hya (show y ∉ ({t} : Finset ι) by simp [hyt])
      (by simp [hat]) (by simp) (notMem_empty y) (notMem_empty a)
      (by simpa only [union_empty] using sep_sub sub hay.symm)
    rw [LawfulSingleton.insert_empty_eq, union_comm] at ex
    exact ex.trans (remove_do dc hG M hyt (by simp [hya]) (by simp [hat.symm]) hn)
  have actT : cond M.joint {a} {t} = probDo M {t} a ∅ := by
    simpa only [LawfulSingleton.insert_empty_eq] using
      obs_exchange dc hG M hat (notMem_empty a) (notMem_empty t) hta.symm
  unfold nested
  rw [← outcome, sumB, actA, ← keepT, sumT, ← givenT, actT]
  simpa only [LawfulSingleton.insert_empty_eq] using
    mix_total_do M hya (show a ∉ ({t} : Finset ι) by simp [hat]) (notMem_empty a)

end Rules
end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hat : r 2 ≠ r 0 := hr.ne (by decide)
  have hbt : r 3 ≠ r 0 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  rw [eval_nested M.joint r hr, M.effect_eq_cond hG]
  change nested M.joint (r 0) (r 1) (r 2) (r 3) x = probDo M {r 0} (r 1) ∅ x
  rcases hc with ⟨hn, hd⟩ | ⟨hn, hta, hay, habty⟩
  · exact congrFun (observational_case (dc n card) hG M hyt hat hbt hya hyb hab hn hd) x
  · exact congrFun (mediated_case (dc n card) hG M hyt hat hbt hya hyb hab
      hn hta hay habty) x

end IdTheory.Discovered.Shape51

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape51.F IdTheory.Discovered.Shape51.C :=
  IdTheory.Discovered.Shape51.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape51.F IdTheory.Discovered.Shape51.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape51.sufficient

#print axioms IdTheory.Discovered.Shape51.sufficient
