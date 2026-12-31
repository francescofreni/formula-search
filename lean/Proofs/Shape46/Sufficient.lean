import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape46

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) (sum_{t} P(t | b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))
section GraphFacts
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

-- Both of the finite searches in DSep are closed after card ι rounds.
omit [DecidableEq ι] in
private theorem stable (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) :
    f (f^[Fintype.card ι] S) = f^[Fintype.card ι] S := by
  have bound (n : ℕ) : f (f^[n] S) = f^[n] S ∨ n < (f (f^[n] S)).card := by
    induction n with
    | zero =>
      by_cases h : f S = S
      · exact Or.inl h
      · exact Or.inr (lt_of_le_of_lt (Nat.zero_le _) (card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨hf S, Ne.symm h⟩)))
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h | h
      · exact Or.inl (congrArg f h)
      · by_cases e : f (f (f^[n] S)) = f (f^[n] S)
        · exact Or.inl e
        · exact Or.inr (lt_of_le_of_lt (Nat.succ_le_of_lt h) (card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm e⟩)))
  exact (bound _).resolve_right (not_lt_of_ge (card_le_univ _))

omit [Fintype ι] [DecidableEq ι] in
private theorem seed (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact Subset.trans ih (hf _)

private theorem ancInd (G : Graph ι) (S : Finset ι) (P : ι → Prop)
    (init : ∀ i ∈ S, P i) (step : ∀ i, P i → ∀ j ∈ G i, P j) :
    ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨i, hi, hp⟩ := (mem_filter.mp h).2
      exact step i (ih i hi) j hp

private theorem ancSeed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  seed (addParents G) (fun _ => subset_union_left) S _

private theorem ancStep {G : Graph ι} {S : Finset ι} {i j : ι}
    (hi : i ∈ ancestors G S) (hp : j ∈ G i) : j ∈ ancestors G S := by
  have e : addParents G (ancestors G S) = ancestors G S :=
    stable (addParents G) (fun _ => subset_union_left) S
  rw [← e]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hp⟩)

private def reach (G : Graph ι) (A Z S : Finset ι) :=
  (addNeighbours G A Z)^[Fintype.card ι] S

private theorem reachInd (G : Graph ι) (A Z S : Finset ι) (P : ι → Prop)
    (init : ∀ i ∈ S, P i)
    (step : ∀ i, P i → ∀ j, j ∉ Z → moralAdj G A i j → P j) :
    ∀ i ∈ reach G A Z S, P i := by
  unfold reach
  generalize Fintype.card ι = n
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨hz, i, hi, hm⟩ := (mem_filter.mp h).2
      exact step i (ih i hi) j hz hm

private theorem reachSeed (G : Graph ι) (A Z S : Finset ι) :
    S ⊆ reach G A Z S :=
  seed (addNeighbours G A Z) (fun _ => subset_union_left) S _

private theorem reachStep {G : Graph ι} {A Z S : Finset ι} {i j : ι}
    (hi : i ∈ reach G A Z S) (hz : j ∉ Z) (hm : moralAdj G A i j) :
    j ∈ reach G A Z S := by
  have e : addNeighbours G A Z (reach G A Z S) = reach G A Z S :=
    stable (addNeighbours G A Z) (fun _ => subset_union_left) S
  rw [← e]
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hz, i, hi, hm⟩)

-- Every ancestor of a node can be reached from it with no conditioning.
private theorem sep_nonanc {G : Graph ι} {t y : ι}
    (h : DSep G {t} {y} ∅) : t ∉ ancestors G {y} := by
  let S : Finset ι := {y} ∪ {t} ∪ ∅
  let A := ancestors G S
  let R := reach G A ∅ ({y} \ ∅)
  have sub : ∀ i ∈ ancestors G {y}, i ∈ A ∧ i ∈ R := by
    apply ancInd
    · intro i hi
      exact ⟨ancSeed G S (by simp [S, mem_singleton.mp hi]),
        reachSeed G A ∅ _ (mem_sdiff.mpr ⟨hi, notMem_empty _⟩)⟩
    · rintro i ⟨hi, hr⟩ j hp
      have hj := ancStep hi hp
      exact ⟨hj, reachStep hr (notMem_empty _) ⟨hi, hj, Or.inl hp⟩⟩
  intro ht
  have hd : Disjoint R ({t} \ (∅ : Finset ι)) := h.2
  exact disjoint_left.mp hd (sub _ ht).2 (by simp)

private theorem sub_sep_dir {G H : Graph ι} (hs : H.Sub G)
    {X Y Z : Finset ι} (h : DSepDir G X Y Z) : DSepDir H X Y Z := by
  let S := X ∪ Y ∪ Z
  have ha : ancestors H S ⊆ ancestors G S :=
    fun i hi => ancInd H S (fun j => j ∈ ancestors G S)
      (fun _ hj => ancSeed _ _ hj) (fun _ hj _ hp => ancStep hj (hs _ hp)) i hi
  have hr : reach H (ancestors H S) Z (X \ Z) ⊆
      reach G (ancestors G S) Z (X \ Z) := by
    intro i hi
    refine reachInd H _ _ _ (fun j => j ∈ reach G (ancestors G S) Z (X \ Z))
      (fun _ hj => reachSeed _ _ _ _ hj) ?_ i hi
    rintro u hu v hv ⟨h1, h2, hm⟩
    refine reachStep hu hv ⟨ha h1, ha h2, ?_⟩
    rcases hm with hp | hp | ⟨c, hc, hcu, hcv⟩
    · exact Or.inl (hs _ hp)
    · exact Or.inr (Or.inl (hs _ hp))
    · exact Or.inr (Or.inr ⟨c, ha hc, hs _ hcu, hs _ hcv⟩)
  exact Finset.disjoint_of_subset_left hr h

private theorem sub_sep {G H : Graph ι} (hs : H.Sub G)
    {X Y Z : Finset ι} (h : DSep G X Y Z) : DSep H X Y Z :=
  ⟨sub_sep_dir hs h.1, sub_sep_dir hs h.2⟩

-- Cutting edges out of t does not change the ancestors of t.
private theorem no_anc_under {G : Graph ι} {t a : ι}
    (h : DSep (under G {t}) {t} {a} ∅) : a ∉ ancestors G {t} := by
  have hs := ancSeed (under G {t}) {t}
  apply mt _ (sep_nonanc h.symm)
  apply ancInd G {t} (fun i => i ∈ ancestors (under G {t}) {t})
  · exact fun _ hi => hs hi
  · intro i hi j hp
    by_cases hj : j ∈ ({t} : Finset ι)
    · exact hs hj
    · exact ancStep hi (mem_sdiff.mpr ⟨hp, hj⟩)

-- A path into y either survives the cut at a or passes through a.
private theorem no_anc_via {G : Graph ι} {t a y : ι}
    (h : t ∉ ancestors (bar G {a}) {y}) (ha : t ∉ ancestors G {a}) :
    t ∉ ancestors G {y} := by
  have sub : ∀ i ∈ ancestors G {y},
      i ∈ ancestors (bar G {a}) {y} ∨ i ∈ ancestors G {a} := by
    apply ancInd
    · exact fun _ hi => Or.inl (ancSeed _ _ hi)
    · intro i hi j hp
      rcases hi with hi | hi
      · by_cases e : i ∈ ({a} : Finset ι)
        · exact Or.inr (ancStep (ancSeed G _ e) hp)
        · exact Or.inl (ancStep hi (by simpa [bar, e] using hp))
      · exact Or.inr (ancStep hi hp)
  exact fun ht => (sub t ht).elim h ha

-- In the graph for rule 3, t is isolated in the ancestral moral graph.
private theorem sep_cut {G : Graph ι} {X : Finset ι} {t y : ι}
    (hn : t ∉ ancestors (bar G X) {y}) :
    DSep (bar (bar G X) {t}) {y} {t} X := by
  let H := bar G X
  let K := bar H {t}
  let A := ancestors K ({y} ∪ {t} ∪ X)
  have ne : t ≠ y := fun e => hn (ancSeed _ _ (mem_singleton.mpr e))
  have sub : ∀ i ∈ A, i ∈ ancestors H {y} ∨ i = t ∨ i ∈ X := by
    apply ancInd
    · intro i hi
      rcases mem_union.mp hi with hi | hi
      · rcases mem_union.mp hi with hi | hi
        · exact Or.inl (ancSeed H _ hi)
        · exact Or.inr (Or.inl (mem_singleton.mp hi))
      · exact Or.inr (Or.inr hi)
    · intro i hi j hp
      by_cases et : i = t
      · simp [K, bar, et] at hp
      have hpH : j ∈ H i := by simpa [K, bar, et] using hp
      rcases hi with hi | hi | hi
      · exact Or.inl (ancStep hi hpH)
      · exact (et hi).elim
      · simp [H, bar, hi] at hpH
  have out : ∀ c ∈ A, t ∉ K c := by
    intro c hc hp
    by_cases e : c = t
    · simp [K, bar, e] at hp
    have hpH : t ∈ H c := by simpa [K, bar, e] using hp
    rcases sub _ hc with h | h | h
    · exact hn (ancStep h hpH)
    · exact e h
    · simp [H, bar, h] at hpH
  have isolated : ∀ i j, moralAdj K A i j → i ≠ t ∧ j ≠ t := by
    rintro i j ⟨hi, hj, he⟩
    constructor
    · rintro rfl
      rcases he with h | h | ⟨c, hc, h, _⟩
      · simp [K, bar] at h
      · exact out j hj h
      · exact out c hc h
    · rintro rfl
      rcases he with h | h | ⟨c, hc, _, h⟩
      · exact out i hi h
      · simp [K, bar] at h
      · exact out c hc h
  constructor
  · have inv : ∀ i ∈ reach K A X ({y} \ X), i ≠ t := by
      apply reachInd
      · intro i hi
        exact (mem_singleton.mp (mem_sdiff.mp hi).1).symm ▸ ne.symm
      · exact fun i _ j _ hm => (isolated i j hm).2
    exact disjoint_left.mpr fun i hi hj => inv i hi (mem_singleton.mp (mem_sdiff.mp hj).1)
  · unfold DSepDir
    rw [Finset.union_comm ({t} : Finset ι) {y}]
    have inv : ∀ i ∈ reach K A X ({t} \ X), i = t := by
      apply reachInd
      · exact fun _ hi => mem_singleton.mp (mem_sdiff.mp hi).1
      · exact fun i hi j _ hm => ((isolated i j hm).1 hi).elim
    exact disjoint_left.mpr fun i hi hj =>
      ne ((inv i hi).symm.trans (mem_singleton.mp (mem_sdiff.mp hj).1))

end GraphFacts

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
open Function (update)

-- All intervention and observation values come from the same assignment.
private def p (X : Finset ι) (v : ι) (D : Finset ι) (x : ∀ j, V j) : ℝ :=
  IdTheory.cond (M.doJoint X x) {v} D x

private theorem observational (v : ι) (D : Finset ι) (x : ∀ j, V j) :
    IdTheory.cond M.joint {v} D x = p M ∅ v D x := by
  rw [p, M.doJoint_empty]

private theorem ignore_update {w v : ι} {D : Finset ι} (hv : v ≠ w)
    (hd : w ∉ D) (x : ∀ j, V j) (u : V w) :
    p M ∅ v D (update x w u) = p M ∅ v D x := by
  rw [← observational, ← observational]
  apply cond_congr
  intro i hi
  apply Function.update_of_ne
  rintro rfl
  rcases mem_union.mp hi with he | he
  · exact hv (mem_singleton.mp he).symm
  · exact hd he

private theorem total {X D : Finset ι} {v w : ι} (hx : w ∉ X) (hd : w ∉ D)
    (hv : v ≠ w) (x : ∀ j, V j) :
    p M X v D x = ∑ u : V w, p M X w D (update x w u) *
      p M X v (insert w D) (update x w u) := by
  have e (u : V w) : M.doJoint X (update x w u) = M.doJoint X x :=
    M.doJoint_congr X fun i hi => Function.update_of_ne
      (by rintro rfl; exact hx hi) _ _
  simp only [p, e]
  exact cond_total _ hd hv x fun u => by
    rw [← e u]
    exact M.marg_doJoint_pos _ _ _

private theorem normalize {v : ι} {D : Finset ι} (hd : v ∉ D) (x : ∀ j, V j) :
    ∑ u : V v, p M ∅ v D (update x v u) = 1 := by
  simp only [p, M.doJoint_empty]
  exact sum_cond_one _ hd x (by
    rw [← M.doJoint_empty x]
    exact M.marg_doJoint_pos _ _ _)

section Rules
variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

private theorem observe {v t : ι} {D : Finset ι} (hne : v ≠ t)
    (hv : v ∉ D) (ht : t ∉ D) (hs : DSep G {v} {t} D) (x : ∀ j, V j) :
    p M ∅ v (insert t D) x = p M ∅ v D x := by
  have h := dc.rule1 G hG M ∅ {v} {t} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hne])
    (disjoint_singleton_left.mpr hv) (disjoint_singleton_left.mpr ht)
    (by simpa using hs)
  simpa only [p, Finset.singleton_union] using h

private theorem exchange {v t : ι} {X D : Finset ι}
    (hvX : v ∉ X) (htX : t ∉ X) (hXD : Disjoint X D)
    (hne : v ≠ t) (hv : v ∉ D) (ht : t ∉ D)
    (hs : DSep (under (bar G X) {t}) {v} {t} (X ∪ D)) (x : ∀ j, V j) :
    p M X v (insert t D) x = p M (X ∪ {t}) v D x := by
  have h := dc.rule2 G hG M X {v} {t} D x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hvX) (disjoint_singleton_right.mpr htX)
    hXD (by simp [hne]) (disjoint_singleton_left.mpr hv)
    (disjoint_singleton_left.mpr ht) hs
  simpa only [p, Finset.singleton_union] using h

private theorem exchange_obs {v t : ι} {D : Finset ι}
    (hne : v ≠ t) (hv : v ∉ D) (ht : t ∉ D)
    (hs : DSep (under G {t}) {v} {t} D) (x : ∀ j, V j) :
    p M ∅ v (insert t D) x = p M {t} v D x := by
  simpa only [empty_union] using
    exchange M dc hG (X := ∅) (by simp) (by simp) (by simp) hne hv ht
      (by simpa using hs) x

private theorem discard {v t : ι} {X : Finset ι}
    (hvX : v ∉ X) (htX : t ∉ X) (hne : v ≠ t)
    (hn : t ∉ ancestors (bar G X) {v}) (x : ∀ j, V j) :
    p M (X ∪ {t}) v ∅ x = p M X v ∅ x := by
  have h := dc.rule3 G hG M X {v} {t} ∅ x x (fun _ _ => rfl)
    (disjoint_singleton_right.mpr hvX) (disjoint_singleton_right.mpr htX)
    (by simp) (by simp [hne]) (by simp) (by simp)
    (by simpa using sep_cut hn)
  exact h

private theorem discard_only {v t : ι} (hne : v ≠ t)
    (hn : t ∉ ancestors G {v}) (x : ∀ j, V j) :
    p M {t} v ∅ x = p M ∅ v ∅ x := by
  simpa only [empty_union] using
    discard M dc hG (X := ∅) (by simp) (by simp) hne (by simpa using hn) x

end Rules

-- The inner sum, with D = {b} in the original formula and D = ∅
-- after applying one of the two marginalization arguments.
private def average (t y a : ι) (D : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ u : V t, p M ∅ t D (update x t u) * p M ∅ y {t, a} (update x t u)

private def reduced (t y a : ι) (x : ∀ j, V j) : ℝ :=
  ∑ u : V a, p M ∅ a {t} (update x a u) * average M t y a ∅ (update x a u)

private theorem average_update {t y a b : ι}
    (htb : t ≠ b) (hyb : y ≠ b) (hab : a ≠ b) (x : ∀ j, V j) (u : V b) :
    average M t y a ∅ (update x b u) = average M t y a ∅ x := by
  unfold average
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Function.update_comm htb.symm,
    ignore_update M htb (notMem_empty _),
    ignore_update M hyb (by simp [htb.symm, hab.symm])]

private theorem marginalize_b {t y a b : ι}
    (htb : t ≠ b) (hyb : y ≠ b) (hab : a ≠ b)
    (h : ∀ z, average M t y a {b} z = average M t y a ∅ z) (x : ∀ j, V j) :
    (∑ u : V b, p M ∅ a {t, b} (update x b u) *
       (p M ∅ b {t} (update x b u) * average M t y a {b} (update x b u))) =
      p M ∅ a {t} x * average M t y a ∅ x := by
  rw [total M (notMem_empty b) (by simp [htb.symm]) hab x, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : ({t, b} : Finset ι) = {b, t} := by ext; simp [or_comm]
  rw [h, average_update M htb hyb hab, e, ← mul_assoc, mul_comm (p M ∅ a _ _)]

private theorem eval_one (P : (∀ j, V j) → ℝ) (t : ι) (g : Formula ι) (x : ∀ j, V j) :
    (Formula.sum {t} g).eval P x = ∑ u : V t, g.eval P (update x t u) := by
  change (∑ z ∈ off (insert t ∅) x, g.eval P z) = _
  rw [sum_off_insert (notMem_empty t), off_empty, Finset.sum_singleton]

private theorem eval_pair (P : (∀ j, V j) → ℝ) {a b : ι}
    (hab : a ≠ b) (g : Formula ι) (x : ∀ j, V j) :
    (Formula.sum {a, b} g).eval P x =
      ∑ u : V a, ∑ v : V b, g.eval P (update (update x a u) b v) := by
  have e : ({a, b} : Finset ι) = insert b (insert a ∅) := by ext; simp [or_comm]
  rw [e]
  change (∑ z ∈ off (insert b (insert a ∅)) x, g.eval P z) = _
  rw [sum_off_insert (o := b) (by simp [hab.symm]),
    sum_off_insert (notMem_empty a), off_empty, Finset.sum_singleton]

private theorem reduce_formula (r : Fin 4 → ι) (hr : Function.Injective r)
    (h : ∀ z, average M (r 0) (r 1) (r 2) {r 3} z =
      average M (r 0) (r 1) (r 2) ∅ z) (x : ∀ j, V j) :
    (F.map r).eval M.joint x = reduced M (r 0) (r 1) (r 2) x := by
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  simp only [F, Formula.map, image_insert, image_singleton]
  rw [eval_pair _ hab]
  simp only [Formula.eval_mul, Formula.eval_prob, eval_one, observational, reduced]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact marginalize_b M (hr.ne (by decide)) (hr.ne (by decide)) hab h _

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

-- When Y is independent of T given A, the choice of weights in
-- the treatment average has no effect.
private theorem average_constant {t y a : ι} {D : Finset ι}
    (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a) (htD : t ∉ D)
    (hs : DSep G {t} {y} {a}) (x : ∀ j, V j) :
    average M t y a D x = p M ∅ y {a} x := by
  have e (z : ∀ j, V j) : p M ∅ y {t, a} z = p M ∅ y {a} z :=
    observe M dc hG hty.symm (by simp [hya]) (by simp [hta]) hs.symm z
  unfold average
  simp only [e, ignore_update M hty.symm (D := {a}) (by simp [hta])]
  rw [← Finset.sum_mul, normalize M htD, one_mul]

private theorem average_indep {t y a b : ι}
    (htb : t ≠ b) (hs : DSep G {t} {b} ∅) (x : ∀ j, V j) :
    average M t y a {b} x = average M t y a ∅ x := by
  unfold average
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : p M ∅ t {b} (update x t u) = p M ∅ t ∅ (update x t u) :=
    observe M dc hG htb (notMem_empty _) (notMem_empty _) hs _
  rw [e]

-- First branch: the average is P(y | a), and summing over a gives P(y | t).
private theorem screened {t y a : ι}
    (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hs : DSep G {t} {y} {a}) (hu : DSep (under G {t}) {t} {y} ∅)
    (x : ∀ j, V j) : reduced M t y a x = M.effect t y x := by
  have ex : p M ∅ y {t} x = p M {t} y ∅ x :=
    exchange_obs M dc hG hty.symm (notMem_empty _) (notMem_empty _) hu.symm _
  rw [M.effect_eq_cond hG]
  change reduced M t y a x = p M {t} y ∅ x
  rw [← ex, total M (notMem_empty a) (by simp [hta.symm]) hya]
  unfold reduced
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : ({a, t} : Finset ι) = {t, a} := by ext; simp [or_comm]
  rw [average_constant M dc hG hty hta hya (notMem_empty _) hs, e,
    observe M dc hG hty.symm (by simp [hya]) (by simp [hta]) hs.symm]

-- Second branch: independence allows P(t') to be read as P(t' | a).
-- Total probability then applies first over t' and then over a.
private theorem no_effect {t y a : ι}
    (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hn : t ∉ ancestors (bar G {a}) {y}) (hs : DSep G {t} {a} ∅)
    (x : ∀ j, V j) : reduced M t y a x = M.effect t y x := by
  have hty' := no_anc_via hn (sep_nonanc hs)
  have avg (z : ∀ j, V j) : average M t y a ∅ z = p M ∅ y {a} z := by
    rw [total M (notMem_empty t) (by simp [hta]) hty.symm]
    exact (average_indep M dc hG hta hs z (y := y) (a := a)).symm
  have e (z : ∀ j, V j) : p M ∅ a {t} z = p M ∅ a ∅ z :=
    observe M dc hG hta.symm (notMem_empty _) (notMem_empty _) hs.symm _
  rw [M.effect_eq_cond hG]
  change reduced M t y a x = p M {t} y ∅ x
  rw [discard_only M dc hG hty.symm hty',
    total M (notMem_empty a) (notMem_empty _) hya]
  simp only [reduced, e, avg, LawfulSingleton.insert_empty_eq]

-- For the front-door branch, identify the treatment average with the
-- effect of intervening on a.
private theorem mediator_effect {t y a : ι}
    (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hu : DSep (under G {t}) {t} {a} ∅)
    (hs : DSep (under G {a}) {a} {y} {t}) (x : ∀ j, V j) :
    average M t y a ∅ x = p M {a} y ∅ x := by
  rw [total M (show t ∉ ({a} : Finset ι) by simp [hta]) (notMem_empty _) hty.symm]
  unfold average
  refine Finset.sum_congr rfl fun u _ => ?_
  have e : ({t, a} : Finset ι) = {a, t} := by ext; simp [or_comm]
  rw [discard_only M dc hG hta (no_anc_under hu), e,
    exchange_obs M dc hG hya (by simp [hty.symm]) (by simp [hta.symm]) hs.symm]
  rfl

private theorem front_door {t y a : ι}
    (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (hn : t ∉ ancestors (bar G {a}) {y})
    (hu : DSep (under G {t}) {t} {a} ∅)
    (hs : DSep (under G {a}) {a} {y} {t}) (x : ∀ j, V j) :
    reduced M t y a x = M.effect t y x := by
  have sub : (under (bar G {t}) {a}).Sub (under G {a}) := by
    intro i j hj
    obtain ⟨hp, he⟩ := mem_sdiff.mp hj
    refine mem_sdiff.mpr ⟨?_, he⟩
    by_cases e : i ∈ ({t} : Finset ι)
    · simp [bar, e] at hp
    · simpa [bar, e] using hp
  have factorA (z : ∀ j, V j) : p M ∅ a {t} z = p M {t} a ∅ z :=
    exchange_obs M dc hG hta.symm (notMem_empty _) (notMem_empty _) hu.symm _
  have factorY (z : ∀ j, V j) : p M {t} y {a} z = p M {a} y ∅ z := by
    have ex : p M {t} y {a} z = p M ({t} ∪ {a}) y ∅ z :=
      exchange M dc hG (X := {t}) (D := ∅) (by simp [hty.symm])
        (by simp [hta.symm]) (by simp) hya (notMem_empty _) (notMem_empty _)
        (by simpa using sub_sep sub hs.symm) z
    rw [ex, Finset.union_comm]
    exact discard M dc hG (by simp [hya]) (by simp [hta]) hty.symm hn z
  rw [M.effect_eq_cond hG]
  change reduced M t y a x = p M {t} y ∅ x
  rw [total M (show a ∉ ({t} : Finset ι) by simp [hta.symm]) (notMem_empty _) hya]
  simp only [reduced, factorA, LawfulSingleton.insert_empty_eq, factorY,
    mediator_effect M dc hG hty hta hya hu hs]

end

theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hG r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hty : r 0 ≠ r 1 := hr.ne (by decide)
  have hta : r 0 ≠ r 2 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have rules := dc n card
  rcases hc with ⟨hs, hu⟩ | ⟨hb, hn, ha⟩
  · refine (reduce_formula M r hr ?_ x).trans (screened M rules hG hty hta hya hs hu x)
    intro z
    exact (average_constant M rules hG hty hta hya (by simp [htb]) hs z).trans
      (average_constant M rules hG hty hta hya (notMem_empty _) hs z).symm
  · refine (reduce_formula M r hr (average_indep M rules hG htb hb) x).trans ?_
    rcases ha with hs | ⟨hu, hs⟩
    · exact no_effect M rules hG hty hta hya hn hs x
    · exact front_door M rules hG hty hta hya hn hu hs x

end IdTheory.Discovered.Shape46

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape46.F IdTheory.Discovered.Shape46.C :=
  IdTheory.Discovered.Shape46.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape46.F IdTheory.Discovered.Shape46.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape46.sufficient

#print axioms IdTheory.Discovered.Shape46.sufficient
