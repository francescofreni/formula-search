import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape43

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({Y} ⊥ {A} | {T} in G[under A])) ∧ (({Y} ⊥ {B} | {A, T} in G) ∨ (({A} ⊥ {B} | {T} in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {A, B} in G))))) ∨ (¬(T ∈ An(Y) in G) ∧ ({Y} ⊥ {A} | {B, T} in G) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({T} ⊥ {B} | {} in G)))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], [2]⟩ [1] [2] [0])) (.or (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [0] [2, 3]))))))) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.dsep ⟨[], []⟩ [1] [2] [3, 0]) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [0] [3] []))))))
set_option maxHeartbeats 800000

section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- Each strict expansion adds a vertex, so the two finite closures used
-- in moralization have stabilized after card ι steps.
private theorem stable (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) :
    f (f^[Fintype.card ι] S) ⊆ f^[Fintype.card ι] S := by
  have grow (n : ℕ) : f (f^[n] S) = f^[n] S ∨ n ≤ (f^[n] S).card := by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      by_cases h : f (f^[n] S) = f^[n] S
      · exact .inl (by rw [h, h])
      · have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hf (f^[n] S), Ne.symm h⟩)
        exact .inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left h) lt))
  rcases grow (Fintype.card ι) with h | h
  · exact subset_of_eq h
  · exact subset_of_eq (eq_of_subset_of_card_le (hf _) ((card_le_univ _).trans h)).symm

omit [Fintype ι] [DecidableEq ι] in
private theorem seed (f : Finset ι → Finset ι) (hf : ∀ S, S ⊆ f S)
    (S : Finset ι) (n : ℕ) : S ⊆ f^[n] S := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hf _)

variable {G H : Graph ι} {S X Y Z : Finset ι} {a t y : ι}

private theorem ancSelf (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S :=
  seed (addParents G) (fun _ => subset_union_left) S _

private theorem ancParent {i j : ι} (hi : i ∈ ancestors G S) (hj : j ∈ G i) :
    j ∈ ancestors G S :=
  stable (addParents G) (fun _ => subset_union_left) S
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩))

private theorem ancInd {P : ι → Prop} (base : ∀ i ∈ S, P i)
    (step : ∀ i, P i → ∀ j ∈ G i, P j) : ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card ι = n
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨i, hi, he⟩ := (mem_filter.mp h).2
      exact step i (ih i hi) j he

private def reach (G : Graph ι) (X Y Z : Finset ι) :=
  (addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z)^[Fintype.card ι] (X \ Z)

private theorem reachSelf (G : Graph ι) (X Y Z : Finset ι) : X \ Z ⊆ reach G X Y Z :=
  seed (addNeighbours G _ Z) (fun _ => subset_union_left) _ _

private theorem reachNext {i j : ι} (hi : i ∈ reach G X Y Z) (hj : j ∉ Z)
    (he : moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j) : j ∈ reach G X Y Z :=
  stable (addNeighbours G (ancestors G (X ∪ Y ∪ Z)) Z)
    (fun _ => subset_union_left) (X \ Z)
    (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hj, i, hi, he⟩))

private theorem reachInd {P : ι → Prop} (base : ∀ i ∈ X \ Z, P i)
    (step : ∀ i, P i → ∀ j ∉ Z, moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j → P j) :
    ∀ i ∈ reach G X Y Z, P i := by
  unfold reach
  generalize Fintype.card ι = n
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with h | h
    · exact ih j h
    · obtain ⟨hz, i, hi, he⟩ := (mem_filter.mp h).2
      exact step i (ih i hi) j hz he

private theorem sepSubDir (sub : G.Sub H) (h : DSepDir H X Y Z) : DSepDir G X Y Z := by
  have ha : ancestors G (X ∪ Y ∪ Z) ⊆ ancestors H (X ∪ Y ∪ Z) := by
    apply ancInd (P := fun i => i ∈ ancestors H (X ∪ Y ∪ Z))
    · exact fun _ hi => ancSelf _ _ hi
    · exact fun i hi j hj => ancParent hi (sub i hj)
  have hr : reach G X Y Z ⊆ reach H X Y Z := by
    apply reachInd (P := fun i => i ∈ reach H X Y Z)
    · exact fun _ hi => reachSelf _ _ _ _ hi
    · rintro i hi j hj ⟨hi', hj', e⟩
      refine reachNext hi hj ⟨ha hi', ha hj', ?_⟩
      rcases e with e | e | ⟨c, hc, h1, h2⟩
      · exact Or.inl (sub _ e)
      · exact Or.inr (Or.inl (sub _ e))
      · exact Or.inr (Or.inr ⟨c, ha hc, sub c h1, sub c h2⟩)
  exact Disjoint.mono_left hr h

private theorem sepSub (sub : G.Sub H) (h : DSep H X Y Z) : DSep G X Y Z :=
  ⟨sepSubDir sub h.1, sepSubDir sub h.2⟩

-- With no conditioning, every ancestor can be reached along moral edges.
private theorem sepNoAnc (h : DSep G {y} {t} ∅) : t ∉ ancestors G {y} := by
  have hr : ∀ i ∈ ancestors G {y},
      i ∈ ancestors G ({y} ∪ {t} ∪ ∅) ∧ i ∈ reach G {y} {t} ∅ := by
    apply ancInd
    · intro i hi
      exact ⟨ancSelf _ _ (mem_union_left _ (mem_union_left _ hi)),
        reachSelf _ _ _ _ (mem_sdiff.mpr ⟨hi, notMem_empty _⟩)⟩
    · rintro i ⟨hi, ri⟩ j hj
      have hj' := ancParent hi hj
      exact ⟨hj', reachNext ri (notMem_empty _) ⟨hi, hj', Or.inl hj⟩⟩
  intro ht
  exact disjoint_left.mp h.1 (hr t ht).2 (by simp)

private theorem underNoAnc (h : DSep (under G {t}) {a} {t} ∅) :
    a ∉ ancestors G {t} := by
  have hs : ancestors G {t} ⊆ ancestors (under G {t}) {t} := by
    apply ancInd (P := fun i => i ∈ ancestors (under G {t}) {t})
    · exact fun _ hi => ancSelf _ _ hi
    · intro i hi j hj
      by_cases e : j ∈ ({t} : Finset ι)
      · exact ancSelf _ _ e
      · exact ancParent hi (mem_sdiff.mpr ⟨hj, e⟩)
  exact fun ha => sepNoAnc h.symm (hs ha)

private theorem noAncThrough (hy : t ∉ ancestors (bar G {a}) {y})
    (ha : t ∉ ancestors G {a}) : t ∉ ancestors G {y} := by
  have hs : ∀ i ∈ ancestors G {y}, i ∈ ancestors (bar G {a}) {y} ∨ i ∈ ancestors G {a} := by
    apply ancInd
    · exact fun _ hi => Or.inl (ancSelf _ _ hi)
    · intro i hi j hj
      rcases hi with hi | hi
      · by_cases e : i ∈ ({a} : Finset ι)
        · exact Or.inr (ancParent (ancSelf _ _ e) hj)
        · exact Or.inl (ancParent hi (by simpa only [bar, ite_eq_right e] using hj))
      · exact Or.inr (ancParent hi hj)
  exact fun ht => (hs t ht).elim hy ha


-- Cutting the incoming edges at t isolates t in the ancestral moral
-- graph whenever it was not an ancestor of y in the graph with X fixed.
private theorem noAncSep (h : t ∉ ancestors (bar G X) {y}) :
    DSep (bar (bar G X) {t}) {y} {t} X := by
  let H := bar (bar G X) {t}
  have hy : y ≠ t := by
    intro e
    exact h (ancSelf _ _ (mem_singleton.mpr e.symm))
  have cut (i : ι) (hi : i = t ∨ i ∈ X) : H i = ∅ := by
    rcases hi with rfl | hi
    · simp [H, bar]
    · simp [H, bar, hi]
  have hp : ∀ i ∈ ancestors H ({y} ∪ {t} ∪ X),
      (i = t ∨ i ∈ X) ∨ i ∈ ancestors (bar G X) {y} := by
    apply ancInd
    · intro i hi
      simp only [mem_union, mem_singleton] at hi
      rcases hi with (e | e) | e
      · exact Or.inr (ancSelf _ _ (mem_singleton.mpr e))
      · exact Or.inl (Or.inl e)
      · exact Or.inl (Or.inr e)
    · intro i hi j hj
      by_cases hc : i = t ∨ i ∈ X
      · rw [cut i hc] at hj
        exact (notMem_empty _ hj).elim
      · have he : i ≠ t := fun e => hc (Or.inl e)
        exact Or.inr (ancParent (hi.resolve_left hc) (by simpa [H, bar, he] using hj))
  have noEdge : ∀ i ∈ ancestors H ({y} ∪ {t} ∪ X), t ∉ H i := by
    intro i hi ht
    by_cases hc : i = t ∨ i ∈ X
    · rw [cut i hc] at ht
      exact notMem_empty _ ht
    · have he : i ≠ t := fun e => hc (Or.inl e)
      exact h (ancParent ((hp i hi).resolve_left hc) (by simpa [H, bar, he] using ht))
  have iso (i j : ι) (he : moralAdj H (ancestors H ({y} ∪ {t} ∪ X)) i j) :
      i ≠ t ∧ j ≠ t := by
    obtain ⟨hi, hj, e⟩ := he
    constructor
    · rintro rfl
      rcases e with e | e | ⟨c, hc, h1, _⟩
      · rw [cut _ (Or.inl rfl)] at e
        exact notMem_empty _ e
      · exact noEdge _ hj e
      · exact noEdge _ hc h1
    · rintro rfl
      rcases e with e | e | ⟨c, hc, _, h2⟩
      · exact noEdge _ hi e
      · rw [cut _ (Or.inl rfl)] at e
        exact notMem_empty _ e
      · exact noEdge _ hc h2
  constructor
  · have hn : ∀ i ∈ reach H {y} {t} X, i ≠ t := by
      apply reachInd
      · intro i hi
        exact (mem_singleton.mp (mem_sdiff.mp hi).1).symm ▸ hy
      · exact fun i _ j _ he => (iso i j he).2
    exact disjoint_left.mpr fun i hi hi' => hn i hi (mem_singleton.mp (mem_sdiff.mp hi').1)
  · have hn : ∀ i ∈ reach H {t} {y} X, i = t := by
      apply reachInd
      · exact fun _ hi => mem_singleton.mp (mem_sdiff.mp hi).1
      · intro i hi j _ he
        rw [union_comm ({t} : Finset ι) {y}] at he
        exact ((iso i j he).1 hi).elim
    exact disjoint_left.mpr fun i hi hi' =>
      hy ((mem_singleton.mp (mem_sdiff.mp hi').1).symm.trans (hn i hi))

end GraphFacts


noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)

open Function (update)

-- The intervention, outcome, and conditioning variables all read the
-- current assignment. An empty intervention gives the observed law.
private def p (X : Finset ι) (v : ι) (D : Finset ι) (x : ∀ i, V i) : ℝ :=
  cond (M.doJoint X x) {v} D x

private def avg (w : ι) (q f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ u : V w, q (update x w u) * f (update x w u)

variable {a b t y v w : ι} {X D : Finset ι}

private theorem pObs (v : ι) (D : Finset ι) (x : ∀ i, V i) :
    p M ∅ v D x = cond M.joint {v} D x := by
  rw [p, M.doJoint_empty]

private theorem doUpdate (hw : w ∉ X) (x : ∀ i, V i) (u : V w) :
    M.doJoint X (update x w u) = M.doJoint X x :=
  M.doJoint_congr X fun i hi => Function.update_of_ne (by rintro rfl; exact hw hi) _ _

private theorem pUpdate (hwv : w ≠ v) (hwD : w ∉ D) (x : ∀ i, V i) (u : V w) :
    p M ∅ v D (update x w u) = p M ∅ v D x := by
  rw [pObs, pObs]
  apply cond_congr
  intro i hi
  exact Function.update_of_ne (by rintro rfl; simp [hwv, hwD] at hi) _ _

private theorem total (hwX : w ∉ X) (hwD : w ∉ D) (hvw : v ≠ w) :
    avg w (p M X w D) (p M X v (insert w D)) = p M X v D := by
  funext x
  unfold avg p
  simp only [doUpdate M hwX]
  symm
  apply cond_total _ hwD hvw
  intro u
  rw [← doUpdate M hwX x u]
  exact M.marg_doJoint_pos _ _ _

private theorem unused {S : Finset ι} (hwS : w ∉ S) (hwv : w ≠ v) (hwD : w ∉ D) :
    avg w (p M ∅ w S) (p M ∅ v D) = p M ∅ v D := by
  funext x
  unfold avg
  simp only [pUpdate M hwv hwD, ← Finset.sum_mul]
  have h : 0 < marg M.joint S x := by
    rw [← M.doJoint_empty x]
    exact M.marg_doJoint_pos _ _ _
  simp only [pObs, sum_cond_one M.joint hwS x h, one_mul]

-- Exchange the order of two sums when both products of weights
-- represent the same joint weight at the doubly updated assignment.
omit [Fintype ι] [∀ i, DecidableEq (V i)] in
private theorem exchange (htb : t ≠ b) {q r q' r' : (∀ i, V i) → ℝ}
    (hq : ∀ x u, q (update x b u) = q x)
    (hr : ∀ x u, r' (update x t u) = r' x)
    (he : ∀ x, q x * r x = r' x * q' x) (f : (∀ i, V i) → ℝ) :
    avg t q (avg b r f) = avg b r' (avg t q' f) := by
  funext x
  simp only [avg, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun s _ => ?_
  rw [← hq (update x t s) u, ← hr (update x b u) s,
      Function.update_comm htb, he]

private theorem independentSwap (htb : t ≠ b) (f : (∀ i, V i) → ℝ) :
    avg t (p M ∅ t ∅) (avg b (p M ∅ b ∅) f) =
    avg b (p M ∅ b ∅) (avg t (p M ∅ t ∅) f) :=
  exchange htb (pUpdate M htb.symm (notMem_empty _))
    (pUpdate M htb (notMem_empty _)) (fun _ => mul_comm _ _) f

private theorem chainSwap (htb : t ≠ b) (f : (∀ i, V i) → ℝ) :
    avg t (p M ∅ t ∅) (avg b (p M ∅ b {t}) f) =
    avg b (p M ∅ b ∅) (avg t (p M ∅ t {b}) f) := by
  apply exchange htb (pUpdate M htb.symm (notMem_empty _))
    (pUpdate M htb (notMem_empty _))
  intro x
  have h (i : ι) : marg M.joint (insert i ∅) x ≠ 0 := by
    rw [← M.doJoint_empty x]
    exact (M.marg_doJoint_pos _ _ _).ne'
  simp only [pObs]
  have h₁ := cond_mul_cond M.joint t b ∅ x (h t)
  have h₂ := cond_mul_cond M.joint b t ∅ x (h b)
  rw [Finset.insert_comm b t] at h₁
  simpa only [LawfulSingleton.insert_empty_eq] using h₁.trans h₂.symm

private theorem totalEmpty (hwX : w ∉ X) (hvw : v ≠ w) :
    avg w (p M X w ∅) (p M X v {w}) = p M X v ∅ := by
  simpa only [LawfulSingleton.insert_empty_eq] using total M hwX (notMem_empty w) hvw

variable (dc : DoCalculus ι V) (hg : Acyclic G)
include dc hg

private theorem removeObs (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (h : DSep G {v} {w} D) :
    p M ∅ v (insert w D) = p M ∅ v D := by
  funext x
  simpa only [p, singleton_union] using
    dc.rule1 G hg M ∅ {v} {w} D x x (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
      (by simpa using h)

private theorem removeMarg (hvw : v ≠ w) (h : DSep G {v} {w} ∅) :
    p M ∅ v {w} = p M ∅ v ∅ := by
  simpa only [LawfulSingleton.insert_empty_eq] using
    removeObs M dc hg hvw (notMem_empty _) (notMem_empty _) h

private theorem swapDo (hvX : v ∉ X) (hwX : w ∉ X) (hXD : Disjoint X D)
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (h : DSep (under (bar G X) {w}) {v} {w} (X ∪ D)) :
    p M X v (insert w D) = p M (insert w X) v D := by
  funext x
  have e := dc.rule2 G hg M X {v} {w} D x x (fun _ _ => rfl)
    (by simp [hvX]) (by simp [hwX]) hXD (by simp [hvw]) (by simp [hv]) (by simp [hw]) h
  rw [union_comm X {w}, singleton_union, singleton_union] at e
  exact e

private theorem observe (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (h : DSep (under G {w}) {v} {w} D) :
    p M ∅ v (insert w D) = p M {w} v D := by
  simpa only [LawfulSingleton.insert_empty_eq] using
    swapDo M dc hg (notMem_empty v) (notMem_empty w) (by simp) hvw hv hw (by simpa using h)

private theorem removeDo (hvX : v ∉ X) (hwX : w ∉ X) (hvw : v ≠ w)
    (h : w ∉ ancestors (bar G X) {v}) :
    p M (insert w X) v ∅ = p M X v ∅ := by
  funext x
  have e := dc.rule3 G hg M X {v} {w} ∅ x x (fun _ _ => rfl)
    (by simp [hvX]) (by simp [hwX]) (by simp) (by simp [hvw]) (by simp) (by simp)
    (by simpa using noAncSep h)
  rw [union_comm X {w}, singleton_union] at e
  exact e

private theorem nullDo (hvw : v ≠ w) (h : w ∉ ancestors G {v}) :
    p M {w} v ∅ = p M ∅ v ∅ := by
  simpa only [LawfulSingleton.insert_empty_eq] using
    removeDo M dc hg (notMem_empty v) (notMem_empty w) hvw (by simpa using h)


-- Identify the common expression left after the B average is removed.
private theorem mediator (hyt : y ≠ t) (hya : y ≠ a) (hat : a ≠ t)
    (hn : t ∉ ancestors (bar G {a}) {y})
    (hat' : DSep (under G {t}) {a} {t} ∅)
    (hor : DSep G {a} {t} ∅ ∨ DSep (under G {a}) {y} {a} {t}) :
    avg a (p M ∅ a {t}) (avg t (p M ∅ t ∅) (p M ∅ y {a, t})) = p M {t} y ∅ := by
  rcases hor with hind | hya'
  · -- In this case no directed path from t can go through a.
    have e := removeMarg M dc hg hat hind
    rw [nullDo M dc hg hyt (noAncThrough hn (sepNoAnc hind)), e,
        independentSwap M hat, ← e, total M (notMem_empty a) (by simp [hat]) hya,
        totalEmpty M (notMem_empty t) hyt]
  · have hs : DSep (under (bar G {t}) {a}) {y} {a} {t} := by
      refine sepSub ?_ hya'
      intro i j hj
      refine mem_sdiff.mpr ⟨?_, (mem_sdiff.mp hj).2⟩
      have h := (mem_sdiff.mp hj).1
      by_cases hi : i = t
      · simp [bar, hi] at h
      · simpa [bar, hi] using h
    have ey : p M {t} y {a} = p M {a, t} y ∅ := by
      simpa only [LawfulSingleton.insert_empty_eq] using
        swapDo M dc hg (X := {t}) (by simp [hyt]) (by simp [hat]) (by simp)
          hya (notMem_empty _) (notMem_empty _) (by simpa using hs)
    have ea : p M ∅ a {t} = p M {t} a ∅ := by
      simpa only [LawfulSingleton.insert_empty_eq] using
        observe M dc hg hat (notMem_empty _) (notMem_empty _) hat'
    have et : p M {a, t} y ∅ = p M {a} y ∅ := by
      rw [Finset.pair_comm a t]
      exact removeDo M dc hg (by simp [hya]) (by simp [hat.symm]) hyt hn
    rw [observe M dc hg hya (by simp [hyt]) (by simp [hat]) hya',
        ← nullDo M dc hg hat.symm (underNoAnc hat'),
        totalEmpty M (by simp [hat.symm]) hyt, ← et, ← ey, ea,
        totalEmpty M (by simp [hat]) hya]


-- Here D is either {a} or empty. When b depends on t, the chain
-- rule can still be used if the outcome conditional no longer reads t.
private theorem averageB (hyt : y ≠ t) (hyb : y ≠ b) (htb : t ≠ b)
    (hyD : y ∉ D) (htD : t ∉ D) (hbD : b ∉ D)
    (h : DSep G {y} {b} (insert t D) ∨
      (p M ∅ b (insert t D) = p M ∅ b {t} ∧
        (DSep G {t} {b} ∅ ∨ DSep G {y} {t} (insert b D)))) :
    avg b (p M ∅ b ∅) (avg t (p M ∅ t ∅) (p M ∅ y (insert b (insert t D)))) =
      avg t (p M ∅ t ∅) (p M ∅ y (insert t D)) := by
  have hb : b ∉ insert t D := by simp [htb.symm, hbD]
  have ht : t ∉ insert b D := by simp [htb, htD]
  rcases h with h | ⟨e, h⟩
  · rw [removeObs M dc hg hyb (by simp [hyt, hyD]) hb h, independentSwap M htb.symm,
        unused M (notMem_empty b) hyb.symm hb]
  · rw [← total M (notMem_empty b) hb hyb, e]
    rcases h with h | h
    · rw [removeMarg M dc hg htb.symm h.symm, independentSwap M htb]
    · rw [chainSwap M htb, Finset.insert_comm b t,
          removeObs M dc hg hyt (by simp [hyb, hyD]) ht h,
          unused M (notMem_empty t) hyt.symm ht,
          unused M (by simp [htb]) hyt.symm ht]


private theorem firstCase (hyt : y ≠ t) (hya : y ≠ a) (hyb : y ≠ b)
    (hat : a ≠ t) (htb : t ≠ b) (hab : a ≠ b)
    (hn : t ∉ ancestors (bar G {a}) {y})
    (hat' : DSep (under G {t}) {a} {t} ∅)
    (hor : DSep G {a} {t} ∅ ∨ DSep (under G {a}) {y} {a} {t})
    (hb : DSep G {y} {b} {a, t} ∨
      (DSep G {a} {b} {t} ∧ (DSep G {t} {b} ∅ ∨ DSep G {y} {t} {a, b}))) :
    avg a (p M ∅ a {t}) (avg b (p M ∅ b ∅)
      (avg t (p M ∅ t ∅) (p M ∅ y {a, b, t}))) = p M {t} y ∅ := by
  have e : avg b (p M ∅ b ∅) (avg t (p M ∅ t ∅) (p M ∅ y {b, a, t})) =
      avg t (p M ∅ t ∅) (p M ∅ y {a, t}) := by
    rw [Finset.pair_comm a t]
    apply averageB M dc hg hyt hyb htb (by simp [hya]) (by simp [hat.symm])
      (by simp [hab.symm])
    rw [Finset.pair_comm t a, Finset.pair_comm b a]
    rcases hb with h | ⟨h, h'⟩
    · exact Or.inl h
    · exact Or.inr ⟨removeObs M dc hg hab.symm (by simp [htb.symm]) (by simp [hat]) h.symm, h'⟩
  rw [Finset.insert_comm a b, e, mediator M dc hg hyt hya hat hn hat' hor]

private theorem secondCase (hyt : y ≠ t) (hya : y ≠ a) (hyb : y ≠ b)
    (hat : a ≠ t) (htb : t ≠ b) (hab : a ≠ b)
    (hn : t ∉ ancestors G {y}) (ha : DSep G {y} {a} {b, t})
    (hb : DSep G {y} {b} {t} ∨ DSep G {y} {t} {b} ∨ DSep G {t} {b} ∅) :
    avg a (p M ∅ a {t}) (avg b (p M ∅ b ∅)
      (avg t (p M ∅ t ∅) (p M ∅ y {a, b, t}))) = p M {t} y ∅ := by
  have e : avg b (p M ∅ b ∅) (avg t (p M ∅ t ∅) (p M ∅ y {b, t})) =
      avg t (p M ∅ t ∅) (p M ∅ y {t}) := by
    have h := averageB M dc hg hyt hyb htb (notMem_empty _) (notMem_empty _) (notMem_empty _)
    simp only [LawfulSingleton.insert_empty_eq] at h
    apply h
    exact hb.imp_right fun h' => ⟨trivial, h'.symm⟩
  rw [removeObs M dc hg hya (by simp [hyb, hyt]) (by simp [hab, hat]) ha, e,
    totalEmpty M (notMem_empty t) hyt, unused M (by simp [hat]) hya.symm (notMem_empty _),
    nullDo M dc hg hyt hn]

omit dc hg

-- Convert assignment sums to the nested averages. The update at t
-- occurs only in the innermost two factors.
private theorem sumSingle (w : ι) (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off {w} x, f z = ∑ u : V w, f (update x w u) := by
  simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
    sum_off_insert (notMem_empty w) x f

private theorem evalSums (hab : a ≠ b) (htb : t ≠ b) (y : ι) (x : ∀ i, V i) :
    (∑ z ∈ off {a, b} x, cond M.joint {a} {t} z * (cond M.joint {b} ∅ z *
      ∑ w ∈ off {t} z, cond M.joint {t} ∅ w * cond M.joint {y} {t, a, b} w)) =
      avg a (p M ∅ a {t}) (avg b (p M ∅ b ∅)
        (avg t (p M ∅ t ∅) (p M ∅ y {a, b, t}))) x := by
  have hb : b ∉ ({a} : Finset ι) := by simp [hab.symm]
  rw [Finset.insert_comm t a, Finset.pair_comm t b,
    Finset.pair_comm a b, sum_off_insert hb, sumSingle]
  simp only [sumSingle, avg, ← pObs, pUpdate M hab.symm (show b ∉ ({t} : Finset ι) by
    simp [htb.symm]), Finset.mul_sum]

end


theorem sufficient : Formula.Sufficient F C := by
  intro dc n G hg r hr hc card M x
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq] at hc
  have hyt : r 1 ≠ r 0 := hr.ne (by decide)
  have hya : r 1 ≠ r 2 := hr.ne (by decide)
  have hyb : r 1 ≠ r 3 := hr.ne (by decide)
  have hat : r 2 ≠ r 0 := hr.ne (by decide)
  have htb : r 0 ≠ r 3 := hr.ne (by decide)
  have hab : r 2 ≠ r 3 := hr.ne (by decide)
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
  refine (evalSums M hab htb (r 1) x).trans ?_
  rw [M.effect_eq_cond hg]
  rcases hc with ⟨hn, ha, hor, hb⟩ | ⟨hn, ha, hb⟩
  · exact congrFun (firstCase M (dc n card) hg hyt hya hyb hat htb hab hn ha hor hb) x
  · exact congrFun (secondCase M (dc n card) hg hyt hya hyb hat htb hab hn ha hb) x

end IdTheory.Discovered.Shape43

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape43.F IdTheory.Discovered.Shape43.C :=
  IdTheory.Discovered.Shape43.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape43.F IdTheory.Discovered.Shape43.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape43.sufficient

#print axioms IdTheory.Discovered.Shape43.sufficient
