import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape20

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))))))
section GraphFacts

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {A X Y Z S : Finset ι} {i j : ι}

/- The two closures used in moralization stabilize after at most |ι| steps. -/
lemma saturated (f : Finset ι → Finset ι) (hf : ∀ s, s ⊆ f s) (s : Finset ι) :
    f (f^[Fintype.card ι] s) ⊆ f^[Fintype.card ι] s := by
  have bound (k : ℕ) (hne : f (f^[k] s) ≠ f^[k] s) : k < (f (f^[k] s)).card := by
    induction k with
    | zero =>
      exact lt_of_le_of_lt (Nat.zero_le _) (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm hne⟩))
    | succ k ih =>
      rw [Function.iterate_succ_apply'] at hne ⊢
      have prev := ih (fun e => hne (by rw [e, e]))
      exact lt_of_le_of_lt prev (card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm hne⟩))
  by_cases h : f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s
  · exact h.subset
  · exact ((card_le_univ _).not_gt (bound _ h)).elim

lemma seed (G : Graph ι) (S : Finset ι) : S ⊆ ancestors G S := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hi => mem_union_left _ (ih hi)

lemma parentAnc (hi : i ∈ ancestors G S) (hj : j ∈ G i) : j ∈ ancestors G S := by
  apply saturated (addParents G) (fun _ _ h => mem_union_left _ h) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, i, hi, hj⟩)

lemma ancInd {P : ι → Prop} (start : ∀ i ∈ S, P i)
    (step : ∀ i j, P i → j ∈ G i → P j) : ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card ι = k
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with old | new
    · exact ih j old
    · obtain ⟨_, i, hi, hij⟩ := mem_filter.mp new
      exact step i j (ih i hi) hij

lemma ancMono (hg : G.Sub H) (hs : X ⊆ Y) : ancestors G X ⊆ ancestors H Y :=
  fun _ hi => ancInd (G := G) (S := X) (P := fun i => i ∈ ancestors H Y)
    (fun _ h => seed H Y (hs h)) (fun i _ h e => parentAnc h (hg i e)) _ hi

omit [Fintype ι] in
lemma cutSub (G : Graph ι) (X : Finset ι) : (bar G X).Sub G := by
  intro i
  unfold bar
  split <;> simp

def reachSet (G : Graph ι) (A Z S : Finset ι) :=
  (addNeighbours G A Z)^[Fintype.card ι] S

lemma reachStart (G : Graph ι) (A Z S : Finset ι) : S ⊆ reachSet G A Z S := by
  unfold reachSet
  generalize Fintype.card ι = k
  induction k with
  | zero => exact Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fun _ hi => mem_union_left _ (ih hi)

lemma reachStep (hi : i ∈ reachSet G A Z S) (hz : j ∉ Z) (e : moralAdj G A i j) :
    j ∈ reachSet G A Z S := by
  apply saturated (addNeighbours G A Z) (fun _ _ h => mem_union_left _ h) S
  exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hz, i, hi, e⟩)

lemma reachInd {P : ι → Prop} (start : ∀ i ∈ S, P i)
    (step : ∀ i j, P i → j ∉ Z → moralAdj G A i j → P j) :
    ∀ i ∈ reachSet G A Z S, P i := by
  unfold reachSet
  generalize Fintype.card ι = k
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro j hj
    rcases mem_union.mp hj with old | new
    · exact ih j old
    · obtain ⟨_, hz, i, hi, hij⟩ := mem_filter.mp new
      exact step i j (ih i hi) hz hij

lemma dirShrink {U V W : Finset ι} (d : DSepDir G X Y Z) (hg : H.Sub G)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hz : Z ⊆ W) (hw : W ⊆ X ∪ Y ∪ Z) :
    DSepDir H U V W := by
  have ha := ancMono hg (union_subset
    (show U ∪ V ⊆ X ∪ Y ∪ Z from fun k h =>
      mem_union_left _ ((mem_union.mp h).elim
        (fun e => mem_union_left _ (hu e)) (fun e => mem_union_right _ (hv e)))) hw)
  let R := reachSet G (ancestors G (X ∪ Y ∪ Z)) Z (X \ Z)
  apply disjoint_left.mpr
  intro k hk he
  have hr : k ∈ R := by
    refine reachInd (G := H) (A := ancestors H (U ∪ V ∪ W)) (Z := W)
      (S := U \ W) (P := fun l => l ∈ R) ?_ ?_ k hk
    · intro l hl
      obtain ⟨hl, hn⟩ := mem_sdiff.mp hl
      exact reachStart _ _ _ _ (mem_sdiff.mpr ⟨hu hl, fun h => hn (hz h)⟩)
    · rintro l m hl hm ⟨al, am, e⟩
      refine reachStep hl (fun h => hm (hz h)) ⟨ha al, ha am, ?_⟩
      rcases e with e | e | ⟨c, ac, p, q⟩
      · exact .inl (hg _ e)
      · exact .inr (.inl (hg _ e))
      · exact .inr (.inr ⟨c, ha ac, hg _ p, hg _ q⟩)
  obtain ⟨hy, hn⟩ := mem_sdiff.mp he
  exact disjoint_left.mp d hr (mem_sdiff.mpr ⟨hv hy, fun h => hn (hz h)⟩)

lemma sepShrink {U V W : Finset ι} (d : DSep G X Y Z) (hg : H.Sub G)
    (hu : U ⊆ X) (hv : V ⊆ Y) (hz : Z ⊆ W) (hw : W ⊆ X ∪ Y ∪ Z) :
    DSep H U V W :=
  ⟨dirShrink d.1 hg hu hv hz hw,
    dirShrink d.2 hg hv hu hz (by rw [union_comm Y X]; exact hw)⟩

lemma sepDelete (d : DSep G X Y Z) (hg : H.Sub G) : DSep H X Y Z :=
  sepShrink d hg Subset.rfl Subset.rfl Subset.rfl (fun _ h => mem_union_right _ h)


/- A directed path to j avoiding Z would reach i from j in the moral graph.
   Ancestors of Z account for the paths that could meet Z. -/
lemma sepNoAnc (d : DSep G {i} {j} Z) (hj : j ∉ Z) (hz : i ∉ ancestors G Z) :
    i ∉ ancestors G {j} := by
  let A := ancestors G ({j} ∪ {i} ∪ Z)
  let R := reachSet G A Z ({j} \ Z)
  have cover : ∀ k ∈ ancestors G {j}, k ∈ ancestors G Z ∨ (k ∈ A ∧ k ∈ R) := by
    apply ancInd
    · intro k hk
      rw [mem_singleton] at hk
      subst k
      exact Or.inr ⟨seed G _ (by simp), reachStart _ _ _ _ (by simp [hj])⟩
    · intro a b ha hb
      rcases ha with ha | ⟨ha, hr⟩
      · exact Or.inl (parentAnc ha hb)
      by_cases h : b ∈ Z
      · exact Or.inl (seed G _ h)
      have hba := parentAnc ha hb
      exact Or.inr ⟨hba, reachStep hr h ⟨ha, hba, .inl hb⟩⟩
  intro he
  have hr := ((cover i he).resolve_left hz).2
  exact disjoint_left.mp d.2 hr (mem_sdiff.mpr
    ⟨mem_singleton_self _, fun h => hz (seed G Z h)⟩)

lemma underNoAnc (d : DSep (under G {j}) {i} {j} Z) (hj : j ∉ Z)
    (hz : i ∉ ancestors G Z) : i ∉ ancestors G {j} := by
  have sub : (under G {j}).Sub G := fun _ _ h => (mem_sdiff.mp h).1
  have hn := sepNoAnc d hj (fun h => hz (ancMono sub Subset.rfl h))
  intro h
  apply hn
  refine ancInd (G := G) (S := {j}) (P := fun k => k ∈ ancestors (under G {j}) {j})
    (fun _ hk => seed _ _ hk) ?_ i h
  intro a b ha he
  by_cases hb : b ∈ ({j} : Finset ι)
  · exact seed _ _ hb
  · exact parentAnc ha (mem_sdiff.mpr ⟨he, hb⟩)

lemma notAncUnion (hx : i ∉ ancestors G X) (hy : i ∉ ancestors G Y) :
    i ∉ ancestors G (X ∪ Y) := by
  intro h
  have both : ∀ k ∈ ancestors G (X ∪ Y), k ∈ ancestors G X ∨ k ∈ ancestors G Y := by
    apply ancInd
    · exact fun _ hk => (mem_union.mp hk).imp (fun e => seed _ _ e) (fun e => seed _ _ e)
    · exact fun _ _ ha e => ha.imp (fun h => parentAnc h e) (fun h => parentAnc h e)
  exact (both i h).elim hx hy

lemma barredAnc (hi : i ∉ X) : i ∉ ancestors (bar G X) X := by
  intro h
  apply hi
  refine ancInd (G := bar G X) (S := X) (P := fun k => k ∈ X) (fun _ e => e) ?_ i h
  intro a b ha he
  simp [bar, ha] at he

/- In the relevant ancestral set, the newly intervened node has neither
   parents nor children. Thus it has no incident moral edge. -/
lemma isolate (hy : i ∉ ancestors G {j}) (hz : i ∉ ancestors G Z) :
    DSep (bar G {i}) {j} {i} Z := by
  let H := bar G {i}
  let A := ancestors H ({j} ∪ {i} ∪ Z)
  have hn := notAncUnion hy hz
  have hne : j ≠ i := by
    rintro rfl
    exact hy (seed _ _ (mem_singleton_self _))
  have root : H i = ∅ := by simp [H, bar]
  have cover : ∀ k ∈ A, k = i ∨ k ∈ ancestors G ({j} ∪ Z) := by
    apply ancInd
    · intro k hk
      simp only [mem_union, mem_singleton] at hk
      rcases hk with (rfl | rfl) | he
      · exact Or.inr (seed _ _ (by simp))
      · exact Or.inl rfl
      · exact Or.inr (seed _ _ (by simp [he]))
    · rintro a b (rfl | ha) he
      · simp [root] at he
      · exact Or.inr (parentAnc ha (cutSub G {i} _ he))
  have leaf (k : ι) (hk : k ∈ A) : i ∉ H k := by
    intro he
    rcases cover k hk with rfl | ha
    · simp [root] at he
    · exact hn (parentAnc ha (cutSub G {i} _ he))
  constructor
  · apply disjoint_left.mpr
    intro k hk he
    have nk : k ≠ i := by
      refine reachInd (G := H) (A := A) (Z := Z) (S := {j} \ Z)
        (P := fun a => a ≠ i) ?_ ?_ k hk
      · intro l hl
        exact (mem_singleton.mp (mem_sdiff.mp hl).1).symm ▸ hne
      · rintro a b _ _ ⟨ha, _, e⟩ rfl
        rcases e with e | e | ⟨c, hc, _, e⟩
        · exact leaf _ ha e
        · simp [root] at e
        · exact leaf _ hc e
    exact nk (mem_singleton.mp (mem_sdiff.mp he).1)
  · unfold DSepDir
    rw [union_comm ({i} : Finset ι) {j}]
    apply disjoint_left.mpr
    intro k hk he
    have ek : k = i := by
      refine reachInd (G := H) (A := A) (Z := Z) (S := {i} \ Z)
        (P := fun a => a = i) ?_ ?_ k hk
      · exact fun _ hl => mem_singleton.mp (mem_sdiff.mp hl).1
      · rintro a b rfl _ ⟨_, hb, e⟩
        rcases e with e | e | ⟨c, hc, e, _⟩
        · simp [root] at e
        · exact (leaf _ hb e).elim
        · exact (leaf _ hc e).elim
    exact hne ((mem_singleton.mp (mem_sdiff.mp he).1).symm.trans ek)

end GraphFacts

section Probabilities

open Function
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : ι → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable {G : Graph ι} (M : Model G V)
variable {X D : Finset ι} {v w t y a b : ι}

/-- The conditional at x with intervention X set to its values in x. -/
noncomputable def K (X : Finset ι) (v : ι) (D : Finset ι) (x : ∀ j, V j) : ℝ :=
  cond (M.doJoint X x) {v} D x

lemma obs (v : ι) (D : Finset ι) (x : ∀ j, V j) :
    K M ∅ v D x = cond M.joint {v} D x := by
  rw [K, M.doJoint_empty]

lemma unchanged (hx : w ∉ X) (hv : v ≠ w) (hd : w ∉ D)
    (x : ∀ j, V j) (u : V w) :
    K M X v D (update x w u) = K M X v D x := by
  apply Factor.sem_congr M (⟨X, v, D⟩ : Factor ι)
  intro i hi
  apply update_of_ne
  rintro rfl
  simp [Factor.deps, hx, Ne.symm hv, hd] at hi

lemma total (hx : w ∉ X) (hv : v ≠ w) (hd : w ∉ D) (x : ∀ j, V j) :
    K M X v D x = ∑ u : V w, K M X w D (update x w u) *
      K M X v (insert w D) (update x w u) := by
  have eq (u : V w) : M.doJoint X (update x w u) = M.doJoint X x :=
    M.doJoint_congr X fun i hi => update_of_ne (by rintro rfl; exact hx hi) _ _
  simp only [K, eq]
  exact cond_total _ hd hv x fun u => by rw [← eq u]; exact M.marg_doJoint_pos _ _ _

lemma average (hd : w ∉ D) (x : ∀ j, V j) (f : V w → ℝ) (c : ℝ)
    (h : ∀ u, f u = c) :
    ∑ u : V w, K M ∅ w D (update x w u) * f u = c := by
  have one : ∑ u : V w, K M ∅ w D (update x w u) = 1 := by
    simp only [obs]
    apply sum_cond_one _ hd
    rw [← M.doJoint_empty x]
    exact M.marg_doJoint_pos _ _ _
  simp only [h, ← sum_mul, one, one_mul]

variable (dc : DoCalculus ι V) (hG : Acyclic G)
include dc hG

lemma independent (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (d : DSep G {v} {w} D) (x : ∀ j, V j) :
    K M ∅ v (insert w D) x = K M ∅ v D x := by
  exact dc.rule1 G hG M ∅ {v} {w} D x x (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (by simpa using d)

lemma exchange (hx : Disjoint X D) (hvx : v ∉ X) (hwx : w ∉ X)
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (d : DSep (under G {w}) {v} {w} (X ∪ D)) (x : ∀ j, V j) :
    K M X v (insert w D) x = K M (insert w X) v D x := by
  have sub : (under (bar G X) {w}).Sub (under G {w}) := by
    intro i j hj
    have hj' := mem_sdiff.mp hj
    exact mem_sdiff.mpr ⟨cutSub G X _ hj'.1, hj'.2⟩
  have e := dc.rule2 G hG M X {v} {w} D x x (fun _ _ => rfl)
    (by simp [hvx]) (by simp [hwx]) hx (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (sepDelete d sub)
  rw [union_comm X {w}] at e
  exact e

lemma dropAction (hx : Disjoint X D) (hvx : v ∉ X) (hwx : w ∉ X)
    (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (hn : w ∉ ancestors (bar G X) {v}) (hd : w ∉ ancestors (bar G X) D)
    (x : ∀ j, V j) :
    K M (insert w X) v D x = K M X v D x := by
  have e := dc.rule3 G hG M X {v} {w} D x x (fun _ _ => rfl)
    (by simp [hvx]) (by simp [hwx]) hx (by simp [hvw]) (by simp [hv]) (by simp [hw])
    (by
      have eq : {w} \ ancestors (bar G X) D = ({w} : Finset ι) := by
        ext i
        simp only [mem_sdiff, mem_singleton]
        exact ⟨And.left, by rintro rfl; exact ⟨rfl, hd⟩⟩
      rw [eq]
      exact isolate hn (notAncUnion (barredAnc hwx) hd))
  rw [union_comm X {w}] at e
  exact e

lemma noEffect (hvw : v ≠ w) (hn : w ∉ ancestors G {v}) (x : ∀ j, V j) :
    K M {w} v ∅ x = K M ∅ v ∅ x :=
  dropAction (X := ∅) (D := ∅) M dc hG (by simp) (by simp) (by simp) hvw (by simp) (by simp)
    (by simpa using hn) (by simp) x

lemma actionObs (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (d : DSep (under G {w}) {v} {w} D) (x : ∀ j, V j) :
    K M {w} v D x = K M ∅ v (insert w D) x :=
  (exchange (X := ∅) (D := D) M dc hG (by simp) (by simp) (by simp) hvw hv hw
    (by simpa using d) x).symm


omit dc hG

/-- The inner sum rebinds t, leaving all other coordinates fixed. -/
noncomputable def innerK (t y : ι) (D : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ u : V t, K M ∅ t ∅ (update x t u) * K M ∅ y (insert t D) (update x t u)

noncomputable def mix (t y a : ι) (D : Finset ι) (x : ∀ j, V j) : ℝ :=
  ∑ u : V a, K M ∅ a (insert t D) (update x a u) * innerK M t y (insert a D) (update x a u)

noncomputable def outer (t y a b : ι) (x : ∀ j, V j) : ℝ :=
  ∑ u : V b, K M ∅ b ∅ (update x b u) * mix M t y a {b} (update x b u)

lemma evalSingle (P : (∀ j, V j) → ℝ) (w : ι) (L : Formula ι) (x : ∀ j, V j) :
    (Formula.sum {w} L).eval P x = ∑ u : V w, L.eval P (update x w u) := by
  exact (sum_off_insert (S := ∅) (o := w) (notMem_empty _) x (L.eval P)).trans
    (by rw [off_empty, sum_singleton])

lemma evalPair (P : (∀ j, V j) → ℝ) (hab : a ≠ b) (L : Formula ι) (x : ∀ j, V j) :
    (Formula.sum {a,b} L).eval P x =
      ∑ u : V b, ∑ v : V a, L.eval P (update (update x b u) a v) := by
  refine (sum_off_insert (S := {b}) (o := a) (by simp [hab]) x (L.eval P)).trans ?_
  exact (sum_off_insert (S := ∅) (o := b) (notMem_empty _) x
    (fun z => ∑ v : V a, L.eval P (update z a v))).trans (by rw [off_empty, sum_singleton])

lemma evalF (r : Fin 4 → ι) (hab : r 2 ≠ r 3) (x : ∀ j, V j) :
    (F.map r).eval M.joint x = outer M (r 0) (r 1) (r 2) (r 3) x := by
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    evalPair _ hab, Formula.eval_mul, evalSingle, Formula.eval_prob, ← obs]
  unfold outer mix innerK
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [unchanged M (notMem_empty _) hab.symm (notMem_empty _)]
  exact mul_left_comm _ _ _


include dc hG

/- Conditional front-door, also used with D empty. -/
lemma front (hty : t ≠ y) (hta : t ≠ a) (hya : y ≠ a)
    (ht : t ∉ D) (hy : y ∉ D) (ha : a ∉ D)
    (hat : DSep (under G {t}) {a} {t} D)
    (hmed : t ∉ ancestors (bar G {a}) {y})
    (hay : DSep (under G {a}) {y} {a} (insert t D))
    (htaD : t ∉ ancestors G D) (haaD : a ∉ ancestors G D)
    (hwt : ∀ z, K M ∅ t D z = K M ∅ t ∅ z)
    (x : ∀ j, V j) :
    mix M t y a D x = K M {t} y D x := by
  have han := underNoAnc hat ht haaD
  have weight (z : ∀ j, V j) : K M {a} t D z = K M ∅ t ∅ z := by
    refine Eq.trans ?_ (hwt z)
    exact dropAction (X := ∅) (D := D) M dc hG (by simp) (by simp) (by simp)
      hta ht ha (by simpa using han) (by simpa using haaD) z
  have med (z : ∀ j, V j) : K M {t} y (insert a D) z = K M {a} y D z := by
    rw [exchange (X := {t}) M dc hG (by simp [ht]) (by simp [hty.symm])
      (by simp [hta.symm]) hya hy ha hay z, Finset.pair_comm a t]
    exact dropAction (X := {a}) M dc hG (by simp [ha]) (by simp [hya])
      (by simp [hta]) hty.symm hy ht hmed
      (fun h => htaD (ancMono (cutSub G {a}) Subset.rfl h)) z
  unfold mix
  rw [total M (by simp [hta.symm]) hya ha x]
  refine sum_congr rfl fun u _ => ?_
  rw [actionObs M dc hG hta.symm ha ht hat, med,
    total M (by simp [hta]) hty.symm ht]
  apply congrArg (fun q : ℝ => K M ∅ a (insert t D) (update x a u) * q)
  unfold innerK
  refine sum_congr rfl fun v _ => ?_
  rw [weight, actionObs M dc hG hya (by simp [hty.symm, hy]) (by simp [hta.symm, ha])
    hay, insert_comm a t]

/- When B is unaffected, only the conditional outcome remains to identify. -/
lemma byB (htb : t ≠ b) (hyb : y ≠ b) (hn : t ∉ ancestors G {b})
    (hm : ∀ z, mix M t y a {b} z = K M {t} y {b} z) (x : ∀ j, V j) :
    outer M t y a b x = K M {t} y ∅ x := by
  unfold outer
  rw [total M (by simp [htb.symm]) hyb (notMem_empty _) x]
  refine sum_congr rfl fun u _ => ?_
  rw [noEffect M dc hG htb.symm hn, hm]
  rfl


/- Adjustment for B. The conditional independence of Y and T given
   A,B makes the copied-treatment average equal to its value at t. -/
lemma adjustment (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (d : DSep G {y} {t} {a,b}) (hn : t ∉ ancestors G {b})
    (db : DSep (under G {t}) {t} {y} {b}) (x : ∀ j, V j) :
    outer M t y a b x = K M {t} y ∅ x := by
  have ht : t ∉ ({a,b} : Finset ι) := by simp [hta, htb]
  have ci := independent M dc hG hty.symm (by simp [hya, hyb]) ht d
  have collapse (z : ∀ j, V j) : innerK M t y {a,b} z = K M ∅ y {t,a,b} z := by
    unfold innerK
    apply average M (notMem_empty _)
    intro u
    rw [ci, ci, unchanged M (notMem_empty _) hty.symm ht]
  refine byB M dc hG htb hyb hn ?_ x
  intro z
  rw [actionObs M dc hG hty.symm (by simp [hyb]) (by simp [htb]) db.symm,
    total M (notMem_empty _) hya (by simp [hta.symm, hab])]
  unfold mix
  refine sum_congr rfl fun u _ => ?_
  rw [collapse, insert_comm t a]

/- Ordinary front-door. The joint separation of B gives the two
   conditional independences used to remove B from the summand. -/
lemma ordinary (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (d : DSep G {b} {a,y} {t}) (hat : DSep (under G {t}) {a} {t} ∅)
    (hmed : t ∉ ancestors (bar G {a}) {y})
    (hay : DSep (under G {a}) {a} {y} {t}) (x : ∀ j, V j) :
    outer M t y a b x = K M {t} y ∅ x := by
  have da : DSep G {a} {b} {t} :=
    sepShrink d.symm (fun _ => Subset.rfl) (by simp) Subset.rfl Subset.rfl
      (fun _ h => mem_union_right _ h)
  have dy : DSep G {y} {b} {t,a} :=
    sepShrink d.symm (fun _ => Subset.rfl) (by simp) Subset.rfl (by simp)
      (by simp [Finset.subset_iff])
  have ca := independent M dc hG hab (by simp [hta.symm]) (by simp [htb.symm]) da
  have cy := independent M dc hG hyb (by simp [hty.symm, hya]) (by simp [htb.symm, hab.symm]) dy
  have forget (z : ∀ j, V j) : mix M t y a {b} z = mix M t y a ∅ z := by
    simp only [mix, LawfulSingleton.insert_empty_eq]
    refine sum_congr rfl fun u _ => ?_
    rw [Finset.pair_comm t b, ca]
    congr 1
    unfold innerK
    refine sum_congr rfl fun v _ => ?_
    rw [Finset.pair_comm a b, insert_comm t b, cy]
  have fd := front (D := ∅) M dc hG hty hta hya (by simp) (by simp) (by simp)
    hat hmed hay.symm (by simp) (by simp) (fun _ => rfl)
  unfold outer
  apply average M (notMem_empty _)
  intro u
  rw [forget, fd, unchanged M (by simp [htb.symm]) hyb (notMem_empty _)]

lemma conditionalFD (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hn : a ∉ ancestors G {b}) (dt : DSep G {t} {b} ∅)
    (hat : DSep (under G {t}) {a} {t} {b})
    (hmed : t ∉ ancestors (bar G {a}) {y})
    (hay : DSep (under G {a}) {a} {y} {b,t}) (x : ∀ j, V j) :
    outer M t y a b x = K M {t} y ∅ x := by
  have htb' := sepNoAnc dt (by simp) (by simp)
  rw [Finset.pair_comm b t] at hay
  refine byB M dc hG htb hyb htb' ?_ x
  exact front (D := {b}) M dc hG hty hta hya (by simp [htb]) (by simp [hyb])
    (by simp [hab]) hat hmed hay.symm htb' hn
    (by simpa only [LawfulSingleton.insert_empty_eq] using
      (independent (D := ∅) M dc hG htb (by simp) (by simp) dt))


omit dc hG

/- Exchange the order of the copied-treatment average and the sum over w.
   The weight for w continues to read the original treatment. -/
lemma swapInner (hwt : w ≠ t) (E D : Finset ι) (y : ι) (x : ∀ j, V j) :
    ∑ u : V w, K M ∅ w E (update x w u) * innerK M t y (insert w D) (update x w u) =
    ∑ v : V t, K M ∅ t ∅ (update x t v) *
      ∑ u : V w, K M ∅ w E (update x w u) *
        K M ∅ y (insert w (insert t D)) (update (update x t v) w u) := by
  simp only [innerK, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
  rw [update_comm hwt, unchanged M (notMem_empty _) hwt.symm (notMem_empty _),
    insert_comm t w, mul_left_comm]

include dc hG

lemma eraseGiven {E : Finset ι} (hvw : v ≠ w) (hv : v ∉ D) (hw : w ∉ D)
    (he : w ∉ E) (d : DSep G {v} {w} D) (x z : ∀ j, V j) :
    ∑ u : V w, K M ∅ w E (update x w u) * K M ∅ v (insert w D) (update z w u) =
      K M ∅ v D z := by
  apply average M he
  intro u
  rw [independent M dc hG hvw hv hw d, unchanged M (notMem_empty _) hvw hw]

lemma cancelA (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b) (hty : t ≠ y)
    (ha : DSep G {t} {a} {b} ∨ DSep G {y} {a} {b,t})
    (x : ∀ j, V j) : mix M t y a {b} x = innerK M t y {b} x := by
  unfold mix
  rw [swapInner M hta.symm]
  unfold innerK
  refine sum_congr rfl fun v _ => ?_
  apply congrArg (fun q : ℝ => K M ∅ t ∅ (update x t v) * q)
  rcases ha with ha | ha
  · have ci := independent M dc hG hta.symm (by simp [hab]) (by simp [htb]) ha.symm
    rw [total M (notMem_empty _) hya (by simp [hta.symm, hab]) (update x t v)]
    refine sum_congr rfl fun u _ => ?_
    rw [ci, ci, update_comm hta, unchanged M (notMem_empty _) hta.symm (by simp [htb])]
  · rw [Finset.pair_comm b t] at ha
    exact eraseGiven M dc hG hya (by simp [hty.symm, hyb]) (by simp [hta.symm, hab])
      (by simp [hta.symm, hab]) ha x (update x t v)

lemma cancelBT (hty : t ≠ y) (htb : t ≠ b) (hyb : y ≠ b)
    (hb : DSep G {t} {b} ∅ ∨ DSep G {y} {t} {b} ∨ DSep G {y} {b} {t})
    (x : ∀ j, V j) :
    ∑ u : V b, K M ∅ b ∅ (update x b u) * innerK M t y {b} (update x b u) =
      K M ∅ y ∅ x := by
  rcases hb with hb | hb | hb
  · rw [total M (notMem_empty _) hyb (notMem_empty _) x]
    refine sum_congr rfl fun u _ => ?_
    have ci : ∀ z, K M ∅ t {b} z = K M ∅ t ∅ z := by
      simpa only [LawfulSingleton.insert_empty_eq] using
        independent (D := ∅) M dc hG htb (by simp) (by simp) hb
    rw [total M (notMem_empty _) hty.symm (by simp [htb]) (update x b u)]
    simp only [innerK, LawfulSingleton.insert_empty_eq, ci]
  · rw [total M (notMem_empty _) hyb (notMem_empty _) x]
    refine sum_congr rfl fun u _ => ?_
    congr 1
    exact eraseGiven (E := ∅) M dc hG hty.symm (by simp [hyb]) (by simp [htb])
      (by simp) hb (update x b u) (update x b u)
  · have swap := swapInner M htb.symm ∅ ∅ y x
    simp only [LawfulSingleton.insert_empty_eq] at swap
    rw [swap, total M (notMem_empty _) hty.symm (notMem_empty _) x]
    refine sum_congr rfl fun v _ => ?_
    congr 1
    exact eraseGiven (E := ∅) M dc hG hyb (by simp [hty.symm]) (by simp [htb.symm])
      (by simp) hb x (update x t v)

lemma cancellation (hty : t ≠ y) (hta : t ≠ a) (htb : t ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hn : t ∉ ancestors G {y})
    (ha : DSep G {t} {a} {b} ∨ DSep G {y} {a} {b,t})
    (hb : DSep G {t} {b} ∅ ∨ DSep G {y} {t} {b} ∨ DSep G {y} {b} {t})
    (x : ∀ j, V j) :
    outer M t y a b x = K M {t} y ∅ x := by
  simp only [outer, cancelA M dc hG hta htb hya hyb hab hty ha,
    noEffect M dc hG hty.symm hn]
  exact cancelBT M dc hG hty htb hyb hb x

end Probabilities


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
  rw [evalF M r hab, M.effect_eq_cond hG]
  change outer M (r 0) (r 1) (r 2) (r 3) x = K M {r 0} (r 1) ∅ x
  have rules := dc n card
  rcases hc with ⟨hn, ha, hb⟩ | ⟨d, hn, db⟩ | ⟨hn, dt, hat, hm, hay⟩ | ⟨d, hat, hm, hay⟩
  · exact cancellation M rules hG hty hta htb hya hyb hab hn ha hb x
  · exact adjustment M rules hG hty hta htb hya hyb hab d hn db x
  · exact conditionalFD M rules hG hty hta htb hya hyb hab hn dt hat hm hay x
  · exact ordinary M rules hG hty hta htb hya hyb hab d hat hm hay x

end IdTheory.Discovered.Shape20

example : IdTheory.Formula.Sufficient IdTheory.Discovered.Shape20.F IdTheory.Discovered.Shape20.C :=
  IdTheory.Discovered.Shape20.sufficient

example : IdTheory.Formula.SufficientMixed IdTheory.Discovered.Shape20.F IdTheory.Discovered.Shape20.C :=
  IdTheory.Formula.Sufficient.mixed IdTheory.Discovered.Shape20.sufficient

#print axioms IdTheory.Discovered.Shape20.sufficient
