import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula

namespace IdTheory.Discovered.Shape37

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(y | b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G)) ∨ (¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G) ∨ ({T} ⊥ {B} | {A} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [3] [1] [0])) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.or (.dsep ⟨[], []⟩ [2] [3] [0]) (.dsep ⟨[], []⟩ [0] [3] [2]))))))

/-- When a variable `C` may be removed, from A: (({B} ⊥ {C} | {T, A} in G) ∨ ({T} ⊥ {C} | {A} in G)); from B: (({Y} ⊥ {C} | {T, B} in G) ∨ (({T} ⊥ {C} | {B} in G) ∧ ({T, A} ⊥ {C} | {B} in G))). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [3] [4] [0, 2]) (.dsep ⟨[], []⟩ [0] [4] [2])), (.or (.dsep ⟨[], []⟩ [1] [4] [0, 3]) (.and (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3])))]
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}

-- The parent closure argument also works when the target set is empty.
private theorem parents_closed (G : Graph ι) (B : Finset ι) :
    addParents G (ancestors G B) = ancestors G B := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [addParents]
  have growth (k : ℕ) :
      let R := (addParents G)^[k] B
      addParents G R = R ∨ k < R.card := by
    induction k with
    | zero => exact Or.inr (card_pos.mpr hB)
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      let R := (addParents G)^[k] B
      by_cases h : addParents G R = R
      · exact Or.inl (congrArg (addParents G) h)
      · have hlt : R.card < (addParents G R).card :=
          card_lt_card (ssubset_of_subset_of_ne
            (show R ⊆ addParents G R from subset_union_left) (Ne.symm h))
        exact Or.inr (lt_of_le_of_lt (Nat.succ_le_of_lt (ih.resolve_left h)) hlt)
  exact (growth (Fintype.card ι)).resolve_right (not_lt.mpr (card_le_univ _))

private theorem moral_cut {H : Graph ι} {S E : Finset ι} (P : ι → Prop)
    (hs : ∀ i ∈ S, P i) (he : ∀ i ∈ E, ¬ P i)
    (step : ∀ i j, P i → moralAdj H (ancestors H (S ∪ E)) i j → P j) :
    DSepDir H S E ∅ := by
  let A := ancestors H (S ∪ E)
  have inv (k : ℕ) : ∀ j ∈ (addNeighbours H A ∅)^[k] S, P j := by
    induction k with
    | zero => exact hs
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with old | new
      · exact ih j old
      · obtain ⟨_, _, i, hi, hij⟩ := mem_filter.mp new
        exact step i j (ih i hi) hij
  simp only [DSepDir, union_empty, sdiff_empty, disjoint_left]
  exact fun i hi hi' => he i hi' (inv _ _ hi)

-- After the incoming edges at t are cut, t is isolated in the moral
-- graph on the ancestors of {t} ∪ B.
private theorem sep_bar_of_nonanc {t : ι} {B : Finset ι} (htb : t ∉ B)
    (hna : t ∉ ancestors G B) : DSep (bar G {t}) {t} B ∅ := by
  let H := bar G {t}
  let A := ancestors H ({t} ∪ B)
  have ht : H t = ∅ := by simp [H, bar]
  have sub (k : ℕ) : ∀ i ∈ (addParents H)^[k] ({t} ∪ B),
      i = t ∨ i ∈ (addParents G)^[k] B := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with old | new
      · exact (ih i old).imp_right fun h => mem_union_left _ h
      · obtain ⟨_, c, hc, hic⟩ := mem_filter.mp new
        by_cases hct : c = t
        · simp [hct, ht] at hic
        · have hic' : i ∈ G c := by simpa [H, bar, hct] using hic
          exact Or.inr (mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _, c, (ih c hc).resolve_left hct, hic'⟩))
  have noChild (c : ι) (hc : c ∈ A) : t ∉ H c := by
    intro htc
    by_cases hct : c = t
    · simp [hct, ht] at htc
    have hc' : c ∈ ancestors G B := (sub _ c hc).resolve_left hct
    have htc' : t ∈ G c := by simpa [H, bar, hct] using htc
    apply hna
    rw [← parents_closed G B]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, c, hc', htc'⟩)
  have away (i : ι) (hi : i ∈ B) : i ≠ t := ne_of_mem_of_not_mem hi htb
  constructor
  · refine moral_cut (· = t) (by simp) away ?_
    rintro _ j rfl ⟨_, hj, h | h | ⟨c, hc, h, _⟩⟩
    · simp [bar] at h
    · exact (noChild j hj h).elim
    · exact (noChild c hc h).elim
  · refine moral_cut (· ≠ t) away (by simp) ?_
    intro i j _ h e
    rw [e, union_comm B] at h
    rcases h with ⟨hi, _, h | h | ⟨c, hc, _, h⟩⟩
    · exact noChild i hi h
    · simp [bar] at h
    · exact noChild c hc h

end

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G : Graph ι}
variable {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

-- Finite summation and conditioning lemmas from SetNecessity.
private theorem massPos (M : Model G V) (S : Finset ι) (x : ∀ i, V i) :
    marg M.joint S x ≠ 0 := by
  have h (z : ∀ i, V i) : 0 < M.joint z := prod_pos fun i _ => M.pos i z _
  exact (marg_pos (fun z => (h z).le) S (h x)).ne'

private theorem condEq (f : (∀ j, V j) → ℝ) {U W : Finset ι} {c : ι}
    (hc : c ∉ U ∪ W) (z : ∀ i, V i) (u : V c) :
    cond f U W (Function.update z c u) = cond f U W z :=
  cond_congr f _ _ fun j hj =>
    Function.update_of_ne (show j ≠ c by rintro rfl; exact hc hj) _ _

private theorem condChain (M : Model G V) (U W D : Finset ι) (x : ∀ i, V i) :
    cond M.joint (W ∪ U) D x =
    cond M.joint U D x * cond M.joint W (U ∪ D) x := by
  unfold cond
  rw [union_assoc, div_mul_div_comm, mul_comm (marg _ D _), mul_div_mul_left _ _ (massPos M _ _)]

private theorem sumCond (M : Model G V) {A D : Finset ι} {c : ι} (hc : c ∉ A ∪ D)
    (x : ∀ i, V i) :
    (∑ u : V c, cond M.joint (insert c A) D (Function.update x c u)) =
      cond M.joint A D x := by
  have h (u : V c) : marg M.joint D (Function.update x c u) = marg M.joint D x :=
    marg_congr _ D fun j hj => Function.update_of_ne
      (show j ≠ c by rintro rfl; exact hc (mem_union_right _ hj)) _ _
  simp only [cond, insert_union, h, ← sum_div, sum_marg_insert _ hc]

private theorem splitSum {A B : Finset ι} (hd : Disjoint A B)
    (x : ∀ i, V i) (f : (∀ i, V i) → ℝ) :
    ∑ z ∈ off (A ∪ B) x, f z = ∑ z ∈ off A x, ∑ w ∈ off B z, f w := by
  induction B using Finset.induction_on generalizing f with
  | empty => simp [off_empty]
  | @insert c B hc ih =>
    obtain ⟨ha,hb⟩ := disjoint_insert_right.mp hd
    rw [union_insert,sum_off_insert (by simp [hc,ha])]
    simp only [ih hb, sum_off_insert hc]

private theorem sumMargSet (P : (∀ i, V i) → ℝ) {A B : Finset ι} (h : Disjoint B A) (z : ∀ i, V i) :
    (∑ w ∈ off B z, marg P (B ∪ A) w) = marg P A z := by
  induction B using Finset.induction_on with
  | empty => simp [off_empty]
  | @insert c B hc ih =>
    obtain ⟨ha,hb⟩ := disjoint_insert_left.mp h
    rw [insert_union,sum_off_insert hc]
    simp only [sum_marg_insert P (show c ∉ B ∪ A by simp [ha,hc])]
    exact ih hb

private theorem agree_off {S U : Finset ι} {x z : ∀ i, V i}
    (hd : Disjoint S U) (hz : z ∈ off S x) : ∀ i ∈ U, z i = x i :=
  fun i hi => (mem_filter.mp hz).2 i (disjoint_left.mp hd.symm hi)

private theorem cond_off (P : (∀ i, V i) → ℝ) {S U W : Finset ι}
    {x z : ∀ i, V i} (hd : Disjoint S (U ∪ W)) (hz : z ∈ off S x) :
    cond P U W z = cond P U W x :=
  cond_congr P U W (agree_off hd hz)

-- The law of total probability, including its use under intervention.
private theorem total (P : (∀ i, V i) → ℝ) {U W K : Finset ι}
    (hd : Disjoint W (U ∪ K)) (x : ∀ i, V i)
    (hp : ∀ z ∈ off W x, marg P (W ∪ K) z ≠ 0) :
    (∑ z ∈ off W x, cond P W K z * cond P U (W ∪ K) z) = cond P U K x := by
  unfold cond
  rw [← sumMargSet P hd x, sum_div]
  refine sum_congr rfl fun z hz => ?_
  have he := marg_congr P K (agree_off (disjoint_union_right.mp hd).2 hz)
  rw [he, div_mul_div_comm, mul_comm (marg P K x), mul_div_mul_left _ _ (hp z hz),
    ← union_assoc U W, union_comm U W, union_assoc]

variable (M : Model G V)

private theorem norm_cond {W K : Finset ι} (hd : Disjoint W K) (x : ∀ i, V i) :
    ∑ z ∈ off W x, cond M.joint W K z = 1 := by
  unfold cond
  conv_rhs => rw [← div_self (massPos M K x)]
  rw [← sumMargSet M.joint hd x, sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [marg_congr M.joint K (agree_off hd hz), sumMargSet M.joint hd x]

private theorem drop_given (dc : DoCalculus ι V) (hG : Acyclic G)
    {U W K : Finset ι} (huw : Disjoint U W) (huk : Disjoint U K)
    (hwk : Disjoint W K) (hs : DSep G U W K) :
    cond M.joint U (W ∪ K) = cond M.joint U K := by
  funext z
  have e := dc.rule1 G hG M ∅ U W K z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) huw huk hwk (by simpa using hs)
  simpa only [M.doJoint_empty] using e

private noncomputable def avg (W : Finset ι) (g : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off W x, cond M.joint W ∅ z * g z

private theorem avg_skip {W U K : Finset ι} (hd : Disjoint W (U ∪ K)) :
    avg M W (cond M.joint U K) = cond M.joint U K := by
  funext x
  unfold avg
  calc
    _ = (∑ z ∈ off W x, cond M.joint W ∅ z) * cond M.joint U K x := by
      rw [sum_mul]
      exact sum_congr rfl fun z hz => by rw [cond_off M.joint hd hz]
    _ = _ := by rw [norm_cond M (by simp), one_mul]

private theorem avg_total {W U K : Finset ι} (hd : Disjoint W (U ∪ K))
    (h : cond M.joint W K = cond M.joint W ∅) :
    avg M W (cond M.joint U (W ∪ K)) = cond M.joint U K := by
  funext x
  have e := total M.joint hd x (fun _ _ => massPos M _ _)
  rw [h] at e
  exact e

-- Exchanging the sums over B and W preserves normalization over B.
private theorem avg_norm {W B : Finset ι} (hd : Disjoint B W)
    {g : (∀ i, V i) → ℝ} (hg : ∀ z, ∑ w ∈ off B z, g w = 1) (x : ∀ i, V i) :
    ∑ z ∈ off B x, avg M W g z = 1 := by
  unfold avg
  rw [← splitSum hd, union_comm B W, splitSum hd.symm, ← norm_cond M
    (show Disjoint W ∅ by simp) x]
  refine sum_congr rfl fun z _ => ?_
  have e : Disjoint B (W ∪ ∅) := by simpa using hd
  calc
    _ = cond M.joint W ∅ z * ∑ w ∈ off B z, g w := by
      rw [mul_sum]
      exact sum_congr rfl fun w hw => by rw [cond_off M.joint e hw]
    _ = _ := by rw [hg, mul_one]

private theorem weight_eq (dc : DoCalculus ι V) (hG : Acyclic G)
    {t : ι} {A B : Finset ι} (hta : t ∉ A) (htb : t ∉ B) (hab : Disjoint A B)
    (hs : DSep G A {t} ∅ ∨ DSep G A B {t} ∨ DSep G {t} B A) :
    avg M A (avg M {t} (cond M.joint B (insert t A))) = cond M.joint B ∅ := by
  have eA := avg_total M (W := A) (U := B) (K := ∅) (by simpa using hab) rfl
  have eT := avg_total M (W := {t}) (U := B) (K := ∅) (by simp [htb]) rfl
  simp only [union_empty] at eA eT
  rcases hs with ha | ha | ht
  · have et := drop_given M dc hG (by simp [hta]) (by simp) (by simp) ha.symm
    rw [union_empty] at et
    have e := avg_total M (U := B) (by simp [hta, htb]) et
    rw [singleton_union] at e
    rw [e, eA]
  · have eb := drop_given M dc hG hab.symm (by simp [htb]) (by simp [hta]) ha.symm
    rw [union_comm, singleton_union] at eb
    rw [eb, eT]
    exact avg_skip M (by simpa using hab)
  · have eb := drop_given M dc hG (by simp [htb]) hab.symm (by simp [hta]) ht.symm
    rw [singleton_union] at eb
    rw [eb, avg_skip M (W := {t}) (U := B) (K := A) (by simp [hta,htb]), eA]

private theorem exchange (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} {D : Finset ι} (hyt : y ≠ t) (hy : y ∉ D) (ht : t ∉ D)
    (hs : DSep (under G {t}) {t} {y} D) (z : ∀ j, V j) :
    cond M.joint {y} (insert t D) z = cond (M.doJoint {t} z) {y} D z := by
  have e := dc.rule2 G hG M ∅ {y} {t} D z z (fun _ _ => rfl)
    (by simp) (by simp) (by simp) (disjoint_singleton.mpr hyt)
    (disjoint_singleton_left.mpr hy) (disjoint_singleton_left.mpr ht)
    (by simpa using hs.symm)
  simpa only [M.doJoint_empty, singleton_union, empty_union] using e

private theorem adjustment (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} {B : Finset ι} (hyt : y ≠ t) (htb : t ∉ B) (hyb : y ∉ B)
    (hna : t ∉ ancestors G B) (hs : DSep (under G {t}) {t} {y} B)
    (x : ∀ j, V j) :
    ∑ z ∈ off B x, cond M.joint B ∅ z * cond M.joint {y} (insert t B) z =
      M.effect t y x := by
  have drop (z : ∀ j, V j) :
      cond (M.doJoint {t} z) B ∅ z = cond M.joint B ∅ z := by
    have e := dc.rule3 G hG M ∅ B {t} ∅ z z (fun _ _ => rfl)
      (by simp) (by simp) (by simp) (by simp [htb])
      (by simp) (by simp) (by simpa using (sep_bar_of_nonanc htb hna).symm)
    simpa only [empty_union, M.doJoint_empty] using e
  have same (z : ∀ j, V j) (hz : z ∈ off B x) : M.doJoint {t} z = M.doJoint {t} x :=
    M.doJoint_congr _ (agree_off (by simp [htb]) hz)
  rw [M.effect_eq_cond hG, ← total (M.doJoint {t} x) (W := B) (by simp [hyb]) x
    (fun z hz => by rw [← same z hz]; exact (M.marg_doJoint_pos _ _ _).ne')]
  refine sum_congr rfl fun z hz => ?_
  rw [← same z hz, union_empty, drop, exchange M dc hG hyt hyb htb hs]

private theorem constant_response (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} {A B : Finset ι} (hyt : y ≠ t) (htb : t ∉ B) (hyb : y ∉ B)
    (hab : Disjoint A B) (h0 : DSep (under G {t}) {t} {y} ∅)
    (h1 : DSep G B {y} {t}) (x : ∀ j, V j) :
    ∑ z ∈ off B x, avg M A (avg M {t} (cond M.joint B (insert t A))) z *
      cond M.joint {y} (insert t B) z = M.effect t y x := by
  have response (z : ∀ j, V j) (hz : z ∈ off B x) :
      cond M.joint {y} (insert t B) z = cond M.joint {y} {t} x := by
    have e := drop_given M dc hG (by simp [hyb]) (by simp [hyt]) (by simp [htb]) h1.symm
    rw [union_comm B, singleton_union] at e
    rw [e]
    exact cond_off M.joint (by simp [hyb, htb]) hz
  have hn : ∑ z ∈ off B x, avg M A (avg M {t} (cond M.joint B (insert t A))) z = 1 :=
    avg_norm M hab.symm (avg_norm M (by simp [htb]) (norm_cond M
      (by simp [htb, hab.symm]))) x
  rw [M.effect_eq_cond hG, ← exchange M dc hG hyt (notMem_empty y) (notMem_empty t) h0 x,
    LawfulSingleton.insert_empty_eq, ← one_mul (cond M.joint {y} {t} x), ← hn, sum_mul]
  exact sum_congr rfl fun z hz => by rw [response z hz]

private noncomputable def score (t y : ι) (A B : Finset ι) (x : ∀ i, V i) : ℝ :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint A ∅ z * (cond M.joint {y} (insert t B) z *
    avg M {t} (cond M.joint B (insert t A)) z)

-- Keep the treatment in the response fixed while averaging over its copy.
private theorem group_score {t y : ι} {A B : Finset ι} (hta : t ∉ A) (hya : y ∉ A)
    (hab : Disjoint A B) (x : ∀ i, V i) :
    score M t y A B x =
    ∑ z ∈ off B x, avg M A (avg M {t} (cond M.joint B (insert t A))) z *
      cond M.joint {y} (insert t B) z := by
  rw [score, union_comm A B, splitSum hab.symm]
  refine sum_congr rfl fun z _ => ?_
  rw [avg, sum_mul]
  refine sum_congr rfl fun w hw => ?_
  have hd : Disjoint A ({y} ∪ insert t B) := by simp [hta,hya,hab]
  rw [cond_off M.joint hd hw, mul_comm (cond M.joint {y} _ z), mul_assoc]

private theorem base_case (dc : DoCalculus ι V) (hG : Acyclic G)
    {t y : ι} {A B : Finset ι} (hty : t ≠ y) (hta : t ∉ A) (htb : t ∉ B)
    (hya : y ∉ A) (hyb : y ∉ B) (hab : Disjoint A B)
    (hc : (DSep (under G {t}) {t} {y} ∅ ∧ DSep G B {y} {t}) ∨
      (t ∉ ancestors G B ∧ DSep (under G {t}) {t} {y} B ∧
        (DSep G A {t} ∅ ∨ DSep G A B {t} ∨ DSep G {t} B A))) (x : ∀ i, V i) :
    score M t y A B x = M.effect t y x := by
  rw [group_score M hta hya hab]
  rcases hc with ⟨h0, h1⟩ | ⟨hna, hs, hw⟩
  · exact constant_response M dc hG hty.symm htb hyb hab h0 h1 x
  · rw [weight_eq M dc hG hta htb hab hw]
    exact adjustment M dc hG hty.symm htb hyb hna hs x

-- The two factors may read different assignments, since just one of them
-- can be inside the sum over the treatment copy. Their values of c coincide.
private theorem eliminatePair {A K U E : Finset ι} {c : ι}
    (h₁ : c ∉ A ∪ K) (h₂ : c ∉ U ∪ E) (x x' : ∀ i, V i)
    (h : cond M.joint U (insert c E) = cond M.joint U E ∨
      ∀ u : V c, cond M.joint {c} (A ∪ K) (Function.update x c u) =
        cond M.joint {c} E (Function.update x' c u)) :
    (∑ u : V c, cond M.joint (insert c A) K (Function.update x c u) *
      cond M.joint U (insert c E) (Function.update x' c u)) =
      cond M.joint A K x * cond M.joint U E x' := by
  rcases h with h | h
  · simp only [h, condEq _ h₂, ← sum_mul, sumCond M h₁]
  · have eq (u : V c) :
        cond M.joint (insert c A) K (Function.update x c u) *
          cond M.joint U (insert c E) (Function.update x' c u) =
        cond M.joint A K x * cond M.joint (insert c U) E (Function.update x' c u) := by
      have e := condChain M A {c} K (Function.update x c u)
      have e' := condChain M {c} U E (Function.update x' c u)
      rw [singleton_union] at e
      rw [union_comm U, singleton_union, singleton_union] at e'
      rw [e, e', h, condEq _ h₁, mul_assoc]
    simp only [eq, ← mul_sum, sumCond M h₂]

private theorem score_terms (t y : ι) (A B : Finset ι) (x : ∀ i, V i) :
    score M t y A B x =
    ∑ z ∈ off (A ∪ B) x, ∑ u : V t,
      cond M.joint {t} ∅ (Function.update z t u) * (cond M.joint A ∅ z *
        (cond M.joint B (insert t A) (Function.update z t u) *
          cond M.joint {y} (insert t B) z)) := by
  unfold score avg
  refine sum_congr rfl fun z _ => ?_
  have single (g : (∀ j, V j) → ℝ) :
      ∑ w ∈ off {t} z, g w = ∑ u : V t, g (Function.update z t u) := by
    simpa only [LawfulSingleton.insert_empty_eq, off_empty, sum_singleton] using
      sum_off_insert (notMem_empty t) z g
  rw [single, mul_sum, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem delA (dc : DoCalculus ι V) (hG : Acyclic G)
    {c t y : ι} {A B : Finset ι} (ha : c ∉ A) (hb : c ∉ B) (ht : c ≠ t)
    (hy : c ≠ y) (hta : t ∉ A) (htb : t ∉ B) (hab : Disjoint A B)
    (hd : DSep G B {c} (insert t A) ∨ DSep G {t} {c} A) (x : ∀ i, V i) :
    score M t y (insert c A) B x = score M t y A B x := by
  rw [score_terms, score_terms, insert_union, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have ht' : c ∉ ({t} : Finset ι) ∪ ∅ := by simp [ht]
  have hy' : c ∉ ({y} : Finset ι) ∪ insert t B := by simp [hy,ht,hb]
  simp only [Function.update_comm ht, condEq _ ht', condEq _ hy',
    insert_comm t c, ← mul_sum]
  congr 1
  simp only [← mul_assoc, ← sum_mul]
  congr 1
  refine eliminatePair M (by simp [ha]) (by simp [hb, ht, ha]) z (Function.update z t u) ?_
  rcases hd with h | h
  · left
    have e := drop_given M dc hG (by simp [hb]) (by simp [htb, hab.symm])
      (by simp [ht, ha]) h
    rwa [singleton_union] at e
  · right
    intro v
    have e := drop_given M dc hG (by simp [ht]) (by simp [ha]) (by simp [hta]) h.symm
    rw [singleton_union] at e
    rw [union_empty, e, Function.update_comm ht.symm,
      condEq M.joint (show t ∉ ({c} : Finset ι) ∪ A by simp [ht.symm, hta])]

private theorem delB (dc : DoCalculus ι V) (hG : Acyclic G)
    {c t y : ι} {A B : Finset ι} (ha : c ∉ A) (hb : c ∉ B) (ht : c ≠ t)
    (hty : t ≠ y) (hy : c ≠ y) (htb : t ∉ B) (hyb : y ∉ B) (hab : Disjoint A B)
    (hd : DSep G {y} {c} (insert t B) ∨
      (DSep G {t} {c} B ∧ DSep G (insert t A) {c} B)) (x : ∀ i, V i) :
    score M t y A (insert c B) x = score M t y A B x := by
  rw [score_terms, score_terms, union_insert, sum_off_insert (by simp [ha,hb])]
  refine sum_congr rfl fun z _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have ht' : c ∉ ({t} : Finset ι) ∪ ∅ := by simp [ht]
  have ha' : c ∉ A ∪ ∅ := by simp [ha]
  simp only [Function.update_comm ht, condEq _ ht', condEq _ ha',
    insert_comm t c, ← mul_sum]
  congr 1
  congr 1
  refine eliminatePair M (by simp [hb,ht,ha]) (by simp [hy, ht, hb]) (Function.update z t u) z ?_
  rcases hd with h | ⟨h₁, h₂⟩
  · left
    have e := drop_given M dc hG (by simp [hy.symm]) (by simp [hty.symm,hyb])
      (by simp [ht,hb]) h
    rwa [singleton_union] at e
  · right
    intro v
    have e₁ := drop_given M dc hG (by simp [ht]) (by simp [hb]) (by simp [htb]) h₁.symm
    have e₂ := drop_given M dc hG (by simp [ht,ha]) (by simp [hb])
      (by simp [htb,hab]) h₂.symm
    rw [singleton_union] at e₁
    rw [union_comm B, e₂, e₁, Function.update_comm ht.symm,
      condEq M.joint (show t ∉ ({c} : Finset ι) ∪ B by simp [ht.symm,htb])]

end

section
variable {n : ℕ} {G : Graph (Fin n)} {R : Fin 4 → Finset (Fin n)} {t y : Fin n}
variable {card : Fin n → ℕ}

private theorem eval_score (hr : Binding R t y) (M : Model G (fun i => Fin (card i)))
    (x : ∀ i, Fin (card i)) :
    (F.bindSets R).eval M.joint x = score M t y (R 2) (R 3) x := by
  simp only [F, Formula.bindSets, SetFormula.eval_sum, SetFormula.eval_mul,
    SetFormula.eval_prob, biUnion_insert, singleton_biUnion, biUnion_empty,
    hr.treatment, hr.outcome, score, singleton_union, avg, off]
  refine sum_congr ?_ fun z _ => ?_
  · ext
    simp only [mem_filter]
  congr 1
  congr 1
  refine sum_congr ?_ fun _ _ => mul_comm _ _
  ext
  simp only [mem_filter]

private theorem apart (hr : Binding R t y) :
    t ≠ y ∧ t ∉ R 2 ∧ t ∉ R 3 ∧ y ∉ R 2 ∧ y ∉ R 3 ∧ Disjoint (R 2) (R 3) := by
  have hh (i j : Fin 4) (h : i ≠ j) := hr.disjoint i j h
  refine ⟨?_,?_,?_,?_,?_,hh 2 3 (by decide)⟩
  · simpa [hr.treatment,hr.outcome] using hh 0 1 (by decide)
  · simpa [hr.treatment] using hh 0 2 (by decide)
  · simpa [hr.treatment] using hh 0 3 (by decide)
  · simpa [hr.outcome] using hh 1 2 (by decide)
  · simpa [hr.outcome] using hh 1 3 (by decide)

private theorem removed (hr : Binding R t y) (i : Fin 2) (v : Fin n) :
    Binding (remove R i v) t y := by
  have hsub (j : Fin 4) : remove R i v j ⊆ R j := by
    by_cases h : j = i.succ.succ
    · subst j
      simpa only [remove, Function.update_self] using
        (sdiff_subset : R i.succ.succ \ {v} ⊆ R i.succ.succ)
    · simp [remove, Function.update_of_ne h]
  refine ⟨?_,?_,fun j k hjk => (hr.disjoint j k hjk).mono (hsub j) (hsub k)⟩
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.treatment]
  · rw [remove, Function.update_of_ne (by intro h; have he := congrArg Fin.val h; simp at he), hr.outcome]

private theorem dropA_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 0).HoldsSets G (isolateRole R 0 v) ↔
    DSep G (R 3) {v} (insert t (R 2 \ {v})) ∨ DSep G {t} {v} (R 2 \ {v}) := by
  have h0 : isolateRole R 0 v 0 = {t} := (removed hr 0 v).treatment
  have h2 : isolateRole R 0 v 2 = R 2 \ {v} := by
    change Function.update R 2 (R 2 \ {v}) 2 = _
    rw [Function.update_self]
  have h3 : isolateRole R 0 v 3 = R 3 := by
    change Function.update R 2 (R 2 \ {v}) 3 = _
    rw [Function.update_of_ne (by decide)]
  have h4 : isolateRole R 0 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h2,h3,h4]

private theorem dropB_iff (G : Graph (Fin n)) (hr : Binding R t y) (v : Fin n) :
    (D 1).HoldsSets G (isolateRole R 1 v) ↔
    DSep G {y} {v} (insert t (R 3 \ {v})) ∨
    (DSep G {t} {v} (R 3 \ {v}) ∧ DSep G (insert t (R 2)) {v} (R 3 \ {v})) := by
  have h0 : isolateRole R 1 v 0 = {t} := (removed hr 1 v).treatment
  have h1 : isolateRole R 1 v 1 = {y} := (removed hr 1 v).outcome
  have h2 : isolateRole R 1 v 2 = R 2 := by
    change Function.update R 3 (R 3 \ {v}) 2 = _
    rw [Function.update_of_ne (by decide)]
  have h3 : isolateRole R 1 v 3 = R 3 \ {v} := by
    change Function.update R 3 (R 3 \ {v}) 3 = _
    rw [Function.update_self]
  have h4 : isolateRole R 1 v 4 = {v} := by
    unfold isolateRole
    exact Fin.snoc_last _ _
  simp [D, Crit.HoldsSets, Mut.graphSets, roleUnion, h0,h1,h2,h3,h4]

private theorem removal_preserves (dc : DoCalculus (Fin n) (fun i => Fin (card i)))
    (hG : Acyclic G) (hr : Binding R t y)
    (i : Fin 2) (v : Fin n) (hv : v ∈ R i.succ.succ)
    (hd : (D i).HoldsSets G (isolateRole R i v))
    (M : Model G (fun i => Fin (card i))) (x : ∀ j, Fin (card j)) :
    (F.bindSets R).eval M.joint x = (F.bindSets (remove R i v)).eval M.joint x := by
  rw [eval_score hr, eval_score (removed hr i v)]
  obtain ⟨hty,hta,htb,hya,hyb,hab⟩ := apart hr
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · change v ∈ R 2 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 2 (R 2 \ {v}) 2) (Function.update R 2 (R 2 \ {v}) 3) _
    rw [Function.update_self, Function.update_of_ne (by decide)]
    have hh := delA M dc hG (by simp : v ∉ R 2 \ {v}) (disjoint_left.mp hab hv)
      (ne_of_mem_of_not_mem hv hta) (ne_of_mem_of_not_mem hv hya)
      (by simp [hta]) htb (hab.mono_left sdiff_subset) ((dropA_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh
  · change v ∈ R 3 at hv
    change score _ _ _ _ _ _ =
      score _ _ _ (Function.update R 3 (R 3 \ {v}) 2) (Function.update R 3 (R 3 \ {v}) 3) _
    rw [Function.update_self, Function.update_of_ne (by decide)]
    have hh := delB M dc hG (disjoint_left.mp hab.symm hv) (by simp : v ∉ R 3 \ {v})
      (ne_of_mem_of_not_mem hv htb) hty (ne_of_mem_of_not_mem hv hyb)
      (by simp [htb]) (by simp [hyb]) (hab.mono_right sdiff_subset) ((dropB_iff G hr v).mp hd) x
    rwa [← erase_eq, insert_erase hv, erase_eq] at hh

end

theorem sufficient : Formula.SetSufficient F (C.pruned D) := by
  intro dc n G hG R t y hr hc card M x
  change Crit.Pruned C D G R at hc
  induction hc with
  | base R h =>
    obtain ⟨hty,hta,htb,hya,hyb,hab⟩ := apart hr
    rw [eval_score hr]
    refine base_case M (dc n card) hG hty hta htb hya hyb hab ?_ x
    simpa [C, Crit.HoldsSets, Mut.graphSets, roleUnion, hr.treatment, hr.outcome] using h
  | step R i v hv hd _ ih =>
    rw [removal_preserves (dc n card) hG hr i v hv hd M x]
    exact ih (removed hr i v)

end IdTheory.Discovered.Shape37

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape37.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape37.C IdTheory.Discovered.Shape37.D) :=
  IdTheory.Discovered.Shape37.sufficient

example : IdTheory.Formula.SetSufficientMixed IdTheory.Discovered.Shape37.F (IdTheory.Crit.pruned IdTheory.Discovered.Shape37.C IdTheory.Discovered.Shape37.D) :=
  IdTheory.Formula.SetSufficient.mixed IdTheory.Discovered.Shape37.sufficient

example : IdTheory.Formula.SetSufficient IdTheory.Discovered.Shape37.F IdTheory.Discovered.Shape37.C.sets :=
  IdTheory.Formula.SetSufficient.of_pruned IdTheory.Discovered.Shape37.sufficient

#print axioms IdTheory.Discovered.Shape37.sufficient
