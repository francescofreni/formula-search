import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape62

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b) (P(t | b, y) P(y | a, b)) / ((sum_{y} P(t | b, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {B} in G)) ∨ (({Y} ⊥ {A} | {B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({Y} ⊥ {A} | {B} in G) ∧ (T ∈ An(B) in G) ∧ ({Y} ⊥ {B} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [3])) (.or (.and (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.and (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.anc ⟨[], []⟩ 0 3) (.and (.dsep ⟨[], []⟩ [1] [3] [0]) (.dsep ⟨[], [0]⟩ [0] [1] []))))))
/- The test models use the same positive coefficient on each retained edge.
   We apply binary validity on several subgraphs. In particular, testing both
   G and the graph with incoming edges at the conditioning node removed
   separates the two contributions to partial covariance (sep_pc).

   The bound on the formula is strict unless the A and Y partial covariance
   vanishes (constraint). The last part shows when this bound must be attained,
   then applies sep_pc to convert that equality into d-separation. -/
noncomputable section

variable {n : ℕ} {G H : Graph (Fin n)} {r : Fin n → ℕ} {i j k t y a b : Fin n}
set_option maxHeartbeats 1000000

structure Ranked (G : Graph (Fin n)) (r : Fin n → ℕ) : Prop where
  edge : ∀ i, ∀ j ∈ G i, r j < r i
  inj : Function.Injective r

lemma Ranked.sub (R : Ranked G r) (h : H.Sub G) : Ranked H r :=
  ⟨fun i j hj => R.edge i j (h i hj),R.inj⟩

lemma Ranked.ac (R : Ranked G r) : Acyclic G := ⟨r,R.edge⟩

lemma ranked (h : Acyclic G) : ∃ r, Ranked G r := by
  obtain ⟨f,hf⟩ := h
  refine ⟨fun i => f i * n + i.val, ?_, ?_⟩
  · intro i j e
    have := Nat.mul_le_mul_right n (show f j + 1 ≤ f i from hf _ _ e)
    rw [Nat.add_mul,one_mul] at this
    omega
  · intro i j e
    dsimp at e
    apply Fin.ext
    rcases lt_trichotomy (f i) (f j) with h|h|h
    · have := Nat.mul_le_mul_right n (show f i + 1 ≤ f j from h)
      rw [Nat.add_mul,one_mul] at this
      omega
    · rw [h] at e; omega
    · have := Nat.mul_le_mul_right n (show f j + 1 ≤ f i from h)
      rw [Nat.add_mul,one_mul] at this
      omega

lemma usu (G : Graph (Fin n)) (t : Fin n) : (under G {t}).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

lemma bsu (G : Graph (Fin n)) (t : Fin n) : (bar G {t}).Sub G := by
  intro i
  unfold bar
  split
  · exact empty_subset _
  · exact Subset.rfl

inductive Path (G : Graph (Fin n)) (i : Fin n) : Fin n → Prop
| here : Path G i i
| step {j k : Fin n} : Path G i j → j ∈ G k → Path G i k

lemma Path.mono (h : Path H i j) (s : H.Sub G) : Path G i j := by
  induction h with
  | here => exact .here
  | step _ e ih => exact .step ih (s _ e)

lemma Path.rank (h : Path G i j) (R : Ranked G r) : r i ≤ r j := by
  induction h with
  | here => exact le_rfl
  | step _ e ih => exact le_trans ih (R.edge _ _ e).le

lemma Path.lt (h : Path G i j) (R : Ranked G r) (ne : i ≠ j) : r i < r j := by
  cases h with
  | here => contradiction
  | step h e => exact lt_of_le_of_lt (h.rank R) (R.edge _ _ e)

lemma Path.trans (h : Path G i j) (e : Path G j k) : Path G i k := by
  induction e with
  | here => exact h
  | step _ e ih => exact .step ih e

lemma anc_has {S : Finset (Fin n)} (h : i ∈ ancestors G S) : ∃ j ∈ S, Path G i j := by
  unfold ancestors at h
  generalize Fintype.card (Fin n) = m at h
  induction m generalizing i with
  | zero => exact ⟨i,h,.here⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply', addParents] at h
    rcases mem_union.mp h with h|h
    · exact ih h
    simp only [mem_filter, mem_univ, true_and] at h
    obtain ⟨v,hv,e⟩ := h
    obtain ⟨j,hj,p⟩ := ih hv
    exact ⟨j,hj,(Path.step .here e).trans p⟩

lemma anc_of (h : Path G i j) : i ∈ ancestors G {j} := by
  let f := addParents G
  let S := ({j} : Finset (Fin n))
  have inc (A : Finset (Fin n)) : A ⊆ f A := subset_union_left
  have key (m : ℕ) : f (f^[m] S) = f^[m] S ∨ m < (f^[m] S).card := by
    induction m with
    | zero => right; simp [S]
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      by_cases e : f (f^[m] S) = f^[m] S
      · left; rw [e,e]
      · exact Or.inr (lt_of_le_of_lt (ih.resolve_left e)
          (card_lt_card ⟨inc _,fun a => e (Subset.antisymm a (inc _))⟩))
  have fixG : addParents G (ancestors G S) = ancestors G S :=
    (key _).resolve_right (not_lt.mpr (card_le_univ _))
  have start (m : ℕ) : j ∈ f^[m] S := by
    induction m with
    | zero => exact mem_singleton_self _
    | succ m ih => rw [Function.iterate_succ_apply']; exact inc _ ih
  have aux {x z} (p : Path G x z) : z ∈ ancestors G S → x ∈ ancestors G S := by
    induction p with
    | here => exact id
    | step _ e ih =>
      intro hz
      apply ih
      rw [← fixG]
      apply mem_union_right; simp only [mem_filter, mem_univ, true_and]; exact ⟨_,hz,e⟩
  exact aux h (start _)

-- Two vertices meet if they have a common ancestor, possibly one of the vertices.
def Meet (G : Graph (Fin n)) (i j : Fin n) : Prop := ∃ v, Path G v i ∧ Path G v j

lemma Meet.symm (h : Meet G i j) : Meet G j i := by
  obtain ⟨v,x,z⟩ := h
  exact ⟨v,z,x⟩

lemma Path.only (h : Path (under G {t}) t i) : i = t := by
  induction h with
  | here => rfl
  | step _ e ih => exact False.elim ((mem_sdiff.mp e).2 (mem_singleton.mpr ih))

lemma Path.cut (p : Path G i j) (t : Fin n) :
    Path (under G {t}) i j ∨ Path (under G {t}) i t := by
  induction p with
  | here => exact .inl .here
  | @step x z _ e ih =>
    rcases ih with h|h
    · by_cases ht : x = t
      · subst x; exact .inr h
      · exact .inl (.step h (mem_sdiff.mpr ⟨e,by simpa using ht⟩))
    · exact .inr h

-- A partition of the ancestral moral graph outside the conditioning set.
lemma partition_sep {X Y Z : Finset (Fin n)} (P : Fin n → Prop)
    (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬ P i)
    (edge : ∀ i j, i ∉ Z → j ∉ Z → moralAdj G (ancestors G (X ∪ Y ∪ Z)) i j →
      (P i ↔ P j)) : DSepDir G X Y Z := by
  unfold DSepDir
  dsimp only
  apply Finset.disjoint_left.mpr
  intro j hj hj'
  apply hy j (mem_sdiff.mp hj').1
  clear hj'
  suffices P j ∧ j ∉ Z from this.1
  generalize Fintype.card (Fin n) = m at hj
  induction m generalizing j with
  | zero => exact ⟨hx _ (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩
  | succ m ih =>
    rw [Function.iterate_succ_apply',addNeighbours] at hj
    rcases mem_union.mp hj with hj|hj
    · exact ih hj
    simp only [mem_filter, mem_univ, true_and] at hj
    obtain ⟨hjz,i,hi,e⟩ := hj
    obtain ⟨hp,hn⟩ := ih hi
    exact ⟨(edge _ _ hn hjz e).mp hp,hjz⟩

lemma colored {Z : Finset (Fin n)} (P : Fin n → Prop)
    (hx : P i) (hy : ¬P j)
    (step : ∀ v w, w ∈ ancestors G ({i} ∪ {j} ∪ Z) → v ∉ Z → v ∈ G w →
      (P v ↔ P w)) : DSep G {i} {j} Z := by
  have edge : ∀ v w, v ∉ Z → w ∉ Z → moralAdj G (ancestors G ({i} ∪ {j} ∪ Z)) v w →
      (P v ↔ P w) := by
    rintro v w hv hw ⟨av,aw,e|e|⟨c,hc,vc,wc⟩⟩
    · exact (step w v av hw e).symm
    · exact step v w aw hv e
    · exact (step v c hc hv vc).trans (step w c hc hw wc).symm
  refine ⟨partition_sep P (by simpa) (by simpa) edge,
    partition_sep (fun x => ¬P x) (by simpa) (by simpa) ?_⟩
  rw [union_comm ({j} : Finset (Fin n)) {i}]
  exact fun v w hv hw e => not_congr (edge v w hv hw e)

lemma sep0 (h : ¬Meet G i j) : DSep G {i} {j} ∅ := by
  refine colored (fun v => Path G v i) .here (fun p => h ⟨_,p,.here⟩) ?_
  intro v w hw _ e
  have d : Path G v w := .step .here e
  refine ⟨fun p => ?_, d.trans⟩
  obtain ⟨z,hz,q⟩ := anc_has hw
  simp at hz
  rcases hz with rfl|rfl
  · exact q
  · exact (h ⟨_,p,d.trans q⟩).elim

-- Color the ancestors of i in the graph with outgoing edges of b removed.
-- The two disjointness hypotheses keep this color constant across every
-- moral edge outside b.
lemma sep1a (h : ¬Meet (under G {b}) i j) (l : ¬Meet (under G {b}) i b) :
    DSep G {i} {j} {b} := by
  refine colored (fun v => Path (under G {b}) v i) .here (fun p => h ⟨_,p,.here⟩) ?_
  intro v w hw vn e
  have d : Path (under G {b}) v w := .step .here (mem_sdiff.mpr ⟨e,vn⟩)
  refine ⟨fun p => ?_, d.trans⟩
  obtain ⟨z,hz,q⟩ := anc_has hw
  rcases q.cut b with q'|q'
  · simp only [mem_union,mem_singleton] at hz
    rcases hz with (rfl|rfl)|rfl
    · exact q'
    · exact (h ⟨_,p,d.trans q'⟩).elim
    · exact (l ⟨_,p,d.trans q'⟩).elim
  · exact (l ⟨_,p,d.trans q'⟩).elim

lemma sep1 (h : ¬Meet (under G {b}) i j)
    (l : ¬Meet (under G {b}) i b ∨ ¬Meet (under G {b}) j b) :
    DSep G {i} {j} {b} := by
  rcases l with l|l
  · exact sep1a h l
  · exact (sep1a (fun x => h x.symm) l).symm

-- Induction in topological order, with the latest of two indices first.
lemma pairInd (R : Ranked G r) (P : Fin n → Fin n → Prop)
    (refl : ∀ i, P i i) (sym : ∀ i j, P i j → P j i)
    (step : ∀ i j, i ≠ j → r j ≤ r i → (∀ k ∈ G i, P k j) → P i j)
    (i j : Fin n) : P i j := by
  suffices ∀ m : ℕ, ∀ i j, r i + r j < m → P i j from this _ i j (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro x z hx
    by_cases eq : x = z
    · subst x; exact refl _
    rcases le_total (r z) (r x) with h|h
    · exact step _ _ eq h fun k hk => ih _ _ (by have := R.edge _ _ hk; omega)
    · exact sym _ _ (step _ _ (Ne.symm eq) h fun k hk => ih _ _ (by have := R.edge _ _ hk; omega))

-- The bit 0 represents +1. Each conditional mean is the sum of the parent
-- signs divided by n+1, so both entries of each table are strictly positive.
abbrev Bit := Fin 2
abbrev State (n : ℕ) := Fin n → Bit
def plus (n : ℕ) : State n := fun _ => 0
def sg (u : Bit) : ℝ := if u = 0 then 1 else -1
@[simp] lemma sg0 : sg 0 = 1 := by simp [sg]
@[simp] lemma sg1 : sg 1 = -1 := by simp [sg]
@[simp] lemma sg_sq (u : Bit) : sg u * sg u = 1 := by unfold sg; split <;> norm_num
def wt (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
lemma wp (n : ℕ) : 0 < wt n := by
  exact div_pos one_pos (by have : 0 ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)

def predM (G : Graph (Fin n)) (i : Fin n) (x : State n) :=
  wt n * ∑ j ∈ G i, sg (x j)

def bin (G : Graph (Fin n)) : Model G (fun _ => Bit) where
  cpt i x u := (1 + sg u * predM G i x) / 2
  local_ i x x' e := by
    have he : predM G i x = predM G i x' :=
      congrArg (fun u : ℝ => wt n * u) (sum_congr rfl fun j hj => congrArg sg (e j hj))
    rw [he]
  pos i x v := by
    have bound : -(↑(G i).card : ℝ) ≤ ∑ j ∈ G i, sg v * sg (x j) := by
      calc
        _ = ∑ _ ∈ G i, (-1 : ℝ) := by simp
        _ ≤ _ := sum_le_sum fun j _ => by unfold sg; split_ifs <;> norm_num
    have card : ((G i).card : ℝ) ≤ n := by exact_mod_cast card_finset_fin_le (G i)
    have lt : wt n * (n : ℝ) < 1 := by
      rw [wt, div_mul_eq_mul_div, div_lt_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      linarith
    rw [← mul_sum] at bound
    unfold predM
    linarith [mul_le_mul_of_nonneg_left (show -(n : ℝ) ≤ sg v * ∑ j ∈ G i, sg (x j) by linarith)
      (wp n).le]
  norm i x := by rw [Fin.sum_univ_two,sg0,sg1]; ring

def law (G : Graph (Fin n)) (S : Finset (Fin n)) : State n → ℝ :=
  (bin G).doJoint S (plus n)

lemma law_nil (G : Graph (Fin n)) : law G ∅ = (bin G).joint :=
  Model.doJoint_empty _ _

lemma lnorm (R : Ranked G r) (S : Finset (Fin n)) : ∑ x, law G S x = 1 :=
  Model.sum_doJoint _ R.ac _ _

-- Eliminate later variables, then center the table at i.
lemma center (R : Ranked G r) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (f : State n → ℝ) (hf : ∀ x m u, r i ≤ r m → i ≠ m → f (Function.update x m u) = f x)
    (fi : ∀ x u, f (Function.update x i u) = f x) :
    ∑ x, law G S x * ((sg (x i) - predM G i x) * f x) = 0 := by
  let g := fun x : State n => (sg (x i) - predM G i x) * f x
  have key : ∀ U : Finset (Fin n), i ∈ U →
      ∑ x ∈ off U (plus n), (∏ k ∈ U, (bin G).cpt k x (x k)) * g x = 0 := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro iu
      obtain ⟨m,hm,mx⟩ := U.exists_max_image r ⟨i,iu⟩
      have im := mx i iu
      have ex (x : State n) (u : Bit) (k : Fin n) (hk : k ∈ U) :
          predM G k (Function.update x m u) = predM G k x := by
        unfold predM
        congr 1
        refine sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (show j ≠ m by
          rintro rfl; have := R.edge _ _ hj; have := mx k hk; omega)]
      have table (x : State n) (u : Bit) :
          (∏ k ∈ insert m (U.erase m), (bin G).cpt k (Function.update x m u)
            (Function.update x m u k)) =
          (1 + sg u * predM G m x) / 2 * ∏ k ∈ U.erase m, (bin G).cpt k x (x k) := by
        rw [prod_insert (notMem_erase _ _), Function.update_self]
        congr 1
        · change (1 + sg u * predM G m _) / 2 = _
          rw [ex x u m hm]
        · refine prod_congr rfl fun k hk => ?_
          rw [Function.update_of_ne (ne_of_mem_erase hk)]
          change (1 + sg (x k) * predM G k _) / 2 = _
          rw [ex x u k (mem_of_mem_erase hk)]
          rfl
      rw [← insert_erase hm, sum_off_insert (notMem_erase _ _)]
      simp only [table, Fin.sum_univ_two,sg0,sg1]
      by_cases e : i = m
      · subst m
        apply sum_eq_zero
        intro x _
        simp only [g,fi,ex _ _ i iu,Function.update_self,sg0,sg1]
        ring
      · refine Eq.trans ?_ (ih (U.erase m) (erase_ssubset hm) (mem_erase.mpr ⟨e,iu⟩))
        refine sum_congr rfl fun x _ => ?_
        simp only [g,hf _ _ _ im e,ex _ _ i iu,Function.update_of_ne e]
        ring
  have e : off (univ \ S) (plus n) = univ.filter (fun x : State n => ∀ j ∈ S, x j = plus n j) := by
    ext x; simp [off]
  specialize key (univ \ S) (by simp [hi])
  rw [e, sum_filter] at key
  simpa only [law,Model.doJoint,ite_mul,zero_mul,g] using key

lemma regress (R : Ranked G r) (S : Finset (Fin n)) (i : Fin n) (hi : i ∉ S)
    (f : State n → ℝ) (hf : ∀ x m u, r i ≤ r m → i ≠ m → f (Function.update x m u) = f x)
    (fi : ∀ x u, f (Function.update x i u) = f x) :
    ∑ x, law G S x * (sg (x i) * f x) =
    wt n * ∑ j ∈ G i, ∑ x, law G S x * (sg (x j) * f x) := by
  have h := center R S i hi f hf fi
  simp only [sub_mul,mul_sub,sum_sub_distrib] at h
  rw [sub_eq_zero.mp h,sum_comm (s := G i),mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← mul_sum,← sum_mul,predM]
  ring

-- c is the observational product moment. d is the mean sign under do(t = +1).
def c (G : Graph (Fin n)) (i j : Fin n) : ℝ :=
  ∑ x : State n, (bin G).joint x * (sg (x i) * sg (x j))

def d (G : Graph (Fin n)) (t i : Fin n) : ℝ :=
  ∑ x, law G {t} x * sg (x i)

lemma cs (G : Graph (Fin n)) (i j : Fin n) : c G i j = c G j i := by
  unfold c
  exact sum_congr rfl fun x _ => by rw [mul_comm (sg (x i))]

lemma cc (R : Ranked G r) (i : Fin n) : c G i i = 1 := by
  simpa only [c,sg_sq,mul_one,law_nil] using lnorm R ∅

lemma cr (R : Ranked G r) (ne : i ≠ j) (h : r j ≤ r i) :
    c G i j = wt n * ∑ k ∈ G i, c G k j := by
  simpa only [c,law_nil] using regress R ∅ i (notMem_empty _) (fun x => sg (x j))
    (fun x m u hm nmi => by
      rw [Function.update_of_ne (show j ≠ m by
        rintro rfl
        have hi : r i = r j := le_antisymm hm h
        exact nmi (R.inj hi))])
    (fun x u => by rw [Function.update_of_ne ne.symm])

lemma dr (R : Ranked G r) (ne : i ≠ t) :
    d G t i = wt n * ∑ j ∈ G i, d G t j := by
  simpa only [d,mul_one] using regress R {t} i (by simpa) (fun _ => 1)
    (fun _ _ _ _ _ => rfl) (fun _ _ => rfl)

lemma dd (R : Ranked G r) (t : Fin n) : d G t t = 1 := by
  refine Eq.trans ?_ (lnorm R {t})
  refine sum_congr rfl fun x _ => ?_
  by_cases e : x t = 0
  · rw [e,sg0,mul_one]
  · simp [law,Model.doJoint,plus,e]

lemma d_path (R : Ranked G r) (t i : Fin n) :
    0 ≤ d G t i ∧ (0 < d G t i ↔ Path G t i) := by
  induction i using (measure r).wf.induction with
  | h i ih =>
    by_cases e : i = t
    · subst i; rw [dd R]; exact ⟨zero_le_one,iff_of_true zero_lt_one .here⟩
    have nn (j) (hj : j ∈ G i) := (ih j (R.edge i j hj)).1
    rw [dr R e]
    refine ⟨mul_nonneg (wp _).le (sum_nonneg nn),?_,?_⟩
    · intro pos
      by_contra no
      have z := sum_eq_zero (s := G i) (f := d G t) fun j hj =>
        le_antisymm (le_of_not_gt fun h => no (.step ((ih j (R.edge i j hj)).2.mp h) hj)) (nn j hj)
      rw [z,mul_zero] at pos
      exact lt_irrefl _ pos
    · intro p
      cases p with
      | here => contradiction
      | step p e => exact mul_pos (wp _) (sum_pos' nn ⟨_,e,(ih _ (R.edge _ _ e)).2.mpr p⟩)

lemma dz (R : Ranked G r) (p : ¬Path G t i) : d G t i = 0 :=
  le_antisymm (le_of_not_gt (fun h => p ((d_path R _ _).2.mp h))) (d_path R _ _).1

lemma jp (G : Graph (Fin n)) (x : State n) : 0 < (bin G).joint x :=
  prod_pos fun i _ => (bin G).pos i x (x i)

lemma jnorm (R : Ranked G r) : ∑ x, (bin G).joint x = 1 := by
  simpa only [law_nil] using lnorm R ∅

lemma clt (R : Ranked G r) (ne : i ≠ j) : c G i j < 1 := by
  refine lt_of_lt_of_eq ?_ (jnorm R)
  apply sum_lt_sum
  · intro x _
    exact mul_le_of_le_one_right (jp G x).le (by unfold sg; split_ifs <;> norm_num)
  · let x := Function.update (plus n) j 1
    refine ⟨x,mem_univ _,mul_lt_of_lt_one_right (jp G x) ?_⟩
    simp [x,Function.update_of_ne ne,plus]

-- The residuals are X_i - d(t,i) X_t. Their product moment obeys the same
-- recursion as c away from t and vanishes at t. This gives rsupp by induction.
def res (G : Graph (Fin n)) (t i j : Fin n) : ℝ :=
  c G i j - d G t i * c G t j - d G t j * c G t i + d G t i * d G t j

lemma rs (G : Graph (Fin n)) (t i j : Fin n) : res G t i j = res G t j i := by
  unfold res; rw [cs G i j]; ring

lemma rt (R : Ranked G r) (t j : Fin n) : res G t t j = 0 := by
  unfold res; rw [dd R,cc R]; ring

lemma rr (R : Ranked G r) (ne : i ≠ j) (h : r j ≤ r i) (it : i ≠ t) :
    res G t i j = wt n * ∑ k ∈ G i, res G t k j := by
  unfold res
  rw [cr R ne h,dr R it]
  by_cases u : r t ≤ r i
  · rw [cs G t i,cr R it u]
    simp only [cs G t, sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_mul]
    ring
  · have z := dz R (t := t) (i := j) (fun p => u (le_trans (p.rank R) h))
    simp only [z,zero_mul,mul_zero,sub_zero,add_zero,sum_sub_distrib,← sum_mul]
    ring

lemma meet_step (R : Ranked G r) (ne : i ≠ j) (h : r j ≤ r i) :
    Meet G i j ↔ ∃ k ∈ G i, Meet G k j := by
  constructor
  · rintro ⟨v,p,q⟩
    cases p with
    | here => exact (not_lt_of_ge h (q.lt R ne)).elim
    | step p e => exact ⟨_,e,_,p,q⟩
  · rintro ⟨k,e,v,p,q⟩
    exact ⟨_,.step p e,q⟩

lemma support_sum {s : Finset (Fin n)} {f : Fin n → ℝ} {p : Fin n → Prop}
    (ih : ∀ k ∈ s, 0 ≤ f k ∧ (0 < f k ↔ p k)) :
    0 ≤ wt n * ∑ k ∈ s, f k ∧ (0 < wt n * ∑ k ∈ s, f k ↔ ∃ k ∈ s, p k) := by
  have nn (k) (hk : k ∈ s) := (ih k hk).1
  refine ⟨mul_nonneg (wp _).le (sum_nonneg nn),?_,?_⟩
  · intro pos
    by_contra no
    have z := sum_eq_zero (s := s) (f := f) fun k hk =>
      le_antisymm (le_of_not_gt fun h => no ⟨k,hk,(ih _ hk).2.mp h⟩) (nn k hk)
    rw [z,mul_zero] at pos
    exact lt_irrefl _ pos
  · rintro ⟨k,hk,e⟩
    exact mul_pos (wp _) (sum_pos' nn ⟨_,hk,(ih _ hk).2.mpr e⟩)

lemma csupp (R : Ranked G r) (i j : Fin n) : 0 ≤ c G i j ∧ (0 < c G i j ↔ Meet G i j) := by
  refine pairInd R (fun i j => 0 ≤ c G i j ∧ (0 < c G i j ↔ Meet G i j)) ?_ ?_ ?_ i j
  · intro i
    rw [cc R]
    exact ⟨zero_le_one,iff_of_true zero_lt_one ⟨_,.here,.here⟩⟩
  · intro i j h
    rw [cs G j i,show Meet G j i ↔ Meet G i j from ⟨Meet.symm,Meet.symm⟩]
    exact h
  · intro i j ne h ih
    rw [cr R ne h,meet_step R ne h]
    exact support_sum ih

lemma rsupp (R : Ranked G r) (t i j : Fin n) :
    0 ≤ res G t i j ∧ (0 < res G t i j ↔ i ≠ t ∧ j ≠ t ∧ Meet (under G {t}) i j) := by
  refine pairInd R (fun i j => 0 ≤ res G t i j ∧
    (0 < res G t i j ↔ i ≠ t ∧ j ≠ t ∧ Meet (under G {t}) i j)) ?_ ?_ ?_ i j
  · intro i
    by_cases e : i = t
    · subst i; simp [rt R]
    have pos : 0 < res G t i i := by
      unfold res; rw [cc R]
      have lt := clt R (Ne.symm e)
      have nn := (csupp R t i).1
      nlinarith [sq_nonneg (d G t i - c G t i),mul_pos (sub_pos.mpr lt) (show 0 < 1 + c G t i by linarith)]
    exact ⟨pos.le,iff_of_true pos ⟨e,e,_,.here,.here⟩⟩
  · intro i j h
    rw [rs G t j i,show Meet (under G {t}) j i ↔ Meet (under G {t}) i j from ⟨Meet.symm,Meet.symm⟩]
    exact ⟨h.1,h.2.trans ⟨fun u => ⟨u.2.1,u.1,u.2.2⟩,fun u => ⟨u.2.1,u.1,u.2.2⟩⟩⟩
  · intro i j ne h ih
    by_cases it : i = t
    · subst i; simp [rt R]
    by_cases jt : j = t
    · subst j; rw [rs]; simp [rt R]
    rw [rr R ne h it,meet_step (R.sub (usu G t)) ne h]
    have aux := support_sum ih
    simp only [under,mem_sdiff,mem_singleton,it,jt,ne_eq,not_false_eq_true,true_and,
      and_assoc] at aux ⊢
    exact aux

-- If one endpoint is a nondescendant, the residual moment equals the
-- correlation obtained by removing the outgoing edges of t.
lemma res_eq (R : Ranked G r) (t i j : Fin n) (it : i ≠ t) (jt : j ≠ t)
    (h : ¬Path G t i ∨ ¬Path G t j) : res G t i j = c (under G {t}) i j := by
  refine pairInd R (fun i j => i ≠ t → j ≠ t → (¬Path G t i ∨ ¬Path G t j) →
    res G t i j = c (under G {t}) i j) ?_ ?_ ?_ i j it jt h
  · intro i _ _ h
    have z := dz R (or_self_iff.mp h)
    simp [res,z,cc R,cc (R.sub (usu G t))]
  · intro i j ih jt it h
    rw [rs,cs]; exact ih it jt h.symm
  · intro i j ne h ih it jt e
    rw [rr R ne h it,cr (R.sub (usu G t)) ne h]
    congr 1
    have sub : under G {t} i ⊆ G i := usu G t i
    refine Eq.trans (sum_subset sub (f := fun k => res G t k j) ?_).symm ?_
    · intro k hk no
      have eq : k = t := by
        by_contra a; exact no (mem_sdiff.mpr ⟨hk,by simpa using a⟩)
      rw [eq, rt R]
    · refine sum_congr rfl fun k hk => ?_
      have hh := mem_sdiff.mp hk
      exact ih _ hh.1 (by simpa using hh.2) jt
        (e.imp_left fun a p => a (.step p hh.1))

-- The correlation with t splits into a contribution from paths out of t
-- and the correlation in the graph with those edges removed.
lemma diff (R : Ranked G r) (it : i ≠ t) :
    c G t i = c (under G {t}) t i + d G t i := by
  induction i using (measure r).wf.induction with
  | h i ih =>
    by_cases h : r i ≤ r t
    · have ni : ¬Path G t i := fun p => not_lt_of_ge h (p.lt R (Ne.symm it))
      rw [dz R ni,add_zero,cr R (Ne.symm it) h,cr (R.sub (usu G t)) (Ne.symm it) h]
      have e : under G {t} t = G t := by
        ext x
        simp only [under,mem_sdiff,mem_singleton,and_iff_left_iff_imp]
        intro hx eq; subst x; exact lt_irrefl _ (R.edge _ _ hx)
      rw [e]
      congr 1
      refine sum_congr rfl fun k hk => ?_
      have nk : ¬Path G t k := fun p => not_lt_of_ge (p.rank R) (R.edge _ _ hk)
      have he := res_eq R t k i (by rintro rfl; exact nk .here) it (.inl nk)
      simpa [res,dz R ni,dz R nk] using he
    · have u := le_of_not_ge h
      rw [cs G, cs (under G {t}), cr R it u,cr (R.sub (usu G t)) it u, dr R it, ← mul_add]
      congr 1
      have eq : ∑ k ∈ G i, (c G k t - d G t k) = ∑ k ∈ under G {t} i, c (under G {t}) k t := by
        refine Eq.trans (sum_subset (usu G t i) (f := fun k => c G k t - d G t k) ?_).symm ?_
        · intro k hk no
          have e : k = t := by
            by_contra a; exact no (mem_sdiff.mpr ⟨hk,by simpa using a⟩)
          rw [e,cc R,dd R,sub_self]
        · refine sum_congr rfl fun k hk => ?_
          have hh := mem_sdiff.mp hk
          rw [cs G k,cs (under G {t}) k,ih k (R.edge _ _ hh.1) (by simpa using hh.2),add_sub_cancel_right]
      rw [sum_sub_distrib] at eq
      exact sub_eq_iff_eq_add.mp eq

lemma cz (R : Ranked G r) (h : ¬Meet G i j) : c G i j = 0 :=
  le_antisymm (le_of_not_gt fun p => h ((csupp R _ _).2.mp p)) (csupp R _ _).1

lemma cut_bar (G : Graph (Fin n)) (t i : Fin n) (ne : i ≠ t) :
    ¬Meet (under (bar G {t}) {t}) t i := by
  rintro ⟨v,p,q⟩
  cases p with
  | here => exact ne q.only
  | step _ e => simp [under,bar] at e

lemma rand (R : Ranked G r) (it : i ≠ t) :
    c (bar G {t}) t i = d (bar G {t}) t i := by
  have rb := R.sub (bsu G t)
  rw [diff rb it,cz (rb.sub (usu _ _)) (cut_bar _ _ _ it),zero_add]

def pc (G : Graph (Fin n)) (i j b : Fin n) := c G i j - c G b i * c G b j

lemma decomp (G : Graph (Fin n)) (i j b : Fin n) :
    pc G i j b = res G b i j - (c G b i - d G b i) * (c G b j - d G b j) := by
  unfold pc res; ring

lemma keep_bar (p : Path (under G {t}) i j) (jt : j ≠ t) :
    Path (under (bar G {t}) {t}) i j := by
  induction p with
  | here => exact .here
  | @step x z p e ih =>
    exact .step (ih (by simpa using (mem_sdiff.mp e).2))
      (by simpa [under,bar,jt] using e)

lemma noMeet (R : Ranked G r) (it : i ≠ t) (jt : j ≠ t)
    (z : pc (bar G {t}) i j t ≤ 0) : ¬ Meet (under G {t}) i j := by
  rintro ⟨v,p,q⟩
  rw [decomp,rand R it,sub_self,zero_mul,sub_zero] at z
  exact not_lt_of_ge z ((rsupp (R.sub (bsu _ _)) t i j).2.mpr
    ⟨it,jt,v,keep_bar p it,keep_bar q jt⟩)

lemma rzero (R : Ranked G r) (h : ¬Meet (under G {t}) i j) : res G t i j = 0 :=
  le_antisymm (le_of_not_gt fun p => h (((rsupp R _ _ _).2.mp p).2.2)) (rsupp R _ _ _).1

-- After removing the incoming edges of t, zero partial covariance excludes
-- a common ancestor avoiding t. In G the remaining product in decomp must
-- then vanish, excluding a connection opened by conditioning on t.
lemma sep_pc (R : Ranked G r) (it : i ≠ t) (jt : j ≠ t)
    (z : pc G i j t = 0) (w : pc (bar G {t}) i j t = 0) : DSep G {i} {j} {t} := by
  have h := noMeet R it jt w.le
  refine sep1 h ?_
  rw [decomp,rzero R h,diff R it,diff R jt, add_sub_cancel_right,add_sub_cancel_right,
    zero_sub, neg_eq_zero,mul_eq_zero] at z
  have u := R.sub (usu G t)
  exact z.imp (fun e m => (ne_of_gt ((csupp u _ _).2.mpr m.symm)) e)
    (fun e m => (ne_of_gt ((csupp u _ _).2.mpr m.symm)) e)

-- Global sign reversal preserves the observational law. Pairing a pattern
-- with its reversal expresses margins of up to three signs in terms of c.
lemma bit_cases (u : Bit) : u = 0 ∨ u = 1 := by revert u; decide
lemma revsg (u : Bit) : sg u.rev = -sg u := by
  rcases bit_cases u with rfl|rfl <;> norm_num [sg,Fin.rev]

def flipS (x : State n) : State n := fun i => (x i).rev

lemma fl (G : Graph (Fin n)) (x : State n) : (bin G).joint (flipS x) = (bin G).joint x := by
  apply prod_congr rfl
  intro i _
  simp [bin,flipS,predM,revsg,sum_neg_distrib]

lemma flip_marg (G : Graph (Fin n)) (S : Finset (Fin n)) (z : State n) :
    marg (bin G).joint S z = marg (bin G).joint S (flipS z) := by
  unfold marg
  refine sum_nbij' flipS flipS ?_ ?_ ?_ ?_ (fun x _ => (fl G x).symm)
  · simp only [mem_filter,mem_univ,true_and]
    intro x h i hi
    simp [flipS,h _ hi]
  · simp only [mem_filter,mem_univ,true_and]
    intro x h i hi
    simp [flipS,h _ hi]
  · intro x _; funext i; simp [flipS]
  · intro x _; funext i; simp [flipS]

def hit (u v : Bit) := if u = v then (1 : ℝ) else 0

lemma hiteq (u v : Bit) : hit u v = (1 + sg u * sg v) / 2 := by
  rcases bit_cases u with rfl|rfl <;> rcases bit_cases v with rfl|rfl <;> norm_num [hit]

lemma hitflip (u v : Bit) : hit u v + hit u v.rev = 1 := by
  rw [hiteq,hiteq,revsg]; ring

lemma hit2 (u v x z : Bit) :
    hit u x * hit v z + hit u x.rev * hit v z.rev =
    (1 + sg x * sg z * (sg u * sg v)) / 2 := by
  simp only [hiteq,revsg]; ring

lemma hit3 (u v w x z s : Bit) :
    hit u x * hit v z * hit w s + hit u x.rev * hit v z.rev * hit w s.rev =
    (1 + sg x * sg z * (sg u * sg v) + sg x * sg s * (sg u * sg w) +
       sg z * sg s * (sg v * sg w)) / 4 := by
  simp only [hiteq,revsg]; ring

lemma m1 (R : Ranked G r) (i : Fin n) (z : State n) :
    marg (bin G).joint {i} z = 1/2 := by
  have e (w : State n) : marg (bin G).joint {i} w =
      ∑ x : State n, (bin G).joint x * hit (x i) (w i) := by
    simp [marg,sum_filter,hit]
  have h := flip_marg G {i} z
  rw [e,e] at h
  have g : (∑ x : State n, (bin G).joint x * hit (x i) (z i)) +
      (∑ x : State n, (bin G).joint x * hit (x i) (flipS z i)) = 1 := by
    rw [← sum_add_distrib]
    simpa only [← mul_add,flipS,hitflip,mul_one] using
      (show (∑ x : State n, (bin G).joint x * (hit (x i) (z i) + hit (x i) (z i).rev)) = 1 by
        simp only [hitflip,mul_one,jnorm R])
  rw [e]
  linarith

lemma m2 (R : Ranked G r) (i j : Fin n) (z : State n) :
    marg (bin G).joint {i,j} z = (1 + sg (z i) * sg (z j) * c G i j)/4 := by
  have e (w : State n) : marg (bin G).joint {i,j} w =
      ∑ x : State n, (bin G).joint x * (hit (x i) (w i) * hit (x j) (w j)) := by
    simp [marg,sum_filter,hit,ite_and]
    exact sum_congr rfl fun x _ => by split_ifs <;> rfl
  have g : marg (bin G).joint {i,j} z + marg (bin G).joint {i,j} (flipS z) =
      (1 + sg (z i) * sg (z j) * c G i j)/2 := by
    rw [e,e,← sum_add_distrib]
    simp only [← mul_add,flipS,hit2]
    simp only [mul_div_assoc',mul_add,mul_one,← sum_div,sum_add_distrib,jnorm R]
    rw [c,mul_sum]
    congr 2
    exact sum_congr rfl fun x _ => by ring
  linarith [flip_marg G {i,j} z]

lemma m3 (R : Ranked G r) (i j b : Fin n) (z : State n) :
    marg (bin G).joint {i,j,b} z =
    (1 + sg (z i) * sg (z j) * c G i j + sg (z i) * sg (z b) * c G i b +
       sg (z j) * sg (z b) * c G j b)/8 := by
  have e (w : State n) : marg (bin G).joint {i,j,b} w =
      ∑ x : State n, (bin G).joint x *
        (hit (x i) (w i) * hit (x j) (w j) * hit (x b) (w b)) := by
    simp [marg,sum_filter,hit,ite_and]
    exact sum_congr rfl fun x _ => by split_ifs <;> rfl
  have g : marg (bin G).joint {i,j,b} z + marg (bin G).joint {i,j,b} (flipS z) =
      (1 + sg (z i) * sg (z j) * c G i j + sg (z i) * sg (z b) * c G i b +
       sg (z j) * sg (z b) * c G j b)/4 := by
    rw [e,e,← sum_add_distrib]
    simp only [← mul_add,flipS,hit3]
    have eq (u v : Fin n) (a : ℝ) :
        ∑ x : State n, (bin G).joint x * (a * (sg (x u) * sg (x v))) = a * c G u v := by
      rw [c,mul_sum]; exact sum_congr rfl fun x _ => by ring
    simp only [mul_div_assoc',mul_add,mul_one,← sum_div,sum_add_distrib,jnorm R,eq]
  linarith [flip_marg G {i,j,b} z]

def xb (b : Fin n) (v : Bit) := Function.update (plus n) b v
def xj (j b : Fin n) (v u : Bit) := Function.update (xb b v) j u

-- q and K give the probability of sign +1 at i conditional on b alone
-- and on the pair (j,b), respectively.
def q (G : Graph (Fin n)) (i b : Fin n) (v : Bit) :=
  (1 + sg v * c G b i)/2
def K (G : Graph (Fin n)) (i j b : Fin n) (v u : Bit) :=
  cond (bin G).joint {i} {j,b} (xj j b v u)

lemma mp (G : Graph (Fin n)) (S : Finset (Fin n)) (z : State n) :
    0 < marg (bin G).joint S z := marg_pos (fun x => (jp G x).le) S (jp G z)

lemma cp (G : Graph (Fin n)) (i : Fin n) (S : Finset (Fin n)) (z : State n) :
    0 < cond (bin G).joint {i} S z := div_pos (mp _ _ _) (mp _ _ _)

lemma qeq (R : Ranked G r) (ib : i ≠ b) (v : Bit) :
    cond (bin G).joint {i} {b} (xb b v) = q G i b v := by
  simp only [cond,← insert_eq,m2 R,m1 R,xb,Function.update_self,Function.update_of_ne ib,
    plus,sg0,q,cs G i b]
  ring

lemma condPair (R : Ranked G r) (ib : i ≠ b) (v : Bit) :
    cond (bin G).joint {i} {b} (xj i b v 0) = q G i b v ∧
    cond (bin G).joint {i} {b} (xj i b v 1) = 1-q G i b v := by
  simp only [cond,← insert_eq,m2 R,m1 R,xj,Function.update_self,Function.update_of_ne ib.symm,
    xb,sg0,sg1,q,cs G i b]
  constructor <;> ring

def UnitI (u : ℝ) := 0 < u ∧ u < 1

lemma qi (R : Ranked G r) (ib : i ≠ b) (v : Bit) : UnitI (q G i b v) := by
  obtain ⟨e,f⟩ := condPair R ib v
  have h := cp G i {b} (xj i b v 1)
  rw [f] at h
  exact ⟨e ▸ cp G i {b} (xj i b v 0),by linarith⟩

lemma Kpos (G : Graph (Fin n)) (i j b : Fin n) (v u : Bit) :
    0 < K G i j b v u := cp _ _ _ _

lemma mix (R : Ranked G r) (ij : i ≠ j) (ib : i ≠ b) (jb : j ≠ b) (v : Bit) :
    K G i j b v 0 * q G j b v + K G i j b v 1 * (1-q G j b v) = q G i b v := by
  have h := cond_total (bin G).joint (D := {b}) (w := j) (by simpa using jb)
    ij (xb b v) (fun _ => mp _ _ _)
  rw [Fin.sum_univ_two,qeq R ib] at h
  obtain ⟨e,f⟩ := condPair R jb v
  unfold xj at e f
  rw [e,f] at h
  unfold K xj
  linarith

lemma ki (G : Graph (Fin n)) (ij : i ≠ j) (ib : i ≠ b) (v u : Bit) :
    UnitI (K G i j b v u) := by
  have h := sum_cond_one (bin G).joint (v := i) (C := {j,b}) (by simp [ij,ib])
    (xj j b v u) (mp _ _ _)
  rw [Fin.sum_univ_two] at h
  have e : Function.update (xj j b v u) i 0 = xj j b v u := by
    have hz : xj j b v u i = 0 := by simp [xj,xb,plus,ij,ib]
    exact hz ▸ Function.update_eq_self i (xj j b v u)
  rw [e] at h
  exact ⟨Kpos _ _ _ _ _ _,by unfold K; linarith [cp G i {j,b} (Function.update (xj j b v u) i 1)]⟩

lemma pc_id (R : Ranked G r) (ij : i ≠ j) (ib : i ≠ b) (jb : j ≠ b) (v : Bit) :
    K G i j b v 0 * q G j b v = q G i b v * q G j b v + pc G i j b / 4 := by
  have e := cond_mul_cond (bin G).joint j i {b} (xj j b v 0) (mp _ _ _).ne'
  rw [(condPair R jb v).1, m1 R,m3 R] at e
  rw [mul_comm,K,e]
  simp only [xj,xb,plus,Function.update_self,Function.update_of_ne ij,Function.update_of_ne ib,
    Function.update_of_ne jb.symm,sg0,q,pc,cs G i b,cs G j b]
  rcases bit_cases v with rfl|rfl <;> simp only [sg0,sg1] <;> ring

lemma sign_id (R : Ranked G r) (ij : i ≠ j) (ib : i ≠ b) (jb : j ≠ b) (v : Bit) :
    (K G i j b v 0 - K G i j b v 1) * (4*q G j b v*(1-q G j b v)) = pc G i j b := by
  have e := congrArg (fun x => x * q G j b v) (mix R ij ib jb v)
  linarith only [e,pc_id R ij ib jb v]

-- For one value of b, l and m are the treatment likelihoods at the two
-- outcome values. The normalized factor sends u to tilt l m u.
def den (l m u : ℝ) := l*u + m*(1-u)
def tilt (l m u : ℝ) := l*u / den l m u
def avg (w u v : ℝ) := u*w + v*(1-w)
def value (l m w u v : ℝ) := avg w (tilt l m u) (tilt l m v)

variable {l m w u v p : ℝ}

lemma denpos (hl : 0 < l) (hm : 0 < m) (hu : UnitI u) : 0 < den l m u :=
  add_pos (mul_pos hl hu.1) (mul_pos hm (sub_pos.mpr hu.2))

lemma tilt_eq (hl : 0 < l) (hm : 0 < m) (hu : UnitI u) :
    tilt l m u * den l m u = l*u :=
  div_mul_cancel₀ _ (denpos hl hm hu).ne'

lemma shift (hl : 0 < l) (hm : 0 < m) (hu : UnitI u) :
    (tilt l m u - u) * den l m u = (l-m) * (u * (1-u)) := by
  rw [sub_mul,tilt_eq hl hm hu,den]
  ring

lemma up (hl : 0 < l) (hm : 0 < m) (hu : UnitI u) (e : m < l) : u < tilt l m u := by
  apply sub_pos.mp
  apply lt_of_mul_lt_mul_right _ (denpos hl hm hu).le
  rw [zero_mul,shift hl hm hu]
  exact mul_pos (sub_pos.mpr e) (mul_pos hu.1 (sub_pos.mpr hu.2))

lemma down (hl : 0 < l) (hm : 0 < m) (hu : UnitI u) (e : l < m) : tilt l m u < u := by
  apply sub_neg.mp
  apply lt_of_mul_lt_mul_right _ (denpos hl hm hu).le
  rw [zero_mul,shift hl hm hu]
  exact mul_neg_of_neg_of_pos (sub_neg.mpr e) (mul_pos hu.1 (sub_pos.mpr hu.2))

lemma flat (hl : 0 < l) (hu : UnitI u) : tilt l l u = u := by
  apply sub_eq_zero.mp
  exact (mul_eq_zero.mp ((shift hl hl hu).trans (by ring))).resolve_right (denpos hl hl hu).ne'

lemma avg_lt (hw : UnitI w) {x z : ℝ} (h : u < x) (e : v < z) :
    avg w u v < avg w x z :=
  add_lt_add (mul_lt_mul_of_pos_right h hw.1) (mul_lt_mul_of_pos_right e (sub_pos.mpr hw.2))

-- The tangent bound for tilt has a quadratic remainder after clearing
-- the positive denominators. This also proves the strict equality condition.
def gap (l m p u : ℝ) :=
  (u-p) * (l*m) - (tilt l m u - tilt l m p) * (den l m p)^2

lemma remainder_eq (hl : 0 < l) (hm : 0 < m) (hp : UnitI p) (hu : UnitI u) :
    gap l m p u * den l m u = (l*m*(l-m))*(u-p)^2 := by
  have eq : (tilt l m u - tilt l m p) * den l m p * den l m u = (u-p) * (l*m) := by
    calc
      _ = tilt l m u * den l m u * den l m p - tilt l m p * den l m p * den l m u := by ring
      _ = _ := by rw [tilt_eq hl hm hu,tilt_eq hl hm hp,den,den]; ring
  calc
    _ = (u-p) * (l*m) * den l m u -
        ((tilt l m u - tilt l m p) * den l m p * den l m u) * den l m p := by unfold gap; ring
    _ = _ := by rw [eq,den,den]; ring

lemma gap_nn (hm : 0 < m) (e : m < l) (hp : UnitI p) (hu : UnitI u) :
    0 ≤ gap l m p u := by
  have hl := hm.trans e
  apply le_of_mul_le_mul_right _ (denpos hl hm hu)
  rw [zero_mul,remainder_eq hl hm hp hu]
  exact mul_nonneg (mul_pos (mul_pos hl hm) (sub_pos.mpr e)).le (sq_nonneg _)

lemma jensen (hm : 0 < m) (e : m < l) (hp : UnitI p) (hw : UnitI w)
    (hu : UnitI u) (hv : UnitI v) (mixeq : avg w u v = p) :
    value l m w u v ≤ tilt l m p ∧ (value l m w u v = tilt l m p → u = p) := by
  have hl := hm.trans e
  have gu := gap_nn hm e hp hu
  have gv := gap_nn hm e hp hv
  have eq : (tilt l m p - value l m w u v) * (den l m p)^2 =
      gap l m p u * w + gap l m p v * (1-w) := by
    have h := congrArg (fun a => a * (l*m)) mixeq
    unfold gap value avg
    unfold avg at h
    linarith only [h]
  have h₁ := mul_nonneg gu hw.1.le
  have h₂ := mul_nonneg gv (sub_nonneg.mpr hw.2.le)
  constructor
  · apply sub_nonneg.mp
    apply le_of_mul_le_mul_right _ (pow_pos (denpos hl hm hp) 2)
    rw [zero_mul,eq]
    exact add_nonneg h₁ h₂
  · intro same
    rw [same,sub_self,zero_mul] at eq
    have g0 : gap l m p u = 0 :=
      (mul_eq_zero.mp (show gap l m p u * w = 0 by linarith only [eq,h₁,h₂])).resolve_right hw.1.ne'
    have f := remainder_eq hl hm hp hu
    rw [g0,zero_mul] at f
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp f.symm).resolve_left
      (mul_pos (mul_pos hl hm) (sub_pos.mpr e)).ne'))

-- Evaluate F at all plus signs. Each value of B contributes half its score.
def form (t y a b : Fin n) : Formula (Fin n) :=
  .sum {a,b} (.mul (.prob a {b}) (.mul (.prob b ∅)
    (.div (.mul (.prob t {y,b}) (.prob y {a,b}))
      (.sum {y} (.mul (.prob t {y,b}) (.prob y {a,b}))))))

def score (G : Graph (Fin n)) (t y a b : Fin n) (v : Bit) :=
  value (K G t y b v 0) (K G t y b v 1) (q G a b v) (K G y a b v 0) (K G y a b v 1)

structure Dist (t y a b : Fin n) : Prop where
  ty : t ≠ y
  ta : t ≠ a
  tb : t ≠ b
  ya : y ≠ a
  yb : y ≠ b
  ab : a ≠ b

lemma keq (D : Dist t y a b) (G : Graph (Fin n)) (v u w : Bit) :
    cond (bin G).joint {t} {y,b} (Function.update (xj a b v u) y w) = K G t y b v w := by
  apply cond_congr
  intro i hi
  simp only [mem_union,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl
  · simp [xj,D.ty,D.ta]
  · simp [xj]
  · simp [xj,D.yb.symm,D.ab.symm]

lemma eval_form (R : Ranked G r) (D : Dist t y a b) :
    (form t y a b).eval (bin G).joint (plus n) =
      score G t y a b 0 / 2 + score G t y a b 1 / 2 := by
  let P := (bin G).joint
  let L := K G t y b
  let U := K G y a b
  have same (v u : Bit) : Function.update (xj a b v u) y 0 = xj a b v u := by
    have hz : xj a b v u y = 0 := by simp [xj,xb,plus,D.ya,D.yb]
    exact hz ▸ Function.update_eq_self y (xj a b v u)
  have one (v u : Bit) : cond P {y} {a,b} (Function.update (xj a b v u) y 1) = 1-U v u := by
    have h := sum_cond_one P (v := y) (C := {a,b}) (by simp [D.ya,D.yb])
      (xj a b v u) (mp _ _ _)
    rw [Fin.sum_univ_two,same] at h
    change U v u + _ = 1 at h
    linarith
  have kt (v u : Bit) : cond P {t} {y,b} (xj a b v u) = L v 0 := by
    have h := keq D G v u 0
    rw [same] at h
    exact h
  have sub (v u : Bit) :
      (Formula.sum {y} (.mul (.prob t {y,b}) (.prob y {a,b}))).eval P (xj a b v u) =
      den (L v 0) (L v 1) (U v u) := by
    rw [Formula.eval_sum]
    change ∑ z ∈ off (insert y ∅) (xj a b v u), _ = _
    rw [sum_off_insert (notMem_empty _),off_empty,sum_singleton,Fin.sum_univ_two]
    simp only [Formula.eval_mul,Formula.eval_prob,same,one,kt]
    rw [show cond P {t} {y,b} (Function.update (xj a b v u) y 1) = L v 1 from keq D G v u 1]
    rfl
  have half (z : State n) : cond P {b} ∅ z = 1/2 := by
    simp only [P,cond,union_empty,m1 R,marg_empty,jnorm R,div_one]
  unfold form
  rw [Formula.eval_sum]
  change ∑ z ∈ off (insert a (insert b ∅)) (plus n), _ = _
  rw [sum_off_insert (show a ∉ insert b ∅ by simp [D.ab]),sum_off_insert (notMem_empty _),
    off_empty,sum_singleton]
  change ∑ v : Bit, ∑ u : Bit, Formula.eval P _ (xj a b v u) = _
  have eq (v : Bit) : ∑ u : Bit,
      cond P {a} {b} (xj a b v u) *
       (1/2 * (L v 0 * cond P {y} {a,b} (xj a b v u) / den (L v 0) (L v 1) (U v u))) =
      score G t y a b v / 2 := by
    rw [Fin.sum_univ_two]
    obtain ⟨e,f⟩ := condPair R D.ab v
    change cond P _ _ _ = _ at e f
    rw [e,f]
    change q G a b v * (1/2 * tilt (L v 0) (L v 1) (U v 0)) +
      (1-q G a b v) * (1/2 * tilt (L v 0) (L v 1) (U v 1)) =
      value (L v 0) (L v 1) (q G a b v) (U v 0) (U v 1) / 2
    unfold value avg; ring
  simp only [Formula.eval_mul,Formula.eval_div,Formula.eval_prob,sub,half,kt,eq]
  rw [Fin.sum_univ_two]

lemma effect_mean (R : Ranked G r) (t y : Fin n) :
    (bin G).effect t y (plus n) = (1+d G t y)/2 := by
  have h : (bin G).effect t y (plus n) =
      ∑ x : State n, law G {t} x * ((1+sg (x y))/2) := by
    simp only [Model.effect,marg,sum_filter,mem_singleton,forall_eq,plus]
    refine sum_congr rfl fun x _ => ?_
    rcases bit_cases (x y) with h|h <;> norm_num [h,law,plus]
  rw [h]
  simp only [mul_div_assoc',mul_add,mul_one,← sum_div,sum_add_distrib,lnorm R,d]

def OK (G : Graph (Fin n)) (t y a b : Fin n) :=
  Formula.Valid G (fun _ => Bit) (form t y a b) t y

lemma OK.sub (V : OK G t y a b) (s : H.Sub G) : OK H t y a b :=
  Formula.Valid.anti s V

lemma scores (R : Ranked G r) (D : Dist t y a b) (V : OK G t y a b) :
    score G t y a b 0 + score G t y a b 1 = 1 + d G t y := by
  have e := V (bin G) (plus n)
  rw [eval_form R D,effect_mean R] at e
  linarith

lemma qs (G : Graph (Fin n)) (y b : Fin n) : q G y b 0 + q G y b 1 = 1 := by
  simp only [q,sg0,sg1]; ring

lemma score_sign (R : Ranked G r) (D : Dist t y a b) (v : Bit) :
    (0 < pc G t y b → q G y b v < score G t y a b v) ∧
    (pc G t y b < 0 → score G t y a b v < q G y b v) ∧
    (pc G t y b = 0 → score G t y a b v = q G y b v) := by
  have hl := Kpos G t y b v 0
  have hm := Kpos G t y b v 1
  have hu := ki G D.ya D.yb v 0
  have hv := ki G D.ya D.yb v 1
  have hw := qi R D.ab v
  have hp := qi R D.yb v
  have hh : 0 < 4*q G y b v*(1-q G y b v) :=
    mul_pos (mul_pos (by norm_num) hp.1) (sub_pos.mpr hp.2)
  have e : avg (q G a b v) (K G y a b v 0) (K G y a b v 1) = q G y b v :=
    mix R D.ya D.yb D.ab v
  rw [← sign_id R D.ty D.tb D.yb v,← e]
  rw [← e] at hh
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have g := sub_pos.mp (pos_of_mul_pos_left h hh.le)
    exact avg_lt hw (up hl hm hu g) (up hl hm hv g)
  · have g := sub_neg.mp (neg_of_mul_neg_left h hh.le)
    exact avg_lt hw (down hl hm hu g) (down hl hm hv g)
  · have g := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hh.ne')
    unfold score value
    rw [g,flat hm hu,flat hm hv]

-- Averaging over A preserves the direction of the shift from q. Validity
-- therefore constrains the sign of the partial covariance.
lemma forced (R : Ranked G r) (D : Dist t y a b) (V : OK G t y a b) :
    (d G t y = 0 → pc G t y b = 0) ∧ (0 < d G t y → 0 < pc G t y b) := by
  have e := scores R D V
  have h := score_sign R D (0 : Bit)
  have k := score_sign R D (1 : Bit)
  rcases lt_trichotomy 0 (pc G t y b) with u|u|u
  · exact ⟨fun z => by linarith [h.1 u,k.1 u,qs G y b],fun _ => u⟩
  · exact ⟨fun _ => u.symm,fun p => by linarith [h.2.2 u.symm,k.2.2 u.symm,qs G y b]⟩
  · exfalso
    linarith [h.2.1 u,k.2.1 u,qs G y b,(d_path R t y).1]

def adj (G : Graph (Fin n)) (t y b : Fin n) (v : Bit) :=
  tilt (K G t y b v 0) (K G t y b v 1) (q G y b v)

lemma bound (R : Ranked G r) (D : Dist t y a b) (h : 0 < pc G t y b) (v : Bit) :
    score G t y a b v ≤ adj G t y b v ∧
    (score G t y a b v = adj G t y b v → pc G y a b = 0) := by
  have hp := qi R D.yb v
  rw [← sign_id R D.ty D.tb D.yb v] at h
  have e := sub_pos.mp (pos_of_mul_pos_left h (mul_pos (mul_pos (by norm_num) hp.1)
    (sub_pos.mpr hp.2)).le)
  have g := jensen (Kpos G t y b v 1) e hp (qi R D.ab v) (ki G D.ya D.yb v 0)
    (ki G D.ya D.yb v 1) (mix R D.ya D.yb D.ab v)
  refine ⟨g.1,fun f => ?_⟩
  have idn := pc_id R D.ya D.yb D.ab v
  rw [g.2 f] at idn
  linarith

lemma adj_sum (R : Ranked G r) (D : Dist t y a b) :
    (adj G t y b 0 + adj G t y b 1 - 1) * (1-c G b t ^ 2) = pc G t y b := by
  have h (v : Bit) : (adj G t y b v - q G y b v) * (1+sg v * c G b t) = pc G t y b / 2 := by
    have eq : adj G t y b v * q G t b v = q G t b v * q G y b v + pc G t y b / 4 := by
      have e := tilt_eq (Kpos G t y b v 0) (Kpos G t y b v 1) (qi R D.yb v)
      unfold den at e
      rw [mix R D.ty D.tb D.yb v,pc_id R D.ty D.tb D.yb v] at e
      exact e
    have qv : 1+sg v * c G b t = 2 * q G t b v := by unfold q; ring
    rw [qv]; linarith only [eq]
  have f := h 0
  have g := h 1
  simp only [sg0,sg1,one_mul,neg_mul] at f g
  have f' := congrArg (fun x => x * (1-c G b t)) f
  have g' := congrArg (fun x => x * (1+c G b t)) g
  have e := congrArg (fun x => x * (1-c G b t^2)) (qs G y b)
  linarith only [f',g',e]

-- When T causes Y the shift is positive, and Jensen bounds the formula by
-- B-adjustment. Equality implies that A and Y have zero partial covariance.
lemma constraint (R : Ranked G r) (D : Dist t y a b) (V : OK G t y a b) (p : Path G t y) :
    d G t y * (1-c G b t^2) ≤ pc G t y b ∧
      (d G t y * (1-c G b t^2) = pc G t y b → pc G y a b = 0) := by
  have pos := (forced R D V).2 ((d_path R _ _).2.mpr p)
  have h := bound R D pos 0
  have k := bound R D pos 1
  have eq := scores R D V
  have ht : 0 < 1-c G b t^2 := by
    have u := clt R D.tb.symm
    nlinarith [mul_pos (sub_pos.mpr u) (show 0 < 1 + c G b t by linarith [(csupp R b t).1])]
  rw [← adj_sum R D]
  refine ⟨mul_le_mul_of_nonneg_right (by linarith [h.1,k.1]) ht.le,fun e => h.2 ?_⟩
  have u := mul_right_cancel₀ ht.ne' e
  linarith [h.1,k.1]

lemma Path.survive (p : Path G i j) (h : ¬(Path G i b ∧ Path G b j)) :
    Path (bar G {b}) i j := by
  induction p with
  | here => exact .here
  | @step x z p e ih =>
    have ne : z ≠ b := by rintro rfl; exact h ⟨.step p e,.here⟩
    exact .step (ih (fun q => h ⟨q.1,.step q.2 e⟩)) (by simpa [bar,ne] using e)

lemma Path.root (p : Path G t j) (R : Ranked G r) :
    Path (bar G {t}) t j := by
  induction p with
  | here => exact .here
  | @step x z p e ih =>
    have ne : z ≠ t := by rintro rfl; exact not_lt_of_ge (p.rank R) (R.edge _ _ e)
    exact .step ih (by simpa [bar,ne] using e)

lemma null_sep (R : Ranked G r) (D : Dist t y a b) (V : OK G t y a b) (h : ¬ Path G t y) :
    DSep G {t} {y} {b} := by
  refine sep_pc R D.tb D.yb ((forced R D V).1 (dz R h)) ?_
  have s := bsu G b
  exact (forced (R.sub s) D (V.sub s)).1
    (dz (R.sub s) fun p => h (p.mono s))

lemma under_zero (R : Ranked G r) (D : Dist t y a b) (V : OK G t y a b) :
    pc (under G {t}) t y b = 0 := by
  have s := usu G t
  exact (forced (R.sub s) D (V.sub s)).1
    (dz (R.sub s) fun p => D.ty p.only.symm)

lemma pre_eq (R : Ranked G r) (D : Dist t y a b) (V : OK G t y a b) (h : ¬Path G t b) :
    d G t y * (1-c G b t^2) = pc G t y b := by
  have u := under_zero R D V
  have f := res_eq R t b y D.tb.symm D.ty.symm (.inl h)
  have e := diff R D.tb.symm
  rw [dz R h,add_zero,cs G t b,cs (under G {t}) t b] at e
  rw [res,dz R h,cs G t b] at f
  unfold pc at u ⊢
  rw [← e,← f] at u
  rw [diff R D.ty.symm]
  linarith only [u]

-- If T causes B, first randomize T. The bound forces nonpositive partial
-- covariance between Y and B given T, excluding common ancestry avoiding T.
lemma post_disjoint (R : Ranked G r) (D : Dist t y a b) (V : OK G t y a b)
    (p : Path G t y) (h : Path G t b) :
    ¬Meet (under G {t}) y b := by
  apply noMeet R D.ty.symm D.tb.symm
  have rb := R.sub (bsu G t)
  have z := (constraint rb D (V.sub (bsu G t)) (p.root R)).1
  have pos : 0 < c (bar G {t}) t b := by
    rw [rand R D.tb.symm]
    exact (d_path rb _ _).2.mpr (h.root R)
  apply le_of_mul_le_mul_left _ pos
  rw [mul_zero]
  unfold pc at z ⊢
  rw [cs _ b t,cs _ b y,← rand R D.ty.symm] at z
  linarith only [z]

lemma post_facts (R : Ranked G r) (D : Dist t y a b) (V : OK G t y a b)
    (p : Path G t y) (h : Path G t b) :
    d G t y * (1-c G b t^2) = pc G t y b ∧
      DSep G {y} {b} {t} ∧ DSep (under G {t}) {t} {y} ∅ := by
  have dis := post_disjoint R D V p h
  have u := under_zero R D V
  have ru := R.sub (usu G t)
  rw [pc,cz ru (show ¬Meet (under G {t}) b y from fun m => dis m.symm),mul_zero,sub_zero] at u
  have nm : ¬Meet (under G {t}) t y := fun m =>
    (ne_of_gt ((csupp ru _ _).2.mpr m)) u
  refine ⟨?_,sep1 dis (.inl fun m => nm m.symm),sep0 nm⟩
  have f := rzero R dis
  have e := diff R D.ty.symm
  rw [u,zero_add] at e
  rw [res,e,cs G t b] at f
  have eq : c G y b = d G t y * c G b t := by linarith only [f]
  rw [pc,e,cs G b y,eq]
  ring

lemma pc_ya (R : Ranked G r) (D : Dist t y a b) (V : OK G t y a b) (p : Path G t y) :
    pc G y a b = 0 := by
  apply (constraint R D V p).2
  by_cases h : Path G t b
  · exact (post_facts R D V p h).1
  · exact pre_eq R D V h

-- The path from T to Y survives removal of incoming edges at B. Apply the
-- equality case on both graphs to obtain the last required separation.
lemma sep_ya (R : Ranked G r) (D : Dist t y a b) (V : OK G t y a b) (p : Path G t y) :
    DSep G {y} {a} {b} := by
  have s := bsu G b
  refine sep_pc R D.yb D.ab (pc_ya R D V p) (pc_ya (R.sub s) D (V.sub s) (p.survive ?_))
  rintro ⟨h,q⟩
  rcases q.cut t with f|f
  · exact post_disjoint R D V p h ⟨_,f,.here⟩
  · exact not_lt_of_ge ((f.mono (usu G t)).rank R) (h.lt R D.tb)

theorem necessary : Formula.Necessary F C := by
  intro n G ac f inj valid
  obtain ⟨r,R⟩ := ranked ac
  have D : Dist (f 0) (f 1) (f 2) (f 3) :=
    ⟨inj.ne (by decide),inj.ne (by decide),inj.ne (by decide),
      inj.ne (by decide),inj.ne (by decide),inj.ne (by decide)⟩
  have V : OK G (f 0) (f 1) (f 2) (f 3) := by
    simpa only [F,Formula.map,image_insert,image_empty,image_singleton,form,OK,Bit]
      using valid (fun _ => 2)
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,
    LawfulSingleton.insert_empty_eq]
  have fromAnc (i j : Fin n) (h : i ∈ ancestors G {j}) : Path G i j := by
    obtain ⟨k,hk,p⟩ := anc_has h
    rwa [mem_singleton.mp hk] at p
  by_cases p : Path G (f 0) (f 1)
  · have sep := sep_ya R D V p
    right
    by_cases h : Path G (f 0) (f 3)
    · exact .inr ⟨sep,anc_of h,(post_facts R D V p h).2⟩
    · have s := usu G (f 0)
      exact .inl ⟨sep,fun e => h (fromAnc _ _ e),
        null_sep (R.sub s) D (V.sub s) (fun u => D.ty u.only.symm)⟩
  · exact .inl ⟨fun e => p (fromAnc _ _ e),null_sep R D V p⟩

end

end IdTheory.Discovered.Shape62

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape62.F IdTheory.Discovered.Shape62.C :=
  IdTheory.Discovered.Shape62.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape62.F IdTheory.Discovered.Shape62.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape62.necessary

#print axioms IdTheory.Discovered.Shape62.necessary
