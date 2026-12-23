import IdTheory

namespace IdTheory.Discovered.Shape00

open IdTheory Finset

/-- The shape: sum_{a, b} P(a | b) P(b | t) P(y | a). -/
def F : Term (Fin 4) := { summed := {2, 3}, factors := [(2, {3}), (3, {0}), (1, {2})] }

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {B} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({B} ⊥ {A} | {} in G)) ∨ (¬(T ∈ An(Y) in G) ∧ ({A} ⊥ {Y} | {} in G)) ∨ ((T ∈ An(Y) in G) ∧ ¬(T ∈ An(Y) in G[bar B]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (B ∈ An(A) in G) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {A} | {} in G[under B]) ∧ ({A} ⊥ {Y} | {} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [3] [2] [])) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.anc ⟨[], []⟩ 0 1) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.and (.anc ⟨[], []⟩ 3 2) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[], [3]⟩ [3] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] []))))))))))
noncomputable section

open Function Relation

set_option maxHeartbeats 1000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev Reach (G : Graph ι) :=
  ReflTransGen (fun u v => u ∈ G v)

private theorem reach_mono {G H : Graph ι} (h : G.Sub H) :
    ∀ {u v}, Reach G u v → Reach H u v :=
  fun {u v} e => ReflTransGen.mono (fun _ v e => h v e) u v e

private theorem reach_rank {G : Graph ι} {r : ι → ℕ}
    (hr : ∀ v u, u ∈ G v → r u < r v) {u v} (h : Reach G u v) :
    u = v ∨ r u < r v := by
  induction h with
  | refl => exact Or.inl rfl
  | tail _ e ih =>
    have he := hr _ _ e
    rcases ih with h | h
    · exact Or.inr (h ▸ he)
    · exact Or.inr (h.trans he)

private theorem reach_last {G : Graph ι} {u v : ι} (hne : u ≠ v) :
    Reach G u v ↔ ∃ p ∈ G v, Reach G u p := by
  constructor
  · intro h
    cases h with
    | refl => exact (hne rfl).elim
    | tail h e => exact ⟨_, e, h⟩
  · rintro ⟨p, hp, h⟩
    exact h.tail hp

private theorem iterate_stable (f : Finset ι → Finset ι)
    (hf : ∀ s, s ⊆ f s) (s : Finset ι) :
    f (f^[Fintype.card ι] s) = f^[Fintype.card ι] s := by
  have growth : ∀ k : ℕ, f (f^[k] s) ≠ f^[k] s → k < (f (f^[k] s)).card := by
    intro k
    induction k with
    | zero =>
      intro h
      have hs : s ⊂ f s := Finset.ssubset_iff_subset_ne.mpr ⟨hf s, Ne.symm h⟩
      have := Finset.card_lt_card hs
      exact Nat.zero_lt_of_lt this
    | succ k ih =>
      intro h
      rw [Function.iterate_succ_apply'] at h ⊢
      have hprev : f (f^[k] s) ≠ f^[k] s := by
        intro e
        apply h
        rw [e]
        exact e
      have hlt := Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hf _, Ne.symm h⟩)
      have := ih hprev
      omega
  by_contra h
  have := growth _ h
  have := (f (f^[Fintype.card ι] s)).card_le_univ
  omega

private theorem mem_ancestors_iff (G : Graph ι) (S : Finset ι) (u : ι) :
    u ∈ ancestors G S ↔ ∃ v ∈ S, Reach G u v := by
  have hinfl (s : Finset ι) : s ⊆ addParents G s := fun _ h => mem_union_left _ h
  have hinc : ∀ k, S ⊆ (addParents G)^[k] S := by
    intro k
    induction k with
    | zero => exact fun _ h => h
    | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (hinfl _)
  have hclosed : ∀ {p v}, v ∈ ancestors G S → p ∈ G v → p ∈ ancestors G S := by
    intro p v hv hp
    have h : p ∈ addParents G (ancestors G S) :=
      mem_union_right _ (mem_filter.mpr ⟨mem_univ _, v, hv, hp⟩)
    unfold ancestors at h ⊢
    rwa [iterate_stable _ hinfl] at h
  constructor
  · unfold ancestors
    generalize Fintype.card ι = k
    induction k generalizing u with
    | zero => exact fun h => ⟨u, h, .refl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro h
      rcases mem_union.mp h with h | h
      · exact ih _ h
      · obtain ⟨v, hv, huv⟩ := (mem_filter.mp h).2
        obtain ⟨w, hw, hvw⟩ := ih _ hv
        exact ⟨w, hw, hvw.head huv⟩
  · rintro ⟨v, hv, h⟩
    induction h using ReflTransGen.head_induction_on with
    | refl => exact hinc _ hv
    | head e _ ih => exact hclosed ih e

private theorem reach_iff_ancestor (G : Graph ι) (u v : ι) :
    u ∈ ancestors G {v} ↔ Reach G u v := by
  simp [mem_ancestors_iff]

private theorem dsep_of_no_common (G : Graph ι) (u v : ι)
    (h : ¬ ∃ p, Reach G p u ∧ Reach G p v) : DSep G {u} {v} ∅ := by
  have side (u v : ι) (h : ¬ ∃ p, Reach G p u ∧ Reach G p v) :
      DSepDir G {u} {v} ∅ := by
    let A := ancestors G ({u} ∪ {v} ∪ ∅)
    have hA : ∀ p ∈ A, Reach G p u ∨ Reach G p v := by
      intro p hp
      simpa [A, mem_ancestors_iff] using hp
    have key : ∀ k p, p ∈ (addNeighbours G A ∅)^[k] {u} → Reach G p u := by
      intro k
      induction k with
      | zero => intro p hp; have e : p = u := mem_singleton.mp hp; subst p; exact .refl
      | succ k ih =>
        intro p hp
        rw [Function.iterate_succ_apply'] at hp
        rcases mem_union.mp hp with hp | hp
        · exact ih _ hp
        obtain ⟨i, hi, _, hpA, he⟩ := (mem_filter.mp hp).2.2
        have hiu := ih _ hi
        rcases he with he | he | ⟨c, hc, hic, hpc⟩
        · exact hiu.head he
        · rcases hA p hpA with hpu | hpv
          · exact hpu
          · exact (h ⟨i, hiu, hpv.head he⟩).elim
        · rcases hA c hc with hcu | hcv
          · exact hcu.head hpc
          · exact (h ⟨i, hiu, hcv.head hic⟩).elim
    simp only [DSepDir, sdiff_empty, Finset.disjoint_singleton_right]
    exact fun hv => h ⟨v, key _ _ hv, .refl⟩
  exact ⟨side u v h, side v u (fun ⟨p, hp, hq⟩ => h ⟨p, hq, hp⟩)⟩

private theorem reach_bar_split {G : Graph ι} {u v b : ι} (h : Reach G u v) :
    Reach (bar G {b}) u v ∨ (Reach G u b ∧ Reach G b v) := by
  induction h with
  | refl => exact Or.inl .refl
  | @tail p v _ e ih =>
    rcases ih with ih | ⟨hu, hp⟩
    · by_cases hv : v = b
      · subst v
        exact Or.inr ⟨(reach_mono (fun i => by by_cases hi : i = b <;>
          simp [bar, hi]) ih).tail e, .refl⟩
      · exact Or.inl (ih.tail (by simpa [bar, hv] using e))
    · exact Or.inr ⟨hu, hp.tail e⟩

private abbrev Bits (ι : Type*) := ι → Fin 2

private def spin (a : Fin 2) : ℝ := if a = 0 then 1 else -1

private theorem spin_zero : spin 0 = 1 := by simp [spin]
private theorem spin_one : spin 1 = -1 := by simp [spin]
private theorem spin_mul_self (a : Fin 2) : spin a * spin a = 1 := by
  unfold spin
  split <;> norm_num

private def bias (G : Graph ι) (w : ι → ι → ℝ) (v : ι) (x : Bits ι) : ℝ :=
  ∑ p ∈ G v, w v p * spin (x p)

private def kernel (G : Graph ι) (w : ι → ι → ℝ) (v : ι) (x : Bits ι) (a : Fin 2) : ℝ :=
  (1 + spin a * bias G w v x) / 2

private theorem kernel_norm (G : Graph ι) (w : ι → ι → ℝ) (v : ι) (x : Bits ι) :
    ∑ a, kernel G w v x a = 1 := by
  simp only [Fin.sum_univ_two, kernel, spin_zero, spin_one]
  ring

private theorem kernel_mean (G : Graph ι) (w : ι → ι → ℝ) (v : ι) (x : Bits ι) :
    ∑ a, spin a * kernel G w v x a = bias G w v x := by
  simp only [Fin.sum_univ_two, kernel, spin_zero, spin_one]
  ring

private structure Weights (G : Graph ι) where
  val : ι → ι → ℝ
  positive : ∀ v p, p ∈ G v → 0 < val v p
  small : ∀ v, ∑ p ∈ G v, val v p < 1

private def Weights.model {G : Graph ι} (w : Weights G) : Model G (fun _ => Fin 2) where
  cpt := kernel G w.val
  local_ v x z e := by
    have hb : bias G w.val v x = bias G w.val v z :=
      sum_congr rfl fun p hp => by rw [e p hp]
    funext a
    simp [kernel, hb]
  norm := kernel_norm G w.val
  pos v x a := by
    have h : |bias G w.val v x| < 1 := by
      calc
        _ ≤ ∑ p ∈ G v, |w.val v p * spin (x p)| := abs_sum_le_sum_abs _ _
        _ = ∑ p ∈ G v, w.val v p := by
          refine sum_congr rfl fun p hp => ?_
          simp only [abs_mul, abs_of_pos (w.positive v p hp)]
          unfold spin
          split <;> simp
        _ < 1 := w.small v
    obtain ⟨hl, hu⟩ := abs_lt.mp h
    unfold kernel spin
    split <;> linarith

private def baseWeights (G : Graph ι) : Weights G where
  val _ _ := 1 / ((Fintype.card ι : ℝ) + 1)
  positive _ _ _ := by positivity
  small v := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    apply (div_lt_one (by positivity)).mpr
    have h : ((G v).card : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast (G v).card_le_univ
    linarith

private def scaledWeights {G : Graph ι} (w : Weights G) (b : ι) (c : ℝ)
    (hc : 0 < c) (hc' : c ≤ 1) : Weights G where
  val v p := if v = b then c * w.val v p else w.val v p
  positive v p hp := by
    split <;> exact (by first | exact mul_pos hc (w.positive v p hp) | exact w.positive v p hp)
  small v := by
    refine lt_of_le_of_lt (sum_le_sum fun p hp => ?_) (w.small v)
    split
    · exact mul_le_of_le_one_left (w.positive v p hp).le hc'
    · rfl

private def avg (P : Bits ι → ℝ) (f : Bits ι → ℝ) : ℝ :=
  ∑ x, f x * P x

private theorem avg_sum (P : Bits ι → ℝ) (S : Finset ι) (f : ι → Bits ι → ℝ) :
    avg P (fun x => ∑ p ∈ S, f p x) = ∑ p ∈ S, avg P (f p) := by
  simp only [avg, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem avg_mul (P : Bits ι → ℝ) (a : ℝ) (f : Bits ι → ℝ) :
    avg P (fun x => a * f x) = a * avg P f := by
  simp only [avg, Finset.mul_sum, mul_assoc]

private theorem avg_kernel {G : Graph ι} {r : ι → ℕ}
    (hr : ∀ v p, p ∈ G v → r p < r v) (hi : Injective r)
    (q : ι → Bits ι → Fin 2 → ℝ)
    (qlocal : ∀ v m, m ∉ G v → ∀ x a, q v (update x m a) = q v x)
    (qnorm : ∀ v x, ∑ a, q v x a = 1)
    (v : ι) (g : Bits ι → ℝ)
    (hg : ∀ m, r v ≤ r m → ∀ x a, g (update x m a) = g x) :
    avg (fun x => ∏ i, q i x (x i)) (fun x => spin (x v) * g x) =
      avg (fun x => ∏ i, q i x (x i)) (fun x => (∑ a, spin a * q v x a) * g x) := by
  let f : Bits ι → ℝ := fun x => spin (x v) * g x
  let f' : Bits ι → ℝ := fun x => (∑ a, spin a * q v x a) * g x
  let base : Bits ι := fun _ => 0
  have key (S : Finset ι) (hv : v ∈ S) :
      ∑ x ∈ off S base, f x * (∏ i ∈ S, q i x (x i)) =
      ∑ x ∈ off S base, f' x * (∏ i ∈ S, q i x (x i)) := by
    induction S using Finset.strongInduction with
    | H S ih =>
      obtain ⟨m, hm, hmax⟩ := S.exists_max_image r ⟨v, hv⟩
      have hmS : m ∉ S.erase m := notMem_erase _ _
      have hvmax := hmax v hv
      have hq v' (hv' : v' ∈ S) (x : Bits ι) (a : Fin 2) :
          q v' (update x m a) = q v' x :=
        qlocal v' m (fun he => (not_lt_of_ge (hmax v' hv')) (hr v' m he)) x a
      have hprod (x : Bits ι) (a : Fin 2) :
          (∏ i ∈ insert m (S.erase m), q i (update x m a) (update x m a i)) =
          q m x a * (∏ i ∈ S.erase m, q i x (x i)) := by
        rw [prod_insert hmS, hq m hm, update_self]
        congr 1
        exact prod_congr rfl fun i he => by rw [hq i (mem_of_mem_erase he),
          update_of_ne (ne_of_mem_erase he)]
      have hf' (x : Bits ι) (a : Fin 2) : f' (update x m a) = f' x := by
        simp only [f', hq v hv, hg m hvmax]
      have elim (k : Bits ι → ℝ) (hk : ∀ x a, k (update x m a) = k x) :
          (∑ x ∈ off (insert m (S.erase m)) base,
            k x * (∏ i ∈ insert m (S.erase m), q i x (x i))) =
          ∑ x ∈ off (S.erase m) base, k x * (∏ i ∈ S.erase m, q i x (x i)) := by
        rw [sum_off_insert hmS]
        refine sum_congr rfl fun x _ => ?_
        simp only [hprod, hk, ← mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, qnorm, mul_one]
      by_cases e : v = m
      · subst m
        rw [← insert_erase hm, elim f' hf', sum_off_insert hmS]
        refine sum_congr rfl fun x _ => ?_
        simp only [hprod, f, f', update_self, hg v le_rfl]
        simp_rw [show ∀ a : Fin 2,
          spin a * g x * (q v x a * ∏ i ∈ S.erase v, q i x (x i)) =
            (spin a * q v x a) * (g x * ∏ i ∈ S.erase v, q i x (x i)) from
          fun a => by ring]
        rw [← Finset.sum_mul, mul_assoc]
      · have hf (x : Bits ι) (a : Fin 2) : f (update x m a) = f x :=
          by simp [f, update_of_ne e, hg m hvmax]
        rw [← insert_erase hm, elim f hf, elim f' hf']
        exact ih _ (erase_ssubset hm) (mem_erase.mpr ⟨e, hv⟩)
  simpa [avg, f, f', off] using key univ (mem_univ v)

private theorem kernel_local (G : Graph ι) (w : ι → ι → ℝ)
    (v m : ι) (h : m ∉ G v) (x : Bits ι) (a : Fin 2) :
    kernel G w v (update x m a) = kernel G w v x := by
  have hb : bias G w v (update x m a) = bias G w v x :=
    sum_congr rfl fun p hp => by rw [update_of_ne (show p ≠ m from fun e => h (e ▸ hp))]
  funext b
  simp [kernel, hb]

private def corr {G : Graph ι} (w : Weights G) (u v : ι) : ℝ :=
  avg w.model.joint (fun x => spin (x u) * spin (x v))

private def response {G : Graph ι} (w : Weights G) (u v : ι) : ℝ :=
  avg (w.model.doJoint {u} (fun _ => 0)) (fun x => spin (x v))

private theorem corr_symm {G : Graph ι} (w : Weights G) (u v : ι) :
    corr w u v = corr w v u := by
  unfold corr
  congr 1
  funext x
  exact mul_comm _ _

private theorem corr_diag {G : Graph ι} (hG : Acyclic G) (w : Weights G) (u : ι) :
    corr w u u = 1 := by
  simpa [corr, avg, spin_mul_self, Model.doJoint_empty] using
    w.model.sum_doJoint hG ∅ (fun _ => 0)

private theorem corr_le_one {G : Graph ι} (hG : Acyclic G) (w : Weights G) (u v : ι) :
    corr w u v ≤ 1 := by
  rw [← corr_diag hG w u]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => (w.model.pos i x (x i)).le)
  change spin (x u) * spin (x v) ≤ spin (x u) * spin (x u)
  unfold spin
  split_ifs <;> norm_num

private theorem corr_rec {G : Graph ι} {r : ι → ℕ}
    (hr : ∀ v p, p ∈ G v → r p < r v) (hi : Injective r)
    (w : Weights G) {u v : ι} (h : r u < r v) :
    corr w u v = ∑ p ∈ G v, w.val v p * corr w u p := by
  rw [corr_symm w u v]
  unfold corr
  change avg (fun x => ∏ i, kernel G w.val i x (x i)) _ = _
  rw [avg_kernel hr hi _ (kernel_local G w.val) (kernel_norm G w.val) v
    (fun x => spin (x u)) (fun m hm x a => by
      rw [update_of_ne (fun e => by subst m; omega)])]
  simp only [kernel_mean, bias, Finset.sum_mul]
  rw [avg_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [← avg_mul]
  congr 1
  funext x
  ring

private def doKernel (G : Graph ι) (w : ι → ι → ℝ) (t v : ι)
    (x : Bits ι) (a : Fin 2) : ℝ :=
  if v = t then (if a = 0 then 1 else 0) else kernel G w v x a

private theorem doKernel_prod {G : Graph ι} (w : Weights G) (t : ι) (x : Bits ι) :
    (∏ i, doKernel G w.val t i x (x i)) = w.model.doJoint {t} (fun _ => 0) x := by
  rw [← prod_erase_mul univ _ (mem_univ t)]
  unfold Model.doJoint
  have e : univ.erase t = univ \ ({t} : Finset ι) := by ext i; simp
  simp only [e, doKernel, if_pos rfl, mem_singleton, forall_eq]
  have hp : (∏ i ∈ univ \ ({t} : Finset ι),
      if i = t then (if x i = 0 then 1 else 0) else kernel G w.val i x (x i)) =
      ∏ i ∈ univ \ ({t} : Finset ι), w.model.cpt i x (x i) := by
    refine prod_congr rfl fun i h => ?_
    have ne : i ≠ t := by simpa using h
    rw [if_neg ne]
    rfl
  rw [hp]
  split_ifs <;> simp

private theorem response_diag {G : Graph ι} (hG : Acyclic G) (w : Weights G) (u : ι) :
    response w u u = 1 := by
  unfold response avg
  rw [← w.model.sum_doJoint hG {u} (fun _ => 0)]
  refine sum_congr rfl fun x _ => ?_
  change spin (x u) * w.model.doJoint {u} (fun _ => 0) x =
    w.model.doJoint {u} (fun _ => 0) x
  unfold Model.doJoint
  by_cases h : x u = 0 <;> simp [h, spin_zero]

private theorem response_rec {G : Graph ι} {r : ι → ℕ}
    (hr : ∀ v p, p ∈ G v → r p < r v) (hi : Injective r)
    (w : Weights G) {t v : ι} (hne : v ≠ t) :
    response w t v = ∑ p ∈ G v, w.val v p * response w t p := by
  unfold response
  have hprod : w.model.doJoint {t} (fun _ => 0) =
      fun x => ∏ i, doKernel G w.val t i x (x i) :=
    funext fun x => (doKernel_prod w t x).symm
  simp only [hprod]
  have hl i m (hm : m ∉ G i) (x : Bits ι) (a : Fin 2) :
      doKernel G w.val t i (update x m a) = doKernel G w.val t i x := by
    unfold doKernel
    split
    · rfl
    · exact kernel_local G w.val i m hm x a
  have hn i (x : Bits ι) : ∑ a, doKernel G w.val t i x a = 1 := by
    by_cases e : i = t
    · simp [Fin.sum_univ_two, doKernel, e]
    · simpa [doKernel, e] using kernel_norm G w.val i x
  have he (x : Bits ι) : (∑ a, spin a * doKernel G w.val t v x a) = bias G w.val v x :=
    by simpa [doKernel, hne] using kernel_mean G w.val v x
  calc
    _ = avg (fun x => ∏ i, doKernel G w.val t i x (x i)) (fun x => bias G w.val v x) := by
      simpa only [he, mul_one] using
        avg_kernel hr hi _ hl hn v (fun _ => 1) (fun _ _ _ _ => rfl)
    _ = _ := by simp only [bias, avg_sum, avg_mul]

section Moments

variable {G : Graph ι} {r : ι → ℕ}
variable (hr : ∀ v p, p ∈ G v → r p < r v) (hi : Injective r)
variable (w : Weights G)

include hr hi

private theorem response_nonneg (u v : ι) : 0 ≤ response w u v := by
  induction hm : r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases e : v = u
    · subst v
      rw [response_diag ⟨r, hr⟩]
      exact zero_le_one
    · rw [response_rec hr hi w e]
      exact sum_nonneg fun p hp => mul_nonneg (w.positive v p hp).le
        (ih _ (hm ▸ hr v p hp) p rfl)

private theorem response_pos_iff (u v : ι) : 0 < response w u v ↔ Reach G u v := by
  induction hm : r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases e : v = u
    · subst v
      rw [response_diag ⟨r, hr⟩]
      exact ⟨fun _ => .refl, fun _ => zero_lt_one⟩
    rw [response_rec hr hi w e, reach_last (Ne.symm e)]
    have nonneg (p : ι) (hp : p ∈ G v) :
        0 ≤ w.val v p * response w u p :=
      mul_nonneg (w.positive v p hp).le (response_nonneg hr hi w u p)
    constructor
    · intro hs
      by_contra hn
      have hz : ∀ p ∈ G v, w.val v p * response w u p = 0 := by
        intro p hp
        have hnp := fun h => hn ⟨p, hp, h⟩
        have he := (ih _ (hm ▸ hr v p hp) p rfl).not.mpr hnp
        rw [le_antisymm (le_of_not_gt he) (response_nonneg hr hi w u p), mul_zero]
      rw [Finset.sum_eq_zero hz] at hs
      exact (lt_irrefl 0) hs
    · rintro ⟨p, hp, hup⟩
      exact sum_pos' nonneg ⟨p, hp, mul_pos (w.positive v p hp)
        ((ih _ (hm ▸ hr v p hp) p rfl).mpr hup)⟩

private theorem response_zero (u v : ι) (h : ¬ Reach G u v) : response w u v = 0 :=
  le_antisymm (le_of_not_gt ((response_pos_iff hr hi w u v).not.mpr h))
    (response_nonneg hr hi w u v)

private theorem corr_nonneg (u v : ι) : 0 ≤ corr w u v := by
  induction hm : r u + r v using Nat.strong_induction_on generalizing u v with
  | ind k ih =>
    rcases lt_trichotomy (r u) (r v) with h | h | h
    · rw [corr_rec hr hi w h]
      refine sum_nonneg fun p hp => mul_nonneg (w.positive v p hp).le (ih _ ?_ u p rfl)
      have := hr v p hp
      omega
    · have e := hi h
      subst v
      rw [corr_diag ⟨r, hr⟩]
      exact zero_le_one
    · rw [corr_symm w u v, corr_rec hr hi w h]
      refine sum_nonneg fun p hp => mul_nonneg (w.positive u p hp).le (ih _ ?_ v p rfl)
      have := hr u p hp
      omega

private theorem corr_pos_iff (u v : ι) :
    0 < corr w u v ↔ ∃ p, Reach G p u ∧ Reach G p v := by
  have step (u v : ι) (h : r u < r v)
      (ih : ∀ p ∈ G v, 0 < corr w u p ↔ ∃ q, Reach G q u ∧ Reach G q p) :
      0 < corr w u v ↔ ∃ p, Reach G p u ∧ Reach G p v := by
    rw [corr_rec hr hi w h]
    constructor
    · intro hs
      by_contra hn
      have hz : ∀ p ∈ G v, w.val v p * corr w u p = 0 := by
        intro p hp
        have he : ¬ 0 < corr w u p := by
          intro hc
          obtain ⟨q, hqu, hqp⟩ := (ih p hp).mp hc
          exact hn ⟨q, hqu, hqp.tail hp⟩
        rw [le_antisymm (le_of_not_gt he) (corr_nonneg hr hi w u p), mul_zero]
      rw [Finset.sum_eq_zero hz] at hs
      exact (lt_irrefl 0) hs
    · rintro ⟨p, hpu, hpv⟩
      have hpne : p ≠ v := by
        intro e
        subst p
        rcases reach_rank hr hpu with e | e <;> (try rw [e] at h) <;> omega
      obtain ⟨j, hj, hpj⟩ := (reach_last hpne).mp hpv
      exact sum_pos' (fun i hi' => mul_nonneg (w.positive v i hi').le
        (corr_nonneg hr hi w u i)) ⟨j, hj, mul_pos (w.positive v j hj)
          ((ih j hj).mpr ⟨p, hpu, hpj⟩)⟩
  induction hm : r u + r v using Nat.strong_induction_on generalizing u v with
  | ind k ih =>
    rcases lt_trichotomy (r u) (r v) with h | h | h
    · apply step u v h
      intro p hp
      apply ih _ ?_ u p rfl
      have := hr v p hp
      omega
    · have e := hi h
      subst v
      rw [corr_diag ⟨r, hr⟩]
      exact ⟨fun _ => ⟨u, .refl, .refl⟩, fun _ => zero_lt_one⟩
    · rw [corr_symm w u v, step v u h (fun p hp => ih _ (by have := hr u p hp; omega) v p rfl)]
      exact exists_congr fun p => and_comm

private theorem response_le_corr (u v : ι) : response w u v ≤ corr w u v := by
  induction hm : r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    rcases lt_trichotomy (r u) (r v) with h | h | h
    · have ne : v ≠ u := fun e => by rw [e] at h; omega
      rw [response_rec hr hi w ne, corr_rec hr hi w h]
      exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
        (ih _ (hm ▸ hr v p hp) p rfl) (w.positive v p hp).le
    · have e := hi h
      subst v
      rw [response_diag ⟨r, hr⟩, corr_diag ⟨r, hr⟩]
    · have hn : ¬ Reach G u v := by
        intro he
        rcases reach_rank hr he with e | e <;> (try rw [e] at h) <;> omega
      rw [response_zero hr hi w u v hn]
      exact corr_nonneg hr hi w u v

private theorem response_lt_corr (u v : ι) (hne : u ≠ v)
    (hcommon : ∃ p, Reach (under G {u}) p u ∧ Reach (under G {u}) p v) :
    response w u v < corr w u v := by
  have hsub : (under G {u}).Sub G := fun _ _ e => (mem_sdiff.mp e).1
  induction hm : r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    obtain ⟨p, hpu, hpv⟩ := hcommon
    rcases lt_trichotomy (r u) (r v) with h | h | h
    · have hpne : p ≠ v := by
        intro e
        subst p
        rcases reach_rank hr (reach_mono hsub hpu) with e | e <;>
          (try rw [e] at h) <;> omega
      obtain ⟨j, hj, hpj⟩ := (reach_last hpne).mp hpv
      have hjG := hsub _ hj
      have hjne : u ≠ j := by
        intro e
        exact (mem_sdiff.mp hj).2 (mem_singleton.mpr e.symm)
      rw [response_rec hr hi w hne.symm, corr_rec hr hi w h]
      refine sum_lt_sum (fun i hi' => mul_le_mul_of_nonneg_left
        (response_le_corr hr hi w u i) (w.positive v i hi').le) ?_
      exact ⟨j, hjG, mul_lt_mul_of_pos_left
        (ih _ (hm ▸ hr v j hjG) j hjne ⟨p, hpu, hpj⟩ rfl) (w.positive v j hjG)⟩
    · exact (hne (hi h)).elim
    · have hn : ¬ Reach G u v := by
        intro he
        rcases reach_rank hr he with e | e <;> (try rw [e] at h) <;> omega
      rw [response_zero hr hi w u v hn]
      exact (corr_pos_iff hr hi w u v).mpr ⟨p, reach_mono hsub hpu, reach_mono hsub hpv⟩

private theorem response_factor (t b v : ι) (h : ¬ Reach (bar G {b}) t v) :
    response w t v = response w t b * response w b v := by
  induction hm : r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases e : v = b
    · subst v
      rw [response_diag ⟨r, hr⟩, mul_one]
    have ht : v ≠ t := fun e' => by subst v; exact h .refl
    rw [response_rec hr hi w ht, response_rec hr hi w e, Finset.mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have hn : ¬ Reach (bar G {b}) t p := fun h' =>
      h (h'.tail (by simpa [bar, e] using hp))
    rw [ih _ (hm ▸ hr v p hp) p hn rfl]
    ring

private theorem response_scale_from (b : ι) (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) (v : ι) :
    response (scaledWeights w b c hc hc') b v = response w b v := by
  induction hm : r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    by_cases e : v = b
    · subst v
      rw [response_diag ⟨r, hr⟩, response_diag ⟨r, hr⟩]
    rw [response_rec hr hi _ e, response_rec hr hi w e]
    exact sum_congr rfl fun p hp => by
      rw [ih _ (hm ▸ hr v p hp) p rfl]
      simp [scaledWeights, e]

private theorem response_scale_to (t b : ι) (h : t ≠ b) (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    response (scaledWeights w b c hc hc') t b = c * response w t b := by
  have unchanged (v : ι) (hv : r v < r b) :
      response (scaledWeights w b c hc hc') t v = response w t v := by
    induction hm : r v using Nat.strong_induction_on generalizing v with
    | ind k ih =>
      by_cases e : v = t
      · subst v
        rw [response_diag ⟨r, hr⟩, response_diag ⟨r, hr⟩]
      have ne : v ≠ b := fun e' => by subst v; omega
      rw [response_rec hr hi _ e, response_rec hr hi w e]
      exact sum_congr rfl fun p hp => by
        rw [ih _ (hm ▸ hr v p hp) p ((hr v p hp).trans hv) rfl]
        simp [scaledWeights, ne]
  rw [response_rec hr hi _ h.symm, response_rec hr hi w h.symm, Finset.mul_sum]
  exact sum_congr rfl fun p hp => by
    rw [unchanged p (hr b p hp)]
    simp [scaledWeights, mul_assoc]

private theorem corr_scale_to_le (v b : ι) (h : r v < r b) (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1) :
    corr (scaledWeights w b c hc hc') v b ≤ c := by
  rw [corr_rec hr hi _ h]
  calc
    _ ≤ ∑ p ∈ G b, c * w.val b p := by
      refine sum_le_sum fun p hp => ?_
      have hv : (scaledWeights w b c hc hc').val b p = c * w.val b p := by simp [scaledWeights]
      rw [hv]
      exact mul_le_of_le_one_right (mul_nonneg hc.le (w.positive b p hp).le)
        (corr_le_one ⟨r, hr⟩ _ v p)
    _ ≤ c := by rw [← mul_sum]; exact mul_le_of_le_one_right hc.le (w.small b).le

end Moments

private theorem avg_add (P : Bits ι → ℝ) (f g : Bits ι → ℝ) :
    avg P (fun x => f x + g x) = avg P f + avg P g := by
  simp only [avg, add_mul, Finset.sum_add_distrib]

private theorem obs_mean_zero {G : Graph ι} {r : ι → ℕ}
    (hr : ∀ v p, p ∈ G v → r p < r v) (hi : Injective r)
    (w : Weights G) (v : ι) : avg w.model.joint (fun x => spin (x v)) = 0 := by
  induction hm : r v using Nat.strong_induction_on generalizing v with
  | ind k ih =>
    have h : avg w.model.joint (fun x => spin (x v)) =
        avg w.model.joint (fun x => bias G w.val v x) := by
      change avg (fun x => ∏ i, kernel G w.val i x (x i)) (fun x => spin (x v)) =
        avg (fun x => ∏ i, kernel G w.val i x (x i)) (fun x => bias G w.val v x)
      simpa only [kernel_mean, mul_one] using avg_kernel hr hi (kernel G w.val)
        (kernel_local G w.val) (kernel_norm G w.val) v (fun _ => 1) (fun _ _ _ _ => rfl)
    rw [h]
    simp only [bias, avg_sum, avg_mul]
    exact sum_eq_zero fun p hp => by rw [ih _ (hm ▸ hr v p hp) p rfl, mul_zero]

private theorem spin_indicator (a b : Fin 2) :
    (if a = b then (1 : ℝ) else 0) = (1 + spin a * spin b) / 2 := by
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num [spin_zero, spin_one]

private theorem marg_spin_single (P : Bits ι → ℝ) (v : ι) (x : Bits ι) :
    marg P {v} x =
      (avg P (fun _ => 1) + spin (x v) * avg P (fun z => spin (z v))) / 2 := by
  calc
    _ = avg P (fun z => (1 / 2) * (1 + spin (x v) * spin (z v))) := by
      unfold marg avg
      rw [Finset.sum_filter]
      simp only [mem_singleton, forall_eq]
      refine sum_congr rfl fun z _ => ?_
      rw [show (if z v = x v then P z else 0) =
        (if x v = z v then (1 : ℝ) else 0) * P z from by
          by_cases h : z v = x v <;> simp [h, eq_comm, Ne.symm]]
      rw [spin_indicator]
      ring
    _ = _ := by rw [avg_mul, avg_add, avg_mul]; ring

private theorem marg_spin_pair (P : Bits ι → ℝ) (u v : ι) (x : Bits ι) :
    marg P ({u} ∪ {v}) x = (avg P (fun _ => 1) +
      spin (x u) * avg P (fun z => spin (z u)) +
      spin (x v) * avg P (fun z => spin (z v)) +
      (spin (x u) * spin (x v)) * avg P (fun z => spin (z u) * spin (z v))) / 4 := by
  calc
    _ = avg P (fun z => (1 / 4) * (1 + spin (x u) * spin (z u) +
          spin (x v) * spin (z v) +
          (spin (x u) * spin (x v)) * (spin (z u) * spin (z v)))) := by
      unfold marg avg
      rw [Finset.sum_filter]
      simp only [← Finset.insert_eq, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
      refine sum_congr rfl fun z _ => ?_
      have he : (if z u = x u ∧ z v = x v then P z else 0) =
          (if x u = z u then (1 : ℝ) else 0) *
            (if x v = z v then (1 : ℝ) else 0) * P z := by
        by_cases hu : z u = x u <;> by_cases hv : z v = x v <;> simp [hu, hv, eq_comm, Ne.symm]
      rw [he, spin_indicator, spin_indicator]
      ring
    _ = _ := by simp only [avg_mul, avg_add]; ring

private theorem cond_spin {G : Graph ι} {r : ι → ℕ}
    (hr : ∀ v p, p ∈ G v → r p < r v) (hi : Injective r)
    (w : Weights G) (u v : ι) (x : Bits ι) :
    IdTheory.cond w.model.joint {v} {u} x = (1 + spin (x u) * spin (x v) * corr w u v) / 2 := by
  have hnorm : avg w.model.joint (fun _ => 1) = 1 := by
    simpa [avg, Model.doJoint_empty] using w.model.sum_doJoint ⟨r, hr⟩ ∅ (fun _ => 0)
  unfold IdTheory.cond
  rw [Finset.union_comm, marg_spin_pair, marg_spin_single, hnorm,
    obs_mean_zero hr hi w u, obs_mean_zero hr hi w v]
  unfold corr
  ring

private theorem effect_spin {G : Graph ι} (hG : Acyclic G) (w : Weights G) (u v : ι) :
    w.model.effect u v (fun _ => 0) = (1 + response w u v) / 2 := by
  have hnorm : avg (w.model.doJoint {u} (fun _ => 0)) (fun _ => 1) = 1 := by
    simpa [avg] using w.model.sum_doJoint hG {u} (fun _ => 0)
  simp only [Model.effect, marg_spin_single, hnorm, spin_zero, one_mul, response]

private theorem valid_moments {n : ℕ} {G : Graph (Fin n)} {r : Fin n → ℕ}
    (hr : ∀ v p, p ∈ G v → r p < r v) (hi : Injective r)
    (f : Fin 4 → Fin n) (hf : Injective f) (h : ValidAll G (F.map f) (f 0) (f 1))
    (w : Weights G) :
    corr w (f 0) (f 3) * corr w (f 3) (f 2) * corr w (f 2) (f 1) =
      response w (f 0) (f 1) := by
  let t := f 0
  let y := f 1
  let a := f 2
  let b := f 3
  have hat : t ≠ a := hf.ne (by decide)
  have hbt : t ≠ b := hf.ne (by decide)
  have hay : y ≠ a := hf.ne (by decide)
  have hby : y ≠ b := hf.ne (by decide)
  have hab : a ≠ b := hf.ne (by decide)
  have he := h (fun _ => 2) w.model (fun _ => 0)
  rw [effect_spin ⟨r, hr⟩] at he
  simp only [Term.eval, Term.map, F, image_insert, image_singleton, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one] at he
  have he' : (∑ z ∈ off {a, b} (fun _ => 0),
      IdTheory.cond w.model.joint {a} {b} z *
        (IdTheory.cond w.model.joint {b} {t} z * IdTheory.cond w.model.joint {y} {a} z)) =
    (1 + response w t y) / 2 := by simpa only [off, a, b, t, y] using he
  rw [sum_off_insert (show a ∉ ({b} : Finset (Fin n)) by simpa using hab),
    (show ({b} : Finset (Fin n)) = insert b ∅ by simp), sum_off_insert (notMem_empty b), off_empty, Finset.sum_singleton] at he'
  simp only [LawfulSingleton.insert_empty_eq, cond_spin hr hi w, Fin.sum_univ_two, update_of_ne hat, update_of_ne hbt,
    update_of_ne hay, update_of_ne hby, update_of_ne (Ne.symm hab), update_self,
    spin_zero, spin_one] at he'
  change corr w t b * corr w b a * corr w a y = response w t y
  linarith only [show (1 + corr w t b * corr w b a * corr w a y) / 2 =
      (1 + response w t y) / 2 from by convert he' using 1 <;> ring]

private def isolate (G : Graph ι) (o : ι) : Graph ι := under (bar G {o}) {o}

private theorem isolate_sub (G : Graph ι) (o : ι) : (isolate G o).Sub G := by
  intro v p hp
  have h := (mem_sdiff.mp hp).1
  by_cases e : v = o
  · simpa [bar, e] using h
  · simpa [bar, e] using h

private theorem isolate_in (G : Graph ι) (o : ι) : isolate G o o = ∅ := by
  simp [isolate, under, bar]

private theorem isolate_out (G : Graph ι) (o q : ι) : o ∉ isolate G o q := by
  simp [isolate, under]

private theorem reach_isolate {G : Graph ι} {t y o : ι} (hne : t ≠ o)
    (h : Reach (bar G {o}) t y) : Reach (isolate G o) t y := by
  induction h with
  | refl => exact .refl
  | @tail p v hp e ih =>
    have hpne : p ≠ o := by
      intro e'
      subst p
      obtain ⟨q, hq, _⟩ := (reach_last hne).mp hp
      simpa [bar] using hq
    exact ih.tail (mem_sdiff.mpr ⟨e, by simpa using hpne⟩)

private theorem isolate_no_common (G : Graph ι) {o v : ι} (hne : o ≠ v) :
    ¬ ∃ p, Reach (isolate G o) p o ∧ Reach (isolate G o) p v := by
  rintro ⟨p, hp, hv⟩
  have e : p = o := by
    by_contra ht
    obtain ⟨q, hq, _⟩ := (reach_last ht).mp hp
    simpa only [isolate_in, notMem_empty] using hq
  subst p
  have h' : ∀ {q : ι}, Reach (isolate G o) o q → q = o := by
    intro q h
    induction h with
    | refl => rfl
    | tail _ e ih =>
      rw [ih] at e
      exact (isolate_out G o _ e).elim
  exact hne (h' hv).symm

private theorem injective_ranking {n : ℕ} {G : Graph (Fin n)} (h : Acyclic G) :
    ∃ r : Fin n → ℕ, Injective r ∧ ∀ v p, p ∈ G v → r p < r v := by
  obtain ⟨r, hr⟩ := h
  let s (x : Fin n) := r x * n + x.val
  have hs (u v : Fin n) (h : r u < r v) : s u < s v := by
    have hh := Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)
    rw [Nat.succ_eq_add_one, Nat.add_mul, one_mul] at hh
    have hv := u.isLt
    unfold s
    omega
  refine ⟨s, ?_, fun v p hp => hs p v (hr v p hp)⟩
  intro u v he
  rcases lt_trichotomy (r u) (r v) with h | h | h
  · exact (ne_of_lt (hs u v h) he).elim
  · apply Fin.ext
    simp only [s, h] at he
    omega
  · exact (ne_of_lt (hs v u h) he.symm).elim

private theorem chain_comparison {a b c x y z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hx : a ≤ x) (hy : b ≤ y) (hz : c ≤ z)
    (he : x * y * z = a * b * c) : x = a ∧ y = b ∧ z = c := by
  have hX := ha.trans_le hx
  have hY := hb.trans_le hy
  have hZ := hc.trans_le hz
  have hab : a * b ≤ x * y := mul_le_mul hx hy hb.le hX.le
  refine ⟨le_antisymm ?_ hx, le_antisymm ?_ hy, le_antisymm ?_ hz⟩
  · by_contra hn
    have h₁ := mul_lt_mul_of_pos_right (lt_of_not_ge hn) hb
    have h₂ := mul_le_mul_of_nonneg_left hy hX.le
    have h₃ := mul_lt_mul_of_pos_right (h₁.trans_le h₂) hc
    have h₄ := mul_le_mul_of_nonneg_left hz (mul_nonneg hX.le hY.le)
    exact (ne_of_lt (h₃.trans_le h₄)) he.symm
  · by_contra hn
    have h₁ := mul_lt_mul_of_pos_left (lt_of_not_ge hn) ha
    have h₂ := mul_le_mul_of_nonneg_right hx hY.le
    have h₃ := mul_lt_mul_of_pos_right (h₁.trans_le h₂) hc
    have h₄ := mul_le_mul_of_nonneg_left hz (mul_nonneg hX.le hY.le)
    exact (ne_of_lt (h₃.trans_le h₄)) he.symm
  · by_contra hn
    have h₁ := mul_lt_mul_of_pos_left (lt_of_not_ge hn) (mul_pos ha hb)
    have h₂ := mul_le_mul_of_nonneg_right hab hZ.le
    exact (ne_of_lt (h₁.trans_le h₂)) he.symm

theorem necessary : Necessary F C := by
  intro n G hG f hf hvalid
  obtain ⟨r, hir, hr⟩ := injective_ranking hG
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty,
    under_empty, LawfulSingleton.insert_empty_eq, reach_iff_ancestor]
  let t := f 0
  let y := f 1
  let a := f 2
  let b := f 3
  change ((¬ Reach G t y ∧ DSep G {t} {b} ∅) ∨
    (¬ Reach G t y ∧ DSep G {b} {a} ∅) ∨
    (¬ Reach G t y ∧ DSep G {a} {y} ∅) ∨
    (Reach G t y ∧ ¬ Reach (bar G {b}) t y ∧ ¬ Reach (bar G {a}) t y ∧
      Reach G b a ∧ DSep (under G {t}) {t} {b} ∅ ∧
      DSep (under G {b}) {b} {a} ∅ ∧ DSep (under G {a}) {a} {y} ∅))
  have hta : t ≠ a := hf.ne (by decide)
  have htb : t ≠ b := hf.ne (by decide)
  have hba : b ≠ a := hf.ne (by decide)
  have hay : a ≠ y := hf.ne (by decide)
  let w := baseWeights G
  have eqw (w : Weights G) :
      corr w t b * corr w b a * corr w a y = response w t y :=
    valid_moments hr hir f hf hvalid w
  by_cases ht : Reach G t y
  · have visit (o : Fin n) (hto : t ≠ o) (ho : o = a ∨ o = b) :
        ¬ Reach (bar G {o}) t y := by
      intro h
      let H := isolate G o
      have hsub : H.Sub G := isolate_sub G o
      have hrH v p (hp : p ∈ H v) := hr v p (hsub v hp)
      have hvalidH : ValidAll H (F.map f) (f 0) (f 1) :=
        fun card => (hvalid card).anti hsub
      let wH := baseWeights H
      have hEq : corr wH t b * corr wH b a * corr wH a y = response wH t y :=
        valid_moments hrH hir f hf hvalidH wH
      have hPos := (response_pos_iff hrH hir wH t y).mpr (reach_isolate hto h)
      have hzero : corr wH b a = 0 := by
        apply le_antisymm _ (corr_nonneg hrH hir wH b a)
        apply le_of_not_gt
        rw [corr_pos_iff hrH hir wH]
        change ¬ ∃ p, Reach (isolate G o) p b ∧ Reach (isolate G o) p a
        rcases ho with rfl | rfl
        · exact fun ⟨q, hqb, hqa⟩ => isolate_no_common G (Ne.symm hba) ⟨q, hqa, hqb⟩
        · exact isolate_no_common G hba
      rw [hzero, mul_zero, zero_mul] at hEq
      exact (ne_of_gt hPos) hEq.symm
    have hcutB := visit b htb (Or.inr rfl)
    have hcutA := visit a hta (Or.inl rfl)
    obtain ⟨htb', hby'⟩ := (reach_bar_split (b := b) ht).resolve_left hcutB
    obtain ⟨hta', hay'⟩ := (reach_bar_split (b := a) ht).resolve_left hcutA
    have htbRank := (reach_rank hr htb').resolve_left htb
    have hba' : Reach G b a := by
      by_contra hn
      have hbya : Reach (bar G {a}) b y :=
        (reach_bar_split (b := a) hby').resolve_right (fun h => hn h.1)
      have hcutTA : ¬ Reach (bar G {a}) t b := fun h => hcutA (h.trans hbya)
      have hab' := ((reach_bar_split (b := a) htb').resolve_left hcutTA).2
      have habRank := (reach_rank hr hab').resolve_left (Ne.symm hba)
      let d := response w t b * response w b y
      have hd : 0 < d := mul_pos ((response_pos_iff hr hir w t b).mpr htb')
        ((response_pos_iff hr hir w b y).mpr hby')
      let c := min (1 / 2 : ℝ) (d / 2)
      have hc : 0 < c := lt_min (by norm_num) (by linarith)
      have hcd : c < d := (min_le_right _ _).trans_lt (by linarith)
      have hc' : c ≤ 1 := (min_le_left _ _).trans (by norm_num)
      let w' := scaledWeights w b c hc hc'
      have he : response w' t y = c * d := by
        rw [response_factor hr hir w' t b y hcutB]
        change response (scaledWeights w b c hc hc') t b *
          response (scaledWeights w b c hc hc') b y = _
        rw [response_scale_to hr hir w t b htb, response_scale_from hr hir w b c hc hc']
        simp only [d, mul_assoc]
      have hi₁ : corr w' t b ≤ c := corr_scale_to_le hr hir w t b htbRank c hc hc'
      have hi₂ : corr w' b a ≤ c := by
        rw [corr_symm w' b a]
        exact corr_scale_to_le hr hir w a b habRank c hc hc'
      have hh := mul_le_mul hi₁ hi₂ (corr_nonneg hr hir w' b a) hc.le
      have hbnd := mul_le_of_le_one_right
        (mul_nonneg (corr_nonneg hr hir w' t b) (corr_nonneg hr hir w' b a))
        (corr_le_one hG w' a y)
      have hlt := mul_lt_mul_of_pos_left hcd hc
      exact (ne_of_lt ((hbnd.trans hh).trans_lt hlt)) ((eqw w').trans he)
    have hbaRank := (reach_rank hr hba').resolve_left hba
    have hnab : ¬ Reach G a b := fun h =>
      (not_lt_of_ge hbaRank.le) ((reach_rank hr h).resolve_left (Ne.symm hba))
    have hayb : Reach (bar G {b}) a y :=
      (reach_bar_split (b := b) hay').resolve_right (fun h => hnab h.1)
    have hcutTBA : ¬ Reach (bar G {b}) t a := fun h => hcutB (h.trans hayb)
    have hFactor : response w t y = response w t b * response w b a * response w a y := by
      rw [response_factor hr hir w t a y hcutA, response_factor hr hir w t b a hcutTBA]
    obtain ⟨e₁, e₂, e₃⟩ := chain_comparison
      ((response_pos_iff hr hir w t b).mpr htb')
      ((response_pos_iff hr hir w b a).mpr hba')
      ((response_pos_iff hr hir w a y).mpr hay')
      (response_le_corr hr hir w t b) (response_le_corr hr hir w b a)
      (response_le_corr hr hir w a y) ((eqw w).trans hFactor)
    have dsep (u v : Fin n) (hne : u ≠ v) (e : corr w u v = response w u v) :
        DSep (under G {u}) {u} {v} ∅ := by
      apply dsep_of_no_common
      intro hc
      exact (ne_of_lt (response_lt_corr hr hir w u v hne hc)) e.symm
    exact Or.inr (Or.inr (Or.inr ⟨ht, hcutB, hcutA, hba',
      dsep t b htb e₁, dsep b a hba e₂, dsep a y hay e₃⟩))
  · by_cases h1 : DSep G {t} {b} ∅
    · exact Or.inl ⟨ht, h1⟩
    by_cases h2 : DSep G {b} {a} ∅
    · exact Or.inr (Or.inl ⟨ht, h2⟩)
    by_cases h3 : DSep G {a} {y} ∅
    · exact Or.inr (Or.inr (Or.inl ⟨ht, h3⟩))
    have getPos (u v : Fin n) (h : ¬ DSep G {u} {v} ∅) : 0 < corr w u v := by
      apply (corr_pos_iff hr hir w u v).mpr
      by_contra hn
      exact h (dsep_of_no_common G u v hn)
    have hp := mul_pos (mul_pos (getPos t b h1) (getPos b a h2)) (getPos a y h3)
    rw [eqw w, response_zero hr hir w t y ht] at hp
    exact (lt_irrefl 0 hp).elim

end

end IdTheory.Discovered.Shape00

example : IdTheory.Necessary IdTheory.Discovered.Shape00.F IdTheory.Discovered.Shape00.C :=
  IdTheory.Discovered.Shape00.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape00.F IdTheory.Discovered.Shape00.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape00.necessary

#print axioms IdTheory.Discovered.Shape00.necessary
