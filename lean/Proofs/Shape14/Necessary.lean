import IdTheory

namespace IdTheory.Discovered.Shape14

open IdTheory Finset

/-- The shape: sum_{a} P(a | t) P(y | a). -/
def F : Term (Fin 3) := { summed := {2}, factors := [(2, {0}), (1, {2})] }

/-- The criterion: ((({T} ⊥ {Y} | {} in G[bar T]) ∧ ({T} ⊥ {A} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[bar T]) ∧ ({A} ⊥ {Y} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A} in G))). -/
def C : Crit 3 := (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [2] [])) (.or (.and (.dsep ⟨[0], []⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [0] [1] [2]))))
set_option maxHeartbeats 2000000

section GraphLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private inductive Reach (G : Graph ι) (u : ι) : ι → Prop
  | refl : Reach G u u
  | step {v w : ι} : Reach G u v → v ∈ G w → Reach G u w

private theorem Reach.mono {G H : Graph ι} {u v : ι}
    (h : Reach G u v) (sub : G.Sub H) : Reach H u v := by
  induction h with
  | refl => exact .refl
  | step _ e ih => exact .step ih (sub _ e)

private theorem Reach.trans {G : Graph ι} {u v w : ι}
    (h : Reach G u v) (j : Reach G v w) : Reach G u w := by
  induction j with
  | refl => exact h
  | step _ e ih => exact .step ih e

private theorem Reach.le_rank {G : Graph ι} {u v : ι} (h : Reach G u v)
    {rank : ι → ℕ} (hr : ∀ i j, j ∈ G i → rank j < rank i) :
    rank u ≤ rank v := by
  induction h with
  | refl => rfl
  | step _ e ih => exact le_trans ih (hr _ _ e).le

private theorem Reach.lt_rank {G : Graph ι} {u v : ι} (h : Reach G u v)
    (hne : u ≠ v) {rank : ι → ℕ} (hr : ∀ i j, j ∈ G i → rank j < rank i) :
    rank u < rank v := by
  cases h with
  | refl => exact (hne rfl).elim
  | step p e => exact lt_of_le_of_lt (p.le_rank hr) (hr _ _ e)

private theorem under_sub (G : Graph ι) (u : ι) : (under G {u}).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

private theorem bar_sub (G : Graph ι) (u : ι) : (bar G {u}).Sub G := by
  intro i j h
  by_cases e : i = u <;> simpa [bar, e] using h

private theorem Reach.cut {G : Graph ι} {u v : ι} (h : Reach G u v) (a : ι) :
    Reach (under G {a}) u v ∨ (Reach G u a ∧ Reach G a v) := by
  induction h with
  | refl => exact Or.inl .refl
  | @step p q path e ih =>
    by_cases he : p = a
    · subst p
      exact Or.inr ⟨path, .step .refl e⟩
    · rcases ih with ih | ⟨h₁, h₂⟩
      · exact Or.inl (.step ih (by simpa [under, he] using e))
      · exact Or.inr ⟨h₁, .step h₂ e⟩

private theorem Reach.to_cut {G : Graph ι} {u a : ι} (h : Reach G u a)
    {rank : ι → ℕ} (hr : ∀ i j, j ∈ G i → rank j < rank i) :
    Reach (under G {a}) u a := by
  cases h with
  | refl => exact .refl
  | @step p _ path e =>
    by_cases hp : p = a
    · subst p
      exact (lt_irrefl _ (hr _ _ e)).elim
    · rcases path.cut a with h' | ⟨_, h'⟩
      · exact .step h' (by simpa [under, hp] using e)
      · exact (not_lt_of_ge (h'.le_rank hr) (hr _ _ e)).elim

private theorem Reach.cut_source {G : Graph ι} {u v : ι}
    (h : Reach (under G {u}) u v) : u = v := by
  induction h with
  | refl => rfl
  | step _ e ih => subst_vars; simp [under] at e

private theorem Reach.bar_target {G : Graph ι} {u v : ι}
    (h : Reach (bar G {v}) u v) : u = v := by
  cases h with
  | refl => rfl
  | step _ e => simp [bar] at e

private theorem ancestors_reach {G : Graph ι} {S : Finset ι} {u : ι}
    (h : u ∈ ancestors G S) : ∃ v ∈ S, Reach G u v := by
  have inner : ∀ (k : ℕ) (i : ι), i ∈ (addParents G)^[k] S →
      ∃ v ∈ S, Reach G i v := by
    intro k
    induction k with
    | zero => intro i hi; exact ⟨i, hi, .refl⟩
    | succ k ih =>
      intro i hi
      rw [Function.iterate_succ_apply'] at hi
      simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi
      rcases hi with hi | ⟨j, hj, e⟩
      · exact ih i hi
      · obtain ⟨v, hv, p⟩ := ih j hj
        exact ⟨v, hv, (Reach.step .refl e).trans p⟩
  exact inner _ _ h

-- A predicate preserved by moral adjacency separates the endpoints.
private theorem dsep_of_invariant {G : Graph ι} {x y : ι} {Z : Finset ι}
    (P : ι → Prop) (hx : P x) (hy : ¬ P y)
    (stable : ∀ i j, i ∉ Z → j ∉ Z →
      moralAdj G (ancestors G ({x} ∪ {y} ∪ Z)) i j → (P i ↔ P j)) :
    DSep G {x} {y} Z := by
  have one (u v : ι) (A : Finset ι) (Q : ι → Prop) (hu : Q u) (hv : ¬ Q v)
      (hs : ∀ i j, i ∉ Z → j ∉ Z → moralAdj G A i j → Q i → Q j) :
      Disjoint ((addNeighbours G A Z)^[Fintype.card ι] ({u} \ Z)) ({v} \ Z) := by
    have aux : ∀ (n : ℕ) (i : ι), i ∈ (addNeighbours G A Z)^[n] ({u} \ Z) →
        i ∉ Z ∧ Q i := by
      intro n
      induction n with
      | zero =>
        intro i hi
        have e := mem_sdiff.mp hi
        exact ⟨e.2, (mem_singleton.mp e.1).symm ▸ hu⟩
      | succ n ind =>
        intro i hi
        rw [Function.iterate_succ_apply'] at hi
        simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hi
        rcases hi with hi | ⟨hz, j, hj, e⟩
        · exact ind i hi
        · exact ⟨hz, hs j i (ind j hj).1 hz e (ind j hj).2⟩
    refine disjoint_left.mpr fun i hi hj => hv ?_
    simpa only [mem_singleton.mp (mem_sdiff.mp hj).1] using (aux _ _ hi).2
  constructor
  · exact one x y _ P hx hy fun i j hi hj e => (stable i j hi hj e).mp
  · have he : ({y} : Finset ι) ∪ {x} ∪ Z = {x} ∪ {y} ∪ Z := by
      rw [union_comm ({y} : Finset ι) {x}]
    unfold DSepDir
    rw [he]
    exact one y x _ (fun i => ¬ P i) hy (not_not_intro hx)
      fun i j hi hj e hni hpj => hni ((stable i j hi hj e).mpr hpj)

private theorem marginal_sep {G : Graph ι} {x y : ι}
    (h : ¬ ∃ u, Reach G u x ∧ Reach G u y) : DSep G {x} {y} ∅ := by
  apply dsep_of_invariant (fun i => Reach G i x) Reach.refl
  · exact fun p => h ⟨y, p, .refl⟩
  · intro i j _ _ ⟨hi, hj, e⟩
    have dichotomy {v : ι} (hv : v ∈ ancestors G ({x} ∪ {y} ∪ ∅)) :
        Reach G v x ∨ Reach G v y := by
      obtain ⟨w, hw, p⟩ := ancestors_reach hv
      simp only [union_empty, mem_union, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Or.inl p
      · exact Or.inr p
    have forward {u v : ι} (hv : v ∈ ancestors G ({x} ∪ {y} ∪ ∅))
        (edge : u ∈ G v) : Reach G u x ↔ Reach G v x := by
      refine ⟨fun px => ?_, fun p => (Reach.step .refl edge).trans p⟩
      rcases dichotomy hv with p | p
      · exact p
      · exact (h ⟨u, px, (Reach.step .refl edge).trans p⟩).elim
    rcases e with e | e | ⟨c, hc, ei, ej⟩
    · exact (forward hi e).symm
    · exact forward hj e
    · exact (forward hc ei).trans (forward hc ej).symm

private theorem no_directed_bar_sep {G : Graph ι} {t y : ι}
    (h : ¬ Reach G t y) : DSep (bar G {t}) {t} {y} ∅ := by
  apply marginal_sep
  rintro ⟨u, ht, hy⟩
  have e := ht.bar_target
  subst u
  exact h (hy.mono (bar_sub G t))

private theorem conditional_sep {G : Graph ι} {t a y : ι}
    {rank : ι → ℕ} (hr : ∀ i j, j ∈ G i → rank j < rank i)
    (hty : Reach G t y) (ha : Reach G a y)
    (hbypass : ¬ Reach (under G {a}) t y)
    (hn : ¬ ∃ u, Reach (under G {a}) u a ∧ Reach (under G {a}) u y) :
    DSep G {t} {y} {a} := by
  apply (dsep_of_invariant (P := fun i => ¬ Reach (under G {a}) i y)) hbypass
      (not_not_intro Reach.refl)
  intro i j hi hj ⟨hiA, hjA, e⟩
  have toY {v : ι} (hv : v ∈ ancestors G ({t} ∪ {y} ∪ {a})) : Reach G v y := by
    obtain ⟨w, hw, p⟩ := ancestors_reach hv
    simp only [mem_union, mem_singleton] at hw
    rcases hw with (rfl | rfl) | rfl
    · exact p.trans hty
    · exact p
    · exact p.trans ha
  have forward {u v : ι} (hu : u ≠ a)
      (hv : v ∈ ancestors G ({t} ∪ {y} ∪ {a})) (edge : u ∈ G v) :
      Reach (under G {a}) u y ↔ Reach (under G {a}) v y := by
    have ed : u ∈ under G {a} v := by simpa [under, hu] using edge
    refine ⟨fun p => ?_, fun p => (Reach.step .refl ed).trans p⟩
    rcases (toY hv).cut a with p' | ⟨q, _⟩
    · exact p'
    · exact (hn ⟨u, (Reach.step .refl ed).trans (q.to_cut hr), p⟩).elim
  have eqv : Reach (under G {a}) i y ↔ Reach (under G {a}) j y := by
    have hi' : i ≠ a := by simpa using hi
    have hj' : j ≠ a := by simpa using hj
    rcases e with e | e | ⟨c, hc, ei, ej⟩
    · exact (forward hj' hiA e).symm
    · exact forward hi' hjA e
    · exact (forward hi' hc ei).trans (forward hj' hc ej).symm
  exact not_congr eqv

private theorem under_sep {G : Graph ι} {t a y : ι}
    {rank : ι → ℕ} (hr : ∀ i j, j ∈ G i → rank j < rank i)
    (hta : Reach G t a)
    (hn₁ : ¬ ∃ u, Reach (under G {t}) u t ∧ Reach (under G {t}) u a)
    (hn₂ : ¬ ∃ u, Reach (under G {a}) u a ∧ Reach (under G {a}) u y) :
    DSep (under G {t}) {t} {y} ∅ := by
  apply marginal_sep
  rintro ⟨u, ut, uy⟩
  rcases uy.cut a with p | ⟨p, _⟩
  · exact hn₂ ⟨u, ((ut.mono (under_sub G t)).trans hta).to_cut hr,
      p.mono (fun i j e => mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp e).1).1, (mem_sdiff.mp e).2⟩)⟩
  · exact hn₁ ⟨u, ut, p⟩

end GraphLemmas

noncomputable section

section Binary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def signBit (v : Fin 2) : ℝ := if v = 1 then 1 else -1

private theorem sign_sq (v : Fin 2) : signBit v * signBit v = 1 := by
  unfold signBit
  split <;> norm_num

private theorem sign_abs (v : Fin 2) : |signBit v| = 1 := by
  unfold signBit
  split <;> norm_num

private def weight (ι : Type*) [Fintype ι] : ℝ :=
  1 / (2 * ((Fintype.card ι : ℝ) + 1))

private theorem weight_pos : 0 < weight ι := by
  unfold weight
  positivity

private def bias (G : Graph ι) (i : ι) (z : ι → Fin 2) : ℝ :=
  weight ι * ∑ j ∈ G i, signBit (z j)

private theorem bias_abs (G : Graph ι) (i : ι) (z : ι → Fin 2) : |bias G i z| ≤ 1 / 2 := by
  rw [bias, abs_mul, abs_of_pos weight_pos]
  have h := Finset.abs_sum_le_sum_abs (fun j => signBit (z j)) (G i)
  simp only [sign_abs, sum_const, nsmul_eq_mul, mul_one] at h
  have hc : ((G i).card : ℝ) ≤ Fintype.card ι := by exact_mod_cast (G i).card_le_univ
  refine (mul_le_mul_of_nonneg_left (h.trans hc) weight_pos.le).trans ?_
  unfold weight
  have hd : (0 : ℝ) < 2 * ((Fintype.card ι : ℝ) + 1) := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hd]
  linarith

private theorem bias_local (G : Graph ι) (i : ι) (z z' : ι → Fin 2)
    (he : ∀ j ∈ G i, z j = z' j) : bias G i z = bias G i z' := by
  unfold bias
  rw [sum_congr rfl fun j hj => congrArg signBit (he j hj)]

private def binary (G : Graph ι) : Model G (fun _ : ι => Fin 2) where
  cpt i z v := (1 + signBit v * bias G i z) / 2
  local_ i z z' h := by rw [bias_local G i z z' h]
  pos i z v := by
    have h := abs_le.mp (bias_abs G i z)
    unfold signBit
    split <;> linarith
  norm i z := by rw [Fin.sum_univ_two]; norm_num [signBit]; ring

private def expectation (f H : (ι → Fin 2) → ℝ) : ℝ := ∑ z, f z * H z

private theorem common_row (G : Graph ι) (i : ι) (z : ι → Fin 2) :
    ∑ v, (binary G).cpt i z v * (signBit v - bias G i z) = 0 := by
  rw [Fin.sum_univ_two]
  change (1 + signBit 0 * bias G i z) / 2 * (signBit 0 - bias G i z) +
    (1 + signBit 1 * bias G i z) / 2 * (signBit 1 - bias G i z) = 0
  norm_num [signBit]
  ring

-- Tilt one conditional table by its centered sign. Normalization of the two
-- truncated products then gives the signed moment identity.
private theorem expectation_row {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i)
    (X : Finset ι) (x : ι → Fin 2) {i : ι} (hi : i ∉ X)
    (D : Finset ι) (hD : ∀ j ∈ D, rank j < rank i)
    (H : (ι → Fin 2) → ℝ) (hH : ∀ z, |H z| ≤ 1)
    (hlocal : ∀ z z' : ι → Fin 2, (∀ j ∈ D, z j = z' j) → H z = H z') :
    expectation ((binary G).doJoint X x) (fun z => H z * signBit (z i)) =
    expectation ((binary G).doJoint X x) (fun z => H z * bias G i z) := by
  classical
  let G' : Graph ι := fun j => if j = i then G j ∪ D else G j
  let k (z : ι → Fin 2) (v : Fin 2) : ℝ :=
    H z * (signBit v - bias G i z) / 4
  let M : Model G' (fun _ : ι => Fin 2) :=
    { cpt := fun j z v => (binary G).cpt j z v * (if j = i then 1 + k z v else 1)
      local_ := by
        intro j z z' h
        by_cases e : j = i
        · subst j
          have heG : ∀ j ∈ G i, z j = z' j :=
            fun j hj => h j (by simp [G', hj])
          have heD : ∀ j ∈ D, z j = z' j :=
            fun j hj => h j (by simp [G', hj])
          rw [(binary G).local_ _ _ _ heG]
          simp only [k, hlocal z z' heD, bias_local G i z z' heG]
        · have heG : ∀ d ∈ G j, z d = z' d :=
            fun d hd => h d (by simpa [G', e] using hd)
          rw [(binary G).local_ _ _ _ heG]
          simp [e]
      pos := by
        intro j z v
        apply mul_pos ((binary G).pos _ _ _)
        split
        · have hb : |signBit v - bias G i z| ≤ 1 + 1 / 2 :=
            (abs_sub _ _).trans (by rw [sign_abs]; linarith [bias_abs G i z])
          have hh := mul_le_mul (hH z) hb (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
          rw [← abs_mul] at hh
          have hh' := (abs_le.mp hh).1
          dsimp [k]
          linarith
        · norm_num
      norm := by
        intro j z
        by_cases e : j = i
        · subst j
          simp only [ite_true]
          have eq (v : Fin 2) :
              (binary G).cpt i z v * (1 + k z v) =
              (binary G).cpt i z v + (H z / 4) *
                ((binary G).cpt i z v * (signBit v - bias G i z)) := by
            dsimp [k]
            ring
          simp only [eq, sum_add_distrib, ← mul_sum, (binary G).norm, common_row,
            mul_zero, add_zero]
        · simp only [ite_eq_right e, mul_one, (binary G).norm] }
  have hr' : Acyclic G' := by
    refine ⟨rank, fun j d hd => ?_⟩
    by_cases e : j = i
    · subst j
      simp only [G', ite_eq_left rfl, mem_union] at hd
      exact hd.elim (hr _ _) (hD _)
    · exact hr _ _ (by simpa [G', e] using hd)
  have hprod (z : ι → Fin 2) :
      M.doJoint X x z = (binary G).doJoint X x z * (1 + k z (z i)) := by
    unfold Model.doJoint
    split_ifs
    · have his : i ∈ (univ : Finset ι) \ X := by simpa using hi
      have e : (∏ j ∈ (univ : Finset ι) \ X, if j = i then 1 + k z (z j) else 1) =
          1 + k z (z i) := by
        rw [← Finset.mul_prod_erase _ _ his]
        rw [Finset.prod_eq_one]
        · simp
        · intro j hj
          rw [ite_eq_right (ne_of_mem_erase hj)]
      change (∏ j ∈ univ \ X, (binary G).cpt j z (z j) *
          (if j = i then 1 + k z (z j) else 1)) = _
      rw [Finset.prod_mul_distrib, e]
    · ring
  have eqsum := M.sum_doJoint hr' X x
  simp only [hprod] at eqsum
  have hterm (z : ι → Fin 2) : (binary G).doJoint X x z * (1 + k z (z i)) =
      (binary G).doJoint X x z +
      ((binary G).doJoint X x z * (H z * signBit (z i)) -
        (binary G).doJoint X x z * (H z * bias G i z)) / 4 := by
    dsimp [k]
    ring
  simp only [hterm, sum_add_distrib, ← sum_div, sum_sub_distrib,
    (binary G).sum_doJoint ⟨rank, hr⟩] at eqsum
  unfold expectation
  linarith

private theorem expectation_step {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i)
    (X : Finset ι) (x : ι → Fin 2) {i : ι} (hi : i ∉ X)
    (D : Finset ι) (hD : ∀ j ∈ D, rank j < rank i)
    (H : (ι → Fin 2) → ℝ) (hH : ∀ z, |H z| ≤ 1)
    (hlocal : ∀ z z' : ι → Fin 2, (∀ j ∈ D, z j = z' j) → H z = H z') :
    expectation ((binary G).doJoint X x) (fun z => H z * signBit (z i)) =
    weight ι * ∑ j ∈ G i, expectation ((binary G).doJoint X x)
      (fun z => H z * signBit (z j)) := by
  rw [expectation_row hr X x hi D hD H hH hlocal]
  simp only [expectation, bias]
  calc
    _ = ∑ z, weight ι * ∑ j ∈ G i,
        (binary G).doJoint X x z * (H z * signBit (z j)) := by
      refine sum_congr rfl fun z _ => ?_
      simp only [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      ring
    _ = _ := by rw [← mul_sum, sum_comm]

private def high : ι → Fin 2 := fun _ => 1

private def meanBit (G : Graph ι) (i : ι) : ℝ :=
  expectation (binary G).joint (fun z => signBit (z i))

private def gain (G : Graph ι) (t i : ι) : ℝ :=
  expectation ((binary G).doJoint {t} high) (fun z => signBit (z i))

private def cov (G : Graph ι) (i j : ι) : ℝ :=
  expectation (binary G).joint (fun z => signBit (z j) * signBit (z i))

private theorem cov_comm (G : Graph ι) (i j : ι) : cov G i j = cov G j i := by
  simp only [cov, mul_comm (signBit _) (signBit _)]

private theorem joint_norm {G : Graph ι} (hG : Acyclic G) : ∑ z, (binary G).joint z = 1 := by
  simpa only [(binary G).doJoint_empty high] using (binary G).sum_doJoint hG ∅ high

private theorem cov_self {G : Graph ι} (hG : Acyclic G) (i : ι) : cov G i i = 1 := by
  simp only [cov, expectation, sign_sq, mul_one, joint_norm hG]

private theorem mean_zero {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) (i : ι) : meanBit G i = 0 := by
  have aux : ∀ m : ℕ, ∀ j : ι, rank j = m → meanBit G j = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro j hj
      have st := expectation_step hr ∅ high (i := j) (notMem_empty _) ∅
        (by simp) (fun _ => 1) (by simp) (by simp)
      simp only [(binary G).doJoint_empty high, one_mul] at st
      change meanBit G j = weight ι * ∑ d ∈ G j, meanBit G d at st
      rw [st, Finset.sum_eq_zero (fun d hd => ih (rank d) (hj ▸ hr _ _ hd) d rfl), mul_zero]
  exact aux _ i rfl

private theorem gain_self {G : Graph ι} (hG : Acyclic G) (t : ι) : gain G t t = 1 := by
  have eq (z : ι → Fin 2) : (binary G).doJoint {t} high z * signBit (z t) =
      (binary G).doJoint {t} high z := by
    by_cases e : z t = 1
    · simp [e, signBit]
    · simp [Model.doJoint, high, e]
  simp only [gain, expectation, eq, (binary G).sum_doJoint hG]

private theorem gain_step {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) {t i : ι} (e : i ≠ t) :
    gain G t i = weight ι * ∑ j ∈ G i, gain G t j := by
  simpa only [one_mul, gain] using expectation_step hr {t} high (i := i)
    (by simpa using e) ∅ (by simp) (fun _ => 1) (by simp) (by simp)

private theorem cov_step {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) {i j : ι} (e : rank j < rank i) :
    cov G i j = weight ι * ∑ u ∈ G i, cov G u j := by
  simpa only [(binary G).doJoint_empty high, cov] using
    expectation_step hr ∅ high (i := i) (notMem_empty _) {j}
      (by simpa using e) (fun z => signBit (z j)) (by simp [sign_abs])
      (fun z z' h => congrArg signBit (h j (mem_singleton_self j)))

private theorem gain_graph {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) (t i : ι) :
    0 ≤ gain G t i ∧ (0 < gain G t i ↔ Reach G t i) := by
  have aux : ∀ m : ℕ, ∀ i : ι, rank i = m →
      0 ≤ gain G t i ∧ (0 < gain G t i ↔ Reach G t i) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hmi
      subst m
      by_cases e : i = t
      · subst i
        rw [gain_self ⟨rank, hr⟩]
        exact ⟨zero_le_one, fun _ => .refl, fun _ => zero_lt_one⟩
      rw [gain_step hr e]
      have hk (j : ι) (hj : j ∈ G i) := ih (rank j) (hr _ _ hj) j rfl
      refine ⟨mul_nonneg weight_pos.le (Finset.sum_nonneg fun j hj => (hk j hj).1), ?_⟩
      constructor
      · intro hp
        by_contra h
        have he : ∑ j ∈ G i, gain G t j = 0 := by
          refine sum_eq_zero fun j hj => le_antisymm (le_of_not_gt ?_) (hk j hj).1
          exact fun hpos => h (.step ((hk j hj).2.mp hpos) hj)
        rw [he, mul_zero] at hp
        exact (lt_irrefl _ hp)
      · intro p
        cases p with
        | refl => exact (e rfl).elim
        | step p hj =>
          exact mul_pos weight_pos (Finset.sum_pos' (fun j h => (hk j h).1)
            ⟨_, hj, (hk _ hj).2.mpr p⟩)
  exact aux _ i rfl

private theorem gain_zero {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) {t i : ι} (hn : ¬ Reach G t i) :
    gain G t i = 0 :=
  le_antisymm (le_of_not_gt fun hp => hn ((gain_graph hr t i).2.mp hp)) (gain_graph hr t i).1

private def Common (G : Graph ι) (i j : ι) : Prop := ∃ u, Reach G u i ∧ Reach G u j

private theorem common_comm {G : Graph ι} {i j : ι} : Common G i j ↔ Common G j i :=
  ⟨fun ⟨u, p, q⟩ => ⟨u, q, p⟩, fun ⟨u, p, q⟩ => ⟨u, q, p⟩⟩

private theorem common_step {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) {i j : ι} (h : rank j < rank i) :
    Common G i j ↔ ∃ k ∈ G i, Common G k j := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, p, q⟩
    cases p with
    | refl => exact (not_le_of_gt h (q.le_rank hr)).elim
    | step p he => exact ⟨_, he, _, p, q⟩
  · rintro ⟨k, hk, u, p, q⟩
    exact ⟨u, .step p hk, q⟩

private theorem cov_graph {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) (hinj : Function.Injective rank) (i j : ι) :
    0 ≤ cov G i j ∧ (0 < cov G i j ↔ Common G i j) := by
  have aux : ∀ m : ℕ, ∀ i j : ι, rank i + rank j = m →
      0 ≤ cov G i j ∧ (0 < cov G i j ↔ Common G i j) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i j e
      have poscase (i j : ι) (e : rank i + rank j = m) (h : rank j < rank i) :
          0 ≤ cov G i j ∧ (0 < cov G i j ↔ Common G i j) := by
        have hk (k : ι) (hk : k ∈ G i) :=
          ih (rank k + rank j) (by have := hr _ _ hk; omega) k j rfl
        rw [cov_step hr h, common_step hr h]
        refine ⟨mul_nonneg weight_pos.le (sum_nonneg fun k hk' => (hk k hk').1), ?_⟩
        constructor
        · intro hp
          by_contra hc
          have he : ∑ k ∈ G i, cov G k j = 0 := by
            refine sum_eq_zero fun k hki => le_antisymm (le_of_not_gt ?_) (hk k hki).1
            exact fun hpos => hc ⟨k, hki, (hk k hki).2.mp hpos⟩
          rw [he, mul_zero] at hp
          exact lt_irrefl _ hp
        · rintro ⟨k, hki, p⟩
          exact mul_pos weight_pos (sum_pos' (fun l hl => (hk l hl).1)
            ⟨k, hki, (hk k hki).2.mpr p⟩)
      rcases lt_trichotomy (rank j) (rank i) with h | h | h
      · exact poscase i j e h
      · have he := hinj h
        subst i
        rw [cov_self ⟨rank, hr⟩]
        exact ⟨zero_le_one, fun _ => ⟨j, .refl, .refl⟩, fun _ => zero_lt_one⟩
      · rw [cov_comm G i j, common_comm]
        exact poscase j i (by omega) h
  exact aux _ i j rfl

-- A common ancestor in the graph with outgoing edges cut forces a strict
-- excess of observational covariance over the interventional mean.
private theorem gain_cov {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) (hinj : Function.Injective rank) (t i : ι) :
    gain G t i ≤ cov G i t ∧
      (i ≠ t → Common (under G {t}) i t → gain G t i < cov G i t) := by
  have hu : ∀ i j, j ∈ under G {t} i → rank j < rank i :=
    fun i j h => hr i j (under_sub G t i h)
  have aux : ∀ m : ℕ, ∀ i : ι, rank i = m →
      gain G t i ≤ cov G i t ∧
        (i ≠ t → Common (under G {t}) i t → gain G t i < cov G i t) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hmi
      subst m
      rcases lt_trichotomy (rank t) (rank i) with h | h | h
      · have hit : i ≠ t := fun e => (ne_of_gt h) (congrArg rank e)
        have hk (k : ι) (hk : k ∈ G i) := ih (rank k) (hr _ _ hk) k rfl
        rw [gain_step hr hit, cov_step hr h]
        refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun k hk' => (hk k hk').1)
          weight_pos.le, fun _ hc => ?_⟩
        obtain ⟨k, hki, hc'⟩ := (common_step hu h).mp hc
        have he := mem_sdiff.mp hki
        exact mul_lt_mul_of_pos_left (sum_lt_sum (fun l hl => (hk l hl).1)
          ⟨k, he.1, (hk k he.1).2 (by simpa using he.2) hc'⟩) weight_pos
      · have he := hinj h
        subst i
        rw [gain_self ⟨rank, hr⟩, cov_self ⟨rank, hr⟩]
        exact ⟨le_rfl, fun hn => (hn rfl).elim⟩
      · have e := gain_zero hr (t := t) (i := i) (fun p => (not_le_of_gt h) (p.le_rank hr))
        rw [e]
        refine ⟨(cov_graph hr hinj i t).1, fun _ ⟨u, p, q⟩ => ?_⟩
        exact (cov_graph hr hinj i t).2.mpr ⟨u, p.mono (under_sub G t), q.mono (under_sub G t)⟩
  exact aux _ i rfl

private theorem gain_split {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) {t a : ι} (hta : rank t < rank a) (i : ι) :
    gain G t i = gain (bar G {a}) t i + gain G t a * gain G a i := by
  have hb : ∀ i j, j ∈ bar G {a} i → rank j < rank i :=
    fun i j h => hr i j (bar_sub G a i h)
  have hta' : t ≠ a := fun e => (ne_of_lt hta) (congrArg rank e)
  have aux : ∀ m : ℕ, ∀ i : ι, rank i = m →
      gain G t i = gain (bar G {a}) t i + gain G t a * gain G a i := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hmi
      subst m
      by_cases e : i = t
      · subst i
        rw [gain_self ⟨rank, hr⟩, gain_self ⟨rank, hb⟩, gain_zero hr (t := a) (i := t)
          (fun p => (not_le_of_gt hta) (p.le_rank hr)), mul_zero, add_zero]
      by_cases f : i = a
      · subst i
        rw [gain_self ⟨rank, hr⟩, gain_zero hb (t := t) (i := a)
          (fun p => hta' p.bar_target), mul_one, zero_add]
      have ep : bar G {a} i = G i := by simp [bar, f]
      rw [gain_step hr e, gain_step hb e, gain_step hr f, ep]
      rw [sum_congr rfl fun j hj => ih (rank j) (hr _ _ hj) j rfl,
        sum_add_distrib, ← mul_sum]
      ring
  exact aux _ i rfl

private theorem indicator (u v : Fin 2) :
    (if u = v then 1 else 0 : ℝ) = (1 + signBit u * signBit v) / 2 := by
  have dichotomy (w : Fin 2) : w = 0 ∨ w = 1 := by
    have e : w.val = 0 ∨ w.val = 1 := by omega
    exact e.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rcases dichotomy u with rfl | rfl <;> rcases dichotomy v with rfl | rfl <;>
    norm_num [signBit]

private theorem singleton_marg (f : (ι → Fin 2) → ℝ) (i : ι) (x : ι → Fin 2) :
    marg f {i} x = ((∑ z, f z) +
      signBit (x i) * expectation f (fun z => signBit (z i))) / 2 := by
  unfold marg expectation
  rw [sum_filter, mul_sum, ← sum_add_distrib, sum_div]
  have he (z : ι → Fin 2) :
      (if ∀ j ∈ ({i} : Finset ι), z j = x j then f z else 0) =
        f z * (if z i = x i then 1 else 0) := by
    simp only [mem_singleton, forall_eq]
    split <;> simp
  refine sum_congr rfl fun z _ => ?_
  rw [he, indicator]
  ring

private theorem pair_marg {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) (i j : ι) (x : ι → Fin 2) :
    marg (binary G).joint ({i} ∪ {j}) x =
      (1 + signBit (x i) * signBit (x j) * cov G i j) / 4 := by
  let f := (binary G).joint
  have he (z : ι → Fin 2) :
      (if ∀ k ∈ ({i} ∪ {j} : Finset ι), z k = x k then f z else 0) =
        f z * (if z i = x i then 1 else 0) * (if z j = x j then 1 else 0) := by
    have eq : (∀ k ∈ ({i} ∪ {j} : Finset ι), z k = x k) ↔
        z i = x i ∧ z j = x j := by simp
    rw [show (if ∀ k ∈ ({i} ∪ {j} : Finset ι), z k = x k then f z else 0) =
      (if z i = x i ∧ z j = x j then f z else 0) from if_congr eq rfl rfl]
    by_cases ei : z i = x i <;> by_cases ej : z j = x j <;> simp [ei, ej]
  have hf (z : ι → Fin 2) :
      f z * ((1 + signBit (z i) * signBit (x i)) / 2) *
        ((1 + signBit (z j) * signBit (x j)) / 2) =
      (f z + signBit (x i) * (f z * signBit (z i)) +
        signBit (x j) * (f z * signBit (z j)) +
        (signBit (x i) * signBit (x j)) * (f z * (signBit (z j) * signBit (z i)))) / 4 := by
    ring
  unfold marg
  rw [sum_filter]
  change (∑ z, if ∀ k ∈ ({i} ∪ {j} : Finset ι), z k = x k then f z else 0) = _
  simp only [he, indicator, hf, ← sum_div, sum_add_distrib, ← mul_sum]
  change ((∑ z, (binary G).joint z) + signBit (x i) * meanBit G i +
    signBit (x j) * meanBit G j + signBit (x i) * signBit (x j) * cov G i j) / 4 = _
  rw [joint_norm ⟨rank, hr⟩, mean_zero hr i, mean_zero hr j]
  ring

private theorem binary_cond {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) (i j : ι) (x : ι → Fin 2) :
    cond (binary G).joint {i} {j} x =
      (1 + signBit (x i) * signBit (x j) * cov G i j) / 2 := by
  rw [cond, pair_marg hr, singleton_marg, joint_norm ⟨rank, hr⟩]
  change (_ / ((1 + signBit (x j) * meanBit G j) / 2)) = _
  rw [mean_zero hr j]
  ring

private theorem binary_effect {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) (t y : ι) :
    (binary G).effect t y high = (1 + gain G t y) / 2 := by
  rw [Model.effect, singleton_marg, (binary G).sum_doJoint ⟨rank, hr⟩]
  simp only [high, signBit, eq_self, ite_true, one_mul, gain]

private def boundTerm (t y a : ι) : Term ι :=
  { summed := {a}, factors := [(a, {t}), (y, {a})] }

private theorem binary_eval {G : Graph ι} {rank : ι → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) {t y a : ι}
    (hta : t ≠ a) (hya : y ≠ a) :
    (boundTerm t y a).eval (binary G).joint high =
      (1 + cov G a t * cov G y a) / 2 := by
  unfold Term.eval
  change ∑ z ∈ off {a} high, cond (binary G).joint {a} {t} z *
    (cond (binary G).joint {y} {a} z * 1) = _
  simp only [mul_one]
  rw [← LawfulSingleton.insert_empty_eq, sum_off_insert (notMem_empty a), off_empty, sum_singleton,
    Fin.sum_univ_two]
  simp only [LawfulSingleton.insert_empty_eq, binary_cond hr, Function.update_self, Function.update_of_ne hta,
    Function.update_of_ne hya, high]
  norm_num [signBit]
  ring

private theorem binary_valid {n : ℕ} {G : Graph (Fin n)} {rank : Fin n → ℕ}
    (hr : ∀ i j, j ∈ G i → rank j < rank i) {t y a : Fin n}
    (hta : t ≠ a) (hya : y ≠ a) (v : ValidAll G (boundTerm t y a) t y) :
    gain G t y = cov G a t * cov G y a := by
  have h := v (fun _ => 2) (binary G) high
  rw [binary_eval hr hta hya, binary_effect hr] at h
  linarith

end Binary
end

private theorem Reach.isolate {ι : Type*} [DecidableEq ι] {G : Graph ι}
    {u v a : ι} (p : Reach (under G {a}) u v) (hv : v ≠ a) :
    Reach (bar (under G {a}) {a}) u v := by
  induction p with
  | refl => exact .refl
  | step p e ih =>
    exact .step (ih (by simpa using (mem_sdiff.mp e).2)) (by simpa [bar, hv] using e)

private theorem better_rank {n : ℕ} {G : Graph (Fin n)} (h : Acyclic G) :
    ∃ rank : Fin n → ℕ, Function.Injective rank ∧
      ∀ i j, j ∈ G i → rank j < rank i := by
  obtain ⟨r, hr⟩ := h
  let rank (i : Fin n) := r i * (n + 1) + i.val
  have lt_rank {i j : Fin n} (hij : r i < r j) : rank i < rank j := by
    have e := Nat.mul_le_mul_right (n + 1) (show r i + 1 ≤ r j from hij)
    rw [Nat.add_mul, Nat.one_mul] at e
    have hi := i.isLt
    dsimp [rank]
    omega
  refine ⟨rank, ?_, fun i j h => lt_rank (hr i j h)⟩
  intro i j he
  have r_eq : r i = r j :=
    le_antisymm (le_of_not_gt fun h => (ne_of_gt (lt_rank h)) he)
      (le_of_not_gt fun h => (ne_of_lt (lt_rank h)) he)
  apply Fin.ext
  dsimp [rank] at he
  rw [r_eq] at he
  omega

private theorem necessary_graph {n : ℕ} {G : Graph (Fin n)} (hG : Acyclic G)
    {t y a : Fin n} (hta : t ≠ a) (hya : y ≠ a)
    (valid : ValidAll G (boundTerm t y a) t y) :
    (DSep (bar G {t}) {t} {y} ∅ ∧ DSep G {t} {a} ∅) ∨
      (DSep (bar G {t}) {t} {y} ∅ ∧ DSep G {a} {y} ∅) ∨
      (DSep (under G {t}) {t} {y} ∅ ∧ DSep G {t} {y} {a}) := by
  classical
  obtain ⟨rank, hi, hr⟩ := better_rank hG
  have eq := binary_valid hr hta hya valid
  by_cases path : Reach G t y
  · have bypass : ¬ Reach (under G {a}) t y := by
      intro p
      let H := bar (under G {a}) {a}
      have sub : H.Sub G := fun i j h => under_sub G a i (bar_sub (under G {a}) a i h)
      have hH : ∀ i j, j ∈ H i → rank j < rank i := fun i j hj => hr i j (sub i hj)
      have eqH := binary_valid hH hta hya (fun card => (valid card).anti sub)
      have hc : ¬ Common H y a := by
        rintro ⟨u, py, pa⟩
        have e := pa.bar_target
        subst u
        exact hya ((py.mono (bar_sub (under G {a}) a)).cut_source.symm)
      have cov0 : cov H y a = 0 := le_antisymm
        (le_of_not_gt fun hp => hc ((cov_graph hH hi y a).2.mp hp)) (cov_graph hH hi y a).1
      rw [cov0, mul_zero] at eqH
      exact (ne_of_gt ((gain_graph hH t y).2.mpr (p.isolate hya))) eqH
    obtain ⟨ta, ay⟩ := (path.cut a).resolve_left bypass
    have pos₁ := (gain_graph hr t a).2.mpr ta
    have pos₂ := (gain_graph hr a y).2.mpr ay
    have no_bar : ¬ Reach (bar G {a}) t y := by
      intro p
      rcases p.cut a with q | ⟨q, _⟩
      · exact bypass (q.mono (fun i j e => mem_sdiff.mpr
          ⟨bar_sub G a i (mem_sdiff.mp e).1, (mem_sdiff.mp e).2⟩))
      · exact hta q.bar_target
    have eqPath := gain_split hr (ta.lt_rank hta hr) y
    rw [gain_zero (fun i j hj => hr i j (bar_sub G a i hj)) no_bar, zero_add] at eqPath
    have aa := gain_cov hr hi t a
    have yy := gain_cov hr hi a y
    have eqProd : gain G t a * gain G a y = cov G a t * cov G y a := eqPath.symm.trans eq
    have nc₁ : ¬ Common (under G {t}) t a := by
      intro c
      have lt₁ := aa.2 hta.symm (common_comm.mp c)
      have le₁ := mul_lt_mul_of_pos_right lt₁ pos₂
      have le₂ := mul_le_mul_of_nonneg_left yy.1 (pos₁.le.trans aa.1)
      exact (ne_of_lt (le₁.trans_le le₂)) eqProd
    have nc₂ : ¬ Common (under G {a}) a y := by
      intro c
      have lt₂ := yy.2 hya (common_comm.mp c)
      have le₂ := mul_lt_mul_of_pos_left lt₂ pos₁
      have le₁ := mul_le_mul_of_nonneg_right aa.1 (pos₂.le.trans yy.1)
      exact (ne_of_lt (le₂.trans_le le₁)) eqProd
    exact Or.inr (Or.inr ⟨under_sep hr ta nc₁ nc₂, conditional_sep hr path ay bypass nc₂⟩)
  · have hd := no_directed_bar_sep path
    by_cases c : Common G t a
    · have c' : ¬ Common G a y := by
        intro cy
        have pc := (cov_graph hr hi a t).2.mpr (common_comm.mp c)
        have py := (cov_graph hr hi y a).2.mpr (common_comm.mp cy)
        rw [gain_zero hr path] at eq
        exact (ne_of_gt (mul_pos pc py)) eq.symm
      exact Or.inr (Or.inl ⟨hd, marginal_sep c'⟩)
    · exact Or.inl ⟨hd, marginal_sep c⟩

theorem necessary : Necessary F C := by
  intro n G hG r hr valid
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty,
    LawfulSingleton.insert_empty_eq]
  have he : F.map r = boundTerm (r 0) (r 1) (r 2) := by
    simp [F, Term.map, boundTerm]
  rw [he] at valid
  exact necessary_graph hG (hr.ne (by decide)) (hr.ne (by decide)) valid

end IdTheory.Discovered.Shape14

example : IdTheory.Necessary IdTheory.Discovered.Shape14.F IdTheory.Discovered.Shape14.C :=
  IdTheory.Discovered.Shape14.necessary

example : IdTheory.NecessaryMixed IdTheory.Discovered.Shape14.F IdTheory.Discovered.Shape14.C :=
  IdTheory.Necessary.mixed IdTheory.Discovered.Shape14.necessary

#print axioms IdTheory.Discovered.Shape14.necessary
