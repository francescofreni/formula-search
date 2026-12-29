import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity

namespace IdTheory.Discovered.Shape47

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b | t) (sum_{t} P(t | a) P(y | b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 3}))))))

/-- The criterion: ((({T} ⊥ {A} | {} in G) ∧ ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {B} | {} in G) ∨ ({B} ⊥ {Y} | {T} in G))) ∨ (¬(T ∈ An(Y) in G[bar B]) ∧ ({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[under B])))) ∨ (({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [2] []) (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [3] [1] [0]))) (.and (.not (.anc ⟨[3], []⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.dsep ⟨[], [3]⟩ [3] [1] [0]))))) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], [0]⟩ [0] [1] [])))

/-- When a variable `C` may be removed, from A: ({T} ⊥ {C} | {A} in G); from B: (({T} ⊥ {C} | {B} in G) ∨ ({Y} ⊥ {C} | {T, B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.dsep ⟨[], []⟩ [0] [4] [2]), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [1] [4] [0, 3]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {A} | {} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [2] [])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [3], []] (C_1.pruned D_1))) D
/-
Necessity of Shape47 for sets.

Write Z for role B. Validity on all finite state spaces gives the
binary identity Fits. Its weights are the transition probabilities
from t to a resampled treatment u via A. The response at u = t is
the observational conditional.

* barTest cuts incoming edges at t. The positive probability of
  switching treatment gives the front-door identity on this graph.
* underCase cuts outgoing edges at t. After eliminating irrelevant
  variables of Z, sinkPole tests the remaining conditional denominators.
  orient and sinkExclude ensure the factor contributed by A is nonzero.
* combine gives the direct branch of C when both cuts separate t
  from y given Z and the observational conditional is unbiased.
* In the remaining case frontGood proves the front-door identity
  by randomizing treatment and summing over its parents. Comparing
  the two identities forces zero variance of P(t | A) in models
  with observational bias. Polynomial continuation and completeness
  then give the independence W_1 needed for the step to Shape17.
-/
-- The binary front-door tests and separation lemmas are adapted from SetShape17.
open IdTheory.SetTools IdTheory.SetTools.Binary IdTheory.SetTools.Lines
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

variable {n : ℕ} {G : Graph (Fin n)} {t y k : Fin n}
    {Z B : Finset (Fin n)} {R : Fin 4 → Finset (Fin n)}
abbrev X (n : ℕ) := Fin n → Fin 2

def score (P : Law (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) (x : X n) :=
  ∑ z ∈ off Z x, cond P Z {t} z *
    ∑ u : Fin 2, cond P {t} ∅ (Function.update z t u) *
      cond P {y} (insert t Z) (Function.update z t u)

def Good (G : Graph (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) :=
  ∀ (M : Net G) x, score M.joint t y Z x = M.effect t y x

theorem total (hg : Acyclic G) (M : Net G) (x : X n) : marg M.joint ∅ x = 1 := by
  rw [marg_empty, ← M.doJoint_empty x, M.sum_doJoint hg]

theorem margT (hg : Acyclic G) (M : Net G) (i : Fin n) (x : X n) :
    cond M.joint {i} ∅ x = marg M.joint {i} x := by
  rw [cond, union_empty, total hg, div_one]

theorem drop (hg : Acyclic G) (ht : t ∉ Z) (_hy : y ∉ Z)
    (hk : k ∉ Z) (kt : k ≠ t) (ky : k ≠ y)
    (hd : DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z))
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  intro M x
  rw [← hv M x,score,score,sum_off_insert hk]
  refine sum_congr rfl fun z _ => ?_
  simp only [mul_sum]
  symm
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  let w := Function.update z t u
  have e (v : Fin 2) : Function.update (Function.update z k v) t u =
      Function.update w k v := Function.update_comm kt _ _ _
  have h₁ : k ∉ Z ∪ ({t} : Finset _) := by simp [hk,kt]
  have h₂ : k ∉ ({y} : Finset _) ∪ insert t Z := by simp [hk,kt,ky]
  have h₃ : k ∉ ({t} : Finset _) ∪ (∅ : Finset _) := by simp [kt]
  have chain (v : Fin 2) :
      cond M.joint (insert k Z) {t} (Function.update z k v) =
      cond M.joint Z {t} z * cond M.joint {k} (Z ∪ {t}) (Function.update z k v) := by
    rw [← singleton_union,condChain M,condEq _ h₁]
  simp only [e,condEq _ h₃, insert_comm t k, chain]
  rcases hd with d|d
  · have ec (v : Fin 2) : cond M.joint {k} (Z ∪ {t}) (Function.update z k v) =
        cond M.joint {k} (insert t Z) (Function.update w k v) := by
      rw [← e,union_comm,singleton_union,← singleton_union,markov hg M d.symm,markov hg M d.symm]
      exact (condEq _ (by simp [kt.symm,ht] : t ∉ ({k} : Finset _) ∪ Z) _ _).symm
    have combine (a : X n) :
        cond M.joint {k} (insert t Z) a * cond M.joint {y} (insert k (insert t Z)) a =
        cond M.joint (insert k {y}) (insert t Z) a := by
      simpa only [singleton_union, pair_comm k y] using (condChain M {k} {y} (insert t Z) a).symm
    simp only [ec, mul_assoc, mul_left_comm (cond M.joint {k} _ _) (cond M.joint {t} ∅ _),
      combine, ← mul_sum, sumCond M h₂]
    rfl
  · have ec (a : X n) : cond M.joint {y} (insert k (insert t Z)) a =
        cond M.joint {y} (insert t Z) a := by
      simpa only [singleton_union] using markov hg M d a
    simp only [ec,condEq _ h₂,← sum_mul,← chain,sumCond M h₁]
    rfl

def oneAt (t : Fin n) (x : X n) := Function.update x t 1

theorem pos (M : Net G) (S : Finset (Fin n)) (z : X n) : 0 < marg M.joint S z :=
  marg_pos (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) S (prod_pos (fun i _ => M.pos i z _))

theorem memOff {z w : X n} : z ∈ off Z w ↔ ∀ i ∉ Z, z i = w i := by simp [off]

theorem sumOne (ht : t ∉ Z) (f : X n → ℝ) :
    ∑ w ∈ off Z (oneAt t (nil _)), f w =
      ∑ z ∈ off Z (nil _), f (oneAt t z) := by
  symm
  apply sum_nbij' (oneAt t) (fun w => Function.update w t 0)
  · intro z hz
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [oneAt,h]
    simp only [oneAt,Function.update_of_ne h,(memOff.mp hz) _ hi]
  · intro w hw
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [nil,h]
    simp only [Function.update_of_ne h,(memOff.mp hw) _ hi,oneAt]
  · intro z hz
    have e : z t = 0 := (memOff.mp hz) t ht
    rw [oneAt, Function.update_idem,← e,Function.update_eq_self]
  · intro w hw
    have e : w t = 1 := ((memOff.mp hw) t ht).trans (Function.update_self _ _ _)
    rw [oneAt,Function.update_idem,← e,Function.update_eq_self]
  · exact fun _ _ => rfl

-- Clear the treatment marginal and the denominator of the diagonal term.
theorem equation (hg : Acyclic G) (ht : t ∉ Z)
    (hv : Good G t y Z) (M : Net G) :
    let x := nil (Fin n)
    let D := insert t Z
    ∑ z ∈ off Z x, (marg M.joint D (oneAt t z) * marg M.joint {t} x *
        marg M.joint (insert y D) z) / marg M.joint D z =
      marg M.joint {t} (oneAt t x) * M.effect t y (oneAt t x) -
        ∑ z ∈ off Z x, marg M.joint {t} (oneAt t x) *
          marg M.joint (insert y D) (oneAt t z) := by
  intro x D
  rw [eq_sub_iff_add_eq, ← hv,score,sumOne ht,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  have ez : z t = 0 := (memOff.mp hz) t ht
  have e₀ : Function.update (oneAt t z) t 0 = z := by
    rw [oneAt,Function.update_idem,← ez,Function.update_eq_self]
  have e₁ : Function.update (oneAt t z) t 1 = oneAt t z := Function.update_idem _ _ _
  have p₀ : marg M.joint {t} z = marg M.joint {t} x :=
    marg_congr _ _ (by simpa using ez)
  have p₁ : marg M.joint {t} (oneAt t z) = marg M.joint {t} (oneAt t x) :=
    marg_congr _ _ (by simp [oneAt])
  rw [Fin.sum_univ_two,e₀,e₁,margT hg,margT hg]
  unfold cond D
  rw [union_comm Z,singleton_union,singleton_union,p₀,p₁]
  have p := massPos M {t} (oneAt t x)
  have q := massPos M (insert t Z) (oneAt t z)
  rw [← mul_assoc,mul_div_cancel₀ _ p, mul_add, ← mul_assoc,← mul_div_assoc,
    mul_left_comm, mul_div_cancel₀ _ q]

-- Vary one conditional table along a line. Polynomial continuation lets us
-- test the equation at a zero of one of its denominators.
theorem pole (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (M N : Net G) (u : ℝ)
    (hu : mass (line M N u) (insert t Z) = 0)
    (hn : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t Z) z ≠ 0) :
    marg (line M N u) (insert t Z) (oneAt t (nil _)) * mass (line M N u) {t} *
      mass (line M N u) (insert y (insert t Z)) = 0 := by
  let D := insert t Z
  let x := nil (Fin n)
  let w := oneAt t x
  let E (s : ℝ) := marg (fun a : X n =>
    if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0) {y} w
  have ep : Poly E := by
    unfold E marg
    apply sumP _ (fun a s => if ∀ i ∈ ({t} : Finset _), a i = w i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0)
    intro a _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i a (a i)) (N.cpt i a (a i))) (fun _ _ => linear _ _)
    · exact const _
  let c (s : ℝ) := marg (line M N s) {t} w * E s -
    ∑ z ∈ off Z x, marg (line M N s) {t} w * marg (line M N s) (insert y D) (oneAt t z)
  have cp : Poly c :=
    ((margPoly M N {t} w).mul ep).sub (sumP _ (fun z s =>
      marg (line M N s) {t} w * marg (line M N s) (insert y D) (oneAt t z))
        (fun z _ => (margPoly M N _ _).mul (margPoly M N _ _)))
  have he (s : ℝ) (hs : 0 ≤ s) (he : s ≤ 1) : E s = (along M N s hs he).effect t y w := by
    unfold E Model.effect
    congr 1
    funext z
    simp only [Model.doJoint,along,mem_singleton,forall_eq]
  exact isolateRatio (show x ∈ off Z x by simp [off])
    (fun z s => marg (line M N s) D z)
    (fun z s => marg (line M N s) D (oneAt t z) * mass (line M N s) {t} *
      marg (line M N s) (insert y D) z)
    c u cp (fun _ => margPoly M N _ _)
    (fun _ => ((margPoly M N _ _).mul (massPoly M N _)).mul (margPoly M N _ _))
    (fun s hs he' => by unfold c; rw [he s hs he']; exact equation hg ht hv (along M N s hs he'))
    (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn

theorem margFix (M : Net G) (hk : k ∉ B) (z : X n) (u : Fin 2) :
    marg M.joint (insert k B) (Function.update z k u) =
    ∑ a ∈ univ.filter (fun a : X n => ∀ i ∈ insert k B, a i = z i),
      M.joint (Function.update a k u) := by
  unfold marg
  simp only [sum_filter,mem_insert,forall_eq_or_imp,Function.update_self]
  rw [← sum_filter, ← sum_filter]
  refine sum_nbij' (fun a => Function.update a k (z k)) (fun a => Function.update a k u)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    refine mem_filter.mpr ⟨mem_univ _,Function.update_self _ _ _,fun i hi => ?_⟩
    have ne : i ≠ k := by rintro rfl; contradiction
    rw [Function.update_of_ne ne,(mem_filter.mp ha).2.2 i hi,Function.update_of_ne ne]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]
  · intro a ha
    rw [Function.update_idem,← (mem_filter.mp ha).2.1,Function.update_eq_self]

-- At a sink a constant shift in its table shifts each conditional
-- probability of zero by exactly the same amount.
theorem shift (M : Net G) (ho : ∀ i, k ∉ G i) (r : ℝ) :
    ∃ (N : Net G) (u : ℝ),
      (∀ i, i ≠ k → M.cpt i = N.cpt i) ∧
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z) ∧
      (∀ S : Finset (Fin n), k ∉ S → ∀ z : X n,
        marg (line M N u) S z = marg M.joint S z) := by
  obtain ⟨a,_,ha⟩ := univ.exists_min_image (fun z => M.cpt k z 0) ⟨nil _,mem_univ _⟩
  let d := M.cpt k a 0 / 2
  have hd : 0 < d := half_pos (M.pos k a 0)
  have h (z) : 0 < M.cpt k z 0 - d ∧ M.cpt k z 0 - d < 1 := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    unfold d
    constructor <;> linarith only [M.pos k a 0,ha z (mem_univ _),M.pos k z 1,e]
  let N := toss M k (fun z => M.cpt k z 0 - d)
    (fun z w e => by rw [M.local_ _ _ _ e]) h
  let u := r / d
  have en (z : X n) : blend u (M.cpt k z (z k)) (N.cpt k z (z k)) =
      M.cpt k z (z k) - (if z k = 0 then r else -r) := by
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    have ud : u * d = r := div_mul_cancel₀ _ hd.ne'
    simp only [N,toss,ite_true,blend]
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (z k) with h'|h'
    · rw [h',ite_eq_left rfl, ite_eq_left rfl]; linarith
    · rw [h',ite_eq_right (by decide),ite_eq_right (by decide)]
      linarith only [ud,congrArg (fun s => u*s) e]
  have ep (z : X n) : line M N u z = M.joint z -
      (if z k = 0 then r else -r) *
        (M.joint (Function.update z k 0) + M.joint (Function.update z k 1)) := by
    let q := ∏ i ∈ univ.erase k, M.cpt i z (z i)
    have f (b : Fin 2) : M.joint (Function.update z k b) = M.cpt k z b * q := by
      have e (i) : M.cpt i (Function.update z k b) = M.cpt i z :=
        M.local_ _ _ _ fun j hj => Function.update_of_ne
          (show j ≠ k by rintro rfl; exact ho _ hj) _ _
      rw [decomp M k,e,Function.update_self]
      congr 1
      exact prod_congr rfl fun i hi => by rw [e,Function.update_of_ne (ne_of_mem_erase hi)]
    have eq : (∏ i ∈ univ.erase k, blend u (M.cpt i z (z i)) (N.cpt i z (z i))) = q := by
      apply prod_congr rfl
      intro i hi
      simp [N,toss,ne_of_mem_erase hi,blend]
      ring
    have e := M.norm k z
    rw [Fin.sum_univ_two] at e
    rw [line,← mul_prod_erase _ _ (mem_univ k),eq,en,f,f,← add_mul,e,one_mul,
      decomp M k,sub_mul]
  have main (S : Finset (Fin n)) (hs : k ∉ S) (z : X n) :
      marg (line M N u) (insert k S) z = marg M.joint (insert k S) z -
          (if z k = 0 then r else -r) * marg M.joint S z := by
    rw [← sum_marg_insert M.joint hs z,Fin.sum_univ_two,margFix M hs,margFix M hs]
    unfold marg
    simp only [sum_filter,← sum_add_distrib,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : ∀ i ∈ insert k S, w i = z i
    · simp only [ite_eq_left hw,ep,hw k (mem_insert_self _ _)]
    · simp only [ite_eq_right hw,add_zero,mul_zero,sub_zero]
  refine ⟨N,u,by intro i hi; simp [N,toss,hi],main,?_⟩
  intro S hs z
  rw [← sum_marg_insert (line M N u) hs,Fin.sum_univ_two,main _ hs,main _ hs]
  have e := sum_marg_insert M.joint hs z
  rw [Fin.sum_univ_two] at e
  simp only [Function.update_self,ite_true,show (1 : Fin 2) ≠ 0 by decide,ite_false,
    show ∀ b : Fin 2, marg M.joint S (Function.update z k b) = marg M.joint S z from
      fun b => marg_congr _ _ fun i hi => Function.update_of_ne
        (show i ≠ k by rintro rfl; contradiction) _ _]
  linarith only [e]

-- One isolated zero contradicts the off-diagonal equation whenever
-- the outcome still depends on the selected sink.
theorem exclude (hg : Acyclic G) (ht : t ∉ Z) (hv : Good G t y Z)
    (ho : ∀ i, k ∉ G i) (ky : k ≠ y)
    (hb : k ∉ B) (he : insert t Z = insert k B)
    (M : Net G) (hc : cross M.joint B k y ≠ 0)
    (hd : ∀ z ∈ (off B (nil (Fin n))).erase (nil _), Different B k z M)
    (hm : k = t → cond M.joint {k} B (nil _) ≠ marg M.joint {k} (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {k} B x
  have er : r = marg M.joint (insert k B) x / marg M.joint B x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,_,hs,hu⟩ := shift M ho r
  have zx : x k = 0 := rfl
  have h₀ : mass (line M N u) (insert t Z) = 0 := by
    change marg _ _ x = _
    rw [he,hs _ hb,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert t Z) z ≠ 0 := by
    rw [he] at hz ⊢
    rw [hs _ hb]
    by_cases e : z k = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off B x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = k
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'
  have h₂ : marg (line M N u) (insert t Z) (oneAt t x) ≠ 0 := by
    apply h₁
    · refine memOff.mpr fun i hi => Function.update_of_ne ?_ _ _
      exact fun e => hi (e.symm ▸ mem_insert_self _ _)
    · intro e
      have := congrFun e t
      simp [oneAt,x,nil] at this
  have h₃ : mass (line M N u) {t} ≠ 0 := by
    change marg _ _ x ≠ _
    by_cases e : k = t
    · subst t
      rw [← insert_empty_eq,hs _ (notMem_empty _),ite_eq_left zx,total hg,mul_one,insert_empty_eq]
      exact sub_ne_zero.mpr (Ne.symm (hm rfl))
    · rw [hu _ (by simp [e])]
      exact massPos _ _ _
  have hz := pole hg ht hv M N u h₀ (by
    intro z hz
    exact h₁ z (memOff.mpr fun i hi =>
      memOff.mp (mem_of_mem_erase hz) i (fun h => hi (mem_insert_of_mem h))) (ne_of_mem_erase hz))
  have hy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ h₃)
  change marg _ _ x = 0 at hy
  rw [he,insert_comm y k,hs _ (by simp [ky,hb]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hy
  exact hc (sub_eq_zero.mpr hy)

-- Composition and contraction for singleton endpoints.
theorem unite {a b c : Fin n}
    (hg : Acyclic G) (h : DSep G {a} {b} Z) (e : DSep G {a} {c} Z) :
    DSep G {a} {b,c} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  have d : DSep G {i} {j} Z := by
    rcases mem_insert.mp hj with rfl|p
    · exact h
    · rwa [mem_singleton.mp p]
  have q := markov hg M d (nil (Fin n))
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem byCond {a b : Fin n} (hg : Acyclic G)
    (h : ∀ M : Net G, cond M.joint {a} (insert b Z) (nil _) =
        cond M.joint {a} Z (nil _)) : DSep G {a} {b} Z := by
  apply complete hg
  intro i hi j hj M
  obtain rfl := mem_singleton.mp hi
  obtain rfl := mem_singleton.mp hj
  have q := h M
  simp only [cond,singleton_union] at q
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at q
  exact sub_eq_zero.mpr q

theorem addCond {a b c : Fin n} (hg : Acyclic G)
    (h : DSep G {a} {b} Z)
    (e : DSep G {a} {c} Z ∨ DSep G {a} {c} (insert b Z)) :
    DSep G {a} {b} (insert c Z) := by
  rcases e with e|e
  · have s := unite hg h e
    apply byCond hg
    intro M
    have p := markov hg M s (nil _)
    have q := markov hg M e (nil _)
    simp only [insert_union,singleton_union] at p q
    exact p.trans q.symm
  · have d : DSep G {a} {c} Z := by
      apply byCond hg
      intro M
      have eq (x : X n) : cond M.joint {a} (insert b (insert c Z)) x =
          cond M.joint {a} Z x := by
        rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
      by_cases hb : b ∈ insert c Z
      · simpa only [insert_eq_of_mem hb] using eq (nil _)
      by_cases ba : b = a
      · subst b
        by_cases ha : a ∈ Z
        · simp [cond,ha,massPos M,div_self]
        exact (noSelf ha M (by
          have hh := markov hg M h (nil _)
          simp only [cond,singleton_union] at hh
          exact sub_eq_zero.mpr ((div_eq_div_iff (massPos M _ _) (massPos M _ _)).mp hh))).elim
      have u := cond_total M.joint (v := a) hb (Ne.symm ba) (nil _) (fun _ => pos M _ _)
      have hb' := (not_or.mp (mt mem_insert.mpr hb)).2
      simp only [eq,condEq M.joint (show b ∉ ({a} : Finset _) ∪ Z by simp [ba,hb']),
        ← sum_mul,sum_cond_one M.joint hb _ (pos M _ _),one_mul] at u
      exact u
    apply byCond hg
    intro M
    rw [insert_comm,← singleton_union,markov hg M e,← singleton_union,markov hg M h]
    exact (by simpa only [singleton_union] using (markov hg M d (nil _)).symm)

theorem subGood {H : Graph (Fin n)} (hs : H.Sub G) (hv : Good G t y Z) :
    Good H t y Z := fun M x => hv (M.lift hs) x

theorem barSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (bar G S).Sub G := by
  intro i
  unfold bar
  split <;> simp

theorem underSub (G : Graph (Fin n)) (S : Finset (Fin n)) : (under G S).Sub G :=
  fun _ _ h => (mem_sdiff.mp h).1

theorem rootEffect (hg : Acyclic G) (h : G t = ∅) (M : Net G) (x : X n) :
    M.effect t y x = cond M.joint {y} {t} x := by
  have eq (S : Finset (Fin n)) : marg M.joint (insert t S) x =
      M.cpt t x (x t) * marg (M.doJoint {t} x) S x := by
    unfold marg
    rw [mul_sum]
    simp only [sum_filter, mem_insert, forall_eq_or_imp]
    refine sum_congr rfl fun w _ => ?_
    by_cases hs : ∀ i ∈ S, w i = x i
    · by_cases ht : w t = x t
      · have e := M.local_ t w x (by simp [h])
        simp only [ht,true_and,ite_true,Model.doJoint,mem_singleton,forall_eq,
          ← erase_eq,decomp M t w,e]
      · simp [ht,Model.doJoint]
    · simp [hs]
  have e := eq ∅
  rw [insert_empty_eq,marg_empty,M.sum_doJoint hg,mul_one] at e
  rw [cond,union_comm,singleton_union,eq,e,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
  rfl

-- Other sink variables can be ignored in tests by making them independent.
theorem smaller (hg : Acyclic G) (rt : G t = ∅)
    (ht : t ∉ insert k Z) (hy : y ∉ insert k Z)
    (hk : k ∉ Z) (ho : ∀ i, k ∉ G i)
    (hv : Good G t y (insert k Z)) : Good G t y Z := by
  simp only [mem_insert,not_or] at ht hy
  let H := bar G {k}
  have hs : H.Sub G := barSub _ _
  have ha := acyclic_subgraph hg hs
  have hh : H t = ∅ := by simp [H,bar,ht.1,rt]
  have hd : Detached H k :=
    ⟨by simp [H,bar],fun j h => ho j (hs _ h)⟩
  have hv' := drop ha ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1)
    (.inl (sepDetached hd ht.1 ht.2 hk)) (subGood hs hv)
  intro M x
  let N : Net H := {
    cpt := (reset M k).cpt
    norm := (reset M k).norm
    pos := (reset M k).pos
    local_ := by
      intro i z w h
      by_cases e : i = k
      · simp [reset,toss,e]
      · exact (reset M k).local_ _ _ _ (by simpa [H,bar,e] using h) }
  have e (S : Finset (Fin n)) (hk : k ∉ S) (z : X n) :
      marg M.joint S z = marg N.joint S z :=
    (sameMarginSink hg ho M (reset M k) (fun i hi => by simp [reset,toss,hi]) S hk z).symm
  have c (U W : Finset (Fin n)) (hu : k ∉ U) (hw : k ∉ W) (z : X n) :
      cond M.joint U W z = cond N.joint U W z := by
    rw [cond,cond,e W hw,e _ (by simp [hu,hw])]
  rw [rootEffect hg rt, c {y} {t} (by simp [Ne.symm hy.1]) (by simp [Ne.symm ht.1]),
    ← rootEffect ha hh, ← hv' N]
  have kt : k ∉ ({t} : Finset _) := by simp [Ne.symm ht.1]
  simp only [score,c Z {t} hk kt,c {t} ∅ kt (notMem_empty _),
    c {y} (insert t Z) (by simp [Ne.symm hy.1]) (by simp [Ne.symm ht.1,hk])]

def Sinks (G : Graph (Fin n)) (S : Finset (Fin n)) :=
  ∀ i ∈ S, ∀ j, i ∉ G j

-- If a second sink cannot distinguish the chosen sink's conditional
-- probabilities, delete that second sink and apply induction.
theorem sinkDrop (hg : Acyclic G) (rt : G t = ∅) (kt : k ≠ t) (ky : k ≠ y)
    (ho : ∀ i, k ∉ G i) (ht : t ∉ Z) (hy : y ∉ Z) (hk : k ∉ Z)
    (hs : Sinks G Z) (hv : Good G t y (insert k Z)) :
    DSep G {t} {k} Z ∨ DSep G {y} {k} (insert t Z) := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ v ∈ Z, DSep G {k} {v} (insert t (Z.erase v))
    · obtain ⟨v,hvZ,hd⟩ := h
      have ne : v ≠ k := by rintro rfl; contradiction
      have e : insert v (insert k (Z.erase v)) = insert k Z := by rw [insert_comm,insert_erase hvZ]
      have g : Good G t y (insert k (Z.erase v)) :=
        smaller hg rt (by rw [e]; simp [Ne.symm kt,ht]) (by rw [e]; simp [Ne.symm ky,hy])
          (by simp [ne]) (hs v hvZ) (by rw [e]; exact hv)
      rcases ih _ (erase_ssubset hvZ) (fun h => ht (mem_of_mem_erase h))
        (fun h => hy (mem_of_mem_erase h)) (fun h => hk (mem_of_mem_erase h))
        (fun i hi => hs i (mem_of_mem_erase hi)) g with d|d
      · left
        simpa only [insert_erase hvZ] using (addCond hg d.symm (.inr hd)).symm
      · right
        simpa only [insert_comm v t,insert_erase hvZ] using (addCond hg d.symm (.inl hd)).symm
    by_cases h₁ : DSep G {t} {k} Z
    · exact .inl h₁
    right
    by_contra h₂
    have hb : k ∉ insert t Z := by simp [kt,hk]
    have full : ∀ v ∈ insert t Z, ¬ DSep G {k} {v} ((insert t Z).erase v) := by
      intro v he
      rcases mem_insert.mp he with rfl|he
      · rw [erase_insert ht]
        exact fun p => h₁ p.symm
      · have vt : v ≠ t := by rintro rfl; contradiction
        rw [erase_insert_of_ne vt.symm]
        exact fun p => h ⟨_,he,p⟩
    obtain ⟨M,hc,hd⟩ := separate (y := y) hg hb full (fun e => h₂ e.symm)
    exact exclude hg (by simp [Ne.symm kt,ht]) hv ho ky hb (insert_comm _ _ _) M hc hd
      (fun e => (kt e).elim)

theorem rootSep (hg : Acyclic G) (rt : G t = ∅) (ty : t ≠ y)
    (ht : t ∉ Z) (hy : y ∉ Z) (hs : Sinks G Z) (hv : Good G t y Z) :
    DSep G {t} {y} Z := by
  induction Z using Finset.induction_on with
  | empty =>
    apply DSep.symm
    apply byCond hg
    intro M
    rw [insert_empty_eq,← rootEffect hg rt,← hv M,score,off_empty,sum_singleton,
      show cond M.joint ∅ {t} (nil _) = 1 by rw [cond,empty_union,div_self (massPos M _ _)],one_mul]
    exact (cond_total _ (notMem_empty t) ty.symm _ (fun _ => pos M _ _)).symm
  | @insert k Z hk ih =>
    simp only [mem_insert,not_or] at ht hy
    have sk := hs k (mem_insert_self _ _)
    have s : Sinks G Z := fun i hi => hs i (mem_insert_of_mem hi)
    have d := sinkDrop hg rt (Ne.symm ht.1) (Ne.symm hy.1) sk ht.2 hy.2 hk s hv
    have a := ih ht.2 hy.2 s (drop hg ht.2 hy.2 hk (Ne.symm ht.1) (Ne.symm hy.1) d hv)
    rcases d with d|d
    · exact addCond hg a (.inl d)
    · exact (addCond hg a.symm (.inr d)).symm

theorem flipLaw (M : Net G) (t : Fin n) :
    ∃ N : Net G, ∀ S, mass N.joint S = marg M.joint S (flipAt t (nil _)) := by
  let N : Net G := {
    cpt := fun i z u => M.cpt i (flipAt t z) (if i = t then u else flipBit u)
    local_ := by
      intro i z w e
      have h : M.cpt i (flipAt t z) = M.cpt i (flipAt t w) :=
        M.local_ _ _ _ fun j hj => by simp [flipAt,e j hj]
      rw [h]
    pos := fun _ _ _ => M.pos _ _ _
    norm := by
      intro i z
      have h := M.norm i (flipAt t z)
      by_cases e : i = t
      · simpa [e] using h
      rw [Fin.sum_univ_two] at h ⊢
      simpa [e,flipBit,add_comm] using h }
  refine ⟨N,fun S => ?_⟩
  unfold mass marg
  rw [sum_filter,sum_filter]
  apply Fintype.sum_equiv (flipEquiv t)
  intro z
  have eq : flipEquiv t z = flipAt t z := rfl
  rw [eq]
  have same (i) : flipAt t z i = flipAt t (nil _) i ↔ z i = 0 := by
    by_cases e : i = t
    · simp [e,flipAt,nil]
    simp only [flipAt,e,ite_false,nil]
    exact (show Function.Involutive flipBit from flipBit_flipBit).injective.eq_iff
  split_ifs with h h' h'
  · rfl
  · exact (h' (fun i hi => (same i).mpr (h i hi))).elim
  · exact (h (fun i hi => (same i).mp (h' i hi))).elim
  · rfl

theorem differs (hg : Acyclic G) (ht : t ∉ Z) (hk : k ∈ Z)
    (h : ¬ DSep G {t} {k} (Z.erase k)) :
    ∃ M : Net G, cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _) := by
  by_contra! he
  have kt : k ≠ t := by rintro rfl; contradiction
  apply h
  apply distinguish hg ht hk (z := flipAt t (nil _)) (by simp [kt,flipAt,nil,flipBit])
  intro M
  obtain ⟨N,hn⟩ := flipLaw M t
  have e := he N
  unfold cond at e
  change mass N.joint _ / mass N.joint _ = mass N.joint _ at e
  rw [hn,hn,hn] at e
  rw [he M,cond,e]
  exact marg_congr _ _ (by simp [flipAt,nil])

theorem genMarg (G : Graph (Fin n)) (Z : Finset (Fin n)) (t : Fin n) :
    Generic G (fun M => cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _)) := by
  apply genLaw _ (fun p => mass p ({t} ∪ Z) - mass p {t} * mass p Z)
  · intro M
    rw [cond, ne_eq,div_eq_iff (massPos M _ _),ne_eq,sub_eq_zero]
    rfl
  · exact fun M N => (massPoly M N _).sub ((massPoly M N _).mul (massPoly M N _))

theorem constantCond (hg : Acyclic G) (ht : t ∉ Z)
    (h : ∀ (M : Net G) (x : X n), cond M.joint {t} Z x = cond M.joint {t} ∅ x) :
    DSep G {t} Z ∅ := by
  apply complete hg
  intro i hi v hv M
  obtain rfl := mem_singleton.mp hi
  let x := nil (Fin n)
  have iv : i ≠ v := by rintro rfl; contradiction
  have d : Disjoint (Z.erase v) ({v} : Finset _) := by simp
  have d' : Disjoint (Z.erase v) (insert i {v}) := by simp [ht]
  have e := sumMargSet M.joint d x
  have a := sumMargSet M.joint d' x
  have ev : Z.erase v ∪ {v} = Z := by rw [union_comm,singleton_union,insert_erase hv]
  rw [union_insert,ev] at a
  rw [ev] at e
  have b : marg M.joint (insert i {v}) x =
      marg M.joint {i} x * marg M.joint {v} x := by
    rw [← a,← e,mul_sum]
    apply sum_congr rfl
    intro z hz
    have p := h M z
    rw [margT hg,cond,singleton_union,div_eq_iff (massPos M _ _)] at p
    rw [p]
    congr 1
    exact marg_congr _ _ (fun j hj => memOff.mp hz _ (by rw [mem_singleton.mp hj]; simp [ht]))
  rw [cross,insert_empty_eq,insert_empty_eq]
  change marg _ _ x * marg _ ∅ x - marg _ _ x * marg _ _ x = 0
  rw [total hg,b,mul_one,sub_self]

theorem restore (S : Finset (Fin n)) (hs : S ⊆ Z)
    (h : DSep (under G S) {t} {y} Z) : DSep G {t} {y} Z := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert k S hk ih =>
    have eq : under G (insert k S) = under (under G S) {k} := by
      funext i
      ext j
      simp [under]
      tauto
    rw [eq] at h
    exact ih (fun i hi => hs (mem_insert_of_mem hi)) (uncutCond (hs (mem_insert_self _ _)) h)

-- Hold every use of the treatment fixed at its observed value.
def freeze (M : Net G) (t : Fin n) (x : X n) : Net (under G {t}) where
  cpt i z := M.cpt i (Function.update z t (x t))
  local_ i z w e := M.local_ _ _ _ fun j hj => by
    by_cases h : j = t
    · simp [h]
    · rw [Function.update_of_ne h,Function.update_of_ne h]
      exact e j (mem_sdiff.mpr ⟨hj,by simp [h]⟩)
  pos := fun _ _ _ => M.pos _ _ _
  norm := fun _ _ => M.norm _ _

theorem frozen (hg : Acyclic G) (h : DSep (under G {t}) {t} {y} Z)
    (M : Net G) (x : X n) :
    cond M.joint {y} (insert t Z) x = cond (freeze M t x).joint {y} Z x := by
  have e (S : Finset (Fin n)) (ht : t ∈ S) :
      marg M.joint S x = marg (freeze M t x).joint S x := by
    unfold marg
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    · next p =>
      have eq : Function.update z t (x t) = z := by rw [← p t ht,Function.update_eq_self]
      simp only [Model.joint,freeze,eq]
    · rfl
  have d := markov (acyclic_subgraph hg (underSub _ _)) (freeze M t x) h.symm x
  rw [singleton_union] at d
  rw [← d,cond,cond,e _ (by simp),e _ (by simp)]

theorem combine (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z)
    (h : DSep (under G {t}) {t} {y} Z) (p : DSep (bar G {t}) {t} {y} Z) :
    DSep G {t} {y} Z := by
  apply DSep.symm
  apply byCond hg
  intro M
  let N : Net (bar G {t}) := {
    cpt := (reset M t).cpt
    pos := (reset M t).pos
    norm := (reset M t).norm
    local_ := by
      intro i z w e
      by_cases k : i = t
      · simp [reset,toss,k]
      · exact (reset M t).local_ _ _ _ (by simpa [bar,k] using e) }
  have a := acyclic_subgraph hg (underSub G {t})
  have s (x : X n) : cond M.joint {y} (insert t Z) x = cond N.joint {y} Z x := by
    have q := markov (acyclic_subgraph hg (barSub _ _)) N p.symm x
    rw [singleton_union] at q
    rw [← q]
    change _ = cond (reset M t).joint {y} (insert t Z) x
    rw [frozen hg h,frozen hg h]
    have same := sameMarginSink a (t := t) (by simp [under]) (freeze (reset M t) t x)
      (freeze M t x) (fun i hi => by simp [freeze,reset,toss,hi])
    rw [cond,cond,same _ (by simp [ty,ht]),same _ ht]
  rw [s,cond_total M.joint ht ty.symm _ (fun _ => pos M _ _)]
  simp only [s,condEq N.joint (show t ∉ ({y} : Finset _) ∪ Z by simp [ht,ty]),← sum_mul,
    sum_cond_one M.joint ht _ (pos M _ _),one_mul]

variable {A : Finset (Fin n)}

-- Separate the two outer sums. Each inner treatment value has a
-- transition probability from A and an outcome mean from B.
def weight (P : Law (Fin n)) (t : Fin n) (A : Finset (Fin n)) (x : X n) (u : Fin 2) :=
  ∑ z ∈ off A x, cond P A {t} z * cond P {t} A (Function.update z t u)

def response (P : Law (Fin n)) (t y : Fin n) (Z : Finset (Fin n)) (x : X n) (u : Fin 2) :=
  ∑ z ∈ off Z x, cond P Z {t} z * cond P {y} (insert t Z) (Function.update z t u)

def Fits (G : Graph (Fin n)) (t y : Fin n) (A Z : Finset (Fin n)) :=
  ∀ (M : Net G) x, ∑ u, weight M.joint t A x u * response M.joint t y Z x u =
    M.effect t y x

theorem subFits {J : Graph (Fin n)} (hs : J.Sub G) (hv : Fits G t y A Z) :
    Fits J t y A Z := fun M x => hv (M.lift hs) x

theorem offCongr {x w : X n} (f : X n → ℝ)
    (h : ∀ z ∈ off Z x, ∀ v ∈ off Z w, (∀ i ∈ Z, z i = v i) → f z = f v) :
    ∑ z ∈ off Z x, f z = ∑ v ∈ off Z w, f v := by
  let g (w z : X n) : X n := fun i => if i ∈ Z then z i else w i
  have back (x w z : X n) (hz : z ∈ off Z x) : g x (g w z) = z := by
    funext i
    by_cases hi : i ∈ Z <;> simp [g,hi,fun h => memOff.mp hz i h]
  have mem (x z : X n) : g x z ∈ off Z x := memOff.mpr (fun i hi => ite_eq_right hi)
  exact sum_nbij' (g w) (g x) (fun z _ => mem _ _) (fun z _ => mem _ _)
    (back x w) (back w x) (fun z hz => h z hz _ (mem _ _) (fun i hi => (ite_eq_left hi).symm))

theorem start (hr : Binding R t y) (hv : SetFormula.ValidAll G (F.bindSets R) t y) :
    Fits G t y (R 2) (R 3) := by
  intro M x
  have ta : t ∉ R 2 := by simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  have tb : t ∉ R 3 := by simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  have ya : y ∉ R 2 := by simpa [hr.outcome] using hr.disjoint 1 2 (by decide)
  have ab := hr.disjoint 2 3 (by decide)
  have eq (z : X n) (f : X n → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  rw [← hv (fun _ => 2) M x]
  simp only [F, Formula.bindSets, biUnion_insert, singleton_biUnion,
    hr.treatment, hr.outcome, singleton_union, SetFormula.eval_sum,
    SetFormula.eval_mul, SetFormula.eval_prob]
  symm
  change (∑ z ∈ off (R 2 ∪ R 3) x, cond M.joint (R 2) {t} z *
    (cond M.joint (R 3) {t} z * ∑ w ∈ off {t} z,
      cond M.joint {t} (R 2) w * cond M.joint {y} (insert t (R 3)) w)) = _
  rw [splitSum ab]
  simp only [eq,mul_sum]
  simp only [show ∀ (z : X n) (g : X n → Fin 2 → ℝ),
      (∑ w ∈ off (R 3) z, ∑ u, g w u) = ∑ u, ∑ w ∈ off (R 3) z, g w u from
      fun _ _ => sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [weight,sum_mul]
  refine sum_congr rfl fun z hz => ?_
  have rr : response M.joint t y (R 3) x u = response M.joint t y (R 3) z u := by
    apply offCongr
    intro a ha b hb e
    have p (i) (hi : i ∈ {y} ∪ insert t (R 3)) : a i = b i := by
      by_cases m : i ∈ R 3
      · exact e _ m
      rw [memOff.mp ha _ m,memOff.mp hb _ m,memOff.mp hz]
      simp [m] at hi
      rcases hi with rfl|rfl <;> assumption
    rw [cond_congr _ (R 3) {t} (z := a) (z' := b)
      (fun i hi => p i (by simp at hi ⊢; tauto))]
    rw [cond_congr _ {y} _ (z := Function.update a t u) (z' := Function.update b t u)
      (fun i hi => by by_cases m : i = t <;> simp [m,p _ hi])]
  rw [rr,response,mul_sum]
  refine sum_congr rfl fun w hw => ?_
  have e (i) (hi : i ∈ R 2 ∪ {t}) : w i = z i := by
    apply memOff.mp hw
    rcases mem_union.mp hi with h|h
    · exact disjoint_left.mp ab h
    · rwa [mem_singleton.mp h]
  rw [cond_congr _ _ _ e,cond_congr _ {t} (R 2)
    (z := Function.update w t u) (z' := Function.update z t u) (by
      intro i hi
      by_cases m : i = t
      · simp [m]
      rw [Function.update_of_ne m,Function.update_of_ne m]
      exact e i (by rwa [union_comm]))]
  ring

theorem sumGiven (M : Net G) (ht : t ∉ Z) (x : X n) :
    ∑ z ∈ off Z x, cond M.joint Z {t} z = 1 := by
  have d : Disjoint Z ({t} : Finset _) := by simp [ht]
  calc
    _ = ∑ z ∈ off Z x, marg M.joint (Z ∪ {t}) z / marg M.joint {t} x := by
      refine sum_congr rfl fun z hz => ?_
      rw [cond,marg_congr _ {t} (z := z) (z' := x) (by simpa using memOff.mp hz t ht)]
    _ = _ := by rw [← sum_div,sumMargSet _ d,div_self (massPos M _ _)]

theorem weights (M : Net G) (ta : t ∉ A) (x : X n) :
    ∑ u, weight M.joint t A x u = 1 := by
  unfold weight
  rw [sum_comm]
  simp only [← mul_sum,sum_cond_one M.joint ta _ (pos M _ _),mul_one,sumGiven M ta]

theorem weightPos (M : Net G) (t : Fin n) (A : Finset (Fin n)) (x : X n) (u : Fin 2) :
    0 < weight M.joint t A x u := by
  have cp (U V : Finset (Fin n)) (w : X n) : 0 < cond M.joint U V w :=
    div_pos (pos _ _ _) (pos _ _ _)
  exact sum_pos (fun z _ => mul_pos (cp _ _ _) (cp _ _ _)) ⟨x,by simp [off]⟩

theorem diagonal (M : Net G) (ht : t ∉ Z) (hy : y ∉ Z) (x : X n) :
    response M.joint t y Z x (x t) = cond M.joint {y} {t} x := by
  have dis : Disjoint Z ({y} ∪ ({t} : Finset _)) := by simp [hy,ht]
  conv_rhs => unfold cond
  rw [response,← sumMargSet M.joint dis x,sum_div]
  refine sum_congr rfl fun z hz => ?_
  have ez := memOff.mp hz t ht
  have e : Function.update z t (x t) = z := by rw [← ez,Function.update_eq_self]
  have p := condChain M Z {y} {t} z
  rw [union_comm Z {t},singleton_union t Z] at p
  rw [e,← p,cond,union_comm {y} Z,union_assoc,
    marg_congr _ {t} (z := z) (z' := x) (by simpa using ez)]

theorem scoreSum (hg : Acyclic G) (M : Net G) (x : X n) :
    score M.joint t y Z x =
      ∑ u, marg M.joint {t} (Function.update x t u) * response M.joint t y Z x u := by
  simp only [score,response,mul_sum,margT hg]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => ?_
  rw [marg_congr _ {t} (z := Function.update z t u) (z' := Function.update x t u)
    (by simp),mul_left_comm]

theorem rootGood (hg : Acyclic G) (rt : G t = ∅) (ht : t ∉ Z) (hy : y ∉ Z)
    (ta : t ∉ A) (hv : Fits G t y A Z) : Good G t y Z := by
  intro M x
  have e := hv M x
  have w := weights M ta x
  have p := sum_cond_one M.joint (notMem_empty t) x (pos M _ _)
  rw [rootEffect hg rt,← diagonal M ht hy] at e ⊢
  rw [scoreSum hg]
  simp only [Fin.sum_univ_two,margT hg] at e w p ⊢
  have eq : response M.joint t y Z x 0 = response M.joint t y Z x 1 := by
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) (x t) with h|h
    · rw [h] at e
      apply (mul_left_cancel₀ (weightPos M t A x 1).ne')
      linarith only [e,congrArg (fun r => r * response M.joint t y Z x 0) w]
    · rw [h] at e
      apply (mul_left_cancel₀ (weightPos M t A x 0).ne')
      linarith only [e,congrArg (fun r => r * response M.joint t y Z x 1) w]
  have all (u) : response M.joint t y Z x u = response M.joint t y Z x 1 := by
    rcases (show ∀ b : Fin 2, b = 0 ∨ b = 1 by decide) u with rfl|rfl
    · exact eq
    · rfl
  rw [eq,all (x t),← add_mul,p,one_mul]

theorem barTest (hg : Acyclic G) (ty : t ≠ y) (ht : t ∉ Z) (hy : y ∉ Z)
    (ta : t ∉ A) (hv : Fits G t y A Z) : DSep (bar G {t}) {t} {y} Z := by
  let J := under (bar G {t}) Z
  have hs : J.Sub G := fun i => (underSub _ _ i).trans (barSub _ _ i)
  have sink : Sinks J Z := fun _ hi _ e => (mem_sdiff.mp e).2 hi
  have rt : J t = ∅ := by simp [J,under,bar]
  have hj := acyclic_subgraph hg hs
  exact restore Z Subset.rfl (rootSep hj rt ty ht hy sink
    (rootGood hj rt ht hy ta (subFits hs hv)))

-- The off-diagonal weight, multiplied by the mass of treatment 1.
-- At a sink the A marginal stays fixed as the treatment table varies.
def flux (P Q : Law (Fin n)) (t : Fin n) (A : Finset (Fin n)) :=
  ∑ z ∈ off A (nil (Fin n)), marg P (insert t A) z *
    (1 - marg P (insert t A) z * (marg Q A z)⁻¹)

theorem pairMass (P : Law (Fin n)) (ta : t ∉ A) (z : X n) (hz : z t = 0) :
    marg P (insert t A) z + marg P (insert t A) (oneAt t z) = marg P A z := by
  have h := sum_marg_insert P ta z
  rwa [Fin.sum_univ_two,← hz,Function.update_eq_self] at h

theorem fluxWeight (ta : t ∉ A) (M : Net G) (Q : Law (Fin n))
    (hq : ∀ z, marg M.joint A z = marg Q A z) :
    flux M.joint Q t A = marg M.joint {t} (oneAt t (nil _)) *
      weight M.joint t A (oneAt t (nil _)) 0 := by
  rw [weight,sumOne ta,mul_sum,flux]
  refine sum_congr rfl fun z hz => ?_
  have ez : z t = 0 := memOff.mp hz _ ta
  have e : Function.update (oneAt t z) t 0 = z := by
    rw [oneAt,Function.update_idem,← ez,Function.update_eq_self]
  have p : marg M.joint {t} (oneAt t (nil _)) = marg M.joint {t} (oneAt t z) :=
    marg_congr _ _ (by simp [oneAt])
  rw [e,cond,cond,union_comm A,singleton_union,p,← mul_assoc,
      mul_div_cancel₀ _ (massPos M _ _),← hq,div_eq_mul_inv]
  have he := pairMass M.joint ta z ez
  rw [show marg M.joint (insert t A) (oneAt t z) =
      marg M.joint A z - marg M.joint (insert t A) z by linarith only [he]]
  have q := mul_inv_cancel₀ (massPos M A z)
  linarith only [congrArg (fun r => marg M.joint (insert t A) z * r) q]

theorem sinkEquation (ta : t ∉ A) (ht : t ∉ Z) (hy : y ∉ Z)
    (hv : Fits G t y A Z) (M : Net G) (Q : Law (Fin n))
    (hq : ∀ z, marg M.joint A z = marg Q A z) :
    let x := nil (Fin n)
    let w := oneAt t x
    let p := marg M.joint {t} w
    let D := insert t Z
    let f := flux M.joint Q t A
    ∑ z ∈ off Z x, (marg M.joint D (oneAt t z) * f *
        marg M.joint (insert y D) z) / marg M.joint D z =
      p * p * M.effect t y w - (p - f) * marg M.joint (insert y {t}) w := by
  intro x w p D f
  have he := hv M w
  have hw := weights M ta w
  have ew : w t = 1 := Function.update_self _ _ _
  have diag := diagonal M ht hy w
  rw [ew,cond,singleton_union] at diag
  rw [Fin.sum_univ_two,diag] at he
  rw [Fin.sum_univ_two] at hw
  have hf : f = p * weight M.joint t A w 0 := fluxWeight ta M Q hq
  have hp : p ≠ 0 := massPos M _ _
  have ee : p * response M.joint t y Z w 0 =
      ∑ z ∈ off Z x, (marg M.joint D (oneAt t z) * marg M.joint (insert y D) z) /
        marg M.joint D z := by
    unfold response w x
    rw [sumOne ht,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have ez : z t = 0 := memOff.mp hz _ ht
    have e : Function.update (oneAt t z) t 0 = z := by
      rw [oneAt,Function.update_idem,← ez,Function.update_eq_self]
    have ep : p = marg M.joint {t} (oneAt t z) := marg_congr _ _ (by simp [w,oneAt])
    rw [e,cond,cond,union_comm Z,singleton_union,singleton_union,ep,← mul_assoc,
      mul_div_cancel₀ _ (massPos M _ _),← mul_div_assoc]
  have e : p * p * M.effect t y w - (p - f) * marg M.joint (insert y {t}) w =
      f * (p * response M.joint t y Z w 0) := by
    rw [← he,hf,show weight M.joint t A w 1 = 1 - weight M.joint t A w 0 by linarith only [hw]]
    change p * p * (_ + _ * (_ / p)) - _ = _
    have q := div_mul_cancel₀ (marg M.joint (insert y {t}) w) hp
    linarith only [congrArg (fun r => p * (1 - weight M.joint t A w 0) * r) q]
  rw [e,ee,mul_sum]
  exact sum_congr rfl fun z _ => by ring

theorem sinkPole (hg : Acyclic G) (ta : t ∉ A) (ht : t ∉ Z) (hy : y ∉ Z)
    (hv : Fits G t y A Z) (ho : ∀ i, t ∉ G i) (M N : Net G)
    (hsame : ∀ i, i ≠ t → M.cpt i = N.cpt i) (u : ℝ)
    (hu : mass (line M N u) (insert t Z) = 0)
    (hn : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _),
      marg (line M N u) (insert t Z) z ≠ 0) :
    marg (line M N u) (insert t Z) (oneAt t (nil _)) * flux (line M N u) M.joint t A *
      mass (line M N u) (insert y (insert t Z)) = 0 := by
  let D := insert t Z
  let x := nil (Fin n)
  let w := oneAt t x
  let p (s : ℝ) := marg (line M N s) {t} w
  let f (s : ℝ) := flux (line M N s) M.joint t A
  have fp : Poly f := by
    apply sumP (off A x) (fun z s => marg (line M N s) (insert t A) z *
      (1 - marg (line M N s) (insert t A) z * (marg M.joint A z)⁻¹))
    intro z _
    exact (margPoly M N _ _).mul ((const _).sub ((margPoly M N _ _).mul (const _)))
  have pp : Poly p := margPoly M N _ _
  let c (s : ℝ) := p s * p s * M.effect t y w -
    (p s - f s) * marg (line M N s) (insert y {t}) w
  have cp : Poly c := ((pp.mul pp).mul (const _)).sub ((pp.sub fp).mul (margPoly M N _ _))
  refine isolateRatio (show x ∈ off Z x by simp [off])
    (fun z s => marg (line M N s) D z)
    (fun z s => marg (line M N s) D (oneAt t z) * f s * marg (line M N s) (insert y D) z)
    c u cp (fun _ => margPoly M N _ _)
    (fun _ => ((margPoly M N _ _).mul fp).mul (margPoly M N _ _)) ?_
    (fun s hs he' i _ => massPos (along M N s hs he') _ i) hu hn
  intro s hs he
  let L := along M N s hs he
  have eq (i) (hi : i ≠ t) : M.cpt i = L.cpt i := by
    funext z v
    simp only [L,along,← hsame i hi,blend]
    ring
  have eff : M.effect t y w = L.effect t y w := by
    unfold Model.effect
    congr 1
    funext z
    unfold Model.doJoint
    split
    · exact prod_congr rfl fun i hi => by
        rw [eq _ (by simpa using (mem_sdiff.mp hi).2)]
    · rfl
  unfold c
  rw [eff]
  exact sinkEquation ta ht hy hv L M.joint (sameMarginSink hg ho M L eq A ta)

theorem sumZero (P : Law (Fin n)) (ta : t ∉ A) :
    ∑ z ∈ off A (nil (Fin n)), marg P (insert t A) z = mass P {t} := by
  have d : Disjoint A ({t} : Finset _) := by simp [ta]
  simpa only [mass,nil,union_comm A {t},singleton_union] using sumMargSet P d (nil _)

-- Choose the name of the treatment level so that its probability
-- at the distinguished stratum exceeds its marginal probability.
theorem reverseSink (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (M : Net G) :
    ∃ N : Net G, (∀ S, t ∉ S → ∀ z, marg N.joint S z = marg M.joint S z) ∧
      ∀ S, t ∉ S → ∀ z : X n, z t = 0 →
        marg N.joint (insert t S) z = marg M.joint S z - marg M.joint (insert t S) z := by
  let N := toss M t (fun z => M.cpt t z 1)
    (fun z w e => by rw [M.local_ _ _ _ e]) (fun z => by
      have e := M.norm t z
      rw [Fin.sum_univ_two] at e
      exact ⟨M.pos _ _ _,by linarith only [e,M.pos t z 0]⟩)
  have eq (i) (hi : i ≠ t) : M.cpt i = N.cpt i := by simp [N,toss,hi]
  refine ⟨N,sameMarginSink hg ho M N eq,?_⟩
  intro S hs z hz
  rw [eq_sub_iff_add_eq,← pairMass M.joint hs z hz,add_comm _ (marg M.joint (insert t S) z)]
  congr 1
  have e : Function.update z t 0 = z := by rw [← hz,Function.update_eq_self]
  conv_lhs => arg 3; rw [← e]
  rw [margFix N hs,oneAt,margFix M hs]
  refine sum_congr rfl fun a _ => ?_
  have loc (i) (v : Fin 2) : M.cpt i (Function.update a t v) = M.cpt i a :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (by rintro rfl; exact ho i hj) _ _
  rw [decomp N t,decomp M t,Function.update_self,Function.update_self,
    show N.cpt t (Function.update a t 0) 0 = M.cpt t (Function.update a t 0) 1 by simp [N,toss],
    loc,loc]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [← eq _ (ne_of_mem_erase hi),loc,loc,Function.update_of_ne (ne_of_mem_erase hi),
    Function.update_of_ne (ne_of_mem_erase hi)]

theorem orient (hg : Acyclic G) (ho : ∀ i, t ∉ G i) (ht : t ∉ Z) (ty : t ≠ y)
    (M : Net G) (hc : cross M.joint Z t y ≠ 0)
    (hd : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _), Different Z t z M)
    (hm : cond M.joint {t} Z (nil _) ≠ marg M.joint {t} (nil _)) :
    ∃ N : Net G, cross N.joint Z t y ≠ 0 ∧
      (∀ z ∈ (off Z (nil (Fin n))).erase (nil _), Different Z t z N) ∧
      marg N.joint {t} (nil _) < cond N.joint {t} Z (nil _) := by
  rcases lt_or_gt_of_ne hm with h|h
  · obtain ⟨N,e,s⟩ := reverseSink hg ho M
    have c (z : X n) (hz : z t = 0) :
        cond N.joint {t} Z z = 1 - cond M.joint {t} Z z := by
      rw [cond,cond,singleton_union,e _ ht,s _ ht _ hz,sub_div,div_self (massPos M _ _)]
    have zx : nil (Fin n) t = 0 := rfl
    refine ⟨N,?_,?_,?_⟩
    · have p : t ∉ insert y Z := by simp [ty,ht]
      apply ne_of_eq_of_ne (b := -cross M.joint Z t y) _ (neg_ne_zero.mpr hc)
      unfold cross mass
      change marg _ _ (nil _) * marg _ _ (nil _) - marg _ _ (nil _) * marg _ _ (nil _) = _
      rw [s _ p _ zx,s _ ht _ zx,e _ ht,e _ p]
      unfold nil
      ring
    · intro z hz
      unfold Different
      rw [c _ zx,c _ (memOff.mp (mem_of_mem_erase hz) _ ht)]
      exact fun he => hd z hz (sub_right_injective he)
    · rw [c _ zx,← insert_empty_eq,s _ (notMem_empty _) _ zx,total hg,insert_empty_eq]
      linarith only [h]
  · exact ⟨M,hc,hd,h⟩

theorem sinkExclude (hg : Acyclic G) (ta : t ∉ A) (ht : t ∉ Z) (hy : y ∉ Z)
    (hv : Fits G t y A Z) (ho : ∀ i, t ∉ G i) (ty : t ≠ y)
    (M : Net G) (hc : cross M.joint Z t y ≠ 0)
    (hd : ∀ z ∈ (off Z (nil (Fin n))).erase (nil _), Different Z t z M)
    (hm : marg M.joint {t} (nil _) < cond M.joint {t} Z (nil _)) : False := by
  let x := nil (Fin n)
  let r := cond M.joint {t} Z x
  have er : r = marg M.joint (insert t Z) x / marg M.joint Z x := by
    simp only [r,cond,singleton_union]
  have hr : 0 < r := er ▸ div_pos (pos _ _ _) (pos _ _ _)
  obtain ⟨N,u,hn,hs,_⟩ := shift M ho r
  have zx : x t = 0 := rfl
  have h₀ : mass (line M N u) (insert t Z) = 0 := by
    change marg _ _ x = _
    rw [hs _ ht,ite_eq_left zx,er,div_mul_cancel₀ _ (massPos M _ _),sub_self]
  have h₁ (z : X n) (hz : z ∈ off (insert t Z) x) (hn : z ≠ x) :
      marg (line M N u) (insert t Z) z ≠ 0 := by
    rw [hs _ ht]
    by_cases e : z t = 0
    · rw [ite_eq_left e]
      have h : z ∈ (off Z x).erase x := by
        refine mem_erase.mpr ⟨hn,memOff.mpr fun i hi => ?_⟩
        by_cases p : i = t
        · subst i; exact e
        · exact memOff.mp hz _ (by simp [hi,p])
      intro eq
      apply hd _ h
      change r = _
      rw [cond,singleton_union,eq_div_iff (massPos M _ _)]
      exact (sub_eq_zero.mp eq).symm
    · rw [ite_eq_right e,neg_mul,sub_neg_eq_add]
      exact (add_pos (pos M _ _) (mul_pos hr (pos M _ _))).ne'
  have h₂ : marg (line M N u) (insert t Z) (oneAt t x) ≠ 0 := by
    apply h₁
    · refine memOff.mpr fun i hi => Function.update_of_ne ?_ _ _
      exact fun e => hi (e.symm ▸ mem_insert_self _ _)
    · intro e
      have := congrFun e t
      simp [oneAt,x,nil] at this
  have h₃ : flux (line M N u) M.joint t A ≠ 0 := by
    apply ne_of_lt
    calc
      _ ≤ ∑ z ∈ off A x, marg (line M N u) (insert t A) z := by
        refine sum_le_sum fun z _ => ?_
        have p := mul_nonneg (sq_nonneg (marg (line M N u) (insert t A) z))
          (inv_pos.mpr (pos M A z)).le
        linarith only [p]
      _ = mass (line M N u) {t} := sumZero _ ta
      _ < 0 := by
        change marg _ _ x < _
        rw [← insert_empty_eq,hs _ (notMem_empty _),ite_eq_left zx,total hg,mul_one,insert_empty_eq]
        exact sub_neg.mpr hm
  have hz := sinkPole hg ta ht hy hv ho M N hn u h₀ (by
    intro z hz
    exact h₁ z (memOff.mpr fun i hi =>
      memOff.mp (mem_of_mem_erase hz) i (fun h => hi (mem_insert_of_mem h))) (ne_of_mem_erase hz))
  have hyy := (mul_eq_zero.mp hz).resolve_left (mul_ne_zero h₂ h₃)
  change marg _ _ x = 0 at hyy
  rw [insert_comm y t,hs _ (by simp [ty,ht]),ite_eq_left zx,er,sub_eq_zero,div_mul_eq_mul_div,
      eq_div_iff (massPos M _ _)] at hyy
  exact hc (sub_eq_zero.mpr hyy)

theorem sinkT (hg : Acyclic G) (ta : t ∉ A) (ht : t ∉ Z) (hy : y ∉ Z) (ty : t ≠ y)
    (ho : ∀ i, t ∉ G i) (hv : Fits G t y A Z)
    (full : ∀ v ∈ Z, ¬ DSep G {t} {v} (Z.erase v)) (ne : Z.Nonempty) :
    DSep G {t} {y} Z := by
  by_contra bad
  obtain ⟨v,hvZ⟩ := ne
  let S := (off Z (nil (Fin n))).erase (nil _)
  obtain ⟨M,hc,hd⟩ := separate hg ht full bad
  have g : Generic G (fun M => cross M.joint Z t y ≠ 0) :=
    genLaw _ (fun P => cross P Z t y) (fun _ => Iff.rfl) (fun _ _ => crossPoly _ _ _ _ _)
  have e := genMany S (Different (G := G) Z t) (fun _ _ => genDiff _ _ _ _)
    (fun i hi => ⟨M,hd i hi⟩)
  obtain ⟨N,⟨c,d⟩,p⟩ := meet (genAnd g e.1) (genMarg G Z t) ⟨M,hc,hd⟩
    (differs hg ht hvZ (full v hvZ))
  obtain ⟨L,l,j,k⟩ := orient hg ho ht ty N c d p
  exact sinkExclude hg ta ht hy hv ho ty L l j k

theorem dropFits (hg : Acyclic G) (ht : t ∉ Z)
    (hk : k ∉ Z) (kt : k ≠ t) (ky : k ≠ y) (d : DSep G {t} {k} Z)
    (hv : Fits G t y A (insert k Z)) : Fits G t y A Z := by
  intro M x
  rw [← hv M x]
  refine sum_congr rfl fun u _ => congrArg _ ?_
  rw [response,response,sum_off_insert hk]
  refine sum_congr rfl fun z _ => ?_
  let w := Function.update z t u
  have e (v : Fin 2) : Function.update (Function.update z k v) t u =
      Function.update w k v := Function.update_comm kt _ _ _
  have h₁ : k ∉ Z ∪ ({t} : Finset _) := by simp [hk,kt]
  have h₂ : k ∉ ({y} : Finset _) ∪ insert t Z := by simp [hk,kt,ky]
  have chain (v : Fin 2) :
      cond M.joint (insert k Z) {t} (Function.update z k v) =
      cond M.joint Z {t} z * cond M.joint {k} (insert t Z) (Function.update w k v) := by
    rw [← singleton_union,condChain M,condEq _ h₁]
    congr 1
    rw [← e,union_comm,singleton_union,← singleton_union,markov hg M d.symm,markov hg M d.symm]
    exact (condEq _ (by simp [kt.symm,ht] : t ∉ ({k} : Finset _) ∪ Z) _ _).symm
  have chainY (a : X n) :
      cond M.joint {k} (insert t Z) a * cond M.joint {y} (insert k (insert t Z)) a =
      cond M.joint (insert k {y}) (insert t Z) a := by
    simpa only [singleton_union,pair_comm k y] using (condChain M {k} {y} (insert t Z) a).symm
  simp only [e,insert_comm t k,chain,mul_assoc,chainY,← mul_sum,sumCond M h₂]
  rfl

theorem observed (hg : Acyclic G) (ta : t ∉ A) (ht : t ∉ Z) (hy : y ∉ Z) (ty : t ≠ y)
    (hd : DSep G {t} {y} Z) (hv : Fits G t y A Z) (M : Net G) (x : X n) :
    cond M.joint {y} {t} x = M.effect t y x := by
  have d (w : X n) : cond M.joint {y} (insert t Z) w = cond M.joint {y} Z w := by
    simpa only [singleton_union] using markov hg M hd.symm w
  have e (u) : response M.joint t y Z x u = cond M.joint {y} {t} x := by
    rw [← diagonal M ht hy x]
    simp only [response,d,condEq _ (show t ∉ ({y} : Finset _) ∪ Z by simp [ty,ht])]
  rw [← hv M x]
  simp only [e,← sum_mul,weights M ta,one_mul]

theorem underCase (hg : Acyclic G) (ta : t ∉ A) (ty : t ≠ y) (ht : t ∉ Z) (hy : y ∉ Z)
    (ho : ∀ i, t ∉ G i) (hv : Fits G t y A Z) :
    (∀ (M : Net G) (x : X n), cond M.joint {t} Z x = cond M.joint {t} ∅ x) ∨
    (DSep G {t} {y} Z ∧ DSep G {t} {y} ∅) := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    by_cases h : ∃ k ∈ Z, DSep G {t} {k} (Z.erase k)
    · obtain ⟨k,hk,hd⟩ := h
      have ht' : t ∉ Z.erase k := fun h => ht (mem_of_mem_erase h)
      have hy' : y ∉ Z.erase k := fun h => hy (mem_of_mem_erase h)
      have g := dropFits (A := A) (y := y) hg ht' (notMem_erase k Z) (by rintro rfl; contradiction)
        (by rintro rfl; contradiction) hd (by rwa [insert_erase hk])
      rcases ih _ (erase_ssubset hk) ht' hy' g with p|⟨p,q⟩
      · left
        intro M x
        have a := markov hg M hd x
        rw [singleton_union,insert_erase hk] at a
        exact a.trans (p M x)
      · exact .inr ⟨by simpa only [insert_erase hk] using addCond hg p (.inl hd),q⟩
    by_cases he : Z.Nonempty
    · have d := sinkT hg ta ht hy ty ho hv (fun i hi hi' => h ⟨i,hi,hi'⟩) he
      have e := noObsBias hg ty.symm (observed hg ta ht hy ty d hv)
      have eq : under G {t} = G := by
        funext i
        simp [under,← erase_eq,erase_eq_of_notMem (ho i)]
      exact .inr ⟨d,eq ▸ e⟩
    · rw [not_nonempty_iff_eq_empty.mp he]
      exact .inl (fun _ _ => rfl)


-- Elementwise separation is enough, by binary completeness.
theorem eachSep (hg : Acyclic G)
    (h : ∀ i ∈ A, ∀ j ∈ B, DSep G {i} {j} Z) : DSep G A B Z := by
  apply complete hg
  intro i hi j hj M
  have e := markov hg M (h i hi j hj) (nil _)
  simp only [cond,singleton_union] at e
  rw [div_eq_div_iff (massPos M _ _) (massPos M _ _)] at e
  exact sub_eq_zero.mpr e

theorem sepPartDir {ι : Type} [Fintype ι] [DecidableEq ι] {G : Graph ι}
    {A B Z U V : Finset ι}
    (h : DSepDir G A B Z) (ha : U ⊆ A) (hb : V ⊆ B) : DSepDir G U V Z := by
  have hs : ancestors G (U ∪ V ∪ Z) ⊆ ancestors G (A ∪ B ∪ Z) := by
    intro i hi
    obtain ⟨j,hj,p⟩ := anc_iff_reaches.mp hi
    exact anc_iff_reaches.mpr ⟨j,union_subset_union (union_subset_union ha hb) Subset.rfl hj,p⟩
  have adj (i j) (e : moralAdj G (ancestors G (U ∪ V ∪ Z)) i j) :
      moralAdj G (ancestors G (A ∪ B ∪ Z)) i j := by
    refine ⟨hs e.1,hs e.2.1,?_⟩
    rcases e.2.2 with a|a|⟨c,hc,b⟩
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr ⟨c,hs hc,b⟩)
  have inc (l : ℕ) :
      (addNeighbours G (ancestors G (U ∪ V ∪ Z)) Z)^[l] (U \ Z) ⊆
      (addNeighbours G (ancestors G (A ∪ B ∪ Z)) Z)^[l] (A \ Z) := by
    induction l with
    | zero => exact fun i hi => mem_sdiff.mpr ⟨ha (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
    | succ l ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with e|e
      · exact mem_union_left _ (ih e)
      obtain ⟨hz,j,hj,d⟩ := (mem_filter.mp e).2
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hz,j,ih hj,adj _ _ d⟩)
  exact Disjoint.mono (inc _) (fun _ hi =>
    mem_sdiff.mpr ⟨hb (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩) h

theorem sepPart (h : DSep G A B Z) {i j} (hi : i ∈ A) (hj : j ∈ B) :
    DSep G {i} {j} Z :=
  ⟨sepPartDir h.1 (singleton_subset_iff.mpr hi) (singleton_subset_iff.mpr hj),
   sepPartDir h.2 (singleton_subset_iff.mpr hj) (singleton_subset_iff.mpr hi)⟩

theorem joinSep (hg : Acyclic G) (h : DSep G {t} Z ∅) (d : DSep G {t} {y} ∅) :
    DSep G {t} {y} Z := by
  have e : DSep G {t} (insert y Z) ∅ := by
    apply eachSep hg
    intro i hi j hj
    obtain rfl := mem_singleton.mp hi
    rcases mem_insert.mp hj with rfl|p
    · exact d
    exact sepPart h hi p
  apply byCond hg
  intro M
  have a := markov hg M e (nil _)
  have b := markov hg M h (nil _)
  rw [union_empty] at a b
  exact a.trans b.symm

-- In the randomized graph a parent of treatment has no common source
-- with either treatment or B. This allows us to include all parents
-- together with the outcome in the conditional independence.
theorem parentsTest (hg : Acyclic G) (ht : t ∉ Z)
    (h : DSep (under G {t}) {t} Z ∅) (d : DSep (bar G {t}) {t} {y} Z) :
    Disjoint (G t) Z ∧ DSep (bar G {t}) {t} (insert y (G t)) Z := by
  let J := bar G {t}
  have hj := acyclic_subgraph hg (barSub G {t})
  have aux (p) (hp : p ∈ G t) (b) (hb : b ∈ insert t Z)
      (q) (a : Reaches J q p) (c : Reaches J q b) : False := by
    have qt : q ≠ t := by
      rintro rfl
      exact mem_parent_no_reverse hg hp (reaches_sub (barSub _ _) a)
    have r := under_into_t G hg t q ((reaches_sub (barSub _ _) a).tail hp)
    have root : J t = ∅ := by simp [J,bar]
    rcases mem_insert.mp hb with rfl|hb
    · exact qt (root_source root c)
    have m := reach_cut_out_of_no_reaches c (fun e => qt (root_source root e))
    have sub : (under J {t}).Sub (under G {t}) := by
      intro i j he
      exact mem_sdiff.mpr ⟨barSub _ _ i (mem_sdiff.mp he).1,(mem_sdiff.mp he).2⟩
    exact not_sep_of_common_source _ _ (fun _ => Subset.rfl) t b ∅ (notMem_empty _)
      (notMem_empty _) (fun i _ _ => notMem_empty i) q r (reaches_sub sub m)
      (sepPart h (mem_singleton_self _) hb)
  constructor
  · exact disjoint_left.mpr fun p hp hb => aux p hp p (mem_insert_of_mem hb) p .refl .refl
  apply eachSep hj
  intro i hi p hp
  rw [mem_singleton.mp hi]
  rcases mem_insert.mp hp with rfl|hp
  · exact d
  have s : DSep J {p} (insert t Z) ∅ := by
    apply eachSep hj
    intro j hj' b hb
    rw [mem_singleton.mp hj']
    by_contra hn
    obtain ⟨q,a,c⟩ := common_source_of_not_sep_empty J _ _ hn
    exact aux p hp b hb q a c
  simpa only [erase_insert ht,union_empty] using (sepMove s (mem_insert_self _ _)).symm

def randomize (M : Net G) (t : Fin n) : Net (bar G {t}) where
  cpt := (reset M t).cpt
  pos := (reset M t).pos
  norm := (reset M t).norm
  local_ := by
    intro i z w e
    by_cases k : i = t
    · simp [reset,toss,k]
    · exact (reset M t).local_ _ _ _ (by simpa [bar,k] using e)

theorem randomEffect (hg : Acyclic G) (M : Net G) (x : X n) :
    M.effect t y x = cond (randomize M t).joint {y} {t} x := by
  rw [← rootEffect (acyclic_subgraph hg (barSub _ _)) (by simp [bar])]
  unfold Model.effect
  congr 1
  funext z
  unfold Model.doJoint
  split
  · refine prod_congr rfl fun i hi => ?_
    have ne : i ≠ t := by simpa using (mem_sdiff.mp hi).2
    simp [randomize,reset,toss,ne]
  · rfl

theorem rootMass (hg : Acyclic G) (h : G t = ∅) (M : Net G) (x : X n) :
    marg M.joint {t} x = M.cpt t x (x t) := by
  have eq (S : Finset (Fin n)) : marg M.joint (insert t S) x =
      M.cpt t x (x t) * marg (M.doJoint {t} x) S x := by
    unfold marg
    rw [mul_sum]
    simp only [sum_filter, mem_insert, forall_eq_or_imp]
    refine sum_congr rfl fun w _ => ?_
    by_cases hs : ∀ i ∈ S, w i = x i
    · by_cases ht : w t = x t
      · have e := M.local_ t w x (by simp [h])
        simp only [ht,true_and,ite_true,Model.doJoint,mem_singleton,forall_eq,
          ← erase_eq,decomp M t w,e]
      · simp [ht,Model.doJoint]
    · simp [hs]
  have e := eq ∅
  rw [insert_empty_eq,marg_empty,M.sum_doJoint hg,mul_one] at e
  exact e

theorem frozenSet (hg : Acyclic G) (h : DSep (under G {t}) {t} Z ∅)
    (M : Net G) (x : X n) :
    cond M.joint Z {t} x = marg (freeze M t x).joint Z x := by
  have e (S : Finset (Fin n)) (ht : t ∈ S) :
      marg M.joint S x = marg (freeze M t x).joint S x := by
    unfold marg
    rw [sum_filter,sum_filter]
    refine sum_congr rfl fun z _ => ?_
    split
    · next p =>
      have eq : Function.update z t (x t) = z := by rw [← p t ht,Function.update_eq_self]
      simp only [Model.joint,freeze,eq]
    · rfl
  have d := markov (acyclic_subgraph hg (underSub _ _)) (freeze M t x) h.symm x
  rw [union_empty,cond,cond,union_empty,total (acyclic_subgraph hg (underSub _ _)),div_one] at d
  rw [cond,e _ (by simp),e _ (by simp)]
  exact d

theorem sameZ (hg : Acyclic G) (ht : t ∉ Z) (h : DSep (under G {t}) {t} Z ∅)
    (M : Net G) (x : X n) :
    cond M.joint Z {t} x = cond (randomize M t).joint Z {t} x := by
  change _ = cond (reset M t).joint Z {t} x
  rw [frozenSet hg h,frozenSet hg h]
  exact sameMarginSink (acyclic_subgraph hg (underSub _ _)) (t := t) (by simp [under])
    (freeze (reset M t) t x) (freeze M t x) (fun i hi => by simp [freeze,reset,toss,hi]) Z ht x

theorem scaleZ (hg : Acyclic G) (ht : t ∉ Z) (h : DSep (under G {t}) {t} Z ∅)
    (M : Net G) (x : X n) :
    marg M.joint (insert t Z) x =
      2 * marg M.joint {t} x * marg (randomize M t).joint (insert t Z) x := by
  have p := sameZ hg ht h M x
  rw [cond,cond,union_comm Z,singleton_union,
    div_eq_div_iff (massPos M _ _) (massPos (randomize M t) _ _),
    rootMass (acyclic_subgraph hg (barSub _ _)) (by simp [bar])] at p
  have e : (randomize M t).cpt t x (x t) = 1 / 2 := by
    simp only [randomize,reset,toss,ite_true]
    split <;> norm_num
  rw [e] at p
  linarith only [p]

-- Conditioning on the parents exposes treatment's likelihood ratio
-- relative to the randomized graph, even if Y is itself a parent.
theorem scaleParents (M : Net G) (x : X n) (hs : G t ⊆ B) (ht : t ∈ B) :
    marg M.joint B x = (2 * M.cpt t x (x t)) * marg (randomize M t).joint B x := by
  unfold marg
  rw [mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have e : ∀ i ∈ B, z i = x i := by simpa only [mem_filter,mem_univ,true_and] using hz
  have f := M.local_ t z x fun i hi => e i (hs hi)
  have p : (randomize M t).cpt t z (z t) = 1 / 2 := by
    simp only [randomize,reset,toss,ite_true]
    split <;> norm_num
  have q : (∏ i ∈ univ.erase t, (randomize M t).cpt i z (z i)) =
      ∏ i ∈ univ.erase t, M.cpt i z (z i) := by
    refine prod_congr rfl fun i hi => ?_
    simp [randomize,reset,toss,ne_of_mem_erase hi]
  rw [decomp M t,decomp (randomize M t) t,p,q,f,e t ht]
  ring

theorem reweight (hg : Acyclic G) (ht : t ∉ Z)
    (h : DSep (under G {t}) {t} Z ∅)
    (d : DSep (bar G {t}) {t} (insert y (G t)) Z) (M : Net G) (x : X n) :
    marg M.joint {t} x * cond M.joint (insert y (G t)) (insert t Z) x =
      M.cpt t x (x t) * cond (randomize M t).joint (insert y (G t)) Z x := by
  have e := markov (acyclic_subgraph hg (barSub _ _)) (randomize M t) d.symm x
  rw [singleton_union] at e
  rw [← e,cond,cond,scaleParents (t := t) M x (fun i hi =>
    mem_union_left _ (mem_insert_of_mem hi)) (by simp),scaleZ hg ht h M x]
  rw [← mul_div_assoc,← mul_div_assoc,div_eq_div_iff
    (mul_ne_zero (mul_ne_zero two_ne_zero (massPos M _ _)) (massPos (randomize M t) _ _))
    (massPos (randomize M t) _ _)]
  ring

theorem sumOut (M : Net G) (x : X n) (hd : Disjoint A ({y} ∪ Z)) :
    ∑ z ∈ off A x, cond M.joint (insert y A) Z z = cond M.joint {y} Z x := by
  conv_rhs => unfold cond
  rw [← sumMargSet _ hd,sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [cond,← singleton_union,union_comm {y},union_assoc]
  rw [marg_congr _ Z (z := z) (z' := x) (fun i hi =>
    memOff.mp hz i (disjoint_right.mp hd (mem_union_right _ hi)))]

theorem sumUpdate (ht : t ∉ Z) (x : X n) (u : Fin 2) (f : X n → ℝ) :
    ∑ w ∈ off Z (Function.update x t u), f w =
      ∑ z ∈ off Z x, f (Function.update z t u) := by
  symm
  refine sum_nbij' (fun z => Function.update z t u) (fun w => Function.update w t (x t))
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [h]
    rw [Function.update_of_ne h,Function.update_of_ne h,memOff.mp hz i hi]
  · intro w hw
    refine memOff.mpr fun i hi => ?_
    by_cases h : i = t
    · simp [h]
    rw [Function.update_of_ne h,memOff.mp hw i hi,Function.update_of_ne h]
  · intro z hz
    rw [Function.update_idem,← memOff.mp hz t ht,Function.update_eq_self]
  · intro w hw
    have e : w t = u := (memOff.mp hw t ht).trans (Function.update_self _ _ _)
    rw [Function.update_idem,← e,Function.update_eq_self]

theorem innerFront (hg : Acyclic G) (ht : t ∉ Z) (ty : t ≠ y)
    (h : DSep (under G {t}) {t} Z ∅) (d : DSep (bar G {t}) {t} {y} Z)
    (M : Net G) (x : X n) :
    ∑ u, cond M.joint {t} ∅ (Function.update x t u) *
      cond M.joint {y} (insert t Z) (Function.update x t u) =
      cond (randomize M t).joint {y} Z x := by
  obtain ⟨dis,dep⟩ := parentsTest hg ht h d
  let S := (G t).erase y
  have tt : t ∉ G t := fun p => mem_parent_no_reverse hg p .refl
  have ts : t ∉ S := by simp [S,tt]
  have dz : Disjoint S ({y} ∪ Z) := by
    simp only [S,disjoint_union_right,disjoint_singleton_right,notMem_erase,not_false_eq_true,true_and]
    exact Disjoint.mono_left (erase_subset _ _) dis
  have dt : Disjoint S ({y} ∪ insert t Z) := by
    rw [union_insert]
    exact disjoint_insert_right.mpr ⟨ts,dz⟩
  have es : insert y S = insert y (G t) := by simp [S]
  have term (u : Fin 2) :
      cond M.joint {t} ∅ (Function.update x t u) *
        cond M.joint {y} (insert t Z) (Function.update x t u) =
      ∑ z ∈ off S x, M.cpt t z u * cond (randomize M t).joint (insert y S) Z z := by
    rw [margT hg,← sumOut M _ dt,sumUpdate ts,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [es,marg_congr _ {t} (z := Function.update x t u) (z' := Function.update z t u)
      (by simp),reweight hg ht h dep,Function.update_self]
    have ec := M.local_ t (Function.update z t u) z (fun i hi =>
      Function.update_of_ne (by rintro rfl; contradiction) _ _)
    rw [ec,condEq _ (by simp [ty,tt,ht] : t ∉ insert y (G t) ∪ Z)]
  simp only [term]
  rw [sum_comm]
  simp only [← sum_mul,M.norm,one_mul,sumOut _ _ dz]

theorem frontGood (hg : Acyclic G) (ht : t ∉ Z) (hy : y ∉ Z) (ty : t ≠ y)
    (h : DSep (under G {t}) {t} Z ∅) (d : DSep (bar G {t}) {t} {y} Z) :
    Good G t y Z := by
  intro M x
  rw [randomEffect hg,← diagonal (randomize M t) ht hy,score,response]
  refine sum_congr rfl fun z hz => ?_
  have e : Function.update z t (x t) = z := by
    rw [← memOff.mp hz _ ht,Function.update_eq_self]
  have p := markov (acyclic_subgraph hg (barSub _ _)) (randomize M t) d.symm z
  rw [singleton_union] at p
  rw [e,p,sameZ hg ht h,innerFront hg ht ty h d]

-- Agreement with the front-door functional in a model with observational
-- bias forces the two averaging distributions to be equal.
theorem sameWeight (hg : Acyclic G) (ta : t ∉ A) (ht : t ∉ Z) (hy : y ∉ Z)
    (hv : Fits G t y A Z) (g : Good G t y Z) (M : Net G) (x : X n)
    (ne : cond M.joint {y} {t} x ≠ M.effect t y x) :
    weight M.joint t A x (x t) = marg M.joint {t} x := by
  let r := response M.joint t y Z x
  let w := weight M.joint t A x
  let p (u) := marg M.joint {t} (Function.update x t u)
  have a : ∑ u, w u * r u = M.effect t y x := hv M x
  have b : ∑ u, p u * r u = M.effect t y x := (scoreSum hg M x).symm.trans (g M x)
  have c : ∑ u, w u = 1 := weights M ta x
  have d : ∑ u, p u = 1 := by
    simpa only [margT hg] using sum_cond_one M.joint (notMem_empty t) x (pos M _ _)
  rw [Fin.sum_univ_two] at a b c d
  have nr : r 0 ≠ r 1 := by
    intro he
    apply ne
    rw [← diagonal M ht hy,← a,he,← add_mul,c,one_mul]
    change r (x t) = _
    rcases (show ∀ u : Fin 2, u = 0 ∨ u = 1 by decide) (x t) with e|e
    · rwa [e]
    · rw [e]
  have e : (w 0 - p 0) * (r 0 - r 1) = 0 := by
    linarith only [a,b,congrArg (fun s => s * r 1) c,congrArg (fun s => s * r 1) d]
  have k := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr nr))
  have f (u) : w u = p u := by
    rcases (show ∀ u : Fin 2, u = 0 ∨ u = 1 by decide) u with rfl|rfl
    · exact k
    · linarith only [c,d,k]
  simpa only [w,p,Function.update_eq_self] using f (x t)

-- The excess diagonal probability, times P(t), is the variance
-- of P(t | A). Every stratum has strictly positive mass.
theorem varianceZero (hg : Acyclic G) (ta : t ∉ A) (M : Net G) (x : X n)
    (he : weight M.joint t A x (x t) = marg M.joint {t} x) :
    ∀ z ∈ off A x, cond M.joint {t} A z = marg M.joint {t} x := by
  let p := marg M.joint {t} x
  let q := cond M.joint {t} A
  let a := marg M.joint A
  let b := cond M.joint A {t}
  have e (z) (hz : z ∈ off A x) : a z * q z = p * b z := by
    have ez : marg M.joint {t} x = marg M.joint {t} z :=
      marg_congr _ _ (by simpa using (memOff.mp hz t ta).symm)
    unfold a q p b
    rw [cond,cond,ez,mul_div_cancel₀ _ (massPos M _ _),mul_div_cancel₀ _ (massPos M _ _),
      union_comm]
  have sa : ∑ z ∈ off A x, a z = 1 := by
    have s := sumMargSet M.joint (B := A) (A := ∅) (by simp) x
    rw [union_empty,total hg] at s
    exact s
  have sb : ∑ z ∈ off A x, b z = 1 := sumGiven M ta x
  have sw : ∑ z ∈ off A x, b z * q z = p := by
    unfold p
    rw [← he,weight]
    refine sum_congr rfl fun z hz => ?_
    rw [← memOff.mp hz t ta,Function.update_eq_self]
  have zero : ∑ z ∈ off A x, a z * (q z - p)^2 = 0 := by
    calc
      _ = ∑ z ∈ off A x, (p * (b z * q z) - 2 * p^2 * b z + p^2 * a z) := by
        refine sum_congr rfl fun z hz => ?_
        linarith only [congrArg (fun v => v * (q z - 2*p)) (e z hz)]
      _ = 0 := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,sa,sb,sw]
        ring
  intro z hz
  by_contra bad
  have sp : 0 < ∑ z ∈ off A x, a z * (q z - p)^2 :=
    sum_pos' (fun w _ => mul_nonneg (pos M _ _).le (sq_nonneg _))
      ⟨z,hz,mul_pos (pos M _ _) (sq_pos_of_ne_zero (sub_ne_zero.mpr bad))⟩
  exact sp.ne' zero

theorem allStrata (hg : Acyclic G) (ta : t ∉ A) (M : Net G) (x : X n)
    (he : weight M.joint t A x (x t) = marg M.joint {t} x) (z : X n) :
    cond M.joint {t} A z = cond M.joint {t} ∅ z := by
  let w : X n := fun i => if i ∈ A then z i else x i
  have hw : w ∈ off A x := memOff.mpr fun i hi => ite_eq_right hi
  have e : cond M.joint {t} A (Function.update z t (x t)) =
      cond M.joint {t} ∅ (Function.update z t (x t)) := by
    have a (i) (hi : i ∈ ({t} : Finset _) ∪ A) : Function.update z t (x t) i = w i := by
      by_cases h : i = t
      · simp [w,h,ta]
      have m : i ∈ A := (mem_union.mp hi).resolve_left (by simpa using h)
      simp [w,m,h]
    rw [cond_congr _ _ _ a,varianceZero hg ta M x he w hw,margT hg]
    exact marg_congr _ _ (by simp)
  have a := sum_cond_one M.joint ta z (pos M _ _)
  have b := sum_cond_one M.joint (notMem_empty t) z (pos M _ _)
  rw [Fin.sum_univ_two] at a b
  suffices ∀ u, cond M.joint {t} A (Function.update z t u) =
      cond M.joint {t} ∅ (Function.update z t u) by
    simpa using this (z t)
  intro u
  rcases (show ∀ u : Fin 2, u = 0 ∨ u = 1 by decide) (x t) with f|f <;>
    rw [f] at e <;>
    rcases (show ∀ u : Fin 2, u = 0 ∨ u = 1 by decide) u with rfl|rfl <;>
    linarith only [a,b,e]

theorem genericBias (G : Graph (Fin n)) (t y : Fin n) (x : X n) :
    Generic G (fun M => cond M.joint {y} {t} x ≠ M.effect t y x) := by
  intro M N
  let E (s : ℝ) := marg (fun a : X n =>
    if ∀ i ∈ ({t} : Finset _), a i = x i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0) {y} x
  have ep : Poly E := by
    unfold E marg
    apply sumP _ (fun a s => if ∀ i ∈ ({t} : Finset _), a i = x i then
      ∏ i ∈ univ \ {t}, blend s (M.cpt i a (a i)) (N.cpt i a (a i)) else 0)
    intro a _
    split
    · exact prodP _ (fun i s => blend s (M.cpt i a (a i)) (N.cpt i a (a i))) (fun _ _ => linear _ _)
    · exact const _
  have eq (L : Net G) : cond L.joint {y} {t} x ≠ L.effect t y x ↔
      marg L.joint ({y} ∪ {t}) x - L.effect t y x * marg L.joint {t} x ≠ 0 := by
    rw [cond,ne_eq,div_eq_iff (massPos L _ _),ne_eq,sub_eq_zero]
  refine ⟨_,(margPoly M N ({y} ∪ {t}) x).sub (ep.mul (margPoly M N {t} x)),?_,?_,?_⟩
  · intro s hs he
    dsimp only; rw [eq]
    simp only [E,marg,Model.effect,Model.doJoint,along,Model.joint,line,mem_singleton,forall_eq]
  · dsimp only; rw [eq]
    simp [E,marg,Model.effect,Model.doJoint,Model.joint,line,blend]
  · dsimp only; rw [eq]
    simp [E,marg,Model.effect,Model.doJoint,Model.joint,line,blend]

theorem genericCond (G : Graph (Fin n)) (t : Fin n) (A : Finset (Fin n)) (x : X n) :
    Generic G (fun M => cond M.joint {t} A x ≠ cond M.joint {t} ∅ x) := by
  apply genLaw _ (fun P => marg P ({t} ∪ A) x * marg P ∅ x -
    marg P ({t} ∪ ∅) x * marg P A x)
  · intro M
    rw [cond,cond,ne_eq,div_eq_div_iff (massPos M _ _) (massPos M _ _),ne_eq,sub_eq_zero]
  · exact fun M N => ((margPoly M N _ _).mul (margPoly M N _ _)).sub
      ((margPoly M N _ _).mul (margPoly M N _ _))

theorem needA (hg : Acyclic G) (ta : t ∉ A) (ht : t ∉ Z) (hy : y ∉ Z) (ty : t ≠ y)
    (hv : Fits G t y A Z) (g : Good G t y Z) (hn : ¬ DSep (under G {t}) {t} {y} ∅) :
    DSep G {t} A ∅ := by
  have bad : ∃ (M : Net G) (x : X n), cond M.joint {y} {t} x ≠ M.effect t y x := by
    by_contra! h
    exact hn (noObsBias hg ty.symm h)
  obtain ⟨M,x,hm⟩ := bad
  apply constantCond hg ta
  intro N z
  by_contra he
  obtain ⟨L,hl,hj⟩ := meet (genericBias G t y x) (genericCond G t A z) ⟨M,hm⟩ ⟨N,he⟩
  exact hj (allStrata hg ta L x (sameWeight hg ta ht hy hv g L x hl) z)

-- The two tests suffice at the original binding. Pruning was only
-- needed within the proofs on the modified graphs.
theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  have ty : t ≠ y := by simpa [hr.treatment,hr.outcome] using hr.disjoint 0 1 (by decide)
  have ta : t ∉ R 2 := by simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
  have ht : t ∉ R 3 := by simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
  have hy : y ∉ R 3 := by simpa [hr.outcome] using hr.disjoint 1 3 (by decide)
  have f := start hr hv
  have hb := barTest hg ty ht hy ta f
  have hu := acyclic_subgraph hg (underSub G {t})
  apply GraphCond.Pruned.base
  have direct (d : DSep (under G {t}) {t} {y} (R 3))
      (e : DSep (under G {t}) {t} {y} ∅) : C.sets n G R := by
    simp [Crit.sets,C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome]
    exact .inr ⟨combine hg ty ht d hb,e⟩
  rcases underCase hu ta ty ht hy (by simp [under]) (subFits (underSub _ _) f) with h|⟨d,e⟩
  · have s := constantCond hu ht h
    by_cases e : DSep (under G {t}) {t} {y} ∅
    · exact Or.inl (direct (joinSep hu s e) e)
    have p := needA hg ta ht hy ty f (frontGood hg ht hy ty s hb) e
    apply Or.inr
    constructor
    · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment] using p
    · apply Crit.Pruned.base
      simp [C_1,Crit.HoldsSets,Mut.graphSets,roleUnion,regroup,hr.treatment,hr.outcome]
      exact .inr ⟨s,hb⟩
  · exact Or.inl (direct d e)

end

end IdTheory.Discovered.Shape47

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape47.F IdTheory.Discovered.Shape47.H :=
  IdTheory.Discovered.Shape47.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape47.F IdTheory.Discovered.Shape47.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape47.necessary

#print axioms IdTheory.Discovered.Shape47.necessary
