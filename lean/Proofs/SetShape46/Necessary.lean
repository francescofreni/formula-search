import IdTheory
import IdTheory.Formula
import IdTheory.SetFormula
import IdTheory.SetVia
import IdTheory.SetNecessity
import Mathlib.Tactic.FieldSimp

namespace IdTheory.Discovered.Shape46

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b | t) (sum_{t} P(t | b) P(y | a, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {A} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {B} | {} in G) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ (({T} ⊥ {A} | {} in G) ∨ (({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.dsep ⟨[], [2]⟩ [2] [1] [0]))))))

/-- When a variable `C` may be removed, from A: (({Y} ⊥ {C} | {T, A} in G) ∨ (({T} ⊥ {C} | {A} in G) ∧ ({T, B} ⊥ {C} | {A} in G))); from B: (({T} ⊥ {C} | {B} in G) ∨ ({T, A} ⊥ {C} | {B} in G)). -/
def D : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [1] [4] [0, 2]) (.and (.dsep ⟨[], []⟩ [0] [4] [2]) (.dsep ⟨[], []⟩ [0, 3] [4] [2]))), (.or (.dsep ⟨[], []⟩ [0] [4] [3]) (.dsep ⟨[], []⟩ [0, 2] [4] [3]))]

/-- A step to Σ_{a, b} P(a | b, t) P(b | t) [Σ_{t'} P(t') P(y | a, b, t')]: ({T} ⊥ {B} | {} in G). -/
def W_1 : Crit 4 := (.dsep ⟨[], []⟩ [0] [3] [])

/-- Its criterion: ((({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {A, B} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {A, B} in G[bar T]))). -/
def C_1 : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.dsep ⟨[], [0]⟩ [0] [1] [])) (.and (.dsep ⟨[], [0]⟩ [0] [2, 3] []) (.dsep ⟨[0], []⟩ [0] [1] [2, 3])))

/-- Its removals: (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)); (({T} ⊥ {C} | {A, B} in G) ∨ ({Y} ⊥ {C} | {T, A, B} in G)). -/
def D_1 : Fin 2 → Crit 5 := ![(.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3])), (.or (.dsep ⟨[], []⟩ [0] [4] [2, 3]) (.dsep ⟨[], []⟩ [1] [4] [0, 2, 3]))]

/-- After removals, the criterion or one of the steps holds. -/
def H : GraphCond 4 := GraphCond.Pruned
  (GraphCond.or C.sets
    (GraphCond.viaWhole W_1 ![[0], [1], [2], []] (C_1.pruned D_1))) D
/-!
## Necessity for Shape 46

It suffices to prove the two base cases used at the end of the proof.

* In the graph with incoming treatment edges cut, changing the treatment
  prior gives the Shape 17 identity with summed set A. Its root case
  proves separation of T and Y given A.
* In the graph with outgoing treatment edges cut, the paired experiments
  below give either the same separation or independence of T from A
  and B separately. In the latter case, if T can affect B in the original
  graph, a second experiment again gives separation of T and Y given A.

The two conditional separations combine in the original graph. Then the
formula reduces to the observational conditional, so validity rules out
confounding. In the remaining case we use the whole-set step to Shape 17.

The lemmas through `combine` are adapted from SetShape17/Necessary.
-/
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
  refine ⟨N,u,main,?_⟩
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
  obtain ⟨N,u,hs,hu⟩ := shift M ho r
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

variable {A U : Finset (Fin n)}
set_option maxHeartbeats 1600000

/-! ## The identity tested on finite models

`sl M t u S` is the joint mass of T = u and the assignment on S.
`ds M t u S` is the mass on S when T is set to u. Multiplying through
by the observational treatment mass gives `Works`. Relabeling the state
spaces permits the use of pairs of bits as values.
-/
structure Apart (t y : Fin n) (A B : Finset (Fin n)) : Prop where
  ty : t ≠ y
  ta : t ∉ A
  tb : t ∉ B
  ya : y ∉ A
  yb : y ∉ B
  ab : Disjoint A B

theorem Apart.tu (h : Apart t y A B) : t ∉ A ∪ B := by simp [h.ta,h.tb]
theorem Apart.yu (h : Apart t y A B) : y ∉ A ∪ B := by simp [h.ya,h.yb]

section
variable {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
abbrev World (n : ℕ) (V : Type) := Fin n → V
abbrev LawM (G : Graph (Fin n)) (V : Type) [Fintype V] := Model G (fun _ => V)
def sl (M : LawM G V) (t : Fin n) (u : V) (S : Finset (Fin n)) (z : World n V) :=
  marg M.joint (insert t S) (Function.update z t u)
def ds (M : LawM G V) (t : Fin n) (u : V) (S : Finset (Fin n)) (z : World n V) :=
  marg (M.doJoint {t} (fun _ => u)) S z

theorem slpos (M : LawM G V) (t : Fin n) (u : V) (S : Finset (Fin n)) (z : World n V) :
    0 < sl M t u S z :=
  marg_pos (fun w => (prod_pos (fun i _ => M.pos i w (w i))).le) _ (prod_pos (fun i _ => M.pos i _ _))

theorem dspos (M : LawM G V) (u : V) (ht : t ∉ U) (z : World n V) :
    0 < ds M t u U z := by
  have e : M.doJoint {t} (fun _ => u) = M.doJoint {t} (Function.update z t u) :=
    M.doJoint_congr _ (by simp)
  rw [ds,e,marg_congr _ U (z' := Function.update z t u)
    (fun i hi => (Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _).symm)]
  exact M.marg_doJoint_pos _ _ _

theorem slsum (M : LawM G V) (ht : t ∉ U) (z : World n V) :
    ∑ u, sl M t u U z = marg M.joint U z := sum_marg_insert M.joint ht z

theorem slEq (M : LawM G V) (u : V) (z : World n V) (v : V) :
    sl M t u U (Function.update z t v) = sl M t u U z := by simp [sl]

theorem mEq (P : World n V → ℝ) (ht : t ∉ U) (z : World n V) (v : V) :
    marg P U (Function.update z t v) = marg P U z :=
  marg_congr _ _ fun _ hi => Function.update_of_ne (ne_of_mem_of_not_mem hi ht) _ _

def mixY (M : LawM G V) (t y : Fin n) (A B : Finset (Fin n)) (z : World n V) :=
  ∑ u, sl M t u B z / marg M.joint B z * (sl M t u (insert y A) z / sl M t u A z)

def Works (G : Graph (Fin n)) (t y : Fin n) (A B : Finset (Fin n)) :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (M : LawM G V) (x : World n V) (v : V),
    ∑ z ∈ off (A ∪ B) x, sl M t v (A ∪ B) z * mixY M t y A B z =
       sl M t v ∅ x * ds M t v {y} x

theorem Works.sub {J : Graph (Fin n)} (hw : Works G t y A B) (hs : J.Sub G) :
    Works J t y A B := fun V _ _ M => hw V (M.lift hs)

theorem reindex (hi : k ∉ U) (x : World n V) (v : V) (f : World n V → ℝ) :
    ∑ z ∈ off U (Function.update x k v), f z =
      ∑ z ∈ off U x, f (Function.update z k v) := by
  symm
  apply sum_nbij' (fun z => Function.update z k v) (fun z => Function.update z k (x k))
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
    intro i hi
    by_cases e : i = k
    · simp [e]
    simp [e,hz i hi]
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
    intro i hi
    by_cases e : i = k
    · simp [e]
    simp [e,hz i hi]
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz
    rw [Function.update_idem,← hz k hi,Function.update_eq_self]
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz
    have e := hz k hi
    rw [Function.update_self] at e
    rw [Function.update_idem,← e,Function.update_eq_self]
  · exact fun _ _ => rfl

def calcF (M : LawM G V) (t y : Fin n) (A B : Finset (Fin n)) (x : World n V) :=
  ∑ z ∈ off (A ∪ B) x, cond M.joint (A ∪ B) {t} z *
    ∑ u, cond M.joint {t} B (Function.update z t u) *
      cond M.joint {y} (insert t A) (Function.update z t u)

theorem evalF (hr : Binding R t y) (M : LawM G V) (x : World n V) :
    (F.bindSets R).eval M.joint x = calcF M t y (R 2) (R 3) x := by
  simp only [F,Formula.bindSets,biUnion_insert,singleton_biUnion,hr.treatment,
    hr.outcome,singleton_union,SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob]
  unfold calcF
  refine sum_congr rfl fun z _ => ?_
  rw [condChain M (R 3) (R 2),union_comm (R 3) {t},singleton_union, mul_assoc, mul_left_comm (cond _ (R 2) _ _)]
  have eq (f : World n V → ℝ) :
      ∑ w ∈ off {t} z, f w = ∑ u, f (Function.update z t u) := by
    rw [← insert_empty_eq,sum_off_insert (notMem_empty t),off_empty,sum_singleton]
  exact congrArg _ (congrArg _ (eq (fun w => cond M.joint {t} (R 3) w * cond M.joint {y} (insert t (R 2)) w)))

theorem calcEq (ha : Apart t y A B) (M : LawM G V) (x : World n V) (v : V) :
    calcF M t y A B (Function.update x t v) = M.effect t y (Function.update x t v) ↔
    ∑ z ∈ off (A ∪ B) x, sl M t v (A ∪ B) z * mixY M t y A B z =
       sl M t v ∅ x * ds M t v {y} x := by
  have e : M.effect t y (Function.update x t v) = ds M t v {y} x := by
    rw [Model.effect,ds,M.doJoint_congr {t} (x0' := fun _ => v) (by simp), mEq _ (by simp [ha.ty])]
  rw [e,calcF,reindex ha.tu,← mul_right_inj' (slpos M t v ∅ x).ne',mul_sum]
  apply iff_of_eq
  congr 1
  apply sum_congr rfl
  intro z hz
  have h : marg M.joint {t} (Function.update z t v) = sl M t v ∅ x :=
    marg_congr _ _ (by simp)
  rw [← mul_assoc, cond,union_comm _ {t},singleton_union,h,mul_div_cancel₀ _ (slpos _ _ _ _ _).ne']
  simp only [mixY,sl,cond,singleton_union,insert_comm y t,Function.update_idem,mEq _ ha.tb]

def isoW (e : V ≃ W) : World n V ≃ World n W where
  toFun x i := e (x i)
  invFun x i := e.symm (x i)
  left_inv x := by funext; simp
  right_inv x := by funext; simp

def isoM (M : LawM G V) (e : V ≃ W) : LawM G W where
  cpt i z u := M.cpt i ((isoW e).symm z) (e.symm u)
  local_ i z w h := by
    funext a
    rw [M.local_ i ((isoW e).symm z) ((isoW e).symm w)
      (fun j hj => congrArg e.symm (h j hj))]
  pos _ _ _ := M.pos _ _ _
  norm i z := (e.symm.sum_comp (M.cpt i ((isoW e).symm z))).trans (M.norm _ _)

theorem beginWorks (hr : Binding R t y) (ha : Apart t y (R 2) (R 3))
    (hv : SetFormula.ValidAll G (F.bindSets R) t y) : Works G t y (R 2) (R 3) := by
  intro V _ _ M x v
  let e := Fintype.equivFin V
  let E : World n V ≃ _ := isoW e
  let N := isoM M e
  have eq (z w : World n V) (i) : E z i = E w i ↔ z i = w i := e.injective.eq_iff
  have ct (z : World n V) (i) : N.cpt i (E z) (E z i) = M.cpt i z (z i) := by
    change M.cpt i (E.symm (E z)) (e.symm (e (z i))) = _
    simp
  have mg (P : World n V → ℝ) (Q : World n (Fin (Fintype.card V)) → ℝ) (h : ∀ z, Q (E z) = P z)
      (S : Finset (Fin n)) (w) : marg P S w = marg Q S (E w) := by
    rw [marg,marg,sum_filter,sum_filter,← E.sum_comp]
    exact sum_congr rfl fun z _ => by simp only [eq,h]; split_ifs <;> rfl
  have pc (S W : Finset (Fin n)) (w) : cond M.joint S W w = cond N.joint S W (E w) := by
    have hm := mg M.joint N.joint (fun z => prod_congr rfl fun i _ => ct z i)
    rw [cond,cond,hm,hm]
  let w := Function.update x t v
  have ef : M.effect t y w = N.effect t y (E w) := by
    apply mg
    intro z
    simp only [Model.doJoint,eq,ct]; split_ifs <;> rfl
  apply (calcEq ha M x v).mp
  rw [← evalF hr,ef,← hv (fun _ => Fintype.card V) N]
  change (F.bindSets R).eval M.joint w = _
  simp only [F,Formula.bindSets,SetFormula.eval_sum,SetFormula.eval_mul,SetFormula.eval_prob,sum_filter]
  rw [← E.sum_comp]
  refine sum_congr rfl fun z _ => ?_
  simp only [eq,pc]
  rw [← E.sum_comp]
  simp only [eq]

end

section
variable {V : Type} [Fintype V] [DecidableEq V]
theorem fixedMarg (P : World n V → ℝ) (hk : k ∉ B) (z : World n V) (u : V) :
    marg P (insert k B) (Function.update z k u) =
    marg (fun a => P (Function.update a k u)) (insert k B) z := by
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

def part (M : LawM G V) (t : Fin n) (u : V) (w : World n V) :=
  ∏ i ∈ univ.erase t, M.cpt i (Function.update w t u) (w i)
def whole (M : LawM G V) (t : Fin n) (u : V) (w : World n V) :=
  M.cpt t (Function.update w t u) u * part M t u w

theorem slPart (M : LawM G V) (ht : t ∉ U) (u : V) (z) :
    sl M t u U z = marg (whole M t u) (insert t U) z := by
  rw [sl,fixedMarg M.joint ht]
  apply congrArg (fun p => marg p (insert t U) z)
  funext a
  rw [Model.joint,← mul_prod_erase _ _ (mem_univ t),Function.update_self]
  unfold whole part
  congr 1
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]

theorem dsPart (M : LawM G V) (ht : t ∉ U) (u : V) (z) :
    ds M t u U z = marg (part M t u) (insert t U) z := by
  have e : ds M t u U z =
      marg (M.doJoint {t} (fun _ => u)) (insert t U) (Function.update z t u) := by
    rw [ds,marg,marg,sum_filter,sum_filter]
    apply sum_congr rfl
    intro w _
    have h : (∀ i ∈ insert t U, w i = Function.update z t u i) ↔
        w t = u ∧ ∀ i ∈ U, w i = z i := by
      simp only [forall_mem_insert,Function.update_self]
      exact and_congr_right fun _ => forall₂_congr fun i hi => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ht)]
    simp only [h,Model.doJoint,mem_singleton,forall_eq]
    split_ifs <;> simp_all
  rw [e,fixedMarg _ ht]
  apply congrArg (fun p => marg p (insert t U) z)
  funext w
  simp only [Model.doJoint,mem_singleton,forall_eq,Function.update_self,ite_true,← erase_eq]
  exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]

theorem mlin (S : Finset (Fin n)) (x : World n V) (f g h : World n V → ℝ) (a b c : ℝ) :
    marg (fun w => a*f w + b*g w + c*h w) S x =
      a*marg f S x + b*marg g S x + c*marg h S x := by
  simp only [marg,sum_add_distrib,mul_sum]

end

abbrev Bit := Fin 2
abbrev Two := Bit × Bit
def zz (x w : X n) : World n Two := fun i => (x i,w i)
def both (n : ℕ) : X n × X n ≃ World n Two where
  toFun z := zz z.1 z.2
  invFun z := (fun i => (z i).1,fun i => (z i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem mprod (S : Finset (Fin n)) (x w : X n) (f g : X n → ℝ) :
    marg (fun z : World n Two => f (fun i => (z i).1) * g (fun i => (z i).2)) S (zz x w) =
      marg f S x * marg g S w := by
  simp only [marg,sum_filter]
  rw [← (both n).sum_comp,Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [show ∀ z r : X n, both n (z,r) = zz z r from fun _ _ => rfl,zz,Prod.mk.injEq,forall_and]
  split_ifs <;> simp_all

theorem offPair (S : Finset (Fin n)) (x w : X n) (f : World n Two → ℝ) :
    ∑ z ∈ off S (zz x w), f z =
    ∑ z ∈ off S x, ∑ r ∈ off S w, f (zz z r) := by
  simp only [off,sum_filter]
  rw [← (both n).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  simp only [show ∀ z r : X n, both n (z,r) = zz z r from fun _ _ => rfl,zz,Prod.mk.injEq,forall_and]
  split
  · refine sum_congr rfl fun r _ => ?_
    split_ifs <;> tauto
  · refine sum_eq_zero fun r _ => ?_
    split_ifs <;> tauto

-- The first treatment coordinate drives both responses. The treatment
-- table is a mixture of two selections and a coin independent of the parents.
structure Coeff where
  a : ℝ
  b : ℝ
  c : Bit → ℝ
  an : 0 ≤ a
  bn : 0 ≤ b
  cn : ∀ i, 0 ≤ c i
  tot : a + b + c 0 + c 1 = 1
  strict : 0 < a

def firstW (w : World n Two) : X n := fun i => (w i).1
def lastW (w : World n Two) : X n := fun i => (w i).2
def secondW (t : Fin n) (w : World n Two) : X n :=
  Function.update (lastW w) t (w t).1

def paired (M N : Net G) (t : Fin n) (d : Coeff) : LawM G Two where
  cpt i z u :=
    if i = t then
      (d.a * M.cpt i (firstW z) u.1 + d.b * N.cpt i (lastW z) u.1 + d.c u.1) / 2
    else M.cpt i (firstW z) u.1 * N.cpt i (secondW t z) u.2
  local_ i z w h := by
    funext u
    have e : M.cpt i (firstW z) = M.cpt i (firstW w) :=
      M.local_ i _ _ (fun j hj => by simp [firstW,h j hj])
    rw [e]
    split
    · rw [N.local_ i (lastW z) (lastW w) (fun j hj => by simp [lastW,h j hj])]
    · rw [N.local_ i (secondW t z) (secondW t w) (fun j hj => by
        by_cases hjt : j = t
        · subst j; simp [secondW,h t hj]
        simp [secondW,hjt,lastW,h j hj])]
  pos i z u := by
    split
    · exact half_pos (add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg
        (mul_pos d.strict (M.pos _ _ _)) (mul_nonneg d.bn (N.pos _ _ _).le)) (d.cn _))
    · exact mul_pos (M.pos _ _ _) (N.pos _ _ _)
  norm i z := by
    rw [Fintype.sum_prod_type]
    by_cases e : i = t
    · have mc := M.norm i (firstW z)
      have nc := N.norm i (lastW z)
      rw [Fin.sum_univ_two] at mc nc
      simp only [e,ite_true,Fin.sum_univ_two]
      subst i
      linarith only [d.tot,congrArg (fun x => d.a*x) mc,congrArg (fun x => d.b*x) nc]
    · simp only [e,ite_false,← mul_sum,N.norm,mul_one,M.norm]

theorem partPair (M N : Net G) (d : Coeff) (u j : Bit) (z : World n Two) :
    part (paired M N t d) t (u,j) z =
      part M t u (firstW z) * part N t u (lastW z) := by
  have f : firstW (Function.update z t (u,j)) = Function.update (firstW z) t u := by
    funext i; by_cases h : i = t <;> simp [firstW,h]
  have g : secondW t (Function.update z t (u,j)) = Function.update (lastW z) t u := by
    funext i; by_cases h : i = t <;> simp [lastW,secondW,h]
  rw [part,part,part,← prod_mul_distrib]
  apply prod_congr rfl
  intro i hi
  simp only [paired,ne_of_mem_erase hi,ite_false,f,g]
  rfl

theorem dsPair (M N : Net G) (d : Coeff) (u j : Bit) (ht : t ∉ U) (x w : X n) :
    ds (paired M N t d) t (u,j) U (zz x w) = ds M t u U x * ds N t u U w := by
  rw [dsPart _ ht,dsPart _ ht,dsPart _ ht,← mprod]
  exact congrArg (fun f => marg f _ _) (funext (partPair M N d u j))

def psl (M N : Net G) (d : Coeff) (t : Fin n) (u : Bit) (S : Finset (Fin n)) (x w : X n) :=
  d.a * (sl M t u S x * ds N t u S w) + d.b * (ds M t u S x * sl N t u S w) +
    d.c u * (ds M t u S x * ds N t u S w)

theorem slPair (hg : Acyclic G) (M N : Net G) (d : Coeff) (u j : Bit) (ht : t ∉ U) (x w : X n) :
    sl (paired M N t d) t (u,j) U (zz x w) = psl M N d t u U x w / 2 := by
  have hnt : t ∉ G t := by obtain ⟨r,hr⟩ := hg; exact fun h => (hr t t h).false
  have e (z : World n Two) : whole (paired M N t d) t (u,j) z =
      d.a/2 * (whole M t u (firstW z) * part N t u (lastW z)) +
      d.b/2 * (part M t u (firstW z) * whole N t u (lastW z)) +
      d.c u/2 * (part M t u (firstW z) * part N t u (lastW z)) := by
    have f : firstW (Function.update z t (u,j)) = Function.update (firstW z) t u := by
      funext i; by_cases h : i = t <;> simp [firstW,h]
    have g : N.cpt t (lastW (Function.update z t (u,j))) = N.cpt t (Function.update (lastW z) t u) := by
      apply N.local_
      intro i hi
      simp [lastW,Function.update_of_ne (ne_of_mem_of_not_mem hi hnt)]
    unfold whole
    rw [partPair]
    simp only [paired,ite_true,f,g]
    ring
  rw [slPart _ ht,funext e,mlin]
  unfold psl
  rw [slPart M ht,slPart N ht,dsPart M ht,dsPart N ht,← mprod,← mprod,← mprod]
  unfold firstW lastW
  ring

theorem dEmpty (hg : Acyclic G) (M : Net G) (t : Fin n) (u : Bit) (x) :
    ds M t u ∅ x = 1 := by rw [ds,marg_empty,M.sum_doJoint hg]

theorem sMove (M : Net G) (u v : Bit) (x : X n) (ty : t ≠ y) (hy : y ∉ U) :
    sl M t u U (Function.update x y v) = sl M t u U x := by
  rw [sl,Function.update_comm ty.symm,mEq _ (by simp [ty.symm,hy])]
  rfl

theorem pMove (M N : Net G) (d : Coeff) (u v : Bit) (x w : X n) (ty : t ≠ y) (hy : y ∉ U) :
    psl M N d t u U x (Function.update w y v) = psl M N d t u U x w := by
  simp only [psl,sMove N _ _ _ ty hy,ds,mEq _ hy]

theorem pAdd (M N : Net G) (d : Coeff) (u : Bit) (x w : X n) (ty : t ≠ y) (hy : y ∉ U) :
    ∑ v : Bit, psl M N d t u (insert y U) x (Function.update w y v) =
      d.a * (sl M t u (insert y U) x * ds N t u U w) +
      d.b * (ds M t u (insert y U) x * sl N t u U w) +
      d.c u * (ds M t u (insert y U) x * ds N t u U w) := by
  have e : ∑ v : Bit, sl N t u (insert y U) (Function.update w y v) = sl N t u U w := by
    simp only [sl,Function.update_comm ty.symm,insert_comm t y]
    exact sum_marg_insert N.joint (show y ∉ insert t U by simp [ty.symm,hy]) (Function.update w t u)
  simp only [psl,sum_add_distrib,← mul_sum,e,ds,sum_marg_insert (N.doJoint {t} (fun _ => u)) hy w]

def psum (M N : Net G) (d : Coeff) (t : Fin n) (S : Finset (Fin n)) (x w : X n) :=
  ∑ u, psl M N d t u S x w
def py (M N : Net G) (d : Coeff) (t y : Fin n) (S : Finset (Fin n)) (u : Bit) (x w : X n) :=
  d.a * (sl M t u (insert y S) x * ds N t u S w) +
  d.b * (ds M t u (insert y S) x * sl N t u S w) +
  d.c u * (ds M t u (insert y S) x * ds N t u S w)

theorem pMix (hg : Acyclic G) (ha : Apart t y A B) (M N : Net G) (d : Coeff) (z r : X n) :
    mixY (paired M N t d) t y A B (zz z r) =
    ∑ u, psl M N d t u B z r / psum M N d t B z r *
      (psl M N d t u (insert y A) z r / psl M N d t u A z r) := by
  have e : marg (paired M N t d).joint B (zz z r) = psum M N d t B z r := by
    rw [← slsum _ ha.tb,Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => ?_
    rw [Fin.sum_univ_two,slPair hg _ _ _ _ _ ha.tb,slPair hg _ _ _ _ _ ha.tb]
    ring
  rw [mixY,e,Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => ?_
  have h : t ∉ insert y A := by simp [ha.ty,ha.ta]
  simp only [Fin.sum_univ_two,slPair hg _ _ _ _ _ ha.ta,slPair hg _ _ _ _ _ ha.tb,
    slPair hg _ _ _ _ _ h,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  ring

-- Apply validity to the paired model, then sum over the second outcome.
-- The first coordinate of the treatment is v. Its other coordinate is
-- a fair coin and cancels out of the identity.
theorem trial (hg : Acyclic G) (ha : Apart t y A B) (hw : Works G t y A B)
    (M N : Net G) (d : Coeff) (x w : X n) (v : Bit) :
    ∑ z ∈ off (A ∪ B) x, ∑ r ∈ off (A ∪ B) w,
      psl M N d t v (A ∪ B) z r *
        ∑ u, psl M N d t u B z r / psum M N d t B z r *
          (py M N d t y A u z r / psl M N d t u A z r) =
    psl M N d t v ∅ x w * ds M t v {y} x := by
  let U := A ∪ B
  have h (k : Bit) := hw Two (paired M N t d) (zz x (Function.update w y k)) (v,0)
  have e (k : Bit) :
      ∑ z ∈ off U x, ∑ r ∈ off U w, psl M N d t v U z r *
        ∑ u, psl M N d t u B z r / psum M N d t B z r *
          (psl M N d t u (insert y A) z (Function.update r y k) / psl M N d t u A z r) =
      psl M N d t v ∅ x w * (ds M t v {y} x * ds N t v {y} (Function.update w y k)) := by
    have q := h k
    rw [offPair,slPair hg _ _ _ _ _ (notMem_empty _),dsPair _ _ _ _ _ (by simp [ha.ty])] at q
    simp only [reindex ha.yu,slPair hg _ _ _ _ _ ha.tu,pMix hg ha,pMove _ _ _ _ _ _ _ ha.ty ha.yu,
      pMove _ _ _ _ _ _ _ ha.ty ha.yb,pMove _ _ _ _ _ _ _ ha.ty ha.ya,
      pMove _ _ _ _ _ _ _ ha.ty (notMem_empty _),psum,
      show ∀ a b : ℝ, a / 2 * b = a * b / 2 from fun _ _ => by ring,← sum_div] at q
    apply (div_left_inj₀ (by norm_num : (2:ℝ) ≠ 0)).mp
    exact q
  have a := congrArg (fun f : Bit → ℝ => ∑ k, f k) (funext e)
  have b : ∑ k : Bit, ds N t v {y} (Function.update w y k) = 1 := by
    rw [← dEmpty hg N t v w]
    exact sum_marg_insert (N.doJoint {t} (fun _ => v)) (notMem_empty y) w
  rw [sum_comm] at a
  simp only [← mul_sum,b,mul_one] at a
  refine Eq.trans ?_ a
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm (s := (univ : Finset Bit))]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_sum,sum_comm (s := (univ : Finset Bit))]
  congr 1
  exact sum_congr rfl fun u _ => by rw [← mul_sum,← sum_div,pAdd _ _ _ _ _ _ ha.ty ha.ya]; rfl

section
variable {ι : Type} {S : Finset ι}

theorem pid : Poly (fun s : ℝ => s) := by simpa [blend] using linear 0 1

def denR (p s : ℝ) := (p+s)*(4-p-s)
def face (v : Bit) (p s : ℝ) := if v = 0 then p+s else 4-p-s

theorem pf (v : Bit) (p : ℝ) : Poly (face v p) := by
  unfold face
  by_cases h : v = 0
  · simpa [h] using (const p).add pid
  · simpa [h] using (const (4-p)).sub pid

-- Group the equal denominators before evaluating at their zeros.
theorem residues (p : ι → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 2)
    (r : ι → ℝ → ℝ) (hr : ∀ i, Poly (r i)) (c : ℝ → ℝ) (hc : Poly c)
    (he : ∀ s, 0 ≤ s → s ≤ 1 → ∑ i ∈ S, r i s / denR (p i) s = c s)
    (L : ι → ℝ) (hl : ∀ i ∈ S, ∀ j ∈ S, p i = p j → L i = L j) :
    ∑ i ∈ S, L i * r i (-(p i)) = 0 := by
  classical
  let T := S.image p
  let D (a : ℝ) := denR a
  let N (a s : ℝ) := ∑ i ∈ S with p i = a, r i s
  have hT : ∀ i ∈ S, p i ∈ T := fun i hi => mem_image_of_mem p hi
  have b (a) (ha : a ∈ T) : 0 < a ∧ a < 2 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hp i
  have e (s) (hs : 0 ≤ s) (hu : s ≤ 1) : ∑ a ∈ T, N a s / D a s = c s := by
    rw [← he s hs hu,← sum_fiberwise_of_maps_to hT (fun i => r i s / denR (p i) s)]
    refine sum_congr rfl fun a _ => ?_
    unfold N; rw [sum_div]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [← sum_fiberwise_of_maps_to hT]
  refine sum_eq_zero fun a ha => ?_
  have z : N a (-a) = 0 := by
    refine isolateRatio ha D N c (-a) hc (fun j => ((const j).add pid).mul
      ((const (4-j)).sub pid)) (fun j => sumP _ r (fun i _ => hr i)) e ?_ ?_ ?_
    · intro s hs hu j hj
      unfold D denR
      exact mul_ne_zero (by linarith [b j hj]) (by linarith [b j hj])
    · simp [D,denR]
    · intro j hj
      unfold D denR
      exact mul_ne_zero (by intro h; apply ne_of_mem_erase hj; linarith)
        (by linarith [b j (mem_of_mem_erase hj),b a ha])
  obtain ⟨i,hi,ri⟩ := mem_image.mp ha
  rw [← mul_zero (L i),← z]; unfold N; rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hj,pj⟩ := mem_filter.mp hj
  rw [hl j hj i hi (pj.trans ri.symm),pj]

theorem poles (p f q m c w : ι → ℝ) (hp : ∀ i, 0 < p i ∧ p i < 2)
    (e : Bit → ℝ → ℝ) (he : ∀ v, Poly (e v))
    (h : ∀ v s, 0 ≤ s → s ≤ 1 →
      ∑ i ∈ S, w i * face v (f i) s *
        (m i + c i * (q i-p i) / denR (p i) s) = e v s)
    (L : ι → ℝ) (hl : ∀ i ∈ S, ∀ j ∈ S, p i = p j → L i = L j) :
    (∑ i ∈ S, L i * w i * c i * (q i-p i) = 0) ∧
    (∑ i ∈ S, L i * w i * c i * (q i-p i) * (f i-p i) = 0) := by
  have z (v : Bit) :
      ∑ i ∈ S, L i * (w i * face v (f i) (-(p i)) * (c i * (q i-p i))) = 0 := by
    refine residues p hp (fun i s => w i * face v (f i) s * (c i * (q i-p i)))
      (fun i => ((const _).mul (pf _ _)).mul (const _))
      _ ((he v).sub (sumP S (fun i s => w i * face v (f i) s * m i)
      (fun i _ => ((const _).mul (pf _ _)).mul (const _)))) ?_ L hl
    intro s hs hu
    rw [← h v s hs hu,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have a := z 0
  have b := z 1
  simp only [face,ite_true,show (1:Bit) ≠ 0 by decide,ite_false] at a b
  constructor
  · apply mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0)
    rw [mul_zero,← add_zero (0:ℝ),← congrArg₂ (· + ·) a b,← sum_add_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  · rw [← a]
    exact sum_congr rfl fun i _ => by ring

-- Ignore finitely many mixing coefficients at which different pairs
-- of conditional probabilities happen to give the same mixture.
theorem vary (S : Finset ι) (p r : ι → ℝ) (L : ι → ℝ)
    (hl : ∀ i j, p i = p j → r i = r j → L i = L j)
    (f : ℝ → ℝ) (hf : Poly f)
    (h : ∀ b : ℝ, 0 ≤ b → b ≤ 1 →
      (∀ i ∈ S, ∀ j ∈ S, p i + b*r i = p j + b*r j → L i = L j) → f b = 0) :
    ∀ b, f b = 0 := by
  classical
  let T := (S ×ˢ S).image (fun ij => (p ij.2 - p ij.1) / (r ij.1 - r ij.2))
  apply hf.zero (infiniteLine.sdiff T.finite_toSet)
  intro b hb
  apply h b hb.1.1 hb.1.2
  intro i hi j hj e
  by_cases a : r i = r j
  · rw [a] at e
    exact hl i j (add_right_cancel e) a
  exfalso
  apply hb.2
  exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,
    (div_eq_iff (sub_ne_zero.mpr a)).mpr (by linarith)⟩

-- Take the quadratic coefficient of the weighted identity and subtract
-- the linear coefficient of the first identity with the extra weight r.
-- This leaves the first model's outcome term times a function of the
-- second model's treatment probabilities alone.
theorem varyingPoles (S : Finset ι) (p f q r g l c w : ι → ℝ)
    (h : ∀ b : ℝ, 0 ≤ b → b ≤ 1 → ∀ L : ι → ℝ,
      (∀ i ∈ S, ∀ j ∈ S, p i+b*r i = p j+b*r j → L i = L j) →
      (∑ i ∈ S, L i * w i * c i * (q i + b*l i - (p i + b*r i)) = 0) ∧
      (∑ i ∈ S, L i * w i * c i * (q i + b*l i - (p i + b*r i)) *
        (f i + b*g i - (p i + b*r i)) = 0))
    (L : ι → ℝ) (hl : ∀ i j, p i = p j → L i = L j) :
    ∑ i ∈ S, L i * w i * c i * ((l i-r i)*(g i-r i) - (l i-r i)*r i) = 0 := by
  let d (a b x y : ℝ) (s : ℝ) := a + s*b - (x+s*y)
  have pd (a b x y) : Poly (d a b x y) :=
    ((const a).add (pid.mul (const b))).sub ((const x).add (pid.mul (const y)))
  have h1 := vary S p r (fun i => L i * r i) (by intro i j e u; rw [hl i j e,u])
    _ (sumP S (fun i b => L i * r i * w i * c i * d (q i) (l i) (p i) (r i) b)
      (fun i _ => (const _).mul (pd _ _ _ _))) (fun b hb he hh => (h b hb he _ hh).1)
  have h2 := vary S p r L (fun i j e _ => hl i j e)
    _ (sumP S (fun i b => L i * w i * c i * d (q i) (l i) (p i) (r i) b *
          d (f i) (g i) (p i) (r i) b)
      (fun i _ => ((const _).mul (pd _ _ _ _)).mul (pd _ _ _ _))) (fun b hb he hh => (h b hb he _ hh).2)
  apply mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0)
  rw [mul_zero,show (0:ℝ) = (0 + 0 - 2*0) - (0 - 0) by ring]
  have a := h2 1
  have b := h2 (-1)
  have e := h2 0
  have u := h1 1
  have v := h1 (-1)
  have hh := congrArg₂ (fun x y : ℝ => x - y) (congrArg₂ (fun x y : ℝ => x - 2*y) (congrArg₂ (· + ·) a b) e) (congrArg₂ (· - ·) u v)
  refine Eq.trans ?_ hh
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold d; ring
end

/-! ## Trials with treatment as a sink

For a binary model, `rate` is P(T = 0 | S). The quantity `covar` is
the covariance of the two event indicators given A. The choice below
makes the paired treatment probability given A equal to
(p₁ + b p₂ + s) / 4, with p₁ and p₂ the rates in the two models.
-/
def rate (M : Net G) (t : Fin n) (S : Finset (Fin n)) (x : X n) :=
  sl M t 0 S x / marg M.joint S x
def avg (M : Net G) (y : Fin n) (A : Finset (Fin n)) (x : X n) :=
  marg M.joint (insert y A) x / marg M.joint A x
def covar (M : Net G) (t y : Fin n) (A : Finset (Fin n)) (x : X n) :=
  sl M t 0 (insert y A) x / marg M.joint A x - rate M t A x * avg M y A x

theorem slAdd (M : Net G) (ht : t ∉ U) (x : X n) :
    sl M t 0 U x + sl M t 1 U x = marg M.joint U x := by
  rw [← Fin.sum_univ_two (fun v => sl M t v U x)]
  exact slsum M ht x

theorem rateB (M : Net G) (ht : t ∉ U) (x : X n) :
    0 < rate M t U x ∧ rate M t U x < 1 := by
  unfold rate
  exact ⟨div_pos (slpos _ _ _ _ _) (pos _ _ _), (div_lt_one (pos _ _ _)).mpr
    (by rw [← slAdd M ht]; exact lt_add_of_pos_right _ (slpos _ _ _ _ _))⟩

theorem sl0 (M : Net G) (x : X n) :
    sl M t 0 U x = marg M.joint U x * rate M t U x :=
  (mul_div_cancel₀ _ (massPos M _ _)).symm

theorem sl1 (M : Net G) (ht : t ∉ U) (x : X n) :
    sl M t 1 U x = marg M.joint U x * (1-rate M t U x) := by
  rw [mul_sub,mul_one,← sl0,eq_sub_iff_add_eq',slAdd M ht]

theorem sinkDS (M : Net G) (ho : ∀ i, t ∉ G i) (u : Bit) (ht : t ∉ U) (x : X n) :
    ds M t u U x = marg M.joint U x := by
  rw [← slAdd M ht,dsPart M ht,slPart M ht,slPart M ht]
  simp only [marg,← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have e (v : Bit) (i) : M.cpt i (Function.update z t v) = M.cpt i z :=
    M.local_ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj (ho i)) _ _
  have a := M.norm t z
  rw [Fin.sum_univ_two] at a
  simp only [whole,part,e,← add_mul,a,one_mul]

theorem dsSum (hg : Acyclic G) (M : Net G) (t : Fin n) (u : Bit) (x : X n) :
    ∑ z ∈ off U x, ds M t u U z = 1 := by
  rw [← dEmpty hg M t u x]
  simpa only [union_empty,ds] using sumMargSet (M.doJoint {t} (fun _ => u))
    (show Disjoint U ∅ by simp) x

def choice (b s : ℝ) (hb : 0 ≤ b) (ub : b ≤ 1) (hs : 0 ≤ s) (us : s ≤ 1) : Coeff where
  a := 1/4
  b := b/4
  c i := if i = 0 then s/4 else (3-b-s)/4
  an := by norm_num
  bn := by linarith
  cn i := by split <;> linarith
  tot := by norm_num; ring
  strict := by norm_num

theorem bits (u : Bit) : u = 0 ∨ u = 1 := (show ∀ i : Bit, i = 0 ∨ i = 1 by decide) u

def mixR (M N : Net G) (t : Fin n) (S : Finset (Fin n)) (b : ℝ) (x w : X n) :=
  rate M t S x + b * rate N t S w

theorem mixB (M N : Net G) (ht : t ∉ U) {b : ℝ} (hb : 0 ≤ b) (ub : b ≤ 1) (x w : X n) :
    0 < mixR M N t U b x w ∧ mixR M N t U b x w < 2 := by
  unfold mixR
  obtain ⟨h,h'⟩ := rateB M ht x
  obtain ⟨k,k'⟩ := rateB N ht w
  constructor
  · exact add_pos_of_pos_of_nonneg h (mul_nonneg hb k.le)
  · linarith [mul_le_mul_of_nonneg_right ub k.le]

section
variable (M N : Net G) (ho : ∀ i, t ∉ G i) {b s : ℝ}
    (hb : 0 ≤ b) (ub : b ≤ 1) (hs : 0 ≤ s) (us : s ≤ 1)
include ho in
theorem pForm (ht : t ∉ U) (x w : X n) (u : Bit) :
    psl M N (choice b s hb ub hs us) t u U x w =
      (marg M.joint U x * marg N.joint U w) * face u (mixR M N t U b x w) s / 4 := by
  unfold psl
  rw [sinkDS N ho u ht,sinkDS M ho u ht]
  rcases bits u with rfl|rfl
  · rw [sl0 M,sl0 N]; simp only [face,mixR,choice,ite_true]; ring
  · rw [sl1 M ht,sl1 N ht]
    simp only [face,mixR,choice,show (1:Bit) ≠ 0 by decide,ite_false]; ring

include ho in
theorem yForm (ty : t ≠ y) (ht : t ∉ A) (x w : X n) (u : Bit) :
    py M N (choice b s hb ub hs us) t y A u x w =
      (marg M.joint A x * marg N.joint A w) *
        (face u (mixR M N t A b x w) s * avg M y A x +
         (if u = 0 then covar M t y A x else -covar M t y A x)) / 4 := by
  have au : t ∉ insert y A := by simp [ty,ht]
  have h : marg M.joint (insert y A) x = marg M.joint A x * avg M y A x :=
    (mul_div_cancel₀ _ (massPos M _ _)).symm
  have e : sl M t 0 (insert y A) x =
      marg M.joint A x * (covar M t y A x + rate M t A x * avg M y A x) := by
    rw [covar,sub_add_cancel,mul_div_cancel₀ _ (massPos M _ _)]
  unfold py
  rw [sinkDS N ho u ht,sinkDS M ho u au,h]
  rcases bits u with rfl|rfl
  · rw [e,sl0 N]; simp only [face,mixR,choice,ite_true]; ring
  · have d := slAdd M au x
    rw [e,h] at d
    rw [eq_sub_of_add_eq' d,sl1 N ht]
    simp only [face,mixR,choice,show (1:Bit) ≠ 0 by decide,ite_false]; ring

theorem mixAlg (a b p q m c s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p ∧ p < 2) (hs : 0 ≤ s) (us : s ≤ 1) :
    (∑ u : Bit, (b * face u q s / 4) / (∑ i : Bit, b * face i q s / 4) *
      ((a * (face u p s * m + (if u = 0 then c else -c)) / 4) / (a * face u p s / 4))) =
    m + c * (q-p) / denR p s := by
  have h : ∑ i : Bit, b * face i q s / 4 = b := by
    rw [Fin.sum_univ_two]; norm_num [face]; ring
  have hp₁ : 0 < p+s := by linarith
  have hp₂ : 0 < 4-p-s := by linarith
  rw [h,Fin.sum_univ_two]
  simp only [face,denR,show (1:Bit) ≠ 0 by decide,ite_false,ite_true]
  field_simp
  ring

include ho in
theorem yMix (ha : Apart t y A B) (x w : X n) :
    (∑ u, psl M N (choice b s hb ub hs us) t u B x w /
      psum M N (choice b s hb ub hs us) t B x w *
      (py M N (choice b s hb ub hs us) t y A u x w /
        psl M N (choice b s hb ub hs us) t u A x w)) =
    avg M y A x + covar M t y A x * (mixR M N t B b x w - mixR M N t A b x w) /
      denR (mixR M N t A b x w) s := by
  simp only [psum,pForm M N ho hb ub hs us ha.ta,pForm M N ho hb ub hs us ha.tb,
    yForm M N ho hb ub hs us ha.ty ha.ta]
  exact mixAlg _ _ _ _ _ _ _ (mul_pos (pos _ _ _) (pos _ _ _)) (mul_pos (pos _ _ _) (pos _ _ _))
    (mixB M N ha.ta hb ub x w) hs us

end

-- Write p, q, f for the rates given A, B, and their union. Projecting
-- f onto A and onto B turns this expectation into E[(q - p)²].
-- The unprojected expression is the one obtained from varyingPoles.
def SquareTest (M : Net G) (t : Fin n) (A B : Finset (Fin n)) (x : X n) :=
  ∑ z ∈ off (A ∪ B) x, marg M.joint (A ∪ B) z *
    ((rate M t B z - rate M t A z)*(rate M t (A ∪ B) z - rate M t A z) -
      (rate M t B z - rate M t A z)*rate M t A z)

theorem jointTest (hg : Acyclic G) (ha : Apart t y A B) (ho : ∀ i, t ∉ G i)
    (hw : Works G t y A B) (M N : Net G) (x w : X n) (H : ℝ → ℝ) :
    (∑ z ∈ off (A ∪ B) x, H (rate M t A z) * marg M.joint (A ∪ B) z * covar M t y A z) *
    SquareTest N t A B w = 0 := by
  let U := A ∪ B
  let S := off U x ×ˢ off U w
  let P (Z : Finset (Fin n)) (i : X n × X n) := rate M t Z i.1
  let Q (Z : Finset (Fin n)) (i : X n × X n) := rate N t Z i.2
  let W (i : X n × X n) := marg M.joint U i.1 * marg N.joint U i.2
  let C' (i : X n × X n) := covar M t y A i.1
  let L (i : X n × X n) := H (P A i)
  let m (i : X n × X n) := avg M y A i.1
  refine Eq.trans ?_ (varyingPoles S (P A) (P U) (P B) (Q A) (Q U) (Q B) C' W ?_ L
    (fun i j h => congrArg H h))
  · unfold SquareTest
    rw [sum_product,sum_mul]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun r _ => by dsimp only [L,P,Q,W,C',U]; ring
  intro b hb ub J hJ
  let E (v : Bit) (s : ℝ) := face v (mixR M N t ∅ b x w) s * ds M t v {y} x
  refine poles (fun i => P A i + b * Q A i) (fun i => P U i + b * Q U i)
    (fun i => P B i + b * Q B i) m C' W (fun i => mixB M N ha.ta hb ub _ _)
    E (fun v => (pf _ _).mul (const _)) ?_ J hJ
  intro v s hs us
  have e := trial hg ha hw M N (choice b s hb ub hs us) x w v
  simp only [yMix M N ho hb ub hs us ha,pForm M N ho hb ub hs us ha.tu,
    pForm M N ho hb ub hs us (notMem_empty _),total hg,one_mul,
    show ∀ a b : ℝ, a / 4 * b = a * b / 4 from fun _ _ => by ring,← sum_div] at e
  rw [sum_product]
  apply (div_left_inj₀ (by norm_num : (4:ℝ) ≠ 0)).mp
  exact e

theorem slProject (M : Net G) (u : Bit) (hd : Disjoint A B) (tb : t ∉ B) (x : X n) :
    ∑ z ∈ off B x, sl M t u (A ∪ B) z = sl M t u A x := by
  have h : Disjoint B (insert t A) := disjoint_insert_right.mpr ⟨tb,hd.symm⟩
  have e := sumMargSet M.joint h (Function.update x t u)
  rw [reindex tb,union_insert,union_comm B A] at e
  exact e

theorem project (M : Net G) (hd : Disjoint A B) (x : X n)
    (f : X n → ℝ) (hf : ∀ z r, (∀ i ∉ B, r i = z i) → f r = f z) :
    ∑ z ∈ off (A ∪ B) x, marg M.joint (A ∪ B) z * f z =
    ∑ z ∈ off A x, marg M.joint A z * f z := by
  rw [splitSum hd]
  refine sum_congr rfl fun z _ => ?_
  have e := sumMargSet M.joint hd.symm z
  rw [union_comm B A] at e
  rw [← e,sum_mul]
  exact sum_congr rfl fun r hr => by rw [hf z r (memOff.mp hr)]

theorem rateCong (M : Net G) (x z : X n) (h : ∀ i ∈ A, z i = x i) :
    rate M t A z = rate M t A x := by
  have e : sl M t 0 A z = sl M t 0 A x := by
    apply marg_congr
    intro i hi
    by_cases b : i = t
    · simp [b]
    simp [b,h i ((mem_insert.mp hi).resolve_left b)]
  rw [rate,rate,e,marg_congr _ A h]

theorem projMoment (M : Net G) (hd : Disjoint A B) (tb : t ∉ B) (x : X n) :
    ∑ z ∈ off (A ∪ B) x, marg M.joint (A ∪ B) z * rate M t (A ∪ B) z * rate M t A z =
    ∑ z ∈ off (A ∪ B) x, marg M.joint (A ∪ B) z * (rate M t A z)^2 := by
  have e (z r : X n) (h : ∀ i ∉ B, r i = z i) : rate M t A r = rate M t A z :=
    rateCong M z r fun i hi => h _ (disjoint_left.mp hd hi)
  rw [project M hd x (fun z => (rate M t A z)^2) (by intro z r hr; rw [e z r hr]),
    splitSum hd]
  simp only [← sl0,pow_two,← mul_assoc]
  refine sum_congr rfl fun z _ => ?_
  rw [← slProject M 0 hd tb,sum_mul]
  exact sum_congr rfl fun r hr => by rw [e z r (memOff.mp hr)]

theorem equalityTest (ha : Apart t y A B) (M : Net G) (x : X n)
    (he : SquareTest M t A B x = 0) : rate M t A x = rate M t B x := by
  let U := A ∪ B
  have a := sub_eq_zero.mpr (projMoment M ha.ab ha.tb x)
  have b := sub_eq_zero.mpr (projMoment M ha.ab.symm ha.ta x)
  rw [union_comm B A] at b
  have h : ∑ z ∈ off U x, marg M.joint U z * (rate M t A z - rate M t B z)^2 = 0 := by
    refine Eq.trans ?_ (show _ + _ - _ = (0:ℝ) from
      (congrArg₂ (· - ·) (congrArg₂ (· + ·) he a) b).trans (by norm_num))
    unfold SquareTest
    simp only [← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold U; ring
  have d := (sum_eq_zero_iff_of_nonneg (fun z _ =>
    mul_nonneg (pos M U z).le (sq_nonneg (rate M t A z - rate M t B z)))).mp h x (by simp [off])
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp d).resolve_left (massPos M U x)))

theorem rateConst (ha : Apart t y A B) (M : Net G)
    (he : ∀ x, SquareTest M t A B x = 0) (x : X n) :
    rate M t A x = rate M t ∅ x ∧ rate M t B x = rate M t ∅ x := by
  have d z := equalityTest ha M z (he z)
  have a (z : X n) : rate M t A z = rate M t A x := by
    let r := fun i => if i ∈ A then z i else x i
    rw [← rateCong (t := t) M z r (A := A) (fun i hi => ite_eq_left hi),d,d x]
    exact rateCong M x r fun i hi => ite_eq_right (disjoint_right.mp ha.ab hi)
  have e := slProject M 0 (disjoint_empty_left A) ha.ta x
  have b := sumMargSet M.joint (disjoint_empty_right A) x
  rw [empty_union] at e
  rw [union_empty] at b
  simp only [sl0,a,← sum_mul,b] at e
  exact ⟨mul_left_cancel₀ (massPos M ∅ x) e,(d x).symm.trans (mul_left_cancel₀ (massPos M ∅ x) e)⟩

def Balance (G : Graph (Fin n)) (t y : Fin n) (A : Finset (Fin n)) :=
  ∀ (M : Net G) (x : X n) (L : ℝ → ℝ),
    ∑ z ∈ off A x, L (rate M t A z) *
      (sl M t 0 (insert y A) z - rate M t A z * marg M.joint (insert y A) z) = 0

theorem slCong (M : Net G) (u : Bit) {x z : X n} (h : ∀ i ∈ A, z i = x i) :
    sl M t u A z = sl M t u A x := by
  apply marg_congr
  intro i hi
  by_cases b : i = t
  · simp [b]
  simp [b,h i ((mem_insert.mp hi).resolve_left b)]

theorem balanced (hg : Acyclic G) (ha : Apart t y A B) (ho : ∀ i, t ∉ G i)
    (hw : Works G t y A B) (N : Net G) (w : X n) (hn : SquareTest N t A B w ≠ 0) :
    Balance G t y A := by
  intro M x L
  have h := (mul_eq_zero.mp (jointTest hg ha ho hw M N x w L)).resolve_right hn
  let f (z : X n) := L (rate M t A z) * covar M t y A z
  have e : ∑ z ∈ off (A ∪ B) x, marg M.joint (A ∪ B) z * f z = 0 := by
    refine Eq.trans ?_ h
    exact sum_congr rfl fun z _ => by unfold f; ring
  have l (z r : X n) (g : ∀ i ∉ B, r i = z i) : f r = f z := by
    have eq (i) (hi : i ∈ A) := g i (disjoint_left.mp ha.ab hi)
    have eq' (i) (hi : i ∈ insert y A) : r i = z i :=
      g i (disjoint_left.mp (disjoint_insert_left.mpr ⟨ha.yb,ha.ab⟩) hi)
    unfold f covar avg
    rw [rateCong M z r eq,slCong M 0 eq',marg_congr _ A eq,marg_congr _ _ eq']
  rw [project M ha.ab x f l] at e
  refine Eq.trans ?_ e
  refine sum_congr rfl fun z _ => ?_
  unfold f covar avg
  have p := massPos M A z
  field_simp

theorem rateCond (M : Net G) (t : Fin n) (S : Finset (Fin n)) (x : X n) (hx : x t = 0) :
    rate M t S x = cond M.joint {t} S x := by
  have e : Function.update x t 0 = x := by rw [← hx,Function.update_eq_self]
  simp [rate,sl,cond,e]

theorem balanceDrop (hg : Acyclic G) (ht : t ∉ A) (hk : k ∉ A) (kt : k ≠ t) (ky : k ≠ y)
    (hd : DSep G {t} {k} A) (hb : Balance G t y (insert k A)) : Balance G t y A := by
  intro M x L
  have h := hb M x L
  have a (z : X n) : rate M t (insert k A) z = rate M t A z := by
    have e := markov hg M hd (Function.update z t 0)
    rw [singleton_union,← rateCond _ _ _ _ (Function.update_self _ _ _),
      ← rateCond _ _ _ _ (Function.update_self _ _ _)] at e
    simpa only [rate,slEq,mEq _ ht,mEq _ (by simp [kt.symm,ht] : t ∉ insert k A)] using e
  have b (z : X n) (v : Bit) : rate M t (insert k A) (Function.update z k v) = rate M t A z :=
    (a _).trans (rateCong M z _ fun i hi => Function.update_of_ne (ne_of_mem_of_not_mem hi hk) _ _)
  rw [sum_off_insert hk] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun z _ => ?_
  have hy : k ∉ insert y A := by simp [hk,ky]
  have e : ∑ v : Bit, sl M t 0 (insert k (insert y A)) (Function.update z k v) =
      sl M t 0 (insert y A) z := by
    simp only [sl,Function.update_comm kt,insert_comm t k]
    exact sum_marg_insert M.joint (show k ∉ insert t (insert y A) by simp [kt,hy]) _
  simp only [b,insert_comm y k,← mul_sum,sum_sub_distrib,e,sum_marg_insert M.joint hy z]

-- Remove variables that do not change the rate. On the remaining
-- set, binary completeness supplies a model with a distinct rate at the
-- zero assignment. Selecting that rate alone isolates its covariance.
theorem balanceSep (hg : Acyclic G) (ht : t ∉ A) (hy : y ∉ A) (hb : Balance G t y A) :
    DSep G {t} {y} A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases h : ∃ k ∈ A, DSep G {t} {k} (A.erase k)
    · obtain ⟨k,hk,e⟩ := h
      have ht' : t ∉ A.erase k := fun h => ht (mem_of_mem_erase h)
      have hy' : y ∉ A.erase k := fun h => hy (mem_of_mem_erase h)
      have b := balanceDrop hg ht' (notMem_erase k A) (ne_of_mem_of_not_mem hk ht)
        (ne_of_mem_of_not_mem hk hy) e (y := y) (by rwa [insert_erase hk])
      simpa only [insert_erase hk] using addCond hg (ih _ (erase_ssubset hk) ht' hy' b) (.inl e)
    by_contra hn
    obtain ⟨M,hc,hd⟩ := separate hg ht (fun i hi he => h ⟨i,hi,he⟩) hn
    let x := nil (Fin n)
    have p := hb M x (fun s => if rate M t A x = s then 1 else 0)
    rw [sum_eq_single_of_mem x (by simp [off]),ite_eq_left rfl,one_mul] at p
    · have he : Function.update x t 0 = x := Function.update_eq_self _ _
      simp only [rate,sl,he] at p
      rw [sub_eq_zero,div_mul_eq_mul_div] at p
      apply hc
      rw [cross,sub_eq_zero]
      exact (eq_div_iff (massPos M _ _)).mp p
    · intro z hz ne
      have d : rate M t A x ≠ rate M t A z := by
        rw [rateCond _ _ _ _ (show x t = 0 from rfl),rateCond M t A z (memOff.mp hz t ht)]
        exact hd _ (mem_erase.mpr ⟨ne,hz⟩)
      rw [ite_eq_right d,zero_mul]

theorem rateSep (hg : Acyclic G) (ht : t ∉ A)
    (h : ∀ (M : Net G) x, rate M t A x = rate M t ∅ x) : DSep G {t} A ∅ := by
  apply constantCond hg ht
  intro M x
  have s (S : Finset (Fin n)) (hs : t ∉ S) :
      cond M.joint {t} S x = if x t = 0 then rate M t S x else 1-rate M t S x := by
    rcases bits (x t) with e|e
    · rw [ite_eq_left e,rateCond _ _ _ _ e]
    · have a : sl M t 1 S x = marg M.joint (insert t S) x := by
        unfold sl; rw [← e,Function.update_eq_self]
      rw [cond,singleton_union,← a,sl1 M hs,mul_div_cancel_left₀ _ (massPos M _ _),e,ite_eq_right (by decide)]
  rw [s A ht,s ∅ (notMem_empty _),h M x]

theorem squeeze (M : Net G) (hd : Disjoint A B) (tb : t ∉ B) (x : X n) (v : Bit)
    (f : X n → ℝ) (hf : ∀ z r, (∀ i ∉ B, r i = z i) → f r = f z) :
    ∑ z ∈ off (A ∪ B) x, sl M t v (A ∪ B) z * f z =
    ∑ z ∈ off A x, sl M t v A z * f z := by
  rw [splitSum hd]
  refine sum_congr rfl fun z _ => ?_
  rw [← slProject M v hd tb,sum_mul]
  exact sum_congr rfl fun r hr => by rw [hf z r (memOff.mp hr)]

theorem squeezeD (M : Net G) (hd : Disjoint A B) (x : X n) (v : Bit)
    (f : X n → ℝ) (hf : ∀ z r, (∀ i ∉ A, r i = z i) → f r = f z) :
    ∑ z ∈ off (A ∪ B) x, ds M t v (A ∪ B) z * f z =
    ∑ z ∈ off B x, ds M t v B z * f z := by
  rw [union_comm A B,splitSum hd.symm]
  refine sum_congr rfl fun z _ => ?_
  have e : ∑ r ∈ off A z, ds M t v (B ∪ A) r = ds M t v B z := by
    rw [union_comm]
    exact sumMargSet _ hd z
  rw [← e,sum_mul]
  exact sum_congr rfl fun r hr => by rw [hf z r (memOff.mp hr)]

def massT (M : Net G) (t : Fin n) (v : Bit) := sl M t v ∅ (nil _)
theorem slEmpty (M : Net G) (t : Fin n) (v : Bit) (x : X n) :
    sl M t v ∅ x = massT M t v := slCong M v (by simp)
theorem massTpos (M : Net G) (t : Fin n) (v : Bit) : 0 < massT M t v := slpos _ _ _ _ _
theorem massTotal (hg : Acyclic G) (M : Net G) (t : Fin n) :
    massT M t 0 + massT M t 1 = 1 := (slAdd M (notMem_empty t) (nil _)).trans (total hg M _)

def Flat (M : Net G) (t : Fin n) (Z : Finset (Fin n)) :=
  ∀ v z, sl M t v Z z = massT M t v * marg M.joint Z z

theorem isFlat (hg : Acyclic G) (M : Net G) (ht : t ∉ Z)
    (h : ∀ z, rate M t Z z = rate M t ∅ z) : Flat M t Z := by
  intro v z
  have e : rate M t Z z = massT M t 0 := by rw [h,rate,total hg,div_one,slEmpty]
  rcases bits v with rfl|rfl
  · rw [sl0,e,mul_comm]
  · rw [sl1 M ht,e,mul_comm,sub_eq_of_eq_add' (massTotal hg M t).symm]

def outY (M : Net G) (t y : Fin n) (A : Finset (Fin n)) (u : Bit) (z : X n) :=
  sl M t u (insert y A) z / sl M t u A z

theorem outEq (M : Net G) (v : Bit) (ha : Apart t y A B) (z r : X n)
    (h : ∀ i ∉ B, r i = z i) : outY M t y A v r = outY M t y A v z := by
  have a := disjoint_insert_left.mpr ⟨ha.yb,ha.ab⟩
  unfold outY
  rw [slCong M v (fun i hi => h i (disjoint_left.mp a hi)),
    slCong M v (fun i hi => h i (disjoint_left.mp ha.ab hi))]

theorem integrateY (M : Net G) (ha : Apart t y A B) (f : Flat M t A) (u v : Bit) (x : X n) :
    ∑ z ∈ off (A ∪ B) x, sl M t v (A ∪ B) z * outY M t y A u z =
      massT M t v * outY M t y ∅ u x := by
  rw [squeeze M ha.ab ha.tb x v _ (outEq M u ha)]
  have h := slProject M u (disjoint_singleton_left.mpr ha.ya) ha.ta x
  rw [singleton_union] at h
  simp only [outY,insert_empty_eq,slEmpty,← h,sum_div,mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [f,f]
  have a := massTpos M t u
  have b := pos M A z
  field_simp

/-! ## A directed path from T to B

When both rates are constant, let only the first model select treatment.
The second model transmits the treatment to B. Subtracting the trials at
the two treatment values gives a positive weighted sum of squared
differences in the second model times the outcome contrast in the first.
-/
def pureFirst : Coeff := ⟨1,0,fun _ => 0,by norm_num,le_rfl,fun _ => le_rfl,by norm_num,by norm_num⟩

def post (M N : Net G) (t : Fin n) (B : Finset (Fin n)) (u : Bit) (r : X n) :=
  massT M t u * ds N t u B r / (∑ j, massT M t j * ds N t j B r)

theorem postEq (M N : Net G) (t : Fin n) (u : Bit) (hd : Disjoint A B)
    (z r : X n) (h : ∀ i ∉ A, r i = z i) : post M N t B u r = post M N t B u z := by
  have e (j : Bit) : ds N t j B r = ds N t j B z :=
    marg_congr _ _ fun i hi => h i (disjoint_right.mp hd hi)
  simp only [post,e]

theorem monitor (hg : Acyclic G) (ha : Apart t y A B) (hw : Works G t y A B)
    (M N : Net G) (fa : Flat M t A) (fb : Flat M t B) (x w : X n) (v : Bit) :
    ∑ r ∈ off B w, ds N t v B r * (∑ u, post M N t B u r * outY M t y ∅ u x) =
    ds M t v {y} x := by
  have e := trial hg ha hw M N pureFirst x w v
  have eq (u : Bit) (z r : X n) :
      psl M N pureFirst t u B z r / psum M N pureFirst t B z r *
      (py M N pureFirst t y A u z r / psl M N pureFirst t u A z r) =
      post M N t B u r * outY M t y A u z := by
    have h : (∑ i, (massT M t i * marg M.joint B z) * ds N t i B r) =
        (∑ i, massT M t i * ds N t i B r) * marg M.joint B z := by
      rw [sum_mul]
      exact sum_congr rfl fun i _ => by ring
    simp only [pureFirst,psum,psl,py,one_mul,zero_mul,add_zero,fb _ _,h,post,outY]
    rw [mul_right_comm (massT M t u),mul_div_mul_right _ _ (massPos M B z),
      mul_div_mul_right _ _ (dspos N u ha.ta r).ne']
  simp only [eq] at e
  rw [sum_comm] at e
  have ep (U) (z r) : psl M N pureFirst t v U z r = sl M t v U z * ds N t v U r := by
    simp [pureFirst,psl]
  rw [ep,dEmpty hg,slEmpty,mul_one] at e
  apply mul_left_cancel₀ (massTpos M t v).ne'
  rw [← e,← squeezeD N ha.ab w v (fun r => ∑ u, post M N t B u r * outY M t y ∅ u x)
    (by intro z r h; simp only [postEq M N t _ ha.ab z r h]),mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [mul_sum,ep]
  rw [sum_comm (s := off (A ∪ B) x)]
  refine sum_congr rfl fun u _ => ?_
  have h := integrateY M ha fa u v x
  rw [mul_left_comm (ds N t v (A ∪ B) r),mul_left_comm (massT M t v),
    mul_left_comm (massT M t v),← h]
  simp only [mul_sum]
  exact sum_congr rfl fun z _ => by ring

theorem rootSl (M : Net G) (rt : G t = ∅) (u : Bit) (ht : t ∉ U) (x : X n) :
    sl M t u U x = M.cpt t (nil _) u * ds M t u U x := by
  rw [slPart _ ht,dsPart _ ht]
  simp only [whole,marg,mul_sum]
  exact sum_congr rfl fun w _ => by rw [M.local_ t _ (nil _) (by simp [rt])]

theorem hasSignal (hg : Acyclic G) (tb : t ∉ B) (p : t ∈ ancestors G B) :
    ∃ (N : Net G) (w : X n), ds N t 0 B w ≠ ds N t 1 B w := by
  let K := bar G {t}
  have hs : K.Sub G := barSub _ _
  have ht : K t = ∅ := by simp [K,bar]
  by_contra! no
  have h : DSep K {t} B ∅ := by
    apply rateSep (acyclic_subgraph hg hs) tb
    intro M x
    have d : ds M t 0 B x = ds M t 1 B x := no (M.lift hs) x
    have a := M.norm t (nil _)
    rw [Fin.sum_univ_two] at a
    have b := slAdd M tb x
    rw [rootSl M ht 0 tb,rootSl M ht 1 tb,← d,← add_mul,a,one_mul] at b
    rw [rate,rate,rootSl M ht 0 tb,b,mul_div_cancel_right₀ _ (massPos M _ _),
      rootSl M ht 0 (notMem_empty t),total (acyclic_subgraph hg hs),dEmpty (acyclic_subgraph hg hs),
      mul_one,div_one]
  obtain ⟨j,hj,pj⟩ := anc_iff_reaches.mp p
  have e : DSep K {t} {j} ∅ := by
    apply complete (acyclic_subgraph hg hs)
    intro i hi l hl M
    obtain rfl := mem_singleton.mp hi
    have hl' := mem_singleton.mp hl
    subst l
    have m := markov (acyclic_subgraph hg hs) M h
    have b := sumMargSet M.joint (show Disjoint (B.erase j) ({j} : Finset _) by simp) (nil _)
    have c := sumMargSet M.joint (show Disjoint (B.erase j) (insert i {j}) by simp [tb]) (nil _)
    have ev : B.erase j ∪ {j} = B := by rw [union_comm,singleton_union,insert_erase hj]
    rw [union_insert,ev] at c
    rw [ev] at b
    rw [cross,insert_empty_eq,insert_empty_eq,sub_eq_zero]
    unfold mass
    rw [total (acyclic_subgraph hg hs),mul_one,← c,← b,mul_sum]
    refine sum_congr rfl fun z hz => ?_
    have q := m z
    rw [margT (acyclic_subgraph hg hs),union_empty,cond,singleton_union,div_eq_iff (massPos M _ _)] at q
    rw [q]
    congr 1
    exact marg_congr _ _ fun l hl => memOff.mp hz l (by rw [mem_singleton.mp hl]; simp [tb])
  exact not_sep_of_common_source K K (fun _ => Subset.rfl) t j ∅ (notMem_empty _) (notMem_empty _)
    (fun _ _ _ => notMem_empty _) t .refl (bar_reaches_from hg pj) e

theorem centerPost (a b p q r s : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hq : 0 < q) (e : a+b = 1) :
    (a*p / (a*p+b*q) * r + b*q / (a*p+b*q) * s) - (a*r+b*s) =
      ((p-q)/(a*p+b*q)*a*b)*(r-s) := by
  have h := add_pos (mul_pos ha hp) (mul_pos hb hq)
  field_simp
  linarith only [congrArg (fun x => (a*p*r + b*q*s) * x) e]

theorem signalFlat (hg : Acyclic G) (ha : Apart t y A B) (hw : Works G t y A B)
    (M N : Net G) (fa : Flat M t A) (fb : Flat M t B) (x w : X n)
    (hn : ds N t 0 B w ≠ ds N t 1 B w)
    (he : ds M t 0 {y} x = ds M t 1 {y} x) :
    outY M t y ∅ 0 x = outY M t y ∅ 1 x := by
  let p (r : X n) := ds N t 0 B r
  let q (r : X n) := ds N t 1 B r
  let a := massT M t 0
  let b := massT M t 1
  let Y := fun u => outY M t y ∅ u x
  let f (r : X n) := ∑ u, post M N t B u r * Y u
  let S := off B w
  have d : ∑ r ∈ S, (p r - q r)*(f r - (a*Y 0+b*Y 1)) = 0 := by
    simp only [sub_mul,mul_sub,sum_sub_distrib,← sum_mul,p,q,S,f,Y,
      monitor hg ha hw M N fa fb,dsSum hg,he,sub_self]
  have ap : 0 < a := massTpos _ _ _
  have bp : 0 < b := massTpos _ _ _
  have pp r : 0 < p r := dspos _ _ ha.tb _
  have qp r : 0 < q r := dspos _ _ ha.tb _
  have posi : 0 < ∑ r ∈ S, (p r-q r)^2/(a*p r+b*q r)*a*b := by
    apply sum_pos'
    · intro r _
      exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg _)
        (add_pos (mul_pos ap (pp r)) (mul_pos bp (qp r))).le) ap.le) bp.le
    · refine ⟨w,by simp [S,off],?_⟩
      exact mul_pos (mul_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
        (add_pos (mul_pos ap (pp w)) (mul_pos bp (qp w)))) ap) bp
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ posi.ne'
  rw [mul_zero,sum_mul,← d]
  refine sum_congr rfl fun r _ => ?_
  have g : f r - (a*Y 0+b*Y 1) = ((p r-q r)/(a*p r+b*q r)*a*b)*(Y 0-Y 1) := by
    simp only [f,post,Fin.sum_univ_two]
    exact centerPost _ _ _ _ _ _ ap bp (pp r) (qp r) (massTotal hg M t)
  rw [g]
  change _ * (Y 0 - Y 1) = _
  ring

theorem equalBalance (hg : Acyclic G) (ha : Apart t y A B) (M : Net G) (fa : Flat M t A)
    (e : ∀ x, outY M t y ∅ 0 x = outY M t y ∅ 1 x)
    (x : X n) (L : ℝ → ℝ) :
    ∑ z ∈ off A x, L (rate M t A z) *
      (sl M t 0 (insert y A) z - rate M t A z * marg M.joint (insert y A) z) = 0 := by
  have a (z : X n) : rate M t A z = massT M t 0 := by
    rw [rate,fa 0 z,mul_div_cancel_right₀ _ (massPos M _ _)]
  have b := slProject M 0 (disjoint_singleton_left.mpr ha.ya) ha.ta x
  rw [singleton_union] at b
  have c := sumMargSet M.joint (disjoint_singleton_right.mpr ha.ya) x
  rw [union_comm,singleton_union] at c
  simp only [a,← mul_sum,sum_sub_distrib,b,c]
  have h := e x
  simp only [outY,insert_empty_eq,slEmpty] at h
  rw [div_eq_div_iff (massTpos _ _ _).ne' (massTpos _ _ _).ne'] at h
  have t₁ := massTotal hg M t
  rw [← slAdd M (show t ∉ ({y}:Finset _) by simp [ha.ty])]
  have r : sl M t 0 {y} x = massT M t 0 * (sl M t 0 {y} x + sl M t 1 {y} x) := by
    linarith only [h,congrArg (fun r => r * sl M t 0 {y} x) t₁]
  rw [sub_eq_zero.mpr r,mul_zero]

-- Clearing a finite set of denominators permits evaluating the equality
-- at either extreme of the treatment prior.
theorem extendRatios {ι : Type} (S : Finset ι) (p q : ι → ℝ → ℝ) (c : ℝ)
    (hp : ∀ i, Poly (p i)) (hq : ∀ i, Poly (q i))
    (hn : ∀ s, 0 ≤ s → s ≤ 1 → ∀ i, q i s ≠ 0)
    (he : ∀ s, 0 ≤ s → s ≤ 1 → ∑ i ∈ S, p i s / q i s = c)
    (u : ℝ) (hu : ∀ i, q i u ≠ 0) : ∑ i ∈ S, p i u / q i u = c := by
  classical
  let f (i : ι) (s : ℝ) := p i s * ∏ j ∈ S.erase i, q j s
  let g (s : ℝ) := (∑ i ∈ S, f i s) - c * ∏ i ∈ S, q i s
  have pg : Poly g := (sumP S f (fun i _ => (hp i).mul (prodP _ q (fun j _ => hq j)))).sub
    ((const c).mul (prodP S q (fun j _ => hq j)))
  have eq (s : ℝ) (h : ∀ i, q i s ≠ 0) :
      g s = 0 ↔ ∑ i ∈ S, p i s / q i s = c := by
    have e : (∑ i ∈ S, f i s) = (∑ i ∈ S, p i s / q i s) * ∏ i ∈ S, q i s := by
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_prod_erase S (fun j => q j s) hi,← mul_assoc,div_mul_cancel₀ _ (h i)]
    unfold g
    rw [sub_eq_zero,e,mul_left_inj' (prod_ne_zero_iff.mpr fun i _ => h i)]
  exact (eq _ hu).mp (pg.zero infiniteLine (fun s h => (eq _ (hn s h.1 h.2)).mpr (he _ h.1 h.2)) u)

def prior (s : ℝ) (v : Bit) := if v = 0 then (s+1)/3 else (2-s)/3

theorem priorP (v : Bit) : Poly (fun s => prior s v) := by
  rcases bits v with rfl | rfl
  · simpa [prior,div_eq_mul_inv] using (pid.add (const 1)).mul (const (3:ℝ)⁻¹)
  · simpa [prior,div_eq_mul_inv] using ((const 2).sub pid).mul (const (3:ℝ)⁻¹)

theorem priorPos (v : Bit) {s : ℝ} (hs : 0 ≤ s) (us : s ≤ 1) : 0 < prior s v := by
  unfold prior; split <;> linarith

theorem rootChange (rt : G t = ∅) (M : Net G) {s : ℝ} (hs : 0 ≤ s) (us : s ≤ 1) :
    ∃ N : Net G, ∀ Z, t ∉ Z → ∀ (u : Bit) (x : X n),
      sl N t u Z x = prior s u * ds M t u Z x ∧ ds N t u Z x = ds M t u Z x := by
  let N := toss M t (fun _ => (s+1)/3) (fun _ _ _ => rfl) (fun _ => by constructor <;> linarith)
  refine ⟨N,fun Z h u x => ?_⟩
  have a : N.cpt t (nil _) u = prior s u := by
    simp only [N,toss,prior,ite_true]
    split <;> ring
  have e : ds N t u Z x = ds M t u Z x := by
    rw [dsPart _ h,dsPart _ h]
    have q : part N t u = part M t u := by
      funext w
      exact prod_congr rfl fun i hi => by simp [N,toss,ne_of_mem_erase hi]
    rw [q]
  rw [rootSl N rt u h,a,e]
  exact ⟨rfl,rfl⟩

theorem outRoot (rt : G t = ∅) (ha : Apart t y A B) (M : Net G) (u : Bit) (x : X n) :
    outY M t y A u x = ds M t u (insert y A) x / ds M t u A x := by
  rw [outY,rootSl M rt u (by simp [ha.ty,ha.ta]),rootSl M rt u ha.ta,
    mul_div_mul_left _ _ (M.pos _ _ _).ne']

-- At a root the two conditional response laws stay fixed while the
-- prior varies. Evaluation at a point mass on u picks the u term of
-- the inner sum, for either choice of the outer treatment v.
theorem rootProbe (hg : Acyclic G) (rt : G t = ∅) (ha : Apart t y A B) (hw : Works G t y A B)
    (M : Net G) (v u : Bit) (x : X n) :
    ∑ z ∈ off (A ∪ B) x, ds M t v (A ∪ B) z * outY M t y A u z = ds M t v {y} x := by
  let U := A ∪ B
  let d (z : X n) (i : Bit) (s : ℝ) := prior s i * ds M t i B z
  let q (z : X n) (s : ℝ) := ∑ i, d z i s
  let p (z : X n) (s : ℝ) :=
    ds M t v U z * ∑ i, d z i s * outY M t y A i z
  have pd (z i) : Poly (d z i) := (priorP i).mul (const _)
  have pq z : Poly (q z) := sumP _ _ fun i _ => pd z i
  have pp z : Poly (p z) := (const _).mul (sumP _ (fun i s => d z i s * outY M t y A i z)
    (fun i _ => (pd z i).mul (const _)))
  have nn (s) (hs : 0 ≤ s) (us : s ≤ 1) (z) : q z s ≠ 0 :=
    (sum_pos (fun i _ => mul_pos (priorPos i hs us) (dspos M i ha.tb z)) univ_nonempty).ne'
  have e (s) (hs : 0 ≤ s) (us : s ≤ 1) :
      ∑ z ∈ off U x, p z s / q z s = ds M t v {y} x := by
    obtain ⟨N,h⟩ := rootChange rt M hs us
    have a := hw Bit N x v
    rw [(h ∅ (notMem_empty _) _ _).1,dEmpty hg,mul_one,(h {y} (by simp [ha.ty]) _ _).2] at a
    apply mul_left_cancel₀ (priorPos v hs us).ne'
    rw [← a,mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have b : marg N.joint B z = q z s := by
      rw [← slsum N ha.tb]
      exact sum_congr rfl fun i _ => (h B ha.tb i z).1
    rw [(h U ha.tu v z).1,mixY,b,mul_assoc]
    unfold p
    rw [mul_div_assoc,sum_div]
    congr 2
    refine sum_congr rfl fun i _ => ?_
    rw [(h B ha.tb i z).1, (h _ (show t ∉ insert y A by simp [ha.ty,ha.ta]) i z).1,
      (h A ha.ta i z).1,mul_div_mul_left _ _ (priorPos i hs us).ne',outRoot rt ha M]
    unfold d
    ring
  let l : ℝ := if u = 0 then 2 else -1
  have c (z : X n) (i : Bit) : d z i l = if i = u then ds M t u B z else 0 := by
    rcases bits u with h|h <;> rcases bits i with rfl|rfl <;> norm_num [d,l,prior,h]
  have a (z) : q z l = ds M t u B z := by simp only [q,c,sum_ite_eq',mem_univ,ite_true]
  refine Eq.trans ?_ (extendRatios _ p q _ pp pq nn e l (fun z => (a z).symm ▸ (dspos M u ha.tb z).ne'))
  refine sum_congr rfl fun z _ => ?_
  rw [a]
  simp only [p,c,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  rw [mul_left_comm,mul_div_cancel_left₀ _ (dspos M u ha.tb z).ne']

theorem rootGood (hg : Acyclic G) (rt : G t = ∅) (ha : Apart t y A B) (hw : Works G t y A B) :
    Good G t y A := by
  intro M x
  let v := x t
  have e (u : Bit) : ∑ z ∈ off A x, cond M.joint A {t} z * outY M t y A u z =
      M.effect t y x := by
    have h := rootProbe hg rt ha hw M v u x
    have a := squeeze M ha.ab ha.tb x v _ (outEq M u ha)
    simp only [rootSl M rt v ha.tu,rootSl M rt v ha.ta,mul_assoc,← mul_sum] at a
    have b := mul_left_cancel₀ (M.pos t (nil _) v).ne' a
    rw [b] at h
    have eq (z : X n) (hz : z ∈ off A x) : cond M.joint A {t} z = ds M t v A z := by
      have ev : Function.update z t v = z := by
        unfold v; rw [← memOff.mp hz t ha.ta,Function.update_eq_self]
      have d := rootSl M rt v (notMem_empty t) z
      rw [sl,ev,insert_empty_eq,dEmpty hg,mul_one] at d
      rw [cond,union_comm,singleton_union,d,← show sl M t v A z = marg M.joint (insert t A) z from
        by rw [sl,ev], rootSl M rt v ha.ta,mul_div_cancel_left₀ _ (M.pos _ _ _).ne']
    rw [sum_congr rfl (fun z hz => congrArg (fun r => r * outY M t y A u z) (eq z hz)),h]
    exact congrArg (fun p => marg p {y} x) (M.doJoint_congr _ (by simp [v]))
  have a (u : Bit) (z : X n) : cond M.joint {t} ∅ (Function.update z t u) *
      cond M.joint {y} (insert t A) (Function.update z t u) =
      massT M t u * outY M t y A u z := by
    rw [margT hg,← slEmpty M t u z]
    simp only [cond,outY,sl,singleton_union,insert_empty_eq,insert_comm y t]
  unfold score
  simp only [a,mul_sum,mul_left_comm (cond M.joint A {t} _)]
  rw [sum_comm]
  simp only [← mul_sum,e]
  rw [← sum_mul,Fin.sum_univ_two,massTotal hg,one_mul]

/-! ## Combining the root and sink cases -/
theorem ordinary (hg : Acyclic G) (ha : Apart t y A B) (hw : Works G t y A B)
    (h : DSep G {t} {y} A) : DSep (under G {t}) {t} {y} ∅ := by
  apply noObsBias hg ha.ty.symm
  intro M x
  have m (u : Bit) (z : X n) : outY M t y A u z = cond M.joint {y} A z := by
    have a := markov hg M h.symm (Function.update z t u)
    rw [singleton_union,condEq M.joint (show t ∉ ({y} : Finset _) ∪ A by simp [ha.ty,ha.ta])] at a
    simpa only [outY,sl,cond,singleton_union,insert_comm y t] using a
  have q (z : X n) : mixY M t y A B z = outY M t y A (x t) z := by
    change (∑ u, sl M t u B z / marg M.joint B z * outY M t y A u z) = _
    simp only [m,← sum_mul,← sum_div,slsum M ha.tb,div_self (massPos M _ _),one_mul]
  have e := hw Bit M x (x t)
  simp only [q] at e
  rw [squeeze M ha.ab ha.tb x (x t) _ (outEq M _ ha)] at e
  simp only [outY,mul_div_cancel₀ _ (slpos M _ _ _ _).ne'] at e
  have b := slProject M (x t) (disjoint_singleton_left.mpr ha.ya) ha.ta x
  rw [singleton_union] at b
  rw [b] at e
  have d : ds M t (x t) {y} x = M.effect t y x :=
    congrArg (fun p => marg p {y} x) (M.doJoint_congr _ (by simp))
  simp only [d,sl,Function.update_eq_self,insert_empty_eq] at e
  rw [cond,union_comm,singleton_union,e,mul_div_cancel_left₀ _ (massPos M _ _)]

theorem cutRoot (hg : Acyclic G) (ha : Apart t y A B) (hw : Works G t y A B) :
    DSep (bar G {t}) {t} {y} A := by
  let K := bar G {t}
  have hs : K.Sub G := barSub _ _
  have hk := acyclic_subgraph hg hs
  have r : K t = ∅ := by simp [K,bar]
  have g := rootGood hk r ha (hw.sub hs)
  have su := underSub K A
  have s : Sinks (under K A) A := fun _ hi _ e => (mem_sdiff.mp e).2 hi
  exact restore A Subset.rfl (rootSep (acyclic_subgraph hk su) (by simp [under,bar])
    ha.ty ha.ta ha.ya s (subGood su g))

theorem cutSink (hg : Acyclic G) (ha : Apart t y A B) (hw : Works G t y A B) :
    DSep (under G {t}) {t} {y} A ∨
    (DSep G {t} B ∅ ∧ DSep (under G {t}) {t} A ∅) := by
  let K := under G {t}
  have hs : K.Sub G := underSub _ _
  have hk := acyclic_subgraph hg hs
  have ho : ∀ i, t ∉ K i := by simp [K,under]
  by_cases h : ∃ (N : Net K) (w : X n), SquareTest N t A B w ≠ 0
  · obtain ⟨N,w,hn⟩ := h
    exact Or.inl (balanceSep hk ha.ta ha.ya (balanced hk ha ho (hw.sub hs) N w hn))
  push Not at h
  have a (M : Net K) (z) := (rateConst ha M (h M) z).1
  have b (M : Net K) (z) := (rateConst ha M (h M) z).2
  by_cases p : t ∈ ancestors G B
  · obtain ⟨N,w,hn⟩ := hasSignal hg ha.tb p
    left
    apply balanceSep hk ha.ta ha.ya
    intro M
    have fa := isFlat hk M ha.ta (a M)
    have fb := isFlat hk M ha.tb (b M)
    apply equalBalance hk ha M fa
    intro x
    have eq : ds M t 0 {y} x = ds M t 1 {y} x := by
      rw [sinkDS M ho 0 (by simp [ha.ty]),sinkDS M ho 1 (by simp [ha.ty])]
    exact signalFlat hg ha hw (M.lift hs) N fa fb x w hn eq
  · exact Or.inr ⟨uncutTreatment hg (by simpa using p) (rateSep hk ha.tb b),rateSep hk ha.ta a⟩

theorem necessary : Formula.SetNecessary F H := by
  intro n G hg R t y hr hv
  have ha : Apart t y (R 2) (R 3) := by
    refine ⟨?_,?_,?_,?_,?_,hr.disjoint 2 3 (by decide)⟩
    · simpa [hr.treatment,hr.outcome] using hr.disjoint 0 1 (by decide)
    · simpa [hr.treatment] using hr.disjoint 0 2 (by decide)
    · simpa [hr.treatment] using hr.disjoint 0 3 (by decide)
    · simpa [hr.outcome] using hr.disjoint 1 2 (by decide)
    · simpa [hr.outcome] using hr.disjoint 1 3 (by decide)
  have hw := beginWorks hr ha hv
  have hb := cutRoot hg ha hw
  apply GraphCond.Pruned.base
  rcases cutSink hg ha hw with h | ⟨h,e⟩
  · have d := combine hg ha.ty ha.ta h hb
    left
    change C.HoldsSets G R
    simp [C,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment,hr.outcome,d,ordinary hg ha hw d]
  · right
    constructor
    · simpa [W_1,Crit.HoldsSets,Mut.graphSets,roleUnion,hr.treatment] using h
    · apply Crit.Pruned.base
      simp [C_1,Crit.HoldsSets,Mut.graphSets,regroup,roleUnion,hr.treatment,hr.outcome,e,hb]

end

end IdTheory.Discovered.Shape46

example : IdTheory.Formula.SetNecessary IdTheory.Discovered.Shape46.F IdTheory.Discovered.Shape46.H :=
  IdTheory.Discovered.Shape46.necessary

example : IdTheory.Formula.SetNecessaryMixed IdTheory.Discovered.Shape46.F IdTheory.Discovered.Shape46.H :=
  IdTheory.Formula.SetNecessary.mixed IdTheory.Discovered.Shape46.necessary

#print axioms IdTheory.Discovered.Shape46.necessary
