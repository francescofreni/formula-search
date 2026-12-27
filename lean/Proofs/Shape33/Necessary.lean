import IdTheory
import IdTheory.Formula
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Order.Interval.Set.Infinite

namespace IdTheory.Discovered.Shape33

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, b) P(y | b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {Y} | {T} in G) ∨ ({A} ⊥ {T} | {B} in G))) ∨ (({T} ⊥ {B} | {A} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [1] [0]) (.dsep ⟨[], []⟩ [2] [0] [3]))) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))))

noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
/-!
## Binary models on the given DAG

Encode the two values by signs. The conditional mean at i is the sum
of its parents' signs weighted by row i of w. The strict row bound
ensures positivity even when some edges have weight zero. Write q for
the matrix of pair moments. All arguments keep the node count arbitrary.
-/

abbrev Wt (n : ℕ) := Fin n → Fin n → ℝ
abbrev Vec (n : ℕ) := Fin n → Fin 2
variable {n : ℕ} {G : Graph (Fin n)} {r : Fin n → ℕ} {w : Wt n} {i j k m : Fin n}

def Ranked (G : Graph (Fin n)) (r : Fin n → ℕ) :=
  ∀ i, ∀ j ∈ G i, r j < r i

structure Good (G : Graph (Fin n)) (w : Wt n) : Prop where
  nn : ∀ i j, 0 ≤ w i j
  sm : ∀ i, ∑ j, w i j < 1
  loc : ∀ i j, j ∉ G i → w i j = 0

def bit (x : Fin 2) : ℝ := if x = 0 then 1 else -1
@[simp] lemma bz : bit 0 = 1 := by simp [bit]
@[simp] lemma bo : bit 1 = -1 := by simp [bit]
lemma bits (x : Fin 2) : bit x = 1 ∨ bit x = -1 := by unfold bit; split <;> simp

def lin (w : Wt n) (i : Fin n) (x : Vec n) := ∑ j, w i j * bit (x j)
def tab (w : Wt n) (i : Fin n) (x : Vec n) (v : Fin 2) := (1 + bit v * lin w i x) / 2
def obs (w : Wt n) (x : Vec n) := ∏ i, tab w i x (x i)
def q (w : Wt n) (i j : Fin n) := ∑ x : Vec n, obs w x * (bit (x i) * bit (x j))

lemma lin_loc (h : Good G w) (i : Fin n) (x z : Vec n)
    (he : ∀ j ∈ G i, x j = z j) : lin w i x = lin w i z := by
  apply sum_congr rfl
  intro j _
  by_cases hj : j ∈ G i
  · rw [he j hj]
  · rw [h.loc i j hj, zero_mul, zero_mul]

def mdl (h : Good G w) : Model G (fun _ => Fin 2) where
  cpt := tab w
  local_ i x z e := by funext v; unfold tab; rw [lin_loc h i x z e]
  norm i x := by simp only [Fin.sum_univ_two, tab, bz, bo]; ring
  pos i x v := by
    have hb : -(bit v * lin w i x) ≤ ∑ j, w i j := by
      rw [lin, mul_sum, ← sum_neg_distrib]
      apply sum_le_sum
      intro j _
      have := h.nn i j
      rcases bits v with e|e <;> rcases bits (x j) with f|f <;> rw [e,f] <;> linarith
    unfold tab
    linarith [h.sm i]

lemma obs_sum (hr : Ranked G r) (h : Good G w) : ∑ x, obs w x = 1 := by
  have e := (mdl h).sum_doJoint ⟨r,hr⟩ ∅ (fun _ => 0)
  rw [Model.doJoint_empty] at e
  exact e

lemma obs_pos (h : Good G w) (x : Vec n) : 0 < obs w x :=
  prod_pos fun i _ => (mdl h).pos i x (x i)

lemma qsym (w : Wt n) (i j : Fin n) : q w i j = q w j i := by
  unfold q
  apply sum_congr rfl
  intro x _
  rw [mul_comm (bit (x i))]

lemma qdiag (hr : Ranked G r) (h : Good G w) (i : Fin n) : q w i i = 1 := by
  rw [q, ← obs_sum hr h]
  apply sum_congr rfl
  intro x _
  rcases bits (x i) with e|e <;> rw [e] <;> ring

/-- Eliminate nodes of maximal rank until m can be summed out.
The summand g reads only nodes up to the rank of m. -/
lemma eliminate (hr : Ranked G r) (f : Fin n → Vec n → Fin 2 → ℝ)
    (hl : ∀ i x z, (∀ j ∈ G i, x j = z j) → f i x = f i z)
    (hn : ∀ i x, ∑ u, f i x u = 1) (m : Fin n) (g : Vec n → ℝ)
    (hg : ∀ x z, (∀ j, r j ≤ r m → x j = z j) → g x = g z)
    (hz : ∀ x, ∑ u, f m x u * g (Function.update x m u) = 0) :
    ∑ x : Vec n, (∏ i, f i x (x i)) * g x = 0 := by
  let z : Vec n := fun _ => 0
  have main : ∀ U : Finset (Fin n), m ∈ U →
      (∑ x ∈ off U z, (∏ i ∈ U, f i x (x i)) * g x) = 0 := by
    intro U
    induction U using Finset.strongInduction with
    | H U ih =>
      intro hm
      obtain ⟨p,hp,hmax⟩ := U.exists_max_image r ⟨m,hm⟩
      have step (a : Fin n) (ha : a ∈ U) (hmax' : ∀ i ∈ U, r i ≤ r a) :
          (∑ x ∈ off U z, (∏ i ∈ U, f i x (x i)) * g x) =
          ∑ x ∈ off (U.erase a) z, (∏ i ∈ U.erase a, f i x (x i)) *
            ∑ u, f a x u * g (Function.update x a u) := by
        conv => lhs; rw [← insert_erase ha, sum_off_insert (notMem_erase _ _)]
        refine sum_congr rfl fun x _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun u _ => ?_
        have hh (i : Fin n) (hi : i ∈ U) : f i (Function.update x a u) = f i x := by
          apply hl
          intro j hj
          exact Function.update_of_ne (fun e => (ne_of_lt (lt_of_lt_of_le (hr i j hj) (hmax' i hi))) (congrArg r e)) _ _
        rw [prod_insert (notMem_erase _ _), hh a ha, Function.update_self, mul_comm (f a x u),
          mul_assoc]
        congr 1
        apply prod_congr rfl
        intro i hi
        rw [hh i (mem_of_mem_erase hi), Function.update_of_ne (ne_of_mem_erase hi)]
      by_cases he : r p ≤ r m
      · rw [step m hm (fun i hi => le_trans (hmax i hi) he)]
        simp [hz]
      · rw [step p hp hmax]
        have ge (x : Vec n) (u : Fin 2) : g (Function.update x p u) = g x := by
          apply hg
          intro j hj
          exact Function.update_of_ne (by rintro rfl; contradiction) _ _
        simp only [ge, ← sum_mul, hn, one_mul]
        exact ih _ (erase_ssubset hp) (mem_erase.mpr ⟨by rintro rfl; exact he le_rfl,hm⟩)
  simpa [off] using main univ (mem_univ m)

/-- Regress the later of two distinct signs on its parents. -/
lemma qstep (hr : Ranked G r) (h : Good G w) (hne : i ≠ j) (hle : r j ≤ r i) :
    q w i j = ∑ p, w i p * q w p j := by
  have e := eliminate hr (tab w) (mdl h).local_ (mdl h).norm i
    (fun x => (bit (x i) - lin w i x) * bit (x j))
    (fun x z he => by
      rw [he i le_rfl, he j hle, lin_loc h i x z (fun p hp => he p (hr i p hp).le)])
    (fun x => by
      have l (u : Fin 2) : lin w i (Function.update x i u) = lin w i x :=
        lin_loc h i _ _ fun p hp => Function.update_of_ne
          (by rintro rfl; exact lt_irrefl _ (hr _ _ hp)) _ _
      simp only [Fin.sum_univ_two, l, Function.update_self, Function.update_of_ne hne.symm,
        tab,bz,bo]
      ring)
  apply sub_eq_zero.mp
  unfold q
  simp only [mul_sum]
  rw [sum_comm (s := (univ : Finset (Fin n))), ← sum_sub_distrib, ← e]
  refine sum_congr rfl fun x _ => ?_
  unfold lin obs
  rw [sub_mul, mul_sub, sum_mul, mul_sum]
  congr 1
  apply sum_congr rfl
  intros
  ring

def cut (t : Fin n) (w : Wt n) : Wt n := fun i j => if j = t then 0 else w i j
def scale (m : Fin n) (s : ℝ) (w : Wt n) : Wt n :=
  fun i j => if i = m then s * w i j else w i j
lemma Good.down (h : Good G w) {v : Wt n} (hn : ∀ i j, 0 ≤ v i j)
    (hv : ∀ i j, v i j ≤ w i j) : Good G v :=
  ⟨hn, fun i => lt_of_le_of_lt (sum_le_sum fun j _ => hv i j) (h.sm i),
    fun i j hj => le_antisymm ((hv i j).trans_eq (h.loc i j hj)) (hn i j)⟩

lemma Good.cutG (h : Good G w) (t : Fin n) : Good G (cut t w) := by
  apply h.down <;> intro i j <;> unfold cut <;> split <;> simp [h.nn]

lemma Good.scaleG (h : Good G w) (m : Fin n) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    Good G (scale m s w) := by
  apply h.down <;> intro i j <;> unfold scale <;> split
  · exact mul_nonneg hs.1 (h.nn i j)
  · exact h.nn i j
  · exact mul_le_of_le_one_left (h.nn i j) hs.2
  · exact le_rfl

lemma pairInd (r : Fin n → ℕ) (P : Fin n → Fin n → Prop)
    (dg : ∀ i, P i i) (sym : ∀ i j, P i j → P j i)
    (st : ∀ i j, i ≠ j → r j ≤ r i → (∀ p, r p < r i → P p j) → P i j) :
    ∀ i j, P i j := by
  suffices ∀ d : ℕ, ∀ i j, r i + r j = d → P i j from fun i j => this _ i j rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro i j hd
    by_cases e : i = j
    · subst j; exact dg _
    rcases le_total (r j) (r i) with l|l
    · exact st i j e l fun p hp => ih _ (by omega : r p + r j < d) p j rfl
    · exact sym j i (st j i (Ne.symm e) l fun p hp => ih _ (by omega : r p + r i < d) p i rfl)

lemma q_agree (hr : Ranked G r) (h : Good G w) {v : Wt n} (hv : Good G v)
    (S : Fin n → Prop) (cl : ∀ i, S i → ∀ j ∈ G i, S j)
    (e : ∀ i, S i → ∀ j, w i j = v i j) :
    ∀ i j, S i → S j → q w i j = q v i j := by
  apply pairInd r
  · intros; rw [qdiag hr h,qdiag hr hv]
  · intro i j ih hj hi
    rw [qsym w, qsym v, ih hi hj]
  intro i j ne le ih hi hj
  rw [qstep hr h ne le, qstep hr hv ne le]
  refine sum_congr rfl fun p _ => ?_
  rw [e i hi]
  by_cases hp : p ∈ G i
  · rw [ih p (hr i p hp) (cl i hi p hp) hj]
  · rw [hv.loc i p hp,zero_mul,zero_mul]

lemma q_cut_before (hr : Ranked G r) (h : Good G w) {t : Fin n}
    (hi : r i ≤ r t) (hj : r j ≤ r t) : q (cut t w) i j = q w i j := by
  apply q_agree hr (h.cutG t) h (fun p => r p ≤ r t)
    (fun p hq a ha => le_trans (hr p a ha).le hq) _ i j hi hj
  intro p hp a
  unfold cut
  split
  · subst a
    exact (h.loc _ _ (fun he => not_lt_of_ge hp (hr p t he))).symm
  · rfl

lemma rootG (h : Good G w) (t : Fin n) : Good G (scale t 0 w) :=
  h.scaleG t ⟨le_rfl,zero_le_one⟩

lemma root_before (hr : Ranked G r) (h : Good G w) (ne : i ≠ j) (le : r j ≤ r i) :
    q (scale i 0 w) i j = 0 := by
  rw [qstep hr (rootG h i) ne le]
  simp [scale]

/-- Split the treatment moment by cutting outgoing and incoming edges
respectively. The second term gives the mean under intervention. -/
lemma splitQ (hr : Ranked G r) (h : Good G w) (t : Fin n) :
    ∀ y, y ≠ t → q w t y = q (cut t w) t y + q (scale t 0 w) t y := by
  suffices ∀ d : ℕ, ∀ y, r y = d → y ≠ t →
      q w t y = q (cut t w) t y + q (scale t 0 w) t y from fun y => this _ y rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro y hy ne
    rcases le_total (r y) (r t) with le|le
    · rw [q_cut_before hr h le_rfl le,root_before hr h ne.symm le,add_zero]
    rw [qsym w, qsym (cut t w), qsym (scale t 0 w), qstep hr h ne le,
      qstep hr (h.cutG t) ne le, qstep hr (rootG h t) ne le, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    by_cases ep : p = t
    · subst p
      simp [cut,scale,ne,qdiag hr h,show q (scale t 0 w) t t = 1 from qdiag hr (rootG h t) t]
    by_cases hp : p ∈ G y
    · have e := ih _ (hy ▸ hr y p hp : r p < d) p rfl ep
      rw [qsym w, qsym (cut t w), qsym (scale t 0 w), e, mul_add]
      simp [cut,scale,ep,ne]
    · rw [h.loc y p hp, (h.cutG t).loc y p hp,(rootG h t).loc y p hp]
      ring

/-! ## Margins and the effect

Flipping every sign leaves the joint law unchanged. Averaging over
this symmetry eliminates all odd moments in the three-node margins.
-/

def flipV (x : Vec n) : Vec n := fun i => 1 - x i
lemma flipB (x : Vec n) (i : Fin n) : bit (flipV x i) = -bit (x i) := by
  have hh : ∀ a : Fin 2, bit (1 - a) = -bit a := by
    intro a
    have : a = 0 ∨ a = 1 := by omega
    rcases this with h|h <;> simp [h]
  exact hh _
lemma flipObs (w : Wt n) (x : Vec n) : obs w (flipV x) = obs w x := by
  apply prod_congr rfl
  intro i _
  simp [tab,lin,flipB, sum_neg_distrib]

lemma flipSum (w : Wt n) (f : Vec n → ℝ) :
    ∑ x, obs w x * f x = ∑ x, obs w x * ((f x + f (flipV x))/2) := by
  have e : ∑ x, obs w x * f (flipV x) = ∑ x, obs w x * f x := by
    let a : Vec n ≃ Vec n := ⟨flipV,flipV,fun x => by funext i; simp [flipV],
      fun x => by funext i; simp [flipV]⟩
    refine sum_equiv a (by simp) fun x _ => ?_
    change _ = obs w (flipV x) * f (flipV x)
    rw [flipObs]
  simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib,e]
  ring

lemma indBit (a b : Fin 2) : (if a = b then (1:ℝ) else 0) = (1 + bit a * bit b)/2 := by
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> norm_num

lemma oneMarg (hr : Ranked G r) (h : Good G w) (i : Fin n) (x : Vec n) :
    marg (obs w) {i} x = 1/2 := by
  have e : marg (obs w) {i} x = ∑ z, obs w z * ((1 + bit (z i) * bit (x i))/2) := by
    simp [marg, sum_filter, ← indBit]
  rw [e,flipSum]
  calc
    _ = ∑ z, obs w z / 2 := by
      apply sum_congr rfl
      intro z _
      rw [flipB]
      ring
    _ = _ := by rw [← sum_div,obs_sum hr h]

lemma twoMarg (hr : Ranked G r) (h : Good G w) (i j : Fin n) (x : Vec n) :
    marg (obs w) {i,j} x = (1 + bit (x i) * bit (x j) * q w i j)/4 := by
  have e : marg (obs w) {i,j} x =
      ∑ z, obs w z * (((1 + bit (z i) * bit (x i))/2)*((1 + bit (z j) * bit (x j))/2)) := by
    simp only [marg,sum_filter,← indBit,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    refine sum_congr rfl fun z _ => ?_
    split_ifs <;> simp_all
  rw [e,flipSum]
  conv => rhs; rw [← obs_sum hr h,q,mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro z _
  rw [flipB,flipB]
  ring

lemma threeMarg (hr : Ranked G r) (h : Good G w) (i j k : Fin n) (x : Vec n) :
    marg (obs w) {i,j,k} x = (1 + bit (x i) * bit (x j) * q w i j +
      bit (x i) * bit (x k) * q w i k + bit (x j) * bit (x k) * q w j k)/8 := by
  have e : marg (obs w) {i,j,k} x =
      ∑ z, obs w z * (((1 + bit (z i) * bit (x i))/2)*((1 + bit (z j) * bit (x j))/2)*
        ((1 + bit (z k) * bit (x k))/2)) := by
    simp only [marg,sum_filter,← indBit,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    refine sum_congr rfl fun z _ => ?_
    by_cases a : z i = x i <;> by_cases b : z j = x j <;> by_cases c : z k = x k <;> simp [a,b,c]
  rw [e,flipSum]
  conv => rhs; rw [← obs_sum hr h]; simp only [q,mul_sum,← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro z _
  rw [flipB,flipB,flipB]
  ring

lemma effectQ (hr : Ranked G r) (h : Good G w) (t y : Fin n) :
    (mdl h).effect t y (fun _ => 0) = (1 + q (scale t 0 w) t y)/2 := by
  let x : Vec n := fun _ => 0
  let v := scale t 0 w
  have ed (z : Vec n) : (mdl h).doJoint {t} x z = if z t = x t then 2 * obs v z else 0 := by
    simp only [Model.doJoint,mem_singleton,forall_eq,sdiff_singleton_eq_erase]
    split
    · unfold obs
      rw [← prod_erase_mul _ _ (mem_univ t)]
      have et : tab v t z (z t) = 1/2 := by simp [tab,lin,v,scale]
      rw [et,← mul_assoc,mul_comm (2:ℝ),mul_assoc]
      norm_num
      refine prod_congr rfl fun a ha => ?_
      change tab w a z (z a) = tab v a z (z a)
      simp [tab,lin,v,scale,ne_of_mem_erase ha]
    · rfl
  have e : (mdl h).effect t y x = 2 * marg (obs v) {t,y} x := by
    simp only [Model.effect,marg,sum_filter,ed,mul_sum,mem_insert,mem_singleton,
      forall_eq_or_imp,forall_eq]
    refine sum_congr rfl fun z _ => ?_
    by_cases et : z t = x t <;> by_cases ey : z y = x y <;> simp [et,ey]
  rw [e,twoMarg hr (rootG h t)]
  simp only [x,bz]
  ring

lemma boundsQ (hr : Ranked G r) (h : Good G w) (ne : i ≠ j) :
    0 < 1 - q w i j ^ 2 := by
  have p (x : Vec n) : 0 < (1 + bit (x i) * bit (x j) * q w i j)/4 := by
    rw [← twoMarg hr h]
    exact marg_pos (fun z => (obs_pos h z).le) _ (obs_pos h _)
  have l := p (fun _ => 0)
  have u := p (Function.update (fun _ => 0) j 1)
  simp [Function.update_of_ne ne] at l u
  nlinarith

/-! ## Evaluating the formula

With two predictors, the conditional mean is linear in the signs.
The two coefficients are obtained by swapping the first two arguments
of `reg`. For the treatment call them α and β, and for the outcome
call them g and k. Averaging the two normalized rows gives an outcome
mean of g + k β / (1 - α²).
-/

def reg (a b c : ℝ) := (a - b*c)/(1-c^2)
lemma regEQ {c : ℝ} (a b : ℝ) (hc : 0 < 1 - c^2) :
    a = reg a b c + c * reg b a c := by
  unfold reg
  field_simp
  ring

lemma cprob (hr : Ranked G r) (h : Good G w) (i : Fin n) (ne : j ≠ k) (x : Vec n) :
    cond (obs w) {i} {j,k} x =
      (1 + bit (x i) * (bit (x j) * reg (q w i j) (q w i k) (q w j k) +
        bit (x k) * reg (q w i k) (q w i j) (q w j k)))/2 := by
  have hc := boundsQ hr h ne
  have p : 0 < marg (obs w) {j,k} x :=
    marg_pos (fun z => (obs_pos h z).le) _ (obs_pos h _)
  rw [twoMarg hr h] at p
  rw [cond,← insert_eq,threeMarg hr h,twoMarg hr h,div_eq_iff p.ne']
  have ea := regEQ (q w i j) (q w i k) hc
  have eb := regEQ (q w i k) (q w i j) hc
  rcases bits (x j) with fj|fj <;> rcases bits (x k) with fk|fk <;>
    linear_combination (norm := (rw [fj,fk]; ring)) (bit (x i) * bit (x j)/8) * ea + (bit (x i) * bit (x k)/8) * eb

/-- The denominator after clearing the factors in 1 - α². -/
def Dn (a b c : ℝ) := (1-c^2)^2 - (a-b*c)^2
def Kk (a b c : ℝ) := c*(1-c^2)-b*(a-b*c)
/-- The identity imposed by validity. In order, the arguments are
the TA, TB, AB, TY and BY moments and the intervened outcome mean. -/
def Eqn (a b c y z d : ℝ) :=
  (y-d)*(1-b^2)*Dn a b c = (z-b*y)*(a-b*c)*Kk a b c

lemma algebra (a b c y z d : ℝ) (hc : 0 < 1 - c^2) (hb : 0 < 1 - b^2)
    (ha : 0 < 1 - (reg a b c)^2)
    (e : (1 + reg y z b + reg z y b * reg b a c / (1 - (reg a b c)^2))/2 = (1+d)/2) :
    Eqn a b c y z d := by
  let α := reg a b c
  let β := reg b a c
  let g := reg y z b
  let k := reg z y b
  have ea : α * (1-c^2) = a-b*c := div_mul_cancel₀ _ hc.ne'
  have ek : k * (1-b^2) = z-y*b := div_mul_cancel₀ _ hb.ne'
  have ey : y = g+b*k := regEQ _ _ hb
  have eb : b = β+c*α := regEQ _ _ hc
  have e1 : k*β = (d-g)*(1-α^2) := by
    apply (div_eq_iff ha.ne').mp
    change k * β / (1-α^2) = d-g
    change (1 + g + k*β / (1-α^2))/2 = _ at e
    linarith
  have e2 : (y-d)*(1-α^2) = k*α*(c-b*α) := by
    linear_combination (1-α^2)*ey + k*eb + e1
  unfold Eqn Dn Kk
  rw [← ea,mul_comm b y,← ek]
  linear_combination (1-b^2)*(1-c^2)^2*e2

def row (α β g k : ℝ) := (1/2:ℝ)*(((1 + (α + β))/2) * ((1 + (g+k))/2)) +
  (1/2:ℝ)*(((1 + (α - β))/2) * ((1 + (g-k))/2))

lemma rowCalc (α β g k : ℝ) (p : 0 < (1+α)/2) (m : 0 < (1-α)/2) :
    1/2 * (row α β g k / ((1+α)/2)) + 1/2 * (row (-α) β g k / ((1-α)/2)) =
      (1 + g + k*β/(1-α^2))/2 := by
  have h1 : 0 < 1+α := by linarith
  have h2 : 0 < 1-α := by linarith
  rw [show 1-α^2=(1+α)*(1-α) by ring]
  unfold row
  field_simp
  ring

lemma off1 (i : Fin n) (x : Vec n) (f : Vec n → ℝ) :
    ∑ z ∈ off (V := fun _ => Fin 2) {i} x, f z =
      f (Function.update x i 0) + f (Function.update x i 1) := by
  rw [show ({i} : Finset _) = insert i ∅ by simp]
  rw [sum_off_insert (notMem_empty _),off_empty,sum_singleton,Fin.sum_univ_two]

lemma denom (h : Good G w) {t y a b : Fin n}
    (yt : y ≠ t) (ya : y ≠ a) (yb : y ≠ b) (x : Vec n) :
    (∑ z ∈ off (V := fun _ => Fin 2) {y,b} x,
      cond (obs w) {b} ∅ z * (cond (obs w) {t} {a,b} z * cond (obs w) {y} {t,b} z)) =
    ∑ z ∈ off (V := fun _ => Fin 2) {b} x,
      cond (obs w) {b} ∅ z * cond (obs w) {t} {a,b} z := by
  rw [sum_off_insert (by simp [yb])]
  apply sum_congr rfl
  intro z _
  have e (u : Fin 2) : cond (obs w) {b} ∅ (Function.update z y u) = cond (obs w) {b} ∅ z :=
    cond_congr _ _ _ (fun i hi => Function.update_of_ne (by rintro rfl; simp [yb] at hi) _ _)
  have f (u : Fin 2) : cond (obs w) {t} {a,b} (Function.update z y u) = cond (obs w) {t} {a,b} z :=
    cond_congr _ _ _ (fun i hi => Function.update_of_ne (by rintro rfl; simp [yt,ya,yb] at hi) _ _)
  simp only [e,f,← mul_sum]
  rw [sum_cond_one _ (by simp [yt,yb]) _ (marg_pos (fun z => (obs_pos h z).le) _ (obs_pos h _)),mul_one]

lemma evOff (P : Vec n → ℝ) (S : Finset (Fin n)) (f : Formula (Fin n)) (x : Vec n) :
    (Formula.sum S f).eval (V := fun _ => Fin 2) P x =
    ∑ z ∈ off (V := fun _ => Fin 2) S x, f.eval P z := rfl

lemma probOne (hr : Ranked G r) (h : Good G w) (i : Fin n) (x : Vec n) :
    cond (obs w) {i} ∅ x = 1/2 := by
  rw [cond,union_empty,oneMarg hr h,marg_empty,obs_sum hr h,div_one]

lemma evalToEq (hr : Ranked G r) (h : Good G w) {s : Fin 4 → Fin n}
    (hs : Function.Injective s)
    (hv : Formula.ValidAll G (F.map s) (s 0) (s 1)) :
    Eqn (q w (s 0) (s 2)) (q w (s 0) (s 3)) (q w (s 2) (s 3))
      (q w (s 0) (s 1)) (q w (s 3) (s 1)) (q (scale (s 0) 0 w) (s 0) (s 1)) := by
  have e := hv (fun _ => 2) (mdl h) (fun _ => 0)
  rw [effectQ hr h] at e
  have oj : (mdl h).joint = obs w := rfl
  simp only [oj,F,Formula.map,image_singleton,image_insert,image_empty,evOff,Formula.eval_mul,
    Formula.eval_prob,Formula.eval_div] at e
  have ta := hs.ne (by decide : (0:Fin 4) ≠ 2)
  have tb := hs.ne (by decide : (0:Fin 4) ≠ 3)
  have ya := hs.ne (by decide : (1:Fin 4) ≠ 2)
  have yb := hs.ne (by decide : (1:Fin 4) ≠ 3)
  have yt := hs.ne (by decide : (1:Fin 4) ≠ 0)
  have ab := hs.ne (by decide : (2:Fin 4) ≠ 3)
  generalize s 0 = t, s 1 = y, s 2 = a, s 3 = b at ta tb ya yb yt ab e ⊢
  simp only [denom h yt ya yb] at e
  simp only [off1,probOne hr h,cprob hr h t ab,cprob hr h y tb,
    Function.update_self,Function.update_of_ne ta,Function.update_of_ne tb,
    Function.update_of_ne ya,Function.update_of_ne yb,Function.update_of_ne ab,
    qsym w y t, qsym w y b,bz,bo,one_mul,neg_one_mul,← sub_eq_add_neg] at e
  let α := reg (q w t a) (q w t b) (q w a b)
  let β := reg (q w t b) (q w t a) (q w a b)
  let g := reg (q w t y) (q w b y) (q w t b)
  let k := reg (q w b y) (q w t y) (q w t b)
  have pp (u v : Fin 2) : 0 < (1+(bit u*α+bit v*β))/2 := by
    let z := Function.update (Function.update (fun _ => (0 : Fin 2)) a u) b v
    have hh : 0 < cond (obs w) {t} {a,b} z :=
      div_pos (marg_pos (fun x => (obs_pos h x).le) _ (obs_pos h _))
        (marg_pos (fun x => (obs_pos h x).le) _ (obs_pos h _))
    rw [cprob hr h t ab] at hh
    simpa only [z,Function.update_self,Function.update_of_ne ta,Function.update_of_ne tb,
      Function.update_of_ne ab,bz,one_mul] using hh
  have pa : 0 < (1+α)/2 := by
    have h1 := pp 0 0
    have h2 := pp 0 1
    rw [bz] at h1
    rw [bz,bo] at h2
    linarith
  have ma : 0 < (1-α)/2 := by
    have h1 := pp 1 0
    have h2 := pp 1 1
    rw [bo,bz] at h1
    rw [bo] at h2
    linarith
  apply algebra _ _ _ _ _ _ (boundsQ hr h ab) (boundsQ hr h tb) (by change 0 < 1-α^2; nlinarith)
  rw [← rowCalc α β g k pa ma]
  have r1 : 1/2*((1+(α+β))/2) + 1/2*((1+(α-β))/2) = (1+α)/2 := by ring
  have r2 : 1/2*((1+(-α+β))/2) + 1/2*((1+(-α-β))/2) = (1-α)/2 := by ring
  rw [r1,r2] at e
  exact e

/-! ## Varying the model while preserving the DAG -/

lemma Ranked.sub {H : Graph (Fin n)} (hr : Ranked G r) (hs : Graph.Sub H G) :
    Ranked H r := fun i j e => hr i j (hs i e)
lemma Good.up {H : Graph (Fin n)} (h : Good G w) (hs : Graph.Sub G H) :
    Good H w := ⟨h.nn,h.sm, fun i j hj => h.loc i j fun e => hj (hs i e)⟩

lemma subU (G : Graph (Fin n)) (i : Fin n) : Graph.Sub (under G {i}) G :=
  fun _ _ e => (mem_sdiff.mp e).1
lemma subB (G : Graph (Fin n)) (i : Fin n) : Graph.Sub (bar G {i}) G := by
  intro j
  unfold bar
  split <;> simp

lemma Good.underG (h : Good G w) (t : Fin n) : Good (under G {t}) (cut t w) := by
  refine ⟨(h.cutG t).nn,(h.cutG t).sm,?_⟩
  intro i j hj
  by_cases e : j = t
  · simp [cut,e]
  · simp [cut,e,h.loc i j (by simpa [under,e] using hj)]

lemma Good.barG (h : Good G w) (t : Fin n) : Good (bar G {t}) (scale t 0 w) := by
  refine ⟨(rootG h t).nn,(rootG h t).sm,?_⟩
  intro i j hj
  by_cases e : i = t
  · simp [scale,e]
  · simp [scale,e,h.loc i j (by simpa [bar,e] using hj)]

lemma bar_scale (h : Good (bar G {m}) w) : scale m 0 w = w := by
  funext i j
  unfold scale
  split
  · subst i; simp [h.loc m j (by simp [bar])]
  · rfl

lemma lastRank (hr : Ranked G r) (m : Fin n) :
    ∃ r' : Fin n → ℕ, Ranked (under G {m}) r' ∧ ∀ i, r' i ≤ r' m := by
  let d := ∑ i, r i
  have hd (j) : r j ≤ d := single_le_sum (f := r) (fun _ _ => Nat.zero_le _) (mem_univ j)
  refine ⟨fun i => if i=m then d+1 else r i,?_,?_⟩
  · intro i j hj
    have e : j ≠ m := by simpa using (mem_sdiff.mp hj).2
    simp only [ite_eq_right e]
    split
    · exact Nat.lt_succ_of_le (hd _)
    · exact hr i j ((mem_sdiff.mp hj).1)
  · intro i
    simp only [ite_true]
    split
    · exact le_rfl
    · exact (hd i).trans (Nat.le_succ _)

lemma qsame (hr : Ranked G r) (h : Good G w) (hi : i ≠ m) (hj : j ≠ m)
    (li : r i ≤ r m) (lj : r j ≤ r m) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    q (scale m s w) i j = q w i j := by
  apply q_agree hr (h.scaleG m hs) h (fun p => p ≠ m ∧ r p ≤ r m) _ _ i j ⟨hi,li⟩ ⟨hj,lj⟩
  · intro p hp a ha
    have l := lt_of_lt_of_le (hr p a ha) hp.2
    exact ⟨fun e => (ne_of_lt l) (congrArg r e),l.le⟩
  · intro p hp a
    simp [scale,hp.1]

lemma qscale (hr : Ranked G r) (h : Good G w) (ne : m ≠ j) (le : r j ≤ r m)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    q (scale m s w) m j = s * q w m j := by
  rw [qstep hr (h.scaleG m hs) ne le,qstep hr h ne le,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ G m
  · have l := hr m p hp
    rw [qsame hr h (fun e => (ne_of_lt l) (congrArg r e)) ne.symm l.le le hs]
    simp [scale,mul_assoc]
  · simp [h.loc m p hp,(h.scaleG m hs).loc m p hp]

/-- Every pair moment is affine when just one row is scaled. -/
lemma qaff (hr : Ranked G r) (h : Good G w) (m : Fin n)
    {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    ∀ i j, q (scale m s w) i j = s * q w i j + (1-s)*q (scale m 0 w) i j := by
  apply pairInd r
  · intro i
    rw [qdiag hr (h.scaleG m hs),qdiag hr h,qdiag hr (rootG h m)]
    ring
  · intro i j ih
    rw [qsym _ j i,qsym w j i,qsym (scale m 0 w) j i,ih]
  intro i j ne le ih
  by_cases e : i = m
  · subst i
    rw [qscale hr h ne le hs,root_before hr h ne le]
    ring
  rw [qstep hr (h.scaleG m hs) ne le,qstep hr h ne le,qstep hr (rootG h m) ne le,
    mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have es (x : ℝ) : scale m x w i p = w i p := ite_eq_right e
  rw [es,es]
  by_cases hp : p ∈ G i
  · rw [ih p (hr i p hp)]
    ring
  · rw [h.loc i p hp]; ring

def mix (v w : Wt n) (s : ℝ) : Wt n := fun i j => (1-s)*v i j+s*w i j
lemma mixG {v : Wt n} (hv : Good G v) (h : Good G w) {s : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) : Good G (mix v w s) := by
  have hp := hs.1
  have hn := sub_nonneg.mpr hs.2
  constructor
  · intro i j
    exact add_nonneg (mul_nonneg hn (hv.nn i j)) (mul_nonneg hp (h.nn i j))
  · intro i
    unfold mix
    rw [sum_add_distrib,← mul_sum,← mul_sum]
    rcases hp.eq_or_lt with e|e
    · rw [← e]; simpa using hv.sm i
    · nlinarith [mul_le_mul_of_nonneg_left (hv.sm i).le hn,
        mul_lt_mul_of_pos_left (h.sm i) e]
  · intro i j hj
    simp [mix,hv.loc i j hj,h.loc i j hj]

/-- Polynomial dependence along each segment of admissible weights. -/
def Alg (G : Graph (Fin n)) (f : Wt n → ℝ) :=
  ∀ v w, Good G v → Good G w → ∃ p : Polynomial ℝ,
    ∀ s ∈ Set.Icc (0:ℝ) 1, p.eval s = f (mix v w s)
def Van (G : Graph (Fin n)) (f : Wt n → ℝ) := ∀ w, Good G w → f w = 0

variable {f g : Wt n → ℝ}
lemma Alg.mul (hf : Alg G f) (hg : Alg G g) : Alg G (fun w => f w * g w) := by
  intro v w hv hw
  obtain ⟨p,hp⟩ := hf v w hv hw
  obtain ⟨q',hq⟩ := hg v w hv hw
  exact ⟨p*q',fun s hs => by rw [Polynomial.eval_mul,hp s hs,hq s hs]⟩
lemma Alg.sub (hf : Alg G f) (hg : Alg G g) : Alg G (fun w => f w - g w) := by
  intro v w hv hw
  obtain ⟨p,hp⟩ := hf v w hv hw
  obtain ⟨q',hq⟩ := hg v w hv hw
  exact ⟨p-q',fun s hs => by rw [Polynomial.eval_sub,hp s hs,hq s hs]⟩
lemma acst (G : Graph (Fin n)) (d : ℝ) : Alg G (fun _ => d) :=
  fun _ _ _ _ => ⟨Polynomial.C d,fun _ _ => Polynomial.eval_C⟩

lemma aq (hr : Ranked G r) : ∀ i j, Alg G (fun w => q w i j) := by
  apply pairInd r
  · intro i v w hv hw
    exact ⟨1,fun s hs => by dsimp only; rw [Polynomial.eval_one,qdiag hr (mixG hv hw hs)]⟩
  · intro i j ih
    simpa only [qsym _ j i] using ih
  intro i j ne le ih v w hv hw
  have aux (p : Fin n) : ∃ a : Polynomial ℝ, ∀ s ∈ Set.Icc (0:ℝ) 1,
      a.eval s = mix v w s i p * q (mix v w s) p j := by
    by_cases hp : p ∈ G i
    · obtain ⟨a,ha⟩ := ih p (hr i p hp) v w hv hw
      refine ⟨((1-Polynomial.X)*Polynomial.C (v i p)+Polynomial.X*Polynomial.C (w i p))*a,?_⟩
      intro s hs
      simp [ha s hs,mix]; exact .inl (mul_comm _ _)
    · exact ⟨0,fun s hs => by rw [Polynomial.eval_zero,(mixG hv hw hs).loc i p hp,zero_mul]⟩
  choose a ha using aux
  refine ⟨∑ p, a p,fun s hs => ?_⟩
  dsimp only
  rw [Polynomial.eval_finsetSum,qstep hr (mixG hv hw hs) ne le]
  exact sum_congr rfl fun p _ => ha p s hs

/-- If a product vanishes for every model, one factor vanishes for
every model. Join a point where the first factor is nonzero to an
arbitrary point and use the integral domain of univariate polynomials. -/
lemma casesVan (hf : Alg G f) (hg : Alg G g)
    (hz : ∀ w, Good G w → f w * g w = 0) : Van G f ∨ Van G g := by
  by_cases e : Van G f
  · exact .inl e
  unfold Van at e
  push Not at e
  obtain ⟨v,hv,ne⟩ := e
  right
  intro w hw
  obtain ⟨p,hp⟩ := hf v w hv hw
  obtain ⟨a,ha⟩ := hg v w hv hw
  have e : p*a = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Icc_infinite (zero_lt_one : (0:ℝ) < 1)).mono
    intro s hs
    change (p*a).eval s = Polynomial.eval s 0
    rw [Polynomial.eval_mul,hp s hs,ha s hs,Polynomial.eval_zero]
    exact hz _ (mixG hv hw hs)
  rcases mul_eq_zero.mp e with e|e
  · have hh := hp 0 ⟨le_rfl,zero_le_one⟩
    rw [e,Polynomial.eval_zero,show mix v w 0 = v by funext i j; simp [mix]] at hh
    exact (ne hh.symm).elim
  · have hh := ha 1 ⟨zero_le_one,le_rfl⟩
    rw [e,Polynomial.eval_zero,show mix v w 1 = w by funext i j; simp [mix]] at hh
    exact hh.symm

/-! ## From universal moment identities to d-separation

Pre is directed reachability, including the length-zero path. With
strictly positive weights on every edge, a common ancestor gives a
strictly positive moment. This supplies disjoint ancestor sets when
a moment vanishes universally.
-/

inductive Pre (G : Graph (Fin n)) (i : Fin n) : Fin n → Prop
  | same : Pre G i i
  | step {j k : Fin n} : Pre G i j → j ∈ G k → Pre G i k

lemma Pre.trans (e : Pre G i j) (f : Pre G j k) : Pre G i k := by
  induction f with
  | same => exact e
  | step _ h ih => exact ih.step h

lemma Pre.le (hr : Ranked G r) (e : Pre G i j) : r i ≤ r j := by
  induction e with
  | same => exact le_rfl
  | step _ h ih => exact ih.trans (hr _ _ h).le

lemma ancestorBound (G : Graph (Fin n)) (S : Finset (Fin n)) (P : Fin n → Prop)
    (base : ∀ i ∈ S, P i) (step : ∀ i, P i → ∀ j ∈ G i, P j) :
    ∀ i ∈ ancestors G S, P i := by
  suffices ∀ d : ℕ, ∀ i ∈ (addParents G)^[d] S, P i from this _
  intro d
  induction d with
  | zero => exact base
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with e|e
    · exact ih i e
    · simp only [mem_filter] at e
      obtain ⟨j,hj,hij⟩ := e.2
      exact step j (ih j hj) i hij

lemma preAnc (h : i ∈ ancestors G {j}) : Pre G i j :=
  ancestorBound G {j} (fun p => Pre G p j)
    (fun p hp => by rw [mem_singleton.mp hp]; exact .same)
    (fun _ e _ hp => (Pre.same.step hp).trans e) i h

def Full (G : Graph (Fin n)) (w : Wt n) := ∀ i, ∀ j ∈ G i, 0 < w i j

lemma fullExists (G : Graph (Fin n)) : ∃ w, Good G w ∧ Full G w := by
  let u : ℝ := 1 / ((n:ℝ)+1)
  have hp : 0 < (n:ℝ)+1 := by positivity
  have hu : 0 < u := div_pos one_pos hp
  refine ⟨fun i j => if j ∈ G i then u else 0, ⟨?_,?_,?_⟩,?_⟩
  · intros; split <;> exact le_of_lt_or_eq (by first | exact .inl hu | exact .inr rfl)
  · intro i
    calc
      _ ≤ ∑ _ : Fin n, u := sum_le_sum fun j _ => by split <;> first | exact le_rfl | exact hu.le
      _ < 1 := by
        simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,u,← mul_div_assoc]
        rw [div_lt_iff₀ hp]
        linarith
  · intro i j hj; simp [hj]
  · intro i j hj; simpa [hj] using hu

lemma qnn (hr : Ranked G r) (h : Good G w) : ∀ i j, 0 ≤ q w i j := by
  apply pairInd r
  · intro i; rw [qdiag hr h]; exact zero_le_one
  · intro i j ih; rwa [qsym _ j i]
  intro i j ne le ih
  rw [qstep hr h ne le]
  apply sum_nonneg
  intro p _
  by_cases hp : p ∈ G i
  · exact mul_nonneg (h.nn i p) (ih p (hr i p hp))
  · simp [h.loc i p hp]

lemma qpre (hr : Ranked G r) (h : Good G w) (hf : Full G w) :
    ∀ i j, ∀ k, Pre G k i → Pre G k j → 0 < q w i j := by
  apply pairInd r
  · intros; rw [qdiag hr h]; exact zero_lt_one
  · intro i j ih k e f; rw [qsym]; exact ih k f e
  intro i j ne le ih k e f
  rw [qstep hr h ne le]
  cases e with
  | same =>
    cases f with
    | same => contradiction
    | step e hp => exact False.elim (not_lt_of_ge le (lt_of_le_of_lt (e.le hr) (hr _ _ hp)))
  | @step p _ e hp =>
    apply sum_pos' (fun a _ => mul_nonneg (h.nn i a) (qnn hr h a j))
    exact ⟨p,mem_univ _,mul_pos (hf i p hp) (ih p (hr _ _ hp) k e f)⟩

lemma preQ (hr : Ranked G r) (h : Good G w) :
    ∀ i j, q w i j ≠ 0 → ∃ k, Pre G k i ∧ Pre G k j := by
  apply pairInd r
  · intro i _; exact ⟨i,.same,.same⟩
  · intro i j ih e
    rw [qsym] at e
    obtain ⟨k,a,b⟩ := ih e
    exact ⟨k,b,a⟩
  intro i j ne le ih e
  rw [qstep hr h ne le] at e
  obtain ⟨p,_,ep⟩ := exists_ne_zero_of_sum_ne_zero e
  have hp : p ∈ G i := by
    by_contra he
    exact ep (by rw [h.loc i p he,zero_mul])
  obtain ⟨k,a,b⟩ := ih p (hr i p hp) (right_ne_zero_of_mul ep)
  exact ⟨k,a.step hp,b⟩

def ZeroQ (G : Graph (Fin n)) (i j : Fin n) := Van G (fun w => q w i j)
def CI (G : Graph (Fin n)) (i j k : Fin n) :=
  ∀ w, Good G w → q w i j = q w i k * q w j k

lemma sepPre (hr : Ranked G r) (z : ZeroQ G i j) (e : Pre G k i) (f : Pre G k j) : False := by
  obtain ⟨w,h,hf⟩ := fullExists G
  exact (qpre hr h hf i j k e f).ne' (z w h)

/-- Two disjoint sets closed under parents outside Z separate x and y
in the moral graph if the right set also contains Z. -/
lemma dsPart (G : Graph (Fin n)) (Z : Finset (Fin n)) (x y : Fin n)
    (L R : Fin n → Prop) (lx : L x) (ry : R y)
    (seed : ∀ p ∈ Z, R p)
    (lc : ∀ i, L i → ∀ j ∈ G i, j ∉ Z → L j)
    (rc : ∀ i, R i → ∀ j ∈ G i, j ∉ Z → R j)
    (dis : ∀ i, L i → R i → False) :
    DSep G {x} {y} Z := by
  have key (u v : Fin n) (H : Fin n → Prop) (hu : H u) (hv : ¬H v)
      (e : ({u} : Finset _) ∪ {v} = {x} ∪ {y})
      (hc : ∀ i, H i → ∀ j ∈ G i, j ∉ Z → H j)
      (op : ∀ i, (L i ∨ R i) → ∀ j ∈ G i, H j → j ∉ Z → H i) :
      DSepDir G {u} {v} Z := by
    let A := ancestors G ({u} ∪ {v} ∪ Z)
    have cover : ∀ i ∈ A, L i ∨ R i := by
      unfold A
      rw [e]
      apply ancestorBound
      · intro i hi
        simp only [mem_union,mem_singleton] at hi
        rcases hi with (rfl|rfl)|h
        · exact .inl lx
        · exact .inr ry
        · exact .inr (seed _ h)
      intro i hi j hj
      by_cases hjz : j ∈ Z
      · exact .inr (seed _ hjz)
      exact hi.imp (fun a => lc i a j hj hjz) (fun a => rc i a j hj hjz)
    have reach : ∀ d : ℕ, ∀ i ∈ (addNeighbours G A Z)^[d] ({u} \ Z), H i ∧ i ∉ Z := by
      intro d
      induction d with
      | zero =>
        intro i hi
        refine ⟨?_,(mem_sdiff.mp hi).2⟩
        rw [mem_singleton.mp (mem_sdiff.mp hi).1]
        exact hu
      | succ d ih =>
        rw [Function.iterate_succ_apply']
        intro i hi
        rcases mem_union.mp hi with h|h
        · exact ih i h
        simp only [mem_filter] at h
        obtain ⟨inz,j,hj,_,ia,adj⟩ := h.2
        refine ⟨?_,inz⟩
        rcases adj with p|p|⟨a,ha,jp,ip⟩
        · exact hc j (ih j hj).1 i p inz
        · exact op i (cover i ia) j p (ih j hj).1 (ih j hj).2
        · exact hc a (op a (cover a ha) j jp (ih j hj).1 (ih j hj).2) i ip inz
    apply disjoint_left.mpr
    intro i hi hi'
    have hv' := reach (Fintype.card (Fin n)) i hi
    rw [mem_singleton.mp (mem_sdiff.mp hi').1] at hv'
    exact hv hv'.1
  constructor
  · apply key x y L lx (fun h => dis y h ry) rfl lc
    intro i e j hj hjl hz
    rcases e with a|a
    · exact a
    · exact (dis j hjl (rc i a j hj hz)).elim
  · apply key y x R ry (dis x lx) (union_comm _ _) rc
    intro i e j hj hjr hz
    rcases e with a|a
    · exact (dis j (lc i a j hj hz) hjr).elim
    · exact a

lemma zeroDS (hr : Ranked G r) (e : ZeroQ G i j) : DSep G {i} {j} ∅ := by
  apply dsPart G ∅ i j (fun p => Pre G p i) (fun p => Pre G p j) .same .same
  · simp
  · exact fun _ h _ hp _ => (Pre.same.step hp).trans h
  · exact fun _ h _ hp _ => (Pre.same.step hp).trans h
  · exact fun _ => sepPre hr e

lemma oneDS (hr : Ranked G r) (e : ZeroQ (under G {k}) i j)
    (f : ZeroQ (under G {k}) i k) : DSep G {i} {j} {k} := by
  let H := under G {k}
  apply dsPart G {k} i j (fun p => Pre H p i) (fun p => Pre H p j ∨ Pre H p k)
    .same (.inl .same)
  · intro p hp; rw [mem_singleton.mp hp]; exact .inr .same
  · exact fun _ h _ hp hn => (Pre.same.step (mem_sdiff.mpr ⟨hp,hn⟩)).trans h
  · intro a ha p hp hn
    have eh : Pre H p a := Pre.same.step (mem_sdiff.mpr ⟨hp,hn⟩)
    exact ha.imp eh.trans eh.trans
  · intro p hp h
    exact h.elim (sepPre (hr.sub (subU _ k)) e hp) (sepPre (hr.sub (subU _ k)) f hp)

/-- Cut outgoing edges of k. Scaling its incoming edges to zero first
forces the ij moment to vanish. The original identity then forces one
endpoint to have zero moment with k throughout this reduced family. -/
lemma CI.ds (hr : Ranked G r) (ik : i ≠ k) (jk : j ≠ k) (e : CI G i j k) :
    DSep G {i} {j} {k} := by
  obtain ⟨s,hs,last⟩ := lastRank hr k
  have ez : ZeroQ (under G {k}) i j := by
    intro w hw
    have d := e _ ((rootG hw k).up (subU _ _))
    rw [qsame hs hw ik jk (last _) (last _) ⟨le_rfl,zero_le_one⟩, qsym _ i k,
      root_before hs hw ik.symm (last i),zero_mul] at d
    exact d
  rcases casesVan (aq hs i k) (aq hs j k)
    (fun w hw => (e w (hw.up (subU _ _))).symm.trans (ez w hw)) with f|f
  · exact oneDS hr ez f
  · apply DSep.symm
    apply oneDS hr _ f
    intro w hw
    exact (qsym w j i).trans (ez w hw)

variable {t y a b : Fin n}

/-! ## Consequences of the identity

When the observed TY moment equals the intervention mean, the right
side of the identity vanishes. The first two factors give the two
conditional independences in the first branch of the criterion.
For the third, scaling the latest of T, A and B forces the AB moment
to vanish, and we split the remaining product in `mainCases`.
-/

def BasicEq (G : Graph (Fin n)) (t y a b : Fin n) :=
  ∀ w, Good G w → Eqn (q w t a) (q w t b) (q w a b) (q w t y) (q w b y)
    (q (scale t 0 w) t y)

def OrdEq (G : Graph (Fin n)) (t y a b : Fin n) :=
  ∀ w, Good G w →
    (q w b y - q w t b * q w t y) * (q w t a - q w t b * q w a b) *
      Kk (q w t a) (q w t b) (q w a b) = 0

lemma basicOrd (e : BasicEq G t y a b)
    (h : ∀ w, Good G w → q w t y = q (scale t 0 w) t y) :
    OrdEq G t y a b := by
  intro w hw
  have f := e w hw
  unfold Eqn at f
  rw [← f,h w hw,sub_self,zero_mul,zero_mul]

lemma ordCases (hr : Ranked G r) (e : OrdEq G t y a b) :
    CI G b y t ∨ CI G a t b ∨ Van G (fun w => Kk (q w t a) (q w t b) (q w a b)) := by
  have hR := (aq hr b y).sub ((aq hr t b).mul (aq hr t y))
  have hV := (aq hr t a).sub ((aq hr t b).mul (aq hr a b))
  have hK : Alg G (fun w => Kk (q w t a) (q w t b) (q w a b)) := by
    unfold Kk
    simp only [sq]
    exact ((aq hr a b).mul ((acst G 1).sub ((aq hr a b).mul (aq hr a b)))).sub
      ((aq hr t b).mul hV)
  rcases casesVan (hR.mul hV) hK e with f|f
  · rcases casesVan hR hV f with z|z
    · left
      intro w h
      rw [qsym _ b t,qsym _ y t]
      exact sub_eq_zero.mp (z w h)
    · right; left
      intro w h
      rw [qsym _ a t,mul_comm]
      exact sub_eq_zero.mp (z w h)
  · exact .inr (.inr f)

lemma halfI : (1/2:ℝ) ∈ Set.Icc (0:ℝ) 1 := by constructor <;> norm_num
lemma zeroI : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩

lemma Kzero (hr : Ranked G r) (ta : t ≠ a) (tb : t ≠ b) (ab : a ≠ b)
    (e : Van G (fun w => Kk (q w t a) (q w t b) (q w a b))) : ZeroQ G a b := by
  intro w hw
  change q w a b = 0
  have e1 : Kk (q w t a) (q w t b) (q w a b) = 0 := e w hw
  by_cases ht : r a ≤ r t ∧ r b ≤ r t
  · have ff := e _ (rootG hw t)
    dsimp only at ff
    rw [qsame hr hw ta.symm tb.symm ht.1 ht.2 zeroI,
      root_before hr hw ta ht.1,root_before hr hw tb ht.2] at ff
    unfold Kk at ff
    exact (mul_eq_zero.mp (by simpa using ff : q w a b*(1-q w a b^2) = 0)).resolve_right
      (boundsQ hr hw ab).ne'
  rcases le_total (r b) (r a) with le|le
  · have lt : r t ≤ r a := by omega
    have ff := e _ (hw.scaleG a halfI)
    dsimp only at ff
    rw [qsym _ t a,qscale hr hw ta.symm lt halfI,qscale hr hw ab le halfI,
      qsame hr hw ta ab.symm lt le halfI,qsym w a t] at ff
    unfold Kk at ff e1
    apply eq_zero_of_pow_eq_zero (n := 3)
    linear_combination (8/3)*ff - (4/3)*e1
  · have lt : r t ≤ r b := by omega
    have ff := e _ (hw.scaleG b halfI)
    dsimp only at ff
    rw [qsym _ t b,qsym _ a b,qscale hr hw tb.symm lt halfI,qscale hr hw ab.symm le halfI,
      qsame hr hw tb ab lt le halfI,qsym w b t,qsym w b a] at ff
    unfold Kk at ff e1
    have h0 : q w a b = q w t b*q w t a := by
      linear_combination (8/3)*ff - (1/3)*e1
    have h1 : q w a b * q w t b^2 * (1-q w t a^2) = 0 := by
      linear_combination e1 + (q w a b * (q w a b + q w t b*q w t a)-1)*h0
    have h2 := (mul_eq_zero.mp h1).resolve_right (boundsQ hr hw ta).ne'
    rcases mul_eq_zero.mp h2 with hh|hh
    · exact hh
    · rw [h0,eq_zero_of_pow_eq_zero hh,zero_mul]

/-- With T a sink the intervention mean is zero. Evaluate the identity
at full and half strength of the incoming edges of T. -/
lemma sinkAlg (a b c y z : ℝ) (hc : 0 < 1-c^2)
    (e : Eqn a b c y z 0) (f : Eqn (1/2*a) (1/2*b) c (1/2*y) z 0) :
    y*(1-c^2) = z*(a-b*c)*c ∧ y*((b-a*c)*(a-b*c*(2-c^2))) = 0 := by
  unfold Eqn Dn Kk at e f
  have p : y*(1-c^2) = z*(a-b*c)*c := by
    apply mul_left_cancel₀ hc.ne'
    linear_combination (8/3)*f - (1/3)*e
  refine ⟨p,?_⟩
  linear_combination c*e - (c*(1-c^2)-b*(a-b*c))*p

/-- The extra factor in the sink calculation cannot vanish universally
with b c nonzero. Five evaluations extract the sum of the cubic and
quartic coefficients after scaling the later of A and B. -/
lemma spurAlg (a b c d f : ℝ) (e : ∀ s ∈ Set.Icc (0:ℝ) 1,
    s*a + (1-s)*d = (s*b+(1-s)*f)*(s*c)*(2-(s*c)^2)) : b*c = 0 := by
  have g := e 0 zeroI
  have h := e 1 ⟨zero_le_one,le_rfl⟩
  have j := e (1/2) halfI
  have k := e (1/3) (by constructor <;> norm_num)
  have l := e (1/4) (by constructor <;> norm_num)
  have u : b*c^3 = 0 := by
    linear_combination (-26)*g - (1/3)*h + 56*j - 243*k + (640/3)*l
  rcases mul_eq_zero.mp u with hb|hc
  · rw [hb,zero_mul]
  · rw [eq_zero_of_pow_eq_zero hc,mul_zero]

lemma spurZero (hr : Ranked G r) (ab : a ≠ b)
    (e : Van G (fun w => q w t a - q w t b*q w a b*(2-q w a b^2))) :
    ∀ w, Good G w → q w t b*q w a b = 0 := by
  intro w h
  obtain ⟨m,hm⟩ : ∃ m, ∀ s ∈ Set.Icc (0:ℝ) 1, q (scale m s w) a b = s*q w a b := by
    rcases le_total (r b) (r a) with l|l
    · exact ⟨a,fun _ hs => qscale hr h ab l hs⟩
    · refine ⟨b,fun s hs => ?_⟩
      rw [qsym _ a b,qscale hr h ab.symm l hs,qsym _ b a]
  apply spurAlg (q w t a) _ _ (q (scale m 0 w) t a) (q (scale m 0 w) t b)
  intro s hs
  have z := sub_eq_zero.mp (e _ (h.scaleG m hs))
  rw [hm s hs,qaff hr h m hs t a,qaff hr h m hs t b] at z
  exact z

/-- When the TY moment can be nonzero with T a sink, validity forces
both conditional moment identities of the second branch on this graph. -/
lemma sinkCases (hr : Ranked G r) (ta : t ≠ a) (tb : t ≠ b) (ty : t ≠ y) (ab : a ≠ b)
    (e : BasicEq G t y a b) (hu : ¬ZeroQ (under G {t}) t y) :
    CI (under G {t}) t b a ∧ CI (under G {t}) t y b ∧
      ¬ ZeroQ (under G {t}) t b ∧ ¬ ZeroQ (under G {t}) a b ∧ ¬ ZeroQ (under G {t}) b y := by
  let H := under G {t}
  obtain ⟨s,hs,last⟩ := lastRank hr t
  have z (w) (hw : Good H w) :
      q w t y * (1-q w a b^2) = q w b y*(q w t a - q w t b*q w a b)*q w a b ∧
      q w t y * ((q w t b-q w t a*q w a b)*(q w t a-q w t b*q w a b*(2-q w a b^2))) = 0 := by
    have ez (v) (hv : Good H v) :
        Eqn (q v t a) (q v t b) (q v a b) (q v t y) (q v b y) 0 := by
      have eg := e _ (hv.up (subU _ _))
      rw [root_before hs hv ty (last _)] at eg
      exact eg
    have f := ez _ (hw.scaleG t halfI)
    rw [qscale hs hw ta (last _) halfI,qscale hs hw tb (last _) halfI,
      qscale hs hw ty (last _) halfI,qsame hs hw ta.symm tb.symm (last _) (last _) halfI,
      qsame hs hw tb.symm ty.symm (last _) (last _) halfI] at f
    exact sinkAlg _ _ _ _ _ (boundsQ hs hw ab) (ez w hw) f
  have hx := (aq hs t b).sub ((aq hs t a).mul (aq hs a b))
  have hj : Alg H (fun w => q w t a-q w t b*q w a b*(2-q w a b^2)) := by
    simp only [sq]
    exact (aq hs t a).sub (((aq hs t b).mul (aq hs a b)).mul
      ((acst H 2).sub ((aq hs a b).mul (aq hs a b))))
  have prod := (casesVan (aq hs t y) (hx.mul hj) (fun w hw => (z w hw).2)).resolve_left hu
  have hw : ∀ w, Good H w → q w t b = q w t a*q w a b := by
    rcases casesVan hx hj prod with h|h
    · exact fun w w' => sub_eq_zero.mp (h w w')
    · exfalso
      apply hu
      intro w hw
      have h0 := spurZero hs ab h w hw
      have h1 := sub_eq_zero.mp (h w hw)
      rw [h0,zero_mul] at h1
      have h2 := (z w hw).1
      rw [h1,h0] at h2
      exact (mul_eq_zero.mp (by simpa using h2 : q w t y*(1-q w a b^2) = 0)).resolve_right
        (boundsQ hs hw ab).ne'
  have hj' (w) (h : Good H w) : q w t y = q w t b*q w b y := by
    have h0 := (z w h).1
    rw [hw w h] at h0 ⊢
    apply mul_right_cancel₀ (boundsQ hs h ab).ne'
    linear_combination h0
  refine ⟨fun w h => ?_,fun w h => ?_,?_,?_,?_⟩
  · rw [qsym _ b a]; exact hw w h
  · rw [qsym _ y b]; exact hj' w h
  · intro he; apply hu
    intro w h
    exact (hj' w h).trans (by rw [show q w t b = 0 from he w h,zero_mul])
  · intro he; apply hu
    intro w h
    exact (hj' w h).trans (by rw [hw w h,show q w a b = 0 from he w h,mul_zero,zero_mul])
  · intro he; apply hu
    intro w h
    exact (hj' w h).trans (by rw [show q w b y = 0 from he w h,mul_zero])

lemma preBar (hr : Ranked G r) (h : Pre G t b) : Pre (bar G {t}) t b := by
  induction h with
  | same => exact .same
  | @step i j e p ih =>
    have hlt := lt_of_le_of_lt (e.le hr) (hr _ _ p)
    have ne : j ≠ t := fun h => (ne_of_lt hlt) (congrArg r h.symm)
    exact ih.step (by simpa [bar,ne] using p)

lemma noAnc (hr : Ranked G r) (h : ZeroQ (bar G {t}) t b) : ¬ Pre G t b :=
  fun e => sepPre (hr.sub (subB _ _)) h .same (preBar hr e)

lemma q_noAnc (hr : Ranked G r) (h : Good G w) (hi : ¬ Pre G t i) (hj : ¬ Pre G t j) :
    q (cut t w) i j = q w i j := by
  apply q_agree hr (h.cutG t) h (fun k => ¬Pre G t k)
    (fun _ hk _ hp hq => hk (hq.step hp)) _ i j hi hj
  intro k hk p
  unfold cut
  split
  · subst p
    exact (h.loc k t (fun e => hk (Pre.same.step e))).symm
  · rfl

/-- Now cut incoming edges of T. The nonzero AB and BY moments available
in the sink graph are still available here by isolating T completely. -/
lemma rootCI (hr : Ranked G r) (ta : t ≠ a) (tb : t ≠ b) (ty : t ≠ y) (ab : a ≠ b)
    (e : BasicEq G t y a b) (hc : ¬ ZeroQ (under G {t}) a b)
    (hz : ¬ ZeroQ (under G {t}) b y) :
    CI (bar G {t}) a t b ∧ ¬ ZeroQ (bar G {t}) a b := by
  have eb : BasicEq (bar G {t}) t y a b := fun w hw => e w (hw.up (subB _ _))
  have ord := basicOrd eb (fun w hw => by rw [bar_scale hw])
  obtain ⟨s,hs,last⟩ := lastRank hr t
  have nc : ¬ ZeroQ (bar G {t}) a b := by
    intro h
    apply hc
    intro w hw
    have z : q (scale t 0 w) a b = 0 := h _ ((hw.up (subU _ _)).barG t)
    rw [qsame hs hw ta.symm tb.symm (last a) (last b) zeroI] at z
    exact z
  refine ⟨?_,nc⟩
  rcases ordCases (hr.sub (subB _ _)) ord with f|f|f
  · exfalso
    apply hz
    intro w hw
    have z := f _ ((hw.up (subU _ _)).barG t)
    rw [qsame hs hw tb.symm ty.symm (last b) (last y) zeroI,
      qsym _ b t,root_before hs hw tb (last b),zero_mul] at z
    exact z
  · exact f
  · exact (nc (Kzero (hr.sub (subB _ _)) ta tb ab f)).elim

/-- Compare the sink and root identities in topological order. Scaling
the later of A and B rules out directed paths from T to either node. -/
lemma orderCI (hr : Ranked G r) (ta : t ≠ a) (tb : t ≠ b) (ab : a ≠ b)
    (e : CI (under G {t}) t b a) (h : ¬ ZeroQ (under G {t}) t b)
    (f : CI (bar G {t}) a t b) (nc : ¬ ZeroQ (bar G {t}) a b) :
    (¬ Pre G t b) ∧ (¬ Pre G t a) := by
  have hb := hr.sub (subB G t)
  have huv := hr.sub (subU G t)
  have zb : ZeroQ (bar G {t}) t b := by
    rcases le_total (r b) (r t) with l|l
    · intro w hw
      have hh := root_before hr (hw.up (subB _ _)) tb l
      rw [bar_scale hw] at hh
      exact hh
    rcases le_total (r b) (r a) with k|k
    · exfalso
      apply h
      intro w hw
      have hh := e _ (rootG hw a)
      rw [qsame huv hw ta ab.symm (l.trans k) k zeroI,qsym _ t a,
        root_before huv hw ta.symm (l.trans k),zero_mul] at hh
      exact hh
    · have z : ZeroQ (bar G {t}) a t := by
        intro w hw
        have hh := f _ (rootG hw b)
        rw [qsame hb hw ab tb k l zeroI,qsym _ a b,
          root_before hb hw ab.symm k,zero_mul] at hh
        exact hh
      exact (casesVan (aq hb t b) (aq hb a b) (fun w hw =>
        (mul_comm _ _).trans ((f w hw).symm.trans (z w hw)))).resolve_right nc
  have za : ZeroQ (bar G {t}) t a := by
    intro w hw
    change q w t a = 0
    rw [qsym, f w hw,show q w t b = 0 from zb w hw,mul_zero]
  exact ⟨noAnc hr zb,noAnc hr za⟩

/-- Split according to whether TY vanishes universally after cutting
outgoing edges of T. In the second case neither A nor B descends from T,
so the needed moments transfer back to the original graph. -/
lemma mainCases (hr : Ranked G r) (ta : t ≠ a) (tb : t ≠ b) (ty : t ≠ y) (ab : a ≠ b)
    (yb : y ≠ b) (e : BasicEq G t y a b) :
    (DSep (under G {t}) {t} {y} ∅ ∧ (DSep G {b} {y} {t} ∨ DSep G {a} {t} {b})) ∨
    (DSep G {t} {b} {a} ∧ t ∉ ancestors G {b} ∧ DSep (under G {t}) {t} {y} {b}) := by
  have hu := hr.sub (subU G t)
  by_cases z : ZeroQ (under G {t}) t y
  · have ds := zeroDS hu z
    have ord : OrdEq G t y a b := by
      apply basicOrd e
      intro w hw
      rw [splitQ hr hw t y ty.symm,show q (cut t w) t y = 0 from z _ (hw.underG t),zero_add]
    rcases ordCases hr ord with f|f|f
    · exact .inl ⟨ds,.inl (f.ds hr tb.symm ty.symm)⟩
    · exact .inl ⟨ds,.inr (f.ds hr ab tb)⟩
    have c := Kzero hr ta tb ab f
    have alt : ZeroQ G t b ∨ ZeroQ G t a := by
      apply casesVan (aq hr t b) (aq hr t a)
      intro w hw
      have h : Kk (q w t a) (q w t b) (q w a b) = 0 := f w hw
      simp [Kk,show q w a b = 0 from c w hw] at h
      exact mul_eq_zero.mpr h
    rcases alt with b0|a0
    · right
      have wci : CI G t b a := by
        intro w hw
        rw [qsym w b a, show q w a b = 0 from c w hw,mul_zero]
        exact b0 w hw
      have jci : CI (under G {t}) t y b := by
        intro w hw
        rw [show q w t b = 0 from b0 w (hw.up (subU _ _)),zero_mul]
        exact z w hw
      exact ⟨wci.ds hr ta ab.symm,fun h =>
        noAnc hr (t := t) (b := b) (fun w hw => b0 w (hw.up (subB _ _))) (preAnc h),jci.ds hu tb yb⟩
    · have v : CI G a t b := by
        intro w hw
        rw [qsym w a t,show q w a b = 0 from c w hw,zero_mul]
        exact a0 w hw
      exact .inl ⟨ds,.inr (v.ds hr ab tb)⟩
  · right
    obtain ⟨wc,jc,hb,hc,hz⟩ := sinkCases hr ta tb ty ab e z
    obtain ⟨rc,nc⟩ := rootCI hr ta tb ty ab e hc hz
    obtain ⟨nb,na⟩ := orderCI hr ta tb ab wc hb rc nc
    have wci : CI G t b a := by
      intro w hw
      have h := wc _ (hw.underG t)
      rw [q_noAnc hr hw nb na] at h
      have zb (i : Fin n) (hi : ¬Pre G t i) : q (scale t 0 w) t i = 0 := by
        by_contra hne
        obtain ⟨k,hk,hi'⟩ := preQ (hr.sub (subB G t)) (hw.barG t) t i hne
        have ek : k = t := by
          cases hk with
          | same => rfl
          | step _ p => simp [bar] at p
        subst k
        apply hi
        clear hne hi
        induction hi' with
        | same => exact .same
        | step _ p ih => exact ih.step (subB G t _ p)
      rw [splitQ hr hw t b tb.symm,splitQ hr hw t a ta.symm,zb b nb,zb a na,add_zero,add_zero]
      exact h
    exact ⟨wci.ds hr ta ab.symm,fun h => nb (preAnc h),jc.ds hu tb yb⟩

theorem necessary : Formula.Necessary F C := by
  intro n G hG s hs hv
  obtain ⟨r,hr⟩ := hG
  have e : BasicEq G (s 0) (s 1) (s 2) (s 3) := fun _ hw => evalToEq hr hw hs hv
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,
    insert_empty_eq]
  exact mainCases hr (hs.ne (by decide)) (hs.ne (by decide)) (hs.ne (by decide))
    (hs.ne (by decide)) (hs.ne (by decide)) e

end

end IdTheory.Discovered.Shape33

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape33.F IdTheory.Discovered.Shape33.C :=
  IdTheory.Discovered.Shape33.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape33.F IdTheory.Discovered.Shape33.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape33.necessary

#print axioms IdTheory.Discovered.Shape33.necessary
