import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape29

open IdTheory Finset

/-- The shape: (sum_{a} P(a | t) ((sum_{b} P(b) P(t | a, b) P(y | b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 {0}) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({Y} ⊥ {B} | {T} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {A} | {B} in G))) ∨ (({T} ⊥ {B} | {A} in G) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ¬(T ∈ An(B) in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [1] [3] [0]) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [2] [3])))) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.not (.anc ⟨[], []⟩ 0 3)))))
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/- The test family uses signs in {1, -1}. Each conditional mean is a linear
combination of the parent signs. Nonnegative weights with row sums below
one ensure positivity, even when some edges are disabled. We only need
validity at the assignment where all signs equal one. -/
structure W (ι : Type) [Fintype ι] where
  e : ι → ι → ℝ
  nn : ∀ i j, 0 ≤ e i j
  sm : ∀ i, ∑ j, e i j < 1

abbrev X (ι : Type) := ι → Fin 2
def s (v : Fin 2) : ℝ := if v = 0 then 1 else -1
@[simp] lemma s0 : s 0 = 1 := by simp [s]
@[simp] lemma s1 : s 1 = -1 := by simp [s]
@[simp] lemma ss (v : Fin 2) : s v * s v = 1 := by unfold s; split <;> norm_num

def mu (G : Graph ι) (w : W ι) (i : ι) (x : X ι) :=
  ∑ j ∈ G i, w.e i j * s (x j)
def M (G : Graph ι) (w : W ι) : Model G (fun _ => Fin 2) where
  cpt i x v := (1 + mu G w i x * s v) / 2
  local_ i x y h := by
    have : mu G w i x = mu G w i y :=
      sum_congr rfl fun j hj => by rw [h j hj]
    rw [this]
  norm i x := by rw [Fin.sum_univ_two, s0, s1]; ring
  pos i x v := by
    have h : -(∑ j ∈ G i, w.e i j) ≤ mu G w i x * s v := by
      rw [mu, sum_mul, ← sum_neg_distrib]
      apply sum_le_sum
      intro j _
      have := w.nn i j
      unfold s
      split_ifs <;> linarith
    have h' := lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg
      (subset_univ (G i)) (fun j _ _ => w.nn i j)) (w.sm i)
    linarith

abbrev OrdG (G : Graph ι) (r : ι → ℕ) := ∀ i, ∀ j ∈ G i, r j < r i

variable {G : Graph ι} {r : ι → ℕ}

/- Sum over a latest node in U. When it is i, its centered sign averages
to zero. Otherwise its table sums to one. The function g can read all
strictly earlier nodes. -/
lemma residual (hr : OrdG G r) (w : W ι) (U : Finset ι) (x : X ι)
    (i : ι) (hi : i ∈ U) (g : X ι → ℝ)
    (hg : ∀ (z : X ι) m (v : Fin 2), r i ≤ r m → g (Function.update z m v) = g z) :
    ∑ z ∈ off U x, (∏ j ∈ U, (M G w).cpt j z (z j)) *
      ((s (z i) - mu G w i z) * g z) = 0 := by
  induction U using Finset.strongInduction with
  | H U ih =>
    obtain ⟨m,hm,hmax⟩ := U.exists_max_image r ⟨i,hi⟩
    have hμ (j) (hj : j ∈ U) (z : X ι) v :
        mu G w j (Function.update z m v) = mu G w j z := by
      apply sum_congr rfl
      intro k hk
      rw [Function.update_of_ne (show k ≠ m from fun e => ne_of_lt ((hr j k hk).trans_le (hmax j hj)) (congrArg r e))]
    have hp (z : X ι) (v : Fin 2) :
        (∏ j ∈ U, (M G w).cpt j (Function.update z m v) (Function.update z m v j)) =
        (M G w).cpt m z v * ∏ j ∈ U.erase m, (M G w).cpt j z (z j) := by
      rw [← mul_prod_erase _ _ hm]
      simp only [M, Function.update_self, hμ m hm]
      congr 1
      apply prod_congr rfl
      intro j hj
      rw [hμ j (mem_of_mem_erase hj), Function.update_of_ne (ne_of_mem_erase hj)]
    rw [show off U x = off (insert m (U.erase m)) x by rw [insert_erase hm],
      sum_off_insert (notMem_erase m U)]
    simp only [hp, hμ i hi, fun z v => hg z m v (hmax i hi)]
    by_cases he : i = m
    · subst m
      apply sum_eq_zero
      intro z _
      rw [Fin.sum_univ_two]
      simp only [Function.update_self, M, s0, s1]
      ring
    · refine Eq.trans ?_ (ih _ (erase_ssubset hm) (mem_erase.mpr ⟨he, hi⟩))
      apply sum_congr rfl
      intro z _
      simp only [Function.update_of_ne he, ← sum_mul, (M G w).norm m z, one_mul]

/- c is the observational sign correlation. d is the mean sign after
setting the treatment sign to one. The recurrences cr and dr below
compute both using only incoming edges. -/
def c (G : Graph ι) (w : W ι) (i j : ι) :=
  ∑ z : X ι, (M G w).joint z * (s (z i) * s (z j))
def d (G : Graph ι) (w : W ι) (t i : ι) :=
  ∑ z : X ι, (M G w).doJoint {t} (fun _ => 0) z * s (z i)

lemma ms (hr : OrdG G r) (w : W ι) : ∑ z, (M G w).joint z = 1 := by
  rw [← Model.doJoint_empty _ (fun _ => 0), Model.sum_doJoint _ ⟨r,hr⟩]

lemma cs (G : Graph ι) (w : W ι) (i j : ι) : c G w i j = c G w j i := by
  unfold c
  exact sum_congr rfl fun z _ => by rw [mul_comm (s (z i))]
lemma cd (hr : OrdG G r) (w : W ι) (i : ι) : c G w i i = 1 := by
  simp only [c, ss, mul_one, ms hr]
lemma dd (hr : OrdG G r) (w : W ι) (t : ι) : d G w t t = 1 := by
  refine Eq.trans ?_ ((M G w).sum_doJoint ⟨r,hr⟩ {t} (fun _ => 0))
  apply sum_congr rfl
  intro z _
  by_cases h : z t = 0 <;> simp [h, Model.doJoint]

lemma cr (hr : OrdG G r) (w : W ι) {i j : ι} (hne : i ≠ j) (h : r j ≤ r i) :
    c G w i j = ∑ k ∈ G i, w.e i k * c G w k j := by
  have he := residual (r := fun l => 2 * r l + if l = i then 1 else 0)
    (G := G) (by
      intro l k hk
      have := hr l k hk
      dsimp; split_ifs <;> omega) w univ (fun _ => 0) i (mem_univ _) (fun z => s (z j))
    (by
      intro z m v hm
      rw [Function.update_of_ne (show j ≠ m by
        rintro rfl
        simp [Ne.symm hne] at hm
        omega)])
  rw [show off univ (fun _ : ι => (0 : Fin 2)) = univ by ext; simp [off]] at he
  simp only [sub_mul, mul_sub, sum_sub_distrib] at he
  refine (sub_eq_zero.mp he).trans ?_
  unfold mu c Model.joint
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun z _ => by ring

lemma dr (hr : OrdG G r) (w : W ι) {t i : ι} (hne : i ≠ t) :
    d G w t i = ∑ k ∈ G i, w.e i k * d G w t k := by
  have he := residual hr w (univ \ {t}) (fun _ => 0) i (by simp [hne])
    (fun _ => 1) (by intros; rfl)
  have eq : ∑ z : X ι, (M G w).doJoint {t} (fun _ => 0) z *
      (s (z i) - mu G w i z) = 0 := by
    simp only [mul_one] at he
    unfold off at he
    rw [sum_filter] at he
    refine Eq.trans ?_ he
    apply sum_congr rfl
    intro z _
    simp only [Model.doJoint, ite_mul, zero_mul, mem_sdiff, mem_univ, true_and, not_not]
  simp only [mul_sub, sum_sub_distrib] at eq
  refine (sub_eq_zero.mp eq).trans ?_
  unfold mu d
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun z _ => by ring

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/- Polynomial identities on the weight space. HP represents a univariate
polynomial in Horner form. We use finiteness of the roots to extend
identities from the open unit interval. -/
inductive HP : ℕ → (ℝ → ℝ) → Prop
| const (a : ℝ) : HP 0 (fun _ => a)
| step {n f} (a : ℝ) : HP n f → HP (n+1) (fun z => a + z * f z)

def P (f : ℝ → ℝ) := ∃ n, HP n f
variable {f g : ℝ → ℝ}
lemma pc (a : ℝ) : P (fun _ => a) := ⟨_,.const _⟩
lemma ps (a : ℝ) (h : P f) : P (fun z => a + z * f z) :=
  let ⟨_,h⟩ := h
  ⟨_, .step a h⟩
lemma px : P (fun z => z) := by simpa using ps 0 (pc 1)

lemma HP.lin {n} (h : HP n f) (a b : ℝ) : HP n (fun z => a + b * f z) := by
  induction h generalizing a b with
  | const => exact .const _
  | @step n g k _ ih =>
    convert HP.step (a + b*k) (ih 0 b) using 1
    funext z
    ring

lemma pa (hf : P f) (hg : P g) : P (fun z => f z + g z) := by
  obtain ⟨n,h⟩ := hf
  obtain ⟨m,k⟩ := hg
  induction h generalizing m g with
  | const a => exact ⟨_,by simpa using k.lin a 1⟩
  | @step n f a h ih =>
    cases k with
    | const b =>
      convert ps (a+b) ⟨_,h⟩ using 1
      funext z; ring
    | @step m g b k =>
      convert ps (a+b) (ih _ k) using 1
      funext z; ring

lemma pm (hf : P f) (hg : P g) : P (fun z => f z * g z) := by
  obtain ⟨n,h⟩ := hf
  obtain ⟨m,k⟩ := hg
  induction h with
  | const a => exact ⟨_,by simpa using k.lin 0 a⟩
  | @step n f a h ih =>
    have p : P (fun z => a * g z) := ⟨_,by simpa using k.lin 0 a⟩
    convert pa p (ps 0 ih) using 1
    funext z; ring

lemma pb (hf : P f) (hg : P g) : P (fun z => f z - g z) := by
  simpa [sub_eq_add_neg] using pa hf (pm (pc (-1)) hg)
lemma pp (hf : P f) : P (fun z => f z ^ 2) := by simpa [sq] using pm hf hf

lemma HP.quot {n} (h : HP (n+1) f) (x : ℝ) :
    ∃ g, HP n g ∧ ∀ z, f z - f x = (z-x)*g z := by
  induction n generalizing f with
  | zero =>
    cases h with
    | step a h =>
      cases h with
      | const b => exact ⟨_,.const b,fun z => by ring⟩
  | succ n ih =>
    cases h with
    | @step _ g a h =>
      obtain ⟨k,hk,e⟩ := ih h
      refine ⟨_,.step (g x) hk,fun z => ?_⟩
      dsimp; rw [show g z = (z-x)*k z + g x by linarith [e z]]
      ring

lemma zeros (h : P f) (ne : ∃ x, f x ≠ 0) : ∃ S : Finset ℝ, ∀ z, f z = 0 → z ∈ S := by
  obtain ⟨n,h⟩ := h
  induction n generalizing f with
  | zero =>
    cases h
    exact ⟨∅,fun _ hz => (ne.choose_spec hz).elim⟩
  | succ n ih =>
    by_cases hx : ∃ x, f x = 0
    · obtain ⟨x,hx⟩ := hx
      obtain ⟨g,hg,e⟩ := h.quot x
      obtain ⟨y,hy⟩ := ne
      obtain ⟨S,hS⟩ := ih (f := g) ⟨y,fun h' => by
        have := e y; rw [hx,h',mul_zero,sub_zero] at this; contradiction⟩ hg
      refine ⟨insert x S,fun z hz => mem_insert.mpr ?_⟩
      have hh := e z
      rw [hx,hz,sub_zero,eq_comm,mul_eq_zero,sub_eq_zero] at hh
      exact hh.imp_right (hS z)
    · exact ⟨∅,fun z hz => (hx ⟨z,hz⟩).elim⟩

def I (z : ℝ) := 0 < z ∧ z < 1
lemma fresh (S : Finset ℝ) : ∃ z, I z ∧ z ∉ S := by
  let U := insert (1:ℝ) (S.filter (0 < ·))
  have h1 : 1 ∈ U := mem_insert_self _ _
  obtain ⟨m,hm,h⟩ := U.exists_min_image id ⟨1,h1⟩
  have hp : 0 < m := by
    rcases mem_insert.mp hm with h|h
    · rw [h]; norm_num
    · exact (mem_filter.mp h).2
  have hu : m ≤ 1 := h 1 h1
  refine ⟨m/2,⟨by linarith,by linarith⟩,fun hz => ?_⟩
  have : m ≤ m/2 := h _ (mem_insert_of_mem (mem_filter.mpr ⟨hz,by linarith⟩))
  linarith

lemma extendP (hf : P f) (hg : P g) (h : ∀ z, I z → f z = g z) :
    ∀ z, f z = g z := by
  intro z
  by_contra ne
  obtain ⟨S,hS⟩ := zeros (pb hf hg) ⟨z,sub_ne_zero.mpr ne⟩
  obtain ⟨u,hu,h'⟩ := fresh S
  exact h' (hS u (sub_eq_zero.mpr (h u hu)))

/- A linear remainder divisible by z² - R vanishes, even for R < 0.
Specializing at zero and dividing by z reduces the Horner length. -/
lemma remP (hf : P f) (R a b : ℝ)
    (h : ∀ z, I z → (z^2-R)*f z = a+z*b) : a = 0 ∧ b = 0 := by
  obtain ⟨n,hf⟩ := hf
  induction hf generalizing a b with
  | const c =>
    have e := extendP (pm (pb (pp px) (pc R)) (pc c)) (ps a (pc b)) h
    have hc : c = 0 := by linarith [e 0,e 1,e (-1)]
    subst c; constructor <;> linarith [e 0,e 1]
  | @step n f c hf ih =>
    have e := extendP (pm (pb (pp px) (pc R)) (ps c ⟨_,hf⟩)) (ps a (pc b)) h 0
    simp only [zero_mul, add_zero] at e
    obtain ⟨h1,h2⟩ := ih b (-c) (by
      intro z hz
      apply mul_left_cancel₀ hz.1.ne'
      linarith only [e,h z hz])
    subst b
    exact ⟨by rw [neg_eq_zero.mp h2] at e; linarith, rfl⟩

inductive Reg : (W ι → ℝ) → Prop
| const (a : ℝ) : Reg (fun _ => a)
| edge (i j : ι) : Reg (fun w => w.e i j)
| add {f g : W ι → ℝ} : Reg f → Reg g → Reg (fun w => f w + g w)
| mul {f g : W ι → ℝ} : Reg f → Reg g → Reg (fun w => f w * g w)

omit [DecidableEq ι] in
lemma Reg.sub {u v : W ι → ℝ} (h : Reg u) (k : Reg v) :
    Reg (fun w => u w - v w) := by
  simpa [sub_eq_add_neg] using h.add ((Reg.const (-1)).mul k)
omit [DecidableEq ι] in
lemma Reg.sq {u : W ι → ℝ} (h : Reg u) : Reg (fun w => u w ^ 2) := by
  simpa [pow_two] using h.mul h
lemma Reg.sum (S : Finset ι) (u : ι → W ι → ℝ) (h : ∀ i ∈ S, Reg (u i)) :
    Reg (fun w => ∑ i ∈ S, u i w) := by
  induction S using Finset.induction_on with
  | empty => simpa using (Reg.const (ι := ι) 0)
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

def mix (w v : W ι) (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) : W ι where
  e i j := (1-z)*w.e i j + z*v.e i j
  nn i j := add_nonneg (mul_nonneg (sub_nonneg.mpr hz.2) (w.nn ..)) (mul_nonneg hz.1 (v.nn ..))
  sm i := by
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    rcases hz.1.eq_or_lt with e|e
    · simp [← e, w.sm]
    · nlinarith only [mul_le_mul_of_nonneg_left (w.sm i).le (sub_nonneg.mpr hz.2),
        mul_lt_mul_of_pos_left (v.sm i) e]

omit [DecidableEq ι] in
lemma Reg.line {u : W ι → ℝ} (h : Reg u) (w v : W ι) :
    ∃ f, P f ∧ ∀ z hz, u (mix w v z hz) = f z := by
  induction h with
  | const a => exact ⟨_,pc a,fun _ _ => rfl⟩
  | edge i j => exact ⟨_,pa (pm (pb (pc 1) px) (pc (w.e i j))) (pm px (pc (v.e i j))),
      fun _ _ => rfl⟩
  | add _ _ h k | mul _ _ h k =>
    obtain ⟨f,hf,e⟩ := h
    obtain ⟨g,hg,d⟩ := k
    first
    | exact ⟨_,pa hf hg,fun z hz => congrArg₂ (· + ·) (e z hz) (d z hz)⟩
    | exact ⟨_,pm hf hg,fun z hz => congrArg₂ (· * ·) (e z hz) (d z hz)⟩

/- A product that vanishes for all admissible weights has an identically
zero factor. Otherwise the line between two witnesses would be covered
by the two finite sets of roots. -/
def Z (u : W ι → ℝ) := ∀ w, u w = 0
omit [DecidableEq ι] in
lemma splitZ {u v : W ι → ℝ} (hu : Reg u) (hv : Reg v)
    (h : ∀ w, u w * v w = 0) : Z u ∨ Z v := by
  by_cases a : Z u
  · exact .inl a
  right
  intro y
  by_contra b
  obtain ⟨x,hx⟩ := not_forall.mp a
  obtain ⟨f,hf,e⟩ := hu.line x y
  obtain ⟨g,hg,d⟩ := hv.line x y
  have h0 : mix x y 0 (by constructor <;> norm_num) = x := by
    cases x; simp [mix]
  have h1 : mix x y 1 (by constructor <;> norm_num) = y := by
    cases y; simp [mix]
  obtain ⟨S,hS⟩ := zeros hf ⟨0,by rw [← e _ (by constructor <;> norm_num), h0]; exact hx⟩
  obtain ⟨T,hT⟩ := zeros hg ⟨1,by rw [← d _ (by constructor <;> norm_num), h1]; exact b⟩
  obtain ⟨z,hz,h'⟩ := fresh (S ∪ T)
  have k := h (mix x y z ⟨hz.1.le,hz.2.le⟩)
  rw [e,d,mul_eq_zero] at k
  exact h' (mem_union.mpr (k.imp (hS z) (hT z)))

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {r : ι → ℕ}

/- Global sign reversal preserves the joint law. Adding the reversed
sum cancels odd moments, so pair correlations determine all the
marginals in the formula. -/
def rev (z : X ι) : X ι := fun i => if z i = 0 then 1 else 0
omit [Fintype ι] [DecidableEq ι] in
lemma revs (z : X ι) (i) : s (rev z i) = -s (z i) := by
  unfold rev; split <;> simp_all [s]

lemma flipSum (G : Graph ι) (w : W ι) (f : X ι → ℝ) :
    ∑ z : X ι, (M G w).joint z * f z =
      ∑ z : X ι, (M G w).joint z * f (rev z) := by
  have hi (z : X ι) : rev (rev z) = z := by
    funext i; unfold rev
    have h : z i = 0 ∨ z i = 1 := by omega
    rcases h with h|h <;> simp [h]
  refine (sum_nbij' rev rev (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
    (fun z _ => hi z) (fun z _ => hi z) ?_).symm
  intro z _
  have hu (i : ι) : mu G w i (rev z) = -mu G w i z := by
    simp [mu,revs,sum_neg_distrib]
  simp only [Model.joint,M,hu,revs,neg_mul_neg]

lemma indS (a b : Fin 2) :
    (if a = b then (1:ℝ) else 0) = (1 + s a * s b)/2 := by
  have ha : a = 0 ∨ a = 1 := by omega
  have hb : b = 0 ∨ b = 1 := by omega
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> norm_num [ha,hb]

lemma m1 (hr : OrdG G r) (w : W ι) (i) (x : X ι) :
    marg (M G w).joint {i} x = 1/2 := by
  simp only [marg,sum_filter,mem_singleton,forall_eq]
  have e : ∀ z : X ι, (if z i = x i then (M G w).joint z else 0) =
      (M G w).joint z * ((1 + s (z i)*s (x i))/2) := fun z => by rw [← indS]; simp
  simp only [e]
  have hflip := flipSum G w (fun z => (1 + s (z i)*s (x i))/2)
  simp only [revs] at hflip
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs => rhs; rw [hflip]
  rw [← sum_add_distrib, show (2:ℝ)*(1/2) = 1 by norm_num]
  conv_rhs => rw [← ms hr w]
  exact sum_congr rfl fun z _ => by ring

lemma m2 (hr : OrdG G r) (w : W ι) (i j) (x : X ι) :
    marg (M G w).joint {i,j} x = (1 + c G w i j * s (x i)*s (x j))/4 := by
  let f := fun z : X ι => (if z i = x i then (1:ℝ) else 0)*(if z j = x j then (1:ℝ) else 0)
  have em : marg (M G w).joint {i,j} x = ∑ z, (M G w).joint z * f z := by
    rw [marg,sum_filter]
    apply sum_congr rfl
    intro z _
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,f]
    split_ifs <;> simp_all
  rw [em]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs => rhs; rw [flipSum]
  rw [← sum_add_distrib,c,← ms hr w,sum_mul,sum_mul,← sum_add_distrib,sum_div,mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [f,indS,revs]
  ring

lemma m3 (hr : OrdG G r) (w : W ι) (i j k) (x : X ι) :
    marg (M G w).joint {i,j,k} x =
      (1 + c G w i j * s (x i)*s (x j) + c G w i k * s (x i)*s (x k)
        + c G w j k * s (x j)*s (x k))/8 := by
  let f := fun z : X ι => (if z i = x i then (1:ℝ) else 0)*(if z j = x j then (1:ℝ) else 0)*
    (if z k = x k then (1:ℝ) else 0)
  have em : marg (M G w).joint {i,j,k} x = ∑ z, (M G w).joint z * f z := by
    rw [marg,sum_filter]
    apply sum_congr rfl
    intro z _
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq,f]
    split_ifs <;> simp_all
  rw [em]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [two_mul]
  conv_lhs => rhs; rw [flipSum]
  simp only [c,← ms hr w,← sum_add_distrib,sum_mul,sum_div,mul_sum]
  apply sum_congr rfl
  intro z _
  simp only [f,indS,revs]
  ring

lemma jpos (G : Graph ι) (w : W ι) (S) (x : X ι) :
    0 < marg (M G w).joint S x := by
  have h (z : X ι) : 0 < (M G w).joint z := prod_pos fun i _ => (M G w).pos i z _
  exact marg_pos (fun z => (h z).le) S (h x)

lemma clt (hr : OrdG G r) (w : W ι) {i j : ι} (hne : i ≠ j) : c G w i j < 1 := by
  have h := jpos G w {i,j} (fun k => if k = j then 1 else 0)
  rw [m2 hr] at h
  simp [hne] at h; linarith

lemma effectD (hr : OrdG G r) (w : W ι) (t y) :
    (M G w).effect t y (fun _ => 0) = (1 + d G w t y)/2 := by
  rw [Model.effect,marg,sum_filter,d,← (M G w).sum_doJoint ⟨r,hr⟩ {t} (fun _ => 0),
    ← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro z _
  simp only [mem_singleton,forall_eq,s]
  split <;> ring

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {r : ι → ℕ}

lemma cpos (hr : OrdG G r) (w : W ι) {i j : ι} (h : i ≠ j) :
    0 < 1 - c G w i j ^ 2 := by
  have e := jpos G w {i,j} (fun _ => 0)
  rw [m2 hr] at e
  simp only [s0,mul_one] at e
  nlinarith [mul_pos (show 0 < 1 + c G w i j by linarith) (sub_pos.mpr (clt hr w h))]

def K (p q r x y : ℝ) := (1-r^2 + x*(p-q*r) + y*(q-p*r))/(2*(1-r^2))

lemma condK (hr : OrdG G r) (w : W ι) (i j k : ι) (h : j ≠ k) (x : X ι)
    (hx : x i = 0) :
    cond (M G w).joint {i} {j,k} x =
    K (c G w i j) (c G w i k) (c G w j k) (s (x j)) (s (x k)) := by
  have hp := jpos G w {j,k} x
  rw [m2 hr] at hp
  rw [cond,singleton_union,m3 hr,m2 hr,hx,s0,K,
    div_eq_div_iff hp.ne' (mul_pos (by norm_num) (cpos hr w h)).ne']
  generalize x j = v, x k = u
  have a : v = 0 ∨ v = 1 := by omega
  have b : u = 0 ∨ u = 1 := by omega
  rcases a with a|a <;> rcases b with b|b <;> simp only [a,b,s0,s1] <;> ring

def row (p q r l h x : ℝ) :=
  (1/2 * (K p q r x 1 * K l h q 1 1) + 1/2 * (K p q r x (-1) * K l h q 1 (-1))) /
  (1/2 * K p q r x 1 + 1/2 * K p q r x (-1))

lemma redRow (p q r l h x : ℝ) (hr : 0 < 1-r^2) (hq : 0 < 1-q^2)
    (a : 0 < K p q r x 1) (b : 0 < K p q r x (-1)) :
    0 < 1-r^2+x*(p-q*r) ∧
    row p q r l h x =
    ((1-q^2+(l-h*q))*(1-r^2+x*(p-q*r)) + (h-l*q)*(q-p*r)) /
      (2*(1-q^2)*(1-r^2+x*(p-q*r))) := by
  have hD : 0 < 2*(1-r^2) := mul_pos (by norm_num) hr
  have hQ : 0 < 2*(1-q^2) := mul_pos (by norm_num) hq
  unfold K at a b
  have ht : 0 < 1-r^2+x*(p-q*r) := by
    linarith [(lt_div_iff₀ hD).mp a,(lt_div_iff₀ hD).mp b]
  refine ⟨ht,?_⟩
  have half : (0:ℝ) < 1/2 := by norm_num
  unfold row K
  rw [div_eq_div_iff (add_pos (mul_pos half a) (mul_pos half b)).ne' (mul_pos hQ ht).ne']
  rw [div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    div_mul_div_comm,div_mul_div_comm,← add_div,← add_div,div_mul_eq_mul_div,
    mul_comm _ (_ / _),div_mul_eq_mul_div]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  ring

/- Write p, q, r for the TA, TB, AB correlations and l, h for YT, YB.
After summing out Y in the denominator and clearing positive factors,
validity forces this identity, with d the interventional mean sign. -/
def Eqn (p q r l h d : ℝ) :=
  (l-d)*(1-q^2)*((1-r^2)^2-(p-q*r)^2) =
    (h-l*q)*(p-q*r)*r*(1-r^2-p^2+q^2)

lemma red (p q r l h d : ℝ) (hr : 0 < 1-r^2) (hq : 0 < 1-q^2)
    (hp : ∀ x : Fin 2, ∀ y : Fin 2, 0 < K p q r (s x) (s y))
    (e : (1+p*1)/2 * row p q r l h 1 + (1+p*(-1))/2 * row p q r l h (-1) =
      (1+d)/2) : Eqn p q r l h d := by
  have ha := hp 0 0
  have hb := hp 0 1
  have hc := hp 1 0
  have hd := hp 1 1
  simp only [s0,s1] at ha hb hc hd
  obtain ⟨a,ea⟩ := redRow p q r l h 1 hr hq ha hb
  obtain ⟨b,eb⟩ := redRow p q r l h (-1) hr hq hc hd
  rw [ea,eb,div_mul_div_comm,div_mul_div_comm,div_add_div _ _ (by positivity)
    (by positivity),div_eq_div_iff (by positivity) (by norm_num)] at e
  unfold Eqn
  apply mul_left_cancel₀ hq.ne'
  linarith only [e]

lemma singleSum (x : X ι) (i) (f : X ι → ℝ) :
    ∑ z ∈ univ.filter (fun z : X ι => ∀ j ∉ ({i} : Finset ι), z j = x j), f z =
    ∑ u, f (Function.update x i u) := by
  change ∑ z ∈ off (insert i ∅) x, f z = _
  rw [sum_off_insert (notMem_empty i), off_empty,sum_singleton]

lemma denom (G : Graph ι) (w : W ι) (t y a b : ι) (yt : y ≠ t) (ya : y ≠ a) (yb : y ≠ b) (x : X ι) :
    ∑ z ∈ univ.filter (fun z : X ι => ∀ j ∉ ({y,b} : Finset ι), z j = x j),
      cond (M G w).joint {b} ∅ z * (cond (M G w).joint {t} {a,b} z *
        cond (M G w).joint {y} {t,b} z) =
    ∑ u : Fin 2, cond (M G w).joint {b} ∅ (Function.update x b u) *
      cond (M G w).joint {t} {a,b} (Function.update x b u) := by
  change ∑ z ∈ off (insert y {b}) x, _ = _
  rw [sum_off_insert (by simp [yb])]
  unfold off
  rw [singleSum]
  apply sum_congr rfl
  intro u _
  generalize Function.update x b u = z
  have ec (v : Fin 2) (i : ι) (S : Finset ι) (hi : y ≠ i) (h : y ∉ S) :
      cond (M G w).joint {i} S (Function.update z y v) = cond (M G w).joint {i} S z := by
    apply cond_congr
    intro j hj
    exact Function.update_of_ne (by rintro rfl; simp [hi,h] at hj) _ _
  simp only [fun v => ec v b ∅ yb (by simp),fun v => ec v t {a,b} yt (by simp [ya,yb]),
    ← mul_sum, sum_cond_one _ (by simp [yt,yb] : y ∉ ({t,b} : Finset ι)) z (jpos G w _ z),mul_one]

def Law (G : Graph ι) (t y a b : ι) :=
  ∀ w, Eqn (c G w t a) (c G w t b) (c G w a b) (c G w y t) (c G w y b) (d G w t y)

lemma validLaw {n : ℕ} {G : Graph (Fin n)} {r : Fin n → ℕ} (hr : OrdG G r)
    (f : Fin 4 → Fin n) (hf : Function.Injective f)
    (hv : Formula.ValidAll G (F.map f) (f 0) (f 1)) :
    Law G (f 0) (f 1) (f 2) (f 3) := by
  intro w
  have ta : f 0 ≠ f 2 := hf.ne (by decide)
  have tb : f 0 ≠ f 3 := hf.ne (by decide)
  have ab : f 2 ≠ f 3 := hf.ne (by decide)
  have yt : f 1 ≠ f 0 := hf.ne (by decide)
  have ya : f 1 ≠ f 2 := hf.ne (by decide)
  have yb : f 1 ≠ f 3 := hf.ne (by decide)
  apply red _ _ _ _ _ _ (cpos hr w ab) (cpos hr w tb)
  · intro x y
    let z := Function.update (Function.update (fun _ : Fin n => (0 : Fin 2)) (f 2) x) (f 3) y
    have e := condK hr w (f 0) (f 2) (f 3) ab z (by simp [z,ta,tb])
    have h : 0 < cond (M G w).joint {f 0} {f 2,f 3} z :=
      div_pos (jpos ..) (jpos ..)
    rw [e] at h
    simpa only [z,Function.update_of_ne ab, Function.update_self] using h
  have h := hv (fun _ => 2) (M G w) (fun _ => 0)
  have ca (z : X (Fin n)) (hz : z (f 0) = 0) :
      cond (M G w).joint {f 2} {f 0} z = (1+c G w (f 0) (f 2)*s (z (f 2)))/2 := by
    rw [cond,singleton_union,m1 hr,m2 hr,cs _ _ (f 2),hz,s0]; ring
  have cb (z : X (Fin n)) : cond (M G w).joint {f 3} ∅ z = 1/2 := by
    rw [cond,union_empty,m1 hr,marg_empty,ms hr,div_one]
  simp only [F,Formula.map,image_insert,image_singleton,image_empty,Formula.eval_sum,
    Formula.eval_mul, Formula.eval_div, Formula.eval_prob, effectD hr] at h
  simp only [denom G w (f 0) (f 1) (f 2) (f 3) yt ya yb,singleSum,Fin.sum_univ_two] at h
  have ct := condK hr w (f 0) (f 2) (f 3) ab
  have cy := condK hr w (f 1) (f 0) (f 3) tb
  simp only [ca, cb, ct, cy, Function.update_of_ne ta,Function.update_of_ne tb,
    Function.update_of_ne ab,Function.update_of_ne ya,Function.update_of_ne yb,
    Function.update_self, s0,s1] at h
  exact h

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G H : Graph ι} {r : ι → ℕ} {i j t : ι}

/- For a symmetric property of a pair, recurse at the later endpoint.
The ranking may have ties. -/
omit [Fintype ι] in
lemma pairs (r : ι → ℕ) (p : ι → ι → Prop)
    (sym : ∀ i j, p i j → p j i) (dia : ∀ i, p i i)
    (step : ∀ i j, i ≠ j → r j ≤ r i → (∀ k, r k < r i → p k j) → p i j) (i j) :
    p i j := by
  suffices h : ∀ n i j, r i + r j < n → p i j from h _ _ _ (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i j h
    by_cases e : i = j
    · subst i; exact dia _
    rcases le_total (r j) (r i) with h'|h'
    · exact step i j e h' fun k hk => ih _ _ (by omega)
    · exact sym _ _ (step j i (Ne.symm e) h' fun k hk => ih _ _ (by omega))

omit [Fintype ι] [DecidableEq ι] in
lemma ordSub (hr : OrdG G r) (h : H.Sub G) : OrdG H r :=
  fun i j hj => hr i j (h i hj)
omit [Fintype ι] in
lemma usub (G : Graph ι) (S) : (under G S).Sub G := fun _ _ h => (mem_sdiff.mp h).1
omit [Fintype ι] in
lemma ou (hr : OrdG G r) (S) : OrdG (under G S) r := ordSub hr (usub G S)
omit [Fintype ι] in
lemma ob (hr : OrdG G r) (S) : OrdG (bar G S) r :=
  ordSub hr (fun i => by unfold bar; split <;> simp)

lemma cn (hr : OrdG G r) (w : W ι) (i j) : 0 ≤ c G w i j := by
  refine pairs r (fun i j => 0 ≤ c G w i j) (fun i j h => by rw [cs]; exact h)
    (fun i => by rw [cd hr]; norm_num) ?_ i j
  intro i j ne le ih
  rw [cr hr w ne le]
  exact sum_nonneg fun k hk => mul_nonneg (w.nn ..) (ih k (hr _ _ hk))

lemma dn (hr : OrdG G r) (w : W ι) (t i) : 0 ≤ d G w t i := by
  induction i using WellFounded.induction (measure r).wf with
  | h i ih =>
    by_cases hi : i = t
    · subst i; rw [dd hr]; norm_num
    rw [dr hr w hi]
    exact sum_nonneg fun k hk => mul_nonneg (w.nn ..) (ih k (hr _ _ hk))

lemma de (hr : OrdG G r) (w : W ι) (hi : i ≠ t) (hle : r i ≤ r t) :
    d G w t i = 0 := by
  induction i using WellFounded.induction (measure r).wf with
  | h i ih =>
    rw [dr hr w hi]
    apply sum_eq_zero
    intro k hk
    have h := hr i k hk
    rw [ih k h (fun e => (h.trans_le hle).ne (congrArg r e)) (h.le.trans hle), mul_zero]

lemma rc (hr : OrdG G r) (i j) : Reg (fun w => c G w i j) := by
  refine pairs r (fun i j => Reg (fun w => c G w i j))
    (fun i j h => by simpa only [fun w => cs G w j i] using h)
    (fun i => by simp only [cd hr]; exact Reg.const _) ?_ i j
  intro i j ne le ih
  simp only [fun w => cr hr w ne le]
  exact Reg.sum _ (fun k w => w.e i k * c G w k j) fun k hk =>
    (Reg.edge ..).mul (ih k (hr _ _ hk))

lemma rd (hr : OrdG G r) (t i) : Reg (fun w => d G w t i) := by
  induction i using WellFounded.induction (measure r).wf with
  | h i ih =>
    by_cases hi : i = t
    · subst i; simp only [dd hr]; exact Reg.const _
    simp only [fun w => dr hr w hi]
    exact Reg.sum _ (fun k w => w.e i k * d G w t k) fun k hk =>
      (Reg.edge ..).mul (ih k (hr _ _ hk))

/- Partial covariance of the signs of i and j given t. -/
def partC (G : Graph ι) (w : W ι) (i j t : ι) :=
  c G w i j - c G w i t * c G w j t
lemma rp (hr : OrdG G r) (i j t) : Reg (fun w => partC G w i j t) :=
  (rc hr i j).sub ((rc hr i t).mul (rc hr j t))
lemma psym (G : Graph ι) (w : W ι) (i j t) : partC G w i j t = partC G w j i t := by
  rw [partC,partC,cs _ _ i j,mul_comm]
lemma pr (hr : OrdG G r) (w : W ι) (hij : i ≠ j) (hit : i ≠ t)
    (hj : r j ≤ r i) (ht : r t ≤ r i) :
    partC G w i j t = ∑ k ∈ G i, w.e i k * partC G w k j t := by
  simp only [partC,cr hr w hij hj,cr hr w hit ht, sum_mul, mul_sub, sum_sub_distrib,mul_assoc]

def mask (w : W ι) (H : Graph ι) : W ι where
  e i j := if j ∈ H i then w.e i j else 0
  nn i j := by split <;> [exact w.nn ..;exact le_rfl]
  sm i := by
    refine lt_of_le_of_lt (sum_le_sum fun j _ => ?_) (w.sm i)
    split <;> [exact le_rfl; exact w.nn ..]

lemma maskC (hr : OrdG G r) (h : H.Sub G) (w : W ι) (i j) :
    c G (mask w H) i j = c H w i j := by
  refine pairs r (fun i j => c G (mask w H) i j = c H w i j)
    (fun i j e => by rw [cs,cs H]; exact e)
    (fun i => by rw [cd hr,cd (ordSub hr h)]) ?_ i j
  intro i j ne le ih
  rw [cr hr _ ne le,cr (ordSub hr h) _ ne le]
  symm
  refine sum_congr rfl (g := fun k => (mask w H).e i k * c G (mask w H) k j) ?_ |>.trans
    (sum_subset (h i) ?_)
  · intro k hk; rw [ih k (hr i k (h i hk))]; simp [mask,hk]
  · intro k _ hk; simp [mask,hk]

lemma maskP (hr : OrdG G r) (h : H.Sub G) (w : W ι) (i j t) :
    partC G (mask w H) i j t = partC H w i j t := by
  simp only [partC,maskC hr h]

lemma sameC (hr : OrdG G r) (hs : OrdG H r) (w v : W ι) (t : ι)
    (hg : ∀ i, i ≠ t → G i = H i) (hw : ∀ i, i ≠ t → w.e i = v.e i)
    (hi : i ≠ t) (hj : j ≠ t) (h : r i ≤ r t) (k : r j ≤ r t) :
    c G w i j = c H v i j := by
  revert hi hj h k
  refine pairs r (fun i j => i ≠ t → j ≠ t → r i ≤ r t → r j ≤ r t →
    c G w i j = c H v i j)
    (fun i j e a b u v' => by rw [cs,cs H v]; exact e b a v' u)
    (fun i _ _ _ _ => by rw [cd hr,cd hs]) ?_ i j
  intro i j ne le ih a b u v'
  rw [cr hr _ ne le,cr hs _ ne le, ← hg i a,hw i a]
  refine sum_congr rfl fun l hl => ?_
  have e := hr i l hl
  rw [ih l e (fun h => (e.trans_le u).ne (congrArg r h)) b (e.le.trans u) v']

lemma barC (hr : OrdG G r) (w : W ι) (t i) : c (bar G {t}) w i t = d G w t i := by
  induction i using WellFounded.induction (measure r).wf with
  | h i ih =>
    by_cases hi : i = t
    · subst i; rw [cd (ob hr _),dd hr]
    rcases le_total (r t) (r i) with a|a
    · rw [cr (ob hr _) _ hi a,dr hr w hi,show bar G {t} i = G i by simp [bar,hi]]
      exact sum_congr rfl fun k hk => by rw [ih k (hr _ _ hk)]
    · rw [de hr w hi a,cs,cr (ob hr _) _ (Ne.symm hi) a]
      simp [bar]

lemma earlyC (hr : OrdG G r) (w : W ι) (t i j) (a : r i ≤ r t) (b : r j ≤ r t) :
    c (under G {t}) w i j = c G w i j := by
  revert a b
  refine pairs r (fun i j => r i ≤ r t → r j ≤ r t → c (under G {t}) w i j = c G w i j)
    (fun _ _ e a b => by rw [cs,cs G]; exact e b a)
    (fun _ _ _ => by rw [cd (ou hr _), cd hr]) ?_ i j
  intro i j ne le ih a b
  have eq : under G {t} i = G i := by
    ext k; simp only [under,mem_sdiff,mem_singleton,and_iff_left_iff_imp]
    exact fun h e => ((hr _ _ h).trans_le a).ne (congrArg r e)
  rw [cr (ou hr _) _ ne le,cr hr w ne le,eq]
  exact sum_congr rfl fun l hl => by rw [ih l (hr _ _ hl) ((hr _ _ hl).le.trans a) b]

lemma underC (hr : OrdG G r) (w : W ι) (hi : i ≠ t) :
    c (under G {t}) w i t = c G w i t - d G w t i := by
  induction i using WellFounded.induction (measure r).wf with
  | h i ih =>
    rcases le_total (r t) (r i) with a|a
    · rw [cr (ou hr _) _ hi a,cr hr w hi a, dr hr w hi, ← sum_sub_distrib]
      refine (sum_congr rfl ?_).trans (sum_subset (usub G {t} i) ?_)
      · intro k hk
        obtain ⟨hk,hn⟩ := mem_sdiff.mp hk
        rw [ih k (hr _ _ hk) (by simpa using hn), mul_sub]
      · intro k hk hn
        have e : k = t := by simpa [under,hk] using hn
        rw [e,dd hr,cd hr,sub_self]
    · rw [earlyC hr w t i t a le_rfl, de hr w hi a, sub_zero]

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {r : ι → ℕ} {i j t x y : ι}

/- Recover the graphical conditions from the test family. When every
edge weight is positive, a common ancestor gives positive correlation. -/
inductive Path (G : Graph ι) : ι → ι → Prop
| refl (i : ι) : Path G i i
| up {i j k : ι} : i ∈ G j → Path G j k → Path G i k

omit [Fintype ι] [DecidableEq ι] in
lemma Path.le (hr : OrdG G r) (h : Path G i j) : r i ≤ r j := by
  induction h with
  | refl => exact le_rfl
  | up e _ ih => exact (hr _ _ e).le.trans ih

omit [Fintype ι] [DecidableEq ι] in
lemma Path.last (h : Path G i j) :
    i = j ∨ ∃ k ∈ G j, Path G i k := by
  induction h with
  | refl => exact .inl rfl
  | @up i m j e h ih =>
    rcases ih with he|⟨k,hk,h⟩
    · subst m; exact .inr ⟨i,e,.refl _⟩
    · exact .inr ⟨k,hk,.up e h⟩

def full (ι : Type) [Fintype ι] : W ι where
  e _ _ := 1 / ((Fintype.card ι : ℝ) + 1)
  nn _ _ := by positivity
  sm i := by
    rw [sum_const,card_univ,nsmul_eq_mul,← mul_div_assoc,div_lt_iff₀ (by positivity)]
    linarith
omit [DecidableEq ι] in
lemma fp (i j : ι) : 0 < (full ι).e i j := by unfold full; dsimp; positivity

lemma pathD (hr : OrdG G r) (h : Path G t i) : 0 < d G (full ι) t i := by
  induction i using WellFounded.induction (measure r).wf with
  | h i ih =>
    by_cases e : i = t
    · subst i; rw [dd hr]; norm_num
    obtain ⟨k,hk,hp⟩ := (h.last).resolve_left (Ne.symm e)
    rw [dr hr _ e]
    exact sum_pos' (fun l hl => mul_nonneg (fp ..).le (dn hr ..))
      ⟨k,hk,mul_pos (fp ..) (ih k (hr _ _ hk) hp)⟩

lemma pathC (hr : OrdG G r) (hi : Path G t i) (hj : Path G t j) :
    0 < c G (full ι) i j := by
  revert hi hj
  refine pairs r (fun i j => Path G t i → Path G t j → 0 < c G (full ι) i j)
    (fun i j h a b => by rw [cs]; exact h b a)
    (fun _ _ _ => by rw [cd hr]; norm_num) ?_ i j
  intro i j ne le ih a b
  rw [cr hr _ ne le]
  have ht : t ≠ i := by
    rintro rfl
    obtain ⟨k,hk,hp⟩ := (b.last).resolve_left ne
    exact (hr _ _ hk).not_ge (le.trans (hp.le hr))
  obtain ⟨k,hk,hp⟩ := (a.last).resolve_left ht
  exact sum_pos' (fun l hl => mul_nonneg (fp ..).le (cn hr ..))
    ⟨k,hk,mul_pos (fp ..) (ih k (hr _ _ hk) hp b)⟩

lemma ancPath (G : Graph ι) (S U : Finset ι) (h : U ⊆ S)
    (hi : i ∈ ancestors G S) : ∃ j ∈ S, Path (under G U) i j := by
  unfold ancestors at hi
  generalize Fintype.card ι = n at hi
  induction n generalizing i with
  | zero => exact ⟨i,hi,.refl _⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',addParents] at hi
    rcases mem_union.mp hi with he|he
    · exact ih he
    obtain ⟨_,k,hk,e⟩ := mem_filter.mp he
    by_cases ha : i ∈ U
    · exact ⟨i,h ha,.refl _⟩
    obtain ⟨j,hj,hp⟩ := ih hk
    exact ⟨j,hj,.up (mem_sdiff.mpr ⟨e,ha⟩) hp⟩

lemma reachColor {U A : Finset ι} (P : ι → Prop)
    (h : ∀ i j, i ∉ U → j ∉ U → moralAdj G A i j → (P i ↔ P j))
    (hne : ¬(P x ↔ P y)) :
    Disjoint ((addNeighbours G A U)^[Fintype.card ι] ({x} \ U)) ({y} \ U) := by
  have he : ∀ n i, i ∈ (addNeighbours G A U)^[n] ({x} \ U) → i ∉ U ∧ (P x ↔ P i) := by
    intro n
    induction n with
    | zero =>
      intro i hi
      obtain ⟨e,hn⟩ := mem_sdiff.mp hi
      rw [mem_singleton] at e
      exact ⟨hn,by rw [e]⟩
    | succ n ih =>
      intro j hj
      rw [Function.iterate_succ_apply',addNeighbours] at hj
      rcases mem_union.mp hj with e|e
      · exact ih j e
      obtain ⟨_,hj,i,hi,had⟩ := mem_filter.mp e
      obtain ⟨hn,hh⟩ := ih i hi
      exact ⟨hj,hh.trans (h i j hn hj had)⟩
  rw [Finset.disjoint_left]
  intro i hi hj
  have e := mem_singleton.mp (mem_sdiff.mp hj).1
  subst i
  exact hne (he _ y hi).2

/- Color a node by whether it reaches x after deleting outgoing edges
of U. In the ancestral graph every node reaches at least one terminal
in {x,y} ∪ U. The zero correlations exclude reaching both x and any
other terminal. Moral neighbors outside U therefore have the same color. -/
lemma graphSep (hr : OrdG G r) (U : Finset ι)
    (h : ∀ j ∈ insert y U, c (under G U) (full ι) x j = 0) :
    DSep G {x} {y} U := by
  let S := ({x} ∪ {y} ∪ U : Finset ι)
  let A := ancestors G S
  let P := fun i => Path (under G U) i x
  have no (i j) (hj : j ∈ insert y U) (p : P i) (q : Path (under G U) i j) : False :=
    (pathC (ou hr U) p q).ne' (h j hj)
  have edge (i j) (hi : i ∉ U) (hj : j ∈ A) (e : i ∈ G j) : P i ↔ P j := by
    have he : i ∈ under G U j := mem_sdiff.mpr ⟨e,hi⟩
    refine ⟨fun p => ?_,fun q => .up he q⟩
    obtain ⟨k,hk,q⟩ := ancPath G S U (by unfold S; exact subset_union_right) hj
    have : k = x ∨ k ∈ insert y U := by simpa [S, or_assoc, or_comm, or_left_comm] using hk
    rcases this with rfl|hk
    · exact q
    · exact (no i k hk p (.up he q)).elim
  have adj (i j) (hi : i ∉ U) (hj : j ∉ U) (ha : moralAdj G A i j) : P i ↔ P j := by
    obtain ⟨a,b,e|e|⟨k,hk,ei,ej⟩⟩ := ha
    · exact (edge j i hj a e).symm
    · exact edge i j hi b e
    · exact (edge i k hi hk ei).trans (edge j k hj hk ej).symm
  have ne : ¬ (P x ↔ P y) := fun e => no y y (mem_insert_self ..)
    (e.mp (.refl _)) (.refl _)
  refine ⟨reachColor P adj ne,?_⟩
  unfold DSepDir
  rw [union_comm ({y} : Finset ι)]
  exact reachColor P adj (fun h => ne h.symm)

lemma sep0 (hr : OrdG G r) (h : Z (fun w => c G w x y)) : DSep G {x} {y} ∅ := by
  apply graphSep hr
  simpa using h (full ι)

lemma sinkC (hr : OrdG G r) (w : W ι) (t : ι) (hs : ∀ j, t ∉ G j)
    (hx : x ≠ t) (hy : y ≠ t) : c (bar G {t}) w x y = c G w x y := by
  revert hx hy
  refine pairs r (fun x y => x ≠ t → y ≠ t → c (bar G {t}) w x y = c G w x y)
    (fun x y h a b => by rw [cs,cs G]; exact h b a)
    (fun i _ _ => by rw [cd hr,cd (ob hr _)]) ?_ x y
  intro i j ne le ih a b
  rw [cr (ob hr _) _ ne le,cr hr _ ne le,show bar G {t} i = G i by simp [bar,a]]
  exact sum_congr rfl fun k hk => by
    rw [ih k (hr _ _ hk) (by rintro rfl; exact hs i hk) b]

lemma sinkD (hr : OrdG G r) (w : W ι) (hs : ∀ j, t ∉ G j) (hx : x ≠ t) :
    d G w t x = 0 := by
  induction x using WellFounded.induction (measure r).wf with
  | h i ih =>
    rw [dr hr _ hx]
    exact sum_eq_zero fun k hk => by
      rw [ih k (hr _ _ hk) (by rintro rfl; exact hs i hk),mul_zero]

/- For a singleton conditioning set, first make t a sink. Removing its
incoming edges now preserves the x,y correlation. This yields zero
correlation between x and y, then between t and at least one endpoint. -/
lemma sep1 (hr : OrdG G r) (hx : x ≠ t) (hy : y ≠ t)
    (h : Z (fun w => partC G w x y t)) : DSep G {x} {y} {t} := by
  let H := under G {t}
  have hs : ∀ j, t ∉ H j := by simp [H,under]
  have ho : OrdG H r := ou hr _
  have he (w) : partC H w x y t = 0 := by
    rw [← maskP hr (usub G {t})]; exact h _
  have hz (w) : c H w x y = 0 := by
    have hh := he (mask w (bar H {t}))
    rw [maskP ho (show (bar H {t}).Sub H from fun i => by unfold bar; split <;> simp),
      partC,sinkC ho _ t hs hx hy,barC ho,sinkD ho w hs hx,zero_mul,sub_zero] at hh
    exact hh
  have e := he (full ι)
  rw [partC,hz,zero_sub,neg_eq_zero,mul_eq_zero] at e
  rcases e with e|e
  · apply graphSep hr
    simpa [hz,H] using And.intro (hz (full ι)) e
  · apply DSep.symm
    apply graphSep hr
    simp only [mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
    exact ⟨by rw [cs]; exact hz _,e⟩

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {r : ι → ℕ} {x y a b t i j : ι}

/- Scaling the weights of one node changes just one factor of the joint
law. All correlations and intervention means are affine in the scale. -/
def vary (w : W ι) (i : ι) (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1) : W ι where
  e j k := if j = i then z*w.e j k else w.e j k
  nn j k := by split <;> [exact mul_nonneg hz.1 (w.nn ..); exact w.nn ..]
  sm j := lt_of_le_of_lt (sum_le_sum fun k _ => by
    split <;> [exact mul_le_of_le_one_left (w.nn ..) hz.2; exact le_rfl]) (w.sm j)

def vz (w : W ι) (i : ι) := vary w i 0 ⟨le_rfl,zero_le_one⟩
def aff (l h z : ℝ) := l+z*(h-l)
lemma ac (G : Graph ι) (w : W ι) (m i j : ι) (z : ℝ) (hz) :
    c G (vary w m z hz) i j =
    aff (c G (vz w m) i j) (c G w i j) z := by
  have hj (x : X ι) : (M G (vary w m z hz)).joint x =
      aff ((M G (vz w m)).joint x) ((M G w).joint x) z := by
    have h (u : ℝ) (hu) :
        (M G (vary w m u hu)).joint x =
        ((1 + u*mu G w m x*s (x m))/2) *
          ∏ i ∈ univ.erase m, (M G w).cpt i x (x i) := by
      rw [Model.joint, ← mul_prod_erase _ _ (mem_univ m)]
      congr 1
      · simp only [M,mu,vary,ite_true,mul_sum,mul_assoc]
      · apply prod_congr rfl
        intro i hi
        simp [M,mu,vary,ne_of_mem_erase hi]
    rw [h, vz,h,aff,Model.joint, ← mul_prod_erase _ _ (mem_univ m)]
    simp only [M]
    ring
  simp only [c,hj,aff,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma ad (hr : OrdG G r) (w : W ι) (m t i : ι) (z : ℝ) (hz) :
    d G (vary w m z hz) t i =
    aff (d G (vz w m) t i) (d G w t i) z := by
  simp only [← barC hr, ac]

lemma keep (hr : OrdG G r) (w : W ι) (m : ι) (z : ℝ) (hz)
    (hi : i ≠ m) (hj : j ≠ m) (a : r i ≤ r m) (b : r j ≤ r m) :
    c G (vary w m z hz) i j = c G w i j :=
  sameC hr hr _ _ m (fun _ _ => rfl) (fun l hl => by simp [vary,hl]) hi hj a b

lemma scale (hr : OrdG G r) (w : W ι) (z : ℝ) (hz)
    (hi : i ≠ j) (a : r j ≤ r i) :
    c G (vary w i z hz) i j = z*c G w i j := by
  rw [ac,aff,show c G (vz w i) i j = 0 by
    rw [cr hr _ hi a]; simp [vz,vary]]
  ring

def focus (w : W ι) (i k : ι) := mask w (fun j => if j = i then {k} else univ)

lemma focusC (hr : OrdG G r) (w : W ι) {k : ι} (hk : k ∈ G i)
    (hi : i ≠ j) (a : r j ≤ r i) :
    c G (focus w i k) i j = w.e i k * c G w k j := by
  rw [cr hr _ hi a,sum_eq_single_of_mem k hk]
  · have e : c G (focus w i k) k j = c G w k j :=
      sameC hr hr _ _ i (fun _ _ => rfl) (fun l hl => by
        funext u; simp [focus,mask,hl]) (fun e => (hr _ _ hk).ne (congrArg r e))
        hi.symm (hr _ _ hk).le a
    rw [e]; simp [focus,mask]
  · intro l _ hl; simp [focus,mask,hl]

/- Two correlations sharing an endpoint and having the same zero set
must both vanish identically. If the shared endpoint is latest, keep a
single incoming edge there and recurse at its parent. -/
lemma zeroPair (hr : OrdG G r) (ab : a ≠ b)
    (h : ∀ w, c G w x a = 0 ↔ c G w x b = 0) (w : W ι) :
    c G w x a = 0 ∧ c G w x b = 0 := by
  induction x using WellFounded.induction (measure r).wf generalizing w with
  | h x ih =>
    have xa : x ≠ a := by
      rintro rfl
      have he := h (mask w (fun _ => ∅))
      have he' : Graph.Sub (fun _ => ∅) G := fun _ => empty_subset _
      have ho := ordSub hr he'
      rw [cd hr,maskC hr he'] at he
      rcases le_total (r b) (r x) with k|k
      · rw [cr ho _ ab k] at he; simp at he
      · rw [cs,cr ho _ ab.symm k] at he; simp at he
    have xb : x ≠ b := by
      rintro rfl
      have he := h (mask w (fun _ => ∅))
      have he' : Graph.Sub (fun _ => ∅) G := fun _ => empty_subset _
      have ho := ordSub hr he'
      rw [cd hr,maskC hr he'] at he
      rcases le_total (r a) (r x) with k|k
      · rw [cr ho _ ab.symm k] at he; simp at he
      · rw [cs,cr ho _ ab k] at he; simp at he
    by_cases ha : r x ≤ r a ∧ r b ≤ r a
    · have e := h (vz w a)
      unfold vz at e
      rw [keep hr w a _ _ xa ab.symm ha.1 ha.2,cs,scale hr _ _ _ xa.symm ha.1,zero_mul] at e
      exact ⟨(h w).mpr (e.mp rfl),e.mp rfl⟩
    by_cases hb : r x ≤ r b ∧ r a ≤ r b
    · have e := h (vz w b)
      unfold vz at e
      rw [keep hr w b _ _ xb ab hb.1 hb.2,cs _ _ x b,scale hr _ _ _ xb.symm hb.1,zero_mul] at e
      exact ⟨e.mpr rfl,(h w).mp (e.mpr rfl)⟩
    have u : r a ≤ r x := by omega
    have v : r b ≤ r x := by omega
    have e : c G w x a = 0 := by
      rw [cr hr _ xa u]
      apply sum_eq_zero
      intro k hk
      by_cases he : w.e x k = 0
      · rw [he,zero_mul]
      have h' : ∀ w, c G w k a = 0 ↔ c G w k b = 0 := by
        intro v'
        let w' : W ι := {
          e := fun j => if j = x then w.e j else v'.e j
          nn := fun j l => by split <;> [exact w.nn ..; exact v'.nn ..]
          sm := fun j => by split <;> [exact w.sm ..;exact v'.sm ..] }
        have eq := h (focus w' x k)
        have same (j) (ne : x ≠ j) (le : r j ≤ r x) : c G w' k j = c G v' k j :=
          sameC hr hr _ _ x (fun _ _ => rfl) (fun l hl => by simp [w',hl])
          (fun e => (hr _ _ hk).ne (congrArg r e)) ne.symm (hr _ _ hk).le le
        rw [focusC hr _ hk xa u,focusC hr _ hk xb v,same a xa u,same b xb v] at eq
        simpa [w',mul_eq_zero,he] using eq
      rw [(ih k (hr _ _ hk) h' w).1,mul_zero]
    exact ⟨e,(h w).mp e⟩

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/- Reduce the right side modulo C + D z². The constant and linear
coefficients of the remainder force one of the displayed factors
to vanish. -/
lemma collapse (C D q b u v : ℝ) (hc : 0 < C) {f : ℝ → ℝ} (hf : P f)
    (e : ∀ z, I z → (C+z^2*D)*f z = (u+z*v)*(1-z^2*q^2)*(z*b)^2) :
    (u+v)*b*D*(D+C*q^2) = 0 := by
  by_cases hd : D = 0
  · simp [hd]
  by_cases hb : b = 0
  · simp [hb]
  by_cases he : D+C*q^2 = 0
  · rw [he,mul_zero]
  let R := -C/D
  have er : R*D = -C := div_mul_cancel₀ _ hd
  have nr : R ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc.ne') hd
  have hq : 1-R*q^2 ≠ 0 := by
    intro h
    apply he
    calc D+C*q^2 = D*(1-R*q^2)+(R*D+C)*q^2 := by ring
         _ = 0 := by rw [h,er]; ring
  let k := (1-R*q^2)*R*b^2
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero hq nr) (pow_ne_zero _ hb)
  have h := remP (pb (pm (pc D) hf)
    (pm (pm (ps u (pc v)) (pb (pc 1) (pm (pa (pp px) (pc R)) (pc (q^2))))) (pc (b^2))))
      R (u*k) (v*k) (by
    intro z hz
    dsimp only [k]
    calc
      _ = (C+z^2*D)*f z - (R*D+C)*f z -
          ((u+z*v)*(1-z^2*q^2)*(z*b)^2 -
          (u*((1-R*q^2)*R*b^2)+z*(v*((1-R*q^2)*R*b^2)))) := by ring
      _ = _ := by rw [e z hz,er]; ring)
  rw [(mul_eq_zero.mp h.1).resolve_right hk,(mul_eq_zero.mp h.2).resolve_right hk]
  ring

lemma affineP (a b) : P (aff a b) := ps _ (pc _)

lemma eqdiv (p q r l h d : ℝ) (e : Eqn p q r l h d) :
    (1-r^2-p^2+q^2)*((l-d)*(1-q^2)*(1-r^2) - (h-l*q)*(p-q*r)*r) =
      (l-d)*(1-q^2)*(q-p*r)^2 := by
  unfold Eqn at e
  linarith only [e]

lemma scaleTB (p q r l h d l' h' d' C D : ℝ)
    (hc : 0 < C) {f g : ℝ → ℝ} (hf : P f) (hg : P g)
    (prod : ∀ z, f z*g z = z*(p*r))
    (sq : ∀ z, 1-(g z)^2-(f z)^2+(z*q)^2 = C+z^2*D)
    (e : ∀ z, I z → Eqn (f z) (z*q) (g z) (aff l' l z) (aff h' h z) (aff d' d z)) :
    (l-d)*(q-p*r)*D*(D+C*q^2) = 0 := by
  let u := l'-d'
  let v := (l-l')-(d-d')
  have hh := collapse C D q (q-p*r) u v hc
    (pb (pm (pm (pb (affineP l' l) (affineP d' d)) (pb (pc 1) (pp (pm px (pc q)))))
      (pb (pc 1) (pp hg))) (pm (pm (pb (affineP h' h) (pm (affineP l' l) (pm px (pc q))))
        (pb hf (pm (pm px (pc q)) hg))) hg)) (by
      intro z hz
      have he := eqdiv _ _ _ _ _ _ (e z hz)
      rw [sq,prod] at he
      refine he.trans ?_
      unfold aff u v
      ring)
  rw [show u+v = l-d by unfold u v; ring] at hh
  exact hh

lemma scaleA (p q r l h d l' h' d' : ℝ) (hq : 0 < 1-q^2)
    (e : ∀ z, I z → Eqn (z*p) q (z*r) (aff l' l z) (aff h' h z) (aff d' d z)) :
    l-d = 0 := by
  let u := l'-d'
  let v := (l-l')-(d-d')
  let Q := 1-q^2
  have hh := remP
    (pb (pm (pm (pb (affineP l' l) (affineP d' d)) (pc Q))
      (pb (pc (2*r^2+(p-q*r)^2)) (pm (pp px) (pc (r^4)))))
      (pm (pm (pb (affineP h' h) (pm (affineP l' l) (pc q))) (pc (-(p-q*r)*r)))
       (pa (pb (pc 1) (pm (pp px) (pc (r^2+p^2)))) (pc (q^2)))))
      0 (u*Q) (v*Q) (by
        intro z hz
        have he := e z hz
        unfold Eqn aff at he
        dsimp only [u,v,Q,aff]
        linarith only [he])
  rw [show l-d = u+v by unfold u v; ring,(mul_eq_zero.mp hh.1).resolve_right hq.ne',
    (mul_eq_zero.mp hh.2).resolve_right hq.ne',add_zero]

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {r : ι → ℕ} {t y a b : ι}

lemma splitRoots (hr : OrdG G r) (x i j : ι) (ne : i ≠ j)
    (U V : W ι → ℝ) (hu : Reg U) (hv : Reg V)
    (hc : ∀ w, 0 < V w) {L B : W ι → ℝ} (hl : Reg L) (hb : Reg B)
    (zero : ∀ w, c G w x i = 0 → c G w x j = 0 → B w = 0)
    (eq : ∀ w, U w = c G w x j ^ 2 - c G w x i ^ 2)
    (he : ∀ w, L w * B w * U w * (U w + V w * c G w x j ^ 2) = 0) :
    Z L ∨ Z B := by
  have aux (W' : W ι → ℝ) (hw : ∀ w, 0 < W' w)
      (h : ∀ w, W' w * c G w x j ^ 2 - c G w x i ^ 2 = 0) : Z B := by
    have e (w) : c G w x i = 0 ↔ c G w x j = 0 := by
      have p := h w
      constructor
      · intro z
        rw [z,zero_pow (by decide : 2 ≠ 0),sub_zero] at p
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp p).resolve_left (hw w).ne')
      · intro z
        rw [z,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_sub,neg_eq_zero] at p
        exact sq_eq_zero_iff.mp p
    intro w
    exact zero w (zeroPair hr ne e w).1 (zeroPair hr ne e w).2
  rcases splitZ ((hl.mul hb).mul hu) (hu.add (hv.mul (rc hr x j).sq)) he with h|h
  · rcases splitZ (hl.mul hb) hu h with k|k
    · exact splitZ hl hb k
    · right
      exact aux (fun _ => 1) (by intros; norm_num) fun w => by rw [one_mul, ←eq,k w]
  · right
    apply aux (fun w => 1+V w) (fun w => by linarith [hc w])
    intro w
    have k := h w
    dsimp only at k; rw [eq] at k
    linarith only [k]

/- Scale the latest of T, A, B. When A is latest the correction term
starts at degree two, forcing the affine bias to vanish. Otherwise
the quadratic factor in eqdiv gives the dichotomy via collapse.
splitRoots handles the exceptional factors using zeroPair. -/
lemma alternatives (hr : OrdG G r) (ta : t ≠ a) (tb : t ≠ b) (ab : a ≠ b)
    (law : Law G t y a b) :
    Z (fun w => c G w y t - d G w t y) ∨ Z (fun w => c G w t b-c G w t a*c G w a b) := by
  have hl := (rc hr y t).sub (rd hr t y)
  have hb := (rc hr t b).sub ((rc hr t a).mul (rc hr a b))
  by_cases ha : r t ≤ r a ∧ r b ≤ r a
  · left
    intro w
    apply scaleA (c G w t a) (c G w t b) (c G w a b) _ (c G w y b) _
      (c G (vz w a) y t) (c G (vz w a) y b) (d G (vz w a) t y) (cpos hr w tb)
    intro z hz
    have e := law (vary w a z ⟨hz.1.le,hz.2.le⟩)
    rw [cs _ _ t a,scale hr _ _ _ ta.symm ha.1,cs _ _ a t,scale hr _ _ _ ab ha.2,
      keep hr _ _ _ _ ta ab.symm ha.1 ha.2,ac _ _ _ y t,ac _ _ _ y b, ad hr] at e
    exact e
  by_cases ht : r b ≤ r t
  · have ka : r a ≤ r t := by omega
    refine splitRoots hr t a b ab _ _ ((rc hr t b).sq.sub (rc hr t a).sq)
      ((Reg.const 1).sub (rc hr a b).sq) (fun w => cpos hr w ab) hl hb
      (fun w e f => by rw [e,f];ring) (fun w => rfl) ?_
    intro w
    apply scaleTB (c G w t a) (c G w t b) (c G w a b) _ (c G w y b) _
      (c G (vz w t) y t) (c G (vz w t) y b) (d G (vz w t) t y) _ _ (cpos hr w ab)
      (pm px (pc (c G w t a))) (pc (c G w a b)) (by intro z; ring) (by intro z; ring)
    intro z hz
    have e := law (vary w t z ⟨hz.1.le,hz.2.le⟩)
    rw [scale hr _ _ _ ta ka,scale hr _ _ _ tb ht,keep hr _ _ _ _ ta.symm tb.symm ka ht,
      ac _ _ _ y t,ac _ _ _ y b, ad hr] at e
    exact e
  · have ka : r a ≤ r b := by omega
    have kt : r t ≤ r b := by omega
    refine splitRoots hr b a t ta.symm _ _ ((rc hr t b).sq.sub (rc hr a b).sq)
      ((Reg.const 1).sub (rc hr t a).sq) (fun w => cpos hr w ta) hl hb
      (fun w e f => by rw [cs _ _ a b,cs _ _ t b,e,f];ring)
      (fun w => by rw [cs _ _ a b,cs _ _ t b]) ?_
    intro w
    rw [cs _ _ b t]
    apply scaleTB (c G w t a) (c G w t b) (c G w a b) _ (c G w y b) _
      (c G (vz w b) y t) (c G (vz w b) y b) (d G (vz w b) t y) _ _ (cpos hr w ta)
      (pc (c G w t a)) (pm px (pc (c G w a b))) (by intro z; ring) (by intro z; ring)
    intro z hz
    have e := law (vary w b z ⟨hz.1.le,hz.2.le⟩)
    rw [keep hr _ _ _ _ tb ab kt ka,cs _ _ t b,scale hr _ _ _ tb.symm kt,cs _ _ b t,
      cs _ _ a b,scale hr _ _ _ ab.symm ka,cs _ _ b a,ac _ _ _ y t,ac _ _ _ y b, ad hr] at e
    exact e

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {r : ι → ℕ} {t y a b i j : ι}

lemma pself (hr : OrdG G r) (w : W ι) (t j) : partC G w t j t = 0 := by
  rw [partC,cd hr,cs _ _ j t,one_mul,sub_self]

/- Cutting outgoing edges at t preserves partial covariance given t
if at least one endpoint has zero intervention mean. -/
lemma cutP (hr : OrdG G r) (w : W ι) (t i j)
    (h : d G w t i = 0 ∨ d G w t j = 0) :
    partC (under G {t}) w i j t = partC G w i j t := by
  revert h
  refine pairs r (fun i j => d G w t i = 0 ∨ d G w t j = 0 →
    partC (under G {t}) w i j t = partC G w i j t)
    (fun i j h e => by rw [psym,psym G]; exact h e.symm) ?_ ?_ i j
  · intro i e
    have hi := e.elim id id
    have ne : i ≠ t := fun he => by rw [he,dd hr] at hi; exact one_ne_zero hi
    rw [partC,partC,cd hr,cd (ou hr _),underC hr w ne,hi,sub_zero]
  intro i j ne le ih h
  by_cases he : i = t
  · subst i; rw [pself hr,pself (ou hr _)]
  rcases le_total (r i) (r t) with hle|hle
  · rw [partC,partC,earlyC hr w t i j hle (le.trans hle),earlyC hr w t i t hle le_rfl,
      earlyC hr w t j t (le.trans hle) le_rfl]
  rw [pr (ou hr _) _ ne he le hle,pr hr w ne he le hle]
  refine (sum_congr rfl ?_).trans (sum_subset (usub G {t} i) ?_)
  · intro k hk
    have hk' := (mem_sdiff.mp hk).1
    by_cases ew : w.e i k = 0
    · simp [ew]
    have h' : d G w t k = 0 ∨ d G w t j = 0 := by
      rcases h with h|h
      · left
        rw [dr hr _ he] at h
        have ez := (sum_eq_zero_iff_of_nonneg (fun l _ => mul_nonneg (w.nn i l)
          (dn hr w t l))).mp h k hk'
        exact (mul_eq_zero.mp ez).resolve_left ew
      · exact .inr h
    rw [ih k (hr i k hk') h']
  · intro k hk hn
    have e : k = t := by simpa [under,hk] using hn
    rw [e,pself hr,mul_zero]

/- Removing incoming edges at t can only increase partial covariance
given t in this nonnegative family. Recurse until both endpoints
are earlier than t, coincide, or one of them is t. -/
lemma barP (hr : OrdG G r) (w : W ι) (t i j) :
    partC G w i j t ≤ partC (bar G {t}) w i j t := by
  refine pairs r (fun i j => partC G w i j t ≤ partC (bar G {t}) w i j t)
    (fun i j h => by rw [psym,psym (bar G _)]; exact h) ?_ ?_ i j
  · intro i
    by_cases hi : i = t
    · subst i; rw [pself hr,pself (ob hr _)]
    have hp := cn (ou hr {t}) w i t
    rw [underC hr w hi] at hp
    rw [partC,partC,cd hr,cd (ob hr _),barC hr]
    exact sub_le_sub_left (mul_self_le_mul_self (dn hr w t i) (sub_nonneg.mp hp)) _
  intro i j ne le ih
  by_cases hi : i = t
  · subst i; rw [pself hr,pself (ob hr _)]
  rcases le_total (r t) (r i) with hle|hle
  · rw [pr (ob hr _) _ ne hi le hle,pr hr w ne hi le hle,
      show bar G {t} i = G i by simp [bar,hi]]
    exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (ih k (hr i k hk)) (w.nn ..)
  by_cases hj : j = t
  · subst j; rw [psym,psym (bar G _),pself hr,pself (ob hr _)]
  have e : c (bar G {t}) w i j = c G w i j :=
    sameC (ob hr _) hr _ _ t (fun l hl => by simp [bar,hl]) (fun _ _ => rfl)
      hi hj hle (le.trans hle)
  rw [partC,partC,e,barC hr,de hr w hi hle,zero_mul,sub_zero]
  exact sub_le_self _ (mul_nonneg (cn hr ..) (cn hr ..))

lemma dmask (hr : OrdG G r) (w : W ι) (t i) :
    d G (mask w (bar G {t})) t i = d G w t i := by
  induction i using WellFounded.induction (measure r).wf with
  | h i ih =>
    by_cases hi : i = t
    · subst i; rw [dd hr,dd hr]
    rw [dr hr _ hi,dr hr w hi]
    apply sum_congr rfl
    intro k hk
    rw [ih k (hr _ _ hk)]
    simp [mask,bar,hi,hk]

def Adjust (G : Graph ι) (t y b : ι) :=
  ∀ w, (c G w y t - d G w t y)*(1-c G w t b^2) = partC G w y b t * c G w t b

/- Apply the adjustment identity with the incoming edges of t disabled.
If t influences b, the partial covariance in that graph must vanish
identically. By barP the original one is then nonpositive, which forces
zero bias and contradicts the branch hypothesis. -/
lemma nd (hr : OrdG G r) (yt : y ≠ t) (tb : t ≠ b)
    (h : Adjust G t y b) (ne : ¬ Z (fun w => c G w y t - d G w t y)) :
    Z (fun w => d G w t b) := by
  have he (w : W ι) : partC (bar G {t}) w y b t * d G w t b = 0 := by
    have eq := h (mask w (bar G {t}))
    have sub : (bar G {t}).Sub G := fun i => by unfold bar; split <;> simp
    rw [maskP hr sub,maskC hr sub,maskC hr sub,dmask hr,barC hr,cs _ _ t b,barC hr,
      sub_self,zero_mul] at eq
    exact eq.symm
  rcases splitZ (rp (ob hr _) y b t) (rd hr t b) he with e|e
  · exfalso
    apply ne
    intro w
    have hp := cn (ou hr {t}) w y t
    rw [underC hr w yt] at hp
    have hle : partC G w y b t ≤ 0 := (barP hr w t y b).trans_eq (e w)
    exact le_antisymm (le_of_mul_le_mul_right
      ((h w).trans_le (mul_nonpos_of_nonpos_of_nonneg hle (cn hr w t b)) |>.trans_eq
        (zero_mul (1-c G w t b^2)).symm) (cpos hr w tb)) hp
  · exact e

lemma adjSep (hr : OrdG G r) (yt : y ≠ t) (tb : t ≠ b) (yb : y ≠ b)
    (h : Adjust G t y b) (ne : ¬ Z (fun w => c G w y t - d G w t y)) :
    DSep (under G {t}) {t} {y} {b} ∧ t ∉ ancestors G {b} := by
  have hn := nd hr yt tb h ne
  constructor
  · apply DSep.symm
    apply sep1 (ou hr _) yb tb
    intro w
    have hd : d G w t b = 0 := hn w
    have hp := cutP hr w t y b (Or.inr hd)
    have eq := h w
    rw [← hp,partC,underC hr w yt,underC hr w tb.symm,hd,sub_zero,cs G w b t] at eq
    change partC _ w _ _ _ = 0
    rw [partC,underC hr w yt,cs _ _ t b,underC hr w tb.symm,hd,sub_zero,cs G w b t]
    linarith only [eq]
  · intro ha
    obtain ⟨i,hi,hp⟩ := ancPath G {b} ∅ (empty_subset _) ha
    rw [under_empty,mem_singleton.mp hi] at hp
    exact (pathD hr hp).ne' (hn _)

end

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Graph ι} {r : ι → ℕ} {t y a b : ι}

lemma nullC (hr : OrdG G r) (w : W ι) {i j} (ne : i ≠ j) :
    c G (mask w (fun _ => ∅)) i j = 0 := by
  rcases le_total (r j) (r i) with h|h
  · rw [cr hr _ ne h]; simp [mask]
  · rw [cs,cr hr _ ne.symm h]; simp [mask]

lemma unconf (hr : OrdG G r) (yt : y ≠ t) (ta : t ≠ a) (tb : t ≠ b) (ab : a ≠ b)
    (law : Law G t y a b) (hz : Z (fun w => c G w y t - d G w t y)) :
    DSep (under G {t}) {t} {y} ∅ ∧
    (DSep G {y} {b} {t} ∨ DSep G {a} {b} ∅ ∨ DSep G {t} {a} {b}) := by
  constructor
  · apply DSep.symm
    apply sep0 (ou hr _)
    intro w
    exact (underC hr w yt).trans (hz w)
  let E := fun w => 1 - c G w a b ^ 2 - c G w t a ^ 2 + c G w t b ^ 2
  have he : Reg E := (((Reg.const 1).sub (rc hr a b).sq).sub (rc hr t a).sq).add (rc hr t b).sq
  have he' : ¬ Z E := by
    intro h
    have k := h (mask (full ι) (fun _ => ∅))
    unfold E at k
    rw [nullC hr _ ab,nullC hr _ ta,nullC hr _ tb] at k
    norm_num at k
  have hp (w) :
      partC G w y b t * partC G w t a b * c G w a b * E w = 0 := by
    have hh := law w
    have hh' : c G w y t - d G w t y = 0 := hz w
    unfold Eqn at hh
    rw [hh',zero_mul,zero_mul] at hh
    rw [partC,partC,cs _ _ b t]
    exact hh.symm
  have hl := rp hr y b t
  have ha := rp hr t a b
  have hab := rc hr a b
  have h1 := (splitZ ((hl.mul ha).mul hab) he hp).resolve_right he'
  rcases splitZ (hl.mul ha) hab h1 with h|h
  · rcases splitZ hl ha h with k|k
    · exact .inl (sep1 hr yt tb.symm k)
    · exact .inr (.inr (sep1 hr tb ab k))
  · exact .inr (.inl (sep0 hr h))

lemma betaEq (p q r l h d : ℝ) (hp : 0 < 1-p^2) (hr : 0 < 1-r^2)
    (hb : q-p*r = 0) (e : Eqn p q r l h d) :
    (l-d)*(1-q^2) = (h-l*q)*q := by
  have hn := mul_pos (pow_pos hr 2) hp
  apply mul_right_cancel₀ hn.ne'
  unfold Eqn at e
  rw [sub_eq_zero.mp hb] at e ⊢
  linarith only [e]

/- In the zero bias case split the remaining product in Eqn. In the
other case the TB partial covariance given A vanishes, and Eqn
simplifies to the adjustment identity. -/
lemma conclude (hr : OrdG G r) (yt : y ≠ t) (ta : t ≠ a) (tb : t ≠ b)
    (ab : a ≠ b) (yb : y ≠ b) (law : Law G t y a b) :
    (DSep (under G {t}) {t} {y} ∅ ∧
      (DSep G {y} {b} {t} ∨ DSep G {a} {b} ∅ ∨ DSep G {t} {a} {b})) ∨
    (DSep G {t} {b} {a} ∧ DSep (under G {t}) {t} {y} {b} ∧ t ∉ ancestors G {b}) := by
  by_cases hz : Z (fun w => c G w y t - d G w t y)
  · exact .inl (unconf hr yt ta tb ab law hz)
  have hb := (alternatives hr ta tb ab law).resolve_left hz
  right
  constructor
  · apply sep1 hr ta ab.symm
    intro w
    change partC G w t b a = 0
    rw [partC,cs _ _ b a]
    exact hb w
  apply adjSep hr yt tb yb _ hz
  intro w
  rw [partC,cs _ _ b t]
  exact betaEq _ _ _ _ _ _ (cpos hr w ta) (cpos hr w ab) (hb w) (law w)

theorem necessary : Formula.Necessary F C := by
  intro n G hG f hf hv
  obtain ⟨r,hr⟩ := hG
  simp only [C,Crit.Holds,Mut.graph,roleSet_nil,roleSet_cons,bar_empty,under_empty]
  exact conclude hr (hf.ne (by decide)) (hf.ne (by decide)) (hf.ne (by decide))
    (hf.ne (by decide)) (hf.ne (by decide)) (validLaw hr f hf hv)

end


end IdTheory.Discovered.Shape29

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape29.F IdTheory.Discovered.Shape29.C :=
  IdTheory.Discovered.Shape29.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape29.F IdTheory.Discovered.Shape29.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape29.necessary

#print axioms IdTheory.Discovered.Shape29.necessary
