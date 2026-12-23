import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape61

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (P(t | b, y) P(y | a, b)) / ((sum_{y} P(t | b, y) P(y | a, b)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})) (.sum {1} (.mul (.prob 0 {1, 3}) (.prob 1 {2, 3})))))))

/-- The criterion: ((({A} ⊥ {Y} | {B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (({T} ⊥ {A} | {B, Y} in G) ∧ ({B} ⊥ {Y} | {A, T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ ({Y} ⊥ {T, A, B} | {} in G)). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [2] [1] [3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3])))) (.or (.and (.dsep ⟨[], []⟩ [0] [2] [3, 1]) (.and (.dsep ⟨[], []⟩ [3] [1] [2, 0]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.dsep ⟨[], []⟩ [1] [0, 2, 3] []))))
/- The four role bits have the order T, Y, A, B. The two extra bits are
independent fair inputs. A list of inputs at each role specifies a witness.
The functions score and target compute the two sides at t = y = true. -/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

abbrev R := Fin 4
abbrev Sg := R ⊕ Bool
abbrev W := R → Bool
abbrev Zs := Sg → Bool
abbrev Pa := R → List Sg

def vec {α : Type} (t y a b : α) (i : R) :=
  if i = 0 then t else if i = 1 then y else if i = 2 then a else b

def pack (w : W) (h k : Bool) : Zs
  | .inl i => w i
  | .inr false => h
  | .inr true => k

def bs (f : Bool → ℚ) := f true + f false

def ws (f : W → ℚ) :=
  bs fun t => bs fun y => bs fun a => bs fun b => f (vec t y a b)

def coin (l : List Sg) (z : Zs) (v : Bool) : ℚ :=
  let p := (1 : ℚ) / (2 * 2 ^ (l.filter z).length)
  if v then p else 1 - p

def row (p : Pa) (d : Bool) (w : W) (h k : Bool) : ℚ :=
  let f := fun i => coin (p i) (pack w h k) (w i)
  (if d then (if w 0 then 1 else 0) else f 0) * f 1 * f 2 * f 3

def law (p : Pa) (d : Bool) (w : W) : ℚ :=
  (bs fun h => bs fun k => row p d w h k) / 4

def mg (p : Pa) (l : List R) (w : W) :=
  ws fun v => if l.all (fun i => v i == w i) then law p false v else 0

def cf (p : Pa) (i : R) (l : List R) (w : W) := mg p (i :: l) w / mg p l w

def score (p : Pa) : ℚ :=
  bs fun b => bs fun a =>
    let w := fun y => vec true y a b
    let q := fun y => cf p 0 [1,3] (w y) * cf p 1 [2,3] (w y)
    cf p 2 [0] (w true) * (cf p 3 [] (w true) * (q true / bs q))

def target (p : Pa) : ℚ := ws fun w => if w 1 then law p true w else 0

theorem four {P : R → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := (by decide : ∀ j : R, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i
  rcases this with rfl|rfl|rfl|rfl <;> assumption

theorem bs_eq (f : Bool → ℚ) : bs f = ∑ i, f i := (Fintype.sum_bool f).symm

theorem ws_eq (f : W → ℚ) : ws f = ∑ w, f w := by
  let e : Bool × Bool × Bool × Bool ≃ W :=
    { toFun := fun x => vec x.1 x.2.1 x.2.2.1 x.2.2.2
      invFun := fun w => (w 0,w 1,w 2,w 3)
      left_inv := fun _ => rfl
      right_inv := fun w => funext (four rfl rfl rfl rfl) }
  rw [← Equiv.sum_comp e f]
  simp only [Fintype.sum_prod_type, ws, bs_eq]
  rfl

theorem coin_good (l : List Sg) (z : Zs) :
    (∀ v, 0 < coin l z v) ∧ (∑ v, coin l z v) = 1 := by
  have he : (1 : ℚ) ≤ 2 ^ (l.filter z).length := one_le_pow₀ (by norm_num)
  have hp : (0 : ℚ) < 2 * 2 ^ (l.filter z).length := by linarith
  constructor
  · intro v
    cases v
    · change 0 < 1 - 1 / _
      rw [sub_pos, div_lt_iff₀ hp]
      linarith
    · exact div_pos (by norm_num) hp
  · rw [Fintype.sum_bool]
    simp [coin]

theorem law_pos (p : Pa) (w : W) : 0 < law p false w := by
  have h : ∀ h k, 0 < row p false w h k := fun h k =>
    mul_pos (mul_pos (mul_pos ((coin_good _ _).1 _) ((coin_good _ _).1 _))
      ((coin_good _ _).1 _)) ((coin_good _ _).1 _)
  exact div_pos (add_pos (add_pos (h _ _) (h _ _)) (add_pos (h _ _) (h _ _))) (by norm_num)

theorem mg_pos (p : Pa) (l : List R) (w : W) : 0 < mg p l w := by
  unfold mg
  rw [ws_eq]
  refine sum_pos' (fun v _ => ?_) ⟨w, mem_univ w, ?_⟩
  · split
    · exact (law_pos _ _).le
    · exact le_rfl
  · simp [law_pos]

theorem cf_pos (p : Pa) (i : R) (l : List R) (w : W) :
    0 < cf p i l w := div_pos (mg_pos _ _ _) (mg_pos _ _ _)

-- Right limits of rational-valued expressions at zero.
def Lim (f : ℚ → ℚ) (a : ℚ) :=
  ∀ ε : ℚ, 0 < ε → ∃ δ : ℚ, 0 < δ ∧ ∀ t : ℚ, 0 < t → t < δ → |f t - a| < ε

namespace Lim

variable {f g : ℚ → ℚ} {a b : ℚ}

theorem const (a : ℚ) : Lim (fun _ => a) a := by
  intro e he
  exact ⟨1, by norm_num, fun _ _ _ => by simpa⟩

theorem ident : Lim (fun t => t) 0 := by
  intro e he
  exact ⟨e, he, fun t ht h => by simpa [abs_of_pos ht]⟩

theorem unique (h : Lim f a) (k : Lim g b)
    (eq : ∀ t, 0 < t → t < 1 → f t = g t) : a = b := by
  by_contra hn
  have hp : 0 < |a-b| / 2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨d, hd, hd'⟩ := h _ hp
  obtain ⟨c, hc, hc'⟩ := k _ hp
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min (lt_min hd hc) (by norm_num : (0:ℚ)<1))
  rw [lt_min_iff, lt_min_iff] at ht'
  have hf := hd' t ht ht'.1.1
  have hg := hc' t ht ht'.1.2
  rw [eq t ht ht'.2, abs_sub_comm] at hf
  linarith [abs_sub_le a (g t) b]

theorem add (h : Lim f a) (k : Lim g b) : Lim (fun t => f t + g t) (a + b) := by
  intro e he
  obtain ⟨d, hd, hd'⟩ := h _ (half_pos he)
  obtain ⟨c, hc, hc'⟩ := k _ (half_pos he)
  refine ⟨min d c, lt_min hd hc, fun t ht ht' => ?_⟩
  rw [lt_min_iff] at ht'
  rw [add_sub_add_comm]
  exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [hd' t ht ht'.1, hc' t ht ht'.2])

theorem mul (h : Lim f a) (k : Lim g b) : Lim (fun t => f t * g t) (a * b) := by
  intro e he
  have ha : 0 < |a| + 1 := by linarith [abs_nonneg a]
  have hb : 0 < |b| + 1 := by linarith [abs_nonneg b]
  obtain ⟨d, hd, hd'⟩ := h _ (div_pos (half_pos he) hb)
  obtain ⟨c, hc, hc'⟩ := k _ (lt_min (by norm_num : (0:ℚ) < 1) (div_pos (half_pos he) ha))
  refine ⟨min d c, lt_min hd hc, fun t ht ht' => ?_⟩
  obtain ⟨hd1,hc1⟩ := lt_min_iff.mp ht'
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (hc' t ht hc1)
  have h3 : |g t| ≤ |b| + 1 := by linarith [abs_sub_abs_le_abs_sub (g t) b]
  rw [show f t * g t - a * b = (f t - a) * g t + (g t - b) * a by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul, abs_mul]
  linarith [mul_le_mul_of_nonneg_left h3 (abs_nonneg (f t-a)),
    (lt_div_iff₀ hb).mp (hd' t ht hd1), (lt_div_iff₀ ha).mp h2, abs_nonneg (g t-b)]

theorem inv (h : Lim f a) (ha : a ≠ 0) : Lim (fun t => (f t)⁻¹) a⁻¹ := by
  intro e he
  have hp := abs_pos.mpr ha
  obtain ⟨d,hd,hd'⟩ := h _ (lt_min (half_pos hp) (mul_pos he (mul_pos (half_pos hp) hp)))
  refine ⟨d,hd,fun t ht ht' => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (hd' t ht ht')
  have h3 : |a| / 2 < |f t| := by
    rw [abs_sub_comm] at h1
    linarith [abs_sub_abs_le_abs_sub a (f t)]
  have h4 := lt_trans (half_pos hp) h3
  rw [inv_sub_inv (abs_pos.mp h4) ha, abs_div, abs_mul, abs_sub_comm,
      div_lt_iff₀ (mul_pos h4 hp)]
  exact h2.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h3 hp) he)

theorem div (h : Lim f a) (k : Lim g b) (hb : b ≠ 0) :
    Lim (fun t => f t / g t) (a / b) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv hb)

theorem sum {ι : Type} (s : Finset ι) {f : ℚ → ι → ℚ} {a : ι → ℚ}
    (h : ∀ i ∈ s, Lim (fun t => f t i) (a i)) :
    Lim (fun t => ∑ i ∈ s, f t i) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod {ι : Type} (s : Finset ι) {f : ℚ → ι → ℚ} {a : ι → ℚ}
    (h : ∀ i ∈ s, Lim (fun t => f t i) (a i)) :
    Lim (fun t => ∏ i ∈ s, f t i) (∏ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (by simp)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))

end Lim

/- Marginalize the full assignment to the four bits. Only the masses of
these fibers have to converge. In particular, none of the divisions need
positivity on the full space at the limiting parameter. -/

set_option maxHeartbeats 450000

section Projection

variable {n : ℕ} {r : R → Fin n} {c : Fin n → ℕ}

abbrev Worlds (c : Fin n → ℕ) := ∀ i, Fin (c i)
abbrev Tab (c : Fin n → ℕ) := ∀ i, Worlds c → Fin (c i) → ℚ
abbrev Codec (c : Fin n → ℕ) (r : R → Fin n) := ∀ i, Bool ≃ Fin (c (r i))

def rd (r : R → Fin n) (e : Codec c r) (x : Worlds c) : W := fun i => (e i).symm (x (r i))

def mass (r : R → Fin n) (e : Codec c r) (P : Worlds c → ℚ) (w : W) :=
  ∑ x ∈ univ.filter (fun x => rd r e x = w), P x

theorem marg_mass (e : Codec c r) (P : Worlds c → ℚ) (l : List R) (x : Worlds c) :
    marg P (roleSet r l) x =
    ∑ w : W, if l.all (fun i => w i == rd r e x i) then mass r e P w else 0 := by
  rw [marg, ← sum_fiberwise _ (rd r e)]
  refine sum_congr rfl fun w _ => ?_
  unfold mass
  simp only [sum_filter]
  rw [← Finset.sum_const_zero (s := (univ : Finset (Worlds c))) (M := ℚ), ← sum_ite_irrel]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : rd r e z = w
  · subst w
    simp [roleSet, rd]
  · simp [hz]

theorem cf_lim (e : Codec c r) (P : ℚ → Worlds c → ℚ) (p : Pa)
    (h : ∀ w, Lim (fun t => mass r e (P t) w) (law p false w))
    (i : R) (l : List R) (x : Worlds c) :
    Lim (fun t => cond (P t) {r i} (roleSet r l) x) (cf p i l (rd r e x)) := by
  have hm (s : List R) : Lim (fun t => marg (P t) (roleSet r s) x) (mg p s (rd r e x)) := by
    simp only [marg_mass e, mg, ws_eq]
    refine Lim.sum _ fun w _ => ?_
    split
    · exact h w
    · exact Lim.const _
  simp only [cond, singleton_union]
  have hj := hm (i :: l)
  rw [roleSet_cons] at hj
  exact hj.div (hm l) (mg_pos _ _ _).ne'

theorem target_lim (e : Codec c r) (P : ℚ → Worlds c → ℚ) (p : Pa)
    (h : ∀ w, Lim (fun t => mass r e (P t) w) (law p true w))
    (x : Worlds c) (hx : rd r e x 1 = true) :
    Lim (fun t => marg (P t) {r 1} x) (target p) := by
  have he : ∀ t, marg (P t) {r 1} x = ∑ w : W, if w 1 then mass r e (P t) w else 0 := by
    intro t
    simpa [hx] using marg_mass e (P t) [1] x
  simp only [he, target, ws_eq]
  refine Lim.sum _ fun w _ => ?_
  split
  · exact h w
  · exact Lim.const _

theorem off_sum {o : Fin n} {U : Finset (Fin n)} (ho : o ∉ U) (x : Worlds c)
    (f : Worlds c → ℚ) :
    ∑ z ∈ off (insert o U) x, f z =
      ∑ z ∈ off U x, ∑ v : Fin (c o), f (Function.update z o v) := by
  apply Rat.cast_injective (α := ℝ)
  simp only [Rat.cast_sum]
  exact sum_off_insert ho x (fun z => (f z : ℝ))

def put (r : R → Fin n) (e : Codec c r) (x : Worlds c) (i : R) (v : Bool) : Worlds c :=
  Function.update x (r i) (e i v)

theorem read_put (hr : Function.Injective r) (e : Codec c r) (x : Worlds c) (i : R)
    (v : Bool) (j : R) : rd r e (put r e x i v) j = if j = i then v else rd r e x j := by
  by_cases h : j = i
  · subst i
    simp [rd,put]
  · simp [rd,put,h,Function.update_of_ne (hr.ne h)]

theorem off_one (e : Codec c r) (x : Worlds c) (i : R) (f : Worlds c → ℚ) :
    ∑ z ∈ off {r i} x, f z = bs (fun v => f (put r e x i v)) := by
  rw [show ({r i} : Finset (Fin n)) = insert (r i) ∅ from rfl,
    off_sum (notMem_empty _), off_empty, sum_singleton, bs_eq]
  exact (Equiv.sum_comp (e i) (fun v => f (Function.update x (r i) v))).symm

theorem off_two (hr : Function.Injective r) (e : Codec c r) (x : Worlds c)
    (f : Worlds c → ℚ) :
    ∑ z ∈ off {r 2,r 3} x, f z =
      bs fun b => bs fun a => f (put r e (put r e x 3 b) 2 a) := by
  rw [off_sum (show r 2 ∉ ({r 3} : Finset (Fin n)) by simp [hr.eq_iff, show (2:R) ≠ 3 by decide]),
    off_one e, bs_eq, bs_eq]
  refine sum_congr rfl fun b _ => ?_
  rw [bs_eq]
  exact (Equiv.sum_comp (e 2) (fun v => f (Function.update (put r e x 3 b) (r 2) v))).symm

theorem bs_lim {f : ℚ → Bool → ℚ} {a : Bool → ℚ}
    (h : ∀ i, Lim (fun t => f t i) (a i)) : Lim (fun t => bs (f t)) (bs a) :=
  (h true).add (h false)

theorem score_lim (hr : Function.Injective r) (e : Codec c r)
    (P : ℚ → Worlds c → ℚ) (p : Pa)
    (h : ∀ w, Lim (fun t => mass r e (P t) w) (law p false w))
    (x : Worlds c) (hx : ∀ i, rd r e x i = true) :
    Lim (fun t => (F.map r).eval (P t) x) (score p) := by
  have corelim (z : Worlds c) (w : W) (hw : rd r e z = w) (i : R) (l : List R) :
      Lim (fun t => cond (P t) {r i} (roleSet r l) z) (cf p i l w) := hw ▸ cf_lim e P p h i l z
  simp only [F, Formula.map, image_insert, image_singleton, image_empty,
    Formula.eval_sum, Formula.eval_mul, Formula.eval_div, Formula.eval_prob,
    ← off.eq_def, off_two hr e, off_one e, score]
  refine bs_lim fun b => bs_lim fun a => ?_
  let z := put r e (put r e x 3 b) 2 a
  have hz : rd r e z = vec true true a b := by
    funext i
    unfold z
    rw [read_put hr, read_put hr, hx]
    revert i
    exact four rfl rfl rfl rfl
  have hy (y : Bool) : rd r e (put r e z 1 y) = vec true y a b := by
    funext i
    rw [read_put hr, hz]
    revert i
    exact four rfl rfl rfl rfl
  refine Lim.mul ?_ (Lim.mul ?_ (Lim.div (Lim.mul ?_ ?_) ?_ ?_))
  · simpa using corelim z _ hz 2 [0]
  · simpa using corelim z _ hz 3 []
  · simpa using corelim z _ hz 0 [1,3]
  · simpa using corelim z _ hz 1 [2,3]
  · refine bs_lim fun y => Lim.mul ?_ ?_
    · simpa using corelim _ _ (hy y) 0 [1,3]
    · simpa using corelim _ _ (hy y) 1 [2,3]
  · unfold bs
    apply ne_of_gt
    exact add_pos (mul_pos (cf_pos _ _ _ _) (cf_pos _ _ _ _))
      (mul_pos (cf_pos _ _ _ _) (cf_pos _ _ _ _))

end Projection

/- Uniform smoothing of a nonnegative table. Validity on the positive
models then forces equality of the two limits. -/

set_option maxHeartbeats 120000

section Smoothing

variable {n : ℕ} {c : Fin n → ℕ} {r : R → Fin n} {G : Graph (Fin n)}

def factor (r : R → Fin n) (x0 : Worlds c) (d : Bool) (P : Tab c)
    (x : Worlds c) (i : Fin n) : ℚ :=
  if d = true ∧ i = r 0 then (if x i = x0 i then 1 else 0) else P i x (x i)

def full (r : R → Fin n) (x0 : Worlds c) (d : Bool) (P : Tab c) (x : Worlds c) :=
  ∏ i, factor r x0 d P x i

structure Proper (G : Graph (Fin n)) (P : Tab c) : Prop where
  loc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → P i x = P i x'
  nn : ∀ i x v, 0 ≤ P i x v
  total : ∀ i x, ∑ v, P i x v = 1

def smooth (P : Tab c) (t : ℚ) : Tab c :=
  fun i x v => (1-t) * P i x v + t * (c i : ℚ)⁻¹

def positiveModel (hc : ∀ i, 0 < c i) {P : Tab c} (h : Proper G P)
    {t : ℚ} (ht : 0 < t) (ht' : t < 1) : RatModel G (fun i => Fin (c i)) where
  cpt := smooth P t
  local_ i x y e := by unfold smooth; rw [h.loc i x y e]
  pos i x v := by
    have hi : 0 < (c i : ℚ) := by exact_mod_cast hc i
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht'.le) (h.nn i x v))
      (mul_pos ht (inv_pos.mpr hi))
  norm i x := by
    have hi : 0 < (c i : ℚ) := by exact_mod_cast hc i
    simp only [smooth, sum_add_distrib, ← Finset.mul_sum, h.total, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hi.ne']
    ring

theorem doFull (M : RatModel G (fun i => Fin (c i))) (x0 : Worlds c) :
    full r x0 true M.cpt = M.doJoint {r 0} x0 := by
  funext x
  rw [full, ← mul_prod_erase _ _ (mem_univ (r 0))]
  have h : ∏ i ∈ univ.erase (r 0), factor r x0 true M.cpt x i =
      ∏ i ∈ univ \ {r 0}, M.cpt i x (x i) := by
    rw [sdiff_singleton_eq_erase]
    exact prod_congr rfl fun i hi => by simp [factor, (mem_erase.mp hi).1]
  rw [h]
  simp [factor, RatModel.doJoint, ite_mul]

theorem smooth_lim (e : Codec c r) (x0 : Worlds c) (d : Bool) (P : Tab c) (w : W) :
    Lim (fun t => mass r e (full r x0 d (smooth P t)) w) (mass r e (full r x0 d P) w) := by
  unfold mass full
  refine Lim.sum _ fun x _ => Lim.prod _ fun i _ => ?_
  unfold factor
  split
  · exact Lim.const _
  · have h : Lim (fun t => 1 - t) 1 := by
      simpa [sub_eq_add_neg] using (Lim.const 1).add ((Lim.const (-1)).mul Lim.ident)
    simpa only [smooth, one_mul, zero_mul, add_zero] using
      (h.mul (Lim.const (P i x (x i)))).add (Lim.ident.mul (Lim.const (c i : ℚ)⁻¹))

theorem transfer (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) (e : Codec c r)
    (hc : ∀ i, 0 < c i) (x0 : Worlds c) (hx : ∀ i, rd r e x0 i = true)
    (P : Tab c) (hp : Proper G P) (p : Pa)
    (heq : ∀ d w, mass r e (full r x0 d P) w = law p d w) :
    score p = target p := by
  have L (d w) := smooth_lim e x0 d P w
  simp only [heq] at L
  refine Lim.unique (score_lim hr e _ p (L false) x0 hx)
    (target_lim e _ p (L true) x0 (hx 1)) ?_
  intro t ht ht'
  let M := positiveModel hc hp ht ht'
  have eM := hv c M.toModel x0
  rw [RatModel.toModel_joint, Formula.eval_cast, Model.effect, RatModel.toModel_doJoint,
    marg_cast] at eM
  have h0 : full r x0 false (smooth P t) = M.joint := by
    funext x
    simp [full, factor, RatModel.joint, M, positiveModel]
  rw [h0, show smooth P t = M.cpt from rfl, doFull]
  exact Rat.cast_injective (α := ℝ) eM

end Smoothing

/- Send the signals along directed paths with no internal role. A vertex
outside the roles stores all signals it can see. The code represents its
state for fixed role bits and fixed extra inputs. The view at a vertex
includes just its parent states and the extra bits generated there. -/

set_option maxHeartbeats 300000
noncomputable section

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {p : Pa}

def Other (r : R → Fin n) (v : Fin n) := ¬ ∃ a, r a = v

-- Directed paths with no roles in the interior.
inductive Path (G : Graph (Fin n)) (r : R → Fin n) : Fin n → Fin n → Prop
  | edge {i j} : i ∈ G j → Path G r i j
  | step {i j k} : i ∈ G j → Other r j → Path G r j k → Path G r i k

theorem Path.last {i j : Fin n} (h : Path G r i j) :
    ∃ v ∈ G j, v = i ∨ (Other r v ∧ Path G r i v) := by
  induction h with
  | edge h => exact ⟨_, h, .inl rfl⟩
  | @step i j k h o _ ih =>
    obtain ⟨v, hv, rfl|⟨ov,pv⟩⟩ := ih
    · exact ⟨_, hv, .inr ⟨o,.edge h⟩⟩
    · exact ⟨_, hv, .inr ⟨ov,.step h o pv⟩⟩

def Dir (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Path G r (r a) (r b)

def Fork (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, Other r i ∧ Path G r i (r a) ∧ Path G r i (r b)

structure Wiring (G : Graph (Fin n)) (r : R → Fin n) (p : Pa) where
  hr : Function.Injective r
  src : Bool → Fin n
  direct : ∀ i a, Sum.inl a ∈ p i → Dir G r a i
  hidden : ∀ i b, Sum.inr b ∈ p i → Other r (src b) ∧ Path G r (src b) (r i)
  c : Fin n → ℕ
  e : Codec c r
  u : ∀ i, Other r i → Zs ≃ Fin (c i)

namespace Wiring
variable (D : Wiring G r p)

open scoped Classical

def joinAt {V : Fin n → Type} (a : ∀ j, V (r j)) (b : ∀ i, Other r i → V i)
    (i : Fin n) : V i :=
  if h : ∃ j, r j = i then h.choose_spec ▸ a h.choose else b i h

theorem join_role {V : Fin n → Type} (hr : Function.Injective r)
    (a : ∀ j, V (r j)) (b : ∀ i, Other r i → V i) (j : R) :
    joinAt a b (r j) = a j := by
  have h : ∃ k, r k = r j := ⟨j, rfl⟩
  unfold joinAt
  rw [dite_eq_left h]
  have aux (k : R) (he : r k = r j) : (he ▸ a k : V (r j)) = a j := by
    obtain rfl := hr he
    rfl
  exact aux _ h.choose_spec

theorem join_other {V : Fin n → Type} (a : ∀ j, V (r j)) (b : ∀ i, Other r i → V i)
    {i : Fin n} (o : Other r i) : joinAt a b i = b i o := dite_eq_right o

def origin : Sg → Fin n := Sum.elim r D.src

def alive : Sg → Prop
  | .inl _ => True
  | .inr b => Other r (D.src b)

def seen (i : Fin n) (s : Sg) :=
  D.alive s ∧ (D.origin s = i ∨ Path G r (D.origin s) i)

def signals (z : Zs) (i : Fin n) : Zs := fun s => if D.seen i s then z s else false

def code (z : Zs) : Worlds D.c :=
  joinAt (V := fun i => Fin (D.c i))
    (fun a => D.e a (z (.inl a))) (fun i o => D.u i o (D.signals z i))

theorem read_role (z : Zs) (a : R) : D.code z (r a) = D.e a (z (.inl a)) :=
  join_role D.hr _ _ _

theorem read_other (z : Zs) {i : Fin n} (o : Other r i) :
    D.code z i = D.u i o (D.signals z i) := join_other _ _ o

theorem read_code (z : Zs) (a : R) : rd r D.e (D.code z) a = z (.inl a) := by
  simp [rd,read_role]

def ideal (z : Zs) : ∀ i, Fin (D.c i) → ℚ :=
  joinAt (V := fun i => Fin (D.c i) → ℚ)
    (fun a v => coin (p a) z ((D.e a).symm v))
    (fun i _ v => if v = D.code z i then 1 else 0)

theorem ideal_role (z : Zs) (a : R) :
    D.ideal z (r a) = fun v => coin (p a) z ((D.e a).symm v) :=
  join_role D.hr _ _ _

theorem ideal_other (z : Zs) {i : Fin n} (o : Other r i) :
    D.ideal z i = fun v => if v = D.code z i then 1 else 0 :=
  join_other _ _ o

theorem good (z : Zs) (i : Fin n) :
    (∀ v, 0 ≤ D.ideal z i v) ∧ ∑ v, D.ideal z i v = 1 := by
  by_cases h : ∃ j, r j = i
  · obtain ⟨a,rfl⟩ := h
    rw [ideal_role]
    exact ⟨fun v => ((coin_good _ _).1 _).le,
      ((D.e a).symm.sum_comp (coin (p a) z)).trans (coin_good _ _).2⟩
  · rw [ideal_other D z h]
    constructor
    · intro v; dsimp; split <;> norm_num
    · simp

theorem decode {i : Fin n} {z z' : Zs} (h : ∀ j ∈ G i, D.code z j = D.code z' j)
    {s : Sg} (ha : D.alive s) (hs : Path G r (D.origin s) i) : z s = z' s := by
  obtain ⟨v,hv,hv'⟩ := hs.last
  have eq := h v hv
  by_cases o : Other r v
  · have hc : D.seen v s := ⟨ha, hv'.elim (fun e => .inl e.symm) (fun e => .inr e.2)⟩
    rw [D.read_other z o, D.read_other z' o] at eq
    simpa [signals,hc] using congrFun ((D.u v o).injective eq) s
  · have ev := hv'.resolve_right (fun h => o h.1)
    subst v
    cases s with
    | inl a =>
      change D.code z (r a) = D.code z' (r a) at eq
      rw [read_role,read_role] at eq
      exact (D.e a).injective eq
    | inr b => exact False.elim (o ha)

theorem agree {i : Fin n} {z z' : Zs}
    (h : ∀ j ∈ G i, D.code z j = D.code z' j)
    (hk : ∀ b, D.src b = i → z (.inr b) = z' (.inr b)) :
    D.ideal z i = D.ideal z' i := by
  by_cases o : ∃ j, r j = i
  · obtain ⟨a,rfl⟩ := o
    have eq : (p a).filter z = (p a).filter z' := by
      apply List.filter_congr
      intro s hs
      cases s with
      | inl j => exact D.decode h trivial (D.direct a j hs)
      | inr b => exact D.decode h (D.hidden a b hs).1 (D.hidden a b hs).2
    rw [ideal_role,ideal_role]
    simp only [coin,eq]
  · have eq : D.signals z i = D.signals z' i := by
      funext s
      unfold signals
      split
      · next hs =>
          rcases hs.2 with e | e
          · cases s with
            | inl a => exact False.elim (o ⟨a,e⟩)
            | inr b => exact hk b e
          · exact D.decode h hs.1 e
      · rfl
    rw [D.ideal_other z o, D.ideal_other z' o, D.read_other z o, D.read_other z' o,eq]

-- Extend the ideal tables to arbitrary parent values by choosing a compatible
-- signal assignment whenever one exists.
def viewAt (i : Fin n) (x : Worlds D.c) (h k : Bool) :
    ((j : Fin n) → Option (Fin (D.c j))) × (Bool → Option Bool) :=
  (fun j => if j ∈ G i then some (x j) else none,
   fun b => if D.src b = i then some (if b then k else h) else none)

def viewCode (i : Fin n) (z : Zs) :=
  D.viewAt i (D.code z) (z (.inr false)) (z (.inr true))

def localTab (h k : Bool) : Tab D.c := fun i x =>
  D.ideal (Function.invFun (D.viewCode i) (D.viewAt i x h k)) i

theorem local_match (i : Fin n) (z : Zs) :
    D.localTab (z (.inr false)) (z (.inr true)) i (D.code z) = D.ideal z i := by
  let z' := Function.invFun (D.viewCode i) (D.viewCode i z)
  have e : D.viewCode i z' = D.viewCode i z := Function.invFun_eq ⟨z,rfl⟩
  change D.ideal z' i = _
  apply D.agree
  · intro j hj
    simpa [viewCode,viewAt,hj] using congrFun (congrArg Prod.fst e) j
  · intro b hb
    have eq := congrFun (congrArg Prod.snd e) b
    cases b <;> simpa [viewCode,viewAt,hb] using eq

theorem local_ok (h k : Bool) : Proper G (D.localTab h k) where
  loc i x y e := by
    have he : D.viewAt i x h k = D.viewAt i y h k := by
      refine Prod.ext (funext fun j => ?_) rfl
      by_cases hj : j ∈ G i
      · simp [viewAt,hj,e j hj]
      · simp [viewAt,hj]
    simp only [localTab,he]
  nn i x v := (D.good _ i).1 v
  total i x := (D.good _ i).2

theorem first {i : Fin n} (hi : i ≠ D.src false) (h k : Bool) (x : Worlds D.c) :
    D.localTab h k i x = D.localTab false k i x := by
  have he : D.viewAt i x h k = D.viewAt i x false k := by
    refine Prod.ext rfl (funext fun b => ?_)
    cases b <;> simp [viewAt, Ne.symm hi]
  simp only [localTab,he]

theorem second {i : Fin n} (hi : i ≠ D.src true) (h k : Bool) (x : Worlds D.c) :
    D.localTab h k i x = D.localTab h false i x := by
  have he : D.viewAt i x h k = D.viewAt i x h false := by
    refine Prod.ext rfl (funext fun b => ?_)
    cases b <;> simp [viewAt, Ne.symm hi]
  simp only [localTab,he]

end Wiring
end

/- First hold the two extra bits fixed. Acyclicity forces all intermediate
values given the role bits, and their factors are one. Averaging each bit
at its source gives the desired marginal law, even for coincident sources. -/

set_option maxHeartbeats 350000
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {p : Pa} {c : Fin n → ℕ}

def avg (P Q : Tab c) : Tab c := fun i x v => (P i x v + Q i x v) / 2

theorem avg_proper {P Q : Tab c} (hp : Proper G P) (hq : Proper G Q) :
    Proper G (avg P Q) where
  loc i x y e := by funext v; simp only [avg,hp.loc i x y e,hq.loc i x y e]
  nn i x v := div_nonneg (add_nonneg (hp.nn i x v) (hq.nn i x v)) (by norm_num)
  total i x := by
    simp only [avg, ← sum_div, sum_add_distrib,hp.total,hq.total]
    norm_num

-- A bit randomized at one vertex gives the mean of the two products.
theorem avg_mass {P Q : Tab c} (u : Fin n) (h : ∀ i, i ≠ u → ∀ x, P i x = Q i x)
    (e : Codec c r) (x0 : Worlds c) (d : Bool) (w : W) :
    mass r e (full r x0 d (avg P Q)) w =
    (mass r e (full r x0 d P) w + mass r e (full r x0 d Q) w) / 2 := by
  unfold mass
  rw [← sum_add_distrib, sum_div]
  refine sum_congr rfl fun x _ => ?_
  have hf (i) : factor r x0 d (avg P Q) x i =
      (factor r x0 d P x i + factor r x0 d Q x i) / 2 := by
    unfold factor avg
    split <;> ring
  have he (i) (hi : i ≠ u) : factor r x0 d P x i = factor r x0 d Q x i := by
    simp only [factor,h i hi x]
  have hA : ∏ i ∈ univ.erase u, factor r x0 d (avg P Q) x i =
      ∏ i ∈ univ.erase u, factor r x0 d Q x i := by
    refine prod_congr rfl fun i hi => ?_
    rw [hf,he i (mem_erase.mp hi).1]
    ring
  have hP : ∏ i ∈ univ.erase u, factor r x0 d P x i =
      ∏ i ∈ univ.erase u, factor r x0 d Q x i :=
    prod_congr rfl fun i hi => he i (mem_erase.mp hi).1
  unfold full
  rw [← mul_prod_erase _ _ (mem_univ u), ← mul_prod_erase _ (factor r x0 d P x) (mem_univ u),
    ← mul_prod_erase _ (factor r x0 d Q x) (mem_univ u), hA,hP,hf]
  ring

namespace Wiring
variable (D : Wiring G r p)

def base := D.code (fun _ => true)

theorem at_code (d h k : Bool) (w : W) :
    full r D.base d (D.localTab h k) (D.code (pack w h k)) = row p d w h k := by
  let z := pack w h k
  let f := factor r D.base d (D.localTab h k) (D.code z)
  have hm (i) : D.localTab h k i (D.code z) = D.ideal z i := D.local_match i z
  have ho (i) (hi : Other r i) : f i = 1 := by
    have hn : i ≠ r 0 := fun he => hi ⟨0,he.symm⟩
    simp [f,factor,hn,hm,D.ideal_other z hi]
  have ha (a : R) :
      f (r a) = if d = true ∧ a = 0 then (if w a then 1 else 0)
        else coin (p a) z (w a) := by
    unfold f factor
    rw [hm, D.ideal_role, D.read_role, base, D.read_role]
    simp only [D.hr.eq_iff, Equiv.apply_eq_iff_eq, Equiv.symm_apply_apply]
    rfl
  have hc : ∏ i ∈ (univ.image r)ᶜ, f i = 1 := by
    refine prod_eq_one fun i hi => ho _ ?_
    simpa [Other] using hi
  change (∏ i, f i) = _
  rw [← prod_mul_prod_compl (univ.image r), hc, mul_one, prod_image D.hr.injOn, Fin.prod_univ_four]
  rw [ha, ha, ha, ha]
  simp [row,z,show (1:R) ≠ 0 by decide,show (2:R) ≠ 0 by decide,show (3:R) ≠ 0 by decide]

theorem forced (hG : Acyclic G) (d h k : Bool) (w : W) (x : Worlds D.c)
    (hx : rd r D.e x = w) (hn : full r D.base d (D.localTab h k) x ≠ 0) :
    x = D.code (pack w h k) := by
  obtain ⟨ρ,hρ⟩ := hG
  let z := pack w h k
  have he := prod_ne_zero_iff.mp hn
  funext i
  induction i using (measure ρ).wf.induction with
  | h i ih =>
    by_cases hi : ∃ a, r a = i
    · obtain ⟨a,rfl⟩ := hi
      rw [read_role]
      exact (D.e a).symm_apply_eq.mp (congrFun hx a)
    · have hi' : i ≠ r 0 := fun he => hi ⟨0,he.symm⟩
      have hf := he i (mem_univ _)
      have hl := (D.local_ok h k).loc i x (D.code z) (fun j hj => ih j (hρ i j hj))
      have hm : D.localTab h k i (D.code z) = D.ideal z i := D.local_match i z
      by_contra hc
      change x i ≠ D.code z i at hc
      simp [factor,hi',hl,hm,D.ideal_other z hi,hc] at hf

theorem mass_one (hG : Acyclic G) (d h k : Bool) (w : W) :
    mass r D.e (full r D.base d (D.localTab h k)) w = row p d w h k := by
  unfold mass
  have hw : rd r D.e (D.code (pack w h k)) = w := funext fun i => D.read_code _ i
  rw [sum_eq_single_of_mem (D.code (pack w h k)) (by simp [hw]),D.at_code]
  intro x hx hne
  exact Classical.byContradiction fun hn =>
    hne (D.forced hG d h k w x (mem_filter.mp hx).2 hn)

def pair (h : Bool) := avg (D.localTab h true) (D.localTab h false)

theorem realizes (hG : Acyclic G) (d : Bool) (w : W) :
    mass r D.e (full r D.base d (avg (D.pair true) (D.pair false))) w = law p d w := by
  have h1 : ∀ i, i ≠ D.src false → ∀ x, D.pair true i x = D.pair false i x := by
    intro i hi x
    funext v
    simp only [pair,avg,D.first hi]
  have h2 (h : Bool) : mass r D.e (full r D.base d (D.pair h)) w =
      (row p d w h true + row p d w h false) / 2 := by
    unfold pair
    rw [avg_mass (D.src true) (fun _ hi x => D.second hi h true x), D.mass_one hG, D.mass_one hG]
  rw [avg_mass (D.src false) h1,h2,h2]
  unfold law bs
  ring

theorem consequence (hG : Acyclic G) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (D : Wiring G r p) : score p = target p := by
  refine transfer D.hr hv D.e (fun i => (D.base i).isLt.bot_lt) D.base
    (fun i => D.read_code _ i) _ ?_ p (D.realizes hG)
  exact avg_proper (avg_proper (D.local_ok _ _) (D.local_ok _ _))
    (avg_proper (D.local_ok _ _) (D.local_ok _ _))

end Wiring
end

section Countermodels
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def sees (G : Graph (Fin n)) (r : R → Fin n) (s : Bool → Fin n) (a : R) : Sg → Prop
  | .inl j => Dir G r j a
  | .inr b => Other r (s b) ∧ Path G r (s b) (r a)

def readsAll (G : Graph (Fin n)) (r : R → Fin n) (s : Bool → Fin n)
    (a : R) (l : List Sg) := ∀ i ∈ l, sees G r s a i

theorem reject (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (s : Bool → Fin n) (t y a b : List Sg)
    (h0 : readsAll G r s 0 t) (h1 : readsAll G r s 1 y)
    (h2 : readsAll G r s 2 a) (h3 : readsAll G r s 3 b)
    (hne : score (vec t y a b) ≠ target (vec t y a b)) : False := by
  classical
  let p : Pa := vec t y a b
  have hall : ∀ j, readsAll G r s j (p j) := four h0 h1 h2 h3
  let c (i : Fin n) := if Other r i then Fintype.card Zs else Fintype.card Bool
  have ec : Codec c r := fun j => Fintype.equivFinOfCardEq (by
    have hj : ¬ Other r (r j) := fun hn => hn ⟨j,rfl⟩
    simp [c,hj])
  have uc : ∀ i, Other r i → Zs ≃ Fin (c i) := fun i hi =>
    Fintype.equivFinOfCardEq (by simp [c,hi])
  exact hne (Wiring.consequence (p := p) hG hv
    ⟨hr, s, fun j a h => hall j (.inl a) h, fun j b h => hall j (.inr b) h, c, ec, uc⟩)

end Countermodels

/- Each obstruction uses just the indicated paths and common ancestors.
The kernel checks the discrepancy of the small rational expressions. -/

section Obstructions
set_option maxHeartbeats 3000000
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem obstruction0 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h10 : Dir G r 1 0) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [.inl 1] [] [] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction1 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hb01 : Fork G r 0 1) : False := by
  obtain ⟨ub01,ob01,fb01,gb01⟩ := hb01
  apply reject hG hr hv (fun b => if b then r 0 else ub01)
    [.inr false] [.inr false] [] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction2 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h01 : Dir G r 0 1) (h02 : Dir G r 0 2) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 0] [.inl 0] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction3 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h01 : Dir G r 0 1) (h13 : Dir G r 1 3) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 0] [] [.inl 1]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction4 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h01 : Dir G r 0 1) (h20 : Dir G r 2 0) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [.inl 2] [.inl 0] [] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction5 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h01 : Dir G r 0 1) (h21 : Dir G r 2 1) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 0, .inl 2] [] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction6 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h01 : Dir G r 0 1) (hb02 : Fork G r 0 2) : False := by
  obtain ⟨ub02,ob02,fb02,gb02⟩ := hb02
  apply reject hG hr hv (fun b => if b then r 0 else ub02)
    [.inr false] [.inl 0] [.inr false] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction7 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h01 : Dir G r 0 1) (hb12 : Fork G r 1 2) : False := by
  obtain ⟨ub12,ob12,fb12,gb12⟩ := hb12
  apply reject hG hr hv (fun b => if b then r 0 else ub12)
    [] [.inl 0, .inr false] [.inr false] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction8 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h02 : Dir G r 0 2) (h12 : Dir G r 1 2) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [] [.inl 0, .inl 1] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction9 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h02 : Dir G r 0 2) (h21 : Dir G r 2 1) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 2] [.inl 0] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction10 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h02 : Dir G r 0 2) (hb12 : Fork G r 1 2) : False := by
  obtain ⟨ub12,ob12,fb12,gb12⟩ := hb12
  apply reject hG hr hv (fun b => if b then r 0 else ub12)
    [] [.inr false] [.inl 0, .inr false] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction11 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h03 : Dir G r 0 3) (h13 : Dir G r 1 3) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [] [] [.inl 0, .inl 1]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction12 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h03 : Dir G r 0 3) (h31 : Dir G r 3 1) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 3] [] [.inl 0]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction13 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h03 : Dir G r 0 3) (hb13 : Fork G r 1 3) : False := by
  obtain ⟨ub13,ob13,fb13,gb13⟩ := hb13
  apply reject hG hr hv (fun b => if b then r 0 else ub13)
    [] [.inr false] [] [.inl 0, .inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction14 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h12 : Dir G r 1 2) (h13 : Dir G r 1 3) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [] [.inl 1] [.inl 1]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction15 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h12 : Dir G r 1 2) (h20 : Dir G r 2 0) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [.inl 2] [] [.inl 1] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction16 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h12 : Dir G r 1 2) (h31 : Dir G r 3 1) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 3] [.inl 1] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction17 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h12 : Dir G r 1 2) (h32 : Dir G r 3 2) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [] [.inl 1, .inl 3] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction18 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h12 : Dir G r 1 2) (hb02 : Fork G r 0 2) : False := by
  obtain ⟨ub02,ob02,fb02,gb02⟩ := hb02
  apply reject hG hr hv (fun b => if b then r 0 else ub02)
    [.inr false] [] [.inl 1, .inr false] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction19 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h12 : Dir G r 1 2) (hb13 : Fork G r 1 3) : False := by
  obtain ⟨ub13,ob13,fb13,gb13⟩ := hb13
  apply reject hG hr hv (fun b => if b then r 0 else ub13)
    [] [.inr false] [.inl 1] [.inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction20 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h12 : Dir G r 1 2) (hb23 : Fork G r 2 3) : False := by
  obtain ⟨ub23,ob23,fb23,gb23⟩ := hb23
  apply reject hG hr hv (fun b => if b then r 0 else ub23)
    [] [] [.inl 1, .inr false] [.inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction21 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h13 : Dir G r 1 3) (h21 : Dir G r 2 1) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 2] [] [.inl 1]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction22 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h13 : Dir G r 1 3) (h23 : Dir G r 2 3) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [] [] [.inl 1, .inl 2]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction23 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h13 : Dir G r 1 3) (hb03 : Fork G r 0 3) : False := by
  obtain ⟨ub03,ob03,fb03,gb03⟩ := hb03
  apply reject hG hr hv (fun b => if b then r 0 else ub03)
    [.inr false] [] [] [.inl 1, .inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction24 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h13 : Dir G r 1 3) (hb12 : Fork G r 1 2) : False := by
  obtain ⟨ub12,ob12,fb12,gb12⟩ := hb12
  apply reject hG hr hv (fun b => if b then r 0 else ub12)
    [] [.inr false] [.inr false] [.inl 1]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction25 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h13 : Dir G r 1 3) (hb23 : Fork G r 2 3) : False := by
  obtain ⟨ub23,ob23,fb23,gb23⟩ := hb23
  apply reject hG hr hv (fun b => if b then r 0 else ub23)
    [] [] [.inr false] [.inl 1, .inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction26 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h20 : Dir G r 2 0) (h21 : Dir G r 2 1) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [.inl 2] [.inl 2] [] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction27 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h20 : Dir G r 2 0) (hb12 : Fork G r 1 2) : False := by
  obtain ⟨ub12,ob12,fb12,gb12⟩ := hb12
  apply reject hG hr hv (fun b => if b then r 0 else ub12)
    [.inl 2] [.inr false] [.inr false] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction28 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h21 : Dir G r 2 1) (hb02 : Fork G r 0 2) : False := by
  obtain ⟨ub02,ob02,fb02,gb02⟩ := hb02
  apply reject hG hr hv (fun b => if b then r 0 else ub02)
    [.inr false] [.inl 2] [.inr false] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction29 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h23 : Dir G r 2 3) (hb13 : Fork G r 1 3) : False := by
  obtain ⟨ub13,ob13,fb13,gb13⟩ := hb13
  apply reject hG hr hv (fun b => if b then r 0 else ub13)
    [] [.inr false] [] [.inl 2, .inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction30 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h32 : Dir G r 3 2) (hb12 : Fork G r 1 2) : False := by
  obtain ⟨ub12,ob12,fb12,gb12⟩ := hb12
  apply reject hG hr hv (fun b => if b then r 0 else ub12)
    [] [.inr false] [.inl 3, .inr false] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction31 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hb02 : Fork G r 0 2) (hb12 : Fork G r 1 2) : False := by
  obtain ⟨ub02,ob02,fb02,gb02⟩ := hb02
  obtain ⟨ub12,ob12,fb12,gb12⟩ := hb12
  apply reject hG hr hv (fun b => if b then ub12 else ub02)
    [.inr false] [.inr true] [.inr false, .inr true] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction32 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hb03 : Fork G r 0 3) (hb13 : Fork G r 1 3) : False := by
  obtain ⟨ub03,ob03,fb03,gb03⟩ := hb03
  obtain ⟨ub13,ob13,fb13,gb13⟩ := hb13
  apply reject hG hr hv (fun b => if b then ub13 else ub03)
    [.inr false] [.inr true] [] [.inr false, .inr true]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction33 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hb12 : Fork G r 1 2) (hb23 : Fork G r 2 3) : False := by
  obtain ⟨ub12,ob12,fb12,gb12⟩ := hb12
  obtain ⟨ub23,ob23,fb23,gb23⟩ := hb23
  apply reject hG hr hv (fun b => if b then ub23 else ub12)
    [] [.inr false] [.inr false, .inr true] [.inr true]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction34 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hb13 : Fork G r 1 3) (hb23 : Fork G r 2 3) : False := by
  obtain ⟨ub13,ob13,fb13,gb13⟩ := hb13
  obtain ⟨ub23,ob23,fb23,gb23⟩ := hb23
  apply reject hG hr hv (fun b => if b then ub23 else ub13)
    [] [.inr false] [.inr true] [.inr false, .inr true]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction35 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h01 : Dir G r 0 1) (h03 : Dir G r 0 3) (h23 : Dir G r 2 3) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 0] [] [.inl 0, .inl 2]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction36 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h01 : Dir G r 0 1) (h03 : Dir G r 0 3) (hb23 : Fork G r 2 3) : False := by
  obtain ⟨ub23,ob23,fb23,gb23⟩ := hb23
  apply reject hG hr hv (fun b => if b then r 0 else ub23)
    [] [.inl 0] [.inr false] [.inl 0, .inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction37 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h01 : Dir G r 0 1) (h23 : Dir G r 2 3) (hb03 : Fork G r 0 3) : False := by
  obtain ⟨ub03,ob03,fb03,gb03⟩ := hb03
  apply reject hG hr hv (fun b => if b then r 0 else ub03)
    [.inr false] [.inl 0] [] [.inl 2, .inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction38 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h01 : Dir G r 0 1) (hb03 : Fork G r 0 3) (hb23 : Fork G r 2 3) : False := by
  obtain ⟨ub03,ob03,fb03,gb03⟩ := hb03
  obtain ⟨ub23,ob23,fb23,gb23⟩ := hb23
  apply reject hG hr hv (fun b => if b then ub23 else ub03)
    [.inr false] [.inl 0] [.inr true] [.inr false, .inr true]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction39 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h02 : Dir G r 0 2) (h23 : Dir G r 2 3) (h31 : Dir G r 3 1) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 3] [.inl 0] [.inl 2]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction40 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h03 : Dir G r 0 3) (h12 : Dir G r 1 2) (h23 : Dir G r 2 3) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [] [.inl 1] [.inl 0, .inl 2]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction41 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h03 : Dir G r 0 3) (h21 : Dir G r 2 1) (h23 : Dir G r 2 3) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 2] [] [.inl 0, .inl 2]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction42 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h03 : Dir G r 0 3) (h21 : Dir G r 2 1) (hb23 : Fork G r 2 3) : False := by
  obtain ⟨ub23,ob23,fb23,gb23⟩ := hb23
  apply reject hG hr hv (fun b => if b then r 0 else ub23)
    [] [.inl 2] [.inr false] [.inl 0, .inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction43 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h03 : Dir G r 0 3) (h23 : Dir G r 2 3) (hb12 : Fork G r 1 2) : False := by
  obtain ⟨ub12,ob12,fb12,gb12⟩ := hb12
  apply reject hG hr hv (fun b => if b then r 0 else ub12)
    [] [.inr false] [.inr false] [.inl 0, .inl 2]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction44 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h12 : Dir G r 1 2) (h23 : Dir G r 2 3) (h30 : Dir G r 3 0) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [.inl 3] [] [.inl 1] [.inl 2]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction45 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h12 : Dir G r 1 2) (h23 : Dir G r 2 3) (hb03 : Fork G r 0 3) : False := by
  obtain ⟨ub03,ob03,fb03,gb03⟩ := hb03
  apply reject hG hr hv (fun b => if b then r 0 else ub03)
    [.inr false] [] [.inl 1] [.inl 2, .inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction46 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h21 : Dir G r 2 1) (h23 : Dir G r 2 3) (h30 : Dir G r 3 0) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [.inl 3] [.inl 2] [] [.inl 2]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction47 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h21 : Dir G r 2 1) (h23 : Dir G r 2 3) (h31 : Dir G r 3 1) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 2, .inl 3] [] [.inl 2]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction48 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h21 : Dir G r 2 1) (h23 : Dir G r 2 3) (hb03 : Fork G r 0 3) : False := by
  obtain ⟨ub03,ob03,fb03,gb03⟩ := hb03
  apply reject hG hr hv (fun b => if b then r 0 else ub03)
    [.inr false] [.inl 2] [] [.inl 2, .inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction49 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h21 : Dir G r 2 1) (h30 : Dir G r 3 0) (h32 : Dir G r 3 2) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [.inl 3] [.inl 2] [.inl 3] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction50 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h21 : Dir G r 2 1) (h30 : Dir G r 3 0) (hb23 : Fork G r 2 3) : False := by
  obtain ⟨ub23,ob23,fb23,gb23⟩ := hb23
  apply reject hG hr hv (fun b => if b then r 0 else ub23)
    [.inl 3] [.inl 2] [.inr false] [.inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction51 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h21 : Dir G r 2 1) (h31 : Dir G r 3 1) (h32 : Dir G r 3 2) : False := by
  apply reject hG hr hv (fun _ => r 0)
    [] [.inl 2, .inl 3] [.inl 3] []
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction52 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h21 : Dir G r 2 1) (h31 : Dir G r 3 1) (hb23 : Fork G r 2 3) : False := by
  obtain ⟨ub23,ob23,fb23,gb23⟩ := hb23
  apply reject hG hr hv (fun b => if b then r 0 else ub23)
    [] [.inl 2, .inl 3] [.inr false] [.inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction53 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h21 : Dir G r 2 1) (h32 : Dir G r 3 2) (hb03 : Fork G r 0 3) : False := by
  obtain ⟨ub03,ob03,fb03,gb03⟩ := hb03
  apply reject hG hr hv (fun b => if b then r 0 else ub03)
    [.inr false] [.inl 2] [.inl 3] [.inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction54 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h21 : Dir G r 2 1) (h32 : Dir G r 3 2) (hb13 : Fork G r 1 3) : False := by
  obtain ⟨ub13,ob13,fb13,gb13⟩ := hb13
  apply reject hG hr hv (fun b => if b then r 0 else ub13)
    [] [.inl 2, .inr false] [.inl 3] [.inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction55 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h21 : Dir G r 2 1) (hb03 : Fork G r 0 3) (hb23 : Fork G r 2 3) : False := by
  obtain ⟨ub03,ob03,fb03,gb03⟩ := hb03
  obtain ⟨ub23,ob23,fb23,gb23⟩ := hb23
  apply reject hG hr hv (fun b => if b then ub23 else ub03)
    [.inr false] [.inl 2] [.inr true] [.inr false, .inr true]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction56 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h23 : Dir G r 2 3) (h30 : Dir G r 3 0) (hb12 : Fork G r 1 2) : False := by
  obtain ⟨ub12,ob12,fb12,gb12⟩ := hb12
  apply reject hG hr hv (fun b => if b then r 0 else ub12)
    [.inl 3] [.inr false] [.inr false] [.inl 2]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction57 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h23 : Dir G r 2 3) (h31 : Dir G r 3 1) (hb12 : Fork G r 1 2) : False := by
  obtain ⟨ub12,ob12,fb12,gb12⟩ := hb12
  apply reject hG hr hv (fun b => if b then r 0 else ub12)
    [] [.inl 3, .inr false] [.inr false] [.inl 2]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

theorem obstruction58 (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (h23 : Dir G r 2 3) (hb03 : Fork G r 0 3) (hb12 : Fork G r 1 2) : False := by
  obtain ⟨ub03,ob03,fb03,gb03⟩ := hb03
  obtain ⟨ub12,ob12,fb12,gb12⟩ := hb12
  apply reject hG hr hv (fun b => if b then ub12 else ub03)
    [.inr false] [.inr true] [.inr true] [.inl 2, .inr false]
  case hne => decide +kernel
  all_goals simp_all [readsAll, sees]

end Obstructions

/- For each separation, U contains all ancestral roles and L is the
side containing X. Colour each ancestral vertex by its first role below it.
Forks ensure consistency of this choice. The directed path conditions
make each unconditioned parent agree with its child, so they also handle
the moral edges between parents of a conditioned child. -/

section Separation
set_option maxHeartbeats 300000
variable {n : ℕ} {G H : Graph (Fin n)} {r : R → Fin n}

theorem Path.mono {i j : Fin n} (hp : Path H r i j) (hs : H.Sub G) :
    Path G r i j := by
  induction hp with
  | edge h => exact .edge (hs _ h)
  | step h o _ ih => exact .step (hs _ h) o ih

theorem Path.start {i j : Fin n} (hp : Path G r i j) : ∃ k, i ∈ G k := by
  cases hp with
  | edge h => exact ⟨_,h⟩
  | step h _ _ => exact ⟨_,h⟩

theorem Fork.flip {i j : R} (hf : Fork G r i j) : Fork G r j i := by
  obtain ⟨u,o,h,k⟩ := hf
  exact ⟨u,o,k,h⟩

-- A node in the ancestral set has a first role below it.
def Leg (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) (a : R) :=
  i = r a ∨ (Other r i ∧ Path G r i (r a))

theorem Leg.role {a b : R} (h : Leg G r (r a) b) (hr : Function.Injective r) :
    a = b := hr (h.resolve_right (fun ho => ho.1 ⟨a,rfl⟩))

theorem Leg.up {i j : Fin n} {a : R} (h : Leg G r i a) (hj : j ∈ G i) :
    Path G r j (r a) := by
  rcases h with rfl|⟨o,h⟩
  · exact .edge hj
  · exact .step hj o h

theorem parents_mem {ι : Type} [Fintype ι] [DecidableEq ι] (g : Graph ι) (s : Finset ι) (i : ι) :
    i ∈ addParents g s ↔ i ∈ s ∨ ∃ j ∈ s, i ∈ g j := by simp [addParents]

theorem neighbours_mem {ι : Type} [Fintype ι] [DecidableEq ι] (g : Graph ι) (a z s : Finset ι) (i : ι) :
    i ∈ addNeighbours g a z s ↔ i ∈ s ∨ i ∉ z ∧ ∃ j ∈ s, moralAdj g a j i := by simp [addNeighbours]

theorem closed_anc {U : List R} (hd : ∀ a b, Dir G r a b → b ∈ U → a ∈ U)
    {X : Finset (Fin n)} (hx : ∀ i ∈ X, ∃ a ∈ U, i = r a) :
    ∀ i ∈ ancestors G X, ∃ a ∈ U, Leg G r i a := by
  unfold ancestors
  induction Fintype.card (Fin n) with
  | zero =>
    intro i hi
    obtain ⟨a,ha,he⟩ := hx i hi
    exact ⟨a,ha,.inl he⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases (parents_mem _ _ _).mp hi with hi|hi
    · exact ih i hi
    obtain ⟨j,hj,hij⟩ := hi
    obtain ⟨b,hb,leg⟩ := ih j hj
    have path := leg.up hij
    by_cases h : ∃ a, r a = i
    · obtain ⟨a,rfl⟩ := h
      exact ⟨a,hd a b path hb,.inl rfl⟩
    · exact ⟨b,hb,.inr ⟨h,path⟩⟩

-- A two-colouring constant across all usable moral edges separates the sides.
theorem moral_dir {X Y Z : Finset (Fin n)} (v : Fin n → Prop)
    (hx : ∀ i ∈ X, v i) (hy : ∀ i ∈ Y, ¬ v i)
    (hp : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), ∀ j ∈ G i, j ∉ Z → (v j ↔ v i)) :
    DSepDir G X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  have h (k : ℕ) : ∀ i ∈ (addNeighbours G A Z)^[k] (X \ Z), i ∉ Z ∧ v i := by
    induction k with
    | zero =>
      intro i hi
      exact ⟨(mem_sdiff.mp hi).2,hx i (mem_sdiff.mp hi).1⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases (neighbours_mem _ _ _ _ _).mp hi with hi|hi
      · exact ih i hi
      obtain ⟨hiZ,j,hj,hjA,hiA,adj⟩ := hi
      obtain ⟨hjZ,hv⟩ := ih j hj
      refine ⟨hiZ,?_⟩
      rcases adj with e|e|⟨c,hc,hjc,hic⟩
      · exact (hp j hjA i e hiZ).mpr hv
      · exact (hp i hiA j e hjZ).mp hv
      · exact (hp c hc i hic hiZ).mpr ((hp c hc j hjc hjZ).mp hv)
  exact disjoint_left.mpr fun i hi hi' =>
    hy i (mem_sdiff.mp hi').1 (h (Fintype.card (Fin n)) i hi).2

theorem moral_sep {X Y Z : Finset (Fin n)} (v : Fin n → Prop)
    (hx : ∀ i ∈ X, v i) (hy : ∀ i ∈ Y, ¬ v i)
    (hp : ∀ i ∈ ancestors G (X ∪ Y ∪ Z), ∀ j ∈ G i, j ∉ Z → (v j ↔ v i)) :
    DSep G X Y Z := by
  refine ⟨moral_dir v hx hy hp, moral_dir (fun i => ¬v i) hy (fun i hi h => h (hx i hi)) ?_⟩
  rw [union_comm Y X]
  exact fun i hi j hj hz => not_congr (hp i hi j hj hz)

theorem role_mem {i : Fin n} {s : List R} : i ∈ roleSet r s ↔ ∃ a ∈ s, i = r a := by
  simp [roleSet,eq_comm]

theorem lift_sep (hr : Function.Injective r) {X Y Z U L : List R}
    (hx : ∀ a ∈ X, a ∈ U ∧ a ∈ L) (hy : ∀ a ∈ Y, a ∈ U ∧ a ∉ L)
    (hz : ∀ a ∈ Z, a ∈ U)
    (hd : ∀ a b, Dir G r a b → b ∈ U → a ∈ U ∧ (a ∉ Z → (a ∈ L ↔ b ∈ L)))
    (hb : ∀ a b, Fork G r a b → a ∈ U → b ∈ U → (a ∈ L ↔ b ∈ L)) :
    DSep G (roleSet r X) (roleSet r Y) (roleSet r Z) := by
  let v := fun i => ∃ a ∈ U, Leg G r i a ∧ a ∈ L
  have same (i a) (ha : a ∈ U) (leg : Leg G r i a) : v i ↔ a ∈ L := by
    refine ⟨?_,fun h => ⟨a,ha,leg,h⟩⟩
    rintro ⟨b,hb',leg',hl⟩
    rcases leg with rfl|⟨oi,pa⟩
    · rwa [leg'.role hr]
    rcases leg' with rfl|⟨_,pb⟩
    · exact (oi ⟨b,rfl⟩).elim
    exact (hb b a ⟨i,oi,pb,pa⟩ hb' ha).mp hl
  apply moral_sep v
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := role_mem.mp hi
    exact ⟨a,(hx a ha).1,.inl rfl,(hx a ha).2⟩
  · intro i hi
    obtain ⟨a,ha,rfl⟩ := role_mem.mp hi
    exact fun h => (hy a ha).2 ((same _ _ (hy a ha).1 (.inl rfl)).mp h)
  · intro i hi j hj hjz
    obtain ⟨a,ha,leg⟩ := closed_anc (r := r) (U := U)
      (fun a b h h' => (hd a b h h').1) (X := roleSet r X ∪ roleSet r Y ∪ roleSet r Z)
      (by
        intro i hi'
        simp only [mem_union,role_mem] at hi'
        rcases hi' with (⟨a,h,rfl⟩|⟨a,h,rfl⟩)|⟨a,h,rfl⟩
        · exact ⟨_,(hx a h).1,rfl⟩
        · exact ⟨_,(hy a h).1,rfl⟩
        · exact ⟨_,hz a h,rfl⟩) i hi
    rw [same i a ha leg]
    by_cases hj' : ∃ b, r b = j
    · obtain ⟨b,rfl⟩ := hj'
      obtain ⟨hb',he⟩ := hd b a (leg.up hj) ha
      exact (same _ b hb' (.inl rfl)).trans (he fun h => hjz (role_mem.mpr ⟨b,h,rfl⟩))
    · exact same j a ha (.inr ⟨hj',leg.up hj⟩)

end Separation

/- A bound on directed paths and forks suffices to check several cuts.
Test checks closure and colour agreement on this bound. The Boolean c
says whether outgoing edges at T are removed. -/

set_option maxHeartbeats 160000

section Certificates
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
abbrev Pairs := List (R × R)
def AllIn {α : Type} (l : List α) (v : α → Prop) := ∀ a ∈ l, v a
instance {α : Type} (l : List α) (v : α → Prop) [DecidablePred v] :
    Decidable (AllIn l v) := List.decidableBAll v l

structure Bounds (G : Graph (Fin n)) (r : R → Fin n) (D B : Pairs) : Prop where
  dir : ∀ a b, Dir G r a b → a = b ∨ (a,b) ∈ D
  fork : ∀ a b, Fork G r a b → a = b ∨ (a,b) ∈ B ∨ (b,a) ∈ B

def crop (c : Bool) (G : Graph (Fin n)) (r : R → Fin n) :=
  if c then under G {r 0} else G

def Test (D B : Pairs) (c : Bool) (X Y Z U L : List R) : Prop :=
  (AllIn X fun a => a ∈ U ∧ a ∈ L) ∧ (AllIn Y fun a => a ∈ U ∧ a ∉ L) ∧ (AllIn Z fun a => a ∈ U) ∧
  (AllIn D fun e => (c = true → e.1 ≠ 0) → e.2 ∈ U →
    e.1 ∈ U ∧ (e.1 ∉ Z → (e.1 ∈ L ↔ e.2 ∈ L))) ∧
  (AllIn B fun e => e.1 ∈ U → e.2 ∈ U → (e.1 ∈ L ↔ e.2 ∈ L))

instance (D B : Pairs) (c : Bool) (X Y Z U L : List R) :
    Decidable (Test D B c X Y Z U L) := by
  unfold Test
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

def NoT (D : Pairs) (U : List R) : Prop :=
  3 ∈ U ∧ 0 ∉ U ∧ AllIn D fun e => e.2 ∈ U → e.1 ∈ U

instance (D : Pairs) (U : List R) : Decidable (NoT D U) := by unfold NoT; infer_instance

variable {D B : Pairs}

theorem Bounds.sep (h : Bounds G r D B) (hr : Function.Injective r)
    {c : Bool} {X Y Z U L : List R} (hc : Test D B c X Y Z U L) :
    DSep (crop c G r) (roleSet r X) (roleSet r Y) (roleSet r Z) := by
  have hs : (crop c G r).Sub G := by
    intro i
    cases c
    · exact Subset.rfl
    · exact sdiff_subset
  obtain ⟨hx,hy,hz,hd,hb⟩ := hc
  apply lift_sep hr hx hy hz
  · intro a b hp hbu
    rcases h.dir a b (Path.mono hp hs) with rfl|hmem
    · exact ⟨hbu,fun _ => Iff.rfl⟩
    refine hd (a,b) hmem ?_ hbu
    rintro rfl ha
    change a = 0 at ha
    subst a
    obtain ⟨k,hk⟩ := Path.start hp
    exact (mem_sdiff.mp hk).2 (mem_singleton_self _)
  · rintro a b ⟨u,o,ha,hb'⟩ hau hbu
    rcases h.fork a b ⟨u,o,ha.mono hs,hb'.mono hs⟩ with rfl|hm|hm
    · rfl
    · exact hb (a,b) hm hau hbu
    · exact (hb (b,a) hm hbu hau).symm

theorem Bounds.notAnc (h : Bounds G r D B) (hr : Function.Injective r)
    {U : List R} (hc : NoT D U) : r 0 ∉ ancestors G {r 3} := by
  intro ha
  have hd : ∀ a b, Dir G r a b → b ∈ U → a ∈ U := by
    intro a b hp hbu
    rcases h.dir a b hp with rfl|hm
    · exact hbu
    · exact hc.2.2 (a,b) hm hbu
  obtain ⟨a,hu,leg⟩ := closed_anc hd
    (fun _ hi => ⟨3,hc.1,mem_singleton.mp hi⟩) _ ha
  exact hc.2.1 (leg.role hr ▸ hu)

theorem Bounds.one (h : Bounds G r D B) (hr : Function.Injective r)
    (u l v s t : List R)
    (h1 : Test D B false [2] [1] [3] u l)
    (h2 : NoT D v) (h3 : Test D B true [0] [1] [3] s t) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  left
  have h0 : Mut.graph (k := 4) ⟨[],[]⟩ G r = G := by simp [Mut.graph]
  have ht : Mut.graph (k := 4) ⟨[],[0]⟩ G r = crop true G r := by simp [Mut.graph,crop]
  simp only [h0,ht]
  have sep1 := h.sep hr h1
  rw [show crop false G r = G from rfl] at sep1
  exact ⟨sep1,h.notAnc hr h2,h.sep hr h3⟩

theorem Bounds.two (h : Bounds G r D B) (hr : Function.Injective r)
    (u l w m v s t : List R)
    (h1 : Test D B false [0] [2] [3,1] u l) (h2 : Test D B false [2] [3] [0] w m)
    (h3 : NoT D v) (h4 : Test D B true [0] [1] [3] s t) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  right; left
  have h0 : Mut.graph (k := 4) ⟨[],[]⟩ G r = G := by simp [Mut.graph]
  have ht : Mut.graph (k := 4) ⟨[],[0]⟩ G r = crop true G r := by simp [Mut.graph,crop]
  simp only [h0,ht]
  have sep1 := h.sep hr h1
  rw [show crop false G r = G from rfl] at sep1
  have sep2 := h.sep hr h2
  rw [show crop false G r = G from rfl] at sep2
  exact ⟨sep1,sep2,h.notAnc hr h3,h.sep hr h4⟩

theorem Bounds.three (h : Bounds G r D B) (hr : Function.Injective r)
    (u l w m s t : List R)
    (h1 : Test D B false [0] [2] [3,1] u l) (h2 : Test D B false [3] [1] [2,0] w m)
    (h3 : Test D B true [0] [1] [] s t) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  right; right; left
  have h0 : Mut.graph (k := 4) ⟨[],[]⟩ G r = G := by simp [Mut.graph]
  have ht : Mut.graph (k := 4) ⟨[],[0]⟩ G r = crop true G r := by simp [Mut.graph,crop]
  simp only [h0,ht]
  have sep1 := h.sep hr h1
  rw [show crop false G r = G from rfl] at sep1
  have sep2 := h.sep hr h2
  rw [show crop false G r = G from rfl] at sep2
  exact ⟨sep1,sep2,h.sep hr h3⟩

theorem Bounds.fourth (h : Bounds G r D B) (hr : Function.Injective r)
    (u l : List R) (h1 : Test D B false [1] [0,2,3] [] u l) :
    C.Holds G r := by
  simp only [C,Crit.Holds]
  right; right; right
  have h0 : Mut.graph (k := 4) ⟨[],[]⟩ G r = G := by simp [Mut.graph]
  simp only [h0]
  have sep1 := h.sep hr h1
  rw [show crop false G r = G from rfl] at sep1
  exact sep1

end Certificates

/- Sufficient sets of absent paths and forks. Each proof specifies an
ancestral set and a colour class for each required separation. -/

section Cuts
set_option maxHeartbeats 600000
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem cut0 (hr : Function.Injective r)
    (h02 : ¬ Dir G r 0 2) (h10 : ¬ Dir G r 1 0) (h13 : ¬ Dir G r 1 3)
    (h20 : ¬ Dir G r 2 0) (h21 : ¬ Dir G r 2 1) (h23 : ¬ Dir G r 2 3)
    (h31 : ¬ Dir G r 3 1) (h32 : ¬ Dir G r 3 2) (hb01 : ¬ Fork G r 0 1)
    (hb02 : ¬ Fork G r 0 2) (hb12 : ¬ Fork G r 1 2) (hb13 : ¬ Fork G r 1 3)
    (hb23 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have h : Bounds G r [(0,1),(0,3),(1,2),(3,0)] [(0,3)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.three hr [0,1,2,3] [0,1,3] [0,1,2,3] [0,3] [0,1,3] [0,3]
  all_goals decide +kernel

theorem cut1 (hr : Function.Injective r)
    (h02 : ¬ Dir G r 0 2) (h10 : ¬ Dir G r 1 0) (h12 : ¬ Dir G r 1 2)
    (h13 : ¬ Dir G r 1 3) (h20 : ¬ Dir G r 2 0) (h21 : ¬ Dir G r 2 1)
    (h23 : ¬ Dir G r 2 3) (h31 : ¬ Dir G r 3 1) (hb01 : ¬ Fork G r 0 1)
    (hb02 : ¬ Fork G r 0 2) (hb12 : ¬ Fork G r 1 2) (hb13 : ¬ Fork G r 1 3)
    (hb23 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have h : Bounds G r [(0,1),(0,3),(3,0),(3,2)] [(0,3)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.three hr [0,1,2,3] [0,1,3] [0,1,2,3] [0,2,3] [0,1,3] [0,3]
  all_goals decide +kernel

theorem cut2 (hr : Function.Injective r)
    (h02 : ¬ Dir G r 0 2) (h03 : ¬ Dir G r 0 3) (h10 : ¬ Dir G r 1 0)
    (h13 : ¬ Dir G r 1 3) (h20 : ¬ Dir G r 2 0) (h21 : ¬ Dir G r 2 1)
    (h30 : ¬ Dir G r 3 0) (h31 : ¬ Dir G r 3 1) (h32 : ¬ Dir G r 3 2)
    (hb01 : ¬ Fork G r 0 1) (hb02 : ¬ Fork G r 0 2) (hb03 : ¬ Fork G r 0 3)
    (hb12 : ¬ Fork G r 1 2) (hb13 : ¬ Fork G r 1 3) (hb23 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have h : Bounds G r [(0,1),(1,2),(2,3)] [] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.three hr [0,1,2,3] [0,1] [0,1,2,3] [3] [0,1] [0]
  all_goals decide +kernel

theorem cut3 (hr : Function.Injective r)
    (h02 : ¬ Dir G r 0 2) (h03 : ¬ Dir G r 0 3) (h10 : ¬ Dir G r 1 0)
    (h12 : ¬ Dir G r 1 2) (h13 : ¬ Dir G r 1 3) (h20 : ¬ Dir G r 2 0)
    (h21 : ¬ Dir G r 2 1) (hb01 : ¬ Fork G r 0 1) (hb02 : ¬ Fork G r 0 2)
    (hb03 : ¬ Fork G r 0 3) (hb12 : ¬ Fork G r 1 2) (hb13 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  have h : Bounds G r [(0,1),(2,3),(3,0),(3,1),(3,2)] [(2,3)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.one hr [0,1,2,3] [2,3] [2,3] [0,1,2,3] [0]
  all_goals decide +kernel

theorem cut4 (hr : Function.Injective r)
    (h02 : ¬ Dir G r 0 2) (h03 : ¬ Dir G r 0 3) (h10 : ¬ Dir G r 1 0)
    (h12 : ¬ Dir G r 1 2) (h13 : ¬ Dir G r 1 3) (h20 : ¬ Dir G r 2 0)
    (h21 : ¬ Dir G r 2 1) (h23 : ¬ Dir G r 2 3) (hb01 : ¬ Fork G r 0 1)
    (hb02 : ¬ Fork G r 0 2) (hb12 : ¬ Fork G r 1 2) (hb13 : ¬ Fork G r 1 3)
    (hb23 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have h : Bounds G r [(0,1),(3,0),(3,1),(3,2)] [(0,3)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.one hr [0,1,2,3] [2] [3] [0,1,3] [0,3]
  all_goals decide +kernel

theorem cut5 (hr : Function.Injective r)
    (h02 : ¬ Dir G r 0 2) (h03 : ¬ Dir G r 0 3) (h10 : ¬ Dir G r 1 0)
    (h12 : ¬ Dir G r 1 2) (h13 : ¬ Dir G r 1 3) (h20 : ¬ Dir G r 2 0)
    (h21 : ¬ Dir G r 2 1) (h23 : ¬ Dir G r 2 3) (hb01 : ¬ Fork G r 0 1)
    (hb02 : ¬ Fork G r 0 2) (hb03 : ¬ Fork G r 0 3) (hb12 : ¬ Fork G r 1 2)
    (hb23 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have h : Bounds G r [(0,1),(3,0),(3,1),(3,2)] [(1,3)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.one hr [0,1,2,3] [2] [3] [0,1,3] [0]
  all_goals decide +kernel

theorem cut6 (hr : Function.Injective r)
    (h01 : ¬ Dir G r 0 1) (h10 : ¬ Dir G r 1 0) (h12 : ¬ Dir G r 1 2)
    (h13 : ¬ Dir G r 1 3) (h21 : ¬ Dir G r 2 1) (h31 : ¬ Dir G r 3 1)
    (hb01 : ¬ Fork G r 0 1) (hb12 : ¬ Fork G r 1 2) (hb13 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  have h : Bounds G r [(0,2),(0,3),(2,0),(2,3),(3,0),(3,2)] [(0,2),(0,3),(2,3)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.fourth hr [0,1,2,3] [1]
  decide +kernel

theorem cut7 (hr : Function.Injective r)
    (h01 : ¬ Dir G r 0 1) (h03 : ¬ Dir G r 0 3) (h10 : ¬ Dir G r 1 0)
    (h12 : ¬ Dir G r 1 2) (h21 : ¬ Dir G r 2 1) (h23 : ¬ Dir G r 2 3)
    (hb01 : ¬ Fork G r 0 1) (hb03 : ¬ Fork G r 0 3) (hb12 : ¬ Fork G r 1 2)
    (hb23 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have h : Bounds G r [(0,2),(1,3),(2,0),(3,0),(3,1),(3,2)] [(0,2),(1,3)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.one hr [0,1,2,3] [0,2] [1,3] [0,1,2,3] [0,2]
  all_goals decide +kernel

theorem cut8 (hr : Function.Injective r)
    (h01 : ¬ Dir G r 0 1) (h03 : ¬ Dir G r 0 3) (h10 : ¬ Dir G r 1 0)
    (h12 : ¬ Dir G r 1 2) (h13 : ¬ Dir G r 1 3) (h21 : ¬ Dir G r 2 1)
    (h23 : ¬ Dir G r 2 3) (hb01 : ¬ Fork G r 0 1) (hb12 : ¬ Fork G r 1 2)
    (hb13 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  have h : Bounds G r [(0,2),(2,0),(3,0),(3,1),(3,2)] [(0,2),(0,3),(2,3)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.one hr [0,1,2,3] [0,2,3] [3] [0,1,2,3] [0,2,3]
  all_goals decide +kernel

theorem cut9 (hr : Function.Injective r)
    (h01 : ¬ Dir G r 0 1) (h02 : ¬ Dir G r 0 2) (h10 : ¬ Dir G r 1 0)
    (h13 : ¬ Dir G r 1 3) (h20 : ¬ Dir G r 2 0) (h23 : ¬ Dir G r 2 3)
    (h31 : ¬ Dir G r 3 1) (h32 : ¬ Dir G r 3 2) (hb01 : ¬ Fork G r 0 1)
    (hb02 : ¬ Fork G r 0 2) (hb13 : ¬ Fork G r 1 3) (hb23 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have h : Bounds G r [(0,3),(1,2),(2,1),(3,0)] [(0,3),(1,2)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.three hr [0,1,2,3] [0,3] [0,1,2,3] [0,3] [0,1,2,3] [0,3]
  all_goals decide +kernel

theorem cut10 (hr : Function.Injective r)
    (h01 : ¬ Dir G r 0 1) (h02 : ¬ Dir G r 0 2) (h10 : ¬ Dir G r 1 0)
    (h12 : ¬ Dir G r 1 2) (h13 : ¬ Dir G r 1 3) (h20 : ¬ Dir G r 2 0)
    (h23 : ¬ Dir G r 2 3) (h30 : ¬ Dir G r 3 0) (h31 : ¬ Dir G r 3 1)
    (hb01 : ¬ Fork G r 0 1) (hb02 : ¬ Fork G r 0 2) (hb03 : ¬ Fork G r 0 3)
    (hb12 : ¬ Fork G r 1 2) (hb13 : ¬ Fork G r 1 3) (hb23 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have h : Bounds G r [(0,3),(2,1),(3,2)] [] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.three hr [0,1,2,3] [0,3] [0,1,2,3] [2,3] [0,1,2,3] [0]
  all_goals decide +kernel

theorem cut11 (hr : Function.Injective r)
    (h01 : ¬ Dir G r 0 1) (h02 : ¬ Dir G r 0 2) (h03 : ¬ Dir G r 0 3)
    (h10 : ¬ Dir G r 1 0) (h13 : ¬ Dir G r 1 3) (h20 : ¬ Dir G r 2 0)
    (h30 : ¬ Dir G r 3 0) (h31 : ¬ Dir G r 3 1) (h32 : ¬ Dir G r 3 2)
    (hb01 : ¬ Fork G r 0 1) (hb02 : ¬ Fork G r 0 2) (hb03 : ¬ Fork G r 0 3)
    (hb13 : ¬ Fork G r 1 3) (hb23 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have h : Bounds G r [(1,2),(2,1),(2,3)] [(1,2)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.three hr [0,1,2,3] [0] [0,1,2,3] [3] [0,1,2] [0]
  all_goals decide +kernel

theorem cut12 (hr : Function.Injective r)
    (h01 : ¬ Dir G r 0 1) (h02 : ¬ Dir G r 0 2) (h03 : ¬ Dir G r 0 3)
    (h10 : ¬ Dir G r 1 0) (h12 : ¬ Dir G r 1 2) (h13 : ¬ Dir G r 1 3)
    (h21 : ¬ Dir G r 2 1) (hb01 : ¬ Fork G r 0 1) (hb12 : ¬ Fork G r 1 2)
    (hb13 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  have h : Bounds G r [(2,0),(2,3),(3,0),(3,1),(3,2)] [(0,2),(0,3),(2,3)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.one hr [1,2,3] [2,3] [2,3] [0,1,2,3] [0,2,3]
  all_goals decide +kernel

theorem cut13 (hr : Function.Injective r)
    (h01 : ¬ Dir G r 0 1) (h02 : ¬ Dir G r 0 2) (h03 : ¬ Dir G r 0 3)
    (h10 : ¬ Dir G r 1 0) (h12 : ¬ Dir G r 1 2) (h13 : ¬ Dir G r 1 3)
    (h20 : ¬ Dir G r 2 0) (h30 : ¬ Dir G r 3 0) (h31 : ¬ Dir G r 3 1)
    (hb01 : ¬ Fork G r 0 1) (hb02 : ¬ Fork G r 0 2) (hb03 : ¬ Fork G r 0 3)
    (hb12 : ¬ Fork G r 1 2) (hb13 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  have h : Bounds G r [(2,1),(2,3),(3,2)] [(2,3)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.three hr [0,1,2,3] [0] [0,1,2,3] [2,3] [0,1,2,3] [0]
  all_goals decide +kernel

theorem cut14 (hr : Function.Injective r)
    (h01 : ¬ Dir G r 0 1) (h02 : ¬ Dir G r 0 2) (h03 : ¬ Dir G r 0 3)
    (h10 : ¬ Dir G r 1 0) (h12 : ¬ Dir G r 1 2) (h13 : ¬ Dir G r 1 3)
    (h20 : ¬ Dir G r 2 0) (h23 : ¬ Dir G r 2 3) (h32 : ¬ Dir G r 3 2)
    (hb01 : ¬ Fork G r 0 1) (hb02 : ¬ Fork G r 0 2) (hb13 : ¬ Fork G r 1 3)
    (hb23 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have h : Bounds G r [(2,1),(3,0),(3,1)] [(0,3),(1,2)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.two hr [0,1,2,3] [0,3] [0,2,3] [2] [3] [0,1,2,3] [0,3]
  all_goals decide +kernel

theorem cut15 (hr : Function.Injective r)
    (h01 : ¬ Dir G r 0 1) (h02 : ¬ Dir G r 0 2) (h03 : ¬ Dir G r 0 3)
    (h10 : ¬ Dir G r 1 0) (h12 : ¬ Dir G r 1 2) (h13 : ¬ Dir G r 1 3)
    (h20 : ¬ Dir G r 2 0) (h23 : ¬ Dir G r 2 3) (h32 : ¬ Dir G r 3 2)
    (hb01 : ¬ Fork G r 0 1) (hb02 : ¬ Fork G r 0 2) (hb03 : ¬ Fork G r 0 3)
    (hb23 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have h : Bounds G r [(2,1),(3,0),(3,1)] [(1,2),(1,3)] := by
    constructor <;> refine four ?_ ?_ ?_ ?_ <;> refine four ?_ ?_ ?_ ?_ <;> intro he
    all_goals first | decide | contradiction | have hf := Fork.flip he; contradiction
  apply h.two hr [0,1,2,3] [0] [0,2,3] [2] [3] [0,1,2,3] [0]
  all_goals decide +kernel

end Cuts

/- Propositional cover of the path constraints. Here pij denotes a directed
path from i to j and pbij denotes a fork. The n hypotheses exclude the
obstructions and each c hypothesis applies a separation certificate. -/

set_option maxHeartbeats 4000000

theorem combine (goal : Prop)
    (p01 p02 p03 p10 p12 p13 p20 p21 p23 p30 p31 p32 pb01 pb02 pb03 pb12 pb13 pb23 : Prop)
    (n0 : p10 → False)
    (n1 : pb01 → False)
    (n2 : p01 → p02 → False)
    (n3 : p01 → p13 → False)
    (n4 : p01 → p20 → False)
    (n5 : p01 → p21 → False)
    (n6 : p01 → pb02 → False)
    (n7 : p01 → pb12 → False)
    (n8 : p02 → p12 → False)
    (n9 : p02 → p21 → False)
    (n10 : p02 → pb12 → False)
    (n11 : p03 → p13 → False)
    (n12 : p03 → p31 → False)
    (n13 : p03 → pb13 → False)
    (n14 : p12 → p13 → False)
    (n15 : p12 → p20 → False)
    (n16 : p12 → p31 → False)
    (n17 : p12 → p32 → False)
    (n18 : p12 → pb02 → False)
    (n19 : p12 → pb13 → False)
    (n20 : p12 → pb23 → False)
    (n21 : p13 → p21 → False)
    (n22 : p13 → p23 → False)
    (n23 : p13 → pb03 → False)
    (n24 : p13 → pb12 → False)
    (n25 : p13 → pb23 → False)
    (n26 : p20 → p21 → False)
    (n27 : p20 → pb12 → False)
    (n28 : p21 → pb02 → False)
    (n29 : p23 → pb13 → False)
    (n30 : p32 → pb12 → False)
    (n31 : pb02 → pb12 → False)
    (n32 : pb03 → pb13 → False)
    (n33 : pb12 → pb23 → False)
    (n34 : pb13 → pb23 → False)
    (n35 : p01 → p03 → p23 → False)
    (n36 : p01 → p03 → pb23 → False)
    (n37 : p01 → p23 → pb03 → False)
    (n38 : p01 → pb03 → pb23 → False)
    (n39 : p02 → p23 → p31 → False)
    (n40 : p03 → p12 → p23 → False)
    (n41 : p03 → p21 → p23 → False)
    (n42 : p03 → p21 → pb23 → False)
    (n43 : p03 → p23 → pb12 → False)
    (n44 : p12 → p23 → p30 → False)
    (n45 : p12 → p23 → pb03 → False)
    (n46 : p21 → p23 → p30 → False)
    (n47 : p21 → p23 → p31 → False)
    (n48 : p21 → p23 → pb03 → False)
    (n49 : p21 → p30 → p32 → False)
    (n50 : p21 → p30 → pb23 → False)
    (n51 : p21 → p31 → p32 → False)
    (n52 : p21 → p31 → pb23 → False)
    (n53 : p21 → p32 → pb03 → False)
    (n54 : p21 → p32 → pb13 → False)
    (n55 : p21 → pb03 → pb23 → False)
    (n56 : p23 → p30 → pb12 → False)
    (n57 : p23 → p31 → pb12 → False)
    (n58 : p23 → pb03 → pb12 → False)
    (c0 : ¬p02 → ¬p10 → ¬p13 → ¬p20 → ¬p21 → ¬p23 → ¬p31 → ¬p32 → ¬pb01 → ¬pb02 → ¬pb12 → ¬pb13 → ¬pb23 → goal)
    (c1 : ¬p02 → ¬p10 → ¬p12 → ¬p13 → ¬p20 → ¬p21 → ¬p23 → ¬p31 → ¬pb01 → ¬pb02 → ¬pb12 → ¬pb13 → ¬pb23 → goal)
    (c2 : ¬p02 → ¬p03 → ¬p10 → ¬p13 → ¬p20 → ¬p21 → ¬p30 → ¬p31 → ¬p32 → ¬pb01 → ¬pb02 → ¬pb03 → ¬pb12 → ¬pb13 → ¬pb23 → goal)
    (c3 : ¬p02 → ¬p03 → ¬p10 → ¬p12 → ¬p13 → ¬p20 → ¬p21 → ¬pb01 → ¬pb02 → ¬pb03 → ¬pb12 → ¬pb13 → goal)
    (c4 : ¬p02 → ¬p03 → ¬p10 → ¬p12 → ¬p13 → ¬p20 → ¬p21 → ¬p23 → ¬pb01 → ¬pb02 → ¬pb12 → ¬pb13 → ¬pb23 → goal)
    (c5 : ¬p02 → ¬p03 → ¬p10 → ¬p12 → ¬p13 → ¬p20 → ¬p21 → ¬p23 → ¬pb01 → ¬pb02 → ¬pb03 → ¬pb12 → ¬pb23 → goal)
    (c6 : ¬p01 → ¬p10 → ¬p12 → ¬p13 → ¬p21 → ¬p31 → ¬pb01 → ¬pb12 → ¬pb13 → goal)
    (c7 : ¬p01 → ¬p03 → ¬p10 → ¬p12 → ¬p21 → ¬p23 → ¬pb01 → ¬pb03 → ¬pb12 → ¬pb23 → goal)
    (c8 : ¬p01 → ¬p03 → ¬p10 → ¬p12 → ¬p13 → ¬p21 → ¬p23 → ¬pb01 → ¬pb12 → ¬pb13 → goal)
    (c9 : ¬p01 → ¬p02 → ¬p10 → ¬p13 → ¬p20 → ¬p23 → ¬p31 → ¬p32 → ¬pb01 → ¬pb02 → ¬pb13 → ¬pb23 → goal)
    (c10 : ¬p01 → ¬p02 → ¬p10 → ¬p12 → ¬p13 → ¬p20 → ¬p23 → ¬p30 → ¬p31 → ¬pb01 → ¬pb02 → ¬pb03 → ¬pb12 → ¬pb13 → ¬pb23 → goal)
    (c11 : ¬p01 → ¬p02 → ¬p03 → ¬p10 → ¬p13 → ¬p20 → ¬p30 → ¬p31 → ¬p32 → ¬pb01 → ¬pb02 → ¬pb03 → ¬pb13 → ¬pb23 → goal)
    (c12 : ¬p01 → ¬p02 → ¬p03 → ¬p10 → ¬p12 → ¬p13 → ¬p21 → ¬pb01 → ¬pb12 → ¬pb13 → goal)
    (c13 : ¬p01 → ¬p02 → ¬p03 → ¬p10 → ¬p12 → ¬p13 → ¬p20 → ¬p30 → ¬p31 → ¬pb01 → ¬pb02 → ¬pb03 → ¬pb12 → ¬pb13 → goal)
    (c14 : ¬p01 → ¬p02 → ¬p03 → ¬p10 → ¬p12 → ¬p13 → ¬p20 → ¬p23 → ¬p32 → ¬pb01 → ¬pb02 → ¬pb13 → ¬pb23 → goal)
    (c15 : ¬p01 → ¬p02 → ¬p03 → ¬p10 → ¬p12 → ¬p13 → ¬p20 → ¬p23 → ¬p32 → ¬pb01 → ¬pb02 → ¬pb03 → ¬pb23 → goal) : goal := by
  grind +splitImp (branches := 10000)

theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  exact combine (C.Holds G r)
    (Dir G r 0 1) (Dir G r 0 2) (Dir G r 0 3) (Dir G r 1 0) (Dir G r 1 2)
    (Dir G r 1 3) (Dir G r 2 0) (Dir G r 2 1) (Dir G r 2 3) (Dir G r 3 0)
    (Dir G r 3 1) (Dir G r 3 2) (Fork G r 0 1) (Fork G r 0 2) (Fork G r 0 3)
    (Fork G r 1 2) (Fork G r 1 3) (Fork G r 2 3)
    (obstruction0 hG hr hv) (obstruction1 hG hr hv) (obstruction2 hG hr hv)
    (obstruction3 hG hr hv) (obstruction4 hG hr hv) (obstruction5 hG hr hv)
    (obstruction6 hG hr hv) (obstruction7 hG hr hv) (obstruction8 hG hr hv)
    (obstruction9 hG hr hv) (obstruction10 hG hr hv) (obstruction11 hG hr hv)
    (obstruction12 hG hr hv) (obstruction13 hG hr hv) (obstruction14 hG hr hv)
    (obstruction15 hG hr hv) (obstruction16 hG hr hv) (obstruction17 hG hr hv)
    (obstruction18 hG hr hv) (obstruction19 hG hr hv) (obstruction20 hG hr hv)
    (obstruction21 hG hr hv) (obstruction22 hG hr hv) (obstruction23 hG hr hv)
    (obstruction24 hG hr hv) (obstruction25 hG hr hv) (obstruction26 hG hr hv)
    (obstruction27 hG hr hv) (obstruction28 hG hr hv) (obstruction29 hG hr hv)
    (obstruction30 hG hr hv) (obstruction31 hG hr hv) (obstruction32 hG hr hv)
    (obstruction33 hG hr hv) (obstruction34 hG hr hv) (obstruction35 hG hr hv)
    (obstruction36 hG hr hv) (obstruction37 hG hr hv) (obstruction38 hG hr hv)
    (obstruction39 hG hr hv) (obstruction40 hG hr hv) (obstruction41 hG hr hv)
    (obstruction42 hG hr hv) (obstruction43 hG hr hv) (obstruction44 hG hr hv)
    (obstruction45 hG hr hv) (obstruction46 hG hr hv) (obstruction47 hG hr hv)
    (obstruction48 hG hr hv) (obstruction49 hG hr hv) (obstruction50 hG hr hv)
    (obstruction51 hG hr hv) (obstruction52 hG hr hv) (obstruction53 hG hr hv)
    (obstruction54 hG hr hv) (obstruction55 hG hr hv) (obstruction56 hG hr hv)
    (obstruction57 hG hr hv) (obstruction58 hG hr hv)
    (cut0 hr) (cut1 hr) (cut2 hr) (cut3 hr)
    (cut4 hr) (cut5 hr) (cut6 hr) (cut7 hr)
    (cut8 hr) (cut9 hr) (cut10 hr) (cut11 hr)
    (cut12 hr) (cut13 hr) (cut14 hr) (cut15 hr)


end IdTheory.Discovered.Shape61

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape61.F IdTheory.Discovered.Shape61.C :=
  IdTheory.Discovered.Shape61.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape61.F IdTheory.Discovered.Shape61.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape61.necessary

#print axioms IdTheory.Discovered.Shape61.necessary
