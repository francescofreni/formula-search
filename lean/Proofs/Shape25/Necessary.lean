import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape25

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | b, t) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ (({B} ⊥ {Y} | {T} in G) ∨ ({B} ⊥ {T} | {A} in G))) ∨ (({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {} in G[bar T]) ∧ (({A} ⊥ {T} | {} in G) ∨ ({A} ⊥ {B} | {T} in G))) ∨ (({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {B} | {T} in G[under A]) ∧ ({B} ⊥ {T} | {} in G[bar T,A]) ∧ ({T} ⊥ {A} | {} in G[bar A]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.or (.dsep ⟨[], []⟩ [3] [1] [0]) (.dsep ⟨[], []⟩ [3] [0] [2]))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [3] [0]) (.and (.dsep ⟨[0, 2], []⟩ [3] [0] []) (.dsep ⟨[2], []⟩ [0] [2] [])))))))
/- A plan lists the inputs to each of four binary tables. The left summand
   indexes observed role bits, the right summand independent fair bits.
   The flag d replaces the treatment table by 1, leaving the indicator
   for the intervened value to the caller. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000
abbrev R := Fin 4
abbrev X := R → Bool
abbrev Src (m : ℕ) := R ⊕ Fin m
abbrev Plan (m : ℕ) := R → List (Src m)
def bit {m : ℕ} (x : X) (z : Fin m → Bool) : Src m → Bool := Sum.elim x z
def wt {m : ℕ} (p : Plan m) (x : X) (z : Fin m → Bool) (i : R) (v : Bool) : ℚ :=
  let k := (p i).countP (bit x z)
  let r : ℚ := (1 : ℚ) / (2 ^ (k+1))
  if v then r else 1-r

def law {m : ℕ} (p : Plan m) (d : Bool) (x : X) : ℚ :=
  (∑ z : Fin m → Bool, (if d then 1 else wt p x z 0 (x 0)) *
    wt p x z 1 (x 1) * wt p x z 2 (x 2) * wt p x z 3 (x 3)) / 2^m

def fails {m : ℕ} (p : Plan m) : Prop :=
  F.eval (V := fun _ => Bool) (law p false) (fun _ => true) ≠
   marg (V := fun _ => Bool) (fun x => if x 0 then law p true x else 0) {1} (fun _ => true)
instance {m : ℕ} (p : Plan m) : Decidable (fails p) := by unfold fails; infer_instance

noncomputable section

/- Limits from the right at zero. These elementary lemmas keep the proof
   within the same dependencies as the statement. -/
def Lim (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < d → |f t - a| < ε

namespace Lim
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const (a : ℝ) : Lim (fun _ => a) a :=
  fun ε h => ⟨1,zero_lt_one,fun t _ _ => by simpa using h⟩

theorem coord : Lim (fun t => t) 0 :=
  fun ε h => ⟨ε,h,fun t ht he => by simpa [abs_of_pos ht] using he⟩

theorem unique (hf : Lim f a) (hg : Lim g b)
    (he : ∀ t, 0 < t → f t = g t) : a = b := by
  by_contra h
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr h)
  obtain ⟨d,hd,fd⟩ := hf (|a - b|/2) (by linarith)
  obtain ⟨e,he',ge⟩ := hg (|a - b|/2) (by linarith)
  let t := min d e / 2
  have hp : 0 < t := half_pos (lt_min hd he')
  have hu : t < min d e := half_lt_self (lt_min hd he')
  have h1 := fd t hp (lt_of_lt_of_le hu (min_le_left _ _))
  have h2 := ge t hp (lt_of_lt_of_le hu (min_le_right _ _))
  rw [he t hp,abs_sub_comm] at h1
  linarith [abs_sub_le a (g t) b]

theorem add (hf : Lim f a) (hg : Lim g b) : Lim (fun t => f t + g t) (a+b) := by
  intro ε h
  obtain ⟨d,hd,fd⟩ := hf (ε/2) (half_pos h)
  obtain ⟨e,he,ge⟩ := hg (ε/2) (half_pos h)
  refine ⟨min d e,lt_min hd he,fun t ht he' => ?_⟩
  rw [show f t + g t - (a+b) = (f t - a) + (g t - b) by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  linarith [fd t ht (lt_min_iff.mp he').1, ge t ht (lt_min_iff.mp he').2]

theorem mul (hf : Lim f a) (hg : Lim g b) : Lim (fun t => f t * g t) (a*b) := by
  intro ε h
  have ha : 0 < |a| + 1 := by linarith [abs_nonneg a]
  have hb : 0 < |b| + 1 := by linarith [abs_nonneg b]
  obtain ⟨d,hd,fd⟩ := hf (min 1 (ε/2/(|b|+1)))
    (lt_min zero_lt_one (div_pos (half_pos h) hb))
  obtain ⟨e,he,ge⟩ := hg (ε/2/(|a|+1)) (div_pos (half_pos h) ha)
  refine ⟨min d e,lt_min hd he,fun t ht he' => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (fd t ht (lt_min_iff.mp he').1)
  have h3 := (lt_div_iff₀ ha).mp (ge t ht (lt_min_iff.mp he').2)
  have ha' : |f t| ≤ |a| + 1 := by linarith [abs_sub_abs_le_abs_sub (f t) a]
  have h4 := mul_le_mul_of_nonneg_left ha' (abs_nonneg (g t - b))
  rw [show f t * g t - a*b = (g t - b)*f t + (f t - a)*b by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  linarith [(lt_div_iff₀ hb).mp h2, abs_nonneg (f t - a)]

theorem inv (hf : Lim f a) (ha : a ≠ 0) : Lim (fun t => (f t)⁻¹) a⁻¹ := by
  intro ε h
  have p := abs_pos.mpr ha
  obtain ⟨d,hd,fd⟩ := hf (min (|a|/2) (ε * (|a|/2 * |a|)))
    (lt_min (half_pos p) (mul_pos h (mul_pos (half_pos p) p)))
  refine ⟨d,hd,fun t ht hd' => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (fd t ht hd')
  rw [abs_sub_comm] at h1 h2
  have hu : |a|/2 < |f t| := by linarith [abs_sub_abs_le_abs_sub a (f t)]
  have hy := lt_trans (half_pos p) hu
  rw [inv_sub_inv (abs_pos.mp hy) ha,abs_div,abs_mul]
  exact (div_lt_iff₀ (mul_pos hy p)).mpr
    (lt_trans h2 (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hu p) h))

theorem div (hf : Lim f a) (hg : Lim g b) (hb : b ≠ 0) :
    Lim (fun t => f t / g t) (a/b) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hb)

variable {ι : Type} {p : ι → ℝ → ℝ} {q : ι → ℝ}

theorem sum (S : Finset ι) (h : ∀ i ∈ S, Lim (p i) (q i)) :
    Lim (fun t => ∑ i ∈ S, p i t) (∑ i ∈ S, q i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using const 0
  | insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod (S : Finset ι) (h : ∀ i ∈ S, Lim (p i) (q i)) :
    Lim (fun t => ∏ i ∈ S, p i t) (∏ i ∈ S, q i) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using const 1
  | insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Lim

/- Extend the validity identity to nonnegative tables whose role
   marginals are all positive. Add the same positive number to every
   entry of a row and renormalize. -/
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
abbrev Space (c : Fin n → ℕ) := ∀ i, Fin (c i)
abbrev Tables (c : Fin n → ℕ) := ∀ i, Space c → Fin (c i) → ℝ

section
variable {c : Fin n → ℕ}

def joint (K : Tables c) (x : Space c) : ℝ := ∏ i, K i x (x i)

def trunc (K : Tables c) (T : Fin n) (x₀ x : Space c) : ℝ :=
  if ∀ i ∈ ({T} : Finset _), x i = x₀ i then
    ∏ i ∈ univ \ {T}, K i x (x i) else 0

def perturb (K : Tables c) (e : ℝ) : Tables c :=
  fun i x v => (K i x v + e) / (1 + (c i : ℝ) * e)

theorem lim_cell (K : Tables c) (i : Fin n) (x : Space c) (v : Fin (c i)) :
    Lim (fun e => perturb K e i x v) (K i x v) := by
  have h := ((Lim.const (K i x v)).add Lim.coord).div
    ((Lim.const 1).add ((Lim.const (c i : ℝ)).mul Lim.coord)) (by simp)
  simpa [perturb] using h

theorem lim_marg (p : ℝ → Space c → ℝ) (q : Space c → ℝ)
    (h : ∀ x, Lim (fun e => p e x) (q x))
    (S : Finset (Fin n)) (x : Space c) :
    Lim (fun e => marg (p e) S x) (marg q S x) := by
  unfold marg
  exact Lim.sum _ fun w _ => h w

theorem closure (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (K : Tables c)
    (hl : ∀ i x y, (∀ j ∈ G i, x j = y j) → K i x = K i y)
    (hn : ∀ i x, ∑ v, K i x v = 1)
    (hp : ∀ i x v, 0 ≤ K i x v)
    (hm : ∀ (S : Finset R) x, marg (joint K) (S.image r) x ≠ 0)
    (x : Space c) :
    (F.map r).eval (joint K) x = marg (trunc K (r 0) x) {r 1} x := by
  have hj (z : Space c) :
      Lim (fun e => joint (perturb K e) z) (joint K z) :=
    Lim.prod _ fun i _ => lim_cell K i z (z i)
  have ht (z : Space c) :
      Lim (fun e => trunc (perturb K e) (r 0) x z)
        (trunc K (r 0) x z) := by
    unfold trunc
    split_ifs
    · exact Lim.prod _ fun i _ => lim_cell K i z (z i)
    · exact Lim.const _
  have hc (i : R) (S : Finset R) (z : Space c) :
      Lim (fun e => cond (joint (perturb K e)) {r i} (S.image r) z)
         (cond (joint K) {r i} (S.image r) z) :=
    (lim_marg _ _ hj _ _).div (lim_marg _ _ hj _ _) (hm S z)
  have hf : Lim (fun e => (F.map r).eval (joint (perturb K e)) x)
       ((F.map r).eval (joint K) x) := by
    simp only [F, Formula.map, Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
    exact Lim.sum _ fun z _ => (hc 2 {0} z).mul ((hc 1 {0,3} z).mul
      (Lim.sum _ fun w _ => (hc 3 {0,2} w).mul (hc 0 ∅ w)))
  refine Lim.unique hf (lim_marg _ _ ht {r 1} x) ?_
  intro e he
  have hd (i : Fin n) : 0 < 1 + (c i : ℝ) * e :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Nat.cast_nonneg _) he.le)
  let M : Model G (fun i => Fin (c i)) := {
    cpt := perturb K e
    local_ := by intro i z w h; unfold perturb; rw [hl i z w h]
    pos := fun i z v => div_pos (add_pos_of_nonneg_of_pos (hp i z v) he) (hd i)
    norm := by
      intro i z
      simp [perturb, ← Finset.sum_div, Finset.sum_add_distrib, hn, div_self (hd i).ne'] }
  have hvx := hv c M x
  unfold Model.effect Model.doJoint Model.joint at hvx
  unfold joint trunc
  simp only [mem_singleton, forall_eq] at hvx ⊢
  exact hvx
end

/- The formula commutes with projection onto the roles. For a nested
   sum the bijection restores all non-role coordinates from the outer
   assignment and varies only the newly bound role coordinates. -/
section
variable {c : Fin n → ℕ} (e : ∀ k, Fin (c (r k)) ≃ Bool)

def view (x : Space c) : X := fun k => e k (x (r k))

theorem eval_view (hr : Function.Injective r) (p : Space c → ℝ) (q : X → ℝ)
    (h : ∀ (S : Finset R) x, marg p (S.image r) x =
      marg (V := fun _ => Bool) q S (view e x))
    (f : Formula R) (x : Space c) :
    (f.map r).eval p x = f.eval (V := fun _ => Bool) q (view e x) := by
  induction f generalizing x with
  | prob i S =>
    simp only [Formula.map, Formula.eval_prob, cond, ← image_singleton (f := r),
      ← image_union, h]
  | mul f g a b => simp only [Formula.map, Formula.eval_mul, a, b]
  | div f g a b => simp only [Formula.map, Formula.eval_div, a, b]
  | sum S f ih =>
    rw [Formula.map, Formula.eval_sum, Formula.eval_sum]
    let fill (y : X) (i : Fin n) : Fin (c i) :=
      if hi : ∃ k, r k = i then
        hi.choose_spec ▸ (e hi.choose).symm (y hi.choose) else x i
    have fe (y : X) (k : R) : fill y (r k) = (e k).symm (y k) := by
      let h : ∃ j, r j = r k := ⟨k,rfl⟩
      dsimp [fill]
      rw [dite_eq_left h]
      generalize h.choose = j, h.choose_spec = he
      obtain rfl := hr he
      rfl
    refine sum_nbij' (view e) fill ?_ ?_ ?_ ?_ (fun z _ => ih z)
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz ⊢
      intro k hk
      unfold view
      rw [hz (r k) (by simpa [hr.eq_iff] using hk)]
    · intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy ⊢
      intro i hi
      by_cases hi' : ∃ k, r k = i
      · obtain ⟨k,rfl⟩ := hi'
        rw [fe, hy k (fun hk => hi (mem_image_of_mem _ hk))]
        simp [view]
      · simp [fill, hi']
    · intro z hz
      simp only [mem_filter, mem_univ, true_and] at hz
      funext i
      by_cases hi : ∃ k, r k = i
      · obtain ⟨k,rfl⟩ := hi
        simp [fe, view]
      · have hh : i ∉ S.image r := fun h' =>
          let ⟨k,_,hk⟩ := mem_image.mp h'; hi ⟨k,hk⟩
        simp [fill, hi, hz i hh]
    · intro y _
      funext k
      simp [view, fe]

theorem marg_view (p : Space c → ℝ) (q : X → ℝ)
    (h : ∀ u : X → ℝ, ∑ x, u (view e x) * p x = ∑ y, u y * q y)
    (S : Finset R) (x : Space c) :
    marg p (S.image r) x = marg (V := fun _ => Bool) q S (view e x) := by
  unfold marg
  rw [sum_filter, sum_filter]
  specialize h (fun y => if ∀ k ∈ S, y k = view e x k then 1 else 0)
  simp only [ite_mul, one_mul, zero_mul] at h
  refine Eq.trans ?_ (Eq.trans h ?_)
  refine sum_congr rfl fun z _ => ?_
  simp only [forall_mem_image, view, Equiv.apply_eq_iff_eq]
  refine sum_congr rfl fun z _ => ?_
  split_ifs <;> rfl
end

/- Directed paths with no internal role, and common sources outside
   the roles. At a non-role vertex we transmit a vector with a separate
   coordinate for each source. Several fair bits can start at one vertex. -/
def Hidden (r : R → Fin n) (i : Fin n) : Prop := ∀ k, r k ≠ i

inductive Wire (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) : Fin n → Prop
  | edge {i} : s ∈ G i → Wire G r s i
  | step {i j} : Wire G r s i → Hidden r i → i ∈ G j → Wire G r s j

def Shared (G : Graph (Fin n)) (r : R → Fin n) (k l : R) : Prop :=
  ∃ i, Hidden r i ∧ Wire G r i (r k) ∧ Wire G r i (r l)

theorem wire_lt {ρ : Fin n → ℕ} (hρ : ∀ i, ∀ j ∈ G i, ρ j < ρ i)
    {i j : Fin n} (w : Wire G r i j) : ρ i < ρ j := by
  induction w with
  | edge h => exact hρ _ _ h
  | step _ _ h ih => exact lt_trans ih (hρ _ _ h)

variable {m : ℕ}

structure Setup (G : Graph (Fin n)) (r : R → Fin n) (m : ℕ) where
  inj : Function.Injective r
  root : Fin m → Fin n
  hidden : ∀ j, Hidden r (root j)
  c : Fin n → ℕ
  role : ∀ k, Fin (c (r k)) ≃ Bool
  aux : ∀ i, Hidden r i → Fin (c i) ≃ (Src m → Bool)

namespace Setup
variable (s : Setup G r m)

def source : Src m → Fin n := Sum.elim r s.root

def Can (p : Plan m) : Prop :=
  ∀ k, ∀ u ∈ p k, Wire G r (s.source u) (r k)

def payload (x : X) (z : Fin m → Bool) (i : Fin n) (u : Src m) : Bool := by
  classical
  exact if s.source u = i ∨ Wire G r (s.source u) i then bit x z u else false

def pack (x : X) (z : Fin m → Bool) : Space s.c := fun i =>
  if hi : ∃ k, r k = i then
    cast (congrArg (fun j => Fin (s.c j)) hi.choose_spec) ((s.role hi.choose).symm (x hi.choose))
  else (s.aux i (fun k hk => hi ⟨k,hk⟩)).symm (s.payload x z i)

@[simp] theorem pack_role (x : X) (z : Fin m → Bool) (k : R) :
    s.pack x z (r k) = (s.role k).symm (x k) := by
  let h : ∃ j, r j = r k := ⟨k,rfl⟩
  dsimp [pack]
  rw [dite_eq_left h]
  suffices ∀ j (he : r j = r k), cast (congrArg (fun i => Fin (s.c i)) he) ((s.role j).symm (x j)) = (s.role k).symm (x k) from this _ h.choose_spec
  intro j he
  obtain rfl := s.inj he
  rfl

@[simp] theorem pack_aux (x : X) (z : Fin m → Bool) (i : Fin n) (hi : Hidden r i) :
    s.pack x z i = (s.aux i hi).symm (s.payload x z i) := by
  have h : ¬∃ k, r k = i := fun ⟨k,hk⟩ => hi k hk
  simp [pack, h]

@[simp] theorem pack_view (x : X) (z : Fin m → Bool) :
    view s.role (s.pack x z) = x := by funext k; simp [view]

def seeds (a : Space s.c) (j : Fin m) : Bool :=
  s.aux (s.root j) (s.hidden j) (a (s.root j)) (.inr j)

@[simp] theorem pack_seeds (x : X) (z : Fin m → Bool) :
    s.seeds (s.pack x z) = z := by
  funext j
  simp [seeds, s.pack_aux x z _ (s.hidden j), payload, source, bit]

def Match (i : Fin n) (a : Space s.c) (y : X × (Fin m → Bool)) : Prop :=
  ∀ j ∈ G i, a j = s.pack y.1 y.2 j

def inbox (i : Fin n) (a : Space s.c) : Src m → Bool := by
  classical
  exact if h : ∃ y, s.Match i a y then bit h.choose.1 h.choose.2 else fun _ => false

theorem inbox_local (i : Fin n) (a b : Space s.c)
    (h : ∀ j ∈ G i, a j = b j) : s.inbox i a = s.inbox i b := by
  have e : s.Match i a = s.Match i b := by
    funext y
    exact propext (forall₂_congr fun j hj => by rw [h j hj])
  unfold inbox
  rw [e]

theorem inbox_eq {i : Fin n} {a : Space s.c} {x : X} {z : Fin m → Bool}
    (h : ∀ j ∈ G i, a j = s.pack x z j) (u : Src m)
    (w : Wire G r (s.source u) i) : s.inbox i a u = bit x z u := by
  have ex : ∃ y, s.Match i a y := ⟨(x,z),h⟩
  unfold inbox
  rw [dite_eq_left ex]
  have eq (j) (hj : j ∈ G i) : s.pack ex.choose.1 ex.choose.2 j = s.pack x z j :=
    (ex.choose_spec j hj).symm.trans (h j hj)
  have aux (j) (hj : j ∈ G i) (hn : Hidden r j)
      (ha : s.source u = j ∨ Wire G r (s.source u) j) :
      bit ex.choose.1 ex.choose.2 u = bit x z u := by
    have e := eq j hj
    rw [s.pack_aux _ _ j hn, s.pack_aux _ _ j hn] at e
    simpa [payload,ha] using congrFun ((s.aux j hn).symm.injective e) u
  cases w with
  | step ww hn hj => exact aux _ hj hn (.inr ww)
  | edge hj =>
    cases u with
    | inr j => exact aux _ hj (s.hidden j) (.inl rfl)
    | inl k =>
      have hh := eq (r k) hj
      rw [pack_role,pack_role] at hh
      exact (s.role k).symm.injective hh

end Setup

/- Local kernels. Read the parents as a partial encoding of an assignment.
   Any completion gives the same bit on each incoming path. Fresh source
   coordinates are sampled locally, all other coordinates are copied or
   fixed to false. -/
def coin {m : ℕ} (l : List (Src m)) (b : Src m → Bool) (v : Bool) : ℚ :=
  let q : ℚ := 1 / (2 ^ (l.countP b + 1))
  if v then q else 1-q

theorem coin_pos {m : ℕ} (l : List (Src m)) (b : Src m → Bool) (v : Bool) :
    0 < coin l b v := by
  have h : (1 : ℚ) < 2 ^ (l.countP b + 1) :=
    one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero _)
  cases v
  · exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℚ) < 2 ^ (l.countP b + 1))).mpr h)
  · exact div_pos zero_lt_one (lt_trans zero_lt_one h)

theorem coin_congr {m : ℕ} {l : List (Src m)} {a b : Src m → Bool}
    (h : ∀ u ∈ l, a u = b u) (v : Bool) : coin l a v = coin l b v := by
  have eq : l.countP a = l.countP b := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.countP_cons, h i (by simp), ih (fun u hu => h u (by simp [hu]))]
  simp [coin,eq]

namespace Setup
variable {m : ℕ} (s : Setup G r m) (p : Plan m)

def relay (i : Fin n) (a : Space s.c) (u : Src m) (b : Bool) : ℝ := by
  classical
  exact if s.source u = i then 1/2 else
    if b = (if Wire G r (s.source u) i then s.inbox i a u else false) then 1 else 0

def cell (i : Fin n) (a : Space s.c) (v : Fin (s.c i)) : ℝ :=
  if hi : ∃ k, r k = i then
    coin (p hi.choose) (s.inbox i a)
      (s.role hi.choose (cast (congrArg (fun j => Fin (s.c j)) hi.choose_spec.symm) v))
  else ∏ u, s.relay i a u (s.aux i (fun k hk => hi ⟨k,hk⟩) v u)

theorem cell_role (k : R) (a : Space s.c) (v : Fin (s.c (r k))) :
    s.cell p (r k) a v = coin (p k) (s.inbox (r k) a) (s.role k v) := by
  let h : ∃ j, r j = r k := ⟨k,rfl⟩
  unfold cell
  rw [dite_eq_left h]
  suffices ∀ j (he : r j = r k), (coin (p j) (s.inbox (r k) a)
      (s.role j (cast (congrArg (fun i => Fin (s.c i)) he.symm) v)) : ℝ) =
      coin (p k) (s.inbox (r k) a) (s.role k v) from this _ h.choose_spec
  intro j he
  obtain rfl := s.inj he
  rfl

theorem cell_aux (i : Fin n) (hi : Hidden r i) (a : Space s.c) (v : Fin (s.c i)) :
    s.cell p i a v = ∏ u, s.relay i a u (s.aux i hi v u) := by
  have h : ¬∃ k, r k = i := fun ⟨k,hk⟩ => hi k hk
  simp [cell,h]

theorem cell_local (i : Fin n) (a b : Space s.c)
    (h : ∀ j ∈ G i, a j = b j) : s.cell p i a = s.cell p i b := by
  funext v
  unfold cell relay
  rw [s.inbox_local i a b h]

theorem cell_nn (i : Fin n) (a : Space s.c) (v : Fin (s.c i)) :
    0 ≤ s.cell p i a v := by
  unfold cell
  split
  · exact Rat.cast_nonneg.mpr (coin_pos _ _ _).le
  · refine prod_nonneg fun u _ => ?_
    unfold relay
    split_ifs <;> norm_num

theorem cell_sum (i : Fin n) (a : Space s.c) : ∑ v, s.cell p i a v = 1 := by
  by_cases h : ∃ k, r k = i
  · obtain ⟨k,rfl⟩ := h
    simp only [cell_role]
    rw [Equiv.sum_comp (s.role k) (fun b => (coin (p k) (s.inbox (r k) a) b : ℝ)),
        Fintype.sum_bool]
    simp [coin]
  · have hi : Hidden r i := fun k hk => h ⟨k,hk⟩
    simp only [s.cell_aux p i hi]
    rw [Equiv.sum_comp (s.aux i hi) (fun x => ∏ u, s.relay i a u (x u)),
      ← Fintype.prod_sum (κ := fun _ => Bool) (s.relay i a)]
    refine prod_eq_one fun u _ => ?_
    unfold relay
    by_cases hu : s.source u = i
    · norm_num [hu,Fintype.sum_bool]
    · simp [hu]

theorem cell_force (i : Fin n) (hi : Hidden r i) (a : Space s.c)
    (h : s.cell p i a (a i) ≠ 0)
    (eq : ∀ j ∈ G i, a j = s.pack (view s.role a) (s.seeds a) j) :
    a i = s.pack (view s.role a) (s.seeds a) i := by
  rw [s.cell_aux p i hi] at h
  rw [s.pack_aux _ _ i hi, Equiv.eq_symm_apply]
  funext u
  by_cases hu : s.source u = i
  · simp only [payload,hu,true_or,ite_true]
    cases u with
    | inl k => exact (hi k hu).elim
    | inr j =>
      change s.root j = i at hu
      subst i
      rfl
  · have hn : s.relay i a u (s.aux i hi (a i) u) ≠ 0 :=
      fun hz => h (prod_eq_zero (mem_univ u) hz)
    unfold relay at hn
    rw [ite_eq_right hu] at hn
    by_cases w : Wire G r (s.source u) i
    · simpa [payload,w,s.inbox_eq eq u w] using hn
    · simpa [payload,hu,w] using hn

def mass (i : Fin n) : ℝ :=
  ∏ j : Fin m, if s.root j = i then (1:ℝ)/2 else 1

theorem mass_role (k : R) : s.mass (r k) = 1 := by
  refine prod_eq_one fun j _ => ite_eq_right ?_
  exact (s.hidden j k).symm

theorem cell_pack_aux (i : Fin n) (hi : Hidden r i) (x : X) (z : Fin m → Bool) :
    s.cell p i (s.pack x z) (s.pack x z i) = s.mass i := by
  rw [s.cell_aux p i hi, s.pack_aux x z i hi, Equiv.apply_symm_apply]
  have eq (u : Src m) : s.relay i (s.pack x z) u (s.payload x z i u) =
      if s.source u = i then (1:ℝ)/2 else 1 := by
    by_cases h : s.source u = i
    · simp [relay,h]
    by_cases w : Wire G r (s.source u) i
    · simp [relay, h, w, payload, s.inbox_eq (a := s.pack x z) (x := x) (z := z)
        (fun _ _ => rfl) u w]
    · simp [relay, h, w, payload]
  simp only [eq, Fintype.prod_sum_type]
  unfold Hidden at hi
  simp [source,hi,mass]

theorem cell_pack_role (hp : s.Can p) (k : R) (x : X) (z : Fin m → Bool) :
    s.cell p (r k) (s.pack x z) (s.pack x z (r k)) = (wt p x z k (x k) : ℝ) := by
  rw [cell_role,pack_role,Equiv.apply_symm_apply]
  exact congrArg Rat.cast (coin_congr (b := bit x z)
    (fun u hu => s.inbox_eq (fun _ _ => rfl) u (hp k u hu)) (x k))
end Setup

/- Every assignment of nonzero weight is a packed assignment by
   induction on the DAG rank. Sum over the role bits and the independent
   sources, both with and without intervention. -/
namespace Setup
variable {m : ℕ} (s : Setup G r m) (p : Plan m)

def density (d : Bool) (a : Space s.c) : ℝ :=
  ∏ i, if d = true ∧ i = r 0 then 1 else s.cell p i a (a i)

theorem forced (hg : Acyclic G) (d : Bool) (a : Space s.c)
    (h : s.density p d a ≠ 0) : a = s.pack (view s.role a) (s.seeds a) := by
  obtain ⟨ρ,hρ⟩ := hg
  funext i
  induction i using WellFounded.induction (measure ρ).wf with
  | h i ih =>
    by_cases hi : ∃ k, r k = i
    · obtain ⟨k,rfl⟩ := hi
      simp [view]
    · have hn : Hidden r i := fun k hk => hi ⟨k,hk⟩
      have hh := prod_ne_zero_iff.mp h i (mem_univ _)
      rw [ite_eq_right (fun hc => hn 0 hc.2.symm)] at hh
      exact s.cell_force p i hn a hh fun j hj => ih j (hρ i j hj)

theorem pack_density (hp : s.Can p) (d : Bool) (x : X) (z : Fin m → Bool) :
    s.density p d (s.pack x z) =
      (((if d then 1 else wt p x z 0 (x 0)) * wt p x z 1 (x 1) *
      wt p x z 2 (x 2) * wt p x z 3 (x 3) : ℚ) : ℝ) / 2^m := by
  let f := fun i => if d = true ∧ i = r 0 then (1:ℝ) else
    s.cell p i (s.pack x z) (s.pack x z i)
  let a := univ.image r
  have aux : ∏ i ∈ univ \ a, f i = ∏ i, s.mass i := by
    calc
      _ = ∏ i ∈ univ \ a, s.mass i := by
        refine prod_congr rfl fun i hi => ?_
        have hn : Hidden r i := fun k hk =>
          (mem_sdiff.mp hi).2 (mem_image.mpr ⟨k,mem_univ _,hk⟩)
        exact (ite_eq_right (fun hc => hn 0 hc.2.symm)).trans (s.cell_pack_aux p i hn x z)
      _ = _ := by
        refine prod_subset (subset_univ _) fun i hi h => ?_
        have : i ∈ a := by
          by_contra hh
          exact h (mem_sdiff.mpr ⟨hi,hh⟩)
        obtain ⟨k,_,rfl⟩ := mem_image.mp this
        exact s.mass_role _
  have eqmass : ∏ i, s.mass i = (1:ℝ)/2^m := by
    unfold mass
    rw [prod_comm]
    simp [one_div]
  change ∏ i, f i = _
  rw [← prod_sdiff (subset_univ a) (f := f),aux,eqmass,prod_image s.inj.injOn,
    Fin.prod_univ_four]
  have eq (k : R) : f (r k) =
      if d = true ∧ k = 0 then (1:ℝ) else (wt p x z k (x k) : ℝ) := by
    simp only [f, s.inj.eq_iff, s.cell_pack_role p hp]
  rw [eq,eq,eq,eq]
  cases d <;> norm_num <;> ring

theorem cast_twopow (k : ℕ) : ((2^k : ℚ) : ℝ) = 2^k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

theorem push (hg : Acyclic G) (hp : s.Can p) (d : Bool) (u : X → ℝ) :
    ∑ a, u (view s.role a) * s.density p d a = ∑ x, u x * (law p d x : ℝ) := by
  let make : X × (Fin m → Bool) → Space s.c := fun w => s.pack w.1 w.2
  have inj : Function.Injective make := by
    rintro ⟨x,z⟩ ⟨y,w⟩ h
    change s.pack x z = s.pack y w at h
    exact Prod.ext (by simpa using congrArg (view s.role) h)
      (by simpa using congrArg s.seeds h)
  let f (a : Space s.c) := u (view s.role a) * s.density p d a
  have hz : ∀ a ∉ Set.range make, f a = 0 := by
    intro a ha
    have : s.density p d a = 0 := by
      by_contra hh
      exact ha ⟨(view s.role a,s.seeds a), (s.forced p hg d a hh).symm⟩
    simp [f,this]
  change ∑ a, f a = _
  rw [← Fintype.sum_of_injective make inj (f ∘ make) f hz (fun _ => rfl),
      Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [Function.comp_apply,make,f,pack_view,s.pack_density p hp,law,
    Rat.cast_div,Rat.cast_sum,cast_twopow,Finset.sum_div,Finset.mul_sum]

theorem obs (hg : Acyclic G) (hp : s.Can p) (S : Finset R) (a : Space s.c) :
    marg (joint (s.cell p)) (S.image r) a =
      marg (V := fun _ => Bool) (fun x => (law p false x : ℝ)) S (view s.role a) := by
  apply marg_view
  intro u
  simpa [density,joint] using s.push p hg hp false u

theorem intervention (hg : Acyclic G) (hp : s.Can p) (a : Space s.c)
    (ha : view s.role a = fun _ => true) :
    marg (trunc (s.cell p) (r 0) a) {r 1} a =
      marg (V := fun _ => Bool) (fun x => ((if x 0 then law p true x else 0 : ℚ) : ℝ))
        {1} (fun _ => true) := by
  have eq (b : Space s.c) : trunc (s.cell p) (r 0) a b =
      if view s.role b 0 then s.density p true b else 0 := by
    have he : view s.role b 0 = true ↔ b (r 0) = a (r 0) := by
      rw [← show view s.role a 0 = true from congrFun ha 0]
      simp [view]
    simp only [trunc, mem_singleton, forall_eq, he, density,true_and,
      sdiff_singleton_eq_erase]
    congr 1
    rw [← mul_prod_erase univ _ (mem_univ (r 0))]
    simp only [ite_true,one_mul]
    refine prod_congr rfl fun i hi => ?_
    rw [ite_eq_right (mem_erase.mp hi).1]
  have ht (u : X → ℝ) :
      ∑ b, u (view s.role b) * trunc (s.cell p) (r 0) a b =
        ∑ x, u x * ((if x 0 then law p true x else 0 : ℚ) : ℝ) := by
    simpa [eq,ite_mul,mul_ite,apply_ite Rat.cast] using
      s.push p hg hp true (fun x => if x 0 then u x else 0)
  simpa only [ha, image_singleton] using marg_view s.role _ _ ht {1} a

theorem blocked (hg : Acyclic G) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hp : s.Can p) (hf : fails p) : False := by
  let a := s.pack (fun _ => true) (fun _ => false)
  have ha : view s.role a = fun _ => true := s.pack_view _ _
  have pos (x : X) : 0 < (law p false x : ℝ) := by
    apply Rat.cast_pos.mpr
    have hw (z : Fin m → Bool) (k : R) : 0 < wt p x z k (x k) :=
      coin_pos _ _ _
    apply div_pos _ (pow_pos (by norm_num) m)
    exact sum_pos (fun z _ => mul_pos (mul_pos (mul_pos (hw z 0) (hw z 1))
      (hw z 2)) (hw z 3)) univ_nonempty
  have hm (S : Finset R) (b : Space s.c) :
      marg (joint (s.cell p)) (S.image r) b ≠ 0 := by
    rw [s.obs p hg hp]
    exact (marg_pos (fun x => (pos x).le) S (pos _)).ne'
  have h := closure hv (s.cell p) (s.cell_local p) (s.cell_sum p) (s.cell_nn p) hm a
  rw [s.intervention p hg hp a ha,eval_view s.role s.inj _ _ (s.obs p hg hp),
      ha, Formula.eval_cast,marg_cast] at h
  exact hf (Rat.cast_injective (α := ℝ) h)
end Setup

theorem forbid (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    {m : ℕ} {p : Plan m} (hf : fails p)
    (root : Fin m → Fin n) (hh : ∀ j, Hidden r (root j))
    (hp : ∀ k, ∀ u ∈ p k, Wire G r (Sum.elim r root u) (r k)) : False := by
  let c := fun i => if ∃ k, r k = i then Fintype.card Bool
    else Fintype.card (Src m → Bool)
  let s : Setup G r m := {
    inj := hr, root := root, hidden := hh, c := c
    role := fun k => (Fintype.equivFinOfCardEq (α := Bool)
      (show Fintype.card Bool = c (r k) from
        (ite_eq_left (show ∃ j, r j = r k from ⟨k,rfl⟩)).symm)).symm
    aux := fun i hi => (Fintype.equivFinOfCardEq (α := Src m → Bool)
      (show Fintype.card (Src m → Bool) = c i from
        (ite_eq_right (fun ⟨k,hk⟩ => hi k hk)).symm)).symm }
  exact s.blocked p hg hv hp hf

/- Separation certificates. Every ancestor receives a unique label.
   The label passes to each unconditioned parent, so it cannot change
   on a moral edge between two unconditioned vertices. -/
section

theorem moral_cut_dir {H : Graph (Fin n)} {x y : Fin n} {Z : Finset (Fin n)}
    (L : Fin n → ℕ → Prop)
    (unq : ∀ i a b, L i a → L i b → a = b)
    (up : ∀ i j a, i ∈ H j → i ∉ Z → L j a → L i a)
    (hz : ∀ i ∈ Z, ∃ a, L i a)
    {u v : ℕ} (hx : L x u) (hy : L y v) (hd : u ≠ v) :
    DSepDir H {x} {y} Z := by
  let A := ancestors H ({x} ∪ {y} ∪ Z)
  have covered : ∀ j ∈ A, ∃ a, L j a := by
    unfold A ancestors
    generalize Fintype.card (Fin n) = k
    induction k with
    | zero =>
      intro j hj
      simp only [Function.iterate_zero_apply,mem_union,mem_singleton] at hj
      rcases hj with (rfl|rfl)|h
      · exact ⟨_,hx⟩
      · exact ⟨_,hy⟩
      · exact hz j h
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      simp only [addParents,mem_union,mem_filter,mem_univ,true_and] at hj
      rcases hj with h|h
      · exact ih _ h
      obtain ⟨i,hi,hji⟩ := h
      by_cases hjz : j ∈ Z
      · exact hz _ hjz
      obtain ⟨a,ha⟩ := ih i hi
      exact ⟨a,up j i a hji hjz ha⟩
  have step (i j) (hi : i ∉ Z) (hj : j ∉ Z) (h : moralAdj H A i j)
      (li : L i u) : L j u := by
    rcases h with ⟨_,hj',e|e|⟨k,hk,e,f⟩⟩
    · exact up j i u e hj li
    · obtain ⟨a,ha⟩ := covered _ hj'
      rwa [unq i _ _ li (up i j a e hi ha)]
    · obtain ⟨a,ha⟩ := covered _ hk
      rw [unq i _ _ li (up i k a e hi ha)]
      exact up j k a f hj ha
  have visit (k : ℕ) : ∀ j ∈ (addNeighbours H A Z)^[k] ({x} \ Z),
      j ∉ Z ∧ L j u := by
    induction k with
    | zero =>
      intro j hj
      obtain ⟨h,hz'⟩ := mem_sdiff.mp hj
      rw [mem_singleton] at h
      exact ⟨hz', h.symm ▸ hx⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      simp only [addNeighbours,mem_union,mem_filter,mem_univ,true_and] at hj
      rcases hj with h|h
      · exact ih j h
      obtain ⟨hjz,i,hi,e⟩ := h
      exact ⟨hjz,step i j (ih i hi).1 hjz e (ih i hi).2⟩
  apply disjoint_left.mpr
  intro j hj h
  obtain rfl := mem_singleton.mp (mem_sdiff.mp h).1
  exact hd (unq j u v (visit _ j hj).2 hy)

def label (G : Graph (Fin n)) (r : R → Fin n) (B : Finset R) (c : R → ℕ)
    (i : Fin n) (a : ℕ) : Prop :=
  ∃ k, c k = a ∧ c k ≠ 0 ∧
    (r k = i ∨ Hidden r i ∧ k ∉ B ∧ Wire G r i (r k))

theorem label_role {B : Finset R} {c : R → ℕ} {k : R} (hk : c k ≠ 0) :
    label G r B c (r k) (c k) := ⟨k,rfl,hk,.inl rfl⟩

theorem cut (hr : Function.Injective r) (x y : R) (B U Z : Finset R) (c : R → ℕ)
    (hc : c x ≠ 0 ∧ c y ≠ 0 ∧ c x ≠ c y ∧ ∀ k ∈ Z, c k ≠ 0)
    (hd : ∀ i j, i ∉ U → i ∉ Z → j ∉ B → c j ≠ 0 → c i ≠ c j →
      ¬ Wire G r (r i) (r j))
    (hb : ∀ i j, i ∉ B → j ∉ B → c i ≠ 0 → c j ≠ 0 → c i ≠ c j →
      ¬ Shared G r i j) :
    DSep (under (bar G (B.image r)) (U.image r)) {r x} {r y} (Z.image r) := by
  let L := label G r B c
  have unq (i a b) (ha : L i a) (hb' : L i b) : a = b := by
    obtain ⟨k,rfl,hk,h|⟨hi,h1,h2⟩⟩ := ha <;>
      obtain ⟨l,rfl,hl,g|⟨hj,g1,g2⟩⟩ := hb'
    · exact congrArg c (hr (h.trans g.symm))
    · exact (hj k h).elim
    · exact (hi l g).elim
    · by_contra ne
      exact hb k l h1 g1 hk hl ne ⟨i,hi,h2,g2⟩
  have up (i j a) (he : i ∈ under (bar G (B.image r)) (U.image r) j)
      (iz : i ∉ Z.image r) (hj : L j a) : L i a := by
    obtain ⟨h,iu⟩ := mem_sdiff.mp he
    have jb : j ∉ B.image r := by
      intro hh
      simp [bar,hh] at h
    rw [bar, ite_eq_right jb] at h
    obtain ⟨k,rfl,hk,w⟩ := hj
    have wk : k ∉ B ∧ Wire G r i (r k) := by
      rcases w with rfl|⟨hj',kb,w⟩
      · exact ⟨fun he' => jb (mem_image_of_mem _ he'),.edge h⟩
      · refine ⟨kb, ?_⟩
        clear jb
        -- Extend the path at its source.
        generalize heq : r k = t at w ⊢
        clear heq
        induction w with
        | edge h' => exact .step (.edge h) hj' h'
        | step _ hn h' ih => exact .step ih hn h'
    by_cases ih : ∃ l, r l = i
    · obtain ⟨l,rfl⟩ := ih
      have cl : c l = c k := by
        by_contra ne
        exact hd l k (fun hl => iu (mem_image_of_mem _ hl))
          (fun hl => iz (mem_image_of_mem _ hl)) wk.1 hk ne wk.2
      rw [← cl]
      exact label_role (cl.symm ▸ hk)
    · exact ⟨k,rfl,hk,.inr ⟨fun l hl => ih ⟨l,hl⟩,wk⟩⟩
  have hz (i) (hi : i ∈ Z.image r) : ∃ a, L i a := by
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact ⟨_,label_role (hc.2.2.2 k hk)⟩
  exact ⟨moral_cut_dir L unq up hz (label_role hc.1) (label_role hc.2.1) hc.2.2.1,
    moral_cut_dir L unq up hz (label_role hc.2.1) (label_role hc.1) hc.2.2.1.symm⟩
end

/- A coloring of the four roles uses 0 for an unmarked vertex.
   Two lists give all projected paths and common sources that must be
   absent for the coloring to extend to the DAG. -/
def Sep (G : Graph (Fin n)) (r : R → Fin n) (x y : R) (B U Z : Finset R) : Prop :=
  DSep (under (bar G (B.image r)) (U.image r)) {r x} {r y} (Z.image r)

def Absent (P : R → R → Prop) (l : List (R × R)) : Prop :=
  ∀ i j, (i,j) ∈ l → ¬ P i j

theorem noNil {P : R → R → Prop} : Absent P [] := by simp [Absent]
theorem noCons {P : R → R → Prop} {i j} {l} (h : ¬ P i j) (t : Absent P l) :
    Absent P ((i,j)::l) := by
  intro x y he
  rcases List.mem_cons.mp he with he|he
  · cases he
    exact h
  · exact t x y he

theorem cutCert (hr : Function.Injective r) {x y : R} {B U Z : Finset R}
    (c : R → ℕ) (d b : List (R × R))
    (hc : c x ≠ 0 ∧ c y ≠ 0 ∧ c x ≠ c y ∧ (∀ k ∈ Z, c k ≠ 0) ∧
      (∀ i j, i ∉ U → i ∉ Z → j ∉ B → c j ≠ 0 → c i ≠ c j → (i,j) ∈ d) ∧
      (∀ i j, i ∉ B → j ∉ B → c i ≠ 0 → c j ≠ 0 → c i ≠ c j →
        (i,j) ∈ b ∨ (j,i) ∈ b))
    (hd : Absent (fun i j => Wire G r (r i) (r j)) d)
    (hb : Absent (Shared G r) b) : Sep G r x y B U Z := by
  obtain ⟨hx,hy,hne,hz,h1,h2⟩ := hc
  refine cut hr x y B U Z c ⟨hx,hy,hne,hz⟩
    (fun i j u z w f g => hd i j (h1 i j u z w f g)) ?_
  intro i j u v a b' ne e
  rcases h2 i j u v a b' ne with h|h
  · exact hb i j h e
  · obtain ⟨w,t,e1,e2⟩ := e
    exact hb j i h ⟨w,t,e2,e1⟩

/- Small rational witnesses. Each test is a closed inequality between
   probabilities evaluated at the all-true assignment. -/
def p0 : Plan 0 := ![[.inl 1], [], [], []]
theorem test0 : fails p0 := by decide +kernel
def p1 : Plan 1 := ![[.inr 0], [.inr 0], [], []]
theorem test1 : fails p1 := by decide +kernel
def p2 : Plan 0 := ![[.inl 2], [.inl 2], [], []]
theorem test2 : fails p2 := by decide +kernel
def p3 : Plan 0 := ![[.inl 2], [], [.inl 1], []]
theorem test3 : fails p3 := by decide +kernel
def p4 : Plan 1 := ![[.inl 2], [.inr 0], [.inr 0], []]
theorem test4 : fails p4 := by decide +kernel
def p5 : Plan 1 := ![[.inr 0], [.inl 2], [.inr 0], []]
theorem test5 : fails p5 := by decide +kernel
def p6 : Plan 0 := ![[], [.inl 3], [], [.inl 0]]
theorem test6 : fails p6 := by decide +kernel
def p7 : Plan 0 := ![[], [], [], [.inl 0, .inl 1]]
theorem test7 : fails p7 := by decide +kernel
def p8 : Plan 1 := ![[], [.inr 0], [], [.inl 0, .inr 0]]
theorem test8 : fails p8 := by decide +kernel
def p9 : Plan 0 := ![[], [.inl 0], [], [.inl 1]]
theorem test9 : fails p9 := by decide +kernel
def p10 : Plan 1 := ![[.inr 0], [], [], [.inl 1, .inr 0]]
theorem test10 : fails p10 := by decide +kernel
def p11 : Plan 2 := ![[.inr 0], [.inr 1], [], [.inr 0, .inr 1]]
theorem test11 : fails p11 := by decide +kernel
def p12 : Plan 0 := ![[.inl 2], [.inl 3], [], [.inl 2]]
theorem test12 : fails p12 := by decide +kernel
def p13 : Plan 0 := ![[.inl 3], [.inl 2], [], [.inl 2]]
theorem test13 : fails p13 := by decide +kernel
def p14 : Plan 0 := ![[], [.inl 2], [], [.inl 0, .inl 2]]
theorem test14 : fails p14 := by decide +kernel
def p15 : Plan 1 := ![[.inr 0], [.inl 2], [], [.inl 2, .inr 0]]
theorem test15 : fails p15 := by decide +kernel
def p16 : Plan 0 := ![[.inl 3], [.inl 3], [], [.inl 2]]
theorem test16 : fails p16 := by decide +kernel
def p17 : Plan 0 := ![[.inl 3], [], [.inl 1], [.inl 2]]
theorem test17 : fails p17 := by decide +kernel
def p18 : Plan 0 := ![[.inl 3], [], [], [.inl 1, .inl 2]]
theorem test18 : fails p18 := by decide +kernel
def p19 : Plan 1 := ![[.inl 3], [.inr 0], [.inr 0], [.inl 2]]
theorem test19 : fails p19 := by decide +kernel
def p20 : Plan 1 := ![[.inl 3], [.inr 0], [], [.inl 2, .inr 0]]
theorem test20 : fails p20 := by decide +kernel
def p21 : Plan 1 := ![[.inr 0], [.inl 3], [.inr 0], [.inl 2]]
theorem test21 : fails p21 := by decide +kernel
def p22 : Plan 0 := ![[], [], [.inl 1], [.inl 0, .inl 2]]
theorem test22 : fails p22 := by decide +kernel
def p23 : Plan 1 := ![[], [.inr 0], [.inr 0], [.inl 0, .inl 2]]
theorem test23 : fails p23 := by decide +kernel
def p24 : Plan 1 := ![[.inr 0], [], [.inl 1], [.inl 2, .inr 0]]
theorem test24 : fails p24 := by decide +kernel
def p25 : Plan 2 := ![[.inr 1], [.inr 0], [.inr 0], [.inl 2, .inr 1]]
theorem test25 : fails p25 := by decide +kernel
def p26 : Plan 0 := ![[.inl 2], [.inl 3], [.inl 3], []]
theorem test26 : fails p26 := by decide +kernel
def p27 : Plan 0 := ![[.inl 2], [], [.inl 3], [.inl 1]]
theorem test27 : fails p27 := by decide +kernel
def p28 : Plan 1 := ![[.inl 2], [.inr 0], [.inl 3], [.inr 0]]
theorem test28 : fails p28 := by decide +kernel
def p29 : Plan 0 := ![[.inl 2, .inl 3], [.inl 3], [], []]
theorem test29 : fails p29 := by decide +kernel
def p30 : Plan 0 := ![[.inl 2, .inl 3], [], [], [.inl 1]]
theorem test30 : fails p30 := by decide +kernel
def p31 : Plan 1 := ![[.inl 2, .inl 3], [.inr 0], [], [.inr 0]]
theorem test31 : fails p31 := by decide +kernel
def p32 : Plan 1 := ![[.inl 2], [.inl 3], [.inr 0], [.inr 0]]
theorem test32 : fails p32 := by decide +kernel
def p33 : Plan 1 := ![[.inl 2, .inr 0], [.inl 3], [], [.inr 0]]
theorem test33 : fails p33 := by decide +kernel
def p34 : Plan 0 := ![[.inl 3], [.inl 2], [.inl 3], []]
theorem test34 : fails p34 := by decide +kernel
def p35 : Plan 0 := ![[], [.inl 2], [.inl 0, .inl 3], []]
theorem test35 : fails p35 := by decide +kernel
def p36 : Plan 0 := ![[], [.inl 2], [.inl 3], [.inl 0]]
theorem test36 : fails p36 := by decide +kernel
def p37 : Plan 1 := ![[.inr 0], [.inl 2], [.inl 3], [.inr 0]]
theorem test37 : fails p37 := by decide +kernel
def p38 : Plan 0 := ![[.inl 3], [.inl 2], [], [.inl 1]]
theorem test38 : fails p38 := by decide +kernel
def p39 : Plan 1 := ![[.inl 3], [.inl 2], [.inr 0], [.inr 0]]
theorem test39 : fails p39 := by decide +kernel
def p40 : Plan 1 := ![[], [.inl 2], [.inl 0, .inr 0], [.inr 0]]
theorem test40 : fails p40 := by decide +kernel
def p41 : Plan 1 := ![[], [.inl 2], [.inr 0], [.inl 0, .inr 0]]
theorem test41 : fails p41 := by decide +kernel
def p42 : Plan 2 := ![[.inr 1], [.inl 2], [.inr 0], [.inr 0, .inr 1]]
theorem test42 : fails p42 := by decide +kernel
def p43 : Plan 0 := ![[.inl 3], [.inl 3], [.inl 3], []]
theorem test43 : fails p43 := by decide +kernel
def p44 : Plan 0 := ![[.inl 3], [], [.inl 3], [.inl 1]]
theorem test44 : fails p44 := by decide +kernel
def p45 : Plan 1 := ![[.inl 3], [.inr 0], [.inl 3], [.inr 0]]
theorem test45 : fails p45 := by decide +kernel
def p46 : Plan 0 := ![[], [.inl 3], [.inl 0, .inl 3], []]
theorem test46 : fails p46 := by decide +kernel
def p47 : Plan 1 := ![[.inr 0], [.inl 3], [.inl 3, .inr 0], []]
theorem test47 : fails p47 := by decide +kernel
def p48 : Plan 1 := ![[.inr 0], [.inl 3], [.inl 3], [.inr 0]]
theorem test48 : fails p48 := by decide +kernel
def p49 : Plan 0 := ![[], [], [.inl 0, .inl 3], [.inl 1]]
theorem test49 : fails p49 := by decide +kernel
def p50 : Plan 1 := ![[], [.inr 0], [.inl 0, .inl 3], [.inr 0]]
theorem test50 : fails p50 := by decide +kernel
def p51 : Plan 1 := ![[.inr 0], [], [.inl 3, .inr 0], [.inl 1]]
theorem test51 : fails p51 := by decide +kernel
def p52 : Plan 2 := ![[.inr 0], [.inr 1], [.inl 3, .inr 0], [.inr 1]]
theorem test52 : fails p52 := by decide +kernel
def p53 : Plan 0 := ![[.inl 3], [.inl 3], [.inl 1], []]
theorem test53 : fails p53 := by decide +kernel
def p54 : Plan 1 := ![[.inl 3], [.inl 3], [.inr 0], [.inr 0]]
theorem test54 : fails p54 := by decide +kernel
def p55 : Plan 1 := ![[.inl 3, .inr 0], [.inl 3], [.inr 0], []]
theorem test55 : fails p55 := by decide +kernel
def p56 : Plan 0 := ![[.inl 3], [], [.inl 1], [.inl 1]]
theorem test56 : fails p56 := by decide +kernel
def p57 : Plan 1 := ![[.inl 3], [.inr 0], [.inl 1], [.inr 0]]
theorem test57 : fails p57 := by decide +kernel
def p58 : Plan 1 := ![[.inl 3], [], [.inr 0], [.inl 1, .inr 0]]
theorem test58 : fails p58 := by decide +kernel
def p59 : Plan 1 := ![[.inl 3, .inr 0], [], [.inr 0], [.inl 1]]
theorem test59 : fails p59 := by decide +kernel
def p60 : Plan 1 := ![[.inl 3], [.inr 0], [.inr 0], [.inl 1]]
theorem test60 : fails p60 := by decide +kernel
def p61 : Plan 2 := ![[.inl 3], [.inr 1], [.inr 0], [.inr 0, .inr 1]]
theorem test61 : fails p61 := by decide +kernel
def p62 : Plan 2 := ![[.inl 3, .inr 0], [.inr 1], [.inr 0], [.inr 1]]
theorem test62 : fails p62 := by decide +kernel
def p63 : Plan 0 := ![[], [.inl 3], [.inl 0, .inl 1], []]
theorem test63 : fails p63 := by decide +kernel
def p64 : Plan 1 := ![[], [.inl 3], [.inl 0, .inr 0], [.inr 0]]
theorem test64 : fails p64 := by decide +kernel
def p65 : Plan 0 := ![[], [.inl 0, .inl 3], [.inl 1], []]
theorem test65 : fails p65 := by decide +kernel
def p66 : Plan 1 := ![[.inr 0], [.inl 3], [.inl 1, .inr 0], []]
theorem test66 : fails p66 := by decide +kernel
def p67 : Plan 1 := ![[.inr 0], [.inl 3], [.inl 1], [.inr 0]]
theorem test67 : fails p67 := by decide +kernel
def p68 : Plan 2 := ![[.inr 1], [.inl 3], [.inr 0, .inr 1], [.inr 0]]
theorem test68 : fails p68 := by decide +kernel
def p69 : Plan 2 := ![[.inr 0, .inr 1], [.inl 3], [.inr 0], [.inr 1]]
theorem test69 : fails p69 := by decide +kernel
def p70 : Plan 0 := ![[], [], [.inl 0, .inl 1], [.inl 1]]
theorem test70 : fails p70 := by decide +kernel
def p71 : Plan 1 := ![[], [.inr 0], [.inl 0, .inl 1], [.inr 0]]
theorem test71 : fails p71 := by decide +kernel
def p72 : Plan 1 := ![[], [], [.inl 0, .inr 0], [.inl 1, .inr 0]]
theorem test72 : fails p72 := by decide +kernel
def p73 : Plan 1 := ![[], [.inr 0], [.inl 0, .inr 0], [.inl 1]]
theorem test73 : fails p73 := by decide +kernel
def p74 : Plan 2 := ![[], [.inr 1], [.inl 0, .inr 0], [.inr 0, .inr 1]]
theorem test74 : fails p74 := by decide +kernel
def p75 : Plan 1 := ![[], [.inl 0, .inr 0], [.inl 1], [.inr 0]]
theorem test75 : fails p75 := by decide +kernel
def p76 : Plan 1 := ![[.inr 0], [], [.inl 1, .inr 0], [.inl 1]]
theorem test76 : fails p76 := by decide +kernel
def p77 : Plan 2 := ![[.inr 0], [.inr 1], [.inl 1, .inr 0], [.inr 1]]
theorem test77 : fails p77 := by decide +kernel
def p78 : Plan 2 := ![[.inr 1], [], [.inr 0, .inr 1], [.inl 1, .inr 0]]
theorem test78 : fails p78 := by decide +kernel
def p79 : Plan 2 := ![[.inr 0], [.inr 1], [.inr 0, .inr 1], [.inl 1]]
theorem test79 : fails p79 := by decide +kernel
def p80 : Plan 3 := ![[.inr 1], [.inr 2], [.inr 0, .inr 1], [.inr 0, .inr 2]]
theorem test80 : fails p80 := by decide +kernel
def p86 : Plan 1 := ![[], [], [.inl 0, .inl 1, .inr 0], [.inl 2, .inr 0]]
theorem test86 : fails p86 := by decide +kernel
def p87 : Plan 2 := ![[], [.inr 1], [.inl 0, .inr 0, .inr 1], [.inl 2, .inr 0]]
theorem test87 : fails p87 := by decide +kernel
def p88 : Plan 1 := ![[], [.inl 0], [.inl 1, .inr 0], [.inl 2, .inr 0]]
theorem test88 : fails p88 := by decide +kernel
def p89 : Plan 2 := ![[.inr 1], [], [.inl 1, .inr 0, .inr 1], [.inl 2, .inr 0]]
theorem test89 : fails p89 := by decide +kernel
def p90 : Plan 3 := ![[.inr 1], [.inr 2], [.inr 0, .inr 1, .inr 2], [.inl 2, .inr 0]]
theorem test90 : fails p90 := by decide +kernel

theorem everyRole {P : R → Prop} (a : P 0) (b : P 1) (c : P 2) (d : P 3) :
    ∀ k, P k := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨a,b,c,d,trivial⟩

theorem listStep {α : Type} {P : α → Prop} {i : α} {l : List α}
    (h : P i) (t : ∀ j ∈ l, P j) : ∀ j ∈ i::l, P j := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact h
  · exact t j hj

theorem listNil {α : Type} {P : α → Prop} : ∀ j ∈ ([] : List α), P j := by simp

/- Exclude path configurations by pulling the corresponding witness
   back to the DAG. Opposing directed paths contradict the ranking. -/
theorem block0 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 1) (r 0)) := by
  rintro hYT
  refine forbid hg hr hv test0 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hYT listNil)
    · exact listNil
    · exact listNil
    · exact listNil

theorem block1 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Shared G r 0 1) := by
  rintro hty
  obtain ⟨vty,oty,htyt,htyy⟩ := hty
  refine forbid hg hr hv test1 ![vty] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oty,trivial⟩
  · apply everyRole
    · exact (listStep htyt listNil)
    · exact (listStep htyy listNil)
    · exact listNil
    · exact listNil

theorem block2 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 0) ∧ Wire G r (r 2) (r 1)) := by
  rintro ⟨hAT,hAY⟩
  refine forbid hg hr hv test2 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hAT listNil)
    · exact (listStep hAY listNil)
    · exact listNil
    · exact listNil

theorem block3 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 0) ∧ Wire G r (r 1) (r 2)) := by
  rintro ⟨hAT,hYA⟩
  refine forbid hg hr hv test3 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hAT listNil)
    · exact listNil
    · exact (listStep hYA listNil)
    · exact listNil

theorem block4 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 0) ∧ Shared G r 2 1) := by
  rintro ⟨hAT,hay⟩
  obtain ⟨vay,oay,haya,hayy⟩ := hay
  refine forbid hg hr hv test4 ![vay] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oay,trivial⟩
  · apply everyRole
    · exact (listStep hAT listNil)
    · exact (listStep hayy listNil)
    · exact (listStep haya listNil)
    · exact listNil

theorem block5 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 1) ∧ Shared G r 2 0) := by
  rintro ⟨hAY,hat⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  refine forbid hg hr hv test5 ![vat] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact (listStep hAY listNil)
    · exact (listStep hata listNil)
    · exact listNil

theorem block6 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 1) ∧ Wire G r (r 0) (r 3)) := by
  rintro ⟨hBY,hTB⟩
  refine forbid hg hr hv test6 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact (listStep hBY listNil)
    · exact listNil
    · exact (listStep hTB listNil)

theorem block7 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 0) (r 3) ∧ Wire G r (r 1) (r 3)) := by
  rintro ⟨hTB,hYB⟩
  refine forbid hg hr hv test7 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact listNil
    · exact listNil
    · exact (listStep hTB (listStep hYB listNil))

theorem block8 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 0) (r 3) ∧ Shared G r 3 1) := by
  rintro ⟨hTB,hby⟩
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test8 ![vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oby,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hbyy listNil)
    · exact listNil
    · exact (listStep hTB (listStep hbyb listNil))

theorem block9 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 0) (r 1) ∧ Wire G r (r 1) (r 3)) := by
  rintro ⟨hTY,hYB⟩
  refine forbid hg hr hv test9 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact (listStep hTY listNil)
    · exact listNil
    · exact (listStep hYB listNil)

theorem block10 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 1) (r 3) ∧ Shared G r 3 0) := by
  rintro ⟨hYB,hbt⟩
  obtain ⟨vbt,obt,hbtb,hbtt⟩ := hbt
  refine forbid hg hr hv test10 ![vbt] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨obt,trivial⟩
  · apply everyRole
    · exact (listStep hbtt listNil)
    · exact listNil
    · exact listNil
    · exact (listStep hYB (listStep hbtb listNil))

theorem block11 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Shared G r 3 0 ∧ Shared G r 3 1) := by
  rintro ⟨hbt,hby⟩
  obtain ⟨vbt,obt,hbtb,hbtt⟩ := hbt
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test11 ![vbt, vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨obt, oby,trivial⟩
  · apply everyRole
    · exact (listStep hbtt listNil)
    · exact (listStep hbyy listNil)
    · exact listNil
    · exact (listStep hbtb (listStep hbyb listNil))

theorem block12 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 2) (r 0) ∧ Wire G r (r 3) (r 1)) := by
  rintro ⟨hAB,hAT,hBY⟩
  refine forbid hg hr hv test12 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hAT listNil)
    · exact (listStep hBY listNil)
    · exact listNil
    · exact (listStep hAB listNil)

theorem block13 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 2) (r 1) ∧ Wire G r (r 3) (r 0)) := by
  rintro ⟨hAB,hAY,hBT⟩
  refine forbid hg hr hv test13 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hAY listNil)
    · exact listNil
    · exact (listStep hAB listNil)

theorem block14 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 2) (r 1) ∧ Wire G r (r 0) (r 3)) := by
  rintro ⟨hAB,hAY,hTB⟩
  refine forbid hg hr hv test14 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact (listStep hAY listNil)
    · exact listNil
    · exact (listStep hTB (listStep hAB listNil))

theorem block15 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 2) (r 1) ∧ Shared G r 3 0) := by
  rintro ⟨hAB,hAY,hbt⟩
  obtain ⟨vbt,obt,hbtb,hbtt⟩ := hbt
  refine forbid hg hr hv test15 ![vbt] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨obt,trivial⟩
  · apply everyRole
    · exact (listStep hbtt listNil)
    · exact (listStep hAY listNil)
    · exact listNil
    · exact (listStep hAB (listStep hbtb listNil))

theorem block16 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 3) (r 0) ∧ Wire G r (r 3) (r 1)) := by
  rintro ⟨hAB,hBT,hBY⟩
  refine forbid hg hr hv test16 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hBY listNil)
    · exact listNil
    · exact (listStep hAB listNil)

theorem block17 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 3) (r 0) ∧ Wire G r (r 1) (r 2)) := by
  rintro ⟨hAB,hBT,hYA⟩
  refine forbid hg hr hv test17 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact listNil
    · exact (listStep hYA listNil)
    · exact (listStep hAB listNil)

theorem block18 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 3) (r 0) ∧ Wire G r (r 1) (r 3)) := by
  rintro ⟨hAB,hBT,hYB⟩
  refine forbid hg hr hv test18 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact listNil
    · exact listNil
    · exact (listStep hYB (listStep hAB listNil))

theorem block19 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 3) (r 0) ∧ Shared G r 2 1) := by
  rintro ⟨hAB,hBT,hay⟩
  obtain ⟨vay,oay,haya,hayy⟩ := hay
  refine forbid hg hr hv test19 ![vay] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oay,trivial⟩
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hayy listNil)
    · exact (listStep haya listNil)
    · exact (listStep hAB listNil)

theorem block20 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 3) (r 0) ∧ Shared G r 3 1) := by
  rintro ⟨hAB,hBT,hby⟩
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test20 ![vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oby,trivial⟩
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hbyy listNil)
    · exact listNil
    · exact (listStep hAB (listStep hbyb listNil))

theorem block21 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 3) (r 1) ∧ Shared G r 2 0) := by
  rintro ⟨hAB,hBY,hat⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  refine forbid hg hr hv test21 ![vat] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact (listStep hBY listNil)
    · exact (listStep hata listNil)
    · exact (listStep hAB listNil)

theorem block22 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 0) (r 3) ∧ Wire G r (r 1) (r 2)) := by
  rintro ⟨hAB,hTB,hYA⟩
  refine forbid hg hr hv test22 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact listNil
    · exact (listStep hYA listNil)
    · exact (listStep hTB (listStep hAB listNil))

theorem block23 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 0) (r 3) ∧ Shared G r 2 1) := by
  rintro ⟨hAB,hTB,hay⟩
  obtain ⟨vay,oay,haya,hayy⟩ := hay
  refine forbid hg hr hv test23 ![vay] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oay,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hayy listNil)
    · exact (listStep haya listNil)
    · exact (listStep hTB (listStep hAB listNil))

theorem block24 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 1) (r 2) ∧ Shared G r 3 0) := by
  rintro ⟨hAB,hYA,hbt⟩
  obtain ⟨vbt,obt,hbtb,hbtt⟩ := hbt
  refine forbid hg hr hv test24 ![vbt] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨obt,trivial⟩
  · apply everyRole
    · exact (listStep hbtt listNil)
    · exact listNil
    · exact (listStep hYA listNil)
    · exact (listStep hAB (listStep hbtb listNil))

theorem block25 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Shared G r 2 1 ∧ Shared G r 3 0) := by
  rintro ⟨hAB,hay,hbt⟩
  obtain ⟨vay,oay,haya,hayy⟩ := hay
  obtain ⟨vbt,obt,hbtb,hbtt⟩ := hbt
  refine forbid hg hr hv test25 ![vay, vbt] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oay, obt,trivial⟩
  · apply everyRole
    · exact (listStep hbtt listNil)
    · exact (listStep hayy listNil)
    · exact (listStep haya listNil)
    · exact (listStep hAB (listStep hbtb listNil))

theorem block26 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 0) ∧ Wire G r (r 3) (r 2) ∧ Wire G r (r 3) (r 1)) := by
  rintro ⟨hAT,hBA,hBY⟩
  refine forbid hg hr hv test26 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hAT listNil)
    · exact (listStep hBY listNil)
    · exact (listStep hBA listNil)
    · exact listNil

theorem block27 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 0) ∧ Wire G r (r 3) (r 2) ∧ Wire G r (r 1) (r 3)) := by
  rintro ⟨hAT,hBA,hYB⟩
  refine forbid hg hr hv test27 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hAT listNil)
    · exact listNil
    · exact (listStep hBA listNil)
    · exact (listStep hYB listNil)

theorem block28 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 0) ∧ Wire G r (r 3) (r 2) ∧ Shared G r 3 1) := by
  rintro ⟨hAT,hBA,hby⟩
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test28 ![vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oby,trivial⟩
  · apply everyRole
    · exact (listStep hAT listNil)
    · exact (listStep hbyy listNil)
    · exact (listStep hBA listNil)
    · exact (listStep hbyb listNil)

theorem block29 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 0) ∧ Wire G r (r 3) (r 0) ∧ Wire G r (r 3) (r 1)) := by
  rintro ⟨hAT,hBT,hBY⟩
  refine forbid hg hr hv test29 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hAT (listStep hBT listNil))
    · exact (listStep hBY listNil)
    · exact listNil
    · exact listNil

theorem block30 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 0) ∧ Wire G r (r 3) (r 0) ∧ Wire G r (r 1) (r 3)) := by
  rintro ⟨hAT,hBT,hYB⟩
  refine forbid hg hr hv test30 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hAT (listStep hBT listNil))
    · exact listNil
    · exact listNil
    · exact (listStep hYB listNil)

theorem block31 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 0) ∧ Wire G r (r 3) (r 0) ∧ Shared G r 3 1) := by
  rintro ⟨hAT,hBT,hby⟩
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test31 ![vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oby,trivial⟩
  · apply everyRole
    · exact (listStep hAT (listStep hBT listNil))
    · exact (listStep hbyy listNil)
    · exact listNil
    · exact (listStep hbyb listNil)

theorem block32 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 0) ∧ Wire G r (r 3) (r 1) ∧ Shared G r 2 3) := by
  rintro ⟨hAT,hBY,hab⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  refine forbid hg hr hv test32 ![vab] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab,trivial⟩
  · apply everyRole
    · exact (listStep hAT listNil)
    · exact (listStep hBY listNil)
    · exact (listStep haba listNil)
    · exact (listStep habb listNil)

theorem block33 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 0) ∧ Wire G r (r 3) (r 1) ∧ Shared G r 3 0) := by
  rintro ⟨hAT,hBY,hbt⟩
  obtain ⟨vbt,obt,hbtb,hbtt⟩ := hbt
  refine forbid hg hr hv test33 ![vbt] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨obt,trivial⟩
  · apply everyRole
    · exact (listStep hAT (listStep hbtt listNil))
    · exact (listStep hBY listNil)
    · exact listNil
    · exact (listStep hbtb listNil)

theorem block34 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 1) ∧ Wire G r (r 3) (r 2) ∧ Wire G r (r 3) (r 0)) := by
  rintro ⟨hAY,hBA,hBT⟩
  refine forbid hg hr hv test34 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hAY listNil)
    · exact (listStep hBA listNil)
    · exact listNil

theorem block35 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 1) ∧ Wire G r (r 3) (r 2) ∧ Wire G r (r 0) (r 2)) := by
  rintro ⟨hAY,hBA,hTA⟩
  refine forbid hg hr hv test35 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact (listStep hAY listNil)
    · exact (listStep hTA (listStep hBA listNil))
    · exact listNil

theorem block36 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 1) ∧ Wire G r (r 3) (r 2) ∧ Wire G r (r 0) (r 3)) := by
  rintro ⟨hAY,hBA,hTB⟩
  refine forbid hg hr hv test36 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact (listStep hAY listNil)
    · exact (listStep hBA listNil)
    · exact (listStep hTB listNil)

theorem block37 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 1) ∧ Wire G r (r 3) (r 2) ∧ Shared G r 3 0) := by
  rintro ⟨hAY,hBA,hbt⟩
  obtain ⟨vbt,obt,hbtb,hbtt⟩ := hbt
  refine forbid hg hr hv test37 ![vbt] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨obt,trivial⟩
  · apply everyRole
    · exact (listStep hbtt listNil)
    · exact (listStep hAY listNil)
    · exact (listStep hBA listNil)
    · exact (listStep hbtb listNil)

theorem block38 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 1) ∧ Wire G r (r 3) (r 0) ∧ Wire G r (r 1) (r 3)) := by
  rintro ⟨hAY,hBT,hYB⟩
  refine forbid hg hr hv test38 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hAY listNil)
    · exact listNil
    · exact (listStep hYB listNil)

theorem block39 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 1) ∧ Wire G r (r 3) (r 0) ∧ Shared G r 2 3) := by
  rintro ⟨hAY,hBT,hab⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  refine forbid hg hr hv test39 ![vab] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab,trivial⟩
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hAY listNil)
    · exact (listStep haba listNil)
    · exact (listStep habb listNil)

theorem block40 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 1) ∧ Wire G r (r 0) (r 2) ∧ Shared G r 2 3) := by
  rintro ⟨hAY,hTA,hab⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  refine forbid hg hr hv test40 ![vab] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hAY listNil)
    · exact (listStep hTA (listStep haba listNil))
    · exact (listStep habb listNil)

theorem block41 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 1) ∧ Wire G r (r 0) (r 3) ∧ Shared G r 2 3) := by
  rintro ⟨hAY,hTB,hab⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  refine forbid hg hr hv test41 ![vab] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hAY listNil)
    · exact (listStep haba listNil)
    · exact (listStep hTB (listStep habb listNil))

theorem block42 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 1) ∧ Shared G r 2 3 ∧ Shared G r 3 0) := by
  rintro ⟨hAY,hab,hbt⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  obtain ⟨vbt,obt,hbtb,hbtt⟩ := hbt
  refine forbid hg hr hv test42 ![vab, vbt] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab, obt,trivial⟩
  · apply everyRole
    · exact (listStep hbtt listNil)
    · exact (listStep hAY listNil)
    · exact (listStep haba listNil)
    · exact (listStep habb (listStep hbtb listNil))

theorem block43 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 2) ∧ Wire G r (r 3) (r 0) ∧ Wire G r (r 3) (r 1)) := by
  rintro ⟨hBA,hBT,hBY⟩
  refine forbid hg hr hv test43 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hBY listNil)
    · exact (listStep hBA listNil)
    · exact listNil

theorem block44 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 2) ∧ Wire G r (r 3) (r 0) ∧ Wire G r (r 1) (r 3)) := by
  rintro ⟨hBA,hBT,hYB⟩
  refine forbid hg hr hv test44 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact listNil
    · exact (listStep hBA listNil)
    · exact (listStep hYB listNil)

theorem block45 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 2) ∧ Wire G r (r 3) (r 0) ∧ Shared G r 3 1) := by
  rintro ⟨hBA,hBT,hby⟩
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test45 ![vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oby,trivial⟩
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hbyy listNil)
    · exact (listStep hBA listNil)
    · exact (listStep hbyb listNil)

theorem block46 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 2) ∧ Wire G r (r 3) (r 1) ∧ Wire G r (r 0) (r 2)) := by
  rintro ⟨hBA,hBY,hTA⟩
  refine forbid hg hr hv test46 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact (listStep hBY listNil)
    · exact (listStep hTA (listStep hBA listNil))
    · exact listNil

theorem block47 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 2) ∧ Wire G r (r 3) (r 1) ∧ Shared G r 2 0) := by
  rintro ⟨hBA,hBY,hat⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  refine forbid hg hr hv test47 ![vat] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact (listStep hBY listNil)
    · exact (listStep hBA (listStep hata listNil))
    · exact listNil

theorem block48 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 2) ∧ Wire G r (r 3) (r 1) ∧ Shared G r 3 0) := by
  rintro ⟨hBA,hBY,hbt⟩
  obtain ⟨vbt,obt,hbtb,hbtt⟩ := hbt
  refine forbid hg hr hv test48 ![vbt] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨obt,trivial⟩
  · apply everyRole
    · exact (listStep hbtt listNil)
    · exact (listStep hBY listNil)
    · exact (listStep hBA listNil)
    · exact (listStep hbtb listNil)

theorem block49 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 2) ∧ Wire G r (r 0) (r 2) ∧ Wire G r (r 1) (r 3)) := by
  rintro ⟨hBA,hTA,hYB⟩
  refine forbid hg hr hv test49 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact listNil
    · exact (listStep hTA (listStep hBA listNil))
    · exact (listStep hYB listNil)

theorem block50 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 2) ∧ Wire G r (r 0) (r 2) ∧ Shared G r 3 1) := by
  rintro ⟨hBA,hTA,hby⟩
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test50 ![vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oby,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hbyy listNil)
    · exact (listStep hTA (listStep hBA listNil))
    · exact (listStep hbyb listNil)

theorem block51 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 2) ∧ Wire G r (r 1) (r 3) ∧ Shared G r 2 0) := by
  rintro ⟨hBA,hYB,hat⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  refine forbid hg hr hv test51 ![vat] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact listNil
    · exact (listStep hBA (listStep hata listNil))
    · exact (listStep hYB listNil)

theorem block52 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 2) ∧ Shared G r 2 0 ∧ Shared G r 3 1) := by
  rintro ⟨hBA,hat,hby⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test52 ![vat, vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat, oby,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact (listStep hbyy listNil)
    · exact (listStep hBA (listStep hata listNil))
    · exact (listStep hbyb listNil)

theorem block53 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 0) ∧ Wire G r (r 3) (r 1) ∧ Wire G r (r 1) (r 2)) := by
  rintro ⟨hBT,hBY,hYA⟩
  refine forbid hg hr hv test53 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hBY listNil)
    · exact (listStep hYA listNil)
    · exact listNil

theorem block54 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 0) ∧ Wire G r (r 3) (r 1) ∧ Shared G r 2 3) := by
  rintro ⟨hBT,hBY,hab⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  refine forbid hg hr hv test54 ![vab] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab,trivial⟩
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hBY listNil)
    · exact (listStep haba listNil)
    · exact (listStep habb listNil)

theorem block55 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 0) ∧ Wire G r (r 3) (r 1) ∧ Shared G r 2 0) := by
  rintro ⟨hBT,hBY,hat⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  refine forbid hg hr hv test55 ![vat] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat,trivial⟩
  · apply everyRole
    · exact (listStep hBT (listStep hatt listNil))
    · exact (listStep hBY listNil)
    · exact (listStep hata listNil)
    · exact listNil

theorem block56 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 0) ∧ Wire G r (r 1) (r 2) ∧ Wire G r (r 1) (r 3)) := by
  rintro ⟨hBT,hYA,hYB⟩
  refine forbid hg hr hv test56 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact listNil
    · exact (listStep hYA listNil)
    · exact (listStep hYB listNil)

theorem block57 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 0) ∧ Wire G r (r 1) (r 2) ∧ Shared G r 3 1) := by
  rintro ⟨hBT,hYA,hby⟩
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test57 ![vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oby,trivial⟩
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hbyy listNil)
    · exact (listStep hYA listNil)
    · exact (listStep hbyb listNil)

theorem block58 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 0) ∧ Wire G r (r 1) (r 3) ∧ Shared G r 2 3) := by
  rintro ⟨hBT,hYB,hab⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  refine forbid hg hr hv test58 ![vab] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab,trivial⟩
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact listNil
    · exact (listStep haba listNil)
    · exact (listStep hYB (listStep habb listNil))

theorem block59 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 0) ∧ Wire G r (r 1) (r 3) ∧ Shared G r 2 0) := by
  rintro ⟨hBT,hYB,hat⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  refine forbid hg hr hv test59 ![vat] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat,trivial⟩
  · apply everyRole
    · exact (listStep hBT (listStep hatt listNil))
    · exact listNil
    · exact (listStep hata listNil)
    · exact (listStep hYB listNil)

theorem block60 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 0) ∧ Wire G r (r 1) (r 3) ∧ Shared G r 2 1) := by
  rintro ⟨hBT,hYB,hay⟩
  obtain ⟨vay,oay,haya,hayy⟩ := hay
  refine forbid hg hr hv test60 ![vay] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oay,trivial⟩
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hayy listNil)
    · exact (listStep haya listNil)
    · exact (listStep hYB listNil)

theorem block61 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 0) ∧ Shared G r 2 3 ∧ Shared G r 3 1) := by
  rintro ⟨hBT,hab,hby⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test61 ![vab, vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab, oby,trivial⟩
  · apply everyRole
    · exact (listStep hBT listNil)
    · exact (listStep hbyy listNil)
    · exact (listStep haba listNil)
    · exact (listStep habb (listStep hbyb listNil))

theorem block62 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 0) ∧ Shared G r 2 0 ∧ Shared G r 3 1) := by
  rintro ⟨hBT,hat,hby⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test62 ![vat, vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat, oby,trivial⟩
  · apply everyRole
    · exact (listStep hBT (listStep hatt listNil))
    · exact (listStep hbyy listNil)
    · exact (listStep hata listNil)
    · exact (listStep hbyb listNil)

theorem block63 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 1) ∧ Wire G r (r 0) (r 2) ∧ Wire G r (r 1) (r 2)) := by
  rintro ⟨hBY,hTA,hYA⟩
  refine forbid hg hr hv test63 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact (listStep hBY listNil)
    · exact (listStep hTA (listStep hYA listNil))
    · exact listNil

theorem block64 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 1) ∧ Wire G r (r 0) (r 2) ∧ Shared G r 2 3) := by
  rintro ⟨hBY,hTA,hab⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  refine forbid hg hr hv test64 ![vab] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hBY listNil)
    · exact (listStep hTA (listStep haba listNil))
    · exact (listStep habb listNil)

theorem block65 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 1) ∧ Wire G r (r 0) (r 1) ∧ Wire G r (r 1) (r 2)) := by
  rintro ⟨hBY,hTY,hYA⟩
  refine forbid hg hr hv test65 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact (listStep hTY (listStep hBY listNil))
    · exact (listStep hYA listNil)
    · exact listNil

theorem block66 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 1) ∧ Wire G r (r 1) (r 2) ∧ Shared G r 2 0) := by
  rintro ⟨hBY,hYA,hat⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  refine forbid hg hr hv test66 ![vat] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact (listStep hBY listNil)
    · exact (listStep hYA (listStep hata listNil))
    · exact listNil

theorem block67 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 1) ∧ Wire G r (r 1) (r 2) ∧ Shared G r 3 0) := by
  rintro ⟨hBY,hYA,hbt⟩
  obtain ⟨vbt,obt,hbtb,hbtt⟩ := hbt
  refine forbid hg hr hv test67 ![vbt] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨obt,trivial⟩
  · apply everyRole
    · exact (listStep hbtt listNil)
    · exact (listStep hBY listNil)
    · exact (listStep hYA listNil)
    · exact (listStep hbtb listNil)

theorem block68 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 1) ∧ Shared G r 2 3 ∧ Shared G r 2 0) := by
  rintro ⟨hBY,hab,hat⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  refine forbid hg hr hv test68 ![vab, vat] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab, oat,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact (listStep hBY listNil)
    · exact (listStep haba (listStep hata listNil))
    · exact (listStep habb listNil)

theorem block69 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 3) (r 1) ∧ Shared G r 2 0 ∧ Shared G r 3 0) := by
  rintro ⟨hBY,hat,hbt⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  obtain ⟨vbt,obt,hbtb,hbtt⟩ := hbt
  refine forbid hg hr hv test69 ![vat, vbt] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat, obt,trivial⟩
  · apply everyRole
    · exact (listStep hatt (listStep hbtt listNil))
    · exact (listStep hBY listNil)
    · exact (listStep hata listNil)
    · exact (listStep hbtb listNil)

theorem block70 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 0) (r 2) ∧ Wire G r (r 1) (r 2) ∧ Wire G r (r 1) (r 3)) := by
  rintro ⟨hTA,hYA,hYB⟩
  refine forbid hg hr hv test70 ![] ?_ ?_
  · simp only [Fin.forall_fin_zero]
  · apply everyRole
    · exact listNil
    · exact listNil
    · exact (listStep hTA (listStep hYA listNil))
    · exact (listStep hYB listNil)

theorem block71 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 0) (r 2) ∧ Wire G r (r 1) (r 2) ∧ Shared G r 3 1) := by
  rintro ⟨hTA,hYA,hby⟩
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test71 ![vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oby,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hbyy listNil)
    · exact (listStep hTA (listStep hYA listNil))
    · exact (listStep hbyb listNil)

theorem block72 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 0) (r 2) ∧ Wire G r (r 1) (r 3) ∧ Shared G r 2 3) := by
  rintro ⟨hTA,hYB,hab⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  refine forbid hg hr hv test72 ![vab] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab,trivial⟩
  · apply everyRole
    · exact listNil
    · exact listNil
    · exact (listStep hTA (listStep haba listNil))
    · exact (listStep hYB (listStep habb listNil))

theorem block73 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 0) (r 2) ∧ Wire G r (r 1) (r 3) ∧ Shared G r 2 1) := by
  rintro ⟨hTA,hYB,hay⟩
  obtain ⟨vay,oay,haya,hayy⟩ := hay
  refine forbid hg hr hv test73 ![vay] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oay,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hayy listNil)
    · exact (listStep hTA (listStep haya listNil))
    · exact (listStep hYB listNil)

theorem block74 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 0) (r 2) ∧ Shared G r 2 3 ∧ Shared G r 3 1) := by
  rintro ⟨hTA,hab,hby⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test74 ![vab, vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab, oby,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hbyy listNil)
    · exact (listStep hTA (listStep haba listNil))
    · exact (listStep habb (listStep hbyb listNil))

theorem block75 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 0) (r 1) ∧ Wire G r (r 1) (r 2) ∧ Shared G r 3 1) := by
  rintro ⟨hTY,hYA,hby⟩
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test75 ![vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oby,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hTY (listStep hbyy listNil))
    · exact (listStep hYA listNil)
    · exact (listStep hbyb listNil)

theorem block76 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 1) (r 2) ∧ Wire G r (r 1) (r 3) ∧ Shared G r 2 0) := by
  rintro ⟨hYA,hYB,hat⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  refine forbid hg hr hv test76 ![vat] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact listNil
    · exact (listStep hYA (listStep hata listNil))
    · exact (listStep hYB listNil)

theorem block77 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 1) (r 2) ∧ Shared G r 2 0 ∧ Shared G r 3 1) := by
  rintro ⟨hYA,hat,hby⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test77 ![vat, vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat, oby,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact (listStep hbyy listNil)
    · exact (listStep hYA (listStep hata listNil))
    · exact (listStep hbyb listNil)

theorem block78 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 1) (r 3) ∧ Shared G r 2 3 ∧ Shared G r 2 0) := by
  rintro ⟨hYB,hab,hat⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  refine forbid hg hr hv test78 ![vab, vat] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab, oat,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact listNil
    · exact (listStep haba (listStep hata listNil))
    · exact (listStep hYB (listStep habb listNil))

theorem block79 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 1) (r 3) ∧ Shared G r 2 0 ∧ Shared G r 2 1) := by
  rintro ⟨hYB,hat,hay⟩
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  obtain ⟨vay,oay,haya,hayy⟩ := hay
  refine forbid hg hr hv test79 ![vat, vay] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oat, oay,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact (listStep hayy listNil)
    · exact (listStep hata (listStep haya listNil))
    · exact (listStep hYB listNil)

theorem block80 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Shared G r 2 3 ∧ Shared G r 2 0 ∧ Shared G r 3 1) := by
  rintro ⟨hab,hat,hby⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  obtain ⟨vby,oby,hbyb,hbyy⟩ := hby
  refine forbid hg hr hv test80 ![vab, vat, vby] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab, oat, oby,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact (listStep hbyy listNil)
    · exact (listStep haba (listStep hata listNil))
    · exact (listStep habb (listStep hbyb listNil))

theorem block81 (hg : Acyclic G)
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 3) (r 2) ∧ Wire G r (r 0) (r 2) ∧ Wire G r (r 1) (r 2)) := by
  rintro ⟨hAB,hBA,_,_⟩
  obtain ⟨ρ,hρ⟩ := hg
  exact lt_asymm (wire_lt hρ hAB) (wire_lt hρ hBA)

theorem block82 (hg : Acyclic G)
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 3) (r 2) ∧ Wire G r (r 0) (r 2) ∧ Shared G r 2 1) := by
  rintro ⟨hAB,hBA,_,_⟩
  obtain ⟨ρ,hρ⟩ := hg
  exact lt_asymm (wire_lt hρ hAB) (wire_lt hρ hBA)

theorem block83 (hg : Acyclic G)
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 3) (r 2) ∧ Wire G r (r 0) (r 1) ∧ Wire G r (r 1) (r 2)) := by
  rintro ⟨hAB,hBA,_,_⟩
  obtain ⟨ρ,hρ⟩ := hg
  exact lt_asymm (wire_lt hρ hAB) (wire_lt hρ hBA)

theorem block84 (hg : Acyclic G)
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 3) (r 2) ∧ Wire G r (r 1) (r 2) ∧ Shared G r 2 0) := by
  rintro ⟨hAB,hBA,_,_⟩
  obtain ⟨ρ,hρ⟩ := hg
  exact lt_asymm (wire_lt hρ hAB) (wire_lt hρ hBA)

theorem block85 (hg : Acyclic G)
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 3) (r 2) ∧ Shared G r 2 0 ∧ Shared G r 2 1) := by
  rintro ⟨hAB,hBA,_,_⟩
  obtain ⟨ρ,hρ⟩ := hg
  exact lt_asymm (wire_lt hρ hAB) (wire_lt hρ hBA)

theorem block86 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 0) (r 2) ∧ Wire G r (r 1) (r 2) ∧ Shared G r 2 3) := by
  rintro ⟨hAB,hTA,hYA,hab⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  refine forbid hg hr hv test86 ![vab] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab,trivial⟩
  · apply everyRole
    · exact listNil
    · exact listNil
    · exact (listStep hTA (listStep hYA (listStep haba listNil)))
    · exact (listStep hAB (listStep habb listNil))

theorem block87 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 0) (r 2) ∧ Shared G r 2 3 ∧ Shared G r 2 1) := by
  rintro ⟨hAB,hTA,hab,hay⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  obtain ⟨vay,oay,haya,hayy⟩ := hay
  refine forbid hg hr hv test87 ![vab, vay] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab, oay,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hayy listNil)
    · exact (listStep hTA (listStep haba (listStep haya listNil)))
    · exact (listStep hAB (listStep habb listNil))

theorem block88 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 0) (r 1) ∧ Wire G r (r 1) (r 2) ∧ Shared G r 2 3) := by
  rintro ⟨hAB,hTY,hYA,hab⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  refine forbid hg hr hv test88 ![vab] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab,trivial⟩
  · apply everyRole
    · exact listNil
    · exact (listStep hTY listNil)
    · exact (listStep hYA (listStep haba listNil))
    · exact (listStep hAB (listStep habb listNil))

theorem block89 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Wire G r (r 1) (r 2) ∧ Shared G r 2 3 ∧ Shared G r 2 0) := by
  rintro ⟨hAB,hYA,hab,hat⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  refine forbid hg hr hv test89 ![vab, vat] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab, oat,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact listNil
    · exact (listStep hYA (listStep haba (listStep hata listNil)))
    · exact (listStep hAB (listStep habb listNil))

theorem block90 (hg : Acyclic G)
    (hr : Function.Injective r) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    : ¬ (Wire G r (r 2) (r 3) ∧ Shared G r 2 3 ∧ Shared G r 2 0 ∧ Shared G r 2 1) := by
  rintro ⟨hAB,hab,hat,hay⟩
  obtain ⟨vab,oab,haba,habb⟩ := hab
  obtain ⟨vat,oat,hata,hatt⟩ := hat
  obtain ⟨vay,oay,haya,hayy⟩ := hay
  refine forbid hg hr hv test90 ![vab, vat, vay] ?_ ?_
  · rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_zero]
    exact ⟨oab, oat, oay,trivial⟩
  · apply everyRole
    · exact (listStep hatt listNil)
    · exact (listStep hayy listNil)
    · exact (listStep haba (listStep hata (listStep haya listNil)))
    · exact (listStep hAB (listStep habb listNil))

theorem block91 (hg : Acyclic G)
    : ¬ (Wire G r (r 2) (r 1) ∧ Wire G r (r 3) (r 2) ∧ Wire G r (r 0) (r 1) ∧ Wire G r (r 1) (r 2)) := by
  rintro ⟨hAY,_,_,hYA⟩
  obtain ⟨ρ,hρ⟩ := hg
  exact lt_asymm (wire_lt hρ hYA) (wire_lt hρ hAY)

theorem block92 (hg : Acyclic G)
    : ¬ (Wire G r (r 2) (r 1) ∧ Wire G r (r 0) (r 1) ∧ Wire G r (r 1) (r 2) ∧ Shared G r 2 3) := by
  rintro ⟨hAY,_,hYA,_⟩
  obtain ⟨ρ,hρ⟩ := hg
  exact lt_asymm (wire_lt hρ hYA) (wire_lt hρ hAY)

/- Individual sufficient cuts for the eleven separation atoms of C. -/
theorem arm0_0 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} ∅ := by
  intro nAT nAY nBT nBY nYT nty
  exact cutCert hr ![1,2,0,0] [(2,0), (2,1), (3,0), (3,1), (1,0)] [(0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAT (noCons nAY (noCons nBT (noCons nBY (noCons nYT noNil)))))
    (noCons nty noNil)

theorem arm0_1 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 0 → ¬ Shared G r 3 0 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} ∅ := by
  intro nAT nBT nYT nat nbt nty
  exact cutCert hr ![1,2,2,2] [(2,0), (3,0), (1,0)] [(2,0), (3,0), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAT (noCons nBT (noCons nYT noNil)))
    (noCons nat (noCons nbt (noCons nty noNil)))

theorem arm0_2 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 3 0 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} ∅ := by
  intro nAB nAT nAY nBT nYT nbt nty
  exact cutCert hr ![1,2,0,2] [(2,3), (2,0), (2,1), (3,0), (1,0)] [(3,0), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAT (noCons nAY (noCons nBT (noCons nYT noNil)))))
    (noCons nbt (noCons nty noNil))

theorem arm0_3 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 0 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} ∅ := by
  intro nAT nBA nBT nBY nYT nat nty
  exact cutCert hr ![1,2,2,0] [(2,0), (3,2), (3,0), (3,1), (1,0)] [(2,0), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAT (noCons nBA (noCons nBT (noCons nBY (noCons nYT noNil)))))
    (noCons nat (noCons nty noNil))

theorem arm0_4 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 3 1 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} ∅ := by
  intro nAB nAT nAY nBY nYB nYT nby nty
  exact cutCert hr ![1,2,0,1] [(2,3), (2,0), (2,1), (3,1), (1,3), (1,0)] [(3,1), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAT (noCons nAY (noCons nBY (noCons nYB (noCons nYT noNil))))))
    (noCons nby (noCons nty noNil))

theorem arm0_5 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 1 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} ∅ := by
  intro nAY nBA nBT nBY nYA nYT nay nty
  exact cutCert hr ![1,2,1,0] [(2,1), (3,2), (3,0), (3,1), (1,2), (1,0)] [(2,1), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAY (noCons nBA (noCons nBT (noCons nBY (noCons nYA (noCons nYT noNil))))))
    (noCons nay (noCons nty noNil))

theorem arm0_6 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 1 → ¬ Shared G r 3 1 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} ∅ := by
  intro nAY nBY nYA nYB nYT nay nby nty
  exact cutCert hr ![1,2,1,1] [(2,1), (3,1), (1,2), (1,3), (1,0)] [(2,1), (3,1), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAY (noCons nBY (noCons nYA (noCons nYB (noCons nYT noNil)))))
    (noCons nay (noCons nby (noCons nty noNil)))

theorem arm0_7 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 3 → ¬ Shared G r 2 0 → ¬ Shared G r 3 1 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} ∅ := by
  intro nAB nAT nBA nBY nYB nYT nab nat nby nty
  exact cutCert hr ![1,2,2,1] [(2,3), (2,0), (3,2), (3,1), (1,3), (1,0)] [(2,3), (2,0), (3,1), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAT (noCons nBA (noCons nBY (noCons nYB (noCons nYT noNil))))))
    (noCons nab (noCons nat (noCons nby (noCons nty noNil))))

theorem arm0_8 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 3 → ¬ Shared G r 2 1 → ¬ Shared G r 3 0 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} ∅ := by
  intro nAB nAY nBA nBT nYA nYT nab nay nbt nty
  exact cutCert hr ![1,2,1,2] [(2,3), (2,1), (3,2), (3,0), (1,2), (1,0)] [(2,3), (2,1), (3,0), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAY (noCons nBA (noCons nBT (noCons nYA (noCons nYT noNil))))))
    (noCons nab (noCons nay (noCons nbt (noCons nty noNil))))

theorem arm1_0 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 1) (r 3) → ¬ Shared G r 3 0 → ¬ Shared G r 3 1 → 
      Sep G r 3 1 ∅ ∅ {0} := by
  intro nAB nAT nAY nBT nBY nYB nbt nby
  exact cutCert hr ![2,2,0,1] [(2,3), (2,0), (2,1), (3,0), (3,1), (1,3)] [(3,0), (3,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAT (noCons nAY (noCons nBT (noCons nBY (noCons nYB noNil))))))
    (noCons nbt (noCons nby noNil))

theorem arm1_1 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 3 1 → ¬ Shared G r 0 1 → 
      Sep G r 3 1 ∅ ∅ {0} := by
  intro nAB nAT nAY nBY nYB nYT nby nty
  exact cutCert hr ![1,2,0,1] [(2,3), (2,0), (2,1), (3,1), (1,3), (1,0)] [(3,1), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAT (noCons nAY (noCons nBY (noCons nYB (noCons nYT noNil))))))
    (noCons nby (noCons nty noNil))

theorem arm1_2 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 1) (r 3) → ¬ Shared G r 2 3 → ¬ Shared G r 3 0 → ¬ Shared G r 3 1 → 
      Sep G r 3 1 ∅ ∅ {0} := by
  intro nAB nBA nBT nBY nYB nab nbt nby
  exact cutCert hr ![2,2,2,1] [(2,3), (3,2), (3,0), (3,1), (1,3)] [(2,3), (3,0), (3,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nBA (noCons nBT (noCons nBY (noCons nYB noNil)))))
    (noCons nab (noCons nbt (noCons nby noNil)))

theorem arm1_3 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 1 → ¬ Shared G r 3 1 → ¬ Shared G r 0 1 → 
      Sep G r 3 1 ∅ ∅ {0} := by
  intro nAY nBY nYA nYB nYT nay nby nty
  exact cutCert hr ![1,2,1,1] [(2,1), (3,1), (1,2), (1,3), (1,0)] [(2,1), (3,1), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAY (noCons nBY (noCons nYA (noCons nYB (noCons nYT noNil)))))
    (noCons nay (noCons nby (noCons nty noNil)))

theorem arm1_4 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 3 → ¬ Shared G r 2 0 → ¬ Shared G r 3 1 → ¬ Shared G r 0 1 → 
      Sep G r 3 1 ∅ ∅ {0} := by
  intro nAB nAT nBA nBY nYB nYT nab nat nby nty
  exact cutCert hr ![1,2,2,1] [(2,3), (2,0), (3,2), (3,1), (1,3), (1,0)] [(2,3), (2,0), (3,1), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAT (noCons nBA (noCons nBY (noCons nYB (noCons nYT noNil))))))
    (noCons nab (noCons nat (noCons nby (noCons nty noNil))))

theorem arm2_0 (hr : Function.Injective r)
    : ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 3) (r 1) → ¬ Wire G r (r 0) (r 3) → ¬ Wire G r (r 1) (r 3) → ¬ Shared G r 2 3 → ¬ Shared G r 3 0 → ¬ Shared G r 3 1 → 
      Sep G r 3 0 ∅ ∅ {2} := by
  intro nBA nBT nBY nTB nYB nab nbt nby
  exact cutCert hr ![2,2,2,1] [(3,2), (3,0), (3,1), (0,3), (1,3)] [(2,3), (3,0), (3,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nBA (noCons nBT (noCons nBY (noCons nTB (noCons nYB noNil)))))
    (noCons nab (noCons nbt (noCons nby noNil)))

theorem arm2_1 (hr : Function.Injective r)
    : ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 0) (r 3) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 3 → ¬ Shared G r 3 0 → 
      Sep G r 3 0 ∅ ∅ {2} := by
  intro nBA nBT nTB nYA nYB nYT nab nbt
  exact cutCert hr ![2,0,2,1] [(3,2), (3,0), (0,3), (1,2), (1,3), (1,0)] [(2,3), (3,0)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nBA (noCons nBT (noCons nTB (noCons nYA (noCons nYB (noCons nYT noNil))))))
    (noCons nab (noCons nbt noNil))

theorem arm2_2 (hr : Function.Injective r)
    : ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 0) (r 2) → ¬ Wire G r (r 0) (r 3) → ¬ Wire G r (r 0) (r 1) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 0 → ¬ Shared G r 3 0 → ¬ Shared G r 0 1 → 
      Sep G r 3 0 ∅ ∅ {2} := by
  intro nBT nTA nTB nTY nYT nat nbt nty
  exact cutCert hr ![2,1,1,1] [(3,0), (0,2), (0,3), (0,1), (1,0)] [(2,0), (3,0), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nBT (noCons nTA (noCons nTB (noCons nTY (noCons nYT noNil)))))
    (noCons nat (noCons nbt (noCons nty noNil)))

theorem arm2_3 (hr : Function.Injective r)
    : ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 0) (r 2) → ¬ Wire G r (r 0) (r 3) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 0 → ¬ Shared G r 3 0 → 
      Sep G r 3 0 ∅ ∅ {2} := by
  intro nBT nTA nTB nYA nYB nYT nat nbt
  exact cutCert hr ![2,0,1,1] [(3,0), (0,2), (0,3), (1,2), (1,3), (1,0)] [(2,0), (3,0)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nBT (noCons nTA (noCons nTB (noCons nYA (noCons nYB (noCons nYT noNil))))))
    (noCons nat (noCons nbt noNil))

theorem arm2_4 (hr : Function.Injective r)
    : ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 0) (r 3) → ¬ Wire G r (r 0) (r 1) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 3 → ¬ Shared G r 2 1 → ¬ Shared G r 3 0 → ¬ Shared G r 0 1 → 
      Sep G r 3 0 ∅ ∅ {2} := by
  intro nBA nBT nTB nTY nYA nYT nab nay nbt nty
  exact cutCert hr ![2,1,2,1] [(3,2), (3,0), (0,3), (0,1), (1,2), (1,0)] [(2,3), (2,1), (3,0), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nBA (noCons nBT (noCons nTB (noCons nTY (noCons nYA (noCons nYT noNil))))))
    (noCons nab (noCons nay (noCons nbt (noCons nty noNil))))

theorem arm3_0 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 0 → ¬ Shared G r 3 0 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} {3} := by
  intro nAT nYT nat nbt nty
  exact cutCert hr ![1,2,2,2] [(2,0), (1,0)] [(2,0), (3,0), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAT (noCons nYT noNil))
    (noCons nat (noCons nbt (noCons nty noNil)))

theorem arm3_2 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 3 1 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} {3} := by
  intro nAB nAT nAY nYB nYT nby nty
  exact cutCert hr ![1,2,0,1] [(2,3), (2,0), (2,1), (1,3), (1,0)] [(3,1), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAT (noCons nAY (noCons nYB (noCons nYT noNil)))))
    (noCons nby (noCons nty noNil))

theorem arm3_3 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 1 → ¬ Shared G r 3 1 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} {3} := by
  intro nAY nYA nYB nYT nay nby nty
  exact cutCert hr ![1,2,1,1] [(2,1), (1,2), (1,3), (1,0)] [(2,1), (3,1), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAY (noCons nYA (noCons nYB (noCons nYT noNil))))
    (noCons nay (noCons nby (noCons nty noNil)))

theorem arm3_4 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 3 → ¬ Shared G r 2 0 → ¬ Shared G r 3 1 → ¬ Shared G r 0 1 → 
      Sep G r 0 1 ∅ {0} {3} := by
  intro nAB nAT nYB nYT nab nat nby nty
  exact cutCert hr ![1,2,2,1] [(2,3), (2,0), (1,3), (1,0)] [(2,3), (2,0), (3,1), (0,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAT (noCons nYB (noCons nYT noNil))))
    (noCons nab (noCons nat (noCons nby (noCons nty noNil))))

theorem arm4_0 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 0) (r 3) → ¬ Wire G r (r 1) (r 3) → 
      Sep G r 0 3 {0} ∅ ∅ := by
  intro nAB nTB nYB
  exact cutCert hr ![1,0,0,2] [(2,3), (0,3), (1,3)] []
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nTB (noCons nYB noNil)))
    noNil

theorem arm4_2 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 0) (r 3) → ¬ Wire G r (r 0) (r 1) → 
      Sep G r 0 3 {0} ∅ ∅ := by
  intro nAB nAY nTB nTY
  exact cutCert hr ![1,2,0,2] [(2,3), (2,1), (0,3), (0,1)] []
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAY (noCons nTB (noCons nTY noNil))))
    noNil

theorem arm4_3 (hr : Function.Injective r)
    : ¬ Wire G r (r 0) (r 2) → ¬ Wire G r (r 0) (r 3) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 3) → 
      Sep G r 0 3 {0} ∅ ∅ := by
  intro nTA nTB nYA nYB
  exact cutCert hr ![1,0,2,2] [(0,2), (0,3), (1,2), (1,3)] []
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nTA (noCons nTB (noCons nYA (noCons nYB noNil))))
    noNil

theorem arm5_0 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 0) (r 2) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 0 → 
      Sep G r 2 0 ∅ ∅ ∅ := by
  intro nAT nBA nBT nTA nYA nYT nat
  exact cutCert hr ![2,0,1,0] [(2,0), (3,2), (3,0), (0,2), (1,2), (1,0)] [(2,0)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAT (noCons nBA (noCons nBT (noCons nTA (noCons nYA (noCons nYT noNil))))))
    (noCons nat noNil)

theorem arm6_0 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 2) (r 1) → ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 1) (r 2) → ¬ Shared G r 2 3 → ¬ Shared G r 2 0 → ¬ Shared G r 2 1 → 
      Sep G r 2 3 ∅ ∅ {0} := by
  intro nAB nAT nAY nBA nYA nab nat nay
  exact cutCert hr ![2,2,1,2] [(2,3), (2,0), (2,1), (3,2), (1,2)] [(2,3), (2,0), (2,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAT (noCons nAY (noCons nBA (noCons nYA noNil)))))
    (noCons nab (noCons nat (noCons nay noNil)))

theorem arm6_1 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 3) → ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 3) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 3 → ¬ Shared G r 2 0 → 
      Sep G r 2 3 ∅ ∅ {0} := by
  intro nAB nAT nBA nYA nYB nYT nab nat
  exact cutCert hr ![2,0,1,2] [(2,3), (2,0), (3,2), (1,2), (1,3), (1,0)] [(2,3), (2,0)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAB (noCons nAT (noCons nBA (noCons nYA (noCons nYB (noCons nYT noNil))))))
    (noCons nab (noCons nat noNil))

theorem arm7_0 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 1) (r 2) → ¬ Wire G r (r 1) (r 0) → ¬ Shared G r 2 0 → 
      Sep G r 0 2 ∅ {0} ∅ := by
  intro nAT nBA nBT nYA nYT nat
  exact cutCert hr ![1,0,2,0] [(2,0), (3,2), (3,0), (1,2), (1,0)] [(2,0)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAT (noCons nBA (noCons nBT (noCons nYA (noCons nYT noNil)))))
    (noCons nat noNil)

theorem arm8_0 (hr : Function.Injective r)
    : ¬ Wire G r (r 3) (r 2) → ¬ Wire G r (r 1) (r 2) → ¬ Shared G r 2 3 → ¬ Shared G r 2 0 → ¬ Shared G r 2 1 → 
      Sep G r 2 3 ∅ {2} {0} := by
  intro nBA nYA nab nat nay
  exact cutCert hr ![2,2,1,2] [(3,2), (1,2)] [(2,3), (2,0), (2,1)]
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nBA (noCons nYA noNil))
    (noCons nab (noCons nat (noCons nay noNil)))

theorem arm9_1 (hr : Function.Injective r)
    : ¬ Wire G r (r 0) (r 3) → ¬ Wire G r (r 1) (r 3) → 
      Sep G r 3 0 {0,2} ∅ ∅ := by
  intro nTB nYB
  exact cutCert hr ![2,0,1,1] [(0,3), (1,3)] []
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nTB (noCons nYB noNil))
    noNil

theorem arm10_1 (hr : Function.Injective r)
    : ¬ Wire G r (r 2) (r 0) → ¬ Wire G r (r 3) (r 0) → ¬ Wire G r (r 1) (r 0) → 
      Sep G r 0 2 {2} ∅ ∅ := by
  intro nAT nBT nYT
  exact cutCert hr ![1,0,2,0] [(2,0), (3,0), (1,0)] []
    (by refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel)
    (noCons nAT (noCons nBT (noCons nYT noNil)))
    noNil

/- Propositional assembly. In the names below, uppercase pairs mean
   directed paths and lowercase pairs mean shared sources. The q's
   follow the order of the distinct separation atoms in C.
   Each split uses just one path or shared-source proposition. -/
theorem logic
    (eTY eTA eTB eYT eYA eYB eAT eAY eAB eBT eBY eBA ety eat ebt eay eby eab q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 : Prop)
    (b0 : ¬ (eYT))
    (b1 : ¬ (ety))
    (b2 : ¬ (eAT ∧ eAY))
    (b3 : ¬ (eAT ∧ eYA))
    (b4 : ¬ (eAT ∧ eay))
    (b5 : ¬ (eAY ∧ eat))
    (b6 : ¬ (eBY ∧ eTB))
    (b7 : ¬ (eTB ∧ eYB))
    (b8 : ¬ (eTB ∧ eby))
    (b9 : ¬ (eTY ∧ eYB))
    (b10 : ¬ (eYB ∧ ebt))
    (b11 : ¬ (ebt ∧ eby))
    (b12 : ¬ (eAB ∧ eAT ∧ eBY))
    (b13 : ¬ (eAB ∧ eAY ∧ eBT))
    (b14 : ¬ (eAB ∧ eAY ∧ eTB))
    (b15 : ¬ (eAB ∧ eAY ∧ ebt))
    (b16 : ¬ (eAB ∧ eBT ∧ eBY))
    (b17 : ¬ (eAB ∧ eBT ∧ eYA))
    (b18 : ¬ (eAB ∧ eBT ∧ eYB))
    (b19 : ¬ (eAB ∧ eBT ∧ eay))
    (b20 : ¬ (eAB ∧ eBT ∧ eby))
    (b21 : ¬ (eAB ∧ eBY ∧ eat))
    (b22 : ¬ (eAB ∧ eTB ∧ eYA))
    (b23 : ¬ (eAB ∧ eTB ∧ eay))
    (b24 : ¬ (eAB ∧ eYA ∧ ebt))
    (b25 : ¬ (eAB ∧ eay ∧ ebt))
    (b26 : ¬ (eAT ∧ eBA ∧ eBY))
    (b27 : ¬ (eAT ∧ eBA ∧ eYB))
    (b28 : ¬ (eAT ∧ eBA ∧ eby))
    (b29 : ¬ (eAT ∧ eBT ∧ eBY))
    (b30 : ¬ (eAT ∧ eBT ∧ eYB))
    (b31 : ¬ (eAT ∧ eBT ∧ eby))
    (b32 : ¬ (eAT ∧ eBY ∧ eab))
    (b33 : ¬ (eAT ∧ eBY ∧ ebt))
    (b34 : ¬ (eAY ∧ eBA ∧ eBT))
    (b35 : ¬ (eAY ∧ eBA ∧ eTA))
    (b36 : ¬ (eAY ∧ eBA ∧ eTB))
    (b37 : ¬ (eAY ∧ eBA ∧ ebt))
    (b38 : ¬ (eAY ∧ eBT ∧ eYB))
    (b39 : ¬ (eAY ∧ eBT ∧ eab))
    (b40 : ¬ (eAY ∧ eTA ∧ eab))
    (b41 : ¬ (eAY ∧ eTB ∧ eab))
    (b42 : ¬ (eAY ∧ eab ∧ ebt))
    (b43 : ¬ (eBA ∧ eBT ∧ eBY))
    (b44 : ¬ (eBA ∧ eBT ∧ eYB))
    (b45 : ¬ (eBA ∧ eBT ∧ eby))
    (b46 : ¬ (eBA ∧ eBY ∧ eTA))
    (b47 : ¬ (eBA ∧ eBY ∧ eat))
    (b48 : ¬ (eBA ∧ eBY ∧ ebt))
    (b49 : ¬ (eBA ∧ eTA ∧ eYB))
    (b50 : ¬ (eBA ∧ eTA ∧ eby))
    (b51 : ¬ (eBA ∧ eYB ∧ eat))
    (b52 : ¬ (eBA ∧ eat ∧ eby))
    (b53 : ¬ (eBT ∧ eBY ∧ eYA))
    (b54 : ¬ (eBT ∧ eBY ∧ eab))
    (b55 : ¬ (eBT ∧ eBY ∧ eat))
    (b56 : ¬ (eBT ∧ eYA ∧ eYB))
    (b57 : ¬ (eBT ∧ eYA ∧ eby))
    (b58 : ¬ (eBT ∧ eYB ∧ eab))
    (b59 : ¬ (eBT ∧ eYB ∧ eat))
    (b60 : ¬ (eBT ∧ eYB ∧ eay))
    (b61 : ¬ (eBT ∧ eab ∧ eby))
    (b62 : ¬ (eBT ∧ eat ∧ eby))
    (b63 : ¬ (eBY ∧ eTA ∧ eYA))
    (b64 : ¬ (eBY ∧ eTA ∧ eab))
    (b65 : ¬ (eBY ∧ eTY ∧ eYA))
    (b66 : ¬ (eBY ∧ eYA ∧ eat))
    (b67 : ¬ (eBY ∧ eYA ∧ ebt))
    (b68 : ¬ (eBY ∧ eab ∧ eat))
    (b69 : ¬ (eBY ∧ eat ∧ ebt))
    (b70 : ¬ (eTA ∧ eYA ∧ eYB))
    (b71 : ¬ (eTA ∧ eYA ∧ eby))
    (b72 : ¬ (eTA ∧ eYB ∧ eab))
    (b73 : ¬ (eTA ∧ eYB ∧ eay))
    (b74 : ¬ (eTA ∧ eab ∧ eby))
    (b75 : ¬ (eTY ∧ eYA ∧ eby))
    (b76 : ¬ (eYA ∧ eYB ∧ eat))
    (b77 : ¬ (eYA ∧ eat ∧ eby))
    (b78 : ¬ (eYB ∧ eab ∧ eat))
    (b79 : ¬ (eYB ∧ eat ∧ eay))
    (b80 : ¬ (eab ∧ eat ∧ eby))
    (b81 : ¬ (eAB ∧ eBA ∧ eTA ∧ eYA))
    (b82 : ¬ (eAB ∧ eBA ∧ eTA ∧ eay))
    (b83 : ¬ (eAB ∧ eBA ∧ eTY ∧ eYA))
    (b84 : ¬ (eAB ∧ eBA ∧ eYA ∧ eat))
    (b85 : ¬ (eAB ∧ eBA ∧ eat ∧ eay))
    (b86 : ¬ (eAB ∧ eTA ∧ eYA ∧ eab))
    (b87 : ¬ (eAB ∧ eTA ∧ eab ∧ eay))
    (b88 : ¬ (eAB ∧ eTY ∧ eYA ∧ eab))
    (b89 : ¬ (eAB ∧ eYA ∧ eab ∧ eat))
    (b90 : ¬ (eAB ∧ eab ∧ eat ∧ eay))
    (b91 : ¬ (eAY ∧ eBA ∧ eTY ∧ eYA))
    (b92 : ¬ (eAY ∧ eTY ∧ eYA ∧ eab))
    (l0_0 : ¬ eAT → ¬ eAY → ¬ eBT → ¬ eBY → ¬ eYT → ¬ ety → q0)
    (l0_1 : ¬ eAT → ¬ eBT → ¬ eYT → ¬ eat → ¬ ebt → ¬ ety → q0)
    (l0_2 : ¬ eAB → ¬ eAT → ¬ eAY → ¬ eBT → ¬ eYT → ¬ ebt → ¬ ety → q0)
    (l0_3 : ¬ eAT → ¬ eBA → ¬ eBT → ¬ eBY → ¬ eYT → ¬ eat → ¬ ety → q0)
    (l0_4 : ¬ eAB → ¬ eAT → ¬ eAY → ¬ eBY → ¬ eYB → ¬ eYT → ¬ eby → ¬ ety → q0)
    (l0_5 : ¬ eAY → ¬ eBA → ¬ eBT → ¬ eBY → ¬ eYA → ¬ eYT → ¬ eay → ¬ ety → q0)
    (l0_6 : ¬ eAY → ¬ eBY → ¬ eYA → ¬ eYB → ¬ eYT → ¬ eay → ¬ eby → ¬ ety → q0)
    (l0_7 : ¬ eAB → ¬ eAT → ¬ eBA → ¬ eBY → ¬ eYB → ¬ eYT → ¬ eab → ¬ eat → ¬ eby → ¬ ety → q0)
    (l0_8 : ¬ eAB → ¬ eAY → ¬ eBA → ¬ eBT → ¬ eYA → ¬ eYT → ¬ eab → ¬ eay → ¬ ebt → ¬ ety → q0)
    (l1_0 : ¬ eAB → ¬ eAT → ¬ eAY → ¬ eBT → ¬ eBY → ¬ eYB → ¬ ebt → ¬ eby → q1)
    (l1_1 : ¬ eAB → ¬ eAT → ¬ eAY → ¬ eBY → ¬ eYB → ¬ eYT → ¬ eby → ¬ ety → q1)
    (l1_2 : ¬ eAB → ¬ eBA → ¬ eBT → ¬ eBY → ¬ eYB → ¬ eab → ¬ ebt → ¬ eby → q1)
    (l1_3 : ¬ eAY → ¬ eBY → ¬ eYA → ¬ eYB → ¬ eYT → ¬ eay → ¬ eby → ¬ ety → q1)
    (l1_4 : ¬ eAB → ¬ eAT → ¬ eBA → ¬ eBY → ¬ eYB → ¬ eYT → ¬ eab → ¬ eat → ¬ eby → ¬ ety → q1)
    (l2_0 : ¬ eBA → ¬ eBT → ¬ eBY → ¬ eTB → ¬ eYB → ¬ eab → ¬ ebt → ¬ eby → q2)
    (l2_1 : ¬ eBA → ¬ eBT → ¬ eTB → ¬ eYA → ¬ eYB → ¬ eYT → ¬ eab → ¬ ebt → q2)
    (l2_2 : ¬ eBT → ¬ eTA → ¬ eTB → ¬ eTY → ¬ eYT → ¬ eat → ¬ ebt → ¬ ety → q2)
    (l2_3 : ¬ eBT → ¬ eTA → ¬ eTB → ¬ eYA → ¬ eYB → ¬ eYT → ¬ eat → ¬ ebt → q2)
    (l2_4 : ¬ eBA → ¬ eBT → ¬ eTB → ¬ eTY → ¬ eYA → ¬ eYT → ¬ eab → ¬ eay → ¬ ebt → ¬ ety → q2)
    (l3_0 : ¬ eAT → ¬ eYT → ¬ eat → ¬ ebt → ¬ ety → q3)
    (l3_2 : ¬ eAB → ¬ eAT → ¬ eAY → ¬ eYB → ¬ eYT → ¬ eby → ¬ ety → q3)
    (l3_3 : ¬ eAY → ¬ eYA → ¬ eYB → ¬ eYT → ¬ eay → ¬ eby → ¬ ety → q3)
    (l3_4 : ¬ eAB → ¬ eAT → ¬ eYB → ¬ eYT → ¬ eab → ¬ eat → ¬ eby → ¬ ety → q3)
    (l4_0 : ¬ eAB → ¬ eTB → ¬ eYB → q4)
    (l4_2 : ¬ eAB → ¬ eAY → ¬ eTB → ¬ eTY → q4)
    (l4_3 : ¬ eTA → ¬ eTB → ¬ eYA → ¬ eYB → q4)
    (l5_0 : ¬ eAT → ¬ eBA → ¬ eBT → ¬ eTA → ¬ eYA → ¬ eYT → ¬ eat → q5)
    (l6_0 : ¬ eAB → ¬ eAT → ¬ eAY → ¬ eBA → ¬ eYA → ¬ eab → ¬ eat → ¬ eay → q6)
    (l6_1 : ¬ eAB → ¬ eAT → ¬ eBA → ¬ eYA → ¬ eYB → ¬ eYT → ¬ eab → ¬ eat → q6)
    (l7_0 : ¬ eAT → ¬ eBA → ¬ eBT → ¬ eYA → ¬ eYT → ¬ eat → q7)
    (l8_0 : ¬ eBA → ¬ eYA → ¬ eab → ¬ eat → ¬ eay → q8)
    (l9_1 : ¬ eTB → ¬ eYB → q9)
    (l10_1 : ¬ eAT → ¬ eBT → ¬ eYT → q10)
    : q0 ∧ (q1 ∨ q2) ∨ (q3 ∧ q4 ∧ (q5 ∨ q6)) ∨ (q3 ∧ q7 ∧ q8 ∧ q9 ∧ q10) := by
  have nYT : ¬ eYT := b0
  have nty : ¬ ety := b1
  rcases Classical.em eBT with hBT|nBT
  · rcases Classical.em eYB with hYB|nYB
    · have nTB : ¬ eTB := fun t => b7 ⟨t, hYB⟩
      have nTY : ¬ eTY := fun t => b9 ⟨t, hYB⟩
      have nbt : ¬ ebt := fun t => b10 ⟨hYB, t⟩
      have nAB : ¬ eAB := fun t => b18 ⟨t, hBT, hYB⟩
      have nAT : ¬ eAT := fun t => b30 ⟨t, hBT, hYB⟩
      have nAY : ¬ eAY := fun t => b38 ⟨t, hBT, hYB⟩
      have nBA : ¬ eBA := fun t => b44 ⟨t, hBT, hYB⟩
      have nYA : ¬ eYA := fun t => b56 ⟨hBT, t, hYB⟩
      have nab : ¬ eab := fun t => b58 ⟨hBT, hYB, t⟩
      have nat : ¬ eat := fun t => b59 ⟨hBT, hYB, t⟩
      have nay : ¬ eay := fun t => b60 ⟨hBT, hYB, t⟩
      exact .inr (.inl ⟨l3_0 nAT nYT nat nbt nty, l4_2 nAB nAY nTB nTY, .inr (l6_0 nAB nAT nAY nBA nYA nab nat nay)⟩)
    · rcases Classical.em eAB with hAB|nAB
      · have nAY : ¬ eAY := fun t => b13 ⟨hAB, t, hBT⟩
        have nBY : ¬ eBY := fun t => b16 ⟨hAB, hBT, t⟩
        have nYA : ¬ eYA := fun t => b17 ⟨hAB, hBT, t⟩
        have nay : ¬ eay := fun t => b19 ⟨hAB, hBT, t⟩
        have nby : ¬ eby := fun t => b20 ⟨hAB, hBT, t⟩
        exact .inl ⟨l0_6 nAY nBY nYA nYB nYT nay nby nty, .inl (l1_3 nAY nBY nYA nYB nYT nay nby nty)⟩
      · rcases Classical.em eAT with hAT|nAT
        · have nAY : ¬ eAY := fun t => b2 ⟨hAT, t⟩
          have nYA : ¬ eYA := fun t => b3 ⟨hAT, t⟩
          have nay : ¬ eay := fun t => b4 ⟨hAT, t⟩
          have nBY : ¬ eBY := fun t => b29 ⟨hAT, hBT, t⟩
          have nby : ¬ eby := fun t => b31 ⟨hAT, hBT, t⟩
          exact .inl ⟨l0_6 nAY nBY nYA nYB nYT nay nby nty, .inl (l1_3 nAY nBY nYA nYB nYT nay nby nty)⟩
        · rcases Classical.em eTB with hTB|nTB
          · have nBY : ¬ eBY := fun t => b6 ⟨t, hTB⟩
            have nby : ¬ eby := fun t => b8 ⟨hTB, t⟩
            rcases Classical.em eAY with hAY|nAY
            · have nat : ¬ eat := fun t => b5 ⟨hAY, t⟩
              have nBA : ¬ eBA := fun t => b34 ⟨hAY, t, hBT⟩
              have nab : ¬ eab := fun t => b39 ⟨hAY, hBT, t⟩
              exact .inl ⟨l0_7 nAB nAT nBA nBY nYB nYT nab nat nby nty, .inl (l1_4 nAB nAT nBA nBY nYB nYT nab nat nby nty)⟩
            · exact .inl ⟨l0_4 nAB nAT nAY nBY nYB nYT nby nty, .inl (l1_1 nAB nAT nAY nBY nYB nYT nby nty)⟩
          · rcases Classical.em eby with hby|nby
            · have nbt : ¬ ebt := fun t => b11 ⟨t, hby⟩
              have nBA : ¬ eBA := fun t => b45 ⟨t, hBT, hby⟩
              have nYA : ¬ eYA := fun t => b57 ⟨hBT, t, hby⟩
              have nab : ¬ eab := fun t => b61 ⟨hBT, t, hby⟩
              have nat : ¬ eat := fun t => b62 ⟨hBT, t, hby⟩
              exact .inr (.inl ⟨l3_0 nAT nYT nat nbt nty, l4_0 nAB nTB nYB, .inr (l6_1 nAB nAT nBA nYA nYB nYT nab nat)⟩)
            · rcases Classical.em eAY with hAY|nAY
              · have nat : ¬ eat := fun t => b5 ⟨hAY, t⟩
                have nBA : ¬ eBA := fun t => b34 ⟨hAY, t, hBT⟩
                have nab : ¬ eab := fun t => b39 ⟨hAY, hBT, t⟩
                rcases Classical.em eBY with hBY|nBY
                · have nYA : ¬ eYA := fun t => b53 ⟨hBT, hBY, t⟩
                  exact .inr (.inl ⟨l3_4 nAB nAT nYB nYT nab nat nby nty, l4_0 nAB nTB nYB, .inr (l6_1 nAB nAT nBA nYA nYB nYT nab nat)⟩)
                · exact .inl ⟨l0_7 nAB nAT nBA nBY nYB nYT nab nat nby nty, .inl (l1_4 nAB nAT nBA nBY nYB nYT nab nat nby nty)⟩
              · rcases Classical.em eBY with hBY|nBY
                · have nBA : ¬ eBA := fun t => b43 ⟨t, hBT, hBY⟩
                  have nYA : ¬ eYA := fun t => b53 ⟨hBT, hBY, t⟩
                  have nab : ¬ eab := fun t => b54 ⟨hBT, hBY, t⟩
                  have nat : ¬ eat := fun t => b55 ⟨hBT, hBY, t⟩
                  exact .inr (.inl ⟨l3_2 nAB nAT nAY nYB nYT nby nty, l4_0 nAB nTB nYB, .inr (l6_1 nAB nAT nBA nYA nYB nYT nab nat)⟩)
                · exact .inl ⟨l0_4 nAB nAT nAY nBY nYB nYT nby nty, .inl (l1_1 nAB nAT nAY nBY nYB nYT nby nty)⟩
  · rcases Classical.em eAT with hAT|nAT
    · have nAY : ¬ eAY := fun t => b2 ⟨hAT, t⟩
      have nYA : ¬ eYA := fun t => b3 ⟨hAT, t⟩
      have nay : ¬ eay := fun t => b4 ⟨hAT, t⟩
      rcases Classical.em eYB with hYB|nYB
      · have nTB : ¬ eTB := fun t => b7 ⟨t, hYB⟩
        have nTY : ¬ eTY := fun t => b9 ⟨t, hYB⟩
        have nbt : ¬ ebt := fun t => b10 ⟨hYB, t⟩
        have nBA : ¬ eBA := fun t => b27 ⟨hAT, t, hYB⟩
        rcases Classical.em eab with hab|nab
        · have nBY : ¬ eBY := fun t => b32 ⟨hAT, t, hab⟩
          have nTA : ¬ eTA := fun t => b72 ⟨t, hYB, hab⟩
          have nat : ¬ eat := fun t => b78 ⟨hYB, hab, t⟩
          exact .inl ⟨l0_5 nAY nBA nBT nBY nYA nYT nay nty, .inr (l2_2 nBT nTA nTB nTY nYT nat nbt nty)⟩
        · rcases Classical.em eAB with hAB|nAB
          · have nBY : ¬ eBY := fun t => b12 ⟨hAB, hAT, t⟩
            exact .inl ⟨l0_5 nAY nBA nBT nBY nYA nYT nay nty, .inr (l2_4 nBA nBT nTB nTY nYA nYT nab nay nbt nty)⟩
          · exact .inl ⟨l0_8 nAB nAY nBA nBT nYA nYT nab nay nbt nty, .inr (l2_4 nBA nBT nTB nTY nYA nYT nab nay nbt nty)⟩
      · rcases Classical.em eBY with hBY|nBY
        · have nTB : ¬ eTB := fun t => b6 ⟨hBY, t⟩
          have nAB : ¬ eAB := fun t => b12 ⟨t, hAT, hBY⟩
          have nBA : ¬ eBA := fun t => b26 ⟨hAT, t, hBY⟩
          have nab : ¬ eab := fun t => b32 ⟨hAT, hBY, t⟩
          have nbt : ¬ ebt := fun t => b33 ⟨hAT, hBY, t⟩
          exact .inl ⟨l0_8 nAB nAY nBA nBT nYA nYT nab nay nbt nty, .inr (l2_1 nBA nBT nTB nYA nYB nYT nab nbt)⟩
        · rcases Classical.em eby with hby|nby
          · have nTB : ¬ eTB := fun t => b8 ⟨t, hby⟩
            have nbt : ¬ ebt := fun t => b11 ⟨t, hby⟩
            have nBA : ¬ eBA := fun t => b28 ⟨hAT, t, hby⟩
            rcases Classical.em eab with hab|nab
            · have nTA : ¬ eTA := fun t => b74 ⟨t, hab, hby⟩
              have nat : ¬ eat := fun t => b80 ⟨hab, t, hby⟩
              exact .inl ⟨l0_5 nAY nBA nBT nBY nYA nYT nay nty, .inr (l2_3 nBT nTA nTB nYA nYB nYT nat nbt)⟩
            · exact .inl ⟨l0_5 nAY nBA nBT nBY nYA nYT nay nty, .inr (l2_1 nBA nBT nTB nYA nYB nYT nab nbt)⟩
          · exact .inl ⟨l0_6 nAY nBY nYA nYB nYT nay nby nty, .inl (l1_3 nAY nBY nYA nYB nYT nay nby nty)⟩
    · rcases Classical.em eat with hat|nat
      · have nAY : ¬ eAY := fun t => b5 ⟨t, hat⟩
        rcases Classical.em eBY with hBY|nBY
        · have nTB : ¬ eTB := fun t => b6 ⟨hBY, t⟩
          have nAB : ¬ eAB := fun t => b21 ⟨t, hBY, hat⟩
          have nBA : ¬ eBA := fun t => b47 ⟨t, hBY, hat⟩
          have nYA : ¬ eYA := fun t => b66 ⟨hBY, t, hat⟩
          have nab : ¬ eab := fun t => b68 ⟨hBY, t, hat⟩
          have nbt : ¬ ebt := fun t => b69 ⟨hBY, hat, t⟩
          rcases Classical.em eYB with hYB|nYB
          · have nTY : ¬ eTY := fun t => b9 ⟨t, hYB⟩
            have nay : ¬ eay := fun t => b79 ⟨hYB, hat, t⟩
            exact .inl ⟨l0_2 nAB nAT nAY nBT nYT nbt nty, .inr (l2_4 nBA nBT nTB nTY nYA nYT nab nay nbt nty)⟩
          · exact .inl ⟨l0_2 nAB nAT nAY nBT nYT nbt nty, .inr (l2_1 nBA nBT nTB nYA nYB nYT nab nbt)⟩
        · rcases Classical.em eYB with hYB|nYB
          · have nTB : ¬ eTB := fun t => b7 ⟨t, hYB⟩
            have nTY : ¬ eTY := fun t => b9 ⟨t, hYB⟩
            have nbt : ¬ ebt := fun t => b10 ⟨hYB, t⟩
            have nBA : ¬ eBA := fun t => b51 ⟨t, hYB, hat⟩
            have nYA : ¬ eYA := fun t => b76 ⟨t, hYB, hat⟩
            have nab : ¬ eab := fun t => b78 ⟨hYB, t, hat⟩
            have nay : ¬ eay := fun t => b79 ⟨hYB, hat, t⟩
            exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inr (l2_4 nBA nBT nTB nTY nYA nYT nab nay nbt nty)⟩
          · rcases Classical.em eby with hby|nby
            · have nTB : ¬ eTB := fun t => b8 ⟨t, hby⟩
              have nbt : ¬ ebt := fun t => b11 ⟨t, hby⟩
              have nBA : ¬ eBA := fun t => b52 ⟨t, hat, hby⟩
              have nYA : ¬ eYA := fun t => b77 ⟨t, hat, hby⟩
              have nab : ¬ eab := fun t => b80 ⟨t, hat, hby⟩
              exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inr (l2_1 nBA nBT nTB nYA nYB nYT nab nbt)⟩
            · rcases Classical.em eAB with hAB|nAB
              · rcases Classical.em eYA with hYA|nYA
                · have nTB : ¬ eTB := fun t => b22 ⟨hAB, t, hYA⟩
                  have nbt : ¬ ebt := fun t => b24 ⟨hAB, hYA, t⟩
                  have nBA : ¬ eBA := fun t => b84 ⟨hAB, t, hYA, hat⟩
                  have nab : ¬ eab := fun t => b89 ⟨hAB, hYA, t, hat⟩
                  exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inr (l2_0 nBA nBT nBY nTB nYB nab nbt nby)⟩
                · rcases Classical.em eay with hay|nay
                  · have nTB : ¬ eTB := fun t => b23 ⟨hAB, t, hay⟩
                    have nbt : ¬ ebt := fun t => b25 ⟨hAB, hay, t⟩
                    have nBA : ¬ eBA := fun t => b85 ⟨hAB, t, hat, hay⟩
                    have nab : ¬ eab := fun t => b90 ⟨hAB, t, hat, hay⟩
                    exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inr (l2_0 nBA nBT nBY nTB nYB nab nbt nby)⟩
                  · exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_3 nAY nBY nYA nYB nYT nay nby nty)⟩
              · exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_1 nAB nAT nAY nBY nYB nYT nby nty)⟩
      · rcases Classical.em ebt with hbt|nbt
        · have nYB : ¬ eYB := fun t => b10 ⟨t, hbt⟩
          have nby : ¬ eby := fun t => b11 ⟨hbt, t⟩
          rcases Classical.em eAB with hAB|nAB
          · have nAY : ¬ eAY := fun t => b15 ⟨hAB, t, hbt⟩
            have nYA : ¬ eYA := fun t => b24 ⟨hAB, t, hbt⟩
            have nay : ¬ eay := fun t => b25 ⟨hAB, t, hbt⟩
            rcases Classical.em eBY with hBY|nBY
            · have nTB : ¬ eTB := fun t => b6 ⟨hBY, t⟩
              have nBA : ¬ eBA := fun t => b48 ⟨t, hBY, hbt⟩
              rcases Classical.em eTA with hTA|nTA
              · have nab : ¬ eab := fun t => b64 ⟨hBY, hTA, t⟩
                exact .inr (.inr ⟨l3_3 nAY nYA nYB nYT nay nby nty, l7_0 nAT nBA nBT nYA nYT nat, l8_0 nBA nYA nab nat nay, l9_1 nTB nYB, l10_1 nAT nBT nYT⟩)
              · exact .inr (.inl ⟨l3_3 nAY nYA nYB nYT nay nby nty, l4_3 nTA nTB nYA nYB, .inl (l5_0 nAT nBA nBT nTA nYA nYT nat)⟩)
            · exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_3 nAY nBY nYA nYB nYT nay nby nty)⟩
          · rcases Classical.em eAY with hAY|nAY
            · have nBA : ¬ eBA := fun t => b37 ⟨hAY, t, hbt⟩
              have nab : ¬ eab := fun t => b42 ⟨hAY, t, hbt⟩
              rcases Classical.em eBY with hBY|nBY
              · have nTB : ¬ eTB := fun t => b6 ⟨hBY, t⟩
                have nYA : ¬ eYA := fun t => b67 ⟨hBY, t, hbt⟩
                exact .inr (.inl ⟨l3_4 nAB nAT nYB nYT nab nat nby nty, l4_0 nAB nTB nYB, .inr (l6_1 nAB nAT nBA nYA nYB nYT nab nat)⟩)
              · exact .inl ⟨l0_3 nAT nBA nBT nBY nYT nat nty, .inl (l1_4 nAB nAT nBA nBY nYB nYT nab nat nby nty)⟩
            · rcases Classical.em eBY with hBY|nBY
              · have nTB : ¬ eTB := fun t => b6 ⟨hBY, t⟩
                have nBA : ¬ eBA := fun t => b48 ⟨t, hBY, hbt⟩
                have nYA : ¬ eYA := fun t => b67 ⟨hBY, t, hbt⟩
                rcases Classical.em eab with hab|nab
                · have nTA : ¬ eTA := fun t => b64 ⟨hBY, t, hab⟩
                  exact .inr (.inl ⟨l3_2 nAB nAT nAY nYB nYT nby nty, l4_0 nAB nTB nYB, .inl (l5_0 nAT nBA nBT nTA nYA nYT nat)⟩)
                · exact .inr (.inl ⟨l3_2 nAB nAT nAY nYB nYT nby nty, l4_0 nAB nTB nYB, .inr (l6_1 nAB nAT nBA nYA nYB nYT nab nat)⟩)
              · exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_1 nAB nAT nAY nBY nYB nYT nby nty)⟩
        · rcases Classical.em eTB with hTB|nTB
          · have nBY : ¬ eBY := fun t => b6 ⟨t, hTB⟩
            have nYB : ¬ eYB := fun t => b7 ⟨hTB, t⟩
            have nby : ¬ eby := fun t => b8 ⟨hTB, t⟩
            rcases Classical.em eBA with hBA|nBA
            · have nAY : ¬ eAY := fun t => b36 ⟨t, hBA, hTB⟩
              rcases Classical.em eAB with hAB|nAB
              · have nYA : ¬ eYA := fun t => b22 ⟨hAB, hTB, t⟩
                have nay : ¬ eay := fun t => b23 ⟨hAB, hTB, t⟩
                exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_3 nAY nBY nYA nYB nYT nay nby nty)⟩
              · exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_0 nAB nAT nAY nBT nBY nYB nbt nby)⟩
            · rcases Classical.em eab with hab|nab
              · have nAY : ¬ eAY := fun t => b41 ⟨t, hTB, hab⟩
                rcases Classical.em eAB with hAB|nAB
                · have nYA : ¬ eYA := fun t => b22 ⟨hAB, hTB, t⟩
                  have nay : ¬ eay := fun t => b23 ⟨hAB, hTB, t⟩
                  exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_3 nAY nBY nYA nYB nYT nay nby nty)⟩
                · exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_0 nAB nAT nAY nBT nBY nYB nbt nby)⟩
              · rcases Classical.em eAB with hAB|nAB
                · have nAY : ¬ eAY := fun t => b14 ⟨hAB, t, hTB⟩
                  have nYA : ¬ eYA := fun t => b22 ⟨hAB, hTB, t⟩
                  have nay : ¬ eay := fun t => b23 ⟨hAB, hTB, t⟩
                  exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_3 nAY nBY nYA nYB nYT nay nby nty)⟩
                · exact .inl ⟨l0_1 nAT nBT nYT nat nbt nty, .inl (l1_2 nAB nBA nBT nBY nYB nab nbt nby)⟩
          · rcases Classical.em eYB with hYB|nYB
            · have nTY : ¬ eTY := fun t => b9 ⟨t, hYB⟩
              rcases Classical.em eTA with hTA|nTA
              · have nBA : ¬ eBA := fun t => b49 ⟨t, hTA, hYB⟩
                have nYA : ¬ eYA := fun t => b70 ⟨hTA, t, hYB⟩
                have nab : ¬ eab := fun t => b72 ⟨hTA, hYB, t⟩
                have nay : ¬ eay := fun t => b73 ⟨hTA, hYB, t⟩
                exact .inl ⟨l0_1 nAT nBT nYT nat nbt nty, .inr (l2_4 nBA nBT nTB nTY nYA nYT nab nay nbt nty)⟩
              · exact .inl ⟨l0_1 nAT nBT nYT nat nbt nty, .inr (l2_2 nBT nTA nTB nTY nYT nat nbt nty)⟩
            · rcases Classical.em eTA with hTA|nTA
              · rcases Classical.em eAB with hAB|nAB
                · rcases Classical.em eYA with hYA|nYA
                  · have nBY : ¬ eBY := fun t => b63 ⟨t, hTA, hYA⟩
                    have nby : ¬ eby := fun t => b71 ⟨hTA, hYA, t⟩
                    have nBA : ¬ eBA := fun t => b81 ⟨hAB, t, hTA, hYA⟩
                    have nab : ¬ eab := fun t => b86 ⟨hAB, hTA, hYA, t⟩
                    exact .inl ⟨l0_1 nAT nBT nYT nat nbt nty, .inr (l2_0 nBA nBT nBY nTB nYB nab nbt nby)⟩
                  · rcases Classical.em eBA with hBA|nBA
                    · have nAY : ¬ eAY := fun t => b35 ⟨t, hBA, hTA⟩
                      have nBY : ¬ eBY := fun t => b46 ⟨hBA, t, hTA⟩
                      have nby : ¬ eby := fun t => b50 ⟨hBA, hTA, t⟩
                      have nay : ¬ eay := fun t => b82 ⟨hAB, hBA, hTA, t⟩
                      exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_3 nAY nBY nYA nYB nYT nay nby nty)⟩
                    · rcases Classical.em eab with hab|nab
                      · have nAY : ¬ eAY := fun t => b40 ⟨t, hTA, hab⟩
                        have nBY : ¬ eBY := fun t => b64 ⟨t, hTA, hab⟩
                        have nby : ¬ eby := fun t => b74 ⟨hTA, hab, t⟩
                        have nay : ¬ eay := fun t => b87 ⟨hAB, hTA, hab, t⟩
                        exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_3 nAY nBY nYA nYB nYT nay nby nty)⟩
                      · exact .inl ⟨l0_1 nAT nBT nYT nat nbt nty, .inr (l2_1 nBA nBT nTB nYA nYB nYT nab nbt)⟩
                · rcases Classical.em eBA with hBA|nBA
                  · have nAY : ¬ eAY := fun t => b35 ⟨t, hBA, hTA⟩
                    have nBY : ¬ eBY := fun t => b46 ⟨hBA, t, hTA⟩
                    have nby : ¬ eby := fun t => b50 ⟨hBA, hTA, t⟩
                    exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_0 nAB nAT nAY nBT nBY nYB nbt nby)⟩
                  · rcases Classical.em eab with hab|nab
                    · have nAY : ¬ eAY := fun t => b40 ⟨t, hTA, hab⟩
                      have nBY : ¬ eBY := fun t => b64 ⟨t, hTA, hab⟩
                      have nby : ¬ eby := fun t => b74 ⟨hTA, hab, t⟩
                      exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_0 nAB nAT nAY nBT nBY nYB nbt nby)⟩
                    · rcases Classical.em eYA with hYA|nYA
                      · have nBY : ¬ eBY := fun t => b63 ⟨t, hTA, hYA⟩
                        have nby : ¬ eby := fun t => b71 ⟨hTA, hYA, t⟩
                        exact .inl ⟨l0_1 nAT nBT nYT nat nbt nty, .inl (l1_2 nAB nBA nBT nBY nYB nab nbt nby)⟩
                      · exact .inl ⟨l0_1 nAT nBT nYT nat nbt nty, .inr (l2_1 nBA nBT nTB nYA nYB nYT nab nbt)⟩
              · rcases Classical.em eYA with hYA|nYA
                · rcases Classical.em eTY with hTY|nTY
                  · have nBY : ¬ eBY := fun t => b65 ⟨t, hTY, hYA⟩
                    have nby : ¬ eby := fun t => b75 ⟨hTY, hYA, t⟩
                    rcases Classical.em eAB with hAB|nAB
                    · have nBA : ¬ eBA := fun t => b83 ⟨hAB, t, hTY, hYA⟩
                      have nab : ¬ eab := fun t => b88 ⟨hAB, hTY, hYA, t⟩
                      exact .inl ⟨l0_1 nAT nBT nYT nat nbt nty, .inr (l2_0 nBA nBT nBY nTB nYB nab nbt nby)⟩
                    · rcases Classical.em eAY with hAY|nAY
                      · have nBA : ¬ eBA := fun t => b91 ⟨hAY, t, hTY, hYA⟩
                        have nab : ¬ eab := fun t => b92 ⟨hAY, hTY, hYA, t⟩
                        exact .inl ⟨l0_1 nAT nBT nYT nat nbt nty, .inl (l1_2 nAB nBA nBT nBY nYB nab nbt nby)⟩
                      · exact .inl ⟨l0_0 nAT nAY nBT nBY nYT nty, .inl (l1_0 nAB nAT nAY nBT nBY nYB nbt nby)⟩
                  · exact .inl ⟨l0_1 nAT nBT nYT nat nbt nty, .inr (l2_2 nBT nTA nTB nTY nYT nat nbt nty)⟩
                · exact .inl ⟨l0_1 nAT nBT nYT nat nbt nty, .inr (l2_3 nBT nTA nTB nYA nYB nYT nat nbt)⟩

theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  have h := logic
    (Wire G r (r 0) (r 1))
    (Wire G r (r 0) (r 2))
    (Wire G r (r 0) (r 3))
    (Wire G r (r 1) (r 0))
    (Wire G r (r 1) (r 2))
    (Wire G r (r 1) (r 3))
    (Wire G r (r 2) (r 0))
    (Wire G r (r 2) (r 1))
    (Wire G r (r 2) (r 3))
    (Wire G r (r 3) (r 0))
    (Wire G r (r 3) (r 1))
    (Wire G r (r 3) (r 2))
    (Shared G r 0 1)
    (Shared G r 2 0)
    (Shared G r 3 0)
    (Shared G r 2 1)
    (Shared G r 3 1)
    (Shared G r 2 3)
    (Sep G r 0 1 ∅ {0} ∅)
    (Sep G r 3 1 ∅ ∅ {0})
    (Sep G r 3 0 ∅ ∅ {2})
    (Sep G r 0 1 ∅ {0} {3})
    (Sep G r 0 3 {0} ∅ ∅)
    (Sep G r 2 0 ∅ ∅ ∅)
    (Sep G r 2 3 ∅ ∅ {0})
    (Sep G r 0 2 ∅ {0} ∅)
    (Sep G r 2 3 ∅ {2} {0})
    (Sep G r 3 0 {0,2} ∅ ∅)
    (Sep G r 0 2 {2} ∅ ∅)
    (block0 hg hr hv)
    (block1 hg hr hv)
    (block2 hg hr hv)
    (block3 hg hr hv)
    (block4 hg hr hv)
    (block5 hg hr hv)
    (block6 hg hr hv)
    (block7 hg hr hv)
    (block8 hg hr hv)
    (block9 hg hr hv)
    (block10 hg hr hv)
    (block11 hg hr hv)
    (block12 hg hr hv)
    (block13 hg hr hv)
    (block14 hg hr hv)
    (block15 hg hr hv)
    (block16 hg hr hv)
    (block17 hg hr hv)
    (block18 hg hr hv)
    (block19 hg hr hv)
    (block20 hg hr hv)
    (block21 hg hr hv)
    (block22 hg hr hv)
    (block23 hg hr hv)
    (block24 hg hr hv)
    (block25 hg hr hv)
    (block26 hg hr hv)
    (block27 hg hr hv)
    (block28 hg hr hv)
    (block29 hg hr hv)
    (block30 hg hr hv)
    (block31 hg hr hv)
    (block32 hg hr hv)
    (block33 hg hr hv)
    (block34 hg hr hv)
    (block35 hg hr hv)
    (block36 hg hr hv)
    (block37 hg hr hv)
    (block38 hg hr hv)
    (block39 hg hr hv)
    (block40 hg hr hv)
    (block41 hg hr hv)
    (block42 hg hr hv)
    (block43 hg hr hv)
    (block44 hg hr hv)
    (block45 hg hr hv)
    (block46 hg hr hv)
    (block47 hg hr hv)
    (block48 hg hr hv)
    (block49 hg hr hv)
    (block50 hg hr hv)
    (block51 hg hr hv)
    (block52 hg hr hv)
    (block53 hg hr hv)
    (block54 hg hr hv)
    (block55 hg hr hv)
    (block56 hg hr hv)
    (block57 hg hr hv)
    (block58 hg hr hv)
    (block59 hg hr hv)
    (block60 hg hr hv)
    (block61 hg hr hv)
    (block62 hg hr hv)
    (block63 hg hr hv)
    (block64 hg hr hv)
    (block65 hg hr hv)
    (block66 hg hr hv)
    (block67 hg hr hv)
    (block68 hg hr hv)
    (block69 hg hr hv)
    (block70 hg hr hv)
    (block71 hg hr hv)
    (block72 hg hr hv)
    (block73 hg hr hv)
    (block74 hg hr hv)
    (block75 hg hr hv)
    (block76 hg hr hv)
    (block77 hg hr hv)
    (block78 hg hr hv)
    (block79 hg hr hv)
    (block80 hg hr hv)
    (block81 (r := r) hg)
    (block82 (r := r) hg)
    (block83 (r := r) hg)
    (block84 (r := r) hg)
    (block85 (r := r) hg)
    (block86 hg hr hv)
    (block87 hg hr hv)
    (block88 hg hr hv)
    (block89 hg hr hv)
    (block90 hg hr hv)
    (block91 (r := r) hg)
    (block92 (r := r) hg)
    (arm0_0 (G := G) hr)
    (arm0_1 (G := G) hr)
    (arm0_2 (G := G) hr)
    (arm0_3 (G := G) hr)
    (arm0_4 (G := G) hr)
    (arm0_5 (G := G) hr)
    (arm0_6 (G := G) hr)
    (arm0_7 (G := G) hr)
    (arm0_8 (G := G) hr)
    (arm1_0 (G := G) hr)
    (arm1_1 (G := G) hr)
    (arm1_2 (G := G) hr)
    (arm1_3 (G := G) hr)
    (arm1_4 (G := G) hr)
    (arm2_0 (G := G) hr)
    (arm2_1 (G := G) hr)
    (arm2_2 (G := G) hr)
    (arm2_3 (G := G) hr)
    (arm2_4 (G := G) hr)
    (arm3_0 (G := G) hr)
    (arm3_2 (G := G) hr)
    (arm3_3 (G := G) hr)
    (arm3_4 (G := G) hr)
    (arm4_0 (G := G) hr)
    (arm4_2 (G := G) hr)
    (arm4_3 (G := G) hr)
    (arm5_0 (G := G) hr)
    (arm6_0 (G := G) hr)
    (arm6_1 (G := G) hr)
    (arm7_0 (G := G) hr)
    (arm8_0 (G := G) hr)
    (arm9_1 (G := G) hr)
    (arm10_1 (G := G) hr)
  simpa [C, Crit.Holds, Mut.graph, Sep] using h

end

end IdTheory.Discovered.Shape25

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape25.F IdTheory.Discovered.Shape25.C :=
  IdTheory.Discovered.Shape25.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape25.F IdTheory.Discovered.Shape25.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape25.necessary

#print axioms IdTheory.Discovered.Shape25.necessary
