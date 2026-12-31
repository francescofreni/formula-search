import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape50

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(b) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((({Y} ⊥ {B} | {A, T} in G) ∧ ¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {} in G) ∨ ({Y} ⊥ {A} | {} in G))) ∨ (({Y} ⊥ {B} | {A, T} in G) ∧ ({Y} ⊥ {T} | {A} in G) ∧ ({Y} ⊥ {T} | {} in G[under T])) ∨ ((({Y} ⊥ {T} | {A, B} in G) ∨ ({T} ⊥ {B} | {A} in G)) ∧ ¬(T ∈ An(Y) in G) ∧ (({Y} ⊥ {A} | {B} in G) ∨ (({A} ⊥ {B} | {} in G) ∧ ({T} ⊥ {A} | {} in G)))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ({A} ⊥ {B} | {T} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({Y} ⊥ {T} | {B} in G[under T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [1] [2] [])))) (.or (.and (.dsep ⟨[], []⟩ [1] [3] [2, 0]) (.and (.dsep ⟨[], []⟩ [1] [0] [2]) (.dsep ⟨[], [0]⟩ [1] [0] []))) (.or (.and (.or (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.dsep ⟨[], []⟩ [0] [3] [2])) (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [1] [2] [3]) (.and (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [2] []))))) (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.dsep ⟨[], []⟩ [2] [3] [0]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [1] [0] [3])))))))

/- The test distribution has four binary roles and m independent fair bits.
The order of the coordinates is T,Y,A,B. The intervention fixes T at 1.
The test is evaluated at t = y = 1. -/

abbrev R := Fin 4
abbrev B := Fin 2
abbrev Z := R → B
abbrev H (m : ℕ) := Fin m → B
abbrev K (m : ℕ) := R → Z → H m → B → ℚ

def point (t y a b : B) : Z := ![t,y,a,b]

def coin (d : ℕ) (v : B) : ℚ :=
  if v = 1 then 1 / (2 + (d : ℚ)) else 1 - 1 / (2 + (d : ℚ))

def cube : (m : ℕ) → (H m → ℚ) → ℚ
  | 0, f => f (fun _ => 0)
  | m+1, f => cube m (fun h => f (Fin.cons 0 h)) + cube m (fun h => f (Fin.cons 1 h))

def weight {m : ℕ} (k : K m) (doT : Bool) (z : Z) (h : H m) : ℚ :=
  (if doT then (if z 0 = 1 then 1 else 0) else k 0 z h (z 0)) *
  k 1 z h (z 1) * k 2 z h (z 2) * k 3 z h (z 3)

def law {m : ℕ} (k : K m) (d : Bool) (z : Z) : ℚ :=
  cube m (weight k d z) * (1/2)^m

def two {α : Type} [Add α] (f : B → α) : α := f 0 + f 1

section
variable {α : Type} [Field α]

def cell (p : Z → α) (t a b : B) := two fun y => p (point t y a b)
def ta (p : Z → α) (t a : B) := two fun b => cell p t a b
def mb (p : Z → α) (b : B) := two fun t => two fun a => cell p t a b
def mt (p : Z → α) (t : B) := two fun a => ta p t a
def ma (p : Z → α) (a : B) := two fun t => ta p t a
def tot (p : Z → α) := two fun t => mt p t
def score (p : Z → α) := two fun b => two fun a =>
  ta p 1 a / mt p 1 * (mb p b / tot p *
  two fun t => ta p t a / ma p a * (p (point t 1 a b) / cell p t a b))
def target (p : Z → α) := two fun t => two fun a => two fun b => p (point t 1 a b)

end

def Bad {m : ℕ} (k : K m) : Prop :=
  score (law k false) ≠ target (law k true)

instance {m : ℕ} (k : K m) : Decidable (Bad k) := by unfold Bad; infer_instance

/- A wire ends at the next observed role or at a hidden vertex.
The separation certificates use only absence of wires and common sources.
They work directly with the iterated closures in DSep. -/

section Paths
variable {n : ℕ} (G : Graph (Fin n)) (r : R → Fin n)

def Hidden (v : Fin n) := ∀ i, r i ≠ v

/-- Nonempty directed paths with all internal vertices outside the binding. -/
inductive Wire : Fin n → Fin n → Prop
| edge {u v} : u ∈ G v → Wire u v
| step {u v w} : Wire u v → Hidden r v → v ∈ G w → Wire u w

def D (i j : R) : Prop := Wire G r (r i) (r j)
def Fork (i j : R) : Prop :=
  ∃ u, Hidden r u ∧ Wire G r u (r i) ∧ Wire G r u (r j)

variable {G r}

theorem Wire.pre {u v w : Fin n} (h : Wire G r v w) (hv : Hidden r v)
    (hu : u ∈ G v) : Wire G r u w := by
  induction h with
  | edge e => exact .step (.edge hu) hv e
  | step _ h e ih => exact .step ih h e

theorem Wire.last {u v : Fin n} (h : Wire G r u v) :
    ∃ w ∈ G v, u = w ∨ Hidden r w ∧ Wire G r u w := by
  cases h with
  | edge e => exact ⟨_, e, Or.inl rfl⟩
  | step a b e => exact ⟨_, e, Or.inr ⟨b,a⟩⟩

theorem Wire.lt {u v : Fin n} (h : Wire G r u v)
    {f : Fin n → ℕ} (hf : ∀ i, ∀ j ∈ G i, f j < f i) : f u < f v := by
  induction h with
  | edge e => exact hf _ _ e
  | step _ _ e ih => exact lt_trans ih (hf _ _ e)

theorem Fork.flip {i j : R} (h : Fork G r i j) : Fork G r j i := by
  obtain ⟨u, a, b, c⟩ := h
  exact ⟨u, a, c, b⟩

theorem anc_closed {A : Finset (Fin n)} {P : Fin n → Prop}
    (ha : ∀ v ∈ A, P v) (hp : ∀ v, P v → ∀ u ∈ G v, P u) :
    ∀ v ∈ ancestors G A, P v := by
  unfold ancestors
  generalize Fintype.card (Fin n) = m
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro v hv
    rcases mem_union.mp hv with h|h
    · exact ih _ h
    simp only [mem_filter] at h
    obtain ⟨w,hw,e⟩ := h.2
    exact hp w (ih w hw) _ e

theorem dir_closed {A X Y S : Finset (Fin n)} {P : Fin n → Prop}
    (eqA : A = ancestors G (X ∪ Y ∪ S))
    (hx : ∀ i ∈ X, P i) (hy : ∀ i ∈ Y, ¬P i)
    (hp : ∀ i j, i ∉ S → j ∉ S → moralAdj G A i j → (P i ↔ P j)) :
    DSepDir G X Y S := by
  unfold DSepDir
  dsimp only
  rw [← eqA]
  have h : ∀ m : ℕ, ∀ v ∈ (addNeighbours G A S)^[m] (X \ S), v ∉ S ∧ P v := by
    intro m
    induction m with
    | zero =>
      intro v hv
      exact ⟨(mem_sdiff.mp hv).2, hx _ (mem_sdiff.mp hv).1⟩
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      rcases mem_union.mp hv with h|h
      · exact ih _ h
      simp only [mem_filter] at h
      obtain ⟨hvs,w,hw,e⟩ := h.2
      exact ⟨hvs,(hp _ _ (ih w hw).1 hvs e).mp (ih w hw).2⟩
  exact disjoint_left.mpr fun v hv hv' => hy v (mem_sdiff.mp hv').1 (h _ v hv).2

/-- An inactive role has label zero. Other labels mark components of the
ancestral moral graph after conditioning. -/
def Mark (G : Graph (Fin n)) (r : R → Fin n) (l : R → ℕ) (v : Fin n) (c : ℕ) :=
  c ≠ 0 ∧ ∃ i, l i = c ∧ (r i = v ∨ Hidden r v ∧ Wire G r v (r i))

theorem mark_role (hr : Function.Injective r) (G : Graph (Fin n))
    {l : R → ℕ} {i : R} {c : ℕ} :
    Mark G r l (r i) c ↔ c ≠ 0 ∧ l i = c := by
  constructor
  · rintro ⟨hc,j,hj,e|⟨h,_⟩⟩
    · exact ⟨hc, hr e ▸ hj⟩
    · exact (h i rfl).elim
  · exact fun ⟨hc,hi⟩ => ⟨hc,i,hi,.inl rfl⟩

theorem mark_up {l : R → ℕ} {v u : Fin n} {c : ℕ}
    (h : Mark G r l v c) (e : u ∈ G v) :
    ∃ i, l i = c ∧ Wire G r u (r i) := by
  obtain ⟨_, i, hi, eq|⟨hv,w⟩⟩ := h
  · exact ⟨i,hi,.edge (eq.symm ▸ e)⟩
  · exact ⟨i,hi,w.pre hv e⟩

theorem noanc (hr : Function.Injective r) (l : R → ℕ)
    (x y : R) (hx : l x = 0) (hy : l y ≠ 0)
    (hd : ∀ i j, l j ≠ 0 → l i = 0 → ¬ D G r i j) :
    r x ∉ ancestors G {r y} := by
  have h : ∀ v ∈ ancestors G {r y}, ∃ c, Mark G r l v c := by
    apply anc_closed
    · intro v hv
      rw [mem_singleton.mp hv]
      exact ⟨_, (mark_role hr G).mpr ⟨hy,rfl⟩⟩
    · rintro v ⟨c,hc⟩ u e
      obtain ⟨i,hi,w⟩ := mark_up hc e
      by_cases hu : Hidden r u
      · exact ⟨c,hc.1,i,hi,.inr ⟨hu,w⟩⟩
      unfold Hidden at hu
      push Not at hu
      obtain ⟨j,rfl⟩ := hu
      have hn : l j ≠ 0 := fun h0 => hd j i (hi ▸ hc.1) h0 w
      exact ⟨_,(mark_role hr G).mpr ⟨hn,rfl⟩⟩
  intro h'
  obtain ⟨_,hc⟩ := h _ h'
  obtain ⟨hn,he⟩ := (mark_role hr G).mp hc
  exact hn (he.symm.trans hx)

theorem cut (hr : Function.Injective r) (l : R → ℕ)
    (x y : R) (s u : Finset R)
    (hx : l x = 1) (hy : l y = 2)
    (hs : ∀ i, i ∈ s → l i ≠ 0)
    (hd : ∀ i j, i ∉ u → i ∉ s → l j ≠ 0 → l i ≠ l j → ¬ D G r i j)
    (hf : ∀ i j, l i ≠ 0 → l j ≠ 0 → l i ≠ l j → ¬ Fork G r i j) :
    DSep (under G (u.image r)) {r x} {r y} (s.image r) := by
  let g := under G (u.image r)
  let S := s.image r
  let A := ancestors g ({r x} ∪ {r y} ∪ S)
  have ms : ∀ v ∈ S, ∃ c, Mark G r l v c := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact ⟨_, (mark_role hr G).mpr ⟨hs i hi,rfl⟩⟩
  have eq : ∀ v c d, Mark G r l v c → Mark G r l v d → c = d := by
    rintro v c d ⟨hc,i,hi,e⟩ ⟨hd',j,hj,f⟩
    rcases e with rfl|⟨h,w⟩
    · exact hi.symm.trans ((mark_role hr G).mp ⟨hd',j,hj,f⟩).2
    rcases f with rfl|⟨_,w'⟩
    · exact (h j rfl).elim
    by_contra ne
    exact hf i j (by rwa [hi]) (by rwa [hj]) (by rwa [hi,hj]) ⟨v,h,w,w'⟩
  have up : ∀ v c, Mark G r l v c → ∀ a ∈ g v, a ∉ S → Mark G r l a c := by
    intro v c hc a ha has
    obtain ⟨hga,hau⟩ := mem_sdiff.mp ha
    obtain ⟨j,hj,w⟩ := mark_up hc hga
    by_cases hh : Hidden r a
    · exact ⟨hc.1,j,hj,.inr ⟨hh,w⟩⟩
    unfold Hidden at hh
    push Not at hh
    obtain ⟨i,rfl⟩ := hh
    refine (mark_role hr G).mpr ⟨hc.1,?_⟩
    exact (Classical.byContradiction fun h => hd i j (fun hi => hau (mem_image_of_mem r hi))
      (fun hi => has (mem_image_of_mem r hi)) (hj ▸ hc.1) (by rwa [hj]) w)
  have mx : Mark G r l (r x) 1 := (mark_role hr G).mpr ⟨by decide,hx⟩
  have my : Mark G r l (r y) 2 := (mark_role hr G).mpr ⟨by decide,hy⟩
  have ma' : ∀ v ∈ A, ∃ c, Mark G r l v c := by
    apply anc_closed
    · intro v hv
      rcases mem_union.mp hv with h|h
      · simp only [mem_union,mem_singleton] at h
        rcases h with rfl|rfl
        · exact ⟨_,mx⟩
        · exact ⟨_,my⟩
      · exact ms v h
    · rintro v ⟨c,hc⟩ a ha
      by_cases h : a ∈ S
      · exact ms _ h
      · exact ⟨_,up _ _ hc _ ha h⟩
  have mo : ∀ i j, i ∉ S → j ∉ S → moralAdj g A i j →
      (Mark G r l i 1 ↔ Mark G r l j 1) := by
    intro i j hi hj e
    suffices ∃ c, Mark G r l i c ∧ Mark G r l j c by
      obtain ⟨c,h,k⟩ := this
      exact ⟨fun a => eq _ _ _ h a ▸ k, fun a => eq _ _ _ k a ▸ h⟩
    rcases e with ⟨a,b,w|w|⟨v,hv,h1,h2⟩⟩
    · obtain ⟨c,h⟩ := ma' _ a
      exact ⟨_,h,up _ _ h _ w hj⟩
    · obtain ⟨c,h⟩ := ma' _ b
      exact ⟨_,up _ _ h _ w hi,h⟩
    · obtain ⟨c,h⟩ := ma' _ hv
      exact ⟨_,up _ _ h _ h1 hi,up _ _ h _ h2 hj⟩
  have xx : ∀ i ∈ ({r x} : Finset _), Mark G r l i 1 := by simpa using mx
  have yy : ∀ i ∈ ({r y} : Finset _), ¬Mark G r l i 1 := by
    simpa using (show ¬ Mark G r l (r y) 1 from fun h => (by decide : (1:ℕ) ≠ 2) (eq _ _ _ h my))
  exact ⟨dir_closed (P := fun v => Mark G r l v 1) rfl xx yy mo,
    dir_closed (P := fun v => ¬Mark G r l v 1) (A := A)
      (by unfold A; rw [union_comm ({r x} : Finset _)]) yy
      (fun i hi h => h (xx i hi)) (fun i j a b e => not_congr (mo i j a b e))⟩

end Paths

/- Elementary continuity from the right. We will mix a possibly deterministic
table with a uniform table, using a common mixing probability t. -/

noncomputable section

/-- Right continuity at zero, used for limits of finite sums and products. -/
def Stable (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → |f t - f 0| < ε

theorem fixed (a : ℝ) : Stable (fun _ => a) :=
  fun _ he => ⟨1,one_pos,fun _ _ _ => by simpa using he⟩

theorem varying : Stable (fun t => t) :=
  fun ε he => ⟨ε,he,fun _ ht he' => by simpa [abs_of_pos ht] using he'⟩

namespace Stable
variable {f g : ℝ → ℝ}

theorem add (h : Stable f) (k : Stable g) : Stable (fun t => f t + g t) := by
  intro ε he
  obtain ⟨a,ha,u⟩ := h (ε/2) (half_pos he)
  obtain ⟨b,hb,v⟩ := k (ε/2) (half_pos he)
  refine ⟨min a b,lt_min ha hb,fun t ht hl => ?_⟩
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans_lt ((add_lt_add (u _ ht (lt_min_iff.mp hl).1)
    (v _ ht (lt_min_iff.mp hl).2)).trans_eq (add_halves ε))

theorem mul (h : Stable f) (k : Stable g) : Stable (fun t => f t * g t) := by
  intro ε he
  have h1 : 0 < |f 0| + 1 := by positivity
  have h2 : 0 < |g 0| + 1 := by positivity
  obtain ⟨a,ha,u⟩ := h (min 1 (ε/2 / (|g 0| + 1)))
    (lt_min one_pos (div_pos (half_pos he) h2))
  obtain ⟨b,hb,v⟩ := k (ε/2 / (|f 0| + 1)) (div_pos (half_pos he) h1)
  refine ⟨min a b,lt_min ha hb,fun t ht hl => ?_⟩
  obtain ⟨hu,hv⟩ := lt_min_iff.mp (u _ ht (lt_min_iff.mp hl).1)
  have hw := v _ ht (lt_min_iff.mp hl).2
  rw [show f t * g t - f 0 * g 0 =
    (g t - g 0) * f t + (f t - f 0) * g 0 by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul,abs_mul]
  have hu' : |f t| ≤ |f 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (f t) (f 0)]
  have h' := (mul_le_mul_of_nonneg_left hu' (abs_nonneg (g t - g 0))).trans_lt
    ((lt_div_iff₀ h1).mp hw)
  have h'' := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (abs_nonneg (f t - f 0))).trans_lt ((lt_div_iff₀ h2).mp hv)
  exact (add_lt_add h' h'').trans_eq (add_halves ε)

theorem inv (h : Stable f) (h0 : 0 < f 0) : Stable (fun t => (f t)⁻¹) := by
  intro ε he
  have hp := half_pos h0
  obtain ⟨a,ha,u⟩ := h (min (f 0/2) (ε * (f 0/2 * f 0)))
    (lt_min hp (mul_pos he (mul_pos hp h0)))
  refine ⟨a,ha,fun t ht hl => ?_⟩
  obtain ⟨hu,hv⟩ := lt_min_iff.mp (u _ ht hl)
  have h1 : f 0/2 < f t := by linarith [(abs_lt.mp hu).1]
  have h2 := hp.trans h1
  rw [inv_sub_inv h2.ne' h0.ne', abs_div, abs_of_pos (mul_pos h2 h0), abs_sub_comm]
  apply (div_lt_iff₀ (mul_pos h2 h0)).mpr
  exact hv.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right h1 h0) he)

theorem div (h : Stable f) (k : Stable g) (h0 : 0 < g 0) :
    Stable (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact h.mul (k.inv h0)

theorem sum {ι : Type} (s : Finset ι) (f : ℝ → ι → ℝ)
    (h : ∀ i, Stable (fun t => f t i)) : Stable (fun t => ∑ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fixed 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem prod {ι : Type} (s : Finset ι) (f : ℝ → ι → ℝ)
    (h : ∀ i, Stable (fun t => f t i)) : Stable (fun t => ∏ i ∈ s, f t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using fixed 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

theorem eq (h : Stable f) (k : Stable g)
    (e : ∀ t : ℝ, 0 < t → t < 1 → f t = g t) : f 0 = g 0 := by
  by_contra hn
  have he := half_pos (abs_pos.mpr (sub_ne_zero.mpr hn))
  obtain ⟨a,ha,u⟩ := h _ he
  obtain ⟨b,hb,v⟩ := k _ he
  obtain ⟨t,ht,hl⟩ := exists_between (lt_min (lt_min ha hb) one_pos)
  obtain ⟨hl',ht'⟩ := lt_min_iff.mp hl
  have h1 := u _ ht (lt_min_iff.mp hl').1
  rw [e t ht ht', abs_sub_comm] at h1
  have h2 := v _ ht (lt_min_iff.mp hl').2
  exact (lt_irrefl _) ((abs_sub_le (f 0) (g t) (g 0)).trans_lt
    ((add_lt_add h1 h2).trans_eq (add_halves _)))
end Stable

end

/- Project to the four roles and reduce the two nested sums by rebinding.
This part applies to arbitrary finite state spaces at the other vertices. -/

noncomputable section

theorem sum_point (p : Z → ℝ) :
    ∑ z, p z = ∑ t, ∑ a, ∑ b, ∑ y, p (point t y a b) := by
  let e : (B × B × B × B) ≃ Z :=
    { toFun := fun q => point q.1 q.2.2.2 q.2.1 q.2.2.1
      invFun := fun z => (z 0,z 2,z 3,z 1)
      left_inv := fun q => rfl
      right_inv := by
        intro z
        funext i
        revert i
        simp [R,Fin.forall_fin_succ,point] }
  rw [← e.sum_comp p]
  simp only [Fintype.sum_prod_type]
  rfl

theorem sum_cube (m : ℕ) (f : H m → ℚ) : cube m f = ∑ h, f h := by
  induction m with
  | zero =>
    rw [cube, Fintype.sum_unique]
    congr 1
    exact Subsingleton.elim _ _
  | succ m ih =>
    rw [cube, ih, ih, ← (Fin.consEquiv (fun _ : Fin (m+1) => B)).sum_comp f,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    rfl

theorem cast_score (p : Z → ℚ) :
    score (fun z => (p z : ℝ)) = ((score p : ℚ) : ℝ) := by
  simp only [score,tot,mt,ma,mb,ta,cell,two,Rat.cast_add,Rat.cast_mul,Rat.cast_div]

theorem cast_target (p : Z → ℚ) :
    target (fun z => (p z : ℝ)) = ((target p : ℚ) : ℝ) := by
  simp only [target,two,Rat.cast_add]

theorem coin_pos (d : ℕ) (v : B) : 0 < coin d v := by
  unfold coin
  split
  · positivity
  · apply sub_pos.mpr
    rw [div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℚ) d]

theorem coin_norm (d : ℕ) : ∑ v, coin d v = 1 := by
  rw [Fin.sum_univ_two]
  simp [coin]

theorem law_pos {m : ℕ} (k : K m) (hk : ∀ i z h v, 0 < k i z h v) (z : Z) :
    0 < law k false z := by
  rw [law,sum_cube]
  apply mul_pos _ (by positivity)
  exact sum_pos (fun h _ => mul_pos (mul_pos (mul_pos (hk 0 z h _) (hk 1 z h _))
    (hk 2 z h _)) (hk 3 z h _)) univ_nonempty

variable {n : ℕ} {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {r : R → Fin n}

def readBits (e : ∀ i, B ≃ V (r i)) (x : ∀ v, V v) : Z :=
  fun i => (e i).symm (x (r i))

def pushLaw (e : ∀ i, B ≃ V (r i)) (p : (∀ v, V v) → ℝ) (z : Z) :=
  ∑ x ∈ univ.filter (fun x => readBits e x = z), p x

variable (e : ∀ i, B ≃ V (r i)) (p : (∀ v, V v) → ℝ)

theorem push_marg (S : Finset R) (x : ∀ v, V v) :
    marg p (S.image r) x =
      ∑ t, ∑ a, ∑ b, ∑ y, if ∀ i ∈ S, point t y a b i = readBits e x i
        then pushLaw e p (point t y a b) else 0 := by
  rw [← sum_point (fun z => if ∀ i ∈ S, z i = readBits e x i then pushLaw e p z else 0)]
  unfold marg
  rw [sum_filter, ← sum_fiberwise univ (readBits e)]
  refine sum_congr rfl fun z _ => ?_
  unfold pushLaw
  rw [Finset.ite_sum_zero]
  refine sum_congr rfl fun w hw => ?_
  have h := (mem_filter.mp hw).2
  simp [← h, readBits, mem_image]

theorem m_ta (x : ∀ v, V v) :
    marg p {r 0,r 2} x = ta (pushLaw e p) (readBits e x 0) (readBits e x 2) := by
  have h := push_marg e p {0,2} x
  simp [point,ite_and] at h
  simpa only [ta,cell,two,point,Fin.sum_univ_two] using h

theorem m_mt (x : ∀ v, V v) :
    marg p {r 0} x = mt (pushLaw e p) (readBits e x 0) := by
  have h := push_marg e p {0} x
  simp [point] at h
  simpa only [mt,ta,cell,two,point,Fin.sum_univ_two] using h

theorem m_mb (x : ∀ v, V v) :
    marg p {r 3} x = mb (pushLaw e p) (readBits e x 3) := by
  have h := push_marg e p {3} x
  simp [point] at h
  simpa only [mb,cell,two,point,Fin.sum_univ_two] using h

theorem m_tot (x : ∀ v, V v) :
    marg p ∅ x = tot (pushLaw e p) := by
  have h := push_marg e p ∅ x
  simp [point] at h
  simpa only [tot,mt,ta,cell,two,point,Fin.sum_univ_two] using h

theorem m_ma (x : ∀ v, V v) :
    marg p {r 2} x = ma (pushLaw e p) (readBits e x 2) := by
  have h := push_marg e p {2} x
  simp [point] at h
  simpa only [ma,ta,cell,two,point,Fin.sum_univ_two] using h

theorem m_cell (x : ∀ v, V v) :
    marg p {r 0,r 2,r 3} x = cell (pushLaw e p) (readBits e x 0) (readBits e x 2) (readBits e x 3) := by
  have h := push_marg e p {0,2,3} x
  simp [point,ite_and] at h
  simpa only [cell,two,point,Fin.sum_univ_two] using h

theorem m_full (x : ∀ v, V v) :
    marg p {r 0,r 2,r 3,r 1} x = pushLaw e p (point (readBits e x 0) (readBits e x 1) (readBits e x 2) (readBits e x 3)) := by
  have h := push_marg e p {0,2,3,1} x
  simp [point,ite_and] at h
  simpa only [two,point,Fin.sum_univ_two] using h

theorem m_target (x : ∀ v, V v) (hy : readBits e x 1 = 1) :
    marg p {r 1} x = target (pushLaw e p) := by
  have h := push_marg e p {1} x
  simp [point,hy] at h
  simpa only [target,two,point,Fin.sum_univ_two] using h


theorem two_sum (f : B → ℝ) : two f = ∑ i, f i := (Fin.sum_univ_two f).symm

theorem eval_inner (hr : Function.Injective r) (x : ∀ v, V v)
    (hy : readBits e x 1 = 1) :
    (Formula.sum {r 0} (.mul (.prob (r 0) {r 2}) (.prob (r 1) {r 0,r 2,r 3}))).eval p x =
    two fun t => ta (pushLaw e p) t (readBits e x 2) / ma (pushLaw e p) (readBits e x 2) *
      (pushLaw e p (point t 1 (readBits e x 2) (readBits e x 3)) /
        cell (pushLaw e p) t (readBits e x 2) (readBits e x 3)) := by
  rw [Formula.eval_sum,two_sum]
  change (∑ z ∈ off (insert (r 0) ∅) x, _) = _
  rw [sum_off_insert (notMem_empty _),off_empty,sum_singleton,← (e 0).sum_comp]
  refine sum_congr rfl fun t _ => ?_
  have h : ({r 1,r 0,r 2,r 3} : Finset _) = {r 0,r 2,r 3,r 1} := by
    ext; simp; tauto
  simp only [Formula.eval_mul,Formula.eval_prob,cond,singleton_union,h,
    m_ta e p,m_ma e p,m_full e p,m_cell e p]
  unfold readBits at hy ⊢
  simp [Function.update_of_ne,hr.eq_iff,hy]

theorem eval_score (hr : Function.Injective r) (x : ∀ v, V v)
    (ht : readBits e x 0 = 1) (hy : readBits e x 1 = 1) :
    (F.map r).eval p x = score (pushLaw e p) := by
  simp only [F,Formula.map,image_insert,image_singleton,image_empty]
  rw [Formula.eval_sum,score,two_sum]
  change (∑ z ∈ off (insert (r 2) (insert (r 3) ∅)) x, _) = _
  have hn : r 2 ∉ insert (r 3) (∅ : Finset _) := by simp [hr.eq_iff]
  rw [sum_off_insert hn,sum_off_insert (notMem_empty _),off_empty,sum_singleton,
    ← (e 3).sum_comp]
  refine sum_congr rfl fun b _ => ?_
  rw [two_sum,← (e 2).sum_comp]
  refine sum_congr rfl fun a _ => ?_
  have h : ({r 2,r 0} : Finset _) = {r 0,r 2} := by ext; simp [or_comm]
  rw [Formula.eval_mul, Formula.eval_mul, eval_inner e p hr _ (by
    unfold readBits at hy ⊢
    simp [Function.update_of_ne,hr.eq_iff,hy])]
  simp only [Formula.eval_prob,cond,singleton_union,union_empty,h,
    m_ta e p,m_mt e p,m_mb e p,m_tot e p]
  unfold readBits at ht ⊢
  simp [Function.update_of_ne,hr.eq_iff,ht]
end

/- Pass the identity for positive models to nonnegative tables whenever
the four-role observational distribution has full support. -/

noncomputable section

theorem stable_two (f : ℝ → B → ℝ) (h : ∀ v, Stable (fun t => f t v)) :
    Stable (fun t => two (f t)) := (h 0).add (h 1)

theorem stable_score (p : ℝ → Z → ℝ) (h : ∀ z, Stable (fun t => p t z))
    (hp : ∀ z, 0 < p 0 z) : Stable (fun t => score (p t)) := by
  have hc : ∀ i a b, Stable (fun t => cell (p t) i a b) :=
    fun _ _ _ => (h _).add (h _)
  have ha : ∀ i a, Stable (fun t => ta (p t) i a) :=
    fun _ _ => (hc _ _ _).add (hc _ _ _)
  have ht : ∀ i, Stable (fun t => mt (p t) i) :=
    fun _ => (ha _ _).add (ha _ _)
  have pc : ∀ i a b, 0 < cell (p 0) i a b := fun _ _ _ => add_pos (hp _) (hp _)
  have pa : ∀ i a, 0 < ta (p 0) i a := fun _ _ => add_pos (pc _ _ _) (pc _ _ _)
  have pt : ∀ i, 0 < mt (p 0) i := fun _ => add_pos (pa _ _) (pa _ _)
  unfold score
  refine stable_two _ fun b => stable_two _ fun a => Stable.mul
    ((ha 1 a).div (ht 1) (pt 1)) (Stable.mul ?_ ?_)
  · unfold mb tot
    refine Stable.div ?_ ((ht 0).add (ht 1)) (add_pos (pt 0) (pt 1))
    exact stable_two _ fun i => stable_two _ fun a => hc i a b
  · refine stable_two _ fun i => Stable.mul ?_ ((h _).div (hc i a b) (pc i a b))
    exact (ha i a).div ((ha 0 a).add (ha 1 a)) (add_pos (pa 0 a) (pa 1 a))

variable {n : ℕ} {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {r : R → Fin n} {G : Graph (Fin n)}

abbrev CPT (V : Fin n → Type) := ∀ i, (∀ j, V j) → V i → ℝ

structure Weak (G : Graph (Fin n)) (V : Fin n → Type) [∀ i, Fintype (V i)] where
  q : CPT V
  locality : ∀ i x x', (∀ j ∈ G i, x j = x' j) → q i x = q i x'
  nonneg : ∀ i x v, 0 ≤ q i x v
  norm : ∀ i x, ∑ v, q i x v = 1

def mass (e : ∀ i, B ≃ V (r i)) (q : CPT V) (d : Bool) (x : ∀ v, V v) :=
  ∏ v, if d = true ∧ v = r 0 then (if readBits e x 0 = 1 then (1:ℝ) else 0)
       else q v x (x v)

namespace Weak
variable (w : Weak G V)

def mix (t : ℝ) : CPT V :=
  fun i x v => (1-t) * w.q i x v + t * (Fintype.card (V i) : ℝ)⁻¹

omit [∀ i, DecidableEq (V i)] in
theorem mix_zero : w.mix 0 = w.q := by
  funext i x v
  simp [mix]

def smooth (x0 : ∀ i, V i) (t : ℝ) (ht : 0 < t) (hl : t < 1) : Model G V where
  cpt := w.mix t
  local_ i x x' h := by unfold mix; rw [w.locality i x x' h]
  pos i x v := by
    have : Nonempty (V i) := ⟨x0 i⟩
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hl.le) (w.nonneg _ _ _))
      (mul_pos ht (inv_pos.mpr (by exact_mod_cast Fintype.card_pos)))
  norm i x := by
    have : Nonempty (V i) := ⟨x0 i⟩
    have hp : (Fintype.card (V i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
    simp only [mix,sum_add_distrib,← Finset.mul_sum,w.norm,mul_one,
      Finset.sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ hp]
    ring

omit [∀ i, DecidableEq (V i)] in
theorem stable_mix (i : Fin n) (x : ∀ v, V v) :
    Stable (fun t => w.mix t i x (x i)) := by
  unfold mix
  simp only [show ∀ t : ℝ, 1 - t = 1 + -1 * t from fun t => by ring]
  exact ((fixed 1 |>.add ((fixed (-1)).mul varying)).mul (fixed _)).add
    (varying.mul (fixed _))

omit [∀ i, DecidableEq (V i)] in
theorem stable_law (e : ∀ i, B ≃ V (r i)) (d : Bool) (z : Z) :
    Stable (fun t => pushLaw e (mass e (w.mix t) d) z) := by
  unfold pushLaw mass
  refine Stable.sum _ _ fun x => Stable.prod _ _ fun i => ?_
  by_cases h : d = true ∧ i = r 0
  · simp only [ite_eq_left h]
    exact fixed _
  · simp only [ite_eq_right h]
    exact w.stable_mix i x

end Weak

theorem action (e : ∀ i, B ≃ V (r i)) (M : Model G V)
    (x0 : ∀ v, V v) (ht : readBits e x0 0 = 1) :
    M.doJoint {r 0} x0 = mass e M.cpt true := by
  funext x
  have eq : (∀ i ∈ ({r 0} : Finset _), x i = x0 i) ↔ readBits e x 0 = 1 := by
    rw [← ht]
    simp [readBits]
  rw [mass,← prod_mul_prod_compl ({r 0} : Finset _),prod_singleton,Model.doJoint]
  simp only [eq,true_and,↓reduceIte]
  split
  · rw [one_mul]
    refine prod_congr (by ext; simp) fun i hi => ?_
    rw [ite_eq_right (by simpa using hi)]
  · rw [zero_mul]

theorem weak_valid (hr : Function.Injective r)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1))
    (w : Weak G V) (e : ∀ i, B ≃ V (r i))
    (x0 : ∀ v, V v) (ht : readBits e x0 0 = 1) (hy : readBits e x0 1 = 1)
    (hp : ∀ z, 0 < pushLaw e (mass e w.q false) z) :
    score (pushLaw e (mass e w.q false)) = target (pushLaw e (mass e w.q true)) := by
  have hh := stable_score _ (w.stable_law e false) (by rw [w.mix_zero]; exact hp)
  have hk : Stable (fun t => target (pushLaw e (mass e (w.mix t) true))) := by
    unfold target
    exact stable_two _ fun i => stable_two _ fun a => stable_two _ fun b => w.stable_law e true _
  rw [← w.mix_zero]
  refine hh.eq hk fun t h l => ?_
  let M := w.smooth x0 t h l
  have he := hv M x0
  rw [eval_score e _ hr _ ht hy,Model.effect,action e M x0 ht,m_target e _ _ hy] at he
  have hj : mass e (w.mix t) false = M.joint := by funext; simp [mass, Model.joint,M,Weak.smooth]
  rw [hj]
  exact he

end

/- Simulation on the original DAG. A hidden vertex stores a vector of all
bits that reach it, with unused slots filled by zero. A role stores just
its own bit. The cardinals in Coding allow these spaces to be used in ValidAll. -/

noncomputable section
open Classical

variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {s : Fin m → Fin n}

/-- One source per hidden bit. Sources need not be distinct. -/
structure Links (G : Graph (Fin n)) (r : R → Fin n) (s : Fin m → Fin n)
    (k : K m) : Prop where
  hidden : ∀ j, Hidden r (s j)
  localK : ∀ i z h z' h',
    (∀ j, D G r j i → z j = z' j) →
    (∀ j, Wire G r (s j) (r i) → h j = h' j) → k i z h = k i z' h'
  positive : ∀ i z h v, 0 < k i z h v
  norm : ∀ i z h, ∑ v, k i z h v = 1

def byNode (r : R → Fin n) {P : Fin n → Type} (a : ∀ i, P (r i))
    (b : ∀ v, Hidden r v → P v) (v : Fin n) : P v :=
  if h : ∃ i, r i = v then (h.choose_spec ▸ a h.choose)
  else b v (fun i he => h ⟨i,he⟩)

theorem byNode_r (hr : Function.Injective r) {P : Fin n → Type} (a : ∀ i, P (r i))
    (b : ∀ v, Hidden r v → P v) (i : R) : byNode r a b (r i) = a i := by
  unfold byNode
  rw [dite_eq_left (show ∃ j, r j = r i from ⟨i,rfl⟩)]
  suffices ∀ j (e : r j = r i), (e ▸ a j : P (r i)) = a i from this _ _
  intro j e
  obtain rfl := hr e
  rfl

theorem byNode_h {P : Fin n → Type} (a : ∀ i, P (r i))
    (b : ∀ v, Hidden r v → P v) {v} (hv : Hidden r v) : byNode r a b v = b v hv := by
  exact dite_eq_right (fun ⟨i,h⟩ => hv i h)

structure Coding (r : R → Fin n) (m : ℕ) where
  card : Fin n → ℕ
  er : ∀ i, B ≃ Fin (card (r i))
  eh : ∀ v, Hidden r v → (Z × H m) ≃ Fin (card v)
  inj : Function.Injective r

def coding (hr : Function.Injective r) (m : ℕ) : Coding r m where
  card v := if Hidden r v then Fintype.card (Z × H m) else 2
  er i := finCongr (by rw [ite_eq_right (fun h => h i rfl)])
  eh v hv := (Fintype.equivFin _).trans (finCongr (by rw [ite_eq_left hv]))
  inj := hr

def msg (G : Graph (Fin n)) (r : R → Fin n) (s : Fin m → Fin n)
    (v : Fin n) (z : Z) (h : H m) : Z × H m :=
  (fun i => if Wire G r (r i) v then z i else 0,
   fun j => if s j = v ∨ Wire G r (s j) v then h j else 0)

namespace Coding

variable (c : Coding r m) (G : Graph (Fin n)) (s : Fin m → Fin n)
abbrev V (v : Fin n) := Fin (c.card v)
abbrev X := ∀ v, c.V v

def pack (z : Z) (h : H m) : c.X :=
  byNode r (P := c.V) (fun i => c.er i (z i)) fun v hv => c.eh v hv (msg G r s v z h)

theorem pack_r (z : Z) (h : H m) (i : R) :
    c.pack G s z h (r i) = c.er i (z i) := by
  unfold pack
  rw [byNode_r c.inj]

theorem pack_h (z : Z) (h : H m) {v} (hv : Hidden r v) :
    c.pack G s z h v = c.eh v hv (msg G r s v z h) := by
  unfold pack
  rw [byNode_h _ _ hv]

theorem read_pack (z : Z) (h : H m) : readBits c.er (c.pack G s z h) = z := by
  funext i
  simp [readBits,pack_r]

def readH (hs : ∀ j, Hidden r (s j)) (x : c.X) : H m :=
  fun j => ((c.eh (s j) (hs j)).symm (x (s j))).2 j

theorem readH_pack (hs : ∀ j, Hidden r (s j)) (z : Z) (h : H m) :
    c.readH s hs (c.pack G s z h) = h := by
  funext j
  simp [readH,pack_h _ _ _ _ _ (hs j),msg]

/-- Complete the parent values arbitrarily to a compatible ideal assignment
when one exists. Only transmitted coordinates of the completion are used. -/
def parents (v : Fin n) (x : c.X) : ∀ u : {u // u ∈ G v}, c.V u.val :=
  fun u => x u.val

def guess (v : Fin n) (x : c.X) : Z × H m :=
  Function.invFun (fun p : Z × H m => c.parents G v (c.pack G s p.1 p.2))
    (c.parents G v x)

theorem guess_agree (v : Fin n) (z : Z) (h : H m) :
    let p := c.guess G s v (c.pack G s z h)
    ∀ u ∈ G v, c.pack G s p.1 p.2 u = c.pack G s z h u := by
  let f := fun p : Z × H m => c.parents G v (c.pack G s p.1 p.2)
  have h' := Function.invFun_eq (f := f) (b := c.parents G v (c.pack G s z h))
    ⟨(z,h),rfl⟩
  exact fun u hu => congrFun h' ⟨u,hu⟩

theorem transmitted (hs : ∀ j, Hidden r (s j)) (v : Fin n) (z : Z) (h : H m) :
    let p := c.guess G s v (c.pack G s z h)
    (∀ i, Wire G r (r i) v → p.1 i = z i) ∧
    (∀ j, Wire G r (s j) v → p.2 j = h j) := by
  have he := c.guess_agree G s v z h
  dsimp only at he ⊢
  constructor
  · intro i w
    obtain ⟨u,hu,e|⟨hh,hw⟩⟩ := w.last
    · subst u
      simpa only [pack_r,Equiv.apply_eq_iff_eq] using he _ hu
    · have e := he _ hu
      rw [pack_h _ _ _ _ _ hh,pack_h _ _ _ _ _ hh] at e
      have eq := congrFun (congrArg Prod.fst ((c.eh _ hh).injective e)) i
      simpa [msg,hw] using eq
  · intro j w
    obtain ⟨u,hu,e⟩ := w.last
    have hh : Hidden r u := e.elim (fun he => he ▸ hs j) And.left
    have hw : s j = u ∨ Wire G r (s j) u := e.imp_right And.right
    have eq := he _ hu
    rw [pack_h _ _ _ _ _ hh,pack_h _ _ _ _ _ hh] at eq
    have hv := congrFun (congrArg Prod.snd ((c.eh _ hh).injective eq)) j
    simpa [msg,hw] using hv

end Coding
end

/- Construction of the conditional tables. Consistency of the decoded
parent messages is only needed on assignments in the image of pack. -/

noncomputable section

variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {s : Fin m → Fin n} {k : K m}

/-- At a hidden vertex the role bits are copied. Each hidden coordinate
is sampled fairly at its source and copied elsewhere. -/
def relay (s : Fin m → Fin n) (v : Fin n) (p q : Z × H m) : ℝ :=
  (if q.1 = p.1 then 1 else 0) *
    ∏ j, if s j = v then (1:ℝ)/2 else if q.2 j = p.2 j then 1 else 0

theorem relay_norm (v : Fin n) (p : Z × H m) : ∑ q, relay s v p q = 1 := by
  let f := fun (j : Fin m) (b : B) =>
    if s j = v then (1:ℝ)/2 else if b = p.2 j then 1 else 0
  have hf (j) : ∑ b, f j b = 1 := by
    by_cases hj : s j = v
    · simp [f,hj]
    · simp [f,hj]
  have h : ∑ a : H m, ∏ j, f j (a j) = 1 := by
    rw [← Fintype.prod_sum f]
    simp [hf]
  rw [Fintype.sum_prod_type]
  unfold relay
  change (∑ z : Z, ∑ a : H m, (if z = p.1 then (1:ℝ) else 0) * ∏ j, f j (a j)) = 1
  simp only [← Finset.mul_sum,h,mul_one]
  simp

theorem relay_support {p q : Z × H m} {v : Fin n} (h : relay s v p q ≠ 0)
    (e : ∀ j, s j = v → q.2 j = p.2 j) : q = p := by
  unfold relay at h
  refine Prod.ext ?_ ?_
  · by_contra ne
    simp [ne] at h
  · funext j
    by_cases hj : s j = v
    · exact e j hj
    by_contra ne
    exact h (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ j) (by simp [hj,ne])))

theorem relay_eq (v : Fin n) {p p' : Z × H m}
    (hz : ∀ i, Wire G r (r i) v → p.1 i = p'.1 i)
    (hh : ∀ j, Wire G r (s j) v → p.2 j = p'.2 j) :
    relay s v (msg G r s v p.1 p.2) = relay s v (msg G r s v p'.1 p'.2) := by
  have e : (msg G r s v p.1 p.2).1 = (msg G r s v p'.1 p'.2).1 := by
    funext i
    by_cases h : Wire G r (r i) v
    · simp [msg,h,hz i h]
    · simp [msg,h]
  funext q
  unfold relay
  rw [e]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : s j = v
  · simp [hj]
  by_cases h : Wire G r (s j) v
  · simp [msg,h,hh j h]
  · simp [msg,h,hj]

namespace Coding

variable (c : Coding r m) (G : Graph (Fin n)) (s : Fin m → Fin n) (k : K m)

def table : CPT c.V :=
  byNode r (P := fun v => c.X → c.V v → ℝ)
    (fun i x a =>
      let p := c.guess G s (r i) x
      (k i p.1 p.2 ((c.er i).symm a) : ℝ))
    (fun v hv x a =>
      let p := c.guess G s v x
      relay s v (msg G r s v p.1 p.2) ((c.eh v hv).symm a))

theorem tab_r (i : R) (x : c.X) (a : c.V (r i)) :
    c.table G s k (r i) x a =
      let p := c.guess G s (r i) x
      (k i p.1 p.2 ((c.er i).symm a) : ℝ) := by
  unfold table
  rw [byNode_r c.inj]

theorem tab_h {v : Fin n} (hv : Hidden r v) (x : c.X) (a : c.V v) :
    c.table G s k v x a =
      let p := c.guess G s v x
      relay s v (msg G r s v p.1 p.2) ((c.eh v hv).symm a) := by
  unfold table
  rw [byNode_h _ _ hv]

theorem tab_local (v : Fin n) (x x' : c.X) (he : ∀ i ∈ G v, x i = x' i) :
    c.table G s k v x = c.table G s k v x' := by
  have e : c.parents G v x = c.parents G v x' := by
    funext u
    exact he _ u.property
  funext a
  by_cases hv : Hidden r v
  · simp only [c.tab_h G s k hv,guess,e]
  · unfold Hidden at hv
    push Not at hv
    obtain ⟨i,rfl⟩ := hv
    simp only [tab_r,guess,e]

variable {G s k}

def model (w : Links G r s k) : Weak G c.V where
  q := c.table G s k
  locality := c.tab_local G s k
  nonneg v x a := by
    by_cases hv : Hidden r v
    · rw [c.tab_h _ _ _ hv]
      unfold relay
      apply mul_nonneg
      · split <;> norm_num
      · apply prod_nonneg
        intro j _
        split_ifs <;> norm_num
    · unfold Hidden at hv
      push Not at hv
      obtain ⟨i,rfl⟩ := hv
      rw [tab_r]
      exact Rat.cast_nonneg.mpr (w.positive _ _ _ _).le
  norm v x := by
    by_cases hv : Hidden r v
    · rw [← (c.eh v hv).sum_comp]
      simp only [c.tab_h _ _ _ hv,Equiv.symm_apply_apply,relay_norm]
    · unfold Hidden at hv
      push Not at hv
      obtain ⟨i,rfl⟩ := hv
      rw [← (c.er i).sum_comp]
      simp only [tab_r,Equiv.symm_apply_apply,← Rat.cast_sum,w.norm,Rat.cast_one]

theorem role_mass (w : Links G r s k) (i : R) (z : Z) (h : H m) :
    c.table G s k (r i) (c.pack G s z h) (c.pack G s z h (r i)) =
    (k i z h (z i) : ℝ) := by
  obtain ⟨he,hf⟩ := c.transmitted G s w.hidden (r i) z h
  simp only [tab_r,pack_r,Equiv.symm_apply_apply,w.localK i _ _ z h he hf]

theorem hidden_row (w : Links G r s k) (v : Fin n) (hv : Hidden r v)
    (z : Z) (h : H m) (a : c.V v) :
    c.table G s k v (c.pack G s z h) a = relay s v (msg G r s v z h) ((c.eh v hv).symm a) := by
  obtain ⟨he,hf⟩ := c.transmitted G s w.hidden v z h
  rw [c.tab_h _ _ _ hv]
  exact congrFun (relay_eq (p := c.guess G s v (c.pack G s z h)) (p' := (z,h)) v he hf) _

end Coding
end

/- Acyclicity forces every assignment of nonzero mass to be in the image
of pack. On that image the coefficients from the hidden vertices multiply
to 2^(-m), both before and after intervening. -/

noncomputable section

variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {s : Fin m → Fin n} {k : K m}

namespace Coding
variable (c : Coding r m)

theorem support (hg : Acyclic G) (w : Links G r s k) (d : Bool) (x : c.X)
    (hn : mass c.er (c.table G s k) d x ≠ 0) :
    x = c.pack G s (readBits c.er x) (c.readH s w.hidden x) := by
  let z := readBits c.er x
  let h := c.readH s w.hidden x
  obtain ⟨f,hf⟩ := hg
  funext v
  induction v using (measure f).wf.induction with
  | h v ih =>
    by_cases hv : Hidden r v
    · have hn' : c.table G s k v x (x v) ≠ 0 := by
        intro e
        apply hn
        exact prod_eq_zero (mem_univ v) (by simp [Ne.symm (hv 0),e])
      have el := c.tab_local G s k v x (c.pack G s z h) (fun u hu => ih u (hf v u hu))
      rw [el,c.hidden_row w v hv] at hn'
      have eq := relay_support hn' (by
        intro j hj
        subst v
        simp [msg,h,readH])
      rw [c.pack_h G s _ _ hv]
      exact (c.eh v hv).symm_apply_eq.mp eq
    · unfold Hidden at hv
      push Not at hv
      obtain ⟨i,rfl⟩ := hv
      rw [pack_r]
      simp [readBits]

theorem pack_mass (w : Links G r s k) (d : Bool) (z : Z) (h : H m) :
    mass c.er (c.table G s k) d (c.pack G s z h) =
      (weight k d z h : ℝ) * (1/2)^m := by
  let x := c.pack G s z h
  let f := fun v => if d = true ∧ v = r 0 then (if readBits c.er x 0 = 1 then (1:ℝ) else 0)
    else c.table G s k v x (x v)
  let U := univ.image r
  have ho : ∏ v ∈ U, f v = (weight k d z h : ℝ) := by
    unfold U
    rw [prod_image c.inj.injOn,Fin.prod_univ_four]
    simp [f,x,c.role_mass w,read_pack,c.inj.eq_iff,weight]
    split_ifs <;> simp
  have hh : ∀ v ∈ Uᶜ, f v = ∏ j, if s j = v then (1:ℝ)/2 else 1 := by
    intro v hv
    have h' : Hidden r v := by simpa [U, Hidden] using hv
    unfold f x
    rw [ite_eq_right (fun e => h' 0 e.2.symm),c.hidden_row w v h',c.pack_h G s _ _ h']
    simp [relay]
  change (∏ v, f v) = _
  rw [← prod_mul_prod_compl U,ho,prod_congr rfl hh,prod_comm]
  have hs (j) : s j ∈ Uᶜ := by simpa [U,Hidden] using w.hidden j
  simp [prod_ite_eq,hs]

theorem half_pow (m : ℕ) : (((1/2 : ℚ)^m : ℚ) : ℝ) = (1/2)^m := by
  induction m with
  | zero => simp
  | succ m ih => simp only [pow_succ,Rat.cast_mul,ih,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]

theorem project (hg : Acyclic G) (w : Links G r s k) (d : Bool) :
    pushLaw c.er (mass c.er (c.model w).q d) = fun z => (law k d z : ℝ) := by
  funext z
  simp only [pushLaw,sum_filter,law,sum_cube,Rat.cast_mul,Rat.cast_sum,half_pow,
    Finset.sum_mul]
  symm
  refine Fintype.sum_of_injective (c.pack G s z)
    (Function.LeftInverse.injective (g := c.readH s w.hidden) (c.readH_pack G s w.hidden z))
    _ _ ?_ ?_
  · intro x hx
    split
    next hz =>
      by_contra he
      have e := c.support hg w d x he
      rw [hz] at e
      exact hx ⟨_,e.symm⟩
    · rfl
  · intro h
    rw [c.read_pack,ite_eq_left rfl]
    exact (c.pack_mass w d z h).symm

end Coding

/-- Transport a finite rational obstruction along possibly overlapping paths. -/
theorem obstruction (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (w : Links G r s k) (hb : Bad k) : False := by
  let c := coding hr m
  let x := c.pack G s (fun _ => 1) (fun _ => 0)
  have h := weak_valid hr (hv c.card) (c.model w) c.er x
    (by simp [x,Coding.read_pack]) (by simp [x,Coding.read_pack])
    (by
      rw [c.project hg w false]
      intro z
      exact Rat.cast_pos.mpr (law_pos k w.positive z))
  rw [c.project hg w false,c.project hg w true,cast_score,cast_target] at h
  exact hb (Rat.cast_injective h)

end

/- The numerical tests below all use the same binary conditional,
with probability of one equal to 1/(2 + number of incoming ones). -/

section Obstructions

def binary {m : ℕ} (f : R → Z → H m → ℕ) : K m :=
  fun i z h => coin (f i z h)

theorem four {P : R → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  simp only [R,Fin.forall_fin_succ,Fin.forall_fin_zero,and_true]
  exact ⟨h0,h1,h2,h3⟩

variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
    (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))

include hg hr hv

theorem exclude (s : Fin m → Fin n) (f : R → Z → H m → ℕ)
    (hb : Bad (binary f)) (hs : ∀ j, Hidden r (s j))
    (he : ∀ i z h z' h',
      (∀ j, D G r j i → z j = z' j) →
      (∀ j, Wire G r (s j) (r i) → h j = h' j) → f i z h = f i z' h') : False :=
  obstruction hg hr hv (s := s)
    ⟨hs,fun i z h z' h' a b => congrArg coin (he i z h z' h' a b),
      fun _ _ _ _ => coin_pos _ _,fun _ _ _ => coin_norm _⟩ hb

end Obstructions

/- Symbolic obstructions. In these names, dXY is a wire from X to Y
and fXY is a hidden source reaching X and Y. Each arithmetic inequality
is checked by kernel reduction on the small rational table. -/

section Witnesses

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
    (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))

include hg hr hv

theorem exclude_dTY (dTY : D G r 0 1)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, (z 0).val, 0, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 0 dTY]
  · intros; rfl
  · intros; rfl

theorem exclude_dTA_dYT (dTA : D G r 0 2) (dYT : D G r 1 0)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 1).val, 0, (z 0).val, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 0 dTA]
  · intros; rfl

theorem exclude_dTA_dYA (dTA : D G r 0 2) (dYA : D G r 1 2)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, 0, (z 0).val + (z 1).val, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 0 dTA, ez 1 dYA]
  · intros; rfl

theorem exclude_dYT_dYA (dYT : D G r 1 0) (dYA : D G r 1 2)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 1).val, 0, (z 1).val, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYA]
  · intros; rfl

theorem exclude_dTB_dYB (dTB : D G r 0 3) (dYB : D G r 1 3)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, 0, 0, (z 0).val + (z 1).val] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 0 dTB, ez 1 dYB]

theorem exclude_dYT_dYB (dYT : D G r 1 0) (dYB : D G r 1 3)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 1).val, 0, 0, (z 1).val] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT]
  · intros; rfl
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYB]

theorem exclude_dYA_dYB (dYA : D G r 1 2) (dYB : D G r 1 3)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, 0, (z 1).val, (z 1).val] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYA]
  · intro z h z' h' ez eh; simp [ez 1 dYB]

theorem exclude_dYA_dAT (dYA : D G r 1 2) (dAT : D G r 2 0)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 2).val, 0, (z 1).val, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 2 dAT]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYA]
  · intros; rfl

theorem exclude_dYT_dAY (dYT : D G r 1 0) (dAY : D G r 2 1)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 1).val, (z 2).val, 0, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT]
  · intro z h z' h' ez eh; simp [ez 2 dAY]
  · intros; rfl
  · intros; rfl

theorem exclude_dYB_dAY (dYB : D G r 1 3) (dAY : D G r 2 1)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, (z 2).val, 0, (z 1).val] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 2 dAY]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYB]

theorem exclude_dAT_dAY (dAT : D G r 2 0) (dAY : D G r 2 1)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 2).val, (z 2).val, 0, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 2 dAT]
  · intro z h z' h' ez eh; simp [ez 2 dAY]
  · intros; rfl
  · intros; rfl

theorem exclude_dYB_dAB (dYB : D G r 1 3) (dAB : D G r 2 3)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, 0, 0, (z 1).val + (z 2).val] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYB, ez 2 dAB]

theorem exclude_dYT_dBT (dYT : D G r 1 0) (dBT : D G r 3 0)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 1).val + (z 3).val, 0, 0, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT, ez 3 dBT]
  · intros; rfl
  · intros; rfl
  · intros; rfl

theorem exclude_dTB_dBY (dTB : D G r 0 3) (dBY : D G r 3 1)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, (z 3).val, 0, (z 0).val] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 3 dBY]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 0 dTB]

theorem exclude_dYT_dBY (dYT : D G r 1 0) (dBY : D G r 3 1)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 1).val, (z 3).val, 0, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT]
  · intro z h z' h' ez eh; simp [ez 3 dBY]
  · intros; rfl
  · intros; rfl

theorem exclude_dYA_dBY (dYA : D G r 1 2) (dBY : D G r 3 1)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, (z 3).val, (z 1).val, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 3 dBY]
  · intro z h z' h' ez eh; simp [ez 1 dYA]
  · intros; rfl

theorem exclude_dYA_dBA (dYA : D G r 1 2) (dBA : D G r 3 2)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, 0, (z 1).val + (z 3).val, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYA, ez 3 dBA]
  · intros; rfl

theorem exclude_dTA_fTY (dTA : D G r 0 2) (fTY : Fork G r 0 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fTY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(h 0).val, (h 0).val, (z 0).val, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [ez 0 dTA]
  · intros; rfl

theorem exclude_dTA_fAY (dTA : D G r 0 2) (fAY : Fork G r 2 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![0, (h 0).val, (z 0).val + (h 0).val, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [ez 0 dTA, eh 0 l0]
  · intros; rfl

theorem exclude_dTB_fBY (dTB : D G r 0 3) (fBY : Fork G r 3 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fBY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![0, (h 0).val, 0, (z 0).val + (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 0 dTB, eh 0 l0]

theorem exclude_dYT_fAY (dYT : D G r 1 0) (fAY : Fork G r 2 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(z 1).val, (h 0).val, (h 0).val, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intros; rfl

theorem exclude_dYT_fBT (dYT : D G r 1 0) (fBT : Fork G r 3 0)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fBT
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(z 1).val + (h 0).val, 0, 0, (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT, eh 0 r0]
  · intros; rfl
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 l0]

theorem exclude_dYT_fBY (dYT : D G r 1 0) (fBY : Fork G r 3 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fBY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(z 1).val, (h 0).val, 0, (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 l0]

theorem exclude_dYA_fTY (dYA : D G r 1 2) (fTY : Fork G r 0 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fTY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(h 0).val, (h 0).val, (z 1).val, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [ez 1 dYA]
  · intros; rfl

theorem exclude_dYA_fAT (dYA : D G r 1 2) (fAT : Fork G r 2 0)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAT
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(h 0).val, 0, (z 1).val + (h 0).val, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYA, eh 0 l0]
  · intros; rfl

theorem exclude_dYA_fAB (dYA : D G r 1 2) (fAB : Fork G r 2 3)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAB
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![0, 0, (z 1).val + (h 0).val, (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYA, eh 0 l0]
  · intro z h z' h' ez eh; simp [eh 0 r0]

theorem exclude_dYA_fBY (dYA : D G r 1 2) (fBY : Fork G r 3 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fBY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![0, (h 0).val, (z 1).val, (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [ez 1 dYA]
  · intro z h z' h' ez eh; simp [eh 0 l0]

theorem exclude_dYB_fTY (dYB : D G r 1 3) (fTY : Fork G r 0 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fTY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(h 0).val, (h 0).val, 0, (z 1).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYB]

theorem exclude_dYB_fAY (dYB : D G r 1 3) (fAY : Fork G r 2 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![0, (h 0).val, (h 0).val, (z 1).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intro z h z' h' ez eh; simp [ez 1 dYB]

theorem exclude_dYB_fAB (dYB : D G r 1 3) (fAB : Fork G r 2 3)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAB
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![0, 0, (h 0).val, (z 1).val + (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intro z h z' h' ez eh; simp [ez 1 dYB, eh 0 r0]

theorem exclude_dYB_fBT (dYB : D G r 1 3) (fBT : Fork G r 3 0)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fBT
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(h 0).val, 0, 0, (z 1).val + (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intros; rfl
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYB, eh 0 l0]

theorem exclude_dAT_fAY (dAT : D G r 2 0) (fAY : Fork G r 2 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(z 2).val, (h 0).val, (h 0).val, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 2 dAT]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intros; rfl

theorem exclude_dAY_fAT (dAY : D G r 2 1) (fAT : Fork G r 2 0)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAT
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(h 0).val, (z 2).val, (h 0).val, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [ez 2 dAY]
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intros; rfl

theorem exclude_dAB_fBY (dAB : D G r 2 3) (fBY : Fork G r 3 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fBY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![0, (h 0).val, 0, (z 2).val + (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 2 dAB, eh 0 l0]

theorem exclude_dBT_fTY (dBT : D G r 3 0) (fTY : Fork G r 0 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fTY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(z 3).val + (h 0).val, (h 0).val, 0, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 3 dBT, eh 0 l0]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intros; rfl
  · intros; rfl

theorem exclude_dBA_fAY (dBA : D G r 3 2) (fAY : Fork G r 2 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![0, (h 0).val, (z 3).val + (h 0).val, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [ez 3 dBA, eh 0 l0]
  · intros; rfl

theorem exclude_fAT_fAY (fAT : Fork G r 2 0) (fAY : Fork G r 2 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAT
  obtain ⟨s1, p1, l1, r1⟩ := fAY
  refine exclude hg hr hv (m := 2) ![s0, s1] (fun i _ h =>
    ![(h 0).val, (h 1).val, (h 0).val + (h 1).val, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0, p1]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [eh 1 r1]
  · intro z h z' h' ez eh; simp [eh 0 l0, eh 1 l1]
  · intros; rfl

theorem exclude_fAY_fAB (fAY : Fork G r 2 1) (fAB : Fork G r 2 3)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAY
  obtain ⟨s1, p1, l1, r1⟩ := fAB
  refine exclude hg hr hv (m := 2) ![s0, s1] (fun i _ h =>
    ![0, (h 0).val, (h 0).val + (h 1).val, (h 1).val] i) (by decide +kernel) ?_ ?_
  · simp [p0, p1]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [eh 0 l0, eh 1 l1]
  · intro z h z' h' ez eh; simp [eh 1 r1]

theorem exclude_fTY_fBT (fTY : Fork G r 0 1) (fBT : Fork G r 3 0)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fTY
  obtain ⟨s1, p1, l1, r1⟩ := fBT
  refine exclude hg hr hv (m := 2) ![s0, s1] (fun i _ h =>
    ![(h 0).val + (h 1).val, (h 0).val, 0, (h 1).val] i) (by decide +kernel) ?_ ?_
  · simp [p0, p1]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 l0, eh 1 r1]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 1 l1]

theorem exclude_fAB_fBY (fAB : Fork G r 2 3) (fBY : Fork G r 3 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAB
  obtain ⟨s1, p1, l1, r1⟩ := fBY
  refine exclude hg hr hv (m := 2) ![s0, s1] (fun i _ h =>
    ![0, (h 1).val, (h 0).val, (h 0).val + (h 1).val] i) (by decide +kernel) ?_ ?_
  · simp [p0, p1]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 1 r1]
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intro z h z' h' ez eh; simp [eh 0 r0, eh 1 l1]

theorem exclude_fBT_fBY (fBT : Fork G r 3 0) (fBY : Fork G r 3 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fBT
  obtain ⟨s1, p1, l1, r1⟩ := fBY
  refine exclude hg hr hv (m := 2) ![s0, s1] (fun i _ h =>
    ![(h 0).val, (h 1).val, 0, (h 0).val + (h 1).val] i) (by decide +kernel) ?_ ?_
  · simp [p0, p1]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [eh 1 r1]
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 l0, eh 1 l1]

theorem exclude_dYA_dAB_dBT (dYA : D G r 1 2) (dAB : D G r 2 3) (dBT : D G r 3 0)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 3).val, 0, (z 1).val, (z 2).val] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 3 dBT]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 1 dYA]
  · intro z h z' h' ez eh; simp [ez 2 dAB]

theorem exclude_dAY_dAB_dBT (dAY : D G r 2 1) (dAB : D G r 2 3) (dBT : D G r 3 0)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 3).val, (z 2).val, 0, (z 2).val] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 3 dBT]
  · intro z h z' h' ez eh; simp [ez 2 dAY]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 2 dAB]

theorem exclude_dTA_dAB_dBY (dTA : D G r 0 2) (dAB : D G r 2 3) (dBY : D G r 3 1)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, (z 3).val, (z 0).val, (z 2).val] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 3 dBY]
  · intro z h z' h' ez eh; simp [ez 0 dTA]
  · intro z h z' h' ez eh; simp [ez 2 dAB]

theorem exclude_dAY_dAB_dBY (dAY : D G r 2 1) (dAB : D G r 2 3) (dBY : D G r 3 1)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, (z 2).val + (z 3).val, 0, (z 2).val] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 2 dAY, ez 3 dBY]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 2 dAB]

theorem exclude_dTB_dYT_dBA (dTB : D G r 0 3) (dYT : D G r 1 0) (dBA : D G r 3 2)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 1).val, 0, (z 3).val, (z 0).val] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 3 dBA]
  · intro z h z' h' ez eh; simp [ez 0 dTB]

theorem exclude_dAY_dBT_dBA (dAY : D G r 2 1) (dBT : D G r 3 0) (dBA : D G r 3 2)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![(z 3).val, (z 2).val, (z 3).val, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 3 dBT]
  · intro z h z' h' ez eh; simp [ez 2 dAY]
  · intro z h z' h' ez eh; simp [ez 3 dBA]
  · intros; rfl

theorem exclude_dAY_dBY_dBA (dAY : D G r 2 1) (dBY : D G r 3 1) (dBA : D G r 3 2)  : False := by
  refine exclude hg hr hv (m := 0) ![] (fun i z _ =>
    ![0, (z 2).val + (z 3).val, (z 3).val, 0] i) (by decide +kernel) ?_ ?_
  · exact fun j => Fin.elim0 j
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 2 dAY, ez 3 dBY]
  · intro z h z' h' ez eh; simp [ez 3 dBA]
  · intros; rfl

theorem exclude_dAY_dBT_fAB (dAY : D G r 2 1) (dBT : D G r 3 0) (fAB : Fork G r 2 3)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAB
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(z 3).val, (z 2).val, (h 0).val, (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 3 dBT]
  · intro z h z' h' ez eh; simp [ez 2 dAY]
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intro z h z' h' ez eh; simp [eh 0 r0]

theorem exclude_dAB_dBT_fAY (dAB : D G r 2 3) (dBT : D G r 3 0) (fAY : Fork G r 2 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(z 3).val, (h 0).val, (h 0).val, (z 2).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 3 dBT]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intro z h z' h' ez eh; simp [ez 2 dAB]

theorem exclude_dAY_dBY_fAB (dAY : D G r 2 1) (dBY : D G r 3 1) (fAB : Fork G r 2 3)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAB
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![0, (z 2).val + (z 3).val, (h 0).val, (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 2 dAY, ez 3 dBY]
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intro z h z' h' ez eh; simp [eh 0 r0]

theorem exclude_dAB_dBY_fAY (dAB : D G r 2 3) (dBY : D G r 3 1) (fAY : Fork G r 2 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![0, (z 3).val + (h 0).val, (h 0).val, (z 2).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 3 dBY, eh 0 r0]
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intro z h z' h' ez eh; simp [ez 2 dAB]

theorem exclude_dTB_dBA_fTY (dTB : D G r 0 3) (dBA : D G r 3 2) (fTY : Fork G r 0 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fTY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(h 0).val, (h 0).val, (z 3).val, (z 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 l0]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [ez 3 dBA]
  · intro z h z' h' ez eh; simp [ez 0 dTB]

theorem exclude_dYT_dBA_fAT (dYT : D G r 1 0) (dBA : D G r 3 2) (fAT : Fork G r 2 0)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAT
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(z 1).val + (h 0).val, 0, (z 3).val + (h 0).val, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT, eh 0 r0]
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 3 dBA, eh 0 l0]
  · intros; rfl

theorem exclude_dAY_dBA_fBT (dAY : D G r 2 1) (dBA : D G r 3 2) (fBT : Fork G r 3 0)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fBT
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![(h 0).val, (z 2).val, (z 3).val, (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [ez 2 dAY]
  · intro z h z' h' ez eh; simp [ez 3 dBA]
  · intro z h z' h' ez eh; simp [eh 0 l0]

theorem exclude_dAY_dBA_fBY (dAY : D G r 2 1) (dBA : D G r 3 2) (fBY : Fork G r 3 1)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fBY
  refine exclude hg hr hv (m := 1) ![s0] (fun i z h =>
    ![0, (z 2).val + (h 0).val, (z 3).val, (h 0).val] i) (by decide +kernel) ?_ ?_
  · simp [p0]
  refine four ?_ ?_ ?_ ?_
  · intros; rfl
  · intro z h z' h' ez eh; simp [ez 2 dAY, eh 0 r0]
  · intro z h z' h' ez eh; simp [ez 3 dBA]
  · intro z h z' h' ez eh; simp [eh 0 l0]

theorem exclude_dYT_fAT_fAB (dYT : D G r 1 0) (fAT : Fork G r 2 0) (fAB : Fork G r 2 3)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fAT
  obtain ⟨s1, p1, l1, r1⟩ := fAB
  refine exclude hg hr hv (m := 2) ![s0, s1] (fun i z h =>
    ![(z 1).val + (h 0).val, 0, (h 0).val + (h 1).val, (h 1).val] i) (by decide +kernel) ?_ ?_
  · simp [p0, p1]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [ez 1 dYT, eh 0 r0]
  · intros; rfl
  · intro z h z' h' ez eh; simp [eh 0 l0, eh 1 l1]
  · intro z h z' h' ez eh; simp [eh 1 r1]

theorem exclude_dBA_fTY_fAT (dBA : D G r 3 2) (fTY : Fork G r 0 1) (fAT : Fork G r 2 0)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fTY
  obtain ⟨s1, p1, l1, r1⟩ := fAT
  refine exclude hg hr hv (m := 2) ![s0, s1] (fun i z h =>
    ![(h 0).val + (h 1).val, (h 0).val, (z 3).val + (h 1).val, 0] i) (by decide +kernel) ?_ ?_
  · simp [p0, p1]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 l0, eh 1 r1]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [ez 3 dBA, eh 1 l1]
  · intros; rfl

theorem exclude_fTY_fAT_fAB (fTY : Fork G r 0 1) (fAT : Fork G r 2 0) (fAB : Fork G r 2 3)  : False := by
  obtain ⟨s0, p0, l0, r0⟩ := fTY
  obtain ⟨s1, p1, l1, r1⟩ := fAT
  obtain ⟨s2, p2, l2, r2⟩ := fAB
  refine exclude hg hr hv (m := 3) ![s0, s1, s2] (fun i _ h =>
    ![(h 0).val + (h 1).val, (h 0).val, (h 1).val + (h 2).val, (h 2).val] i) (by decide +kernel) ?_ ?_
  · simp [Fin.forall_fin_succ, p0, p1, p2]
  refine four ?_ ?_ ?_ ?_
  · intro z h z' h' ez eh; simp [eh 0 l0, eh 1 r1]
  · intro z h z' h' ez eh; simp [eh 0 r0]
  · intro z h z' h' ez eh; simp [eh 1 l1, eh 2 l2]
  · intro z h z' h' ez eh; simp [eh 2 r2]

end Witnesses

/- Instantiations of the cut lemmas. The four digits of each label vector
refer to T,Y,A,B respectively. A leading u in a query cuts outputs of T. -/

section Separations

set_option maxHeartbeats 1000000

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} (hr : Function.Injective r)

theorem noFork_symm {i j : R} (h : ¬ Fork G r i j) : ¬ Fork G r j i := fun e => h e.flip

include hr

theorem sepAB_0012
    (dAB : ¬ D G r 2 3) (dBA : ¬ D G r 3 2) (dTA : ¬ D G r 0 2)
    (dTB : ¬ D G r 0 3) (dYA : ¬ D G r 1 2) (dYB : ¬ D G r 1 3)
    (fAB : ¬ Fork G r 2 3)
    : DSep G {r 2} {r 3} ∅ := by
  have h := cut (G := G) hr ![0, 0, 1, 2] 2 3 ∅ ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAB, dBA, dTA, dTB, dYA, dYB])
    (by simp [R, Fin.forall_fin_succ, fAB, noFork_symm fAB])
  simpa using h

theorem sepABT_2012
    (dAB : ¬ D G r 2 3) (dAT : ¬ D G r 2 0) (dBA : ¬ D G r 3 2)
    (dYA : ¬ D G r 1 2) (dYB : ¬ D G r 1 3) (dYT : ¬ D G r 1 0)
    (fAB : ¬ Fork G r 2 3) (fAT : ¬ Fork G r 2 0)
    : DSep G {r 2} {r 3} {r 0} := by
  have h := cut (G := G) hr ![2, 0, 1, 2] 2 3 {0} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAB, dAT, dBA, dYA, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAB, fAT, noFork_symm fAB, noFork_symm fAT])
  simpa using h

theorem sepTA_1020
    (dAT : ¬ D G r 2 0) (dBA : ¬ D G r 3 2) (dBT : ¬ D G r 3 0)
    (dTA : ¬ D G r 0 2) (dYA : ¬ D G r 1 2) (dYT : ¬ D G r 1 0)
    (fAT : ¬ Fork G r 2 0)
    : DSep G {r 0} {r 2} ∅ := by
  have h := cut (G := G) hr ![1, 0, 2, 0] 0 2 ∅ ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAT, dBA, dBT, dTA, dYA, dYT])
    (by simp [R, Fin.forall_fin_succ, fAT, noFork_symm fAT])
  simpa using h

theorem sepTA_1021
    (dAB : ¬ D G r 2 3) (dAT : ¬ D G r 2 0) (dBA : ¬ D G r 3 2)
    (dTA : ¬ D G r 0 2) (dYA : ¬ D G r 1 2) (dYB : ¬ D G r 1 3)
    (dYT : ¬ D G r 1 0) (fAB : ¬ Fork G r 2 3) (fAT : ¬ Fork G r 2 0)
    : DSep G {r 0} {r 2} ∅ := by
  have h := cut (G := G) hr ![1, 0, 2, 1] 0 2 ∅ ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAB, dAT, dBA, dTA, dYA, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAB, fAT, noFork_symm fAB, noFork_symm fAT])
  simpa using h

theorem sepTA_1022
    (dAT : ¬ D G r 2 0) (dBT : ¬ D G r 3 0) (dTA : ¬ D G r 0 2)
    (dTB : ¬ D G r 0 3) (dYA : ¬ D G r 1 2) (dYB : ¬ D G r 1 3)
    (dYT : ¬ D G r 1 0) (fAT : ¬ Fork G r 2 0) (fBT : ¬ Fork G r 3 0)
    : DSep G {r 0} {r 2} ∅ := by
  have h := cut (G := G) hr ![1, 0, 2, 2] 0 2 ∅ ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAT, dBT, dTA, dTB, dYA, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAT, fBT, noFork_symm fAT, noFork_symm fBT])
  simpa using h

theorem sepTA_1220
    (dAT : ¬ D G r 2 0) (dBA : ¬ D G r 3 2) (dBT : ¬ D G r 3 0)
    (dBY : ¬ D G r 3 1) (dTA : ¬ D G r 0 2) (dTY : ¬ D G r 0 1)
    (dYT : ¬ D G r 1 0) (fAT : ¬ Fork G r 2 0) (fTY : ¬ Fork G r 0 1)
    : DSep G {r 0} {r 2} ∅ := by
  have h := cut (G := G) hr ![1, 2, 2, 0] 0 2 ∅ ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAT, dBA, dBT, dBY, dTA, dTY, dYT])
    (by simp [R, Fin.forall_fin_succ, fAT, fTY, noFork_symm fAT, noFork_symm fTY])
  simpa using h

theorem sepTA_1221
    (dAB : ¬ D G r 2 3) (dAT : ¬ D G r 2 0) (dBA : ¬ D G r 3 2)
    (dBY : ¬ D G r 3 1) (dTA : ¬ D G r 0 2) (dTY : ¬ D G r 0 1)
    (dYB : ¬ D G r 1 3) (dYT : ¬ D G r 1 0) (fAB : ¬ Fork G r 2 3)
    (fAT : ¬ Fork G r 2 0) (fBY : ¬ Fork G r 3 1) (fTY : ¬ Fork G r 0 1)
    : DSep G {r 0} {r 2} ∅ := by
  have h := cut (G := G) hr ![1, 2, 2, 1] 0 2 ∅ ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAB, dAT, dBA, dBY, dTA, dTY, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAB, fAT, fBY, fTY, noFork_symm fAB, noFork_symm fAT, noFork_symm fBY, noFork_symm fTY])
  simpa using h

theorem sepTBA_1012
    (dBA : ¬ D G r 3 2) (dBT : ¬ D G r 3 0) (dTB : ¬ D G r 0 3)
    (dYA : ¬ D G r 1 2) (dYB : ¬ D G r 1 3) (dYT : ¬ D G r 1 0)
    (fAB : ¬ Fork G r 2 3) (fBT : ¬ Fork G r 3 0)
    : DSep G {r 0} {r 3} {r 2} := by
  have h := cut (G := G) hr ![1, 0, 1, 2] 0 3 {2} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dBA, dBT, dTB, dYA, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAB, fBT, noFork_symm fAB, noFork_symm fBT])
  simpa using h

theorem sepTBA_1022
    (dBT : ¬ D G r 3 0) (dTA : ¬ D G r 0 2) (dTB : ¬ D G r 0 3)
    (dYA : ¬ D G r 1 2) (dYB : ¬ D G r 1 3) (dYT : ¬ D G r 1 0)
    (fAT : ¬ Fork G r 2 0) (fBT : ¬ Fork G r 3 0)
    : DSep G {r 0} {r 3} {r 2} := by
  have h := cut (G := G) hr ![1, 0, 2, 2] 0 3 {2} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dBT, dTA, dTB, dYA, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAT, fBT, noFork_symm fAT, noFork_symm fBT])
  simpa using h

theorem sepYA_0120
    (dAY : ¬ D G r 2 1) (dBA : ¬ D G r 3 2) (dBY : ¬ D G r 3 1)
    (dTA : ¬ D G r 0 2) (dTY : ¬ D G r 0 1) (dYA : ¬ D G r 1 2)
    (fAY : ¬ Fork G r 2 1)
    : DSep G {r 1} {r 2} ∅ := by
  have h := cut (G := G) hr ![0, 1, 2, 0] 1 2 ∅ ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAY, dBA, dBY, dTA, dTY, dYA])
    (by simp [R, Fin.forall_fin_succ, fAY, noFork_symm fAY])
  simpa using h

theorem sepYA_0122
    (dAY : ¬ D G r 2 1) (dBY : ¬ D G r 3 1) (dTA : ¬ D G r 0 2)
    (dTB : ¬ D G r 0 3) (dTY : ¬ D G r 0 1) (dYA : ¬ D G r 1 2)
    (dYB : ¬ D G r 1 3) (fAY : ¬ Fork G r 2 1) (fBY : ¬ Fork G r 3 1)
    : DSep G {r 1} {r 2} ∅ := by
  have h := cut (G := G) hr ![0, 1, 2, 2] 1 2 ∅ ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAY, dBY, dTA, dTB, dTY, dYA, dYB])
    (by simp [R, Fin.forall_fin_succ, fAY, fBY, noFork_symm fAY, noFork_symm fBY])
  simpa using h

theorem sepYA_2122
    (dAY : ¬ D G r 2 1) (dBY : ¬ D G r 3 1) (dTY : ¬ D G r 0 1)
    (dYA : ¬ D G r 1 2) (dYB : ¬ D G r 1 3) (dYT : ¬ D G r 1 0)
    (fAY : ¬ Fork G r 2 1) (fBY : ¬ Fork G r 3 1) (fTY : ¬ Fork G r 0 1)
    : DSep G {r 1} {r 2} ∅ := by
  have h := cut (G := G) hr ![2, 1, 2, 2] 1 2 ∅ ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAY, dBY, dTY, dYA, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAY, fBY, fTY, noFork_symm fAY, noFork_symm fBY, noFork_symm fTY])
  simpa using h

theorem sepYAB_0121
    (dAB : ¬ D G r 2 3) (dAY : ¬ D G r 2 1) (dTA : ¬ D G r 0 2)
    (dTB : ¬ D G r 0 3) (dTY : ¬ D G r 0 1) (dYA : ¬ D G r 1 2)
    (fAB : ¬ Fork G r 2 3) (fAY : ¬ Fork G r 2 1)
    : DSep G {r 1} {r 2} {r 3} := by
  have h := cut (G := G) hr ![0, 1, 2, 1] 1 2 {3} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAB, dAY, dTA, dTB, dTY, dYA])
    (by simp [R, Fin.forall_fin_succ, fAB, fAY, noFork_symm fAB, noFork_symm fAY])
  simpa using h

theorem sepYAB_0122
    (dAY : ¬ D G r 2 1) (dTA : ¬ D G r 0 2) (dTB : ¬ D G r 0 3)
    (dTY : ¬ D G r 0 1) (dYA : ¬ D G r 1 2) (dYB : ¬ D G r 1 3)
    (fAY : ¬ Fork G r 2 1) (fBY : ¬ Fork G r 3 1)
    : DSep G {r 1} {r 2} {r 3} := by
  have h := cut (G := G) hr ![0, 1, 2, 2] 1 2 {3} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAY, dTA, dTB, dTY, dYA, dYB])
    (by simp [R, Fin.forall_fin_succ, fAY, fBY, noFork_symm fAY, noFork_symm fBY])
  simpa using h

theorem sepYAB_2121
    (dAB : ¬ D G r 2 3) (dAY : ¬ D G r 2 1) (dTB : ¬ D G r 0 3)
    (dTY : ¬ D G r 0 1) (dYA : ¬ D G r 1 2) (dYT : ¬ D G r 1 0)
    (fAB : ¬ Fork G r 2 3) (fAY : ¬ Fork G r 2 1) (fBT : ¬ Fork G r 3 0)
    (fTY : ¬ Fork G r 0 1)
    : DSep G {r 1} {r 2} {r 3} := by
  have h := cut (G := G) hr ![2, 1, 2, 1] 1 2 {3} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAB, dAY, dTB, dTY, dYA, dYT])
    (by simp [R, Fin.forall_fin_succ, fAB, fAY, fBT, fTY, noFork_symm fAB, noFork_symm fAY, noFork_symm fBT, noFork_symm fTY])
  simpa using h

theorem sepYAB_2122
    (dAY : ¬ D G r 2 1) (dTY : ¬ D G r 0 1) (dYA : ¬ D G r 1 2)
    (dYB : ¬ D G r 1 3) (dYT : ¬ D G r 1 0) (fAY : ¬ Fork G r 2 1)
    (fBY : ¬ Fork G r 3 1) (fTY : ¬ Fork G r 0 1)
    : DSep G {r 1} {r 2} {r 3} := by
  have h := cut (G := G) hr ![2, 1, 2, 2] 1 2 {3} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAY, dTY, dYA, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAY, fBY, fTY, noFork_symm fAY, noFork_symm fBY, noFork_symm fTY])
  simpa using h

theorem sepYBAT_1112
    (dBA : ¬ D G r 3 2) (dBT : ¬ D G r 3 0) (dBY : ¬ D G r 3 1)
    (dYB : ¬ D G r 1 3) (fAB : ¬ Fork G r 2 3) (fBT : ¬ Fork G r 3 0)
    (fBY : ¬ Fork G r 3 1)
    : DSep G {r 1} {r 3} {r 2,r 0} := by
  have h := cut (G := G) hr ![1, 1, 1, 2] 1 3 {2,0} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dBA, dBT, dBY, dYB])
    (by simp [R, Fin.forall_fin_succ, fAB, fBT, fBY, noFork_symm fAB, noFork_symm fBT, noFork_symm fBY])
  simpa using h

theorem sepYBAT_1122
    (dBT : ¬ D G r 3 0) (dBY : ¬ D G r 3 1) (dYA : ¬ D G r 1 2)
    (dYB : ¬ D G r 1 3) (fAT : ¬ Fork G r 2 0) (fAY : ¬ Fork G r 2 1)
    (fBT : ¬ Fork G r 3 0) (fBY : ¬ Fork G r 3 1)
    : DSep G {r 1} {r 3} {r 2,r 0} := by
  have h := cut (G := G) hr ![1, 1, 2, 2] 1 3 {2,0} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dBT, dBY, dYA, dYB])
    (by simp [R, Fin.forall_fin_succ, fAT, fAY, fBT, fBY, noFork_symm fAT, noFork_symm fAY, noFork_symm fBT, noFork_symm fBY])
  simpa using h

theorem sepYBAT_2112
    (dBA : ¬ D G r 3 2) (dBY : ¬ D G r 3 1) (dYB : ¬ D G r 1 3)
    (dYT : ¬ D G r 1 0) (fAB : ¬ Fork G r 2 3) (fAT : ¬ Fork G r 2 0)
    (fBY : ¬ Fork G r 3 1) (fTY : ¬ Fork G r 0 1)
    : DSep G {r 1} {r 3} {r 2,r 0} := by
  have h := cut (G := G) hr ![2, 1, 1, 2] 1 3 {2,0} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dBA, dBY, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAB, fAT, fBY, fTY, noFork_symm fAB, noFork_symm fAT, noFork_symm fBY, noFork_symm fTY])
  simpa using h

theorem sepYBAT_2122
    (dBY : ¬ D G r 3 1) (dYA : ¬ D G r 1 2) (dYB : ¬ D G r 1 3)
    (dYT : ¬ D G r 1 0) (fAY : ¬ Fork G r 2 1) (fBY : ¬ Fork G r 3 1)
    (fTY : ¬ Fork G r 0 1)
    : DSep G {r 1} {r 3} {r 2,r 0} := by
  have h := cut (G := G) hr ![2, 1, 2, 2] 1 3 {2,0} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dBY, dYA, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAY, fBY, fTY, noFork_symm fAY, noFork_symm fBY, noFork_symm fTY])
  simpa using h

theorem sepYTA_2120
    (dBA : ¬ D G r 3 2) (dBT : ¬ D G r 3 0) (dBY : ¬ D G r 3 1)
    (dTY : ¬ D G r 0 1) (dYA : ¬ D G r 1 2) (dYT : ¬ D G r 1 0)
    (fAY : ¬ Fork G r 2 1) (fTY : ¬ Fork G r 0 1)
    : DSep G {r 1} {r 0} {r 2} := by
  have h := cut (G := G) hr ![2, 1, 2, 0] 1 0 {2} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dBA, dBT, dBY, dTY, dYA, dYT])
    (by simp [R, Fin.forall_fin_succ, fAY, fTY, noFork_symm fAY, noFork_symm fTY])
  simpa using h

theorem sepYTA_2122
    (dBY : ¬ D G r 3 1) (dTY : ¬ D G r 0 1) (dYA : ¬ D G r 1 2)
    (dYB : ¬ D G r 1 3) (dYT : ¬ D G r 1 0) (fAY : ¬ Fork G r 2 1)
    (fBY : ¬ Fork G r 3 1) (fTY : ¬ Fork G r 0 1)
    : DSep G {r 1} {r 0} {r 2} := by
  have h := cut (G := G) hr ![2, 1, 2, 2] 1 0 {2} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dBY, dTY, dYA, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAY, fBY, fTY, noFork_symm fAY, noFork_symm fBY, noFork_symm fTY])
  simpa using h

theorem sepYTAB_2111
    (dTA : ¬ D G r 0 2) (dTB : ¬ D G r 0 3) (dTY : ¬ D G r 0 1)
    (dYT : ¬ D G r 1 0) (fAT : ¬ Fork G r 2 0) (fBT : ¬ Fork G r 3 0)
    (fTY : ¬ Fork G r 0 1)
    : DSep G {r 1} {r 0} {r 2,r 3} := by
  have h := cut (G := G) hr ![2, 1, 1, 1] 1 0 {2,3} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dTA, dTB, dTY, dYT])
    (by simp [R, Fin.forall_fin_succ, fAT, fBT, fTY, noFork_symm fAT, noFork_symm fBT, noFork_symm fTY])
  simpa using h

theorem sepYTAB_2112
    (dTA : ¬ D G r 0 2) (dTY : ¬ D G r 0 1) (dYB : ¬ D G r 1 3)
    (dYT : ¬ D G r 1 0) (fAB : ¬ Fork G r 2 3) (fAT : ¬ Fork G r 2 0)
    (fBY : ¬ Fork G r 3 1) (fTY : ¬ Fork G r 0 1)
    : DSep G {r 1} {r 0} {r 2,r 3} := by
  have h := cut (G := G) hr ![2, 1, 1, 2] 1 0 {2,3} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dTA, dTY, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAB, fAT, fBY, fTY, noFork_symm fAB, noFork_symm fAT, noFork_symm fBY, noFork_symm fTY])
  simpa using h

theorem sepYTAB_2121
    (dTB : ¬ D G r 0 3) (dTY : ¬ D G r 0 1) (dYA : ¬ D G r 1 2)
    (dYT : ¬ D G r 1 0) (fAB : ¬ Fork G r 2 3) (fAY : ¬ Fork G r 2 1)
    (fBT : ¬ Fork G r 3 0) (fTY : ¬ Fork G r 0 1)
    : DSep G {r 1} {r 0} {r 2,r 3} := by
  have h := cut (G := G) hr ![2, 1, 2, 1] 1 0 {2,3} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dTB, dTY, dYA, dYT])
    (by simp [R, Fin.forall_fin_succ, fAB, fAY, fBT, fTY, noFork_symm fAB, noFork_symm fAY, noFork_symm fBT, noFork_symm fTY])
  simpa using h

theorem sepYTAB_2122
    (dTY : ¬ D G r 0 1) (dYA : ¬ D G r 1 2) (dYB : ¬ D G r 1 3)
    (dYT : ¬ D G r 1 0) (fAY : ¬ Fork G r 2 1) (fBY : ¬ Fork G r 3 1)
    (fTY : ¬ Fork G r 0 1)
    : DSep G {r 1} {r 0} {r 2,r 3} := by
  have h := cut (G := G) hr ![2, 1, 2, 2] 1 0 {2,3} ∅
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dTY, dYA, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAY, fBY, fTY, noFork_symm fAY, noFork_symm fBY, noFork_symm fTY])
  simpa using h

theorem sep_B_0001
    (dAB : ¬ D G r 2 3) (dTB : ¬ D G r 0 3) (dYB : ¬ D G r 1 3)
    : r 0 ∉ ancestors G {r 3} := by
  apply noanc hr ![0, 0, 0, 1] 0 3 (by decide) (by decide)
  simp [R, Fin.forall_fin_succ, dAB, dTB, dYB]

theorem sep_Y_0100
    (dAY : ¬ D G r 2 1) (dBY : ¬ D G r 3 1) (dTY : ¬ D G r 0 1)
    : r 0 ∉ ancestors G {r 1} := by
  apply noanc hr ![0, 1, 0, 0] 0 1 (by decide) (by decide)
  simp [R, Fin.forall_fin_succ, dAY, dBY, dTY]

theorem sep_Y_0101
    (dAB : ¬ D G r 2 3) (dAY : ¬ D G r 2 1) (dTB : ¬ D G r 0 3)
    (dTY : ¬ D G r 0 1)
    : r 0 ∉ ancestors G {r 1} := by
  apply noanc hr ![0, 1, 0, 1] 0 1 (by decide) (by decide)
  simp [R, Fin.forall_fin_succ, dAB, dAY, dTB, dTY]

theorem sep_Y_0110
    (dBA : ¬ D G r 3 2) (dBY : ¬ D G r 3 1) (dTA : ¬ D G r 0 2)
    (dTY : ¬ D G r 0 1)
    : r 0 ∉ ancestors G {r 1} := by
  apply noanc hr ![0, 1, 1, 0] 0 1 (by decide) (by decide)
  simp [R, Fin.forall_fin_succ, dBA, dBY, dTA, dTY]

theorem sep_Y_0111
    (dTA : ¬ D G r 0 2) (dTB : ¬ D G r 0 3) (dTY : ¬ D G r 0 1)
    : r 0 ∉ ancestors G {r 1} := by
  apply noanc hr ![0, 1, 1, 1] 0 1 (by decide) (by decide)
  simp [R, Fin.forall_fin_succ, dTA, dTB, dTY]

theorem sepuYT_2110
    (dAT : ¬ D G r 2 0) (dBA : ¬ D G r 3 2) (dBT : ¬ D G r 3 0)
    (dBY : ¬ D G r 3 1) (dYT : ¬ D G r 1 0) (fAT : ¬ Fork G r 2 0)
    (fTY : ¬ Fork G r 0 1)
    : DSep (under G {r 0}) {r 1} {r 0} ∅ := by
  have h := cut (G := G) hr ![2, 1, 1, 0] 1 0 ∅ {0}
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAT, dBA, dBT, dBY, dYT])
    (by simp [R, Fin.forall_fin_succ, fAT, fTY, noFork_symm fAT, noFork_symm fTY])
  simpa using h

theorem sepuYT_2111
    (dAT : ¬ D G r 2 0) (dBT : ¬ D G r 3 0) (dYT : ¬ D G r 1 0)
    (fAT : ¬ Fork G r 2 0) (fBT : ¬ Fork G r 3 0) (fTY : ¬ Fork G r 0 1)
    : DSep (under G {r 0}) {r 1} {r 0} ∅ := by
  have h := cut (G := G) hr ![2, 1, 1, 1] 1 0 ∅ {0}
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAT, dBT, dYT])
    (by simp [R, Fin.forall_fin_succ, fAT, fBT, fTY, noFork_symm fAT, noFork_symm fBT, noFork_symm fTY])
  simpa using h

theorem sepuYT_2112
    (dAB : ¬ D G r 2 3) (dAT : ¬ D G r 2 0) (dBA : ¬ D G r 3 2)
    (dBY : ¬ D G r 3 1) (dYB : ¬ D G r 1 3) (dYT : ¬ D G r 1 0)
    (fAB : ¬ Fork G r 2 3) (fAT : ¬ Fork G r 2 0) (fBY : ¬ Fork G r 3 1)
    (fTY : ¬ Fork G r 0 1)
    : DSep (under G {r 0}) {r 1} {r 0} ∅ := by
  have h := cut (G := G) hr ![2, 1, 1, 2] 1 0 ∅ {0}
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAB, dAT, dBA, dBY, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAB, fAT, fBY, fTY, noFork_symm fAB, noFork_symm fAT, noFork_symm fBY, noFork_symm fTY])
  simpa using h

theorem sepuYTB_2111
    (dAT : ¬ D G r 2 0) (dYT : ¬ D G r 1 0) (fAT : ¬ Fork G r 2 0)
    (fBT : ¬ Fork G r 3 0) (fTY : ¬ Fork G r 0 1)
    : DSep (under G {r 0}) {r 1} {r 0} {r 3} := by
  have h := cut (G := G) hr ![2, 1, 1, 1] 1 0 {3} {0}
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAT, dYT])
    (by simp [R, Fin.forall_fin_succ, fAT, fBT, fTY, noFork_symm fAT, noFork_symm fBT, noFork_symm fTY])
  simpa using h

theorem sepuYTB_2112
    (dAB : ¬ D G r 2 3) (dAT : ¬ D G r 2 0) (dYB : ¬ D G r 1 3)
    (dYT : ¬ D G r 1 0) (fAB : ¬ Fork G r 2 3) (fAT : ¬ Fork G r 2 0)
    (fBY : ¬ Fork G r 3 1) (fTY : ¬ Fork G r 0 1)
    : DSep (under G {r 0}) {r 1} {r 0} {r 3} := by
  have h := cut (G := G) hr ![2, 1, 1, 2] 1 0 {3} {0}
    (by decide) (by decide) (by decide)
    (by simp [R, Fin.forall_fin_succ, dAB, dAT, dYB, dYT])
    (by simp [R, Fin.forall_fin_succ, fAB, fAT, fBY, fTY, noFork_symm fAB, noFork_symm fAT, noFork_symm fBY, noFork_symm fTY])
  simpa using h

end Separations

/- Split on path facts, propagating the exclusions from validity. Each
branch ends with explicit certificates for one of the four alternatives. -/

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  simp [C,Crit.Holds,Mut.graph]
  have ndTY : ¬ D G r 0 1 := fun e => exclude_dTY hg hr hv e
  by_cases dYA : D G r 1 2
  · have ndTA : ¬ D G r 0 2 := fun e => exclude_dTA_dYA hg hr hv e dYA
    have ndYT : ¬ D G r 1 0 := fun e => exclude_dYT_dYA hg hr hv e dYA
    have ndYB : ¬ D G r 1 3 := fun e => exclude_dYA_dYB hg hr hv dYA e
    have ndAT : ¬ D G r 2 0 := fun e => exclude_dYA_dAT hg hr hv dYA e
    have ndBY : ¬ D G r 3 1 := fun e => exclude_dYA_dBY hg hr hv dYA e
    have ndBA : ¬ D G r 3 2 := fun e => exclude_dYA_dBA hg hr hv dYA e
    have nfTY : ¬ Fork G r 0 1 := fun e => exclude_dYA_fTY hg hr hv dYA e
    have nfAT : ¬ Fork G r 2 0 := fun e => exclude_dYA_fAT hg hr hv dYA e
    have nfAB : ¬ Fork G r 2 3 := fun e => exclude_dYA_fAB hg hr hv dYA e
    have nfBY : ¬ Fork G r 3 1 := fun e => exclude_dYA_fBY hg hr hv dYA e
    by_cases dAB : D G r 2 3
    · have ndBT : ¬ D G r 3 0 := fun e => exclude_dYA_dAB_dBT hg hr hv dYA dAB e
      exact .inl (⟨sepYBAT_2112 hr ndBA ndBY ndYB ndYT nfAB nfAT nfBY nfTY,
        sep_Y_0110 hr ndBA ndBY ndTA ndTY,
        .inl (sepTA_1220 hr ndAT ndBA ndBT ndBY ndTA ndTY ndYT nfAT nfTY)⟩)
    · have ndAB := dAB
      exact .inl (⟨sepYBAT_2112 hr ndBA ndBY ndYB ndYT nfAB nfAT nfBY nfTY,
        sep_Y_0110 hr ndBA ndBY ndTA ndTY,
        .inl (sepTA_1221 hr ndAB ndAT ndBA ndBY ndTA ndTY ndYB ndYT nfAB nfAT nfBY nfTY)⟩)
  · have ndYA := dYA
    by_cases dYT : D G r 1 0
    · have ndTA : ¬ D G r 0 2 := fun e => exclude_dTA_dYT hg hr hv e dYT
      have ndYB : ¬ D G r 1 3 := fun e => exclude_dYT_dYB hg hr hv dYT e
      have ndAY : ¬ D G r 2 1 := fun e => exclude_dYT_dAY hg hr hv dYT e
      have ndBT : ¬ D G r 3 0 := fun e => exclude_dYT_dBT hg hr hv dYT e
      have ndBY : ¬ D G r 3 1 := fun e => exclude_dYT_dBY hg hr hv dYT e
      have nfAY : ¬ Fork G r 2 1 := fun e => exclude_dYT_fAY hg hr hv dYT e
      have nfBT : ¬ Fork G r 3 0 := fun e => exclude_dYT_fBT hg hr hv dYT e
      have nfBY : ¬ Fork G r 3 1 := fun e => exclude_dYT_fBY hg hr hv dYT e
      by_cases dBA : D G r 3 2
      · have ndTB : ¬ D G r 0 3 := fun e => exclude_dTB_dYT_dBA hg hr hv e dYT dBA
        have nfAT : ¬ Fork G r 2 0 := fun e => exclude_dYT_dBA_fAT hg hr hv dYT dBA e
        exact .inl (⟨sepYBAT_1122 hr ndBT ndBY ndYA ndYB nfAT nfAY nfBT nfBY,
          sep_Y_0100 hr ndAY ndBY ndTY,
          .inr (sepYA_0122 hr ndAY ndBY ndTA ndTB ndTY ndYA ndYB nfAY nfBY)⟩)
      · have ndBA := dBA
        by_cases fAB : Fork G r 2 3
        · have nfAT : ¬ Fork G r 2 0 := fun e => exclude_dYT_fAT_fAB hg hr hv dYT e fAB
          exact .inl (⟨sepYBAT_1122 hr ndBT ndBY ndYA ndYB nfAT nfAY nfBT nfBY,
            sep_Y_0100 hr ndAY ndBY ndTY,
            .inr (sepYA_0120 hr ndAY ndBA ndBY ndTA ndTY ndYA nfAY)⟩)
        · have nfAB := fAB
          exact .inl (⟨sepYBAT_1112 hr ndBA ndBT ndBY ndYB nfAB nfBT nfBY,
            sep_Y_0100 hr ndAY ndBY ndTY,
            .inr (sepYA_0120 hr ndAY ndBA ndBY ndTA ndTY ndYA nfAY)⟩)
    · have ndYT := dYT
      by_cases dAY : D G r 2 1
      · have ndYB : ¬ D G r 1 3 := fun e => exclude_dYB_dAY hg hr hv e dAY
        have ndAT : ¬ D G r 2 0 := fun e => exclude_dAT_dAY hg hr hv e dAY
        have nfAT : ¬ Fork G r 2 0 := fun e => exclude_dAY_fAT hg hr hv dAY e
        by_cases dBA : D G r 3 2
        · have nfAY : ¬ Fork G r 2 1 := fun e => exclude_dBA_fAY hg hr hv dBA e
          have ndBT : ¬ D G r 3 0 := fun e => exclude_dAY_dBT_dBA hg hr hv dAY e dBA
          have ndBY : ¬ D G r 3 1 := fun e => exclude_dAY_dBY_dBA hg hr hv dAY e dBA
          have nfBT : ¬ Fork G r 3 0 := fun e => exclude_dAY_dBA_fBT hg hr hv dAY dBA e
          have nfBY : ¬ Fork G r 3 1 := fun e => exclude_dAY_dBA_fBY hg hr hv dAY dBA e
          by_cases fTY : Fork G r 0 1
          · have ndTA : ¬ D G r 0 2 := fun e => exclude_dTA_fTY hg hr hv e fTY
            have ndTB : ¬ D G r 0 3 := fun e => exclude_dTB_dBA_fTY hg hr hv e dBA fTY
            exact .inl (⟨sepYBAT_1122 hr ndBT ndBY ndYA ndYB nfAT nfAY nfBT nfBY,
              sep_Y_0111 hr ndTA ndTB ndTY,
              .inl (sepTA_1022 hr ndAT ndBT ndTA ndTB ndYA ndYB ndYT nfAT nfBT)⟩)
          · have nfTY := fTY
            exact .inr (.inl (⟨sepYBAT_1122 hr ndBT ndBY ndYA ndYB nfAT nfAY nfBT nfBY,
              sepYTA_2122 hr ndBY ndTY ndYA ndYB ndYT nfAY nfBY nfTY,
              sepuYT_2111 hr ndAT ndBT ndYT nfAT nfBT nfTY⟩))
        · have ndBA := dBA
          by_cases dAB : D G r 2 3
          · have nfBY : ¬ Fork G r 3 1 := fun e => exclude_dAB_fBY hg hr hv dAB e
            have ndBT : ¬ D G r 3 0 := fun e => exclude_dAY_dAB_dBT hg hr hv dAY dAB e
            have ndBY : ¬ D G r 3 1 := fun e => exclude_dAY_dAB_dBY hg hr hv dAY dAB e
            by_cases dTA : D G r 0 2
            · have nfTY : ¬ Fork G r 0 1 := fun e => exclude_dTA_fTY hg hr hv dTA e
              have nfAY : ¬ Fork G r 2 1 := fun e => exclude_dTA_fAY hg hr hv dTA e
              exact .inr (.inl (⟨sepYBAT_2122 hr ndBY ndYA ndYB ndYT nfAY nfBY nfTY,
                sepYTA_2120 hr ndBA ndBT ndBY ndTY ndYA ndYT nfAY nfTY,
                sepuYT_2110 hr ndAT ndBA ndBT ndBY ndYT nfAT nfTY⟩))
            · have ndTA := dTA
              by_cases fAB : Fork G r 2 3
              · have nfAY : ¬ Fork G r 2 1 := fun e => exclude_fAY_fAB hg hr hv e fAB
                by_cases fBT : Fork G r 3 0
                · have nfTY : ¬ Fork G r 0 1 := fun e => exclude_fTY_fBT hg hr hv e fBT
                  exact .inl (⟨sepYBAT_2122 hr ndBY ndYA ndYB ndYT nfAY nfBY nfTY,
                    sep_Y_0110 hr ndBA ndBY ndTA ndTY,
                    .inl (sepTA_1020 hr ndAT ndBA ndBT ndTA ndYA ndYT nfAT)⟩)
                · have nfBT := fBT
                  exact .inl (⟨sepYBAT_1122 hr ndBT ndBY ndYA ndYB nfAT nfAY nfBT nfBY,
                    sep_Y_0110 hr ndBA ndBY ndTA ndTY,
                    .inl (sepTA_1020 hr ndAT ndBA ndBT ndTA ndYA ndYT nfAT)⟩)
              · have nfAB := fAB
                by_cases fBT : Fork G r 3 0
                · have nfTY : ¬ Fork G r 0 1 := fun e => exclude_fTY_fBT hg hr hv e fBT
                  exact .inl (⟨sepYBAT_2112 hr ndBA ndBY ndYB ndYT nfAB nfAT nfBY nfTY,
                    sep_Y_0110 hr ndBA ndBY ndTA ndTY,
                    .inl (sepTA_1020 hr ndAT ndBA ndBT ndTA ndYA ndYT nfAT)⟩)
                · have nfBT := fBT
                  exact .inl (⟨sepYBAT_1112 hr ndBA ndBT ndBY ndYB nfAB nfBT nfBY,
                    sep_Y_0110 hr ndBA ndBY ndTA ndTY,
                    .inl (sepTA_1020 hr ndAT ndBA ndBT ndTA ndYA ndYT nfAT)⟩)
          · have ndAB := dAB
            by_cases fAB : Fork G r 2 3
            · have nfAY : ¬ Fork G r 2 1 := fun e => exclude_fAY_fAB hg hr hv e fAB
              have nfBY : ¬ Fork G r 3 1 := fun e => exclude_fAB_fBY hg hr hv fAB e
              have ndBT : ¬ D G r 3 0 := fun e => exclude_dAY_dBT_fAB hg hr hv dAY e fAB
              have ndBY : ¬ D G r 3 1 := fun e => exclude_dAY_dBY_fAB hg hr hv dAY e fAB
              by_cases fTY : Fork G r 0 1
              · have ndTA : ¬ D G r 0 2 := fun e => exclude_dTA_fTY hg hr hv e fTY
                have nfBT : ¬ Fork G r 3 0 := fun e => exclude_fTY_fBT hg hr hv fTY e
                exact .inl (⟨sepYBAT_1122 hr ndBT ndBY ndYA ndYB nfAT nfAY nfBT nfBY,
                  sep_Y_0110 hr ndBA ndBY ndTA ndTY,
                  .inl (sepTA_1020 hr ndAT ndBA ndBT ndTA ndYA ndYT nfAT)⟩)
              · have nfTY := fTY
                exact .inr (.inl (⟨sepYBAT_2122 hr ndBY ndYA ndYB ndYT nfAY nfBY nfTY,
                  sepYTA_2120 hr ndBA ndBT ndBY ndTY ndYA ndYT nfAY nfTY,
                  sepuYT_2110 hr ndAT ndBA ndBT ndBY ndYT nfAT nfTY⟩))
            · have nfAB := fAB
              by_cases fTY : Fork G r 0 1
              · have ndTA : ¬ D G r 0 2 := fun e => exclude_dTA_fTY hg hr hv e fTY
                have ndBT : ¬ D G r 3 0 := fun e => exclude_dBT_fTY hg hr hv e fTY
                have nfBT : ¬ Fork G r 3 0 := fun e => exclude_fTY_fBT hg hr hv fTY e
                by_cases dTB : D G r 0 3
                · have ndBY : ¬ D G r 3 1 := fun e => exclude_dTB_dBY hg hr hv dTB e
                  have nfBY : ¬ Fork G r 3 1 := fun e => exclude_dTB_fBY hg hr hv dTB e
                  exact .inl (⟨sepYBAT_1112 hr ndBA ndBT ndBY ndYB nfAB nfBT nfBY,
                    sep_Y_0110 hr ndBA ndBY ndTA ndTY,
                    .inl (sepTA_1020 hr ndAT ndBA ndBT ndTA ndYA ndYT nfAT)⟩)
                · have ndTB := dTB
                  exact .inr (.inr (.inl (⟨.inr (sepTBA_1012 hr ndBA ndBT ndTB ndYA ndYB ndYT nfAB nfBT),
                    sep_Y_0111 hr ndTA ndTB ndTY,
                    .inr ⟨sepAB_0012 hr ndAB ndBA ndTA ndTB ndYA ndYB nfAB,
                       sepTA_1020 hr ndAT ndBA ndBT ndTA ndYA ndYT nfAT⟩⟩)))
              · have nfTY := fTY
                by_cases dTB : D G r 0 3
                · have ndBY : ¬ D G r 3 1 := fun e => exclude_dTB_dBY hg hr hv dTB e
                  have nfBY : ¬ Fork G r 3 1 := fun e => exclude_dTB_fBY hg hr hv dTB e
                  by_cases dTA : D G r 0 2
                  · have nfAY : ¬ Fork G r 2 1 := fun e => exclude_dTA_fAY hg hr hv dTA e
                    exact .inr (.inl (⟨sepYBAT_2112 hr ndBA ndBY ndYB ndYT nfAB nfAT nfBY nfTY,
                      sepYTA_2122 hr ndBY ndTY ndYA ndYB ndYT nfAY nfBY nfTY,
                      sepuYT_2112 hr ndAB ndAT ndBA ndBY ndYB ndYT nfAB nfAT nfBY nfTY⟩))
                  · have ndTA := dTA
                    exact .inl (⟨sepYBAT_2112 hr ndBA ndBY ndYB ndYT nfAB nfAT nfBY nfTY,
                      sep_Y_0110 hr ndBA ndBY ndTA ndTY,
                      .inl (sepTA_1021 hr ndAB ndAT ndBA ndTA ndYA ndYB ndYT nfAB nfAT)⟩)
                · have ndTB := dTB
                  by_cases dTA : D G r 0 2
                  · have nfAY : ¬ Fork G r 2 1 := fun e => exclude_dTA_fAY hg hr hv dTA e
                    by_cases fBT : Fork G r 3 0
                    · have nfBY : ¬ Fork G r 3 1 := fun e => exclude_fBT_fBY hg hr hv fBT e
                      exact .inr (.inr (.inr (⟨sepYTAB_2122 hr ndTY ndYA ndYB ndYT nfAY nfBY nfTY,
                        sepABT_2012 hr ndAB ndAT ndBA ndYA ndYB ndYT nfAB nfAT,
                        sep_B_0001 hr ndAB ndTB ndYB,
                        sepuYTB_2112 hr ndAB ndAT ndYB ndYT nfAB nfAT nfBY nfTY⟩)))
                    · have nfBT := fBT
                      exact .inr (.inr (.inr (⟨sepYTAB_2121 hr ndTB ndTY ndYA ndYT nfAB nfAY nfBT nfTY,
                        sepABT_2012 hr ndAB ndAT ndBA ndYA ndYB ndYT nfAB nfAT,
                        sep_B_0001 hr ndAB ndTB ndYB,
                        sepuYTB_2111 hr ndAT ndYT nfAT nfBT nfTY⟩)))
                  · have ndTA := dTA
                    by_cases fBT : Fork G r 3 0
                    · have nfBY : ¬ Fork G r 3 1 := fun e => exclude_fBT_fBY hg hr hv fBT e
                      exact .inr (.inr (.inl (⟨.inl (sepYTAB_2112 hr ndTA ndTY ndYB ndYT nfAB nfAT nfBY nfTY),
                        sep_Y_0111 hr ndTA ndTB ndTY,
                        .inr ⟨sepAB_0012 hr ndAB ndBA ndTA ndTB ndYA ndYB nfAB,
                           sepTA_1021 hr ndAB ndAT ndBA ndTA ndYA ndYB ndYT nfAB nfAT⟩⟩)))
                    · have nfBT := fBT
                      exact .inr (.inr (.inl (⟨.inl (sepYTAB_2111 hr ndTA ndTB ndTY ndYT nfAT nfBT nfTY),
                        sep_Y_0111 hr ndTA ndTB ndTY,
                        .inr ⟨sepAB_0012 hr ndAB ndBA ndTA ndTB ndYA ndYB nfAB,
                           sepTA_1021 hr ndAB ndAT ndBA ndTA ndYA ndYB ndYT nfAB nfAT⟩⟩)))
      · have ndAY := dAY
        by_cases fAY : Fork G r 2 1
        · have ndTA : ¬ D G r 0 2 := fun e => exclude_dTA_fAY hg hr hv e fAY
          have ndYB : ¬ D G r 1 3 := fun e => exclude_dYB_fAY hg hr hv e fAY
          have ndAT : ¬ D G r 2 0 := fun e => exclude_dAT_fAY hg hr hv e fAY
          have ndBA : ¬ D G r 3 2 := fun e => exclude_dBA_fAY hg hr hv e fAY
          have nfAT : ¬ Fork G r 2 0 := fun e => exclude_fAT_fAY hg hr hv e fAY
          have nfAB : ¬ Fork G r 2 3 := fun e => exclude_fAY_fAB hg hr hv fAY e
          by_cases dAB : D G r 2 3
          · have nfBY : ¬ Fork G r 3 1 := fun e => exclude_dAB_fBY hg hr hv dAB e
            have ndBT : ¬ D G r 3 0 := fun e => exclude_dAB_dBT_fAY hg hr hv dAB e fAY
            have ndBY : ¬ D G r 3 1 := fun e => exclude_dAB_dBY_fAY hg hr hv dAB e fAY
            by_cases fBT : Fork G r 3 0
            · have nfTY : ¬ Fork G r 0 1 := fun e => exclude_fTY_fBT hg hr hv e fBT
              exact .inl (⟨sepYBAT_2112 hr ndBA ndBY ndYB ndYT nfAB nfAT nfBY nfTY,
                sep_Y_0100 hr ndAY ndBY ndTY,
                .inl (sepTA_1020 hr ndAT ndBA ndBT ndTA ndYA ndYT nfAT)⟩)
            · have nfBT := fBT
              exact .inl (⟨sepYBAT_1112 hr ndBA ndBT ndBY ndYB nfAB nfBT nfBY,
                sep_Y_0100 hr ndAY ndBY ndTY,
                .inl (sepTA_1020 hr ndAT ndBA ndBT ndTA ndYA ndYT nfAT)⟩)
          · have ndAB := dAB
            by_cases dTB : D G r 0 3
            · have ndBY : ¬ D G r 3 1 := fun e => exclude_dTB_dBY hg hr hv dTB e
              have nfBY : ¬ Fork G r 3 1 := fun e => exclude_dTB_fBY hg hr hv dTB e
              by_cases fTY : Fork G r 0 1
              · have ndBT : ¬ D G r 3 0 := fun e => exclude_dBT_fTY hg hr hv e fTY
                have nfBT : ¬ Fork G r 3 0 := fun e => exclude_fTY_fBT hg hr hv fTY e
                exact .inl (⟨sepYBAT_1112 hr ndBA ndBT ndBY ndYB nfAB nfBT nfBY,
                  sep_Y_0100 hr ndAY ndBY ndTY,
                  .inl (sepTA_1020 hr ndAT ndBA ndBT ndTA ndYA ndYT nfAT)⟩)
              · have nfTY := fTY
                exact .inl (⟨sepYBAT_2112 hr ndBA ndBY ndYB ndYT nfAB nfAT nfBY nfTY,
                  sep_Y_0100 hr ndAY ndBY ndTY,
                  .inl (sepTA_1021 hr ndAB ndAT ndBA ndTA ndYA ndYB ndYT nfAB nfAT)⟩)
            · have ndTB := dTB
              by_cases fBT : Fork G r 3 0
              · have nfTY : ¬ Fork G r 0 1 := fun e => exclude_fTY_fBT hg hr hv e fBT
                have nfBY : ¬ Fork G r 3 1 := fun e => exclude_fBT_fBY hg hr hv fBT e
                exact .inr (.inr (.inl (⟨.inl (sepYTAB_2112 hr ndTA ndTY ndYB ndYT nfAB nfAT nfBY nfTY),
                  sep_Y_0101 hr ndAB ndAY ndTB ndTY,
                  .inr ⟨sepAB_0012 hr ndAB ndBA ndTA ndTB ndYA ndYB nfAB,
                     sepTA_1021 hr ndAB ndAT ndBA ndTA ndYA ndYB ndYT nfAB nfAT⟩⟩)))
              · have nfBT := fBT
                by_cases dBT : D G r 3 0
                · have nfTY : ¬ Fork G r 0 1 := fun e => exclude_dBT_fTY hg hr hv dBT e
                  exact .inr (.inr (.inl (⟨.inl (sepYTAB_2111 hr ndTA ndTB ndTY ndYT nfAT nfBT nfTY),
                    sep_Y_0101 hr ndAB ndAY ndTB ndTY,
                    .inr ⟨sepAB_0012 hr ndAB ndBA ndTA ndTB ndYA ndYB nfAB,
                       sepTA_1021 hr ndAB ndAT ndBA ndTA ndYA ndYB ndYT nfAB nfAT⟩⟩)))
                · have ndBT := dBT
                  exact .inr (.inr (.inl (⟨.inr (sepTBA_1012 hr ndBA ndBT ndTB ndYA ndYB ndYT nfAB nfBT),
                    sep_Y_0101 hr ndAB ndAY ndTB ndTY,
                    .inr ⟨sepAB_0012 hr ndAB ndBA ndTA ndTB ndYA ndYB nfAB,
                       sepTA_1020 hr ndAT ndBA ndBT ndTA ndYA ndYT nfAT⟩⟩)))
        · have nfAY := fAY
          by_cases fTY : Fork G r 0 1
          · have ndTA : ¬ D G r 0 2 := fun e => exclude_dTA_fTY hg hr hv e fTY
            have ndYB : ¬ D G r 1 3 := fun e => exclude_dYB_fTY hg hr hv e fTY
            have ndBT : ¬ D G r 3 0 := fun e => exclude_dBT_fTY hg hr hv e fTY
            have nfBT : ¬ Fork G r 3 0 := fun e => exclude_fTY_fBT hg hr hv fTY e
            by_cases dTB : D G r 0 3
            · have ndBY : ¬ D G r 3 1 := fun e => exclude_dTB_dBY hg hr hv dTB e
              have nfBY : ¬ Fork G r 3 1 := fun e => exclude_dTB_fBY hg hr hv dTB e
              have ndBA : ¬ D G r 3 2 := fun e => exclude_dTB_dBA_fTY hg hr hv dTB e fTY
              by_cases fAB : Fork G r 2 3
              · have nfAT : ¬ Fork G r 2 0 := fun e => exclude_fTY_fAT_fAB hg hr hv fTY e fAB
                exact .inl (⟨sepYBAT_1122 hr ndBT ndBY ndYA ndYB nfAT nfAY nfBT nfBY,
                  sep_Y_0100 hr ndAY ndBY ndTY,
                  .inr (sepYA_0120 hr ndAY ndBA ndBY ndTA ndTY ndYA nfAY)⟩)
              · have nfAB := fAB
                exact .inl (⟨sepYBAT_1112 hr ndBA ndBT ndBY ndYB nfAB nfBT nfBY,
                  sep_Y_0100 hr ndAY ndBY ndTY,
                  .inr (sepYA_0120 hr ndAY ndBA ndBY ndTA ndTY ndYA nfAY)⟩)
            · have ndTB := dTB
              by_cases fAB : Fork G r 2 3
              · have nfBY : ¬ Fork G r 3 1 := fun e => exclude_fAB_fBY hg hr hv fAB e
                have nfAT : ¬ Fork G r 2 0 := fun e => exclude_fTY_fAT_fAB hg hr hv fTY e fAB
                exact .inr (.inr (.inl (⟨.inr (sepTBA_1022 hr ndBT ndTA ndTB ndYA ndYB ndYT nfAT nfBT),
                  sep_Y_0111 hr ndTA ndTB ndTY,
                  .inl (sepYAB_0122 hr ndAY ndTA ndTB ndTY ndYA ndYB nfAY nfBY)⟩)))
              · have nfAB := fAB
                by_cases dAB : D G r 2 3
                · have nfBY : ¬ Fork G r 3 1 := fun e => exclude_dAB_fBY hg hr hv dAB e
                  by_cases dBA : D G r 3 2
                  · have nfAT : ¬ Fork G r 2 0 := fun e => exclude_dBA_fTY_fAT hg hr hv dBA fTY e
                    exact .inr (.inr (.inl (⟨.inr (sepTBA_1022 hr ndBT ndTA ndTB ndYA ndYB ndYT nfAT nfBT),
                      sep_Y_0111 hr ndTA ndTB ndTY,
                      .inl (sepYAB_0122 hr ndAY ndTA ndTB ndTY ndYA ndYB nfAY nfBY)⟩)))
                  · have ndBA := dBA
                    exact .inr (.inr (.inl (⟨.inr (sepTBA_1012 hr ndBA ndBT ndTB ndYA ndYB ndYT nfAB nfBT),
                      sep_Y_0111 hr ndTA ndTB ndTY,
                      .inl (sepYAB_0122 hr ndAY ndTA ndTB ndTY ndYA ndYB nfAY nfBY)⟩)))
                · have ndAB := dAB
                  by_cases dBA : D G r 3 2
                  · have nfAT : ¬ Fork G r 2 0 := fun e => exclude_dBA_fTY_fAT hg hr hv dBA fTY e
                    exact .inr (.inr (.inl (⟨.inr (sepTBA_1022 hr ndBT ndTA ndTB ndYA ndYB ndYT nfAT nfBT),
                      sep_Y_0101 hr ndAB ndAY ndTB ndTY,
                      .inl (sepYAB_0121 hr ndAB ndAY ndTA ndTB ndTY ndYA nfAB nfAY)⟩)))
                  · have ndBA := dBA
                    exact .inr (.inr (.inl (⟨.inr (sepTBA_1012 hr ndBA ndBT ndTB ndYA ndYB ndYT nfAB nfBT),
                      sep_Y_0101 hr ndAB ndAY ndTB ndTY,
                      .inl (sepYAB_0121 hr ndAB ndAY ndTA ndTB ndTY ndYA nfAB nfAY)⟩)))
          · have nfTY := fTY
            by_cases dYB : D G r 1 3
            · have ndTB : ¬ D G r 0 3 := fun e => exclude_dTB_dYB hg hr hv e dYB
              have ndAB : ¬ D G r 2 3 := fun e => exclude_dYB_dAB hg hr hv dYB e
              have nfAB : ¬ Fork G r 2 3 := fun e => exclude_dYB_fAB hg hr hv dYB e
              have nfBT : ¬ Fork G r 3 0 := fun e => exclude_dYB_fBT hg hr hv dYB e
              exact .inr (.inr (.inl (⟨.inl (sepYTAB_2121 hr ndTB ndTY ndYA ndYT nfAB nfAY nfBT nfTY),
                sep_Y_0101 hr ndAB ndAY ndTB ndTY,
                .inl (sepYAB_2121 hr ndAB ndAY ndTB ndTY ndYA ndYT nfAB nfAY nfBT nfTY)⟩)))
            · have ndYB := dYB
              by_cases fBY : Fork G r 3 1
              · have ndTB : ¬ D G r 0 3 := fun e => exclude_dTB_fBY hg hr hv e fBY
                have ndAB : ¬ D G r 2 3 := fun e => exclude_dAB_fBY hg hr hv e fBY
                have nfAB : ¬ Fork G r 2 3 := fun e => exclude_fAB_fBY hg hr hv e fBY
                have nfBT : ¬ Fork G r 3 0 := fun e => exclude_fBT_fBY hg hr hv e fBY
                exact .inr (.inr (.inl (⟨.inl (sepYTAB_2121 hr ndTB ndTY ndYA ndYT nfAB nfAY nfBT nfTY),
                  sep_Y_0101 hr ndAB ndAY ndTB ndTY,
                  .inl (sepYAB_2121 hr ndAB ndAY ndTB ndTY ndYA ndYT nfAB nfAY nfBT nfTY)⟩)))
              · have nfBY := fBY
                by_cases dBY : D G r 3 1
                · have ndTB : ¬ D G r 0 3 := fun e => exclude_dTB_dBY hg hr hv e dBY
                  by_cases dAB : D G r 2 3
                  · have ndTA : ¬ D G r 0 2 := fun e => exclude_dTA_dAB_dBY hg hr hv e dAB dBY
                    exact .inr (.inr (.inl (⟨.inl (sepYTAB_2122 hr ndTY ndYA ndYB ndYT nfAY nfBY nfTY),
                      sep_Y_0111 hr ndTA ndTB ndTY,
                      .inl (sepYAB_0122 hr ndAY ndTA ndTB ndTY ndYA ndYB nfAY nfBY)⟩)))
                  · have ndAB := dAB
                    exact .inr (.inr (.inl (⟨.inl (sepYTAB_2122 hr ndTY ndYA ndYB ndYT nfAY nfBY nfTY),
                      sep_Y_0101 hr ndAB ndAY ndTB ndTY,
                      .inl (sepYAB_2122 hr ndAY ndTY ndYA ndYB ndYT nfAY nfBY nfTY)⟩)))
                · have ndBY := dBY
                  exact .inl (⟨sepYBAT_2122 hr ndBY ndYA ndYB ndYT nfAY nfBY nfTY,
                    sep_Y_0100 hr ndAY ndBY ndTY,
                    .inr (sepYA_2122 hr ndAY ndBY ndTY ndYA ndYB ndYT nfAY nfBY nfTY)⟩)

end IdTheory.Discovered.Shape50

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape50.F IdTheory.Discovered.Shape50.C :=
  IdTheory.Discovered.Shape50.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape50.F IdTheory.Discovered.Shape50.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape50.necessary

#print axioms IdTheory.Discovered.Shape50.necessary
