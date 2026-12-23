import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape39

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b, t) (sum_{t} P(b | t) P(t | a))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {0, 2, 3}) (.sum {0} (.mul (.prob 3 {0}) (.prob 0 {2}))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {T, A} in G)) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ (({T} ⊥ {A} | {} in G) ∨ ({T} ⊥ {B} | {} in G)) ∧ (({Y} ⊥ {A} | {T, B} in G) ∨ ({A} ⊥ {B} | {T} in G)))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [0, 2])) (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.or (.dsep ⟨[], []⟩ [0] [2] []) (.dsep ⟨[], []⟩ [0] [3] [])) (.or (.dsep ⟨[], []⟩ [1] [2] [0, 3]) (.dsep ⟨[], []⟩ [2] [3] [0]))))))
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

-- Proof outline. Project onto the four bound roles using Path and Fork.
-- For each forbidden pattern, realize a binary experiment on the original
-- DAG and transfer validity to its limit. The resulting equality of
-- rational numbers is contradicted by a kernel calculation. Finally,
-- certify separation directly in the original moral graphs by coloring
-- their ancestral sets. The last theorem splits on projected links only.
abbrev R := Fin 4
abbrev B := Fin 2
abbrev Obs := R → B
abbrev World (m : ℕ) := Obs × (Fin m → B)
abbrev Wire (m : ℕ) := R ⊕ Fin m

variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
def Hidden (r : R → Fin n) (i : Fin n) : Prop := ¬ ∃ a, r a = i

-- A nonempty directed path whose internal nodes are outside the binding.
inductive Path (G : Graph (Fin n)) (r : R → Fin n) : Fin n → Fin n → Prop
| edge {i j} : i ∈ G j → Path G r i j
| more {i j k} : i ∈ G j → Hidden r j → Path G r j k → Path G r i k

def Fork (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, Hidden r i ∧ Path G r i (r a) ∧ Path G r i (r b)

def valW (w : World m) : Wire m → B := Sum.elim w.1 w.2
def origin (r : R → Fin n) (l : Fin m → Fin n) : Wire m → Fin n := Sum.elim r l


-- Elementary right limits at zero, only for the finite operations used below.
def Near (f : ℝ → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t < δ → |f t - a| < ε

namespace Near
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const (x : ℝ) : Near (fun _ => x) x := by
  intro ε he
  exact ⟨1,zero_lt_one,fun _ _ _ => by simpa using he⟩

theorem ident : Near (fun t => t) 0 := by
  intro ε he
  exact ⟨ε,he,fun t ht h => by simpa [abs_of_pos ht] using h⟩

theorem add (hf : Near f a) (hg : Near g b) : Near (fun t => f t + g t) (a+b) := by
  intro ε he
  obtain ⟨u,hu,h⟩ := hf _ (half_pos he)
  obtain ⟨v,hv,k⟩ := hg _ (half_pos he)
  refine ⟨min u v,lt_min hu hv,fun t ht e => ?_⟩
  rw [show f t + g t - (a+b) = (f t-a)+(g t-b) by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  simpa only [add_halves] using add_lt_add (h t ht (lt_min_iff.mp e).1) (k t ht (lt_min_iff.mp e).2)

theorem mul (hf : Near f a) (hg : Near g b) : Near (fun t => f t * g t) (a*b) := by
  intro ε he
  have ha := add_pos_of_nonneg_of_pos (abs_nonneg a) zero_lt_one
  have hb := add_pos_of_nonneg_of_pos (abs_nonneg b) zero_lt_one
  obtain ⟨u,hu,h⟩ := hf _ (lt_min zero_lt_one (div_pos (half_pos he) hb))
  obtain ⟨v,hv,k⟩ := hg _ (div_pos (half_pos he) ha)
  refine ⟨min u v,lt_min hu hv,fun t ht e => ?_⟩
  obtain ⟨p,q⟩ := lt_min_iff.mp (h t ht (lt_min_iff.mp e).1)
  have d : |f t| ≤ |a|+1 := by linarith [abs_sub_abs_le_abs_sub (f t) a]
  rw [show f t * g t - a*b = (f t-a)*b + (g t-b)*f t by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  have h1 := lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (show |b| ≤ |b|+1 by linarith) (abs_nonneg (f t-a)))
    ((lt_div_iff₀ hb).mp q)
  have h2 := lt_of_le_of_lt (mul_le_mul_of_nonneg_left d (abs_nonneg (g t-b)))
    ((lt_div_iff₀ ha).mp (k t ht (lt_min_iff.mp e).2))
  exact (add_lt_add h1 h2).trans_eq (add_halves ε)

theorem inv (hf : Near f a) (ha : a ≠ 0) : Near (fun t => (f t)⁻¹) a⁻¹ := by
  intro ε he
  have ha' := abs_pos.mpr ha
  obtain ⟨u,hu,h⟩ := hf _ (lt_min (half_pos ha') (mul_pos he (mul_pos (half_pos ha') ha')))
  refine ⟨u,hu,fun t ht e => ?_⟩
  obtain ⟨p,q⟩ := lt_min_iff.mp (h t ht e)
  rw [abs_sub_comm] at p q
  have d : |a|/2 < |f t| := by linarith [abs_sub_abs_le_abs_sub a (f t)]
  have ht' := (half_pos ha').trans d
  rw [inv_sub_inv (abs_pos.mp ht') ha, abs_div, abs_mul, div_lt_iff₀ (mul_pos ht' ha')]
  exact q.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right d ha') he)

theorem div (hf : Near f a) (hg : Near g b) (hb : b ≠ 0) :
    Near (fun t => f t / g t) (a/b) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hb)

theorem unique (hf : Near f a) (hg : Near g b)
    (e : ∀ t, t ∈ Set.Ioo (0:ℝ) 1 → f t = g t) : a = b := by
  by_contra h
  have p := half_pos (abs_pos.mpr (sub_ne_zero.mpr h))
  obtain ⟨u,hu,j⟩ := hf _ p
  obtain ⟨v,hv,k⟩ := hg _ p
  let t := min 1 (min u v) / 2
  have d := lt_min (show (0:ℝ) < 1 by exact zero_lt_one) (lt_min hu hv)
  have ht : 0 < t := half_pos d
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (half_lt_self d)
  have q := j t ht (lt_min_iff.mp h2).1
  rw [e t ⟨ht,h1⟩,abs_sub_comm] at q
  linarith [abs_sub_le a (g t) b,k t ht (lt_min_iff.mp h2).2]

variable {α : Type} {F : α → ℝ → ℝ} {A : α → ℝ}
theorem sum (s : Finset α) (h : ∀ i ∈ s, Near (F i) (A i)) :
    Near (fun t => ∑ i ∈ s, F i t) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod (s : Finset α) (h : ∀ i ∈ s, Near (F i) (A i)) :
    Near (fun t => ∏ i ∈ s, F i t) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
end Near

section Tables
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
abbrev Asgn (V : Fin n → Type) := ∀ i, V i

-- Allow zeros for deterministic messages. The blend with uniform noise
-- is a genuine positive model for each mixing parameter in (0,1).
structure Table (G : Graph (Fin n)) (V : Fin n → Type) [∀ i, Fintype (V i)] where
  f : ∀ i, Asgn V → V i → ℝ
  loc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → f i x = f i x'
  nn : ∀ i x v, 0 ≤ f i x v
  one : ∀ i x, ∑ v, f i x v = 1

namespace Table
variable (p : Table G V)

def mass (S : Finset (Fin n)) (x : Asgn V) : ℝ :=
  ∏ i ∈ univ \ S, p.f i x (x i)

def blend (t : ℝ) (i : Fin n) (x : Asgn V) (v : V i) :=
  (1-t)*p.f i x v + t / Fintype.card (V i)

def smooth (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) : Model G V where
  cpt := p.blend t
  local_ i x y h := by unfold blend; rw [p.loc i x y h]
  pos i x v := by
    have : Nonempty (V i) := ⟨v⟩
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (p.nn i x v))
      (div_pos ht.1 (Nat.cast_pos.mpr Fintype.card_pos))
  norm i x := by
    have : Nonempty (V i) := ⟨x i⟩
    have h : (Fintype.card (V i) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [blend, sum_add_distrib, ← mul_sum, p.one, mul_one, sum_const,
      card_univ, nsmul_eq_mul, mul_div_cancel₀ _ h, sub_add_cancel]

def mixMass (S : Finset (Fin n)) (t : ℝ) (x : Asgn V) : ℝ :=
  ∏ i ∈ univ \ S, p.blend t i x (x i)

omit [∀ i, DecidableEq (V i)] in
theorem lim (S : Finset (Fin n)) (x : Asgn V) :
    Near (fun t => p.mixMass S t x) (p.mass S x) := by
  apply Near.prod
  intro i _
  have e : Near (fun t => 1-t) 1 := by
    intro ε h
    refine ⟨ε,h,fun t ht he => ?_⟩
    rwa [show (1:ℝ)-t-1 = -t by ring,abs_neg,abs_of_pos ht]
  have k := (e.mul (Near.const (p.f i x (x i)))).add
    (Near.ident.mul (Near.const (Fintype.card (V i) : ℝ)⁻¹))
  simpa only [blend,div_eq_mul_inv,one_mul,zero_mul,add_zero] using k

theorem limMarg (S U : Finset (Fin n)) (x : Asgn V) :
    Near (fun t => marg (p.mixMass S t) U x) (marg (p.mass S) U x) := by
  apply Near.sum
  exact fun z _ => p.lim S z

-- All divisions in F condition on roles alone. Nonzero role margins
-- therefore suffice to pass the model equality to the limit. On the right,
-- the constraint at T replaces the indicator in the truncated joint.
theorem transfer (hv : Formula.Valid G V (F.map r) (r 0) (r 1)) (x : Asgn V)
    (hp : ∀ U : Finset R, ∀ z, marg (p.mass ∅) (U.image r) z ≠ 0) :
    (F.map r).eval (p.mass ∅) x = marg (p.mass {r 0}) {r 0, r 1} x := by
  have hc (a : R) (U : Finset R) (z : Asgn V) :
      Near (fun t => cond (p.mixMass ∅ t) {r a} (U.image r) z)
        (cond (p.mass ∅) {r a} (U.image r) z) :=
    (p.limMarg _ _ _).div (p.limMarg _ _ _) (hp U z)
  have hf : Near (fun t => (F.map r).eval (p.mixMass ∅ t) x)
      ((F.map r).eval (p.mass ∅) x) := by
    simp only [F, Formula.map, Formula.eval_sum, Formula.eval_mul, Formula.eval_prob]
    apply Near.sum
    intro z _
    apply Near.mul (hc _ _ _)
    apply Near.mul (hc _ _ _)
    apply Near.sum
    exact fun w _ => (hc _ _ _).mul (hc _ _ _)
  refine Near.unique hf (p.limMarg _ _ _) ?_
  intro t ht
  have eq : p.mixMass ∅ t = (p.smooth t ht).joint := by
    funext z; simp only [mixMass, sdiff_empty, Model.joint, smooth]
  rw [eq, hv (p.smooth t ht) x]
  simp only [Model.effect, marg, sum_filter, Model.doJoint, mixMass, smooth,
    mem_insert, mem_singleton, forall_eq_or_imp, forall_eq]
  apply sum_congr rfl
  intro z _
  split_ifs <;> simp_all only [and_self, and_true, and_false] <;> tauto

end Table
end Tables

-- A world specifies the four role values and m independent fair bits.
-- The map l assigns each fair bit to a hidden source. Uses says that a
-- role table only reads bits that can reach that role by a Path.
structure Kernel (m : ℕ) where
  q : R → World m → B → ℝ
  pos : ∀ a w v, 0 < q a w v
  one : ∀ a w, ∑ v, q a w v = 1

def Uses (G : Graph (Fin n)) (r : R → Fin n) (l : Fin m → Fin n) (K : Kernel m) :=
  ∀ a w w', (∀ j, Path G r (origin r l j) (r a) → valW w j = valW w' j) →
    K.q a w = K.q a w'

-- Each hidden node stores its own random bits and a vector of incoming
-- messages. Separate coordinates let arbitrary paths share a node.
abbrev Noise (l : Fin m → Fin n) (i : Fin n) := {j // l j = i} → B
abbrev Packet (l : Fin m → Fin n) (i : Fin n) := Noise l i × (Wire m → B)

structure Code (G : Graph (Fin n)) (r : R → Fin n) (l : Fin m → Fin n)
    (V : Fin n → Type) where
  inj : Function.Injective r
  hid : ∀ j, Hidden r (l j)
  role : ∀ a, V (r a) ≃ B
  box : ∀ i, Hidden r i → V i ≃ Packet l i

variable {l : Fin m → Fin n} {V : Fin n → Type}

namespace Code
open Classical
variable (c : Code G r l V)

def read (x : Asgn V) : Obs := fun a => c.role a (x (r a))
def unpack (x : Asgn V) : World m :=
  (c.read x, fun j => (c.box (l j) (c.hid j) (x (l j))).1 ⟨j,rfl⟩)

def mask (G : Graph (Fin n)) (r : R → Fin n) (l : Fin m → Fin n) (w : World m)
    (i : Fin n) : Wire m → B :=
  fun j => if Path G r (origin r l j) i then valW w j else 0

def pack (w : World m) : Asgn V := fun i =>
  if h : ∃ a, r a = i then
    h.choose_spec ▸ (c.role h.choose).symm (w.1 h.choose)
  else
    (c.box i h).symm (fun j : {j // l j = i} => w.2 j, mask G r l w i)

theorem packRole (w : World m) (a : R) :
    c.pack w (r a) = (c.role a).symm (w.1 a) := by
  have h : ∃ b, r b = r a := ⟨a,rfl⟩
  unfold pack
  rw [dite_eq_left h]
  suffices ∀ (b : R) (e : r b = r a), (e ▸ (c.role b).symm (w.1 b) : V (r a)) = (c.role a).symm (w.1 a) from this _ _
  intro b e
  obtain rfl := c.inj e
  rfl

theorem packBox (w : World m) (i : Fin n) (hi : Hidden r i) :
    c.box i hi (c.pack w i) = (fun j : {j // l j = i} => w.2 j, mask G r l w i) := by
  rw [pack, dite_eq_right hi, Equiv.apply_symm_apply]

@[simp] theorem read_pack (w : World m) : c.read (c.pack w) = w.1 := by
  funext a
  simp [read, packRole]

@[simp] theorem unpack_pack (w : World m) : c.unpack (c.pack w) = w := by
  simp [unpack, packBox]

theorem injPack : Function.Injective c.pack :=
  Function.LeftInverse.injective c.unpack_pack

theorem access {i : Fin n} {w w' : World m}
    (e : ∀ j ∈ G i, c.pack w j = c.pack w' j)
    (b : Wire m) (h : Path G r (origin r l b) i) : valW w b = valW w' b := by
  generalize ho : origin r l b = a at h
  cases h with
  | edge ha =>
    subst a
    cases b with
    | inl u =>
      have he := e (r u) ha
      rw [packRole, packRole] at he
      exact (c.role u).symm.injective he
    | inr j =>
      have he := congrArg (c.box (l j) (c.hid j)) (e (l j) ha)
      rw [packBox, packBox] at he
      exact congrFun (congrArg Prod.fst he) ⟨j,rfl⟩
  | more ha hh hp =>
    subst a
    rename_i k
    have key : ∀ {s t : Fin n}, Path G r s t →
        ∃ j ∈ G t, j = s ∨ Hidden r j ∧ Path G r s j := by
      intro s t p
      induction p with
      | edge h => exact ⟨_,h,Or.inl rfl⟩
      | more h hn _ ih =>
        obtain ⟨j,hj,rfl|⟨u,v⟩⟩ := ih
        · exact ⟨_,hj,Or.inr ⟨hn,.edge h⟩⟩
        · exact ⟨_,hj,Or.inr ⟨u,.more h hn v⟩⟩
    obtain ⟨j,hj,hj',hj''⟩ : ∃ j ∈ G i, Hidden r j ∧ Path G r (origin r l b) j := by
      obtain ⟨j,hj,rfl|⟨u,v⟩⟩ := key hp
      · exact ⟨_,hj,hh,.edge ha⟩
      · exact ⟨_,hj,u,.more ha hh v⟩
    have he := congrArg (c.box j hj') (e j hj)
    rw [packBox, packBox] at he
    simpa [mask,hj''] using congrFun (congrArg Prod.snd he) b

-- Pick any world consistent with the parent values when one exists.
-- By access, all choices agree on the messages used by this node.
def guess (i : Fin n) (x : Asgn V) : World m :=
  if h : ∃ w, ∀ j ∈ G i, c.pack w j = x j then h.choose else default

theorem guess_eq (i : Fin n) (x y : Asgn V) (e : ∀ j ∈ G i, x j = y j) :
    c.guess i x = c.guess i y := by
  have h : (fun w => ∀ j ∈ G i, c.pack w j = x j) =
      (fun w => ∀ j ∈ G i, c.pack w j = y j) := by
    funext w
    apply propext
    exact forall₂_congr fun j hj => by rw [e j hj]
  unfold guess
  simp only [h]

theorem guessed (w : World m) (i : Fin n) :
    ∀ b, Path G r (origin r l b) i → valW (c.guess i (c.pack w)) b = valW w b := by
  apply c.access
  have h : ∃ v, ∀ j ∈ G i, c.pack v j = c.pack w j := ⟨w, fun _ _ => rfl⟩
  rw [guess, dite_eq_left h]
  exact h.choose_spec

theorem mask_guess (w : World m) (i : Fin n) :
    mask G r l (c.guess i (c.pack w)) i = mask G r l w i := by
  funext b
  unfold mask
  split
  · exact c.guessed _ _ _ ‹_›
  · rfl

variable [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
def weight (l : Fin m → Fin n) (i : Fin n) : ℝ := (1/2 : ℝ) ^ Fintype.card {j // l j = i}

omit [∀ i, DecidableEq (V i)] in
theorem build (K : Kernel m) :
    ∃ p : Table G V,
      (∀ a x v, p.f (r a) x v = K.q a (c.guess (r a) x) (c.role a v)) ∧
      (∀ i (hi : Hidden r i) x v, p.f i x v =
        if (c.box i hi v).2 = mask G r l (c.guess i x) i then weight l i else 0) := by
  have h : ∀ i, ∃ f : Asgn V → V i → ℝ,
      (∀ x y, (∀ j ∈ G i, x j = y j) → f x = f y) ∧
      (∀ x v, 0 ≤ f x v) ∧ (∀ x, ∑ v, f x v = 1) ∧
      (∀ a (e : r a = i) x v, f x v =
        K.q a (c.guess i x) (c.role a (e.symm ▸ v))) ∧
      (∀ (hi : Hidden r i) x v, f x v =
        if (c.box i hi v).2 = mask G r l (c.guess i x) i then weight l i else 0) := by
    intro i
    by_cases hi : ∃ a, r a = i
    · obtain ⟨a,rfl⟩ := hi
      refine ⟨fun x v => K.q a (c.guess (r a) x) (c.role a v), ?_,
        fun x v => (K.pos _ _ _).le, ?_, ?_, fun h => False.elim (h ⟨a,rfl⟩)⟩
      · intro x y e; dsimp only; rw [c.guess_eq _ _ _ e]
      · intro x; rw [Equiv.sum_comp (c.role a), K.one]
      · intro b e x v
        obtain rfl := c.inj e
        rfl
    · change Hidden r i at hi
      refine ⟨fun x v => if (c.box i hi v).2 = mask G r l (c.guess i x) i then weight l i else 0,
        ?_, ?_, ?_, fun a e => False.elim (hi ⟨a,e⟩), fun _ _ _ => rfl⟩
      · intro x y e; dsimp only; rw [c.guess_eq _ _ _ e]
      · intro x v; dsimp only; split
        · exact pow_nonneg (by norm_num) _
        · exact le_rfl
      · intro x
        rw [← Equiv.sum_comp (c.box i hi).symm]
        simp only [Equiv.apply_symm_apply, Fintype.sum_prod_type, Fintype.sum_ite_eq',
          sum_const, card_univ, nsmul_eq_mul, Noise, Fintype.card_fun, B, Fintype.card_fin,
          Nat.cast_pow, Nat.cast_ofNat, weight, ← mul_pow]
        norm_num
  choose f hf hn ho hr hh using h
  exact ⟨⟨f,hf,hn,ho⟩, fun a => hr (r a) a rfl,hh⟩

def law (K : Kernel m) (S : Finset R) (w : World m) :=
  (1/2 : ℝ)^m * ∏ a ∈ univ \ S, K.q a w (w.1 a)

-- Factor the truncated product on packed assignments into the fair-bit
-- weight and the remaining role tables. Conversely, induction in the DAG
-- ranking forces every assignment of nonzero weight to be packed.
omit [∀ i, DecidableEq (V i)] in
theorem realize (K : Kernel m) (u : Uses G r l K) (acy : Acyclic G) :
    ∃ p : Table G V, ∀ S : Finset R,
      (∀ w, p.mass (S.image r) (c.pack w) = law K S w) ∧
      (∀ x, x ∉ Set.range c.pack → p.mass (S.image r) x = 0) := by
  obtain ⟨p,hp,hb⟩ := c.build K
  refine ⟨p,fun S => ⟨?_,?_⟩⟩
  · intro w
    let H := univ \ univ.image r
    have hi (i : Fin n) : i ∈ H ↔ Hidden r i := by simp [Hidden,H]
    have he : (univ \ S.image r) = H ∪ ((univ \ S).image r) := by
      ext i
      by_cases h : ∃ a, r a = i
      · obtain ⟨a,rfl⟩ := h
        simp [H,c.inj.mem_finset_image]
      · simp [H,mem_image]
        grind
    have hd : Disjoint H ((univ \ S).image r) := by
      rw [disjoint_left]
      intro i hh hh'
      obtain ⟨a,_,ha⟩ := mem_image.mp hh'
      exact (hi i).mp hh ⟨a,ha⟩
    unfold Table.mass law
    rw [he, prod_union hd, prod_image c.inj.injOn]
    congr 1
    · have hs : ∑ i ∈ H, Fintype.card {j // l j = i} = m := by
        simp only [Fintype.card_subtype]
        have e := sum_fiberwise_of_maps_to (s := univ) (t := H) (g := l)
          (fun j _ => (hi _).mpr (c.hid j)) (fun _ => (1 : ℕ))
        simpa using e
      calc
        _ = ∏ i ∈ H, weight l i := by
          apply prod_congr rfl
          intro i h
          rw [hb i ((hi i).mp h), packBox, mask_guess, ite_eq_left rfl]
        _ = _ := by unfold weight; rw [prod_pow_eq_pow_sum,hs]
    · apply prod_congr rfl
      intro a _
      rw [hp, u a _ w (c.guessed w _), packRole, Equiv.apply_symm_apply]
  · intro x hx
    by_contra h
    obtain ⟨rank,lt⟩ := acy
    suffices ∀ i, c.pack (c.unpack x) i = x i from hx ⟨_,funext this⟩
    intro i
    induction i using (measure rank).wf.induction with
    | h i ih =>
      by_cases hi : ∃ a, r a = i
      · obtain ⟨a,rfl⟩ := hi
        simp [packRole,unpack,read]
      · change Hidden r i at hi
        have he : ∀ j ∈ G i, c.pack (c.unpack x) j = x j := fun j hj => ih j (lt i j hj)
        have hn : i ∈ (univ \ S.image r : Finset (Fin n)) := by
          apply Finset.mem_sdiff.mpr
          refine ⟨mem_univ _,fun hm => ?_⟩
          obtain ⟨a,_,ha⟩ := mem_image.mp hm
          exact hi ⟨a,ha⟩
        have hv := prod_ne_zero_iff.mp h i hn
        rw [hb i hi, ← c.guess_eq i _ _ he, mask_guess] at hv
        apply (c.box i hi).injective
        rw [packBox]
        refine Prod.ext ?_ (of_not_not (fun hne => hv (ite_eq_right hne))).symm
        funext j
        obtain ⟨j,rfl⟩ := j
        rfl

end Code

open Code
def margK (K : Kernel m) (S U : Finset R) (o : Obs) :=
  ∑ w : World m, if ∀ a ∈ U, w.1 a = o a then law K S w else 0

def cpK (K : Kernel m) (a : R) (U : Finset R) (o : Obs) :=
  margK K ∅ (insert a U) o / margK K ∅ U o

def ones : Obs := fun _ => 1
def ab (a b : B) := Function.update (Function.update ones 3 b) 2 a
def tab (t a b : B) := Function.update (ab a b) 0 t
def smallF (K : Kernel m) : ℝ :=
  ∑ b : B, ∑ a : B, cpK K 2 {0} (ab a b) *
    (cpK K 1 {0,2,3} (ab a b) *
      ∑ t : B, cpK K 3 {0} (tab t a b) * cpK K 0 {2} (tab t a b))

theorem margK_pos (K : Kernel m) (S U : Finset R) (o : Obs) : 0 < margK K S U o := by
  have pos (w : World m) : 0 < law K S w :=
    mul_pos (pow_pos (by norm_num) _) (prod_pos fun _ _ => K.pos _ _ _)
  apply sum_pos'
  · intro w _
    split
    · exact (pos w).le
    · exact le_rfl
  · refine ⟨(o,default),mem_univ _,?_⟩
    simp only [implies_true, ite_true]
    apply pos

-- Push margins through pack and rewrite both bound sums using the
-- binary role equivalences. The second update of T is local to the inner sum.
theorem smallEq (c : Code G r l V) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (K : Kernel m) (u : Uses G r l K) (acy : Acyclic G)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1)) :
    smallF K = margK K {0} {0,1} ones := by
  obtain ⟨p, hp⟩ := c.realize K u acy
  have hm (S U : Finset R) (z : Asgn V) :
      marg (p.mass (S.image r)) (U.image r) z = margK K S U (c.read z) := by
    rw [marg, sum_filter, margK]
    symm
    apply sum_of_injOn c.pack c.injPack.injOn (fun _ _ => mem_univ _)
    · intro x _ hx
      rw [(hp S).2 x (by simpa using hx),ite_self]
    · intro w _
      rw [(hp S).1]
      have he : (∀ i ∈ U.image r, c.pack w i = z i) ↔ ∀ a ∈ U, w.1 a = c.read z a := by
        simp only [forall_mem_image, packRole, Equiv.symm_apply_eq, Code.read]
      simp only [he]
  have ho := hm ∅
  rw [image_empty] at ho
  have hc (a : R) (U : Finset R) (z : Asgn V) :
      cond (p.mass ∅) {r a} (U.image r) z = cpK K a U (c.read z) := by
    rw [cond, cpK, ← ho, ← ho, image_insert, singleton_union]
  let x := c.pack (ones,default)
  have hx : c.read x = ones := c.read_pack _
  have tr := p.transfer hv x (by
    intro U z
    rw [ho]; exact (margK_pos _ _ _ _).ne')
  have he := hm {0} {0,1} x
  simp only [image_insert,image_singleton,hx] at he
  rw [he] at tr
  rw [← tr]
  have hu (z : Asgn V) (a : R) (v : B) :
      c.read (Function.update z (r a) ((c.role a).symm v)) =
        Function.update (c.read z) a v := by
    funext b
    by_cases h : b = a
    · subst b; simp [Code.read]
    · simp [Code.read,h,c.inj.ne h]
  have su (a : R) (z : Asgn V) (f : Asgn V → ℝ) :
      ∑ w ∈ off {r a} z, f w = ∑ b : B, f (Function.update z (r a) ((c.role a).symm b)) := by
    rw [show ({r a} : Finset _) = insert (r a) ∅ by rfl,sum_off_insert (notMem_empty _),off_empty,sum_singleton]
    exact (Equiv.sum_comp (c.role a).symm (fun v => f (Function.update z (r a) v))).symm
  have sab (z : Asgn V) (f : Asgn V → ℝ) :
      ∑ w ∈ off {r 2,r 3} z, f w = ∑ b : B, ∑ a : B,
        f (Function.update (Function.update z (r 3) ((c.role 3).symm b)) (r 2) ((c.role 2).symm a)) := by
    rw [sum_off_insert (show r 2 ∉ ({r 3} : Finset _) by simp [c.inj.ne (show (2:R) ≠ 3 by decide)]), su 3]
    apply sum_congr rfl
    intro b _
    exact (Equiv.sum_comp (c.role 2).symm (fun v =>
      f (Function.update (Function.update z (r 3) ((c.role 3).symm b)) (r 2) v))).symm
  have es (U : Finset (Fin n)) (A : Formula (Fin n)) (z : Asgn V) :
      (Formula.sum U A).eval (p.mass ∅) z = ∑ w ∈ off U z, A.eval (p.mass ∅) w := rfl
  simp only [F, Formula.map, es, Formula.eval_mul, Formula.eval_prob, hc]
  simp only [image_insert, image_singleton, sab, su 0, hu, hx, smallF, tab, ab]

theorem requiredEq (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (K : Kernel m) (hl : ∀ j, Hidden r (l j)) (u : Uses G r l K) :
    smallF K = margK K {0} {0,1} ones := by
  classical
  let card (i : Fin n) := if Hidden r i then Fintype.card (Packet l i) else 2
  let c : Code G r l (fun i => Fin (card i)) :=
    { inj := hr
      hid := hl
      role := fun a => Fintype.equivOfCardEq (by
        simp [card,B,show ¬Hidden r (r a) from fun h => h ⟨a,rfl⟩])
      box := fun i h => Fintype.equivOfCardEq (by simp [card,h]) }
  exact smallEq c K u acy (hv card)

-- Integer weights for binary tables on the projected edges.
abbrev Inputs (m : ℕ) := R → List (Wire m)

-- The cap keeps the table positive for arbitrary input lists. In the
-- certificates each list has length at most three, so the cap is inactive.
def score (w : World m) (p : List (Wire m)) :=
  min 16 ((1 + (p.map (fun j => (valW w j).val)).sum)^2)
def wt (P : Inputs m) (a : R) (w : World m) (v : B) :=
  if v = 1 then score w (P a) else 17 - score w (P a)

def trial (P : Inputs m) : Kernel m where
  q a w v := (wt P a w v : ℝ) / 17
  pos a w v := by
    apply div_pos _ (by norm_num)
    apply Nat.cast_pos.mpr
    unfold wt score
    have h : 0 < (1 + ((P a).map fun j => (valW w j).val).sum)^2 := pow_pos (by omega) _
    split <;> omega
  one a w := by
    have h : score w (P a) ≤ 17 := le_trans (min_le_left _ _) (by decide)
    simp [B,Fin.sum_univ_two,wt,Nat.cast_sub h]
    ring

theorem uses_trial (P : Inputs m)
    (h : ∀ a, ∀ j ∈ P a, Path G r (origin r l j) (r a)) : Uses G r l (trial P) := by
  intro a w w' e
  funext v
  have he : score w (P a) = score w' (P a) := by
    unfold score
    rw [List.map_congr_left (l := P a) (g := fun j => (valW w' j).val)
      (f := fun j => (valW w j).val) (fun j hj => congrArg Fin.val (e j (h a j hj)))]
  simp only [trial, wt, he]

-- Compute binary sums recursively, accumulating integer numerators
-- until division is necessary. The flag d omits the table for T.
def total : {k : ℕ} → ((Fin k → B) → ℕ) → ℕ
| 0, f => f default
| k+1, f => total (k := k) (fun w => f (Fin.cons (0:B) w)) +
            total (k := k) (fun w => f (Fin.cons (1:B) w))

theorem total_sum (k : ℕ) (f : (Fin k → B) → ℕ) : total f = ∑ w, f w := by
  induction k with
  | zero => rw [total,Fintype.sum_unique]; apply congrArg f; exact Subsingleton.elim _ _
  | succ k ih =>
    rw [total, ih, ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => B)) f,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    rfl

def nw (P : Inputs m) (d : Bool) (w : World m) :=
  (if d then 1 else wt P 0 w (w.1 0)) *
    wt P 1 w (w.1 1) * wt P 2 w (w.1 2) * wt P 3 w (w.1 3)
def num (P : Inputs m) (d : Bool) (U : List R) (z : Obs) :=
  total (k := 4) (fun o => if U.all (fun a => o a == z a) then
    total (k := m) (fun h => nw P d (o,h)) else 0)
def den (m : ℕ) (d : Bool) : ℕ := 2^m * (if d then 17^3 else 17^4)
def trSet (d : Bool) : Finset R := if d then {0} else ∅

theorem law_trial (P : Inputs m) (d : Bool) (w : World m) :
    Code.law (trial P) (trSet d) w = (nw P d w : ℝ) / den m d := by
  have e : (univ \ ({0} : Finset R)) = ({1,2,3} : Finset R) := by decide
  cases d <;>
    simp [Code.law,trSet,nw,den,e,Fin.prod_univ_four,trial,show (1:R) ≠ 2 by decide,
      show (1:R) ≠ 3 by decide,show (2:R) ≠ 3 by decide,div_eq_mul_inv] <;> ring

theorem num_eq (P : Inputs m) (d : Bool) (U : List R) (z : Obs) :
    margK (trial P) (trSet d) U.toFinset z = (num P d U z : ℝ) / den m d := by
  simp only [margK,World,Fintype.sum_prod_type,num,total_sum,List.mem_toFinset,
    List.all_eq_true,beq_iff_eq,Nat.cast_sum,Finset.sum_div,law_trial]
  apply sum_congr rfl
  intro o _
  by_cases h : ∀ a ∈ U, o a = z a
  · simp only [ite_eq_left h, Nat.cast_sum,Finset.sum_div]
  · simp [h]

def cq (P : Inputs m) (a : R) (U : List R) (z : Obs) : ℚ :=
  num P false (a::U) z / (num P false U z : ℚ)

def fq (P : Inputs m) : ℚ :=
  let f := fun b a => cq P 2 [0] (ab a b) *
    (cq P 1 [0,2,3] (ab a b) *
      (cq P 3 [0] (tab 0 a b) * cq P 0 [2] (tab 0 a b) +
       cq P 3 [0] (tab 1 a b) * cq P 0 [2] (tab 1 a b)))
  f 0 0 + f 0 1 + (f 1 0 + f 1 1)

def bad (P : Inputs m) : Prop :=
  fq P ≠ num P true [0,1] ones / (den m true : ℚ)
instance (P : Inputs m) : Decidable (bad P) := by unfold bad; infer_instance

theorem refute (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (P : Inputs m) (hl : ∀ j, Hidden r (l j))
    (h : ∀ a, ∀ j ∈ P a, Path G r (origin r l j) (r a)) (hb : bad P) : False := by
  have e := requiredEq acy hr hv (trial P) hl (uses_trial P h)
  have hc (a : R) (U : List R) (z : Obs) :
      (cq P a U z : ℝ) = cpK (trial P) a U.toFinset z := by
    have hn : (den m false : ℝ) ≠ 0 := by
      simp [den]
    rw [cq,cpK,← List.toFinset_cons]
    change _ = margK _ (trSet false) _ _ / margK _ (trSet false) _ _
    rw [num_eq, num_eq, div_div_div_cancel_right₀ hn]
    simp
  have ef : (fq P : ℝ) = smallF (trial P) := by
    simp only [fq,Rat.cast_add,Rat.cast_mul,hc,smallF,Fin.sum_univ_two,
      List.toFinset_cons,List.toFinset_nil,insert_empty_eq]
  apply hb
  apply Rat.cast_injective (α := ℝ)
  rw [ef,e]
  exact (num_eq P true [0,1] ones).trans (by simp)


theorem allR {P : R → Prop} : (∀ a, P a) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  rw [Fin.forall_fin_succ]
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

-- The 65 counterexample certificates. In each input vector, the four
-- lists are ordered T, Y, A, B. A left input reads another role and a
-- right input reads the indicated fair bit. Each no-lemma uses only the
-- paths and forks in its hypotheses, irrespective of other edges.
def input0 : Inputs 0 := ![[.inl 1], [], [], []]
theorem gap0 : bad input0 := by decide +kernel
theorem no0 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ydt : Path G r (r 1) (r 0)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input0 (l := sources) ?_ ?_ gap0
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input0, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ydt

def input1 : Inputs 1 := ![[.inr 0], [.inr 0], [], []]
theorem gap1 : bad input1 := by decide +kernel
theorem no1 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tfy : Fork G r 0 1) : False := by
  obtain ⟨s12,h12,p12,q12⟩ := tfy
  let sources : Fin 1 → Fin n := ![s12]
  refine refute acy hr hv input1 (l := sources) ?_ ?_ gap1
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h12
  · rw [allR]
    simp only [input1, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨p12, q12⟩

def input2 : Inputs 0 := ![[], [.inl 0], [], [.inl 1]]
theorem gap2 : bad input2 := by decide +kernel
theorem no2 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tdy : Path G r (r 0) (r 1)) (ydb : Path G r (r 1) (r 3)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input2 (l := sources) ?_ ?_ gap2
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input2, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨tdy, ydb⟩

def input3 : Inputs 0 := ![[], [], [], [.inl 0, .inl 1]]
theorem gap3 : bad input3 := by decide +kernel
theorem no3 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tdb : Path G r (r 0) (r 3)) (ydb : Path G r (r 1) (r 3)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input3 (l := sources) ?_ ?_ gap3
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input3, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨tdb, ydb⟩

def input4 : Inputs 0 := ![[], [.inl 3], [], [.inl 0]]
theorem gap4 : bad input4 := by decide +kernel
theorem no4 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tdb : Path G r (r 0) (r 3)) (bdy : Path G r (r 3) (r 1)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input4 (l := sources) ?_ ?_ gap4
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input4, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨bdy, tdb⟩

def input5 : Inputs 1 := ![[], [.inr 0], [], [.inl 0, .inr 0]]
theorem gap5 : bad input5 := by decide +kernel
theorem no5 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tdb : Path G r (r 0) (r 3)) (yfb : Fork G r 1 3) : False := by
  obtain ⟨s16,h16,p16,q16⟩ := yfb
  let sources : Fin 1 → Fin n := ![s16]
  refine refute acy hr hv input5 (l := sources) ?_ ?_ gap5
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h16
  · rw [allR]
    simp only [input5, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨p16, ⟨tdb, q16⟩⟩

def input6 : Inputs 0 := ![[], [], [.inl 1], [.inl 1]]
theorem gap6 : bad input6 := by decide +kernel
theorem no6 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (yda : Path G r (r 1) (r 2)) (ydb : Path G r (r 1) (r 3)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input6 (l := sources) ?_ ?_ gap6
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input6, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨yda, ydb⟩

def input7 : Inputs 0 := ![[.inl 2], [], [.inl 1], []]
theorem gap7 : bad input7 := by decide +kernel
theorem no7 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (yda : Path G r (r 1) (r 2)) (adt : Path G r (r 2) (r 0)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input7 (l := sources) ?_ ?_ gap7
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input7, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨adt, yda⟩

def input8 : Inputs 0 := ![[], [.inl 3], [.inl 1], []]
theorem gap8 : bad input8 := by decide +kernel
theorem no8 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (yda : Path G r (r 1) (r 2)) (bdy : Path G r (r 3) (r 1)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input8 (l := sources) ?_ ?_ gap8
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input8, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨bdy, yda⟩

def input9 : Inputs 0 := ![[], [], [.inl 1, .inl 3], []]
theorem gap9 : bad input9 := by decide +kernel
theorem no9 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (yda : Path G r (r 1) (r 2)) (bda : Path G r (r 3) (r 2)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input9 (l := sources) ?_ ?_ gap9
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input9, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨yda, bda⟩

def input10 : Inputs 1 := ![[], [.inr 0], [.inl 1], [.inr 0]]
theorem gap10 : bad input10 := by decide +kernel
theorem no10 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (yda : Path G r (r 1) (r 2)) (yfb : Fork G r 1 3) : False := by
  obtain ⟨s16,h16,p16,q16⟩ := yfb
  let sources : Fin 1 → Fin n := ![s16]
  refine refute acy hr hv input10 (l := sources) ?_ ?_ gap10
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h16
  · rw [allR]
    simp only [input10, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨p16, yda, q16⟩

def input11 : Inputs 1 := ![[], [], [.inl 1, .inr 0], [.inr 0]]
theorem gap11 : bad input11 := by decide +kernel
theorem no11 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (yda : Path G r (r 1) (r 2)) (afb : Fork G r 2 3) : False := by
  obtain ⟨s17,h17,p17,q17⟩ := afb
  let sources : Fin 1 → Fin n := ![s17]
  refine refute acy hr hv input11 (l := sources) ?_ ?_ gap11
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h17
  · rw [allR]
    simp only [input11, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨yda, p17⟩, q17⟩

def input12 : Inputs 0 := ![[], [.inl 2], [], [.inl 1]]
theorem gap12 : bad input12 := by decide +kernel
theorem no12 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ydb : Path G r (r 1) (r 3)) (ady : Path G r (r 2) (r 1)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input12 (l := sources) ?_ ?_ gap12
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input12, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨ady, ydb⟩

def input13 : Inputs 0 := ![[], [], [], [.inl 1, .inl 2]]
theorem gap13 : bad input13 := by decide +kernel
theorem no13 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ydb : Path G r (r 1) (r 3)) (adb : Path G r (r 2) (r 3)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input13 (l := sources) ?_ ?_ gap13
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input13, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨ydb, adb⟩

def input14 : Inputs 1 := ![[.inr 0], [], [], [.inl 1, .inr 0]]
theorem gap14 : bad input14 := by decide +kernel
theorem no14 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ydb : Path G r (r 1) (r 3)) (tfb : Fork G r 0 3) : False := by
  obtain ⟨s14,h14,p14,q14⟩ := tfb
  let sources : Fin 1 → Fin n := ![s14]
  refine refute acy hr hv input14 (l := sources) ?_ ?_ gap14
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h14
  · rw [allR]
    simp only [input14, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨p14, ⟨ydb, q14⟩⟩

def input15 : Inputs 1 := ![[], [.inr 0], [.inr 0], [.inl 1]]
theorem gap15 : bad input15 := by decide +kernel
theorem no15 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ydb : Path G r (r 1) (r 3)) (yfa : Fork G r 1 2) : False := by
  obtain ⟨s15,h15,p15,q15⟩ := yfa
  let sources : Fin 1 → Fin n := ![s15]
  refine refute acy hr hv input15 (l := sources) ?_ ?_ gap15
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h15
  · rw [allR]
    simp only [input15, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨p15, q15, ydb⟩

def input16 : Inputs 1 := ![[], [], [.inr 0], [.inl 1, .inr 0]]
theorem gap16 : bad input16 := by decide +kernel
theorem no16 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ydb : Path G r (r 1) (r 3)) (afb : Fork G r 2 3) : False := by
  obtain ⟨s17,h17,p17,q17⟩ := afb
  let sources : Fin 1 → Fin n := ![s17]
  refine refute acy hr hv input16 (l := sources) ?_ ?_ gap16
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h17
  · rw [allR]
    simp only [input16, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨p17, ⟨ydb, q17⟩⟩

def input17 : Inputs 0 := ![[.inl 2], [.inl 2], [], []]
theorem gap17 : bad input17 := by decide +kernel
theorem no17 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adt : Path G r (r 2) (r 0)) (ady : Path G r (r 2) (r 1)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input17 (l := sources) ?_ ?_ gap17
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input17, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨adt, ady⟩

def input18 : Inputs 1 := ![[.inl 2], [.inr 0], [.inr 0], []]
theorem gap18 : bad input18 := by decide +kernel
theorem no18 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adt : Path G r (r 2) (r 0)) (yfa : Fork G r 1 2) : False := by
  obtain ⟨s15,h15,p15,q15⟩ := yfa
  let sources : Fin 1 → Fin n := ![s15]
  refine refute acy hr hv input18 (l := sources) ?_ ?_ gap18
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h15
  · rw [allR]
    simp only [input18, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨adt, p15, q15⟩

def input19 : Inputs 1 := ![[.inr 0], [.inl 2], [.inr 0], []]
theorem gap19 : bad input19 := by decide +kernel
theorem no19 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ady : Path G r (r 2) (r 1)) (tfa : Fork G r 0 2) : False := by
  obtain ⟨s13,h13,p13,q13⟩ := tfa
  let sources : Fin 1 → Fin n := ![s13]
  refine refute acy hr hv input19 (l := sources) ?_ ?_ gap19
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h13
  · rw [allR]
    simp only [input19, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨p13, ady, q13⟩

def input20 : Inputs 1 := ![[], [.inr 0], [], [.inl 2, .inr 0]]
theorem gap20 : bad input20 := by decide +kernel
theorem no20 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adb : Path G r (r 2) (r 3)) (yfb : Fork G r 1 3) : False := by
  obtain ⟨s16,h16,p16,q16⟩ := yfb
  let sources : Fin 1 → Fin n := ![s16]
  refine refute acy hr hv input20 (l := sources) ?_ ?_ gap20
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h16
  · rw [allR]
    simp only [input20, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨p16, ⟨adb, q16⟩⟩

def input21 : Inputs 1 := ![[], [.inr 0], [.inl 3, .inr 0], []]
theorem gap21 : bad input21 := by decide +kernel
theorem no21 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (bda : Path G r (r 3) (r 2)) (yfa : Fork G r 1 2) : False := by
  obtain ⟨s15,h15,p15,q15⟩ := yfa
  let sources : Fin 1 → Fin n := ![s15]
  refine refute acy hr hv input21 (l := sources) ?_ ?_ gap21
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h15
  · rw [allR]
    simp only [input21, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨p15, ⟨bda, q15⟩⟩

def input22 : Inputs 2 := ![[.inr 0], [.inr 1], [], [.inr 0, .inr 1]]
theorem gap22 : bad input22 := by decide +kernel
theorem no22 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tfb : Fork G r 0 3) (yfb : Fork G r 1 3) : False := by
  obtain ⟨s14,h14,p14,q14⟩ := tfb
  obtain ⟨s16,h16,p16,q16⟩ := yfb
  let sources : Fin 2 → Fin n := ![s14, s16]
  refine refute acy hr hv input22 (l := sources) ?_ ?_ gap22
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨h14, h16⟩
  · rw [allR]
    simp only [input22, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨p14, p16, ⟨q14, q16⟩⟩

def input23 : Inputs 2 := ![[], [.inr 0], [.inr 0, .inr 1], [.inr 1]]
theorem gap23 : bad input23 := by decide +kernel
theorem no23 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (yfa : Fork G r 1 2) (afb : Fork G r 2 3) : False := by
  obtain ⟨s15,h15,p15,q15⟩ := yfa
  obtain ⟨s17,h17,p17,q17⟩ := afb
  let sources : Fin 2 → Fin n := ![s15, s17]
  refine refute acy hr hv input23 (l := sources) ?_ ?_ gap23
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨h15, h17⟩
  · rw [allR]
    simp only [input23, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨p15, ⟨q15, p17⟩, q17⟩

def input24 : Inputs 2 := ![[], [.inr 0], [.inr 1], [.inr 0, .inr 1]]
theorem gap24 : bad input24 := by decide +kernel
theorem no24 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (yfb : Fork G r 1 3) (afb : Fork G r 2 3) : False := by
  obtain ⟨s16,h16,p16,q16⟩ := yfb
  obtain ⟨s17,h17,p17,q17⟩ := afb
  let sources : Fin 2 → Fin n := ![s16, s17]
  refine refute acy hr hv input24 (l := sources) ?_ ?_ gap24
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨h16, h17⟩
  · rw [allR]
    simp only [input24, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨p16, p17, ⟨q16, q17⟩⟩

def input25 : Inputs 0 := ![[.inl 3], [], [.inl 0], [.inl 1]]
theorem gap25 : bad input25 := by decide +kernel
theorem no25 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tda : Path G r (r 0) (r 2)) (ydb : Path G r (r 1) (r 3)) (bdt : Path G r (r 3) (r 0)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input25 (l := sources) ?_ ?_ gap25
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input25, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨bdt, tda, ydb⟩

def input26 : Inputs 0 := ![[], [.inl 3], [.inl 0], [.inl 2]]
theorem gap26 : bad input26 := by decide +kernel
theorem no26 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tda : Path G r (r 0) (r 2)) (adb : Path G r (r 2) (r 3)) (bdy : Path G r (r 3) (r 1)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input26 (l := sources) ?_ ?_ gap26
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input26, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨bdy, tda, adb⟩

def input27 : Inputs 0 := ![[.inl 3], [.inl 3], [.inl 0], []]
theorem gap27 : bad input27 := by decide +kernel
theorem no27 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tda : Path G r (r 0) (r 2)) (bdt : Path G r (r 3) (r 0)) (bdy : Path G r (r 3) (r 1)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input27 (l := sources) ?_ ?_ gap27
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input27, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨bdt, bdy, tda⟩

def input28 : Inputs 1 := ![[.inl 3], [.inr 0], [.inl 0], [.inr 0]]
theorem gap28 : bad input28 := by decide +kernel
theorem no28 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tda : Path G r (r 0) (r 2)) (bdt : Path G r (r 3) (r 0)) (yfb : Fork G r 1 3) : False := by
  obtain ⟨s16,h16,p16,q16⟩ := yfb
  let sources : Fin 1 → Fin n := ![s16]
  refine refute acy hr hv input28 (l := sources) ?_ ?_ gap28
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h16
  · rw [allR]
    simp only [input28, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨bdt, p16, tda, q16⟩

def input29 : Inputs 1 := ![[.inr 0], [.inl 3], [.inl 0], [.inr 0]]
theorem gap29 : bad input29 := by decide +kernel
theorem no29 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tda : Path G r (r 0) (r 2)) (bdy : Path G r (r 3) (r 1)) (tfb : Fork G r 0 3) : False := by
  obtain ⟨s14,h14,p14,q14⟩ := tfb
  let sources : Fin 1 → Fin n := ![s14]
  refine refute acy hr hv input29 (l := sources) ?_ ?_ gap29
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h14
  · rw [allR]
    simp only [input29, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨p14, bdy, tda, q14⟩

def input30 : Inputs 0 := ![[.inl 3], [], [.inl 1], [.inl 2]]
theorem gap30 : bad input30 := by decide +kernel
theorem no30 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (yda : Path G r (r 1) (r 2)) (adb : Path G r (r 2) (r 3)) (bdt : Path G r (r 3) (r 0)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input30 (l := sources) ?_ ?_ gap30
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input30, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨bdt, yda, adb⟩

def input31 : Inputs 1 := ![[.inl 3, .inr 0], [], [.inl 1, .inr 0], []]
theorem gap31 : bad input31 := by decide +kernel
theorem no31 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (yda : Path G r (r 1) (r 2)) (bdt : Path G r (r 3) (r 0)) (tfa : Fork G r 0 2) : False := by
  obtain ⟨s13,h13,p13,q13⟩ := tfa
  let sources : Fin 1 → Fin n := ![s13]
  refine refute acy hr hv input31 (l := sources) ?_ ?_ gap31
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h13
  · rw [allR]
    simp only [input31, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨bdt, p13⟩, ⟨yda, q13⟩⟩

def input32 : Inputs 2 := ![[.inr 0, .inr 1], [], [.inl 1, .inr 0], [.inr 1]]
theorem gap32 : bad input32 := by decide +kernel
theorem no32 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (yda : Path G r (r 1) (r 2)) (tfa : Fork G r 0 2) (tfb : Fork G r 0 3) : False := by
  obtain ⟨s13,h13,p13,q13⟩ := tfa
  obtain ⟨s14,h14,p14,q14⟩ := tfb
  let sources : Fin 2 → Fin n := ![s13, s14]
  refine refute acy hr hv input32 (l := sources) ?_ ?_ gap32
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨h13, h14⟩
  · rw [allR]
    simp only [input32, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨p13, p14⟩, ⟨yda, q13⟩, q14⟩

def input33 : Inputs 0 := ![[.inl 2, .inl 3], [], [], [.inl 1]]
theorem gap33 : bad input33 := by decide +kernel
theorem no33 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ydb : Path G r (r 1) (r 3)) (adt : Path G r (r 2) (r 0)) (bdt : Path G r (r 3) (r 0)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input33 (l := sources) ?_ ?_ gap33
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input33, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨adt, bdt⟩, ydb⟩

def input34 : Inputs 0 := ![[.inl 2], [], [.inl 3], [.inl 1]]
theorem gap34 : bad input34 := by decide +kernel
theorem no34 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ydb : Path G r (r 1) (r 3)) (adt : Path G r (r 2) (r 0)) (bda : Path G r (r 3) (r 2)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input34 (l := sources) ?_ ?_ gap34
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input34, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨adt, bda, ydb⟩

def input35 : Inputs 0 := ![[.inl 3], [], [.inl 3], [.inl 1]]
theorem gap35 : bad input35 := by decide +kernel
theorem no35 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ydb : Path G r (r 1) (r 3)) (bdt : Path G r (r 3) (r 0)) (bda : Path G r (r 3) (r 2)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input35 (l := sources) ?_ ?_ gap35
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input35, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨bdt, bda, ydb⟩

def input36 : Inputs 1 := ![[.inl 3, .inr 0], [], [.inr 0], [.inl 1]]
theorem gap36 : bad input36 := by decide +kernel
theorem no36 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ydb : Path G r (r 1) (r 3)) (bdt : Path G r (r 3) (r 0)) (tfa : Fork G r 0 2) : False := by
  obtain ⟨s13,h13,p13,q13⟩ := tfa
  let sources : Fin 1 → Fin n := ![s13]
  refine refute acy hr hv input36 (l := sources) ?_ ?_ gap36
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h13
  · rw [allR]
    simp only [input36, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨bdt, p13⟩, q13, ydb⟩

def input37 : Inputs 0 := ![[.inl 2], [.inl 3], [], [.inl 2]]
theorem gap37 : bad input37 := by decide +kernel
theorem no37 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adt : Path G r (r 2) (r 0)) (adb : Path G r (r 2) (r 3)) (bdy : Path G r (r 3) (r 1)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input37 (l := sources) ?_ ?_ gap37
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input37, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨adt, bdy, adb⟩

def input38 : Inputs 0 := ![[.inl 2, .inl 3], [.inl 3], [], []]
theorem gap38 : bad input38 := by decide +kernel
theorem no38 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adt : Path G r (r 2) (r 0)) (bdt : Path G r (r 3) (r 0)) (bdy : Path G r (r 3) (r 1)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input38 (l := sources) ?_ ?_ gap38
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input38, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨adt, bdt⟩, bdy⟩

def input39 : Inputs 1 := ![[.inl 2, .inl 3], [.inr 0], [], [.inr 0]]
theorem gap39 : bad input39 := by decide +kernel
theorem no39 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adt : Path G r (r 2) (r 0)) (bdt : Path G r (r 3) (r 0)) (yfb : Fork G r 1 3) : False := by
  obtain ⟨s16,h16,p16,q16⟩ := yfb
  let sources : Fin 1 → Fin n := ![s16]
  refine refute acy hr hv input39 (l := sources) ?_ ?_ gap39
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h16
  · rw [allR]
    simp only [input39, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨adt, bdt⟩, p16, q16⟩

def input40 : Inputs 0 := ![[.inl 2], [.inl 3], [.inl 3], []]
theorem gap40 : bad input40 := by decide +kernel
theorem no40 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adt : Path G r (r 2) (r 0)) (bdy : Path G r (r 3) (r 1)) (bda : Path G r (r 3) (r 2)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input40 (l := sources) ?_ ?_ gap40
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input40, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨adt, bdy, bda⟩

def input41 : Inputs 1 := ![[.inl 2, .inr 0], [.inl 3], [], [.inr 0]]
theorem gap41 : bad input41 := by decide +kernel
theorem no41 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adt : Path G r (r 2) (r 0)) (bdy : Path G r (r 3) (r 1)) (tfb : Fork G r 0 3) : False := by
  obtain ⟨s14,h14,p14,q14⟩ := tfb
  let sources : Fin 1 → Fin n := ![s14]
  refine refute acy hr hv input41 (l := sources) ?_ ?_ gap41
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h14
  · rw [allR]
    simp only [input41, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨adt, p14⟩, bdy, q14⟩

def input42 : Inputs 1 := ![[.inl 2], [.inl 3], [.inr 0], [.inr 0]]
theorem gap42 : bad input42 := by decide +kernel
theorem no42 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adt : Path G r (r 2) (r 0)) (bdy : Path G r (r 3) (r 1)) (afb : Fork G r 2 3) : False := by
  obtain ⟨s17,h17,p17,q17⟩ := afb
  let sources : Fin 1 → Fin n := ![s17]
  refine refute acy hr hv input42 (l := sources) ?_ ?_ gap42
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h17
  · rw [allR]
    simp only [input42, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨adt, bdy, p17, q17⟩

def input43 : Inputs 1 := ![[.inl 2], [.inr 0], [.inl 3], [.inr 0]]
theorem gap43 : bad input43 := by decide +kernel
theorem no43 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adt : Path G r (r 2) (r 0)) (bda : Path G r (r 3) (r 2)) (yfb : Fork G r 1 3) : False := by
  obtain ⟨s16,h16,p16,q16⟩ := yfb
  let sources : Fin 1 → Fin n := ![s16]
  refine refute acy hr hv input43 (l := sources) ?_ ?_ gap43
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h16
  · rw [allR]
    simp only [input43, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨adt, p16, bda, q16⟩

def input44 : Inputs 0 := ![[.inl 3], [.inl 2], [], [.inl 2]]
theorem gap44 : bad input44 := by decide +kernel
theorem no44 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ady : Path G r (r 2) (r 1)) (adb : Path G r (r 2) (r 3)) (bdt : Path G r (r 3) (r 0)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input44 (l := sources) ?_ ?_ gap44
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input44, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨bdt, ady, adb⟩

def input45 : Inputs 0 := ![[], [.inl 2, .inl 3], [], [.inl 2]]
theorem gap45 : bad input45 := by decide +kernel
theorem no45 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ady : Path G r (r 2) (r 1)) (adb : Path G r (r 2) (r 3)) (bdy : Path G r (r 3) (r 1)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input45 (l := sources) ?_ ?_ gap45
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input45, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨ady, bdy⟩, adb⟩

def input46 : Inputs 0 := ![[.inl 3], [.inl 2], [.inl 3], []]
theorem gap46 : bad input46 := by decide +kernel
theorem no46 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ady : Path G r (r 2) (r 1)) (bdt : Path G r (r 3) (r 0)) (bda : Path G r (r 3) (r 2)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input46 (l := sources) ?_ ?_ gap46
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input46, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨bdt, ady, bda⟩

def input47 : Inputs 1 := ![[.inl 3], [.inl 2], [.inr 0], [.inr 0]]
theorem gap47 : bad input47 := by decide +kernel
theorem no47 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ady : Path G r (r 2) (r 1)) (bdt : Path G r (r 3) (r 0)) (afb : Fork G r 2 3) : False := by
  obtain ⟨s17,h17,p17,q17⟩ := afb
  let sources : Fin 1 → Fin n := ![s17]
  refine refute acy hr hv input47 (l := sources) ?_ ?_ gap47
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h17
  · rw [allR]
    simp only [input47, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨bdt, ady, p17, q17⟩

def input48 : Inputs 0 := ![[], [.inl 2, .inl 3], [.inl 3], []]
theorem gap48 : bad input48 := by decide +kernel
theorem no48 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ady : Path G r (r 2) (r 1)) (bdy : Path G r (r 3) (r 1)) (bda : Path G r (r 3) (r 2)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input48 (l := sources) ?_ ?_ gap48
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input48, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨ady, bdy⟩, bda⟩

def input49 : Inputs 1 := ![[], [.inl 2, .inl 3], [.inr 0], [.inr 0]]
theorem gap49 : bad input49 := by decide +kernel
theorem no49 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ady : Path G r (r 2) (r 1)) (bdy : Path G r (r 3) (r 1)) (afb : Fork G r 2 3) : False := by
  obtain ⟨s17,h17,p17,q17⟩ := afb
  let sources : Fin 1 → Fin n := ![s17]
  refine refute acy hr hv input49 (l := sources) ?_ ?_ gap49
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h17
  · rw [allR]
    simp only [input49, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨ady, bdy⟩, p17, q17⟩

def input50 : Inputs 1 := ![[.inr 0], [.inl 2], [.inl 3], [.inr 0]]
theorem gap50 : bad input50 := by decide +kernel
theorem no50 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ady : Path G r (r 2) (r 1)) (bda : Path G r (r 3) (r 2)) (tfb : Fork G r 0 3) : False := by
  obtain ⟨s14,h14,p14,q14⟩ := tfb
  let sources : Fin 1 → Fin n := ![s14]
  refine refute acy hr hv input50 (l := sources) ?_ ?_ gap50
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h14
  · rw [allR]
    simp only [input50, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨p14, ady, bda, q14⟩

def input51 : Inputs 1 := ![[], [.inl 2, .inr 0], [.inl 3], [.inr 0]]
theorem gap51 : bad input51 := by decide +kernel
theorem no51 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ady : Path G r (r 2) (r 1)) (bda : Path G r (r 3) (r 2)) (yfb : Fork G r 1 3) : False := by
  obtain ⟨s16,h16,p16,q16⟩ := yfb
  let sources : Fin 1 → Fin n := ![s16]
  refine refute acy hr hv input51 (l := sources) ?_ ?_ gap51
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h16
  · rw [allR]
    simp only [input51, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨ady, p16⟩, bda, q16⟩

def input52 : Inputs 0 := ![[.inl 3], [.inl 3], [], [.inl 2]]
theorem gap52 : bad input52 := by decide +kernel
theorem no52 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adb : Path G r (r 2) (r 3)) (bdt : Path G r (r 3) (r 0)) (bdy : Path G r (r 3) (r 1)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input52 (l := sources) ?_ ?_ gap52
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input52, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨bdt, bdy, adb⟩

def input53 : Inputs 1 := ![[.inl 3], [.inr 0], [.inr 0], [.inl 2]]
theorem gap53 : bad input53 := by decide +kernel
theorem no53 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adb : Path G r (r 2) (r 3)) (bdt : Path G r (r 3) (r 0)) (yfa : Fork G r 1 2) : False := by
  obtain ⟨s15,h15,p15,q15⟩ := yfa
  let sources : Fin 1 → Fin n := ![s15]
  refine refute acy hr hv input53 (l := sources) ?_ ?_ gap53
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h15
  · rw [allR]
    simp only [input53, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨bdt, p15, q15, adb⟩

def input54 : Inputs 1 := ![[.inr 0], [.inl 3], [.inr 0], [.inl 2]]
theorem gap54 : bad input54 := by decide +kernel
theorem no54 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adb : Path G r (r 2) (r 3)) (bdy : Path G r (r 3) (r 1)) (tfa : Fork G r 0 2) : False := by
  obtain ⟨s13,h13,p13,q13⟩ := tfa
  let sources : Fin 1 → Fin n := ![s13]
  refine refute acy hr hv input54 (l := sources) ?_ ?_ gap54
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h13
  · rw [allR]
    simp only [input54, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨p13, bdy, q13, adb⟩

def input55 : Inputs 1 := ![[], [.inl 3, .inr 0], [.inr 0], [.inl 2]]
theorem gap55 : bad input55 := by decide +kernel
theorem no55 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (adb : Path G r (r 2) (r 3)) (bdy : Path G r (r 3) (r 1)) (yfa : Fork G r 1 2) : False := by
  obtain ⟨s15,h15,p15,q15⟩ := yfa
  let sources : Fin 1 → Fin n := ![s15]
  refine refute acy hr hv input55 (l := sources) ?_ ?_ gap55
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h15
  · rw [allR]
    simp only [input55, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
    exact ⟨⟨bdy, p15⟩, q15, adb⟩

def input56 : Inputs 0 := ![[.inl 3], [.inl 3], [.inl 3], []]
theorem gap56 : bad input56 := by decide +kernel
theorem no56 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (bdt : Path G r (r 3) (r 0)) (bdy : Path G r (r 3) (r 1)) (bda : Path G r (r 3) (r 2)) : False := by
  let sources : Fin 0 → Fin n := ![]
  refine refute acy hr hv input56 (l := sources) ?_ ?_ gap56
  · intro j; exact Fin.elim0 j
  · rw [allR]
    simp only [input56, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨bdt, bdy, bda⟩

def input57 : Inputs 1 := ![[.inl 3, .inr 0], [.inl 3], [.inr 0], []]
theorem gap57 : bad input57 := by decide +kernel
theorem no57 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (bdt : Path G r (r 3) (r 0)) (bdy : Path G r (r 3) (r 1)) (tfa : Fork G r 0 2) : False := by
  obtain ⟨s13,h13,p13,q13⟩ := tfa
  let sources : Fin 1 → Fin n := ![s13]
  refine refute acy hr hv input57 (l := sources) ?_ ?_ gap57
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h13
  · rw [allR]
    simp only [input57, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨bdt, p13⟩, bdy, q13⟩

def input58 : Inputs 1 := ![[.inl 3], [.inl 3], [.inr 0], [.inr 0]]
theorem gap58 : bad input58 := by decide +kernel
theorem no58 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (bdt : Path G r (r 3) (r 0)) (bdy : Path G r (r 3) (r 1)) (afb : Fork G r 2 3) : False := by
  obtain ⟨s17,h17,p17,q17⟩ := afb
  let sources : Fin 1 → Fin n := ![s17]
  refine refute acy hr hv input58 (l := sources) ?_ ?_ gap58
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h17
  · rw [allR]
    simp only [input58, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨bdt, bdy, p17, q17⟩

def input59 : Inputs 1 := ![[.inl 3], [.inr 0], [.inl 3], [.inr 0]]
theorem gap59 : bad input59 := by decide +kernel
theorem no59 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (bdt : Path G r (r 3) (r 0)) (bda : Path G r (r 3) (r 2)) (yfb : Fork G r 1 3) : False := by
  obtain ⟨s16,h16,p16,q16⟩ := yfb
  let sources : Fin 1 → Fin n := ![s16]
  refine refute acy hr hv input59 (l := sources) ?_ ?_ gap59
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h16
  · rw [allR]
    simp only [input59, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨bdt, p16, bda, q16⟩

def input60 : Inputs 2 := ![[.inl 3, .inr 0], [.inr 1], [.inr 0, .inr 1], []]
theorem gap60 : bad input60 := by decide +kernel
theorem no60 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (bdt : Path G r (r 3) (r 0)) (tfa : Fork G r 0 2) (yfa : Fork G r 1 2) : False := by
  obtain ⟨s13,h13,p13,q13⟩ := tfa
  obtain ⟨s15,h15,p15,q15⟩ := yfa
  let sources : Fin 2 → Fin n := ![s13, s15]
  refine refute acy hr hv input60 (l := sources) ?_ ?_ gap60
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨h13, h15⟩
  · rw [allR]
    simp only [input60, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨bdt, p13⟩, p15, ⟨q13, q15⟩⟩

def input61 : Inputs 2 := ![[.inl 3, .inr 0], [.inr 1], [.inr 0], [.inr 1]]
theorem gap61 : bad input61 := by decide +kernel
theorem no61 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (bdt : Path G r (r 3) (r 0)) (tfa : Fork G r 0 2) (yfb : Fork G r 1 3) : False := by
  obtain ⟨s13,h13,p13,q13⟩ := tfa
  obtain ⟨s16,h16,p16,q16⟩ := yfb
  let sources : Fin 2 → Fin n := ![s13, s16]
  refine refute acy hr hv input61 (l := sources) ?_ ?_ gap61
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨h13, h16⟩
  · rw [allR]
    simp only [input61, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨bdt, p13⟩, p16, q13, q16⟩

def input62 : Inputs 1 := ![[.inr 0], [.inl 3], [.inl 3], [.inr 0]]
theorem gap62 : bad input62 := by decide +kernel
theorem no62 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (bdy : Path G r (r 3) (r 1)) (bda : Path G r (r 3) (r 2)) (tfb : Fork G r 0 3) : False := by
  obtain ⟨s14,h14,p14,q14⟩ := tfb
  let sources : Fin 1 → Fin n := ![s14]
  refine refute acy hr hv input62 (l := sources) ?_ ?_ gap62
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact h14
  · rw [allR]
    simp only [input62, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨p14, bdy, bda, q14⟩

def input63 : Inputs 2 := ![[.inr 0, .inr 1], [.inl 3], [.inr 0], [.inr 1]]
theorem gap63 : bad input63 := by decide +kernel
theorem no63 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (bdy : Path G r (r 3) (r 1)) (tfa : Fork G r 0 2) (tfb : Fork G r 0 3) : False := by
  obtain ⟨s13,h13,p13,q13⟩ := tfa
  obtain ⟨s14,h14,p14,q14⟩ := tfb
  let sources : Fin 2 → Fin n := ![s13, s14]
  refine refute acy hr hv input63 (l := sources) ?_ ?_ gap63
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨h13, h14⟩
  · rw [allR]
    simp only [input63, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨p13, p14⟩, bdy, q13, q14⟩

def input64 : Inputs 3 := ![[.inr 0, .inr 1], [.inr 2], [.inr 0, .inr 2], [.inr 1]]
theorem gap64 : bad input64 := by decide +kernel
theorem no64 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (tfa : Fork G r 0 2) (tfb : Fork G r 0 3) (yfa : Fork G r 1 2) : False := by
  obtain ⟨s13,h13,p13,q13⟩ := tfa
  obtain ⟨s14,h14,p14,q14⟩ := tfb
  obtain ⟨s15,h15,p15,q15⟩ := yfa
  let sources : Fin 3 → Fin n := ![s13, s14, s15]
  refine refute acy hr hv input64 (l := sources) ?_ ?_ gap64
  · simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
    exact ⟨h13, h14, h15⟩
  · rw [allR]
    simp only [input64, Matrix.cons_val, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨p13, p14⟩, p15, ⟨q13, q15⟩, q14⟩


-- Colors 1 and 2 separate the endpoints. Color 0 is outside the
-- ancestral set. A conditioned role carries the color of its parents.
abbrev Color := Fin 3
def Painted (G : Graph (Fin n)) (r : R → Fin n) (c : R → Color) (i : Fin n) (k : Color) :=
  ∃ a, c a ≠ 0 ∧ c a = k ∧ (i = r a ∨ Hidden r i ∧ Path G r i (r a))

-- A hidden ancestor inherits the color of any live role it reaches
-- without passing another role. Fork compatibility makes this unique.
-- For every surviving parent edge the parent has the child color unless
-- the parent is conditioned on. This also handles co-parents in moralAdj.
theorem sepDir {Z : Finset R} {c : R → Color} {x y : R}
    (hr : Function.Injective r)
    (hx : c x ≠ 0) (hy : c y ≠ 0) (hne : c x ≠ c y)
    (hz : ∀ a ∈ Z, c a ≠ 0)
    (hd : ∀ a b, Path G r (r a) (r b) → a ∉ Z → c b ≠ 0 → c a = c b)
    (hf : ∀ a b, Fork G r a b → c a ≠ 0 → c b ≠ 0 → c a = c b) :
    DSepDir G {r x} {r y} (Z.image r) := by
  let S : Finset (Fin n) := {r x} ∪ {r y} ∪ Z.image r
  let P := Painted G r c
  have base (a : R) (h : c a ≠ 0) : P (r a) (c a) :=
    ⟨a,h,rfl,Or.inl rfl⟩
  have uniq {i : Fin n} {j k : Color} (p : P i j) (q : P i k) : j = k := by
    obtain ⟨a,ha,rfl,h|⟨hi,pa⟩⟩ := p <;> obtain ⟨b,hb,rfl,g|⟨hj,pb⟩⟩ := q
    · rw [hr (h.symm.trans g)]
    · exact (hj ⟨a,h.symm⟩).elim
    · exact (hi ⟨b,g.symm⟩).elim
    · exact hf a b ⟨i,hi,pa,pb⟩ ha hb
  have up {i j : Fin n} {k : Color} (e : i ∈ G j) (p : P j k) (hi : i ∉ Z.image r) :
      P i k := by
    obtain ⟨a,ha,rfl,h⟩ := p
    have t : Path G r i (r a) := by
      rcases h with rfl|⟨hj,pj⟩
      · exact .edge e
      · exact .more e hj pj
    by_cases h : ∃ b, r b = i
    · obtain ⟨b,rfl⟩ := h
      have eq := hd b a t (fun h => hi (mem_image_of_mem _ h)) ha
      rw [← eq]
      exact base _ (eq.symm ▸ ha)
    · exact ⟨a,ha,rfl,Or.inr ⟨h,t⟩⟩
  have known : ∀ d : ℕ, ∀ i ∈ (addParents G)^[d] S, ∃ k, P i k := by
    intro d
    induction d with
    | zero =>
      intro i hi
      change i ∈ S at hi
      simp only [S,mem_union,mem_singleton,mem_image] at hi
      rcases hi with (rfl|rfl)|⟨a,ha,rfl⟩
      · exact ⟨_,base _ hx⟩
      · exact ⟨_,base _ hy⟩
      · exact ⟨_,base _ (hz _ ha)⟩
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with h|h
      · exact ih _ h
      simp only [mem_filter] at h
      obtain ⟨j,hj,e⟩ := h.2
      obtain ⟨k,p⟩ := ih _ hj
      by_cases h : i ∈ Z.image r
      · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
        exact ⟨_,base _ (hz _ ha)⟩
      · exact ⟨_,up e p h⟩
  have step {i j : Fin n} (hi : i ∉ Z.image r) (hj : j ∉ Z.image r)
      (adj : moralAdj G (ancestors G S) i j) (p : P i (c x)) : P j (c x) := by
    rcases adj with ⟨_,aj,e|e|⟨w,aw,e,f⟩⟩
    · exact up e p hj
    · obtain ⟨k,q⟩ := known _ _ aj
      rw [uniq p (up e q hi)]
      exact q
    · obtain ⟨k,q⟩ := known _ _ aw
      rw [uniq p (up e q hi)]
      exact up f q hj
  have reach : ∀ d : ℕ, ∀ i ∈ (addNeighbours G (ancestors G S) (Z.image r))^[d]
      ({r x} \ Z.image r), i ∉ Z.image r ∧ P i (c x) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hi
      rw [mem_singleton] at h
      exact ⟨h',h.symm ▸ base _ hx⟩
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      rcases mem_union.mp hi with h|h
      · exact ih _ h
      simp only [mem_filter] at h
      obtain ⟨hn,j,hj,e⟩ := h.2
      exact ⟨hn,step (ih _ hj).1 hn e (ih _ hj).2⟩
  apply Finset.disjoint_left.mpr
  intro i hi h
  obtain rfl := mem_singleton.mp (Finset.mem_sdiff.mp h).1
  exact hne (uniq (reach _ _ hi).2 (base _ hy))

theorem path_cut {I O : Finset R} {i j : Fin n}
    (h : Path (under (bar G (I.image r)) (O.image r)) r i j) :
    Path G r i j ∧ i ∉ O.image r ∧ j ∉ I.image r := by
  induction h with
  | edge e =>
    obtain ⟨e,f⟩ := Finset.mem_sdiff.mp e
    unfold bar at e
    split at e
    · simp at e
    · exact ⟨.edge e,f,‹_›⟩
  | more e hn _ ih =>
    obtain ⟨e,f⟩ := Finset.mem_sdiff.mp e
    unfold bar at e
    split at e
    · simp at e
    · exact ⟨.more e hn ih.1,f,ih.2.2⟩

-- A false flag denotes a directed path and a true flag denotes a fork.
-- A clean certificate lists absent links covering all color conflicts
-- that the intervention cuts and conditioning have not already removed.
abbrev Link := Bool × R × R
def present (G : Graph (Fin n)) (r : R → Fin n) (e : Link) : Prop :=
  if e.1 then Fork G r e.2.1 e.2.2 else Path G r (r e.2.1) (r e.2.2)
def Absent (G : Graph (Fin n)) (r : R → Fin n) (L : List Link) :=
  ∀ e ∈ L, ¬ present G r e

def clean (L : List Link) (c : R → Color) (I O : List R) (x y : R) (Z : List R) :=
  c x ≠ 0 ∧ c y ≠ 0 ∧ c x ≠ c y ∧ (∀ a : R, a ∈ Z → c a ≠ 0) ∧
  (∀ a b, a ∉ O → b ∉ I → a ∉ Z → c b ≠ 0 → c a ≠ c b → (false,a,b) ∈ L) ∧
  (∀ a b, a ∉ I → b ∉ I → c a ≠ 0 → c b ≠ 0 → c a ≠ c b →
    (true,a,b) ∈ L ∨ (true,b,a) ∈ L)
instance (L : List Link) (c : R → Color) (I O : List R) (x y : R) (Z : List R) :
    Decidable (clean L c I O x y Z) := by
  unfold clean
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ inferInstance inferInstance))))

theorem paint {L : List Link} (hr : Function.Injective r) (ha : Absent G r L)
    (c : R → Color) {I O : List R} {x y : R} {Z : List R}
    (h : clean L c I O x y Z) :
    (Crit.dsep ⟨I,O⟩ [x] [y] Z).Holds G r := by
  obtain ⟨hx,hy,hn,hz,hd,hf⟩ := h
  let H := under (bar G (I.toFinset.image r)) (O.toFinset.image r)
  have hd' (a b : R) (p : Path H r (r a) (r b)) (z : a ∉ Z.toFinset)
      (e : c b ≠ 0) : c a = c b := by
    obtain ⟨p',u,v⟩ := path_cut p
    by_contra ne
    apply ha (false,a,b) _ p'
    exact hd a b (fun m => u (mem_image_of_mem _ (List.mem_toFinset.mpr m)))
      (fun m => v (mem_image_of_mem _ (List.mem_toFinset.mpr m)))
      (fun m => z (List.mem_toFinset.mpr m)) e ne
  have hf' (a b : R) (p : Fork H r a b) (d : c a ≠ 0) (e : c b ≠ 0) : c a = c b := by
    obtain ⟨i,hi,p,q⟩ := p
    obtain ⟨p',_,u⟩ := path_cut p
    obtain ⟨q',_,v⟩ := path_cut q
    by_contra ne
    rcases hf a b (fun m => u (mem_image_of_mem _ (List.mem_toFinset.mpr m)))
      (fun m => v (mem_image_of_mem _ (List.mem_toFinset.mpr m))) d e ne with l|l
    · exact ha _ l (show Fork G r a b from ⟨i,hi,p',q'⟩)
    · exact ha _ l (show Fork G r b a from ⟨i,hi,q',p'⟩)
  have hz' : ∀ a ∈ Z.toFinset, c a ≠ 0 := fun a h => hz a (List.mem_toFinset.mp h)
  have rr (U : List R) : roleSet r U = U.toFinset.image r := by
    ext i; simp [roleSet]
  rw [Crit.Holds,Mut.graph,rr I,rr O,rr Z,roleSet_cons,roleSet_cons,roleSet_nil]
  exact ⟨sepDir hr hx hy hn hz' hd' hf',sepDir hr hy hx hn.symm hz' hd' hf'⟩
-- The 18 sufficient sets of missing links. Each paint application gives
-- one coloring for a specific separation in the chosen disjunct.
theorem ok0 (hr : Function.Injective r)
    (h3 : ¬ Path G r (r 1) (r 0)) (h5 : ¬ Path G r (r 1) (r 3))
    (h6 : ¬ Path G r (r 2) (r 0)) (h7 : ¬ Path G r (r 2) (r 1))
    (h9 : ¬ Path G r (r 3) (r 0)) (h10 : ¬ Path G r (r 3) (r 1))
    (h11 : ¬ Path G r (r 3) (r 2)) (h12 : ¬ Fork G r 0 1)
    (h14 : ¬ Fork G r 0 3) (h16 : ¬ Fork G r 1 3)
    (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,1,0), (false,1,3), (false,2,0), (false,2,1), (false,3,0), (false,3,1), (false,3,2), (true,0,1), (true,0,3), (true,1,3), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h3, h5, h6, h7, h9, h10, h11, h12, h14, h16, h17⟩
  unfold C
  refine Or.inl ⟨?_,?_⟩
  · exact paint hr ha ![1, 2, 0, 0] (by decide +kernel)
  · exact paint hr ha ![1, 1, 1, 2] (by decide +kernel)

theorem ok1 (hr : Function.Injective r)
    (h3 : ¬ Path G r (r 1) (r 0)) (h4 : ¬ Path G r (r 1) (r 2))
    (h5 : ¬ Path G r (r 1) (r 3)) (h7 : ¬ Path G r (r 2) (r 1))
    (h10 : ¬ Path G r (r 3) (r 1)) (h12 : ¬ Fork G r 0 1)
    (h15 : ¬ Fork G r 1 2) (h16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,1,0), (false,1,2), (false,1,3), (false,2,1), (false,3,1), (true,0,1), (true,1,2), (true,1,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h3, h4, h5, h7, h10, h12, h15, h16⟩
  unfold C
  refine Or.inl ⟨?_,?_⟩
  · exact paint hr ha ![1, 2, 1, 1] (by decide +kernel)
  · exact paint hr ha ![2, 1, 2, 2] (by decide +kernel)

theorem ok2 (hr : Function.Injective r)
    (h3 : ¬ Path G r (r 1) (r 0)) (h5 : ¬ Path G r (r 1) (r 3))
    (h6 : ¬ Path G r (r 2) (r 0)) (h9 : ¬ Path G r (r 3) (r 0))
    (h10 : ¬ Path G r (r 3) (r 1)) (h11 : ¬ Path G r (r 3) (r 2))
    (h12 : ¬ Fork G r 0 1) (h13 : ¬ Fork G r 0 2)
    (h16 : ¬ Fork G r 1 3) (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,1,0), (false,1,3), (false,2,0), (false,3,0), (false,3,1), (false,3,2), (true,0,1), (true,0,2), (true,1,3), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h3, h5, h6, h9, h10, h11, h12, h13, h16, h17⟩
  unfold C
  refine Or.inl ⟨?_,?_⟩
  · exact paint hr ha ![1, 2, 2, 0] (by decide +kernel)
  · exact paint hr ha ![2, 1, 1, 2] (by decide +kernel)

theorem ok3 (hr : Function.Injective r)
    (h3 : ¬ Path G r (r 1) (r 0)) (h4 : ¬ Path G r (r 1) (r 2))
    (h5 : ¬ Path G r (r 1) (r 3)) (h6 : ¬ Path G r (r 2) (r 0))
    (h9 : ¬ Path G r (r 3) (r 0)) (h10 : ¬ Path G r (r 3) (r 1))
    (h11 : ¬ Path G r (r 3) (r 2)) (h12 : ¬ Fork G r 0 1)
    (h13 : ¬ Fork G r 0 2) (h15 : ¬ Fork G r 1 2)
    (h16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,1,0), (false,1,2), (false,1,3), (false,2,0), (false,3,0), (false,3,1), (false,3,2), (true,0,1), (true,0,2), (true,1,2), (true,1,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h3, h4, h5, h6, h9, h10, h11, h12, h13, h15, h16⟩
  unfold C
  refine Or.inl ⟨?_,?_⟩
  · exact paint hr ha ![1, 2, 2, 0] (by decide +kernel)
  · exact paint hr ha ![2, 1, 2, 2] (by decide +kernel)

theorem ok4 (hr : Function.Injective r)
    (h3 : ¬ Path G r (r 1) (r 0)) (h5 : ¬ Path G r (r 1) (r 3))
    (h6 : ¬ Path G r (r 2) (r 0)) (h8 : ¬ Path G r (r 2) (r 3))
    (h10 : ¬ Path G r (r 3) (r 1)) (h11 : ¬ Path G r (r 3) (r 2))
    (h12 : ¬ Fork G r 0 1) (h13 : ¬ Fork G r 0 2)
    (h16 : ¬ Fork G r 1 3) (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,1,0), (false,1,3), (false,2,0), (false,2,3), (false,3,1), (false,3,2), (true,0,1), (true,0,2), (true,1,3), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h3, h5, h6, h8, h10, h11, h12, h13, h16, h17⟩
  unfold C
  refine Or.inl ⟨?_,?_⟩
  · exact paint hr ha ![1, 2, 2, 1] (by decide +kernel)
  · exact paint hr ha ![2, 1, 1, 2] (by decide +kernel)

theorem ok5 (hr : Function.Injective r)
    (h3 : ¬ Path G r (r 1) (r 0)) (h4 : ¬ Path G r (r 1) (r 2))
    (h5 : ¬ Path G r (r 1) (r 3)) (h6 : ¬ Path G r (r 2) (r 0))
    (h9 : ¬ Path G r (r 3) (r 0)) (h10 : ¬ Path G r (r 3) (r 1))
    (h12 : ¬ Fork G r 0 1) (h13 : ¬ Fork G r 0 2)
    (h14 : ¬ Fork G r 0 3) (h15 : ¬ Fork G r 1 2)
    (h16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,1,0), (false,1,2), (false,1,3), (false,2,0), (false,3,0), (false,3,1), (true,0,1), (true,0,2), (true,0,3), (true,1,2), (true,1,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h3, h4, h5, h6, h9, h10, h12, h13, h14, h15, h16⟩
  unfold C
  refine Or.inl ⟨?_,?_⟩
  · exact paint hr ha ![1, 2, 2, 2] (by decide +kernel)
  · exact paint hr ha ![1, 1, 2, 2] (by decide +kernel)

theorem ok6 (hr : Function.Injective r)
    (h2 : ¬ Path G r (r 0) (r 3)) (h3 : ¬ Path G r (r 1) (r 0))
    (h4 : ¬ Path G r (r 1) (r 2)) (h5 : ¬ Path G r (r 1) (r 3))
    (h6 : ¬ Path G r (r 2) (r 0)) (h7 : ¬ Path G r (r 2) (r 1))
    (h8 : ¬ Path G r (r 2) (r 3)) (h9 : ¬ Path G r (r 3) (r 0))
    (h12 : ¬ Fork G r 0 1) (h14 : ¬ Fork G r 0 3)
    (h15 : ¬ Fork G r 1 2) (h16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,3), (false,1,0), (false,1,2), (false,1,3), (false,2,0), (false,2,1), (false,2,3), (false,3,0), (true,0,1), (true,0,3), (true,1,2), (true,1,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h12, h14, h15, h16⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inr ?_,Or.inl ?_⟩
  · exact paint hr ha ![1, 0, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 0, 1] (by decide +kernel)
  · exact paint hr ha ![1, 0, 0, 2] (by decide +kernel)
  · exact paint hr ha ![2, 1, 2, 2] (by decide +kernel)

theorem ok7 (hr : Function.Injective r)
    (h2 : ¬ Path G r (r 0) (r 3)) (h3 : ¬ Path G r (r 1) (r 0))
    (h4 : ¬ Path G r (r 1) (r 2)) (h5 : ¬ Path G r (r 1) (r 3))
    (h6 : ¬ Path G r (r 2) (r 0)) (h7 : ¬ Path G r (r 2) (r 1))
    (h8 : ¬ Path G r (r 2) (r 3)) (h9 : ¬ Path G r (r 3) (r 0))
    (h12 : ¬ Fork G r 0 1) (h14 : ¬ Fork G r 0 3)
    (h15 : ¬ Fork G r 1 2) (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,3), (false,1,0), (false,1,2), (false,1,3), (false,2,0), (false,2,1), (false,2,3), (false,3,0), (true,0,1), (true,0,3), (true,1,2), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h12, h14, h15, h17⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inr ?_,Or.inl ?_⟩
  · exact paint hr ha ![1, 0, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 0, 0, 2] (by decide +kernel)
  · exact paint hr ha ![2, 1, 2, 1] (by decide +kernel)

theorem ok8 (hr : Function.Injective r)
    (h2 : ¬ Path G r (r 0) (r 3)) (h3 : ¬ Path G r (r 1) (r 0))
    (h4 : ¬ Path G r (r 1) (r 2)) (h5 : ¬ Path G r (r 1) (r 3))
    (h6 : ¬ Path G r (r 2) (r 0)) (h7 : ¬ Path G r (r 2) (r 1))
    (h8 : ¬ Path G r (r 2) (r 3)) (h9 : ¬ Path G r (r 3) (r 0))
    (h11 : ¬ Path G r (r 3) (r 2)) (h12 : ¬ Fork G r 0 1)
    (h14 : ¬ Fork G r 0 3) (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,3), (false,1,0), (false,1,2), (false,1,3), (false,2,0), (false,2,1), (false,2,3), (false,3,0), (false,3,2), (true,0,1), (true,0,3), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h2, h3, h4, h5, h6, h7, h8, h9, h11, h12, h14, h17⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inr ?_,Or.inr ?_⟩
  · exact paint hr ha ![1, 0, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 0, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 0, 1, 2] (by decide +kernel)

theorem ok9 (hr : Function.Injective r)
    (h2 : ¬ Path G r (r 0) (r 3)) (h3 : ¬ Path G r (r 1) (r 0))
    (h4 : ¬ Path G r (r 1) (r 2)) (h5 : ¬ Path G r (r 1) (r 3))
    (h7 : ¬ Path G r (r 2) (r 1)) (h8 : ¬ Path G r (r 2) (r 3))
    (h9 : ¬ Path G r (r 3) (r 0)) (h11 : ¬ Path G r (r 3) (r 2))
    (h12 : ¬ Fork G r 0 1) (h14 : ¬ Fork G r 0 3)
    (h15 : ¬ Fork G r 1 2) (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,3), (false,1,0), (false,1,2), (false,1,3), (false,2,1), (false,2,3), (false,3,0), (false,3,2), (true,0,1), (true,0,3), (true,1,2), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h2, h3, h4, h5, h7, h8, h9, h11, h12, h14, h15, h17⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inr ?_,Or.inl ?_⟩
  · exact paint hr ha ![1, 0, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 1, 2] (by decide +kernel)
  · exact paint hr ha ![1, 0, 1, 2] (by decide +kernel)
  · exact paint hr ha ![2, 1, 2, 1] (by decide +kernel)

theorem ok10 (hr : Function.Injective r)
    (h1 : ¬ Path G r (r 0) (r 2)) (h2 : ¬ Path G r (r 0) (r 3))
    (h3 : ¬ Path G r (r 1) (r 0)) (h4 : ¬ Path G r (r 1) (r 2))
    (h5 : ¬ Path G r (r 1) (r 3)) (h6 : ¬ Path G r (r 2) (r 0))
    (h8 : ¬ Path G r (r 2) (r 3)) (h11 : ¬ Path G r (r 3) (r 2))
    (h12 : ¬ Fork G r 0 1) (h13 : ¬ Fork G r 0 2)
    (h16 : ¬ Fork G r 1 3) (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,2), (false,0,3), (false,1,0), (false,1,2), (false,1,3), (false,2,0), (false,2,3), (false,3,2), (true,0,1), (true,0,2), (true,1,3), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h1, h2, h3, h4, h5, h6, h8, h11, h12, h13, h16, h17⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inl ?_,Or.inr ?_⟩
  · exact paint hr ha ![1, 0, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 2, 1] (by decide +kernel)
  · exact paint hr ha ![1, 0, 2, 1] (by decide +kernel)
  · exact paint hr ha ![2, 0, 1, 2] (by decide +kernel)

theorem ok11 (hr : Function.Injective r)
    (h1 : ¬ Path G r (r 0) (r 2)) (h2 : ¬ Path G r (r 0) (r 3))
    (h3 : ¬ Path G r (r 1) (r 0)) (h4 : ¬ Path G r (r 1) (r 2))
    (h5 : ¬ Path G r (r 1) (r 3)) (h6 : ¬ Path G r (r 2) (r 0))
    (h8 : ¬ Path G r (r 2) (r 3)) (h11 : ¬ Path G r (r 3) (r 2))
    (h12 : ¬ Fork G r 0 1) (h13 : ¬ Fork G r 0 2)
    (h14 : ¬ Fork G r 0 3) (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,2), (false,0,3), (false,1,0), (false,1,2), (false,1,3), (false,2,0), (false,2,3), (false,3,2), (true,0,1), (true,0,2), (true,0,3), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h1, h2, h3, h4, h5, h6, h8, h11, h12, h13, h14, h17⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inl ?_,Or.inr ?_⟩
  · exact paint hr ha ![1, 0, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 2, 2] (by decide +kernel)
  · exact paint hr ha ![1, 0, 2, 1] (by decide +kernel)
  · exact paint hr ha ![2, 0, 1, 2] (by decide +kernel)

theorem ok12 (hr : Function.Injective r)
    (h2 : ¬ Path G r (r 0) (r 3)) (h3 : ¬ Path G r (r 1) (r 0))
    (h4 : ¬ Path G r (r 1) (r 2)) (h5 : ¬ Path G r (r 1) (r 3))
    (h6 : ¬ Path G r (r 2) (r 0)) (h8 : ¬ Path G r (r 2) (r 3))
    (h9 : ¬ Path G r (r 3) (r 0)) (h11 : ¬ Path G r (r 3) (r 2))
    (h12 : ¬ Fork G r 0 1) (h13 : ¬ Fork G r 0 2)
    (h14 : ¬ Fork G r 0 3) (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,3), (false,1,0), (false,1,2), (false,1,3), (false,2,0), (false,2,3), (false,3,0), (false,3,2), (true,0,1), (true,0,2), (true,0,3), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h2, h3, h4, h5, h6, h8, h9, h11, h12, h13, h14, h17⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inr ?_,Or.inr ?_⟩
  · exact paint hr ha ![1, 0, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 2, 2] (by decide +kernel)
  · exact paint hr ha ![1, 0, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 0, 1, 2] (by decide +kernel)

theorem ok13 (hr : Function.Injective r)
    (h1 : ¬ Path G r (r 0) (r 2)) (h2 : ¬ Path G r (r 0) (r 3))
    (h3 : ¬ Path G r (r 1) (r 0)) (h4 : ¬ Path G r (r 1) (r 2))
    (h5 : ¬ Path G r (r 1) (r 3)) (h6 : ¬ Path G r (r 2) (r 0))
    (h7 : ¬ Path G r (r 2) (r 1)) (h9 : ¬ Path G r (r 3) (r 0))
    (h11 : ¬ Path G r (r 3) (r 2)) (h12 : ¬ Fork G r 0 1)
    (h13 : ¬ Fork G r 0 2) (h15 : ¬ Fork G r 1 2)
    (h16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,2), (false,0,3), (false,1,0), (false,1,2), (false,1,3), (false,2,0), (false,2,1), (false,3,0), (false,3,2), (true,0,1), (true,0,2), (true,1,2), (true,1,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h9, h11, h12, h13, h15, h16⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inl ?_,Or.inl ?_⟩
  · exact paint hr ha ![1, 0, 2, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 1, 1] (by decide +kernel)
  · exact paint hr ha ![1, 0, 2, 0] (by decide +kernel)
  · exact paint hr ha ![2, 1, 2, 2] (by decide +kernel)

theorem ok14 (hr : Function.Injective r)
    (h1 : ¬ Path G r (r 0) (r 2)) (h2 : ¬ Path G r (r 0) (r 3))
    (h3 : ¬ Path G r (r 1) (r 0)) (h4 : ¬ Path G r (r 1) (r 2))
    (h5 : ¬ Path G r (r 1) (r 3)) (h6 : ¬ Path G r (r 2) (r 0))
    (h7 : ¬ Path G r (r 2) (r 1)) (h9 : ¬ Path G r (r 3) (r 0))
    (h12 : ¬ Fork G r 0 1) (h13 : ¬ Fork G r 0 2)
    (h14 : ¬ Fork G r 0 3) (h15 : ¬ Fork G r 1 2)
    (h16 : ¬ Fork G r 1 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,2), (false,0,3), (false,1,0), (false,1,2), (false,1,3), (false,2,0), (false,2,1), (false,3,0), (true,0,1), (true,0,2), (true,0,3), (true,1,2), (true,1,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h9, h12, h13, h14, h15, h16⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inl ?_,Or.inl ?_⟩
  · exact paint hr ha ![1, 0, 2, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 1, 1] (by decide +kernel)
  · exact paint hr ha ![1, 0, 2, 2] (by decide +kernel)
  · exact paint hr ha ![1, 1, 2, 2] (by decide +kernel)

theorem ok15 (hr : Function.Injective r)
    (h0 : ¬ Path G r (r 0) (r 1)) (h1 : ¬ Path G r (r 0) (r 2))
    (h2 : ¬ Path G r (r 0) (r 3)) (h3 : ¬ Path G r (r 1) (r 0))
    (h4 : ¬ Path G r (r 1) (r 2)) (h6 : ¬ Path G r (r 2) (r 0))
    (h7 : ¬ Path G r (r 2) (r 1)) (h8 : ¬ Path G r (r 2) (r 3))
    (h11 : ¬ Path G r (r 3) (r 2)) (h12 : ¬ Fork G r 0 1)
    (h13 : ¬ Fork G r 0 2) (h14 : ¬ Fork G r 0 3)
    (h15 : ¬ Fork G r 1 2) (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,1), (false,0,2), (false,0,3), (false,1,0), (false,1,2), (false,2,0), (false,2,1), (false,2,3), (false,3,2), (true,0,1), (true,0,2), (true,0,3), (true,1,2), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h0, h1, h2, h3, h4, h6, h7, h8, h11, h12, h13, h14, h15, h17⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inl ?_,Or.inl ?_⟩
  · exact paint hr ha ![1, 2, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 1, 2, 1] (by decide +kernel)
  · exact paint hr ha ![1, 1, 2, 1] (by decide +kernel)

theorem ok16 (hr : Function.Injective r)
    (h0 : ¬ Path G r (r 0) (r 1)) (h2 : ¬ Path G r (r 0) (r 3))
    (h3 : ¬ Path G r (r 1) (r 0)) (h4 : ¬ Path G r (r 1) (r 2))
    (h6 : ¬ Path G r (r 2) (r 0)) (h7 : ¬ Path G r (r 2) (r 1))
    (h8 : ¬ Path G r (r 2) (r 3)) (h9 : ¬ Path G r (r 3) (r 0))
    (h12 : ¬ Fork G r 0 1) (h14 : ¬ Fork G r 0 3)
    (h15 : ¬ Fork G r 1 2) (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,1), (false,0,3), (false,1,0), (false,1,2), (false,2,0), (false,2,1), (false,2,3), (false,3,0), (true,0,1), (true,0,3), (true,1,2), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h0, h2, h3, h4, h6, h7, h8, h9, h12, h14, h15, h17⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inr ?_,Or.inl ?_⟩
  · exact paint hr ha ![1, 2, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 0, 2] (by decide +kernel)
  · exact paint hr ha ![2, 1, 2, 1] (by decide +kernel)

theorem ok17 (hr : Function.Injective r)
    (h0 : ¬ Path G r (r 0) (r 1)) (h2 : ¬ Path G r (r 0) (r 3))
    (h3 : ¬ Path G r (r 1) (r 0)) (h4 : ¬ Path G r (r 1) (r 2))
    (h7 : ¬ Path G r (r 2) (r 1)) (h8 : ¬ Path G r (r 2) (r 3))
    (h9 : ¬ Path G r (r 3) (r 0)) (h11 : ¬ Path G r (r 3) (r 2))
    (h12 : ¬ Fork G r 0 1) (h14 : ¬ Fork G r 0 3)
    (h15 : ¬ Fork G r 1 2) (h17 : ¬ Fork G r 2 3) :
    C.Holds G r := by
  have ha : Absent G r [(false,0,1), (false,0,3), (false,1,0), (false,1,2), (false,2,1), (false,2,3), (false,3,0), (false,3,2), (true,0,1), (true,0,3), (true,1,2), (true,2,3)] := by
    simp only [Absent,List.forall_mem_cons,List.not_mem_nil,false_implies, implies_true, and_true]
    exact ⟨h0, h2, h3, h4, h7, h8, h9, h11, h12, h14, h15, h17⟩
  unfold C
  refine Or.inr ⟨?_,?_,Or.inr ?_,Or.inl ?_⟩
  · exact paint hr ha ![1, 2, 0, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 1, 2] (by decide +kernel)
  · exact paint hr ha ![1, 2, 1, 2] (by decide +kernel)
  · exact paint hr ha ![2, 1, 2, 1] (by decide +kernel)

-- Propagate the excluded patterns until one of the colorings applies.
-- Here e and n are branch hypotheses and derived absences, respectively.
theorem necessary : Formula.Necessary F C := by
  intro n G acy r hr hv
  have n3 : ¬ Path G r (r 1) (r 0) := fun p3 => no0 acy hr hv p3
  have n12 : ¬ Fork G r 0 1 := fun p12 => no1 acy hr hv p12
  by_cases e5 : Path G r (r 1) (r 3)
  · have n0 : ¬ Path G r (r 0) (r 1) := fun p0 => no2 acy hr hv p0 e5
    have n2 : ¬ Path G r (r 0) (r 3) := fun p2 => no3 acy hr hv p2 e5
    have n4 : ¬ Path G r (r 1) (r 2) := fun p4 => no6 acy hr hv p4 e5
    have n7 : ¬ Path G r (r 2) (r 1) := fun p7 => no12 acy hr hv e5 p7
    have n8 : ¬ Path G r (r 2) (r 3) := fun p8 => no13 acy hr hv e5 p8
    have n14 : ¬ Fork G r 0 3 := fun p14 => no14 acy hr hv e5 p14
    have n15 : ¬ Fork G r 1 2 := fun p15 => no15 acy hr hv e5 p15
    have n17 : ¬ Fork G r 2 3 := fun p17 => no16 acy hr hv e5 p17
    by_cases e9 : Path G r (r 3) (r 0)
    · have n1 : ¬ Path G r (r 0) (r 2) := fun p1 => no25 acy hr hv p1 e5 e9
      have n6 : ¬ Path G r (r 2) (r 0) := fun p6 => no33 acy hr hv e5 p6 e9
      have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no35 acy hr hv e5 e9 p11
      have n13 : ¬ Fork G r 0 2 := fun p13 => no36 acy hr hv e5 e9 p13
      exact ok15 hr n0 n1 n2 n3 n4 n6 n7 n8 n11 n12 n13 n14 n15 n17
    · by_cases e6 : Path G r (r 2) (r 0)
      · have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no34 acy hr hv e5 e6 p11
        exact ok17 hr n0 n2 n3 n4 n7 n8 e9 n11 n12 n14 n15 n17
      · exact ok16 hr n0 n2 n3 n4 e6 n7 n8 e9 n12 n14 n15 n17
  · by_cases e10 : Path G r (r 3) (r 1)
    · have n2 : ¬ Path G r (r 0) (r 3) := fun p2 => no4 acy hr hv p2 e10
      have n4 : ¬ Path G r (r 1) (r 2) := fun p4 => no8 acy hr hv p4 e10
      by_cases e9 : Path G r (r 3) (r 0)
      · have n1 : ¬ Path G r (r 0) (r 2) := fun p1 => no27 acy hr hv p1 e9 e10
        have n6 : ¬ Path G r (r 2) (r 0) := fun p6 => no38 acy hr hv p6 e9 e10
        have n8 : ¬ Path G r (r 2) (r 3) := fun p8 => no52 acy hr hv p8 e9 e10
        have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no56 acy hr hv e9 e10 p11
        have n13 : ¬ Fork G r 0 2 := fun p13 => no57 acy hr hv e9 e10 p13
        have n17 : ¬ Fork G r 2 3 := fun p17 => no58 acy hr hv e9 e10 p17
        by_cases e14 : Fork G r 0 3
        · have n16 : ¬ Fork G r 1 3 := fun p16 => no22 acy hr hv e14 p16
          exact ok10 hr n1 n2 n3 n4 e5 n6 n8 n11 n12 n13 n16 n17
        · exact ok11 hr n1 n2 n3 n4 e5 n6 n8 n11 n12 n13 e14 n17
      · by_cases e6 : Path G r (r 2) (r 0)
        · have n7 : ¬ Path G r (r 2) (r 1) := fun p7 => no17 acy hr hv e6 p7
          have n15 : ¬ Fork G r 1 2 := fun p15 => no18 acy hr hv e6 p15
          have n8 : ¬ Path G r (r 2) (r 3) := fun p8 => no37 acy hr hv e6 p8 e10
          have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no40 acy hr hv e6 e10 p11
          have n14 : ¬ Fork G r 0 3 := fun p14 => no41 acy hr hv e6 e10 p14
          have n17 : ¬ Fork G r 2 3 := fun p17 => no42 acy hr hv e6 e10 p17
          exact ok9 hr n2 n3 n4 e5 n7 n8 e9 n11 n12 n14 n15 n17
        · by_cases e8 : Path G r (r 2) (r 3)
          · have n16 : ¬ Fork G r 1 3 := fun p16 => no20 acy hr hv e8 p16
            have n1 : ¬ Path G r (r 0) (r 2) := fun p1 => no26 acy hr hv p1 e8 e10
            have n7 : ¬ Path G r (r 2) (r 1) := fun p7 => no45 acy hr hv p7 e8 e10
            have n13 : ¬ Fork G r 0 2 := fun p13 => no54 acy hr hv e8 e10 p13
            have n15 : ¬ Fork G r 1 2 := fun p15 => no55 acy hr hv e8 e10 p15
            by_cases e11 : Path G r (r 3) (r 2)
            · have n14 : ¬ Fork G r 0 3 := fun p14 => no62 acy hr hv e10 e11 p14
              exact ok14 hr n1 n2 n3 n4 e5 e6 n7 e9 n12 n13 n14 n15 n16
            · exact ok13 hr n1 n2 n3 n4 e5 e6 n7 e9 e11 n12 n13 n15 n16
          · by_cases e14 : Fork G r 0 3
            · have n16 : ¬ Fork G r 1 3 := fun p16 => no22 acy hr hv e14 p16
              have n1 : ¬ Path G r (r 0) (r 2) := fun p1 => no29 acy hr hv p1 e10 e14
              have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no62 acy hr hv e10 p11 e14
              have n13 : ¬ Fork G r 0 2 := fun p13 => no63 acy hr hv e10 p13 e14
              by_cases e17 : Fork G r 2 3
              · have n15 : ¬ Fork G r 1 2 := fun p15 => no23 acy hr hv p15 e17
                have n7 : ¬ Path G r (r 2) (r 1) := fun p7 => no49 acy hr hv p7 e10 e17
                exact ok13 hr n1 n2 n3 n4 e5 e6 n7 e9 n11 n12 n13 n15 n16
              · exact ok10 hr n1 n2 n3 n4 e5 e6 e8 n11 n12 n13 n16 e17
            · by_cases e7 : Path G r (r 2) (r 1)
              · have n13 : ¬ Fork G r 0 2 := fun p13 => no19 acy hr hv e7 p13
                have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no48 acy hr hv e7 e10 p11
                have n17 : ¬ Fork G r 2 3 := fun p17 => no49 acy hr hv e7 e10 p17
                exact ok12 hr n2 n3 n4 e5 e6 e8 e9 n11 n12 n13 e14 n17
              · by_cases e17 : Fork G r 2 3
                · have n15 : ¬ Fork G r 1 2 := fun p15 => no23 acy hr hv p15 e17
                  have n16 : ¬ Fork G r 1 3 := fun p16 => no24 acy hr hv p16 e17
                  exact ok6 hr n2 n3 n4 e5 e6 e7 e8 e9 n12 e14 n15 n16
                · by_cases e15 : Fork G r 1 2
                  · have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no21 acy hr hv p11 e15
                    exact ok8 hr n2 n3 n4 e5 e6 e7 e8 e9 n11 n12 e14 e17
                  · exact ok7 hr n2 n3 n4 e5 e6 e7 e8 e9 n12 e14 e15 e17
    · by_cases e16 : Fork G r 1 3
      · have n2 : ¬ Path G r (r 0) (r 3) := fun p2 => no5 acy hr hv p2 e16
        have n4 : ¬ Path G r (r 1) (r 2) := fun p4 => no10 acy hr hv p4 e16
        have n8 : ¬ Path G r (r 2) (r 3) := fun p8 => no20 acy hr hv p8 e16
        have n14 : ¬ Fork G r 0 3 := fun p14 => no22 acy hr hv p14 e16
        have n17 : ¬ Fork G r 2 3 := fun p17 => no24 acy hr hv e16 p17
        by_cases e9 : Path G r (r 3) (r 0)
        · have n1 : ¬ Path G r (r 0) (r 2) := fun p1 => no28 acy hr hv p1 e9 e16
          have n6 : ¬ Path G r (r 2) (r 0) := fun p6 => no39 acy hr hv p6 e9 e16
          have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no59 acy hr hv e9 p11 e16
          have n13 : ¬ Fork G r 0 2 := fun p13 => no61 acy hr hv e9 p13 e16
          exact ok11 hr n1 n2 n3 n4 e5 n6 n8 n11 n12 n13 n14 n17
        · by_cases e6 : Path G r (r 2) (r 0)
          · have n7 : ¬ Path G r (r 2) (r 1) := fun p7 => no17 acy hr hv e6 p7
            have n15 : ¬ Fork G r 1 2 := fun p15 => no18 acy hr hv e6 p15
            have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no43 acy hr hv e6 p11 e16
            exact ok9 hr n2 n3 n4 e5 n7 n8 e9 n11 n12 n14 n15 n17
          · by_cases e7 : Path G r (r 2) (r 1)
            · have n13 : ¬ Fork G r 0 2 := fun p13 => no19 acy hr hv e7 p13
              have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no51 acy hr hv e7 p11 e16
              exact ok12 hr n2 n3 n4 e5 e6 n8 e9 n11 n12 n13 n14 n17
            · by_cases e11 : Path G r (r 3) (r 2)
              · have n15 : ¬ Fork G r 1 2 := fun p15 => no21 acy hr hv e11 p15
                exact ok7 hr n2 n3 n4 e5 e6 e7 n8 e9 n12 n14 n15 n17
              · exact ok8 hr n2 n3 n4 e5 e6 e7 n8 e9 e11 n12 n14 n17
      · by_cases e4 : Path G r (r 1) (r 2)
        · have n6 : ¬ Path G r (r 2) (r 0) := fun p6 => no7 acy hr hv e4 p6
          have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no9 acy hr hv e4 p11
          have n17 : ¬ Fork G r 2 3 := fun p17 => no11 acy hr hv e4 p17
          by_cases e13 : Fork G r 0 2
          · have n7 : ¬ Path G r (r 2) (r 1) := fun p7 => no19 acy hr hv p7 e13
            have n9 : ¬ Path G r (r 3) (r 0) := fun p9 => no31 acy hr hv e4 p9 e13
            have n14 : ¬ Fork G r 0 3 := fun p14 => no32 acy hr hv e4 e13 p14
            exact ok0 hr n3 e5 n6 n7 n9 e10 n11 n12 n14 e16 n17
          · by_cases e9 : Path G r (r 3) (r 0)
            · have n8 : ¬ Path G r (r 2) (r 3) := fun p8 => no30 acy hr hv e4 p8 e9
              exact ok4 hr n3 e5 n6 n8 e10 n11 n12 e13 e16 n17
            · exact ok2 hr n3 e5 n6 e9 e10 n11 n12 e13 e16 n17
        · by_cases e15 : Fork G r 1 2
          · have n6 : ¬ Path G r (r 2) (r 0) := fun p6 => no18 acy hr hv p6 e15
            have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no21 acy hr hv p11 e15
            have n17 : ¬ Fork G r 2 3 := fun p17 => no23 acy hr hv e15 p17
            by_cases e13 : Fork G r 0 2
            · have n7 : ¬ Path G r (r 2) (r 1) := fun p7 => no19 acy hr hv p7 e13
              have n9 : ¬ Path G r (r 3) (r 0) := fun p9 => no60 acy hr hv p9 e13 e15
              have n14 : ¬ Fork G r 0 3 := fun p14 => no64 acy hr hv e13 p14 e15
              exact ok0 hr n3 e5 n6 n7 n9 e10 n11 n12 n14 e16 n17
            · by_cases e8 : Path G r (r 2) (r 3)
              · have n9 : ¬ Path G r (r 3) (r 0) := fun p9 => no53 acy hr hv e8 p9 e15
                exact ok2 hr n3 e5 n6 n9 e10 n11 n12 e13 e16 n17
              · exact ok4 hr n3 e5 n6 e8 e10 n11 n12 e13 e16 n17
          · by_cases e7 : Path G r (r 2) (r 1)
            · have n6 : ¬ Path G r (r 2) (r 0) := fun p6 => no17 acy hr hv p6 e7
              have n13 : ¬ Fork G r 0 2 := fun p13 => no19 acy hr hv e7 p13
              by_cases e9 : Path G r (r 3) (r 0)
              · have n8 : ¬ Path G r (r 2) (r 3) := fun p8 => no44 acy hr hv e7 p8 e9
                have n11 : ¬ Path G r (r 3) (r 2) := fun p11 => no46 acy hr hv e7 e9 p11
                have n17 : ¬ Fork G r 2 3 := fun p17 => no47 acy hr hv e7 e9 p17
                exact ok4 hr n3 e5 n6 n8 e10 n11 n12 n13 e16 n17
              · by_cases e11 : Path G r (r 3) (r 2)
                · have n14 : ¬ Fork G r 0 3 := fun p14 => no50 acy hr hv e7 e11 p14
                  exact ok5 hr n3 e4 e5 n6 e9 e10 n12 n13 n14 e15 e16
                · exact ok3 hr n3 e4 e5 n6 e9 e10 e11 n12 n13 e15 e16
            · exact ok1 hr n3 e4 e5 e7 e10 n12 e15 e16

end

end IdTheory.Discovered.Shape39

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape39.F IdTheory.Discovered.Shape39.C :=
  IdTheory.Discovered.Shape39.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape39.F IdTheory.Discovered.Shape39.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape39.necessary

#print axioms IdTheory.Discovered.Shape39.necessary
