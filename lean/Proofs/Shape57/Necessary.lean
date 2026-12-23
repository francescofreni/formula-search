import IdTheory
import IdTheory.Formula
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.FinCases

namespace IdTheory.Discovered.Shape57

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a) P(b) (P(t | a, b, y) P(y | a)) / ((sum_{y} P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 ∅) (.mul (.prob 3 ∅) (.div (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})) (.sum {1} (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((({T} ⊥ {B} | {A, Y} in G) ∧ ¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ({A} ⊥ {Y} | {T} in G) ∧ ({T} ⊥ {Y} | {} in G[under T])) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ ¬(T ∈ An(Y) in G))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2]))) (.or (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.and (.dsep ⟨[], []⟩ [2] [1] [0]) (.dsep ⟨[], [0]⟩ [0] [1] []))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.not (.anc ⟨[], []⟩ 0 1)))))
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

/- A wire is a nonempty directed path whose internal vertices are outside the
four roles. A fork has two such paths from a common hidden vertex. We allow
paths to overlap. A kit places k independent fair bits at hidden vertices,
possibly several at one vertex. The four role tables give the probability
of true in units of 1/6. Reads requires that each table use only signals
that can reach its role. -/
noncomputable section

abbrev R := Fin 4
abbrev Bits (k : ℕ) := Fin k → Bool
abbrev W (k : ℕ) := Bits 4 × Bits k

variable {n k : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def Hidden (r : R → Fin n) (i : Fin n) := ∀ a, r a ≠ i

inductive Wire (G : Graph (Fin n)) (r : R → Fin n) (u : Fin n) : Fin n → Prop
| edge {v} : u ∈ G v → Wire G r u v
| step {i v} : Wire G r u i → Hidden r i → i ∈ G v → Wire G r u v

def Arr (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  Wire G r (r a) (r b)

def Fork (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, Hidden r i ∧ Wire G r i (r a) ∧ Wire G r i (r b)

theorem Fork.rev {a b : R} (h : Fork G r a b) : Fork G r b a := by
  obtain ⟨i,h,u,v⟩ := h
  exact ⟨i,h,v,u⟩

theorem Wire.lt {d : Fin n → ℕ} (hd : ∀ i, ∀ j ∈ G i, d j < d i)
    {x y} (h : Wire G r x y) : d x < d y := by
  induction h with
  | edge e => exact hd _ _ e
  | step _ _ e ih => exact lt_trans ih (hd _ _ e)

structure Kit (G : Graph (Fin n)) (r : R → Fin n) (k : ℕ) where
  inj : Function.Injective r
  root : Fin k → Fin n
  hid : ∀ j, Hidden r (root j)

abbrev Tab (k : ℕ) := R → W k → ℕ

def Reads (D : Kit G r k) (p : Tab k) :=
  ∀ a w w', (∀ b, Arr G r b a → w.1 b = w'.1 b) →
    (∀ j, Wire G r (D.root j) (r a) → w.2 j = w'.2 j) → p a w = p a w'

def wt (p : Tab k) (a : R) (w : W k) (v : Bool) : ℕ :=
  if v then p a w else 6 - p a w

def prob (p : Tab k) (a : R) (w : W k) (v : Bool) : ℝ := (wt p a w v : ℝ) / 6

theorem prob_sum {p : Tab k} (hp : ∀ a w, p a w ≤ 6) (a : R) (w : W k) :
    ∑ v, prob p a w v = 1 := by
  simp [prob, wt, Nat.cast_sub (hp a w)]
  ring

namespace Kit
variable (D : Kit G r k)

open Classical in
def size (_D : Kit G r k) (i : Fin n) : ℕ :=
  if Hidden r i then Fintype.card (W k) else Fintype.card Bool

abbrev V (i : Fin n) := Fin (D.size i)
abbrev X := ∀ i, D.V i

def pack (i : Fin n) (h : Hidden r i) : W k ≃ D.V i :=
  Fintype.equivFinOfCardEq (by simp [size,h])

def bit (a : R) : Bool ≃ D.V (r a) :=
  Fintype.equivFinOfCardEq (by simp [size,show ¬ Hidden r (r a) from fun h => h a rfl])

open Classical in
def payload (i : Fin n) (w : W k) : W k :=
  (fun a => if Wire G r (r a) i then w.1 a else false,
   fun j => if D.root j = i ∨ Wire G r (D.root j) i then w.2 j else false)

open Classical in
def send (w : W k) : D.X := fun i =>
  if h : ∃ a, r a = i then
    h.choose_spec ▸ D.bit h.choose (w.1 h.choose)
  else D.pack i (fun a e => h ⟨a,e⟩) (D.payload i w)

@[simp] theorem send_bit (w : W k) (a : R) :
    D.send w (r a) = D.bit a (w.1 a) := by
  have h : ∃ b, r b = r a := ⟨a,rfl⟩
  unfold send
  rw [dite_eq_left h]
  suffices ∀ b (e : r b = r a), (e ▸ D.bit b (w.1 b) : D.V (r a)) = D.bit a (w.1 a) from this _ h.choose_spec
  intro b e
  have ee := D.inj e
  subst b; rfl

theorem send_pack (w : W k) (i : Fin n) (h : Hidden r i) :
    D.send w i = D.pack i h (D.payload i w) := by
  unfold send
  rw [dite_eq_right (show ¬ ∃ a, r a = i by simpa [Hidden] using h)]

def parse (x : D.X) : W k :=
  (fun a => (D.bit a).symm (x (r a)), fun j =>
    ((D.pack (D.root j) (D.hid j)).symm (x (D.root j))).2 j)

@[simp] theorem parse_send (w : W k) : D.parse (D.send w) = w := by
  refine Prod.ext (funext fun a => ?_) (funext fun j => ?_)
  · simp [parse]
  · simp [parse, D.send_pack w _ (D.hid j), payload]

def Match (i : Fin n) (w w' : W k) :=
  (∀ a, Wire G r (r a) i → w.1 a = w'.1 a) ∧
  (∀ j, Wire G r (D.root j) i → w.2 j = w'.2 j)

theorem match_of_parents {i : Fin n} {w w' : W k}
    (e : ∀ j ∈ G i, D.send w j = D.send w' j) : D.Match i w w' := by
  have ep (j) (hj : Hidden r j) (h : j ∈ G i) : D.payload j w = D.payload j w' := by
    apply (D.pack j hj).injective
    rw [← D.send_pack, ← D.send_pack, e j h]
  constructor
  · intro a h
    cases h with
    | edge h => simpa using (D.bit a).injective (by simpa only [send_bit] using e _ h :
        D.bit a (w.1 a) = D.bit a (w'.1 a))
    | step h hj m => simpa [payload,h] using congrArg (fun z => z.1 a) (ep _ hj m)
  · intro j h
    cases h with
    | edge h => simpa [payload] using congrArg (fun z => z.2 j) (ep _ (D.hid j) h)
    | step h hj m => simpa [payload,h] using congrArg (fun z => z.2 j) (ep _ hj m)

abbrev Own (i : Fin n) := {j // D.root j = i} → Bool

def patch (i : Fin n) (w : W k) (s : D.Own i) : W k :=
  (w.1, fun j => if h : D.root j = i then s ⟨j,h⟩ else w.2 j)

theorem patch_eq {i : Fin n} (hi : Hidden r i) (w : W k) (s : D.Own i)
    (w' : W k) (e : D.Match i w w') (h : ∀ j : {j // D.root j = i}, s j = w'.2 j) :
    D.send (D.patch i w s) i = D.send w' i := by
  rw [D.send_pack _ _ hi, D.send_pack _ _ hi]
  apply congrArg
  refine Prod.ext (funext fun a => ?_) (funext fun j => ?_)
  · by_cases m : Wire G r (r a) i
    · simp [payload, patch, m, e.1 a m]
    · simp [payload, m]
  · by_cases m : D.root j = i
    · simp [payload, patch, m, h ⟨j,m⟩]
    · by_cases u : Wire G r (D.root j) i
      · simp [payload, patch, m, u, e.2 j u]
      · simp [payload, m, u]

theorem patch_inj {i : Fin n} (hi : Hidden r i) (w : W k) :
    Function.Injective (fun s => D.send (D.patch i w s) i) := by
  intro s t h
  dsimp only at h
  rw [D.send_pack _ _ hi, D.send_pack _ _ hi] at h
  funext j
  simpa [payload, patch, j.property] using
    congrArg (fun z => z.2 j.val) ((D.pack i hi).injective h)

end Kit

end

/- Construct normalized tables on the original graph. On a consistent set
of parent values, any compatible assignment gives the same incoming bits.
A hidden vertex replaces its own bits with fresh fair samples and forwards
all available signals. Inconsistent parent values can use a default row.
These tables may contain zeros. The flag d selects intervention at T=true. -/
noncomputable section

variable {n k : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

namespace Kit
variable (D : Kit G r k)

open Classical in
def guess (i : Fin n) (x : D.X) : W k :=
  if h : ∃ w, ∀ j ∈ G i, D.send w j = x j then h.choose else default

theorem guess_match (i : Fin n) (x : D.X) (w : W k)
    (e : ∀ j ∈ G i, D.send w j = x j) : D.Match i (D.guess i x) w := by
  apply D.match_of_parents
  have h : ∃ v, ∀ j ∈ G i, D.send v j = x j := ⟨w,e⟩
  intro j hj
  rw [guess, dite_eq_left h, h.choose_spec _ hj, e _ hj]

def mass (i : Fin n) : ℝ := ∏ _ : {j // D.root j = i}, (1/2 : ℝ)

def coins (i : Fin n) (w : W k) (v : D.V i) : ℝ :=
  ∑ s : D.Own i, if D.send (D.patch i w s) i = v then D.mass i else 0

open Classical in
def row (p : Tab k) (i : Fin n) (w : W k) : D.V i → ℝ :=
  if h : ∃ a, r a = i then
    h.choose_spec ▸ (fun v => prob p h.choose w ((D.bit h.choose).symm v))
  else D.coins i w

theorem row_bit (p : Tab k) (w : W k) (a : R) :
    D.row p (r a) w = fun v => prob p a w ((D.bit a).symm v) := by
  have h : ∃ b, r b = r a := ⟨a,rfl⟩
  rw [row,dite_eq_left h]
  suffices ∀ b (e : r b = r a),
      (e ▸ (fun v => prob p b w ((D.bit b).symm v)) : D.V (r a) → ℝ) =
      (fun v => prob p a w ((D.bit a).symm v)) from this _ h.choose_spec
  intro b e
  have := D.inj e
  subst b
  rfl

theorem row_hid (p : Tab k) (w : W k) {i} (h : Hidden r i) :
    D.row p i w = D.coins i w := by
  rw [row,dite_eq_right (show ¬ ∃ a, r a = i by simpa [Hidden] using h)]

def table (p : Tab k) (i : Fin n) (x : D.X) : D.V i → ℝ := D.row p i (D.guess i x)

theorem loc (p : Tab k) (i : Fin n) (x x' : D.X) (h : ∀ j ∈ G i, x j = x' j) :
    D.table p i x = D.table p i x' := by
  have e : (fun w => ∀ j ∈ G i, D.send w j = x j) =
           (fun w => ∀ j ∈ G i, D.send w j = x' j) :=
    funext fun w => propext (forall₂_congr fun j hj => by rw [h _ hj])
  unfold table guess
  simp only [e]

theorem nn (p : Tab k) (i : Fin n) (x : D.X) (v : D.V i) : 0 ≤ D.table p i x v := by
  unfold table
  by_cases h : ∃ a, r a = i
  · obtain ⟨a,rfl⟩ := h
    rw [D.row_bit]
    exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
  · rw [D.row_hid _ _ (by simpa [Hidden] using h)]
    apply sum_nonneg
    intro s _
    split
    · exact prod_nonneg fun _ _ => by norm_num
    · exact le_rfl

theorem norm_row {p : Tab k} (hp : ∀ a w, p a w ≤ 6) (i : Fin n) (x : D.X) :
    ∑ v, D.table p i x v = 1 := by
  unfold table
  by_cases h : ∃ a, r a = i
  · obtain ⟨a,rfl⟩ := h
    simp only [D.row_bit]
    exact ((D.bit a).symm.sum_comp _).trans (prob_sum hp a _)
  · simp only [D.row_hid _ _ (show Hidden r i by simpa [Hidden] using h), coins]
    rw [sum_comm]
    simp [Own, mass]

def law (p : Tab k) (d : Bool) (x : D.X) : ℝ :=
  ∏ i, if d = true ∧ r 0 = i then
      (if D.send ((fun _ => true),fun _ => true) i = x i then 1 else 0)
    else D.table p i x (x i)

-- By induction on the topological rank, every assignment of nonzero
-- weight is the encoding of its role values and its root bits.
theorem support (p : Tab k) (d : Bool) (ac : Acyclic G) (x : D.X)
    (h : D.law p d x ≠ 0) : D.send (D.parse x) = x := by
  obtain ⟨f,hf⟩ := ac
  suffices ∀ m i, f i < m → D.send (D.parse x) i = x i by
    exact funext fun i => this _ _ (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi
    by_cases a : ∃ b, r b = i
    · obtain ⟨b,rfl⟩ := a
      simp [parse]
    have hid : Hidden r i := by simpa [Hidden] using a
    have htab : D.table p i x (x i) ≠ 0 := by
      intro e
      apply h
      apply prod_eq_zero (mem_univ i)
      rw [ite_eq_right (fun u => hid 0 u.2),e]
    unfold table at htab
    rw [D.row_hid _ _ hid] at htab
    obtain ⟨s,_,hs⟩ := exists_ne_zero_of_sum_ne_zero htab
    have es : D.send (D.patch i (D.guess i x) s) i = x i := by
      by_contra e
      simp [e] at hs
    have em := D.guess_match i x (D.parse x) (fun j hj =>
      ih j (lt_of_lt_of_le (hf i j hj) (Nat.le_of_lt_succ hi)))
    refine Eq.trans (D.patch_eq hid _ s _ em ?_).symm es
    rintro ⟨j,hj⟩
    subst i
    rw [D.send_pack _ _ hid] at es
    change s ⟨j,rfl⟩ = ((D.pack (D.root j) hid).symm (x (D.root j))).2 j
    rw [← es, Equiv.symm_apply_apply]
    simp [payload,patch]

theorem table_hidden (p : Tab k) (w : W k) {i} (h : Hidden r i) :
    D.table p i (D.send w) (D.send w i) = D.mass i := by
  unfold table
  rw [D.row_hid _ _ h]
  let s : D.Own i := fun j => w.2 j
  have e := D.patch_eq h _ s w (D.guess_match i (D.send w) w (fun _ _ => rfl)) (fun _ => rfl)
  unfold coins
  rw [sum_eq_single_of_mem s (mem_univ _)]
  · exact ite_eq_left e
  · intro t _ ne
    exact ite_eq_right fun he => ne (D.patch_inj h _ (he.trans e.symm))

theorem table_role {p : Tab k} (hp : Reads D p) (w : W k) (a : R) :
    D.table p (r a) (D.send w) (D.send w (r a)) = prob p a w (w.1 a) := by
  have e := D.guess_match (r a) (D.send w) w (fun _ _ => rfl)
  unfold table
  simp only [D.row_bit, D.send_bit, Equiv.symm_apply_apply]
  simp only [prob,wt,hp a _ w e.1 e.2]

theorem mass_one (a : R) : D.mass (r a) = 1 := by
  exact prod_eq_one fun j _ => False.elim (D.hid j.val a j.property.symm)

end Kit

def part (p : Tab k) (d : Bool) (w : W k) (a : R) : ℝ :=
  if d = true ∧ 0 = a then (if true = w.1 a then 1 else 0)
  else prob p a w (w.1 a)

def small (p : Tab k) (d : Bool) (w : W k) : ℝ :=
  (1/2 : ℝ)^k * ∏ a, part p d w a

namespace Kit
variable (D : Kit G r k)

-- Factor out the fair-bit mass by grouping the bits at their roots.
theorem law_send {p : Tab k} (hp : Reads D p) (w : W k) (d : Bool) :
    D.law p d (D.send w) = small p d w := by
  have eq : ∏ i, D.mass i = (1/2 : ℝ)^k := by
    simpa [mass] using Fintype.prod_fiberwise D.root (fun _ => (1/2 : ℝ))
  unfold law small
  rw [← eq, ← Finset.prod_fiberwise univ r (part p d w), ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases a : ∃ b, r b = i
  · obtain ⟨b,rfl⟩ := a
    rw [D.mass_one, one_mul, D.table_role hp]
    rw [prod_filter]
    simp [D.inj.eq_iff,part]
  · have h : Hidden r i := by simpa [Hidden] using a
    rw [ite_eq_right (fun u => h 0 u.2), D.table_hidden _ _ h]
    rw [prod_filter]
    simp [show ∀ b, r b ≠ i from h]

theorem sum_law {p : Tab k} (hp : Reads D p) (ac : Acyclic G) (d : Bool) (f : D.X → ℝ) :
    ∑ x, D.law p d x * f x = ∑ w, small p d w * f (D.send w) := by
  have inj : Function.Injective D.send := Function.LeftInverse.injective D.parse_send
  rw [← sum_subset (subset_univ (univ.image D.send)), sum_image inj.injOn]
  · simp only [D.law_send hp]
  · intro x _ hx
    have : D.law p d x = 0 := by
      by_contra ne
      exact hx (mem_image.mpr ⟨_,mem_univ _,D.support p d ac x ne⟩)
    rw [this,zero_mul]

end Kit

end

/- Compute the binary joint law using integer weights. For intervention the
treatment factor is a point mass, still expressed in units of 1/6.
The certificate checks positivity of all observed cells and a disagreement
at T=Y=true, using the given formula evaluator over the rationals. -/
noncomputable section

variable {k : ℕ}

def raw (p : Tab k) (d : Bool) (w : W k) : ℕ :=
  (if d then (if w.1 0 then 6 else 0) else wt p 0 w (w.1 0)) *
  wt p 1 w (w.1 1) * wt p 2 w (w.1 2) * wt p 3 w (w.1 3)

def bsum : (k : ℕ) → (Bits k → ℕ) → ℕ
| 0, f => f (fun _ => false)
| k+1, f => bsum k (fun s => f (Fin.cons true s)) + bsum k (fun s => f (Fin.cons false s))

def cell (p : Tab k) (d : Bool) (b : Bits 4) : ℚ :=
  (bsum k (fun s => raw p d (b,s)) : ℚ) / (2^k * 1296)

def Fails (p : Tab k) : Prop :=
  (∀ b, 0 < cell p false b) ∧
  F.eval (V := fun _ => Bool) (cell p false) (fun _ => true) ≠
  marg (V := fun _ => Bool) (cell p true) {1} (fun _ => true)

instance (p : Tab k) : Decidable (Fails p) := by unfold Fails; infer_instance

end

/- Project assignments to the four roles. Projection commutes with margins
and with evaluation, including the reassignment of variables inside sums. -/
noncomputable section

variable {n k : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem bsum_eq (f : Bits k → ℕ) : bsum k f = ∑ b, f b := by
  induction k with
  | zero =>
    rw [bsum, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (k+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
      Fintype.sum_bool, bsum, ih, ih]
    rfl

theorem small_sum (p : Tab k) (d : Bool) (b : Bits 4) :
    ∑ s, small p d (b,s) = (cell p d b : ℝ) := by
  simp only [cell, bsum_eq, Nat.cast_sum, Rat.cast_div, Rat.cast_sum, Rat.cast_natCast,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, sum_div]
  apply sum_congr rfl
  intro s _
  have h : (2:ℝ)^k ≠ 0 := by positivity
  rw [small,Fin.prod_univ_four, one_div, inv_pow]
  cases d <;> cases e : b 0 <;>
    norm_num [part,prob,raw,e] <;> ring

namespace Kit
variable (D : Kit G r k)

def view (x : D.X) : Bits 4 := (D.parse x).1

@[simp] theorem view_send (w : W k) : D.view (D.send w) = w.1 := by simp [view]

theorem view_eq (x z : D.X) (a : R) :
    D.view z a = D.view x a ↔ z (r a) = x (r a) := (D.bit a).symm.injective.eq_iff

def push (f : D.X → ℝ) (b : Bits 4) :=
  ∑ x ∈ univ.filter (fun x => D.view x = b), f x

theorem push_law {p : Tab k} (hp : Reads D p) (ac : Acyclic G) (d : Bool) :
    D.push (D.law p d) = fun b => (cell p d b : ℝ) := by
  funext b
  have h := D.sum_law hp ac d (fun x => if D.view x = b then 1 else 0)
  rw [Fintype.sum_prod_type] at h
  simp only [view_send,mul_ite,mul_one,mul_zero,← ite_sum_zero, Fintype.sum_ite_eq'] at h
  rw [← sum_filter] at h
  exact h.trans (small_sum p d b)

theorem marg_push (f : D.X → ℝ) (s : Finset R) (x : D.X) :
    marg f (s.image r) x = marg (V := fun _ => Bool) (D.push f) s (D.view x) := by
  unfold marg push
  conv_lhs => rw [← sum_fiberwise _ D.view]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro b _
  rw [ite_sum_zero, filter_filter]
  conv_lhs => rw [sum_filter]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases e : D.view z = b
  · subst b
    simp [view_eq]
  · simp [e]

theorem sum_view (s : Finset R) (x : D.X) (f : Bits 4 → ℝ) :
    ∑ z ∈ off (s.image r) x, f (D.view z) =
      ∑ b ∈ off (V := fun _ => Bool) s (D.view x), f b := by
  refine sum_bij (fun z _ => D.view z) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro z hz
    simp only [off,mem_filter,mem_univ,true_and] at hz ⊢
    intro a ha
    apply (D.view_eq _ _ _).mpr
    exact hz _ (by simp [D.inj.eq_iff,ha])
  · intro z hz z' hz' e
    simp only [off,mem_filter,mem_univ,true_and] at hz hz'
    funext i
    by_cases h : i ∈ s.image r
    · obtain ⟨a,_,rfl⟩ := mem_image.mp h
      exact (D.view_eq z' z a).mp (congrFun e _)
    · exact (hz _ h).trans (hz' _ h).symm
  · intro b hb
    simp only [off,mem_filter,mem_univ,true_and] at hb
    let y := D.send (b,fun _ => false)
    let z : D.X := fun i => if i ∈ s.image r then y i else x i
    refine ⟨z, by simp only [off,mem_filter,mem_univ,true_and]; exact fun i hi => ite_eq_right hi, ?_⟩
    funext a
    by_cases ha : a ∈ s
    · have e : D.view z a = D.view y a := (D.view_eq _ _ _).mpr (by
        exact ite_eq_left (mem_image_of_mem r ha))
      rw [e]
      simp [y]
    · rw [hb a ha,D.view_eq]
      simp [z,D.inj.eq_iff,ha]

theorem eval_push (f : D.X → ℝ) (q : Formula R) (x : D.X) :
    (q.map r).eval f x = q.eval (V := fun _ => Bool) (D.push f) (D.view x) := by
  induction q generalizing x with
  | prob a s =>
    simp only [Formula.map,Formula.eval_prob,cond,← image_singleton (f := r),
      ← image_union,D.marg_push]
  | mul q u hq hu => simp only [Formula.map,Formula.eval_mul,hq,hu]
  | div q u hq hu => simp only [Formula.map,Formula.eval_div,hq,hu]
  | sum s q hq =>
    simp only [Formula.map,Formula.eval_sum,hq]
    exact D.sum_view s x _

end Kit

end

/- Mix each row with a uniform distribution. For positive mixing weights
below one the model satisfies strict positivity. At the limit, positivity
of the projected cells makes every subformula positive and continuous.
Thus validity also forces equality in the limiting four-role experiment. -/
noncomputable section

open Filter Topology

abbrev Law4 := Bits 4 → ℝ
abbrev right0 := 𝓝[>] (0 : ℝ)

theorem eval_lim {f : ℝ → Law4} {g : Law4} (hg : ∀ b, 0 < g b)
    (h : ∀ b, Tendsto (fun t => f t b) right0 (𝓝 (g b))) (q : Formula R) (b : Bits 4) :
    0 < q.eval (V := fun _ => Bool) g b ∧
    Tendsto (fun t => q.eval (V := fun _ => Bool) (f t) b) right0
      (𝓝 (q.eval (V := fun _ => Bool) g b)) := by
  induction q generalizing b with
  | prob a s =>
    have lim (u : Finset R) :
        Tendsto (fun t => marg (V := fun _ => Bool) (f t) u b) right0
          (𝓝 (marg (V := fun _ => Bool) g u b)) :=
      tendsto_finsetSum _ (fun z _ => h z)
    have pos (u : Finset R) : 0 < marg (V := fun _ => Bool) g u b :=
      marg_pos (fun z => (hg z).le) _ (hg _)
    exact ⟨div_pos (pos _) (pos _), (lim _).div (lim _) (pos _).ne'⟩
  | mul q u hq hu => exact ⟨mul_pos (hq b).1 (hu b).1, (hq b).2.mul (hu b).2⟩
  | div q u hq hu => exact ⟨div_pos (hq b).1 (hu b).1, (hq b).2.div (hu b).2 (hu b).1.ne'⟩
  | sum s q hq =>
    exact ⟨sum_pos (fun z _ => (hq z).1) ⟨b,by simp⟩,
      tendsto_finsetSum _ (fun z _ => (hq z).2)⟩

variable {n k : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

namespace Kit
variable (D : Kit G r k)

def mix (p : Tab k) (t : ℝ) (i : Fin n) (x : D.X) (v : D.V i) :=
  (1-t) * D.table p i x v + t / Fintype.card (D.V i)

def model {p : Tab k} (hp : ∀ a w, p a w ≤ 6) {t : ℝ} (ht : 0 < t ∧ t < 1) :
    Model G D.V where
  cpt := D.mix p t
  local_ i x x' h := by funext v; rw [mix,mix,D.loc p _ _ _ h]
  pos i x v := by
    have : Nonempty (D.V i) := ⟨v⟩
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le) (D.nn _ _ _ _))
      (div_pos ht.1 (by exact_mod_cast Fintype.card_pos))
  norm i x := by
    have : Nonempty (D.V i) := ⟨x i⟩
    have ne : (Fintype.card (D.V i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [mix,sum_add_distrib,← mul_sum,D.norm_row hp,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ ne,mul_one,sub_add_cancel]

def testX := D.send (fun _ => true,fun _ => true)

def noisy (p : Tab k) (d : Bool) (t : ℝ) (x : D.X) : ℝ :=
  ∏ i, if d = true ∧ r 0 = i then (if D.testX i = x i then 1 else 0)
    else D.mix p t i x (x i)

theorem noisy_do {p : Tab k} (hp : ∀ a w, p a w ≤ 6) {t : ℝ} (ht : 0 < t ∧ t < 1) :
    D.noisy p true t = (D.model hp ht).doJoint {r 0} D.testX := by
  funext x
  unfold noisy Model.doJoint
  rw [prod_ite]
  simp only [true_and, prod_boole, mem_filter,mem_univ]
  have e : univ.filter (fun i => ¬r 0 = i) = univ.erase (r 0) := by ext; simp [ne_comm]
  rw [e, show univ.erase (r 0) = univ \ {r 0} by ext; simp]
  simp [model,eq_comm]

theorem push_limit {p : Tab k} (hp : Reads D p) (ac : Acyclic G) (d : Bool) (b : Bits 4) :
    Tendsto (fun t => D.push (D.noisy p d t) b) right0 (𝓝 (cell p d b : ℝ)) := by
  have lim : Tendsto (fun t => D.push (D.noisy p d t) b) right0
      (𝓝 (D.push (D.law p d) b)) := by
    apply tendsto_finsetSum
    intro x _
    apply tendsto_finsetProd
    intro i _
    by_cases a : d = true ∧ r 0 = i
    · simp only [a,testX]; exact tendsto_const_nhds
    simp only [a,↓reduceIte,mix]
    have ht : Tendsto (fun t : ℝ => t) right0 (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub ht).mul
      (tendsto_const_nhds (x := D.table p i x (x i)))).add
      (ht.div_const (Fintype.card (D.V i) : ℝ))
  rw [D.push_law hp ac] at lim
  exact lim

theorem refute (ac : Acyclic G) (valid : Formula.ValidAll G (F.map r) (r 0) (r 1))
    {p : Tab k} (hp : ∀ a w, p a w ≤ 6) (reads : Reads D p) (bad : Fails p) : False := by
  let b : Bits 4 := fun _ => true
  have pos (z : Bits 4) : 0 < (cell p false z : ℝ) := by exact_mod_cast bad.1 z
  have l := (eval_lim pos (D.push_limit reads ac false) F b).2
  have u : Tendsto
      (fun t => marg (V := fun _ => Bool) (D.push (D.noisy p true t)) {1} b)
      right0 (𝓝 (marg (V := fun _ => Bool) (fun z => (cell p true z : ℝ)) {1} b)) :=
    tendsto_finsetSum _ (fun z _ => D.push_limit reads ac true z)
  have e := tendsto_nhds_unique_of_eventuallyEq l u (by
    have ev : ∀ᶠ t in right0, 0 < t ∧ t < 1 :=
      (show ∀ᶠ t in right0, 0 < t from self_mem_nhdsWithin).and
        ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)
    filter_upwards [ev] with t ht
    have v := valid D.size (D.model hp ht) D.testX
    have e : (D.model hp ht).joint = D.noisy p false t := by
      funext x; simp [Model.joint,model,noisy]
    have e' : D.view D.testX = b := D.view_send _
    rw [e, D.eval_push,Model.effect, ← D.noisy_do hp ht,
      ← image_singleton (f := r), D.marg_push,e'] at v
    exact v)
  rw [Formula.eval_cast, marg_cast] at e
  exact bad.2 (by exact_mod_cast e)
end Kit

end

/- Exclude configurations of wires and forks by binary experiments.
In the case names, a and f distinguish the directed and fork choices for
an arrowhead. Each computation concerns one fixed table. Its application
to a DAG of arbitrary size uses only the indicated paths. -/
noncomputable section

section
def Head {n : ℕ} (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Arr G r a b ∨ Fork G r a b
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
variable (ac : Acyclic G) (hr : Function.Injective r)
  (valid : Formula.ValidAll G (F.map r) (r 0) (r 1))

def tab_back : Tab 0 := fun a w =>
  ![2 + (if w.1 1 then 2 else 0),
    3,
    3,
    3] a

theorem bad_back : Fails tab_back := by decide +kernel

include ac hr valid in
theorem no_back (e0 : Arr G r 1 0) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_back) (by decide +kernel) ?_ bad_back
  intro a w z obs lat
  fin_cases a
  · change (2 + (if w.1 1 then 2 else 0)) = (2 + (if z.1 1 then 2 else 0))
    rw [obs 1 e0]
  · rfl
  · rfl
  · rfl

def tab_conf : Tab 1 := fun a w =>
  ![if w.2 0 then 6 else 0,
    2 + (if w.2 0 then 2 else 0),
    3,
    3] a

theorem bad_conf : Fails tab_conf := by decide +kernel

include ac hr valid in
theorem no_conf (e0 : Fork G r 0 1) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e0
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_conf) (by decide +kernel) ?_ bad_conf
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · change (2 + (if w.2 0 then 2 else 0)) = (2 + (if z.2 0 then 2 else 0))
    rw [lat 0 (by exact h0b)]
  · rfl
  · rfl

def tab_viaA : Tab 0 := fun a w =>
  ![3,
    2 + (if w.1 2 then 2 else 0),
    2 + (if w.1 0 then 2 else 0),
    3] a

theorem bad_viaA : Fails tab_viaA := by decide +kernel

include ac hr valid in
theorem no_viaA (e0 : Arr G r 0 2) (e1 : Arr G r 2 1) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_viaA) (by decide +kernel) ?_ bad_viaA
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (2 + (if w.1 2 then 2 else 0)) = (2 + (if z.1 2 then 2 else 0))
    rw [obs 2 e1]
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]
  · rfl

def tab_viaB : Tab 0 := fun a w =>
  ![3,
    2 + (if w.1 3 then 2 else 0),
    3,
    2 + (if w.1 0 then 2 else 0)] a

theorem bad_viaB : Fails tab_viaB := by decide +kernel

include ac hr valid in
theorem no_viaB (e0 : Arr G r 0 3) (e1 : Arr G r 3 1) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_viaB) (by decide +kernel) ?_ bad_viaB
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (2 + (if w.1 3 then 2 else 0)) = (2 + (if z.1 3 then 2 else 0))
    rw [obs 3 e1]
  · rfl
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]

def tab_viaAB : Tab 0 := fun a w =>
  ![3,
    2 + (if w.1 3 then 2 else 0),
    2 + (if w.1 0 then 2 else 0),
    2 + (if w.1 2 then 2 else 0)] a

theorem bad_viaAB : Fails tab_viaAB := by decide +kernel

include ac hr valid in
theorem no_viaAB (e0 : Arr G r 0 2) (e1 : Arr G r 2 3) (e2 : Arr G r 3 1) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_viaAB) (by decide +kernel) ?_ bad_viaAB
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (2 + (if w.1 3 then 2 else 0)) = (2 + (if z.1 3 then 2 else 0))
    rw [obs 3 e2]
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]
  · change (2 + (if w.1 2 then 2 else 0)) = (2 + (if z.1 2 then 2 else 0))
    rw [obs 2 e1]

def tab_viaBA : Tab 0 := fun a w =>
  ![3,
    2 + (if w.1 2 then 2 else 0),
    2 + (if w.1 3 then 2 else 0),
    2 + (if w.1 0 then 2 else 0)] a

theorem bad_viaBA : Fails tab_viaBA := by decide +kernel

include ac hr valid in
theorem no_viaBA (e0 : Arr G r 0 3) (e1 : Arr G r 3 2) (e2 : Arr G r 2 1) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_viaBA) (by decide +kernel) ?_ bad_viaBA
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (2 + (if w.1 2 then 2 else 0)) = (2 + (if z.1 2 then 2 else 0))
    rw [obs 2 e2]
  · change (2 + (if w.1 3 then 2 else 0)) = (2 + (if z.1 3 then 2 else 0))
    rw [obs 3 e1]
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]

def tab_collAaa : Tab 0 := fun a w =>
  ![3,
    3,
    1 + (if w.1 0 then 2 else 0) + (if w.1 1 then 2 else 0),
    3] a

theorem bad_collAaa : Fails tab_collAaa := by decide +kernel

include ac hr valid in
theorem no_collAaa (e0 : Arr G r 0 2) (e1 : Arr G r 1 2) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_collAaa) (by decide +kernel) ?_ bad_collAaa
  intro a w z obs lat
  fin_cases a
  · rfl
  · rfl
  · change (1 + (if w.1 0 then 2 else 0) + (if w.1 1 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.1 1 then 2 else 0))
    rw [obs 0 e0, obs 1 e1]
  · rfl

def tab_collAaf : Tab 1 := fun a w =>
  ![3,
    if w.2 0 then 6 else 0,
    1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0),
    3] a

theorem bad_collAaf : Fails tab_collAaf := by decide +kernel

include ac hr valid in
theorem no_collAaf (e0 : Arr G r 0 2) (e1 : Fork G r 1 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_collAaf) (by decide +kernel) ?_ bad_collAaf
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · change (1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.2 0 then 2 else 0))
    rw [obs 0 e0, lat 0 (by exact h0b)]
  · rfl

def tab_collAfa : Tab 1 := fun a w =>
  ![if w.2 0 then 6 else 0,
    3,
    1 + (if w.2 0 then 2 else 0) + (if w.1 1 then 2 else 0),
    3] a

theorem bad_collAfa : Fails tab_collAfa := by decide +kernel

include ac hr valid in
theorem no_collAfa (e0 : Fork G r 0 2) (e1 : Arr G r 1 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e0
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_collAfa) (by decide +kernel) ?_ bad_collAfa
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · rfl
  · change (1 + (if w.2 0 then 2 else 0) + (if w.1 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.1 1 then 2 else 0))
    rw [lat 0 (by exact h0b), obs 1 e1]
  · rfl

def tab_collAff : Tab 2 := fun a w =>
  ![if w.2 0 then 6 else 0,
    if w.2 1 then 6 else 0,
    1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0),
    3] a

theorem bad_collAff : Fails tab_collAff := by decide +kernel

include ac hr valid in
theorem no_collAff (e0 : Fork G r 0 2) (e1 : Fork G r 1 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e0
  obtain ⟨u1, h1, h1a, h1b⟩ := e1
  let D : Kit G r 2 := ⟨hr, ![u0, u1], by intro j; fin_cases j <;> first | exact h0 | exact h1⟩
  refine D.refute ac valid (p := tab_collAff) (by decide +kernel) ?_ bad_collAff
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · change (if w.2 1 then 6 else 0) = (if z.2 1 then 6 else 0)
    rw [lat 1 (by exact h1a)]
  · change (1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.2 1 then 2 else 0))
    rw [lat 0 (by exact h0b), lat 1 (by exact h1b)]
  · rfl

include ac hr valid in
theorem no_collA (e0 : Head G r 0 2) (e1 : Head G r 1 2) : False := by
  rcases e0 with e0 | e0
  all_goals rcases e1 with e1 | e1
  · exact no_collAaa ac hr valid e0 e1
  · exact no_collAaf ac hr valid e0 e1
  · exact no_collAfa ac hr valid e0 e1
  · exact no_collAff ac hr valid e0 e1

def tab_collBaa : Tab 0 := fun a w =>
  ![3,
    3,
    3,
    1 + (if w.1 0 then 2 else 0) + (if w.1 1 then 2 else 0)] a

theorem bad_collBaa : Fails tab_collBaa := by decide +kernel

include ac hr valid in
theorem no_collBaa (e0 : Arr G r 0 3) (e1 : Arr G r 1 3) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_collBaa) (by decide +kernel) ?_ bad_collBaa
  intro a w z obs lat
  fin_cases a
  · rfl
  · rfl
  · rfl
  · change (1 + (if w.1 0 then 2 else 0) + (if w.1 1 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.1 1 then 2 else 0))
    rw [obs 0 e0, obs 1 e1]

def tab_collBaf : Tab 1 := fun a w =>
  ![3,
    if w.2 0 then 6 else 0,
    3,
    1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)] a

theorem bad_collBaf : Fails tab_collBaf := by decide +kernel

include ac hr valid in
theorem no_collBaf (e0 : Arr G r 0 3) (e1 : Fork G r 1 3) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_collBaf) (by decide +kernel) ?_ bad_collBaf
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · rfl
  · change (1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.2 0 then 2 else 0))
    rw [obs 0 e0, lat 0 (by exact h0b)]

def tab_collBfa : Tab 1 := fun a w =>
  ![if w.2 0 then 6 else 0,
    3,
    3,
    1 + (if w.2 0 then 2 else 0) + (if w.1 1 then 2 else 0)] a

theorem bad_collBfa : Fails tab_collBfa := by decide +kernel

include ac hr valid in
theorem no_collBfa (e0 : Fork G r 0 3) (e1 : Arr G r 1 3) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e0
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_collBfa) (by decide +kernel) ?_ bad_collBfa
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · rfl
  · rfl
  · change (1 + (if w.2 0 then 2 else 0) + (if w.1 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.1 1 then 2 else 0))
    rw [lat 0 (by exact h0b), obs 1 e1]

def tab_collBff : Tab 2 := fun a w =>
  ![if w.2 0 then 6 else 0,
    if w.2 1 then 6 else 0,
    3,
    1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)] a

theorem bad_collBff : Fails tab_collBff := by decide +kernel

include ac hr valid in
theorem no_collBff (e0 : Fork G r 0 3) (e1 : Fork G r 1 3) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e0
  obtain ⟨u1, h1, h1a, h1b⟩ := e1
  let D : Kit G r 2 := ⟨hr, ![u0, u1], by intro j; fin_cases j <;> first | exact h0 | exact h1⟩
  refine D.refute ac valid (p := tab_collBff) (by decide +kernel) ?_ bad_collBff
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · change (if w.2 1 then 6 else 0) = (if z.2 1 then 6 else 0)
    rw [lat 1 (by exact h1a)]
  · rfl
  · change (1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.2 1 then 2 else 0))
    rw [lat 0 (by exact h0b), lat 1 (by exact h1b)]

include ac hr valid in
theorem no_collB (e0 : Head G r 0 3) (e1 : Head G r 1 3) : False := by
  rcases e0 with e0 | e0
  all_goals rcases e1 with e1 | e1
  · exact no_collBaa ac hr valid e0 e1
  · exact no_collBaf ac hr valid e0 e1
  · exact no_collBfa ac hr valid e0 e1
  · exact no_collBff ac hr valid e0 e1

def tab_collABaa : Tab 1 := fun a w =>
  ![3,
    3,
    1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0),
    1 + (if w.2 0 then 2 else 0) + (if w.1 1 then 2 else 0)] a

theorem bad_collABaa : Fails tab_collABaa := by decide +kernel

include ac hr valid in
theorem no_collABaa (e0 : Arr G r 0 2) (e1 : Fork G r 2 3) (e2 : Arr G r 1 3) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_collABaa) (by decide +kernel) ?_ bad_collABaa
  intro a w z obs lat
  fin_cases a
  · rfl
  · rfl
  · change (1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.2 0 then 2 else 0))
    rw [obs 0 e0, lat 0 (by exact h0a)]
  · change (1 + (if w.2 0 then 2 else 0) + (if w.1 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.1 1 then 2 else 0))
    rw [lat 0 (by exact h0b), obs 1 e2]

def tab_collABaf : Tab 2 := fun a w =>
  ![3,
    if w.2 1 then 6 else 0,
    1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0),
    1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)] a

theorem bad_collABaf : Fails tab_collABaf := by decide +kernel

include ac hr valid in
theorem no_collABaf (e0 : Arr G r 0 2) (e1 : Fork G r 2 3) (e2 : Fork G r 1 3) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  obtain ⟨u1, h1, h1a, h1b⟩ := e2
  let D : Kit G r 2 := ⟨hr, ![u0, u1], by intro j; fin_cases j <;> first | exact h0 | exact h1⟩
  refine D.refute ac valid (p := tab_collABaf) (by decide +kernel) ?_ bad_collABaf
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (if w.2 1 then 6 else 0) = (if z.2 1 then 6 else 0)
    rw [lat 1 (by exact h1a)]
  · change (1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.2 0 then 2 else 0))
    rw [obs 0 e0, lat 0 (by exact h0a)]
  · change (1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.2 1 then 2 else 0))
    rw [lat 0 (by exact h0b), lat 1 (by exact h1b)]

def tab_collABfa : Tab 2 := fun a w =>
  ![if w.2 0 then 6 else 0,
    3,
    1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0),
    1 + (if w.2 1 then 2 else 0) + (if w.1 1 then 2 else 0)] a

theorem bad_collABfa : Fails tab_collABfa := by decide +kernel

include ac hr valid in
theorem no_collABfa (e0 : Fork G r 0 2) (e1 : Fork G r 2 3) (e2 : Arr G r 1 3) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e0
  obtain ⟨u1, h1, h1a, h1b⟩ := e1
  let D : Kit G r 2 := ⟨hr, ![u0, u1], by intro j; fin_cases j <;> first | exact h0 | exact h1⟩
  refine D.refute ac valid (p := tab_collABfa) (by decide +kernel) ?_ bad_collABfa
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · rfl
  · change (1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.2 1 then 2 else 0))
    rw [lat 0 (by exact h0b), lat 1 (by exact h1a)]
  · change (1 + (if w.2 1 then 2 else 0) + (if w.1 1 then 2 else 0)) = (1 + (if z.2 1 then 2 else 0) + (if z.1 1 then 2 else 0))
    rw [lat 1 (by exact h1b), obs 1 e2]

def tab_collABff : Tab 3 := fun a w =>
  ![if w.2 0 then 6 else 0,
    if w.2 2 then 6 else 0,
    1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0),
    1 + (if w.2 1 then 2 else 0) + (if w.2 2 then 2 else 0)] a

theorem bad_collABff : Fails tab_collABff := by decide +kernel

include ac hr valid in
theorem no_collABff (e0 : Fork G r 0 2) (e1 : Fork G r 2 3) (e2 : Fork G r 1 3) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e0
  obtain ⟨u1, h1, h1a, h1b⟩ := e1
  obtain ⟨u2, h2, h2a, h2b⟩ := e2
  let D : Kit G r 3 := ⟨hr, ![u0, u1, u2], by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2⟩
  refine D.refute ac valid (p := tab_collABff) (by decide +kernel) ?_ bad_collABff
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · change (if w.2 2 then 6 else 0) = (if z.2 2 then 6 else 0)
    rw [lat 2 (by exact h2a)]
  · change (1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.2 1 then 2 else 0))
    rw [lat 0 (by exact h0b), lat 1 (by exact h1a)]
  · change (1 + (if w.2 1 then 2 else 0) + (if w.2 2 then 2 else 0)) = (1 + (if z.2 1 then 2 else 0) + (if z.2 2 then 2 else 0))
    rw [lat 1 (by exact h1b), lat 2 (by exact h2b)]

include ac hr valid in
theorem no_collAB (e0 : Head G r 0 2) (e1 : Fork G r 2 3) (e2 : Head G r 1 3) : False := by
  rcases e0 with e0 | e0
  all_goals rcases e2 with e2 | e2
  · exact no_collABaa ac hr valid e0 e1 e2
  · exact no_collABaf ac hr valid e0 e1 e2
  · exact no_collABfa ac hr valid e0 e1 e2
  · exact no_collABff ac hr valid e0 e1 e2

def tab_collBAaa : Tab 1 := fun a w =>
  ![3,
    3,
    1 + (if w.2 0 then 2 else 0) + (if w.1 1 then 2 else 0),
    1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)] a

theorem bad_collBAaa : Fails tab_collBAaa := by decide +kernel

include ac hr valid in
theorem no_collBAaa (e0 : Arr G r 0 3) (e1 : Fork G r 3 2) (e2 : Arr G r 1 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_collBAaa) (by decide +kernel) ?_ bad_collBAaa
  intro a w z obs lat
  fin_cases a
  · rfl
  · rfl
  · change (1 + (if w.2 0 then 2 else 0) + (if w.1 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.1 1 then 2 else 0))
    rw [lat 0 (by exact h0b), obs 1 e2]
  · change (1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.2 0 then 2 else 0))
    rw [obs 0 e0, lat 0 (by exact h0a)]

def tab_collBAaf : Tab 2 := fun a w =>
  ![3,
    if w.2 1 then 6 else 0,
    1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0),
    1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)] a

theorem bad_collBAaf : Fails tab_collBAaf := by decide +kernel

include ac hr valid in
theorem no_collBAaf (e0 : Arr G r 0 3) (e1 : Fork G r 3 2) (e2 : Fork G r 1 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  obtain ⟨u1, h1, h1a, h1b⟩ := e2
  let D : Kit G r 2 := ⟨hr, ![u0, u1], by intro j; fin_cases j <;> first | exact h0 | exact h1⟩
  refine D.refute ac valid (p := tab_collBAaf) (by decide +kernel) ?_ bad_collBAaf
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (if w.2 1 then 6 else 0) = (if z.2 1 then 6 else 0)
    rw [lat 1 (by exact h1a)]
  · change (1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.2 1 then 2 else 0))
    rw [lat 0 (by exact h0b), lat 1 (by exact h1b)]
  · change (1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.2 0 then 2 else 0))
    rw [obs 0 e0, lat 0 (by exact h0a)]

def tab_collBAfa : Tab 2 := fun a w =>
  ![if w.2 0 then 6 else 0,
    3,
    1 + (if w.2 1 then 2 else 0) + (if w.1 1 then 2 else 0),
    1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)] a

theorem bad_collBAfa : Fails tab_collBAfa := by decide +kernel

include ac hr valid in
theorem no_collBAfa (e0 : Fork G r 0 3) (e1 : Fork G r 3 2) (e2 : Arr G r 1 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e0
  obtain ⟨u1, h1, h1a, h1b⟩ := e1
  let D : Kit G r 2 := ⟨hr, ![u0, u1], by intro j; fin_cases j <;> first | exact h0 | exact h1⟩
  refine D.refute ac valid (p := tab_collBAfa) (by decide +kernel) ?_ bad_collBAfa
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · rfl
  · change (1 + (if w.2 1 then 2 else 0) + (if w.1 1 then 2 else 0)) = (1 + (if z.2 1 then 2 else 0) + (if z.1 1 then 2 else 0))
    rw [lat 1 (by exact h1b), obs 1 e2]
  · change (1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.2 1 then 2 else 0))
    rw [lat 0 (by exact h0b), lat 1 (by exact h1a)]

def tab_collBAff : Tab 3 := fun a w =>
  ![if w.2 0 then 6 else 0,
    if w.2 2 then 6 else 0,
    1 + (if w.2 1 then 2 else 0) + (if w.2 2 then 2 else 0),
    1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)] a

theorem bad_collBAff : Fails tab_collBAff := by decide +kernel

include ac hr valid in
theorem no_collBAff (e0 : Fork G r 0 3) (e1 : Fork G r 3 2) (e2 : Fork G r 1 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e0
  obtain ⟨u1, h1, h1a, h1b⟩ := e1
  obtain ⟨u2, h2, h2a, h2b⟩ := e2
  let D : Kit G r 3 := ⟨hr, ![u0, u1, u2], by intro j; fin_cases j <;> first | exact h0 | exact h1 | exact h2⟩
  refine D.refute ac valid (p := tab_collBAff) (by decide +kernel) ?_ bad_collBAff
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · change (if w.2 2 then 6 else 0) = (if z.2 2 then 6 else 0)
    rw [lat 2 (by exact h2a)]
  · change (1 + (if w.2 1 then 2 else 0) + (if w.2 2 then 2 else 0)) = (1 + (if z.2 1 then 2 else 0) + (if z.2 2 then 2 else 0))
    rw [lat 1 (by exact h1b), lat 2 (by exact h2b)]
  · change (1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.2 1 then 2 else 0))
    rw [lat 0 (by exact h0b), lat 1 (by exact h1a)]

include ac hr valid in
theorem no_collBA (e0 : Head G r 0 3) (e1 : Fork G r 3 2) (e2 : Head G r 1 2) : False := by
  rcases e0 with e0 | e0
  all_goals rcases e2 with e2 | e2
  · exact no_collBAaa ac hr valid e0 e1 e2
  · exact no_collBAaf ac hr valid e0 e1 e2
  · exact no_collBAfa ac hr valid e0 e1 e2
  · exact no_collBAff ac hr valid e0 e1 e2

def tab_descA : Tab 0 := fun a w =>
  ![3,
    2 + (if w.1 0 then 2 else 0),
    2 + (if w.1 1 then 2 else 0),
    3] a

theorem bad_descA : Fails tab_descA := by decide +kernel

include ac hr valid in
theorem no_descA (e0 : Arr G r 0 1) (e1 : Arr G r 1 2) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_descA) (by decide +kernel) ?_ bad_descA
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]
  · change (2 + (if w.1 1 then 2 else 0)) = (2 + (if z.1 1 then 2 else 0))
    rw [obs 1 e1]
  · rfl

def tab_descB : Tab 0 := fun a w =>
  ![3,
    2 + (if w.1 0 then 2 else 0),
    2 + (if w.1 3 then 2 else 0),
    2 + (if w.1 1 then 2 else 0)] a

theorem bad_descB : Fails tab_descB := by decide +kernel

include ac hr valid in
theorem no_descB (e0 : Arr G r 0 1) (e1 : Arr G r 1 3) (e2 : Arr G r 3 2) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_descB) (by decide +kernel) ?_ bad_descB
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]
  · change (2 + (if w.1 3 then 2 else 0)) = (2 + (if z.1 3 then 2 else 0))
    rw [obs 3 e2]
  · change (2 + (if w.1 1 then 2 else 0)) = (2 + (if z.1 1 then 2 else 0))
    rw [obs 1 e1]

def tab_tba : Tab 0 := fun a w =>
  ![3,
    2 + (if w.1 0 then 2 else 0),
    3,
    2 + (if w.1 0 then 2 else 0)] a

theorem bad_tba : Fails tab_tba := by decide +kernel

include ac hr valid in
theorem no_tba (e0 : Arr G r 0 1) (e1 : Arr G r 0 3) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_tba) (by decide +kernel) ?_ bad_tba
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]
  · rfl
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e1]

def tab_tbf : Tab 1 := fun a w =>
  ![if w.2 0 then 6 else 0,
    2 + (if w.1 0 then 2 else 0),
    3,
    2 + (if w.2 0 then 2 else 0)] a

theorem bad_tbf : Fails tab_tbf := by decide +kernel

include ac hr valid in
theorem no_tbf (e0 : Arr G r 0 1) (e1 : Fork G r 0 3) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_tbf) (by decide +kernel) ?_ bad_tbf
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]
  · rfl
  · change (2 + (if w.2 0 then 2 else 0)) = (2 + (if z.2 0 then 2 else 0))
    rw [lat 0 (by exact h0b)]

include ac hr valid in
theorem no_tb (e0 : Arr G r 0 1) (e1 : Head G r 0 3) : False := by
  rcases e1 with e1 | e1
  · exact no_tba ac hr valid e0 e1
  · exact no_tbf ac hr valid e0 e1

def tab_bt : Tab 0 := fun a w =>
  ![2 + (if w.1 3 then 2 else 0),
    2 + (if w.1 0 then 2 else 0),
    3,
    3] a

theorem bad_bt : Fails tab_bt := by decide +kernel

include ac hr valid in
theorem no_bt (e0 : Arr G r 0 1) (e1 : Arr G r 3 0) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_bt) (by decide +kernel) ?_ bad_bt
  intro a w z obs lat
  fin_cases a
  · change (2 + (if w.1 3 then 2 else 0)) = (2 + (if z.1 3 then 2 else 0))
    rw [obs 3 e1]
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]
  · rfl
  · rfl

def tab_byEdgea : Tab 0 := fun a w =>
  ![3,
    1 + (if w.1 0 then 2 else 0) + (if w.1 3 then 2 else 0),
    3,
    3] a

theorem bad_byEdgea : Fails tab_byEdgea := by decide +kernel

include ac hr valid in
theorem no_byEdgea (e0 : Arr G r 0 1) (e1 : Arr G r 3 1) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_byEdgea) (by decide +kernel) ?_ bad_byEdgea
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (1 + (if w.1 0 then 2 else 0) + (if w.1 3 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.1 3 then 2 else 0))
    rw [obs 0 e0, obs 3 e1]
  · rfl
  · rfl

def tab_byEdgef : Tab 1 := fun a w =>
  ![3,
    1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0),
    3,
    if w.2 0 then 6 else 0] a

theorem bad_byEdgef : Fails tab_byEdgef := by decide +kernel

include ac hr valid in
theorem no_byEdgef (e0 : Arr G r 0 1) (e1 : Fork G r 3 1) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_byEdgef) (by decide +kernel) ?_ bad_byEdgef
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.2 0 then 2 else 0))
    rw [obs 0 e0, lat 0 (by exact h0b)]
  · rfl
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]

include ac hr valid in
theorem no_byEdge (e0 : Arr G r 0 1) (e1 : Head G r 3 1) : False := by
  rcases e1 with e1 | e1
  · exact no_byEdgea ac hr valid e0 e1
  · exact no_byEdgef ac hr valid e0 e1

def tab_collTaa : Tab 0 := fun a w =>
  ![3,
    2 + (if w.1 0 then 2 else 0),
    1 + (if w.1 0 then 2 else 0) + (if w.1 3 then 2 else 0),
    3] a

theorem bad_collTaa : Fails tab_collTaa := by decide +kernel

include ac hr valid in
theorem no_collTaa (e0 : Arr G r 0 1) (e1 : Arr G r 0 2) (e2 : Arr G r 3 2) : False := by
  let D : Kit G r 0 := ⟨hr, Fin.elim0, (fun j => Fin.elim0 j)⟩
  refine D.refute ac valid (p := tab_collTaa) (by decide +kernel) ?_ bad_collTaa
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]
  · change (1 + (if w.1 0 then 2 else 0) + (if w.1 3 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.1 3 then 2 else 0))
    rw [obs 0 e1, obs 3 e2]
  · rfl

def tab_collTaf : Tab 1 := fun a w =>
  ![3,
    2 + (if w.1 0 then 2 else 0),
    1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0),
    if w.2 0 then 6 else 0] a

theorem bad_collTaf : Fails tab_collTaf := by decide +kernel

include ac hr valid in
theorem no_collTaf (e0 : Arr G r 0 1) (e1 : Arr G r 0 2) (e2 : Fork G r 3 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e2
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_collTaf) (by decide +kernel) ?_ bad_collTaf
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]
  · change (1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.2 0 then 2 else 0))
    rw [obs 0 e1, lat 0 (by exact h0b)]
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]

def tab_collTfa : Tab 1 := fun a w =>
  ![if w.2 0 then 6 else 0,
    2 + (if w.1 0 then 2 else 0),
    1 + (if w.2 0 then 2 else 0) + (if w.1 3 then 2 else 0),
    3] a

theorem bad_collTfa : Fails tab_collTfa := by decide +kernel

include ac hr valid in
theorem no_collTfa (e0 : Arr G r 0 1) (e1 : Fork G r 0 2) (e2 : Arr G r 3 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_collTfa) (by decide +kernel) ?_ bad_collTfa
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]
  · change (1 + (if w.2 0 then 2 else 0) + (if w.1 3 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.1 3 then 2 else 0))
    rw [lat 0 (by exact h0b), obs 3 e2]
  · rfl

def tab_collTff : Tab 2 := fun a w =>
  ![if w.2 0 then 6 else 0,
    2 + (if w.1 0 then 2 else 0),
    1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0),
    if w.2 1 then 6 else 0] a

theorem bad_collTff : Fails tab_collTff := by decide +kernel

include ac hr valid in
theorem no_collTff (e0 : Arr G r 0 1) (e1 : Fork G r 0 2) (e2 : Fork G r 3 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  obtain ⟨u1, h1, h1a, h1b⟩ := e2
  let D : Kit G r 2 := ⟨hr, ![u0, u1], by intro j; fin_cases j <;> first | exact h0 | exact h1⟩
  refine D.refute ac valid (p := tab_collTff) (by decide +kernel) ?_ bad_collTff
  intro a w z obs lat
  fin_cases a
  · change (if w.2 0 then 6 else 0) = (if z.2 0 then 6 else 0)
    rw [lat 0 (by exact h0a)]
  · change (2 + (if w.1 0 then 2 else 0)) = (2 + (if z.1 0 then 2 else 0))
    rw [obs 0 e0]
  · change (1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.2 1 then 2 else 0))
    rw [lat 0 (by exact h0b), lat 1 (by exact h1b)]
  · change (if w.2 1 then 6 else 0) = (if z.2 1 then 6 else 0)
    rw [lat 1 (by exact h1a)]

include ac hr valid in
theorem no_collT (e0 : Arr G r 0 1) (e1 : Head G r 0 2) (e2 : Head G r 3 2) : False := by
  rcases e1 with e1 | e1
  all_goals rcases e2 with e2 | e2
  · exact no_collTaa ac hr valid e0 e1 e2
  · exact no_collTaf ac hr valid e0 e1 e2
  · exact no_collTfa ac hr valid e0 e1 e2
  · exact no_collTff ac hr valid e0 e1 e2

def tab_collYa : Tab 1 := fun a w =>
  ![3,
    1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0),
    1 + (if w.2 0 then 2 else 0) + (if w.1 3 then 2 else 0),
    3] a

theorem bad_collYa : Fails tab_collYa := by decide +kernel

include ac hr valid in
theorem no_collYa (e0 : Arr G r 0 1) (e1 : Fork G r 1 2) (e2 : Arr G r 3 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  let D : Kit G r 1 := ⟨hr, ![u0], by intro j; fin_cases j; exact h0⟩
  refine D.refute ac valid (p := tab_collYa) (by decide +kernel) ?_ bad_collYa
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.2 0 then 2 else 0))
    rw [obs 0 e0, lat 0 (by exact h0a)]
  · change (1 + (if w.2 0 then 2 else 0) + (if w.1 3 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.1 3 then 2 else 0))
    rw [lat 0 (by exact h0b), obs 3 e2]
  · rfl

def tab_collYf : Tab 2 := fun a w =>
  ![3,
    1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0),
    1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0),
    if w.2 1 then 6 else 0] a

theorem bad_collYf : Fails tab_collYf := by decide +kernel

include ac hr valid in
theorem no_collYf (e0 : Arr G r 0 1) (e1 : Fork G r 1 2) (e2 : Fork G r 3 2) : False := by
  obtain ⟨u0, h0, h0a, h0b⟩ := e1
  obtain ⟨u1, h1, h1a, h1b⟩ := e2
  let D : Kit G r 2 := ⟨hr, ![u0, u1], by intro j; fin_cases j <;> first | exact h0 | exact h1⟩
  refine D.refute ac valid (p := tab_collYf) (by decide +kernel) ?_ bad_collYf
  intro a w z obs lat
  fin_cases a
  · rfl
  · change (1 + (if w.1 0 then 2 else 0) + (if w.2 0 then 2 else 0)) = (1 + (if z.1 0 then 2 else 0) + (if z.2 0 then 2 else 0))
    rw [obs 0 e0, lat 0 (by exact h0a)]
  · change (1 + (if w.2 0 then 2 else 0) + (if w.2 1 then 2 else 0)) = (1 + (if z.2 0 then 2 else 0) + (if z.2 1 then 2 else 0))
    rw [lat 0 (by exact h0b), lat 1 (by exact h1b)]
  · change (if w.2 1 then 6 else 0) = (if z.2 1 then 6 else 0)
    rw [lat 1 (by exact h1a)]

include ac hr valid in
theorem no_collY (e0 : Arr G r 0 1) (e1 : Fork G r 1 2) (e2 : Head G r 3 2) : False := by
  rcases e2 with e2 | e2
  · exact no_collYa ac hr valid e0 e1 e2
  · exact no_collYf ac hr valid e0 e1 e2

end

end

/- Certify separations in the original moral graph. A contains the active
roles and is closed under incoming projected arrows. For each ancestral
vertex, follow a path to its first active role. The fork condition makes
the color L of this role independent of the path. An unconditioned parent
has the same color as its child, so moral edges preserve the color even
when the common child is conditioned on. -/
noncomputable section

variable {n : ℕ} {H G : Graph (Fin n)} {r : R → Fin n}

theorem Wire.pre {i j b : Fin n} (h : Wire H r j b) (hj : Hidden r j) (e : i ∈ H j) :
    Wire H r i b := by
  induction h with
  | edge m => exact .step (.edge e) hj m
  | step _ hu m ih => exact .step ih hu m

def Ends (H : Graph (Fin n)) (r : R → Fin n) (i : Fin n) (b : R) :=
  r b = i ∨ (Hidden r i ∧ Wire H r i (r b))

theorem Ends.pre {i j : Fin n} {b : R} (h : Ends H r j b) (e : i ∈ H j) :
    Wire H r i (r b) := by
  rcases h with rfl | ⟨hj,h⟩
  · exact .edge e
  · exact h.pre hj e

theorem ends_role {a b} (hr : Function.Injective r) (h : Ends H r (r a) b) : b = a :=
  h.elim (fun e => hr e) (fun e => False.elim (e.1 a rfl))

theorem cover {A : R → Prop} (cl : ∀ a b, Arr H r a b → A b → A a)
    {S : Finset (Fin n)} (hs : ∀ i ∈ S, ∃ a, r a = i ∧ A a) :
    ∀ i ∈ ancestors H S, ∃ a, Ends H r i a ∧ A a := by
  suffices ∀ m, ∀ i ∈ (addParents H)^[m] S, ∃ a, Ends H r i a ∧ A a from this _
  intro m
  induction m with
  | zero =>
    intro i hi
    obtain ⟨a,e,h⟩ := hs i hi
    exact ⟨a,Or.inl e,h⟩
  | succ m ih =>
    intro i hi
    rw [Function.iterate_succ_apply',addParents,mem_union] at hi
    rcases hi with hi | hi
    · exact ih i hi
    simp only [mem_filter,mem_univ,true_and] at hi
    obtain ⟨j,hj,e⟩ := hi
    obtain ⟨b,u,v⟩ := ih j hj
    by_cases a : ∃ a, r a = i
    · obtain ⟨a,rfl⟩ := a
      exact ⟨a,Or.inl rfl,cl a b (u.pre e) v⟩
    · exact ⟨b,Or.inr ⟨fun c h => a ⟨c,h⟩, u.pre e⟩,v⟩

theorem avoid {A : R → Prop} (hr : Function.Injective r)
    (cl : ∀ a b, Arr G r a b → A b → A a) {a b} (ha : ¬ A a) (hb : A b) :
    r a ∉ ancestors G {r b} := by
  intro h
  obtain ⟨c,e,u⟩ := cover cl (S := {r b}) (fun i hi =>
    ⟨b,(mem_singleton.mp hi).symm,hb⟩) _ h
  exact ha (ends_role hr e ▸ u)

theorem cutSep {x y : Fin n} {z : Finset (Fin n)} {c : Fin n → Prop}
    (diff : ¬ (c x ↔ c y))
    (step : ∀ i j, j ∈ ancestors H ({x} ∪ {y} ∪ z) → i ∈ H j → i ∉ z → (c i ↔ c j)) :
    DSep H {x} {y} z := by
  suffices ∀ a b, ({a} ∪ {b} ∪ z : Finset (Fin n)) = {x} ∪ {y} ∪ z →
      ¬ (c a ↔ c b) → DSepDir H {a} {b} z by
    exact ⟨this x y rfl diff, this y x (by rw [union_comm {y}]) (fun e => diff e.symm)⟩
  intro a b e d
  unfold DSepDir
  rw [e]
  let U := ancestors H ({x} ∪ {y} ∪ z)
  have key : ∀ m, ∀ i ∈ (addNeighbours H U z)^[m] ({a} \ z), i ∉ z ∧ (c a ↔ c i) := by
    intro m
    induction m with
    | zero =>
      intro i hi
      obtain ⟨h,g⟩ := mem_sdiff.mp hi
      rw [mem_singleton.mp h] at *
      exact ⟨g,Iff.rfl⟩
    | succ m ih =>
      intro j hj
      rw [Function.iterate_succ_apply',addNeighbours,mem_union] at hj
      rcases hj with h | h
      · exact ih j h
      simp only [mem_filter,mem_univ,true_and] at h
      obtain ⟨hj,i,hi,ui,uj,adj⟩ := h
      obtain ⟨hz,eq⟩ := ih i hi
      refine ⟨hj,eq.trans ?_⟩
      rcases adj with e | e | ⟨k,hk,u,v⟩
      · exact (step _ _ ui e hj).symm
      · exact step _ _ uj e hz
      · exact (step _ _ hk u hz).trans (step _ _ hk v hj).symm
  apply disjoint_left.mpr
  intro i hi h
  obtain rfl := mem_singleton.mp (mem_sdiff.mp h).1
  exact d (key _ i hi).2

theorem colorSep {A L : R → Prop} {x y : R} {z : Finset R} (hr : Function.Injective r)
    (ax : A x) (ay : A y) (az : ∀ i ∈ z, A i) (lx : L x) (ly : ¬ L y)
    (cl : ∀ a b, Arr H r a b → A b → A a)
    (dir : ∀ a b, Arr H r a b → A b → a ∉ z → (L a ↔ L b))
    (bi : ∀ a b, Fork H r a b → A a → A b → (L a ↔ L b)) :
    DSep H {r x} {r y} (z.image r) := by
  let c (i : Fin n) := ∃ a, Ends H r i a ∧ A a ∧ L a
  have uni (i) (b) (u : Ends H r i b) (v : A b) : c i ↔ L b := by
    refine ⟨?_,fun e => ⟨b,u,v,e⟩⟩
    rintro ⟨a,w,h,l⟩
    rcases u with rfl | ⟨hid,wb⟩
    · exact ends_role hr w ▸ l
    rcases w with e | ⟨_,wa⟩
    · exact (hid _ e).elim
    · exact (bi a b ⟨i,hid,wa,wb⟩ h v).mp l
  apply cutSep (c := c)
  · intro e
    exact ly ((uni _ y (Or.inl rfl) ay).mp (e.mp ⟨x,Or.inl rfl,ax,lx⟩))
  intro i j hj e hz
  have hs : ∀ i ∈ ({r x} ∪ {r y} ∪ z.image r : Finset (Fin n)), ∃ a, r a = i ∧ A a := by
    intro i hi
    simp only [mem_union,mem_singleton,mem_image] at hi
    rcases hi with (rfl | rfl) | ⟨a,h,rfl⟩
    · exact ⟨x,rfl,ax⟩
    · exact ⟨y,rfl,ay⟩
    · exact ⟨a,rfl,az _ h⟩
  obtain ⟨b,u,v⟩ := cover cl hs j hj
  refine Iff.trans ?_ (uni j b u v).symm
  by_cases h : ∃ a, r a = i
  · obtain ⟨a,rfl⟩ := h
    exact (uni _ a (Or.inl rfl) (cl a b (u.pre e) v)).trans
      (dir a b (u.pre e) v (fun m => hz (mem_image_of_mem r m)))
  · exact uni _ b (Or.inr ⟨fun a m => h ⟨a,m⟩, u.pre e⟩) v

theorem Wire.underG {i j t : Fin n} (h : Wire (under G {t}) r i j) :
    i ≠ t ∧ Wire G r i j := by
  induction h with
  | edge e =>
    have u := mem_sdiff.mp e
    exact ⟨fun m => u.2 (mem_singleton.mpr m), .edge u.1⟩
  | step _ h e ih => exact ⟨ih.1,.step ih.2 h (mem_sdiff.mp e).1⟩

theorem underSep {A L : R → Prop} {z : Finset R} (hr : Function.Injective r)
    (ax : A 0) (ay : A 1) (az : ∀ i ∈ z, A i) (lx : L 0) (ly : ¬ L 1)
    (cl : ∀ a b, Arr G r a b → a ≠ 0 → A b → A a)
    (dir : ∀ a b, Arr G r a b → a ≠ 0 → A b → a ∉ z → (L a ↔ L b))
    (bi : ∀ a b, Fork G r a b → A a → A b → (L a ↔ L b)) :
    DSep (under G {r 0}) {r 0} {r 1} (z.image r) := by
  apply colorSep hr ax ay az lx ly
  · exact fun a b w => cl a b (Wire.underG w).2 (fun e => (Wire.underG w).1 (congrArg r e))
  · exact fun a b w => dir a b (Wire.underG w).2 (fun e => (Wire.underG w).1 (congrArg r e))
  · rintro a b ⟨i,h,u,v⟩
    exact bi a b ⟨i,h,u.underG.2,v.underG.2⟩

end

/- Apply the separation certificates. The finite case splits below check
the two endpoints of a possible edge against the four roles. The branch
of the criterion depends on whether T has a wire to Y and to A. -/
noncomputable section

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
variable (ac : Acyclic G) (hr : Function.Injective r)
  (valid : Formula.ValidAll G (F.map r) (r 0) (r 1))
include ac hr valid

theorem not_anc_y (ty : ¬ Arr G r 0 1) : r 0 ∉ ancestors G {r 1} := by
  let A : R → Prop := ![False,True,
    Arr G r 2 1 ∨ Arr G r 2 3 ∧ Arr G r 3 1,
    Arr G r 3 1 ∨ Arr G r 3 2 ∧ Arr G r 2 1]
  refine avoid (A := A) hr ?_ (fun h => h) True.intro
  intro a b
  fin_cases a <;> fin_cases b <;> simp [A]
  · exact ty
  · exact fun e => ⟨no_viaA ac hr valid e,no_viaAB ac hr valid e⟩
  · exact fun e => ⟨no_viaB ac hr valid e,no_viaBA ac hr valid e⟩
  · exact Or.inl
  · exact fun e h => h.elim (fun u => Or.inr ⟨e,u⟩) (fun u => Or.inl u.2)
  · exact Or.inl
  · exact fun e h => h.elim (fun u => Or.inr ⟨e,u⟩) (fun u => Or.inl u.2)

theorem sep_null (ty : ¬ Arr G r 0 1) : DSep G {r 0} {r 1} {r 2,r 3} := by
  have ca (h : Head G r 1 2) : ¬Head G r 0 2 ∧ (Head G r 0 3 → ¬Fork G r 2 3) :=
    ⟨fun u => no_collA ac hr valid u h, fun u e => no_collBA ac hr valid u e.rev h⟩
  have cb (h : Head G r 1 3) : ¬Head G r 0 3 ∧ (Head G r 0 2 → ¬Fork G r 3 2) :=
    ⟨fun u => no_collB ac hr valid u h, fun u e => no_collAB ac hr valid u e.rev h⟩
  have ab (e : Fork G r 2 3) :
      (Head G r 0 2 ∨ Head G r 0 3 ∧ Fork G r 2 3 ↔
       Head G r 0 3 ∨ Head G r 0 2 ∧ Fork G r 3 2) :=
    ⟨fun h => h.elim (fun u => Or.inr ⟨u,e.rev⟩) (fun u => Or.inl u.1),
     fun h => h.elim (fun u => Or.inr ⟨u,e⟩) (fun u => Or.inl u.1)⟩
  let L : R → Prop := ![True,False,
    Head G r 0 2 ∨ Head G r 0 3 ∧ Fork G r 2 3,
    Head G r 0 3 ∨ Head G r 0 2 ∧ Fork G r 3 2]
  rw [show ({r 2, r 3} : Finset _) = ({2,3} : Finset R).image r by simp]
  refine colorSep (A := fun _ => True) (L := L) (x := 0) (y := 1) hr
    (by trivial) (by trivial) (by simp) True.intro (fun h => h) (by simp) ?_ ?_
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [L]
    · exact ty
    · exact fun e => Or.inl (Or.inl e)
    · exact fun e => Or.inl (Or.inl e)
    · exact no_back ac hr valid
    · exact fun e => ca (Or.inl e)
    · exact fun e => cb (Or.inl e)
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [L]
    · exact no_conf ac hr valid
    · exact fun e => Or.inl (Or.inr e)
    · exact fun e => Or.inl (Or.inr e)
    · exact fun e => no_conf ac hr valid e.rev
    · exact fun e => ca (Or.inr e)
    · exact fun e => cb (Or.inr e)
    · exact fun e => Or.inl (Or.inr e.rev)
    · exact fun e => ca (Or.inr e.rev)
    · exact ab
    · exact fun e => Or.inl (Or.inr e.rev)
    · exact fun e => cb (Or.inr e.rev)
    · exact fun e => (ab e.rev).symm

theorem sep_tb (ty : Arr G r 0 1) : DSep G {r 0} {r 3} {r 2,r 1} := by
  let L : R → Prop := ![True,True,¬ Head G r 3 2,False]
  rw [show ({r 2, r 1} : Finset _) = ({2,1} : Finset R).image r by simp]
  refine colorSep (A := fun _ => True) (L := L) (x := 0) (y := 3) hr
    (by trivial) (by trivial) (by simp) True.intro (fun h => h) (by simp) ?_ ?_
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [L]
    · exact fun e => no_collT ac hr valid ty (Or.inl e)
    · exact no_tba ac hr valid ty
    · exact no_bt ac hr valid ty
    · exact no_byEdgea ac hr valid ty
    · exact Or.inl
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [L]
    · exact fun e => no_collT ac hr valid ty (Or.inr e)
    · exact no_tbf ac hr valid ty
    · exact no_collY ac hr valid ty
    · exact fun e => no_byEdgef ac hr valid ty e.rev
    · exact fun e => no_collT ac hr valid ty (Or.inr e.rev)
    · exact fun e => no_collY ac hr valid ty e.rev
    · exact fun e => Or.inr e.rev
    · exact fun e => no_tbf ac hr valid ty e.rev
    · exact no_byEdgef ac hr valid ty
    · exact Or.inr

theorem not_anc_a (ty : Arr G r 0 1) (ta : ¬ Arr G r 0 2) : r 0 ∉ ancestors G {r 2} := by
  let A : R → Prop := ![False,False,True,Arr G r 3 2]
  refine avoid (A := A) hr ?_ (fun h => h) True.intro
  intro a b
  fin_cases a <;> fin_cases b <;> simp [A]
  · exact ta
  · exact fun e => (no_tba ac hr valid ty e).elim
  · exact no_descA ac hr valid ty
  · exact no_descB ac hr valid ty

theorem sep_first (ty : Arr G r 0 1) : DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  let A : R → Prop := ![True,True,True,Arr G r 3 2]
  let L : R → Prop := ![True,False,Fork G r 0 2,Fork G r 0 2]
  rw [show ({r 2} : Finset _) = ({2} : Finset R).image r by simp]
  refine underSep (A := A) (L := L) hr True.intro True.intro
    (by simp [A]) True.intro (fun h => h) ?_ ?_ ?_
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [A]
    · exact fun e => (no_bt ac hr valid ty e).elim
    · exact fun e => (no_byEdgea ac hr valid ty e).elim
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [L,A]
    · exact no_back ac hr valid
    · exact fun e => (no_descA ac hr valid ty e).elim
    · exact fun e u => (no_descB ac hr valid ty e u).elim
    · exact fun e => (no_bt ac hr valid ty e).elim
    · exact fun e => (no_byEdgea ac hr valid ty e).elim
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [L,A]
    · exact no_conf ac hr valid
    · exact fun e => (no_tbf ac hr valid ty e).elim
    · exact fun e => no_conf ac hr valid e.rev
    · exact fun e u => no_collAff ac hr valid u e
    · exact fun e => (no_byEdgef ac hr valid ty e.rev).elim
    · exact fun e => e.rev
    · exact fun e u => no_collAff ac hr valid u e.rev
    · exact fun e => (no_tbf ac hr valid ty e.rev).elim
    · exact fun e => (no_byEdgef ac hr valid ty e).elim

theorem sep_ay (ty : Arr G r 0 1) (ta : Arr G r 0 2) : DSep G {r 2} {r 1} {r 0} := by
  let A : R → Prop := ![True,True,True,False]
  let L : R → Prop := ![True,False,True,False]
  rw [show ({r 0} : Finset _) = ({0} : Finset R).image r by simp]
  refine colorSep (A := A) (L := L) (x := 2) (y := 1) hr True.intro True.intro
    (by simp [A]) True.intro (fun h => h) ?_ ?_ ?_
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [A]
    · exact no_bt ac hr valid ty
    · exact no_byEdgea ac hr valid ty
    · exact no_collTaa ac hr valid ty ta
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [L,A]
    · exact no_back ac hr valid
    · exact no_descA ac hr valid ty
    · exact no_viaA ac hr valid ta
    · exact no_bt ac hr valid ty
    · exact no_collTaa ac hr valid ty ta
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [L,A]
    · exact no_conf ac hr valid
    · exact fun e => no_conf ac hr valid e.rev
    · exact no_collAaf ac hr valid ta
    · exact fun e => no_collAaf ac hr valid ta e.rev

theorem sep_second (ty : Arr G r 0 1) (ta : Arr G r 0 2) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ := by
  have at' (u : Arr G r 2 0) : False := by
    obtain ⟨d,hd⟩ := ac
    exact lt_asymm (Wire.lt hd ta) (Wire.lt hd u)
  let A : R → Prop := ![True,True,False,False]
  let L : R → Prop := ![True,False,False,False]
  rw [← image_empty (f := r)]
  refine underSep (A := A) (L := L) hr True.intro True.intro
    (by simp) True.intro (fun h => h) ?_ ?_ ?_
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [A]
    · exact at'
    · exact no_viaA ac hr valid ta
    · exact no_bt ac hr valid ty
    · exact no_byEdgea ac hr valid ty
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [L,A]
    · exact no_back ac hr valid
    · exact at'
    · exact no_bt ac hr valid ty
  · intro a b
    fin_cases a <;> fin_cases b <;> simp [L,A]
    · exact no_conf ac hr valid
    · exact fun e => no_conf ac hr valid e.rev

end

theorem necessary : Formula.Necessary F C := by
  intro n G ac r hr valid
  simp [C,Crit.Holds,Mut.graph]
  by_cases ty : Arr G r 0 1
  · have tb := sep_tb ac hr valid ty
    by_cases ta : Arr G r 0 2
    · exact Or.inr (Or.inl ⟨tb,sep_ay ac hr valid ty ta,sep_second ac hr valid ty ta⟩)
    · exact Or.inl ⟨tb,not_anc_a ac hr valid ty ta,sep_first ac hr valid ty⟩
  · exact Or.inr (Or.inr ⟨sep_null ac hr valid ty,not_anc_y ac hr valid ty⟩)

end


end IdTheory.Discovered.Shape57

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape57.F IdTheory.Discovered.Shape57.C :=
  IdTheory.Discovered.Shape57.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape57.F IdTheory.Discovered.Shape57.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape57.necessary

#print axioms IdTheory.Discovered.Shape57.necessary
