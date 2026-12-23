import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape60

open IdTheory Finset

/-- The shape: (sum_{a} P(a) ((sum_{b} P(b) P(t | a, b, y) P(y | a))) / ((sum_{b, y} P(b) P(t | a, b, y) P(y | a)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 ∅) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {1, 2, 3}) (.prob 1 {2})))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {B} | {A, Y} in G) ∧ ((¬(T ∈ An(A) in G) ∧ ({T} ⊥ {Y} | {A} in G[under T])) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {A} | {T} in G))))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.and (.dsep ⟨[], []⟩ [0] [3] [2, 1]) (.or (.and (.not (.anc ⟨[], []⟩ 0 2)) (.dsep ⟨[], [0]⟩ [0] [1] [2])) (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [2] [0])))))
/-
Proof outline. D i j is a directed path from role i to role j with only
unbound internal nodes. H i j is a pair of such paths starting at a common
unbound node and ending at i and j. Neither predicate requires disjoint paths.

We first show how to realize small binary models on these links inside the
given DAG. Each unbound node can relay several bits in separate coordinates.
Tables.transfer justifies deterministic copying by a limit of strictly
positive models. Wires.refute then reduces a proposed witness to an exact
rational inequality. In the names of the witness lemmas, lowercase pairs
denote D and uppercase pairs denote H, with t, y, a, b in role order.

Finally, region_anc and sepDir lift cuts on the roles to the ancestral moral
graph. If D t y fails, validity excludes every mediated path as well as
connections given a and b. If D t y holds, validity isolates b given a and y.
The two remaining cases are distinguished by D t a.
-/
set_option maxHeartbeats 800000
noncomputable section

-- Limits from the right, used to approximate deterministic relays.
def AtZero (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < x → x < δ → |f x - f 0| < ε

namespace AtZero
variable {f g : ℝ → ℝ}

theorem fixed (a : ℝ) : AtZero (fun _ => a) :=
  fun _ h => ⟨1, one_pos, fun _ _ _ => by simpa using h⟩

theorem ident : AtZero (fun x => x) :=
  fun ε h => ⟨ε,h,fun x hx he => by simpa [abs_of_pos hx] using he⟩

theorem add (a : AtZero f) (b : AtZero g) : AtZero (fun x => f x + g x) := by
  intro ε h
  obtain ⟨u,hu,p⟩ := a (ε/2) (by linarith)
  obtain ⟨v,hv,q⟩ := b (ε/2) (by linarith)
  refine ⟨min u v, lt_min hu hv, fun x hx he => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp he
  rw [show f x + g x - (f 0 + g 0) = (f x - f 0) + (g x - g 0) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith [p x hx h1, q x hx h2])

theorem mul (a : AtZero f) (b : AtZero g) : AtZero (fun x => f x * g x) := by
  intro ε h
  have hf : 0 < |f 0| + 1 := by linarith [abs_nonneg (f 0)]
  have hg : 0 < |g 0| + 1 := by linarith [abs_nonneg (g 0)]
  obtain ⟨u,hu,p⟩ := a (min 1 (ε/2/(|g 0|+1))) (lt_min one_pos (div_pos (by linarith) hg))
  obtain ⟨v,hv,q⟩ := b (ε/2/(|f 0|+1)) (div_pos (by linarith) hf)
  refine ⟨min u v, lt_min hu hv, fun x hx he => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp he
  obtain ⟨k,l⟩ := lt_min_iff.mp (p x hx h1)
  have e1 := (lt_div_iff₀ hg).mp l
  have e2 := (lt_div_iff₀ hf).mp (q x hx h2)
  have hfx : |f x| ≤ |f 0| + 1 := by linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  rw [show f x * g x - f 0 * g 0 = (f x - f 0) * g 0 + (g x - g 0) * f x by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_mul]
  linarith [abs_nonneg (f x - f 0), mul_le_mul_of_nonneg_left hfx (abs_nonneg (g x - g 0))]

theorem inv (a : AtZero f) (b : 0 < f 0) : AtZero (fun x => (f x)⁻¹) := by
  intro ε h
  have hp : 0 < f 0 / 2 := by linarith
  obtain ⟨u,hu,p⟩ := a (min (f 0/2) (ε * (f 0/2 * f 0))) (lt_min hp (mul_pos h (mul_pos hp b)))
  refine ⟨u,hu,fun x hx he => ?_⟩
  obtain ⟨l,m⟩ := lt_min_iff.mp (p x hx he)
  have t : f 0 / 2 < f x := by linarith [(abs_lt.mp l).1]
  have z := hp.trans t
  rw [inv_sub_inv z.ne' b.ne', abs_div, abs_sub_comm, abs_of_pos (mul_pos z b)]
  exact (div_lt_iff₀ (mul_pos z b)).mpr (m.trans (mul_lt_mul_of_pos_left
    (mul_lt_mul_of_pos_right t b) h))

theorem div (a : AtZero f) (b : AtZero g) (c : 0 < g 0) :
    AtZero (fun x => f x / g x) := by simpa only [div_eq_mul_inv] using a.mul (b.inv c)

theorem sum {α : Type} (s : Finset α) (h : ℝ → α → ℝ) (a : ∀ i, AtZero (fun x => h x i)) :
    AtZero (fun x => ∑ i ∈ s, h x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact fixed _
  | @insert i s hi ih => simp only [sum_insert hi]; exact (a i).add ih

theorem prod {α : Type} (s : Finset α) (h : ℝ → α → ℝ) (a : ∀ i, AtZero (fun x => h x i)) :
    AtZero (fun x => ∏ i ∈ s, h x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact fixed _
  | @insert i s hi ih => simp only [prod_insert hi]; exact (a i).mul ih

theorem same (a : AtZero f) (b : AtZero g) (e : ∀ x, 0 < x → x < 1 → f x = g x) :
    f 0 = g 0 := by
  by_contra hn
  have h := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨u,hu,p⟩ := a (|f 0 - g 0|/2) (by linarith)
  obtain ⟨v,hv,q⟩ := b (|f 0 - g 0|/2) (by linarith)
  obtain ⟨x,hx,he⟩ := exists_between (lt_min (lt_min hu hv) (show (0:ℝ) < 1 from one_pos))
  obtain ⟨h1,h2⟩ := lt_min_iff.mp he
  obtain ⟨h3,h4⟩ := lt_min_iff.mp h1
  have l := abs_lt.mp (p x hx h3)
  have m := abs_lt.mp (q x hx h4)
  have : |f 0 - g 0| < |f 0 - g 0| := abs_lt.mpr (by constructor <;> linarith [e x hx h2])
  exact lt_irrefl _ this
end AtZero

variable {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

theorem limMarg {p : ℝ → (∀ i, V i) → ℝ} (h : ∀ z, AtZero (fun a => p a z))
    (S : Finset (Fin n)) (z : ∀ i, V i) : AtZero (fun a => marg (p a) S z) :=
  AtZero.sum _ p h

theorem limEval {p : ℝ → (∀ i, V i) → ℝ} (h : ∀ z, AtZero (fun a => p a z))
    (hp : ∀ (S : Finset (Fin 4)) z, 0 < marg (p 0) (S.image r) z)
    (f : Formula (Fin 4)) (z : ∀ i, V i) :
    AtZero (fun a => (f.map r).eval (p a) z) ∧ 0 < (f.map r).eval (p 0) z := by
  induction f generalizing z with
  | prob v s =>
    have hu := hp ({v} ∪ s) z
    rw [image_union, image_singleton] at hu
    exact ⟨(limMarg h _ z).div (limMarg h _ z) (hp s z), div_pos hu (hp s z)⟩
  | mul f g hf hg => exact ⟨(hf z).1.mul (hg z).1, mul_pos (hf z).2 (hg z).2⟩
  | div f g hf hg => exact ⟨(hf z).1.div (hg z).1 (hg z).2, div_pos (hf z).2 (hg z).2⟩
  | sum s f hf =>
    simp only [Formula.map, Formula.eval_sum]
    exact ⟨AtZero.sum _ _ (fun w => (hf w).1), Finset.sum_pos (fun w _ => (hf w).2) ⟨z,by simp⟩⟩

structure Tables (G : Graph (Fin n)) (V : Fin n → Type) [∀ i, Fintype (V i)] where
  k : ∀ i, (∀ j, V j) → V i → ℝ
  loc : ∀ i x y, (∀ j ∈ G i, x j = y j) → k i x = k i y
  nn : ∀ i x v, 0 ≤ k i x v
  norm : ∀ i x, ∑ v, k i x v = 1

namespace Tables
variable (M : Tables G V)
def law (z : ∀ j, V j) := ∏ i, M.k i z (z i)
def cut (t : Fin n) (x z : ∀ j, V j) :=
  if z t = x t then ∏ i ∈ univ \ {t}, M.k i z (z i) else 0

def smooth (a : ℝ) (i : Fin n) (x : ∀ j, V j) (v : V i) :=
  (1 + (-1) * a) * M.k i x v + a * (Fintype.card (V i) : ℝ)⁻¹

theorem transfer (hv : Formula.Valid G V (F.map r) (r 0) (r 1))
    (hp : ∀ (S : Finset (Fin 4)) z, 0 < marg M.law (S.image r) z)
    (x : ∀ j, V j) :
    (F.map r).eval M.law x = marg (M.cut (r 0) x) {r 1} x := by
  let p (a : ℝ) (z : ∀ j, V j) := ∏ i, M.smooth a i z (z i)
  let q (a : ℝ) (z : ∀ j, V j) :=
    if z (r 0) = x (r 0) then ∏ i ∈ univ \ {r 0}, M.smooth a i z (z i) else 0
  have p0 : p 0 = M.law := by funext z; simp [p, law, smooth]
  have q0 : q 0 = M.cut (r 0) x := by funext z; simp [q, cut, smooth]
  have hs (z : ∀ j, V j) (i : Fin n) : AtZero (fun a => M.smooth a i z (z i)) :=
    (((AtZero.fixed 1).add ((AtZero.fixed (-1)).mul AtZero.ident)).mul
      (AtZero.fixed _)).add (AtZero.ident.mul (AtZero.fixed _))
  have pl (z) : AtZero (fun a => p a z) := AtZero.prod _ _ (hs z)
  have ql (z) : AtZero (fun a => q a z) := by
    unfold q
    split
    · exact AtZero.prod _ _ (hs z)
    · exact AtZero.fixed _
  rw [← p0, ← q0]
  apply AtZero.same (limEval pl (r := r) (p0.symm ▸ hp) F x).1 (limMarg ql _ x)
  intro a ha ha'
  have hc (i) : (0:ℝ) < Fintype.card (V i) := by
    have : Nonempty (V i) := ⟨x i⟩
    exact_mod_cast Fintype.card_pos
  let N : Model G V := {
    cpt := M.smooth a
    local_ := by intro i z w h; funext v; unfold smooth; rw [M.loc i z w h]
    pos := fun i z v => add_pos_of_nonneg_of_pos
      (mul_nonneg (by linarith) (M.nn i z v)) (mul_pos ha (inv_pos.mpr (hc i)))
    norm := by
      intro i z
      simp only [smooth, sum_add_distrib, ← Finset.mul_sum, M.norm, sum_const,
        card_univ, nsmul_eq_mul]
      have := mul_inv_cancel₀ (hc i).ne'
      rw [this]; ring
  }
  have hq : q a = N.doJoint {r 0} x := by funext z; simp [q, Model.doJoint, N]
  rw [hq]
  exact hv N x
end Tables
end

noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}

def obs (r : Fin 4 → Fin n) := univ.image r

-- A nonempty directed path whose internal vertices are unbound.
inductive Link (G : Graph (Fin n)) (r : Fin 4 → Fin n) : Fin n → Fin n → Prop
| edge {u v} : u ∈ G v → Link G r u v
| step {u p v} : u ∈ G p → p ∉ obs r → Link G r p v → Link G r u v

def D (G : Graph (Fin n)) (r : Fin 4 → Fin n) (u v : Fin 4) :=
  Link G r (r u) (r v)
def H (G : Graph (Fin n)) (r : Fin 4 → Fin n) (u v : Fin 4) :=
  ∃ p, p ∉ obs r ∧ Link G r p (r u) ∧ Link G r p (r v)

lemma ob (r : Fin 4 → Fin n) (j : Fin 4) : r j ∈ obs r := mem_image_of_mem _ (mem_univ j)
lemma role {i} (hi : i ∈ obs r) : ∃ j, r j = i := by simpa [obs] using hi

lemma Link.snoc {u p v} (h : Link G r u p) (hp : p ∉ obs r) (e : p ∈ G v) :
    Link G r u v := by
  induction h with
  | edge h => exact .step h hp (.edge e)
  | step a b _ ih => exact .step a b (ih hp e)

lemma Link.last {u v} (h : Link G r u v) :
    ∃ p ∈ G v, p = u ∨ p ∉ obs r ∧ Link G r u p := by
  induction h with
  | edge e => exact ⟨_, e, .inl rfl⟩
  | @step i j k e b _ ih =>
    obtain ⟨p,ep,rfl|⟨c,d⟩⟩ := ih
    · exact ⟨_,ep,.inr ⟨b,.edge e⟩⟩
    · exact ⟨_,ep,.inr ⟨c,.step e b d⟩⟩

abbrev Ch (m : ℕ) := Fin 4 ⊕ Fin m
abbrev Bits (m : ℕ) := Ch m → Bool

def size (r : Fin 4 → Fin n) (m : ℕ) (i : Fin n) : ℕ :=
  if i ∈ obs r then Fintype.card Bool else Fintype.card (Bits m)
abbrev Sp (r : Fin 4 → Fin n) (m : ℕ) (i : Fin n) := Fin (size r m i)
abbrev State (r : Fin 4 → Fin n) (m : ℕ) := ∀ i, Sp r m i

def ro {i} (hi : i ∈ obs r) (m : ℕ) : Sp r m i ≃ Bool :=
  (Fintype.equivFinOfCardEq (by simp [size,hi])).symm
def rh {i} (hi : i ∉ obs r) (m : ℕ) : Sp r m i ≃ Bits m :=
  (Fintype.equivFinOfCardEq (by simp [size,hi])).symm

structure Wires (G : Graph (Fin n)) (r : Fin 4 → Fin n) (m : ℕ) where
  inj : Function.Injective r
  dag : Acyclic G
  src : Fin m → Fin n
  free : ∀ l, src l ∉ obs r

def view (x : State r m) (j : Fin 4) : Bool := ro (ob r j) m (x (r j))

namespace Wires
variable (w : Wires G r m)
def srcOf : Ch m → Fin n := Sum.elim r w.src
def read (x : State r m) (i : Fin n) (c : Ch m) :=
  if hi : i ∈ obs r then ro hi m (x i) else rh hi m (x i) c

def send (i : Fin n) (c : Ch m) : Prop :=
  i = w.srcOf c ∨ i ∉ obs r ∧ Link G r (w.srcOf c) i
def feeds (i : Fin n) (c : Ch m) (p : Fin n) : Prop := p ∈ G i ∧ w.send p c

open Classical in
def input (x : State r m) (i : Fin n) (c : Ch m) : Bool :=
  if h : ∃ p, w.feeds i c p then read x h.choose c else false

theorem locIn (i) (x y : State r m) (e : ∀ j ∈ G i, x j = y j) : w.input x i = w.input y i := by
  funext c
  unfold input
  split
  · rename_i h
    unfold read
    rw [e _ h.choose_spec.1]
  · rfl

theorem link_iff (i c) : Link G r (w.srcOf c) i ↔ ∃ p, w.feeds i c p := by
  refine ⟨fun h => h.last, ?_⟩
  rintro ⟨p,e,h|⟨hp,l⟩⟩
  · exact .edge (h ▸ e)
  · exact l.snoc hp e

def good (x : State r m) :=
  ∀ i, i ∉ obs r → ∀ c, i ≠ w.srcOf c → read x i c = w.input x i c
def extract (x : State r m) (c : Ch m) := read x (w.srcOf c) c

lemma extract_obs (x : State r m) (j) : w.extract x (.inl j) = view x j := by
  change read x (r j) (.inl j) = _; rw [read, dite_eq_left (ob r j)]; rfl

theorem inVal (x : State r m) (hx : w.good x) (i c) (l : Link G r (w.srcOf c) i) :
    w.input x i c = w.extract x c := by
  obtain ⟨rank,hr⟩ := w.dag
  induction i using (measure rank).wf.induction with
  | h i ih =>
    have h := (w.link_iff i c).mp l
    rw [input, dite_eq_left h]
    have a := h.choose_spec
    by_cases b : h.choose = w.srcOf c
    · rw [b]; rfl
    obtain ⟨d,f⟩ := a.2.resolve_left b
    exact (hx _ d c b).trans (ih _ (hr _ _ a.1) f)

open Classical in
-- For fixed source bits there is exactly one consistent relay state.
def pack (v : Bits m) : State r m := fun i =>
  if hi : i ∈ obs r then (ro hi m).symm (v (.inl (role hi).choose))
  else (rh hi m).symm (fun c => if w.send i c then v c else false)

theorem see (v : Bits m) (i c) (s : w.send i c) : read (w.pack v) i c = v c := by
  by_cases hi : i ∈ obs r
  · have h := s.resolve_right (fun h => h.1 hi)
    cases c with
    | inl j =>
      change i = r j at h
      have b : (role hi).choose = j := w.inj ((role hi).choose_spec.trans h)
      simp [read,pack,hi,b]
    | inr l => change i = w.src l at h; exact (w.free l (h ▸ hi)).elim
  · simp [read,pack,hi,s]

theorem unpack (v) : w.extract (w.pack v) = v := funext fun _ => w.see _ _ _ (.inl rfl)

theorem pack_good (v) : w.good (w.pack v) := by
  intro i hi c hc
  unfold input
  split
  · rename_i h
    rw [w.see v i c (.inr ⟨hi,(w.link_iff i c).mpr h⟩), w.see v _ c h.choose_spec.2]
  · rename_i h
    have ns : ¬ w.send i c := fun s => h ((w.link_iff i c).mp (s.resolve_left hc).2)
    simp [read,pack,hi,ns]

theorem repack (x) (hx : w.good x) : w.pack (w.extract x) = x := by
  funext i
  by_cases hi : i ∈ obs r
  · obtain ⟨j,rfl⟩ := role hi
    apply (ro hi m).injective
    change view _ j = view _ j
    rw [← w.extract_obs, w.unpack, w.extract_obs]
  · apply (rh hi m).injective
    funext c
    by_cases s : w.send i c
    · rw [← show read (w.pack (w.extract x)) i c = _ from dite_eq_right hi,
          w.see _ _ _ s]
      rcases s with h | ⟨_,l⟩
      · unfold extract; rw [← h, read, dite_eq_right hi]
      · by_cases e : i = w.srcOf c
        · unfold extract; rw [← e, read, dite_eq_right hi]
        · rw [← w.inVal x hx i c l, ← hx i hi c e,read,dite_eq_right hi]
    · have h : ¬ ∃ p, w.feeds i c p := fun a => s (.inr ⟨hi,(w.link_iff i c).mpr a⟩)
      have e := hx i hi c (fun e => s (.inl e))
      simp [read,input,hi,h] at e
      simp [pack,hi,s,e]

end Wires
end

section
abbrev Predict (m : ℕ) := Fin 4 → Bits m → Bool
abbrev Four := Fin 4 → Bool
def row (t y a b : Bool) : Four := ![t,y,a,b]
def wt (z b : Bool) : ℚ := if b = z then 3/4 else 1/4

variable {m : ℕ}
def factor (K : Predict m) (v : Bits m) (j : Fin 4) : ℚ := wt (K j v) (v (.inl j))

-- The treatment table is omitted in the interventional weight.
-- We will only sum that weight over states with treatment fixed.
def likelihood (K : Predict m) (doT : Bool) (v : Bits m) : ℚ :=
  (1/2)^m * ((if doT then 1 else factor K v 0) *
    factor K v 1 * factor K v 2 * factor K v 3)

def bitsum : (m : ℕ) → ((Fin m → Bool) → ℚ) → ℚ
  | 0, f => f Fin.elim0
  | k+1, f => bitsum k (fun x => f (Fin.cons false x)) + bitsum k (fun x => f (Fin.cons true x))

def mass (K : Predict m) (d : Bool) (t y a b : Bool) :=
  bitsum m (fun z => likelihood K d (Sum.elim (row t y a b) z))

abbrev Tbl := Bool → Bool → Bool → Bool → ℚ
def both (f : Bool → ℚ) := f true + f false
def yab (p : Tbl) (y a b : Bool) := both (fun t => p t y a b)
def ya (p : Tbl) (y a : Bool) := both (yab p y a)
def pa (p : Tbl) (a : Bool) := both (fun y => ya p y a)
def pb (p : Tbl) (b : Bool) := both (fun a => both (fun y => yab p y a b))
def tot (p : Tbl) := both (pa p)
def part (p : Tbl) (a y : Bool) :=
  both fun b => (pb p b / tot p) * (p true y a b / yab p y a b * (ya p y a / pa p a))
def score (p : Tbl) :=
  both fun a => (pa p a / tot p) * (part p a true / both (part p a))
def target (p : Tbl) := both (fun a => both (p true true a))

def bad (K : Predict m) : Prop := score (mass K false) ≠ target (mass K true)
instance (K : Predict m) : Decidable (bad K) := by unfold bad; infer_instance

theorem bitsum_eq (f : (Fin m → Bool) → ℚ) : bitsum m f = ∑ v, f v := by
  induction m with
  | zero =>
    rw [bitsum, Fintype.sum_unique]
    congr 1
  | succ m ih =>
    rw [bitsum, ih, ih, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Bool)) f,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    rfl

theorem wt_pos (z b) : 0 < (wt z b : ℝ) := by unfold wt; split <;> norm_num
theorem wt_norm (z) : ∑ b, (wt z b : ℝ) = 1 := by
  cases z <;> norm_num [Fintype.sum_bool, wt]

theorem ratPower (q : ℚ) (k : ℕ) : ((q ^ k : ℚ) : ℝ) = (q : ℝ)^k := by
  induction k <;> simp_all [pow_succ, Rat.cast_mul]

theorem likelihood_pos (K : Predict m) (d) (v) : 0 < (likelihood K d v : ℝ) := by
  have hp : 0 < ((1/2 : ℚ) : ℝ) := by norm_num
  have hh (j) : 0 < (factor K v j : ℝ) := wt_pos _ _
  have ht : 0 < ((if d then 1 else factor K v 0 : ℚ) : ℝ) := by
    cases d
    · exact hh 0
    · change 0 < ((1 : ℚ) : ℝ); rw [Rat.cast_one]; exact one_pos
  unfold likelihood
  simp only [Rat.cast_mul, ratPower]
  exact mul_pos (pow_pos hp _) (mul_pos (mul_pos (mul_pos ht (hh 1)) (hh 2)) (hh 3))
end

noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
namespace Wires
variable (w : Wires G r m) (K : Predict m)

def fits : Prop := ∀ j u v, (∀ c, Link G r (w.srcOf c) (r j) → u c = v c) → K j u = K j v

def relay (i : Fin n) (x : State r m) (c : Ch m) (b : Bool) : ℝ :=
  if i = w.srcOf c then 1/2 else if b = w.input x i c then 1 else 0

def make : Tables G (Sp r m) where
  k i x v :=
    if hi : i ∈ obs r then (wt (K (role hi).choose (w.input x i)) (ro hi m v) : ℝ)
    else ∏ c, w.relay i x c (rh hi m v c)
  loc := by
    intro i x y h
    funext v
    simp only [relay,w.locIn i x y h]
  nn := by
    intro i x v
    split
    · exact (wt_pos _ _).le
    · apply prod_nonneg
      intro c _
      unfold relay
      split_ifs <;> norm_num
  norm := by
    intro i x
    by_cases hi : i ∈ obs r
    · simp only [dite_eq_left hi]
      rw [Equiv.sum_comp (ro hi m) (fun b => (wt (K _ (w.input x i)) b : ℝ))]
      exact wt_norm _
    · simp only [dite_eq_right hi]
      rw [Equiv.sum_comp (rh hi m) (fun v => ∏ c, w.relay i x c (v c)),
        ← Fintype.prod_sum (w.relay i x)]
      apply prod_eq_one
      intro c _
      by_cases e : i = w.srcOf c
      · norm_num [relay,e,Fintype.sum_bool]
      · simp [relay,e]

def jointD (d : Bool) (x : State r m) : ℝ :=
  ∏ i, if d = true ∧ i = r 0 then 1 else (w.make K).k i x (x i)

-- Every latent channel contributes a single fair coin factor, including
-- when multiple channels originate at the same node.
theorem hidden (x : State r m) (hx : w.good x) :
    (∏ i ∈ univ \ obs r, (w.make K).k i x (x i)) = (1/2 : ℝ)^m := by
  have aux : ∀ i ∈ univ \ obs r, (w.make K).k i x (x i) =
      ∏ c, if i = w.srcOf c then (1/2 : ℝ) else 1 := by
    intro i hi
    have a := (mem_sdiff.mp hi).2
    simp only [make, dite_eq_right a]
    apply prod_congr rfl
    intro c _
    by_cases e : i = w.srcOf c
    · simp [relay,e]
    · have h := hx i a c e
      rw [read,dite_eq_right a] at h
      simp [relay,e,h]
  rw [prod_congr rfl aux,prod_comm,Fintype.prod_sum_type]
  simp [prod_ite_eq',srcOf,ob,w.free]

theorem obsK (x : State r m) (hx : w.good x) (hf : w.fits K) (j) :
    (w.make K).k (r j) x (x (r j)) = (factor K (w.extract x) j : ℝ) := by
  have e : (role (ob r j)).choose = j := w.inj (role (ob r j)).choose_spec
  have eq := hf j (w.input x (r j)) (w.extract x) (w.inVal x hx (r j))
  simp only [make,dite_eq_left (ob r j),e,eq,factor,extract_obs,view]

theorem joint_good (x : State r m) (hx : w.good x) (hf : w.fits K) (d) :
    w.jointD K d x = (likelihood K d (w.extract x) : ℝ) := by
  unfold jointD
  rw [← prod_sdiff (subset_univ (obs r))]
  have h : (∏ i ∈ univ \ obs r, if d = true ∧ i = r 0 then (1:ℝ) else (w.make K).k i x (x i))
      = (1/2 : ℝ)^m := by
    rw [← w.hidden K x hx]
    apply prod_congr rfl
    intro i hi
    exact ite_eq_right (fun (he : d = true ∧ i = r 0) => (mem_sdiff.mp hi).2 (he.2.symm ▸ ob r 0))
  rw [h, obs,prod_image w.inj.injOn,Fin.prod_univ_four]
  cases d <;> simp only [w.obsK K x hx hf, likelihood, w.inj.eq_iff, Rat.cast_mul,
    ratPower, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] <;> norm_num

theorem joint_zero (x : State r m) (hx : ¬w.good x) (d) : w.jointD K d x = 0 := by
  unfold good at hx
  push Not at hx
  obtain ⟨i,hi,c,hc,h⟩ := hx
  have ne : i ≠ r 0 := fun e => hi (e.symm ▸ ob r 0)
  apply prod_eq_zero (mem_univ i)
  simp only [ne,and_false,ite_false,make,dite_eq_right hi]
  apply prod_eq_zero (mem_univ c)
  rw [read,dite_eq_right hi] at h
  simp [relay,hc,h]

theorem law_pos (hf : w.fits K) (S : Finset (Fin 4)) (z : State r m) :
    0 < marg (w.make K).law (S.image r) z := by
  let v : Bits m := Sum.elim (view z) (fun _ => false)
  have h (i : Fin 4) : view (w.pack v) i = view z i := by
    rw [← w.extract_obs, w.unpack]; rfl
  have hp := w.joint_good K _ (w.pack_good v) hf false
  simp only [jointD,Bool.false_eq_true,false_and,ite_false] at hp
  apply sum_pos' (fun x _ => prod_nonneg fun i _ => (w.make K).nn i x (x i))
  refine ⟨w.pack v,?_,?_⟩
  · simp only [mem_filter,mem_univ,true_and]
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact (ro (ob r j) m).injective (h j)
  · rw [hp]; exact likelihood_pos _ _ _

end Wires
end

noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
theorem four_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

theorem row_eta (f : Four) : row (f 0) (f 1) (f 2) (f 3) = f := by
  funext i
  rcases four_cases i with rfl|rfl|rfl|rfl <;> rfl

namespace Wires
variable (w : Wires G r m) (K : Predict m)

-- Sum over consistent states by indexing them with the latent bits.
-- The observed bits have already been fixed by the margin.
theorem full (hf : w.fits K) (d) (x : State r m) :
    marg (w.jointD K d) (obs r) x =
      (mass K d (view x 0) (view x 1) (view x 2) (view x 3) : ℝ) := by
  classical
  unfold mass marg
  rw [bitsum_eq,row_eta,Rat.cast_sum]
  let s := univ.filter (fun z : State r m => ∀ i ∈ obs r, z i = x i)
  let f (v : Fin m → Bool) := w.pack (Sum.elim (view x) v)
  let g (z : State r m) (l : Fin m) := w.extract z (.inr l)
  have hf1 (v) : f v ∈ s := by
    simp only [s, mem_filter, mem_univ,true_and]
    intro i hi
    obtain ⟨j,rfl⟩ := role hi
    apply (ro (ob r j) m).injective
    change view (w.pack _) j = view x j
    rw [← w.extract_obs,w.unpack]; rfl
  have hg (z : State r m) (hz : z ∈ s) : Sum.elim (view x) (g z) = w.extract z := by
    funext c
    cases c with
    | inl j =>
      simp only [s,mem_filter,mem_univ,true_and] at hz
      rw [w.extract_obs]
      change view x j = view z j
      unfold view
      rw [hz _ (ob r j)]
    | inr l => rfl
  have reduce : ∑ z ∈ s.filter w.good, w.jointD K d z = ∑ z ∈ s, w.jointD K d z := by
    apply sum_subset (filter_subset _ _)
    intro z hz h
    exact w.joint_zero K z (fun a => h (mem_filter.mpr ⟨hz,a⟩)) d
  symm
  refine Eq.trans ?_ (reduce.trans ?_)
  case refine_2 =>
    apply sum_congr _ (fun _ _ => rfl)
    ext; simp [s]
  refine sum_bij' (fun v _ => f v) (fun z _ => g z)
    (fun v _ => mem_filter.mpr ⟨hf1 v,w.pack_good _⟩) (fun _ _ => mem_univ _) ?_ ?_ ?_
  · intro v _
    funext l
    unfold g f
    rw [w.unpack]; rfl
  · intro z hz
    obtain ⟨a,b⟩ := mem_filter.mp hz
    unfold f
    rw [hg _ a,w.repack _ b]
  · intro v _
    unfold f
    rw [w.joint_good K _ (w.pack_good _) hf d, w.unpack]

theorem do_eq (z : State r m) :
    marg ((w.make K).cut (r 0) z) {r 1} z = marg (w.jointD K true) {r 0, r 1} z := by
  unfold marg
  simp only [sum_filter,Tables.cut,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
  apply sum_congr rfl
  intro x _
  have eq : w.jointD K true x = ∏ i ∈ univ \ {r 0}, (w.make K).k i x (x i) := by
    unfold jointD
    rw [← prod_sdiff (subset_univ {r 0}),prod_singleton]
    simp only [true_and,ite_true,mul_one]
    apply prod_congr rfl
    intro i hi
    have h : i ≠ r 0 := by simpa using hi
    simp [h]
  rw [eq]
  split_ifs <;> simp_all

end Wires

def FullLaw (r : Fin 4 → Fin n) (p : State r m → ℝ) (q : Tbl) :=
  ∀ z, marg p (obs r) z = (q (view z 0) (view z 1) (view z 2) (view z 3) : ℝ)

def upd (x : State r m) (i : Fin 4) (b : Bool) : State r m :=
  Function.update x (r i) ((ro (ob r i) m).symm b)

@[simp] theorem here (x : State r m) (i : Fin 4) (b) :
    view (upd x i b) i = b := by simp [view,upd]

theorem away (hr : Function.Injective r) (x : State r m) (i j : Fin 4) (b) (h : j ≠ i) :
    view (upd x i b) j = view x j := by
  simp [view,upd,Function.update_of_ne (hr.ne h)]

theorem plusMarg (p : State r m → ℝ) (S : Finset (Fin n)) (i : Fin 4) (hi : r i ∉ S)
    (x : State r m) :
    marg p S x = marg p (insert (r i) S) (upd x i true) +
      marg p (insert (r i) S) (upd x i false) := by
  rw [← sum_marg_insert p hi x, ← Equiv.sum_comp (ro (ob r i) m).symm
      (fun b => marg p (insert (r i) S) (Function.update x (r i) b)), Fintype.sum_bool]
  rfl

theorem obs_eq (r : Fin 4 → Fin n) : obs r = {r 0,r 1,r 2,r 3} := by
  have : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide
  simp [obs,this]

namespace FullLaw
variable {p : State r m → ℝ} {q : Tbl}
variable (h : FullLaw r p q) (hr : Function.Injective r)
include h hr

theorem myab (z) : marg p {r 1,r 2,r 3} z = (yab q (view z 1) (view z 2) (view z 3) : ℝ) := by
  rw [plusMarg p _ 0 (by simp [hr.eq_iff]) z, ← obs_eq, h, h]
  simp [yab,both,away hr]

theorem mya (z) : marg p {r 1,r 2} z = (ya q (view z 1) (view z 2) : ℝ) := by
  rw [plusMarg p _ 3 (by simp [hr.eq_iff]) z,
    show ({r 3,r 1,r 2} : Finset _) = {r 1,r 2,r 3} by ext; simp; tauto,
    h.myab hr, h.myab hr]
  simp [ya,both,away hr]

theorem ma (z) : marg p {r 2} z = (pa q (view z 2) : ℝ) := by
  rw [plusMarg p _ 1 (by simp [hr.eq_iff]) z,h.mya hr,h.mya hr]
  simp [pa,both,away hr]

theorem mb (z) : marg p {r 3} z = (pb q (view z 3) : ℝ) := by
  rw [plusMarg p _ 2 (by simp [hr.eq_iff]) z,
    plusMarg p _ 1 (by simp [hr.eq_iff]) (upd z 2 true),
    plusMarg p _ 1 (by simp [hr.eq_iff]) (upd z 2 false)]
  simp [h.myab hr,pb,both,away hr]

theorem mtot (z) : marg p ∅ z = (tot q : ℝ) := by
  rw [plusMarg p _ 2 (by simp) z]
  simp [h.ma hr,tot,both]

theorem out (z) (ht : view z 0 = true) (hy : view z 1 = true) :
    marg p {r 0,r 1} z = (target q : ℝ) := by
  have e : ({r 3,r 2,r 0,r 1} : Finset _) = obs r := by rw [obs_eq]; ext; simp; tauto
  rw [plusMarg p _ 2 (by simp [hr.eq_iff]) z,
    plusMarg p _ 3 (by simp [hr.eq_iff]) (upd z 2 true),
    plusMarg p _ 3 (by simp [hr.eq_iff]) (upd z 2 false),e]
  simp [h _,target,both,away hr,ht,hy]

end FullLaw
end

noncomputable section
variable {n m : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}

theorem singleSum (f : State r m → ℝ) (x : State r m) (j : Fin 4) :
    ∑ z ∈ off {r j} x, f z = f (upd x j true) + f (upd x j false) := by
  rw [show ({r j} : Finset _) = insert (r j) ∅ from rfl,
    sum_off_insert (notMem_empty _) x f,off_empty,sum_singleton,
    ← Equiv.sum_comp (ro (ob r j) m).symm (fun b => f (Function.update x (r j) b)),
    Fintype.sum_bool]
  rfl

theorem doubleSum (f : State r m → ℝ) (x : State r m) (i j : Fin 4) (h : r i ≠ r j) :
    ∑ z ∈ off {r i,r j} x, f z =
      (∑ z ∈ off {r j} (upd x i true), f z) + (∑ z ∈ off {r j} (upd x i false), f z) := by
  rw [show ({r i,r j} : Finset _) = {r j,r i} by ext; simp [or_comm], sum_off_insert (show r j ∉ ({r i} : Finset _) by simp [h.symm])]
  simp only [singleSum]
  simp only [← Equiv.sum_comp (ro (ob r j) m).symm (fun b => f (Function.update (upd x i true) (r j) b)),
    ← Equiv.sum_comp (ro (ob r j) m).symm (fun b => f (Function.update (upd x i false) (r j) b)),
    Fintype.sum_bool]
  rfl

def cell (r : Fin 4 → Fin n) (p : State r m → ℝ) (z : State r m) :=
  cond p {r 3} ∅ z * (cond p {r 0} {r 1,r 2,r 3} z * cond p {r 1} {r 2} z)

namespace FullLaw
variable {p : State r m → ℝ} {q : Tbl}
variable (h : FullLaw r p q) (hr : Function.Injective r)
include h hr

theorem onePart (z : State r m) (ht : view z 0 = true) :
    ∑ w ∈ off {r 3} z, cell r p w = (part q (view z 2) (view z 1) : ℝ) := by
  rw [singleSum]
  have hf (x : State r m) := h x
  simp only [obs_eq,show ({r 0,r 1,r 2,r 3} : Finset _) = {r 1,r 2,r 0,r 3} by ext; simp; tauto] at hf
  simp [cell,cond,h.mb hr,h.mtot hr,h.ma hr,h.mya hr,h.myab hr,hf,away hr,ht,both,part]

theorem each (z : State r m) (ht : view z 0 = true) (hy : view z 1 = true) :
    cond p {r 2} ∅ z * ((∑ w ∈ off {r 3} z, cell r p w) /
      ∑ w ∈ off {r 1,r 3} z, cell r p w) =
      ((pa q (view z 2) / tot q * (part q (view z 2) true / both (part q (view z 2))) : ℚ) : ℝ) := by
  rw [h.onePart hr z ht,doubleSum _ z 1 3 (hr.ne (by decide)),
    h.onePart hr _ (by simp [away hr,ht]),h.onePart hr _ (by simp [away hr,ht])]
  simp [cond,h.ma hr,h.mtot hr,hy,away hr,both]

theorem evalF (z : State r m) (ht : view z 0 = true) (hy : view z 1 = true) :
    (F.map r).eval p z = (score q : ℝ) := by
  simp only [F,Formula.map,image_singleton,image_insert,image_empty, Formula.eval_sum,
    Formula.eval_mul,Formula.eval_div,Formula.eval_prob]
  change (∑ w ∈ off {r 2} z, cond p {r 2} ∅ w * ((∑ x ∈ off {r 3} w, cell r p x) /
      ∑ x ∈ off {r 1,r 3} w, cell r p x)) = _
  rw [singleSum,h.each hr _ (by simp [away hr,ht]) (by simp [away hr,hy]),
    h.each hr _ (by simp [away hr,ht]) (by simp [away hr,hy])]
  simp only [here,score,both,Rat.cast_add]

end FullLaw

theorem Wires.refute (w : Wires G r m) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (K : Predict m) (hf : w.fits K) (hb : bad K) : False := by
  let x := w.pack (fun _ => true)
  have hx (j) : view x j = true := by rw [← w.extract_obs,show x = _ from rfl,w.unpack]
  have ha : FullLaw r (w.make K).law (mass K false) := by
    intro z
    have e : (w.make K).law = w.jointD K false := by funext y; simp [Tables.law,Wires.jointD]
    rw [e]; exact w.full K hf false z
  have hd : FullLaw r (w.jointD K true) (mass K true) := w.full K hf true
  have e := (w.make K).transfer (r := r) (hv (size r m)) (w.law_pos K hf) x
  rw [ha.evalF w.inj x (hx _) (hx _),w.do_eq, hd.out w.inj x (hx _) (hx _)] at e
  exact hb (Rat.cast_inj.mp e)
end

-- Binary witnesses. Each gate returns the conjunction of its inputs
-- with probability 3/4. The private bits are independent and fair.
section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
variable {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
variable (hG : Acyclic G) (hr : Function.Injective r)
  (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
include hG hr hv

theorem avoid_yt (hyt : D G r 1 0) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun v => v (.inl 1), fun _ => true, fun _ => true, fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inl 1)) = (v (.inl 1))
      rw [h (.inl 1) hyt]
    · rfl
    · rfl
    · rfl
  · decide +kernel

theorem avoid_TY (hTY : H G r 0 1) : False := by
  obtain ⟨pTY,nTY,aTY,bTY⟩ := hTY
  let w : Wires G r 1 := ⟨hr,hG,![pTY],by simp [nTY]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun v => v (.inr 0), fun _ => true, fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTY]
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) bTY]
    · rfl
    · rfl
  · decide +kernel

theorem avoid_ta_ya (hta : D G r 0 2) (hya : D G r 1 2) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun _ => true, fun _ => true, fun v => v (.inl 0) && v (.inl 1), fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · change (u (.inl 0) && u (.inl 1)) = (v (.inl 0) && v (.inl 1))
      rw [h (.inl 0) hta, h (.inl 1) hya]
    · rfl
  · decide +kernel

theorem avoid_ta_YA (hta : D G r 0 2) (hYA : H G r 1 2) : False := by
  obtain ⟨pYA,nYA,aYA,bYA⟩ := hYA
  let w : Wires G r 1 := ⟨hr,hG,![pYA],by simp [nYA]⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inr 0), fun v => v (.inl 0) && v (.inr 0), fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aYA]
    · change (u (.inl 0) && u (.inr 0)) = (v (.inl 0) && v (.inr 0))
      rw [h (.inl 0) hta, h (.inr 0) bYA]
    · rfl
  · decide +kernel

theorem avoid_TA_ya (hTA : H G r 0 2) (hya : D G r 1 2) : False := by
  obtain ⟨pTA,nTA,aTA,bTA⟩ := hTA
  let w : Wires G r 1 := ⟨hr,hG,![pTA],by simp [nTA]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun _ => true, fun v => v (.inr 0) && v (.inl 1), fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTA]
    · rfl
    · change (u (.inr 0) && u (.inl 1)) = (v (.inr 0) && v (.inl 1))
      rw [h (.inr 0) bTA, h (.inl 1) hya]
    · rfl
  · decide +kernel

theorem avoid_TA_YA (hTA : H G r 0 2) (hYA : H G r 1 2) : False := by
  obtain ⟨pTA,nTA,aTA,bTA⟩ := hTA
  obtain ⟨pYA,nYA,aYA,bYA⟩ := hYA
  let w : Wires G r 2 := ⟨hr,hG,![pTA, pYA],by simp [Fin.forall_fin_succ, nTA,nYA]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun v => v (.inr 1), fun v => v (.inr 0) && v (.inr 1), fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTA]
    · change (u (.inr 1)) = (v (.inr 1))
      rw [h (.inr 1) aYA]
    · change (u (.inr 0) && u (.inr 1)) = (v (.inr 0) && v (.inr 1))
      rw [h (.inr 0) bTA, h (.inr 1) bYA]
    · rfl
  · decide +kernel

theorem avoid_ta_AB_yb (hta : D G r 0 2) (hAB : H G r 2 3) (hyb : D G r 1 3) : False := by
  obtain ⟨pAB,nAB,aAB,bAB⟩ := hAB
  let w : Wires G r 1 := ⟨hr,hG,![pAB],by simp [nAB]⟩
  apply w.refute hv ![fun _ => true, fun _ => true, fun v => v (.inl 0) && v (.inr 0), fun v => v (.inr 0) && v (.inl 1)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · change (u (.inl 0) && u (.inr 0)) = (v (.inl 0) && v (.inr 0))
      rw [h (.inl 0) hta, h (.inr 0) aAB]
    · change (u (.inr 0) && u (.inl 1)) = (v (.inr 0) && v (.inl 1))
      rw [h (.inr 0) bAB, h (.inl 1) hyb]
  · decide +kernel

theorem avoid_ta_AB_YB (hta : D G r 0 2) (hAB : H G r 2 3) (hYB : H G r 1 3) : False := by
  obtain ⟨pAB,nAB,aAB,bAB⟩ := hAB
  obtain ⟨pYB,nYB,aYB,bYB⟩ := hYB
  let w : Wires G r 2 := ⟨hr,hG,![pAB, pYB],by simp [Fin.forall_fin_succ, nAB,nYB]⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inr 1), fun v => v (.inl 0) && v (.inr 0), fun v => v (.inr 0) && v (.inr 1)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inr 1)) = (v (.inr 1))
      rw [h (.inr 1) aYB]
    · change (u (.inl 0) && u (.inr 0)) = (v (.inl 0) && v (.inr 0))
      rw [h (.inl 0) hta, h (.inr 0) aAB]
    · change (u (.inr 0) && u (.inr 1)) = (v (.inr 0) && v (.inr 1))
      rw [h (.inr 0) bAB, h (.inr 1) bYB]
  · decide +kernel

theorem avoid_TA_AB_yb (hTA : H G r 0 2) (hAB : H G r 2 3) (hyb : D G r 1 3) : False := by
  obtain ⟨pTA,nTA,aTA,bTA⟩ := hTA
  obtain ⟨pAB,nAB,aAB,bAB⟩ := hAB
  let w : Wires G r 2 := ⟨hr,hG,![pTA, pAB],by simp [Fin.forall_fin_succ, nTA,nAB]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun _ => true, fun v => v (.inr 0) && v (.inr 1), fun v => v (.inr 1) && v (.inl 1)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTA]
    · rfl
    · change (u (.inr 0) && u (.inr 1)) = (v (.inr 0) && v (.inr 1))
      rw [h (.inr 0) bTA, h (.inr 1) aAB]
    · change (u (.inr 1) && u (.inl 1)) = (v (.inr 1) && v (.inl 1))
      rw [h (.inr 1) bAB, h (.inl 1) hyb]
  · decide +kernel

theorem avoid_TA_AB_YB (hTA : H G r 0 2) (hAB : H G r 2 3) (hYB : H G r 1 3) : False := by
  obtain ⟨pTA,nTA,aTA,bTA⟩ := hTA
  obtain ⟨pAB,nAB,aAB,bAB⟩ := hAB
  obtain ⟨pYB,nYB,aYB,bYB⟩ := hYB
  let w : Wires G r 3 := ⟨hr,hG,![pTA, pAB, pYB],by simp [Fin.forall_fin_succ, nTA,nAB,nYB]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun v => v (.inr 2), fun v => v (.inr 0) && v (.inr 1), fun v => v (.inr 1) && v (.inr 2)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTA]
    · change (u (.inr 2)) = (v (.inr 2))
      rw [h (.inr 2) aYB]
    · change (u (.inr 0) && u (.inr 1)) = (v (.inr 0) && v (.inr 1))
      rw [h (.inr 0) bTA, h (.inr 1) aAB]
    · change (u (.inr 1) && u (.inr 2)) = (v (.inr 1) && v (.inr 2))
      rw [h (.inr 1) bAB, h (.inr 2) bYB]
  · decide +kernel

theorem avoid_ta_ay (hta : D G r 0 2) (hay : D G r 2 1) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 2), fun v => v (.inl 0), fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 2)) = (v (.inl 2))
      rw [h (.inl 2) hay]
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) hta]
    · rfl
  · decide +kernel

theorem avoid_ta_ab_by (hta : D G r 0 2) (hab : D G r 2 3) (hby : D G r 3 1) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 3), fun v => v (.inl 0), fun v => v (.inl 2)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 3)) = (v (.inl 3))
      rw [h (.inl 3) hby]
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) hta]
    · change (u (.inl 2)) = (v (.inl 2))
      rw [h (.inl 2) hab]
  · decide +kernel

theorem avoid_tb_yb (htb : D G r 0 3) (hyb : D G r 1 3) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun _ => true, fun _ => true, fun _ => true, fun v => v (.inl 0) && v (.inl 1)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · rfl
    · change (u (.inl 0) && u (.inl 1)) = (v (.inl 0) && v (.inl 1))
      rw [h (.inl 0) htb, h (.inl 1) hyb]
  · decide +kernel

theorem avoid_tb_YB (htb : D G r 0 3) (hYB : H G r 1 3) : False := by
  obtain ⟨pYB,nYB,aYB,bYB⟩ := hYB
  let w : Wires G r 1 := ⟨hr,hG,![pYB],by simp [nYB]⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inr 0), fun _ => true, fun v => v (.inl 0) && v (.inr 0)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aYB]
    · rfl
    · change (u (.inl 0) && u (.inr 0)) = (v (.inl 0) && v (.inr 0))
      rw [h (.inl 0) htb, h (.inr 0) bYB]
  · decide +kernel

theorem avoid_TB_yb (hTB : H G r 0 3) (hyb : D G r 1 3) : False := by
  obtain ⟨pTB,nTB,aTB,bTB⟩ := hTB
  let w : Wires G r 1 := ⟨hr,hG,![pTB],by simp [nTB]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun _ => true, fun _ => true, fun v => v (.inr 0) && v (.inl 1)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTB]
    · rfl
    · rfl
    · change (u (.inr 0) && u (.inl 1)) = (v (.inr 0) && v (.inl 1))
      rw [h (.inr 0) bTB, h (.inl 1) hyb]
  · decide +kernel

theorem avoid_TB_YB (hTB : H G r 0 3) (hYB : H G r 1 3) : False := by
  obtain ⟨pTB,nTB,aTB,bTB⟩ := hTB
  obtain ⟨pYB,nYB,aYB,bYB⟩ := hYB
  let w : Wires G r 2 := ⟨hr,hG,![pTB, pYB],by simp [Fin.forall_fin_succ, nTB,nYB]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun v => v (.inr 1), fun _ => true, fun v => v (.inr 0) && v (.inr 1)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTB]
    · change (u (.inr 1)) = (v (.inr 1))
      rw [h (.inr 1) aYB]
    · rfl
    · change (u (.inr 0) && u (.inr 1)) = (v (.inr 0) && v (.inr 1))
      rw [h (.inr 0) bTB, h (.inr 1) bYB]
  · decide +kernel

theorem avoid_tb_AB_ya (htb : D G r 0 3) (hAB : H G r 2 3) (hya : D G r 1 2) : False := by
  obtain ⟨pAB,nAB,aAB,bAB⟩ := hAB
  let w : Wires G r 1 := ⟨hr,hG,![pAB],by simp [nAB]⟩
  apply w.refute hv ![fun _ => true, fun _ => true, fun v => v (.inr 0) && v (.inl 1), fun v => v (.inl 0) && v (.inr 0)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · rfl
    · change (u (.inr 0) && u (.inl 1)) = (v (.inr 0) && v (.inl 1))
      rw [h (.inr 0) aAB, h (.inl 1) hya]
    · change (u (.inl 0) && u (.inr 0)) = (v (.inl 0) && v (.inr 0))
      rw [h (.inl 0) htb, h (.inr 0) bAB]
  · decide +kernel

theorem avoid_tb_AB_YA (htb : D G r 0 3) (hAB : H G r 2 3) (hYA : H G r 1 2) : False := by
  obtain ⟨pAB,nAB,aAB,bAB⟩ := hAB
  obtain ⟨pYA,nYA,aYA,bYA⟩ := hYA
  let w : Wires G r 2 := ⟨hr,hG,![pAB, pYA],by simp [Fin.forall_fin_succ, nAB,nYA]⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inr 1), fun v => v (.inr 0) && v (.inr 1), fun v => v (.inl 0) && v (.inr 0)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inr 1)) = (v (.inr 1))
      rw [h (.inr 1) aYA]
    · change (u (.inr 0) && u (.inr 1)) = (v (.inr 0) && v (.inr 1))
      rw [h (.inr 0) aAB, h (.inr 1) bYA]
    · change (u (.inl 0) && u (.inr 0)) = (v (.inl 0) && v (.inr 0))
      rw [h (.inl 0) htb, h (.inr 0) bAB]
  · decide +kernel

theorem avoid_TB_AB_ya (hTB : H G r 0 3) (hAB : H G r 2 3) (hya : D G r 1 2) : False := by
  obtain ⟨pTB,nTB,aTB,bTB⟩ := hTB
  obtain ⟨pAB,nAB,aAB,bAB⟩ := hAB
  let w : Wires G r 2 := ⟨hr,hG,![pTB, pAB],by simp [Fin.forall_fin_succ, nTB,nAB]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun _ => true, fun v => v (.inr 1) && v (.inl 1), fun v => v (.inr 0) && v (.inr 1)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTB]
    · rfl
    · change (u (.inr 1) && u (.inl 1)) = (v (.inr 1) && v (.inl 1))
      rw [h (.inr 1) aAB, h (.inl 1) hya]
    · change (u (.inr 0) && u (.inr 1)) = (v (.inr 0) && v (.inr 1))
      rw [h (.inr 0) bTB, h (.inr 1) bAB]
  · decide +kernel

theorem avoid_TB_AB_YA (hTB : H G r 0 3) (hAB : H G r 2 3) (hYA : H G r 1 2) : False := by
  obtain ⟨pTB,nTB,aTB,bTB⟩ := hTB
  obtain ⟨pAB,nAB,aAB,bAB⟩ := hAB
  obtain ⟨pYA,nYA,aYA,bYA⟩ := hYA
  let w : Wires G r 3 := ⟨hr,hG,![pTB, pAB, pYA],by simp [Fin.forall_fin_succ, nTB,nAB,nYA]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun v => v (.inr 2), fun v => v (.inr 1) && v (.inr 2), fun v => v (.inr 0) && v (.inr 1)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTB]
    · change (u (.inr 2)) = (v (.inr 2))
      rw [h (.inr 2) aYA]
    · change (u (.inr 1) && u (.inr 2)) = (v (.inr 1) && v (.inr 2))
      rw [h (.inr 1) aAB, h (.inr 2) bYA]
    · change (u (.inr 0) && u (.inr 1)) = (v (.inr 0) && v (.inr 1))
      rw [h (.inr 0) bTB, h (.inr 1) bAB]
  · decide +kernel

theorem avoid_tb_by (htb : D G r 0 3) (hby : D G r 3 1) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 3), fun _ => true, fun v => v (.inl 0)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 3)) = (v (.inl 3))
      rw [h (.inl 3) hby]
    · rfl
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) htb]
  · decide +kernel

theorem avoid_tb_ba_ay (htb : D G r 0 3) (hba : D G r 3 2) (hay : D G r 2 1) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 2), fun v => v (.inl 3), fun v => v (.inl 0)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 2)) = (v (.inl 2))
      rw [h (.inl 2) hay]
    · change (u (.inl 3)) = (v (.inl 3))
      rw [h (.inl 3) hba]
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) htb]
  · decide +kernel

theorem avoid_ty_tb (hty : D G r 0 1) (htb : D G r 0 3) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 0), fun _ => true, fun v => v (.inl 0)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) hty]
    · rfl
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) htb]
  · decide +kernel

theorem avoid_ty_bt (hty : D G r 0 1) (hbt : D G r 3 0) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun v => v (.inl 3), fun v => v (.inl 0), fun _ => true, fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inl 3)) = (v (.inl 3))
      rw [h (.inl 3) hbt]
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) hty]
    · rfl
    · rfl
  · decide +kernel

theorem avoid_ty_TB (hty : D G r 0 1) (hTB : H G r 0 3) : False := by
  obtain ⟨pTB,nTB,aTB,bTB⟩ := hTB
  let w : Wires G r 1 := ⟨hr,hG,![pTB],by simp [nTB]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun v => v (.inl 0), fun _ => true, fun v => v (.inr 0)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTB]
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) hty]
    · rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) bTB]
  · decide +kernel

theorem avoid_ty_by (hty : D G r 0 1) (hby : D G r 3 1) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 0) && v (.inl 3), fun _ => true, fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 0) && u (.inl 3)) = (v (.inl 0) && v (.inl 3))
      rw [h (.inl 0) hty, h (.inl 3) hby]
    · rfl
    · rfl
  · decide +kernel

theorem avoid_ty_YB (hty : D G r 0 1) (hYB : H G r 1 3) : False := by
  obtain ⟨pYB,nYB,aYB,bYB⟩ := hYB
  let w : Wires G r 1 := ⟨hr,hG,![pYB],by simp [nYB]⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 0) && v (.inr 0), fun _ => true, fun v => v (.inr 0)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 0) && u (.inr 0)) = (v (.inl 0) && v (.inr 0))
      rw [h (.inl 0) hty, h (.inr 0) aYB]
    · rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) bYB]
  · decide +kernel

theorem avoid_ty_ya (hty : D G r 0 1) (hya : D G r 1 2) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 0), fun v => v (.inl 1), fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) hty]
    · change (u (.inl 1)) = (v (.inl 1))
      rw [h (.inl 1) hya]
    · rfl
  · decide +kernel

theorem avoid_ty_yb_ba (hty : D G r 0 1) (hyb : D G r 1 3) (hba : D G r 3 2) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 0), fun v => v (.inl 3), fun v => v (.inl 1)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) hty]
    · change (u (.inl 3)) = (v (.inl 3))
      rw [h (.inl 3) hba]
    · change (u (.inl 1)) = (v (.inl 1))
      rw [h (.inl 1) hyb]
  · decide +kernel

theorem avoid_ty_ta_ba (hty : D G r 0 1) (hta : D G r 0 2) (hba : D G r 3 2) : False := by
  let w : Wires G r 0 := ⟨hr,hG,Fin.elim0,fun i => Fin.elim0 i⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 0), fun v => v (.inl 0) && v (.inl 3), fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) hty]
    · change (u (.inl 0) && u (.inl 3)) = (v (.inl 0) && v (.inl 3))
      rw [h (.inl 0) hta, h (.inl 3) hba]
    · rfl
  · decide +kernel

theorem avoid_ty_ta_AB (hty : D G r 0 1) (hta : D G r 0 2) (hAB : H G r 2 3) : False := by
  obtain ⟨pAB,nAB,aAB,bAB⟩ := hAB
  let w : Wires G r 1 := ⟨hr,hG,![pAB],by simp [nAB]⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 0), fun v => v (.inl 0) && v (.inr 0), fun v => v (.inr 0)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) hty]
    · change (u (.inl 0) && u (.inr 0)) = (v (.inl 0) && v (.inr 0))
      rw [h (.inl 0) hta, h (.inr 0) aAB]
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) bAB]
  · decide +kernel

theorem avoid_ty_TA_ba (hty : D G r 0 1) (hTA : H G r 0 2) (hba : D G r 3 2) : False := by
  obtain ⟨pTA,nTA,aTA,bTA⟩ := hTA
  let w : Wires G r 1 := ⟨hr,hG,![pTA],by simp [nTA]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun v => v (.inl 0), fun v => v (.inr 0) && v (.inl 3), fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTA]
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) hty]
    · change (u (.inr 0) && u (.inl 3)) = (v (.inr 0) && v (.inl 3))
      rw [h (.inr 0) bTA, h (.inl 3) hba]
    · rfl
  · decide +kernel

theorem avoid_ty_TA_AB (hty : D G r 0 1) (hTA : H G r 0 2) (hAB : H G r 2 3) : False := by
  obtain ⟨pTA,nTA,aTA,bTA⟩ := hTA
  obtain ⟨pAB,nAB,aAB,bAB⟩ := hAB
  let w : Wires G r 2 := ⟨hr,hG,![pTA, pAB],by simp [Fin.forall_fin_succ, nTA,nAB]⟩
  apply w.refute hv ![fun v => v (.inr 0), fun v => v (.inl 0), fun v => v (.inr 0) && v (.inr 1), fun v => v (.inr 1)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · change (u (.inr 0)) = (v (.inr 0))
      rw [h (.inr 0) aTA]
    · change (u (.inl 0)) = (v (.inl 0))
      rw [h (.inl 0) hty]
    · change (u (.inr 0) && u (.inr 1)) = (v (.inr 0) && v (.inr 1))
      rw [h (.inr 0) bTA, h (.inr 1) aAB]
    · change (u (.inr 1)) = (v (.inr 1))
      rw [h (.inr 1) bAB]
  · decide +kernel

theorem avoid_ty_YA_ba (hty : D G r 0 1) (hYA : H G r 1 2) (hba : D G r 3 2) : False := by
  obtain ⟨pYA,nYA,aYA,bYA⟩ := hYA
  let w : Wires G r 1 := ⟨hr,hG,![pYA],by simp [nYA]⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 0) && v (.inr 0), fun v => v (.inr 0) && v (.inl 3), fun _ => true]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 0) && u (.inr 0)) = (v (.inl 0) && v (.inr 0))
      rw [h (.inl 0) hty, h (.inr 0) aYA]
    · change (u (.inr 0) && u (.inl 3)) = (v (.inr 0) && v (.inl 3))
      rw [h (.inr 0) bYA, h (.inl 3) hba]
    · rfl
  · decide +kernel

theorem avoid_ty_YA_AB (hty : D G r 0 1) (hYA : H G r 1 2) (hAB : H G r 2 3) : False := by
  obtain ⟨pYA,nYA,aYA,bYA⟩ := hYA
  obtain ⟨pAB,nAB,aAB,bAB⟩ := hAB
  let w : Wires G r 2 := ⟨hr,hG,![pYA, pAB],by simp [Fin.forall_fin_succ, nYA,nAB]⟩
  apply w.refute hv ![fun _ => true, fun v => v (.inl 0) && v (.inr 0), fun v => v (.inr 0) && v (.inr 1), fun v => v (.inr 1)]
  · intro j u v h
    rcases four_cases j with rfl|rfl|rfl|rfl
    · rfl
    · change (u (.inl 0) && u (.inr 0)) = (v (.inl 0) && v (.inr 0))
      rw [h (.inl 0) hty, h (.inr 0) aYA]
    · change (u (.inr 0) && u (.inr 1)) = (v (.inr 0) && v (.inr 1))
      rw [h (.inr 0) bYA, h (.inr 1) aAB]
    · change (u (.inr 1)) = (v (.inr 1))
      rw [h (.inr 1) bAB]
  · decide +kernel

end

section
variable {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}

-- Lift sets of roles to their upstream regions, stopping at other roles.
def region (G : Graph (Fin n)) (r : Fin 4 → Fin n) (S : Finset (Fin 4)) (i : Fin n) :=
  ∃ j ∈ S, i = r j ∨ i ∉ obs r ∧ Link G r i (r j)

lemma region_role (hr : Function.Injective r) {S i} :
    region G r S (r i) ↔ i ∈ S := by
  constructor
  · rintro ⟨j,hj,e|⟨h,_⟩⟩
    · exact hr e ▸ hj
    · exact (h (ob r i)).elim
  · exact fun h => ⟨i,h,.inl rfl⟩

lemma region_up {S i p} (h : region G r S i) (e : p ∈ G i) :
    ∃ j ∈ S, Link G r p (r j) := by
  obtain ⟨j,hj,rfl|⟨hi,l⟩⟩ := h
  · exact ⟨j,hj,.edge e⟩
  · exact ⟨j,hj,.step e hi l⟩

lemma region_anc {S : Finset (Fin 4)} {X : Finset (Fin n)}
    (base : ∀ i ∈ X, region G r S i)
    (closed : ∀ i j, D G r i j → j ∈ S → i ∈ S) :
    ∀ i ∈ ancestors G X, region G r S i := by
  suffices ∀ k : ℕ, ∀ i ∈ (addParents G)^[k] X, region G r S i from this _
  intro k
  induction k with
  | zero => exact base
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro p hp
    rcases mem_union.mp hp with a | a
    · exact ih _ a
    simp only [mem_filter,mem_univ,true_and] at a
    obtain ⟨i,hi,e⟩ := a
    obtain ⟨j,hj,l⟩ := region_up (ih i hi) e
    by_cases b : p ∈ obs r
    · obtain ⟨t,rfl⟩ := role b
      exact ⟨t, closed t j l hj,.inl rfl⟩
    · exact ⟨j,hj,.inr ⟨b,l⟩⟩

lemma nonanc (hr : Function.Injective r) (S : Finset (Fin 4)) {i j : Fin 4}
    (hi : i ∉ S) (hj : j ∈ S) (closed : ∀ u v, D G r u v → v ∈ S → u ∈ S) :
    r i ∉ ancestors G {r j} := by
  intro h
  exact hi ((region_role hr).mp (region_anc (X := {r j})
    (by simpa using (region_role (G := G) hr).mpr hj) closed _ h))

-- An unconditioned parent of a role on this side must stay on this side.
def side (G : Graph (Fin n)) (r : Fin 4 → Fin n) (S Z : Finset (Fin 4)) :=
  ∀ i j, D G r i j → j ∈ S → i ∈ Z ∨ i ∈ S

lemma side_up {S Z i p} (s : side G r S Z) (h : region G r S i)
    (e : p ∈ G i) (a : p ∉ Z.image r) : region G r S p := by
  obtain ⟨j,hj,l⟩ := region_up h e
  by_cases b : p ∈ obs r
  · obtain ⟨t,rfl⟩ := role b
    exact ⟨t, (s t j l hj).resolve_left (fun hz => a (mem_image_of_mem r hz)), .inl rfl⟩
  · exact ⟨j,hj,.inr ⟨b,l⟩⟩

lemma H.sym {i j} : H G r i j → H G r j i := by
  rintro ⟨p,b,a,c⟩
  exact ⟨p,b,c,a⟩

lemma sepDir (hr : Function.Injective r) {a b : Fin 4} {S R Z : Finset (Fin 4)}
    (ha : a ∈ S) (hb : b ∈ R) (hz : Z ⊆ S ∪ R)
    (hd : Disjoint S R) (ls : side G r S Z) (rs : side G r R Z)
    (no : ∀ i j, H G r i j → i ∈ S → j ∈ R → False) :
    DSepDir G {r a} {r b} (Z.image r) := by
  let A := ancestors G ({r a} ∪ {r b} ∪ Z.image r)
  have bases : ∀ i ∈ ({r a} ∪ {r b} ∪ Z.image r), region G r (S ∪ R) i := by
    intro i hi
    simp only [mem_union, mem_singleton,mem_image] at hi
    rcases hi with (rfl|rfl)|⟨j,hj,rfl⟩
    · exact (region_role hr).mpr (mem_union_left _ ha)
    · exact (region_role hr).mpr (mem_union_right _ hb)
    · exact (region_role hr).mpr (hz hj)
  have closed : ∀ i j, D G r i j → j ∈ S ∪ R → i ∈ S ∪ R := by
    intro i j d h
    rcases mem_union.mp h with u|u
    · exact (ls i j d u).elim (fun h => hz h) (mem_union_left _)
    · exact (rs i j d u).elim (fun h => hz h) (mem_union_right _)
  have cover (i) (hi : i ∈ A) : region G r S i ∨ region G r R i := by
    obtain ⟨j,hj,p⟩ := region_anc bases closed i hi
    rcases mem_union.mp hj with h|h
    · exact .inl ⟨j,h,p⟩
    · exact .inr ⟨j,h,p⟩
  have dis (i) (s : region G r S i) (t : region G r R i) : False := by
    by_cases h : i ∈ obs r
    · obtain ⟨j,rfl⟩ := role h
      exact disjoint_left.mp hd ((region_role hr).mp s) ((region_role hr).mp t)
    obtain ⟨u,hu,e|⟨_,l⟩⟩ := s
    · exact h (e.symm ▸ ob r u)
    obtain ⟨v,hv,e|⟨_,k⟩⟩ := t
    · exact h (e.symm ▸ ob r v)
    exact no u v ⟨i,h,l,k⟩ hu hv
  have stay (i j) (hi : i ∉ Z.image r) (hj : j ∉ Z.image r) (h : region G r S i)
      (e : moralAdj G A i j) : region G r S j := by
    obtain ⟨_,aj,e|e|⟨c,ac,ei,ej⟩⟩ := e
    · exact side_up ls h e hj
    · exact (cover j aj).resolve_right (fun t => dis i h (side_up rs t e hi))
    · have sc := (cover c ac).resolve_right (fun t => dis i h (side_up rs t ei hi))
      exact side_up ls sc ej hj
  have allk (k : ℕ) : ∀ i ∈ (addNeighbours G A (Z.image r))^[k] ({r a} \ Z.image r),
      i ∉ Z.image r ∧ region G r S i := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨h,e⟩ := mem_sdiff.mp hi
      rw [mem_singleton] at h
      subst i
      exact ⟨e,(region_role hr).mpr ha⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h|h
      · exact ih _ h
      simp only [mem_filter,mem_univ,true_and] at h
      obtain ⟨f,i,hi,adj⟩ := h
      exact ⟨f,stay i j (ih i hi).1 f (ih i hi).2 adj⟩
  apply disjoint_left.mpr
  intro i hi hj
  have h := mem_singleton.mp (mem_sdiff.mp hj).1
  subst i
  exact dis _ (allk _ _ hi).2 ((region_role hr).mpr hb)

lemma separate (hr : Function.Injective r) (S R Z : Finset (Fin 4)) {a b : Fin 4}
    (ha : a ∈ S) (hb : b ∈ R) (hz : Z ⊆ S ∪ R)
    (hd : Disjoint S R) (ls : side G r S Z) (rs : side G r R Z)
    (no : ∀ i j, H G r i j → i ∈ S → j ∈ R → False) :
    DSep G {r a} {r b} (Z.image r) :=
  ⟨sepDir hr ha hb hz hd ls rs no,
   sepDir hr hb ha (union_comm S R ▸ hz) hd.symm rs ls
    (fun i j h hj hi => no j i h.sym hi hj)⟩

lemma Link.uncut {U : Finset (Fin n)} {i j} (e : Link (under G U) r i j) :
    i ∉ U ∧ Link G r i j := by
  induction e with
  | edge h => exact ⟨(mem_sdiff.mp h).2,.edge (mem_sdiff.mp h).1⟩
  | step h b _ ih => exact ⟨(mem_sdiff.mp h).2,.step (mem_sdiff.mp h).1 b ih.2⟩

lemma separateUnder (hr : Function.Injective r) (S R Z : Finset (Fin 4))
    (ha : 0 ∈ S) (hb : 1 ∈ R) (hz : Z ⊆ S ∪ R)
    (hd : Disjoint S R) (ls : side G r S (insert 0 Z)) (rs : side G r R (insert 0 Z))
    (no : ∀ i j, H G r i j → i ∈ S → j ∈ R → False) :
    DSep (under G {r 0}) {r 0} {r 1} (Z.image r) := by
  have lower (P) (p : side G r P (insert 0 Z)) : side (under G {r 0}) r P Z := by
    intro i j d h
    obtain ⟨a,b⟩ := Link.uncut d
    rcases p i j b h with e|e
    · rcases mem_insert.mp e with rfl|e
      · exact (a (mem_singleton_self _)).elim
      · exact .inl e
    · exact .inr e
  apply separate hr S R Z ha hb hz hd (lower _ ls) (lower _ rs)
  rintro i j ⟨p,b,h,k⟩
  exact no i j ⟨p,b,h.uncut.2,k.uncut.2⟩

end

section
lemma allFour (p : Fin 4 → Prop) : (∀ i, p i) ↔ p 0 ∧ p 1 ∧ p 2 ∧ p 3 := by
  constructor
  · exact fun h => ⟨h 0,h 1,h 2,h 3⟩
  · intro h i
    rcases four_cases i with rfl|rfl|rfl|rfl
    exact h.1
    exact h.2.1
    exact h.2.2.1
    exact h.2.2.2

variable {n : ℕ} {G : Graph (Fin n)} {r : Fin 4 → Fin n}
variable (hG : Acyclic G) (hr : Function.Injective r)
  (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
include hG hr hv

theorem noPath (e : ¬ D G r 0 1) : r 0 ∉ ancestors G {r 1} := by
  by_cases ta : D G r 0 2
  · have ay := avoid_ta_ay hG hr hv ta
    by_cases tb : D G r 0 3
    · have by' := avoid_tb_by hG hr hv tb
      apply nonanc hr {1} (by decide) (by decide)
      simp [allFour]; grind
    by_cases ab : D G r 2 3
    · have by' := avoid_ta_ab_by hG hr hv ta ab
      apply nonanc hr {1} (by decide) (by decide)
      simp [allFour]; grind
    apply nonanc hr {1,3} (by decide) (by decide)
    simp [allFour]; grind
  by_cases tb : D G r 0 3
  · have by' := avoid_tb_by hG hr hv tb
    by_cases ba : D G r 3 2
    · have ay := avoid_tb_ba_ay hG hr hv tb ba
      apply nonanc hr {1} (by decide) (by decide)
      simp [allFour]; grind
    apply nonanc hr {1,2} (by decide) (by decide)
    simp [allFour]; grind
  apply nonanc hr {1,2,3} (by decide) (by decide)
  simp [allFour]; grind

-- Without a direct transmission, place conditioned roles according
-- to which side can send into them, keeping shared sources together.
theorem sepTY (e : ¬ D G r 0 1) : DSep G {r 0} {r 1} {r 2,r 3} := by
  have yt := avoid_yt hG hr hv
  have ty := avoid_TY hG hr hv
  have atA : (D G r 0 2 ∨ H G r 0 2) → (D G r 1 2 ∨ H G r 1 2) → False :=
    fun a b => a.elim
      (fun t => b.elim (avoid_ta_ya hG hr hv t) (avoid_ta_YA hG hr hv t))
      (fun t => b.elim (avoid_TA_ya hG hr hv t) (avoid_TA_YA hG hr hv t))
  have atB : (D G r 0 3 ∨ H G r 0 3) → (D G r 1 3 ∨ H G r 1 3) → False :=
    fun a b => a.elim
      (fun t => b.elim (avoid_tb_yb hG hr hv t) (avoid_tb_YB hG hr hv t))
      (fun t => b.elim (avoid_TB_yb hG hr hv t) (avoid_TB_YB hG hr hv t))
  have ab : (D G r 0 2 ∨ H G r 0 2) → H G r 2 3 → (D G r 1 3 ∨ H G r 1 3) → False :=
    fun a h b => a.elim
      (fun t => b.elim (avoid_ta_AB_yb hG hr hv t h) (avoid_ta_AB_YB hG hr hv t h))
      (fun t => b.elim (avoid_TA_AB_yb hG hr hv t h) (avoid_TA_AB_YB hG hr hv t h))
  have ba : (D G r 0 3 ∨ H G r 0 3) → H G r 2 3 → (D G r 1 2 ∨ H G r 1 2) → False :=
    fun a h b => a.elim
      (fun t => b.elim (avoid_tb_AB_ya hG hr hv t h) (avoid_tb_AB_YA hG hr hv t h))
      (fun t => b.elim (avoid_TB_AB_ya hG hr hv t h) (avoid_TB_AB_YA hG hr hv t h))
  suffices DSep G {r 0} {r 1} (({2,3} : Finset _).image r) by simpa using this
  by_cases a : D G r 0 2 ∨ H G r 0 2
  · by_cases b : D G r 0 3 ∨ H G r 0 3 ∨ H G r 2 3
    · apply separate hr {0,2,3} {1} {2,3} (by decide) (by decide) (by decide) (by decide)
      all_goals simp [side,allFour]; grind [H.sym]
    apply separate hr {0,2} {1,3} {2,3} (by decide) (by decide) (by decide) (by decide)
    all_goals simp [side,allFour]; grind [H.sym]
  by_cases b : D G r 0 3 ∨ H G r 0 3
  · by_cases h : H G r 2 3
    · apply separate hr {0,2,3} {1} {2,3} (by decide) (by decide) (by decide) (by decide)
      all_goals simp [side,allFour]; grind [H.sym]
    apply separate hr {0,3} {1,2} {2,3} (by decide) (by decide) (by decide) (by decide)
    all_goals simp [side,allFour]; grind [H.sym]
  apply separate hr {0} {1,2,3} {2,3} (by decide) (by decide) (by decide) (by decide)
  all_goals simp [side,allFour]; grind [H.sym]

theorem sepTB (e : D G r 0 1) : DSep G {r 0} {r 3} {r 2,r 1} := by
  have tb := avoid_ty_tb hG hr hv e
  have bt := avoid_ty_bt hG hr hv e
  have htb := avoid_ty_TB hG hr hv e
  have by' := avoid_ty_by hG hr hv e
  have hyb := avoid_ty_YB hG hr hv e
  have f := avoid_ty_ta_ba hG hr hv e
  have g := avoid_ty_ta_AB hG hr hv e
  have h := avoid_ty_TA_ba hG hr hv e
  have k := avoid_ty_TA_AB hG hr hv e
  have l := avoid_ty_YA_ba hG hr hv e
  have u := avoid_ty_YA_AB hG hr hv e
  suffices DSep G {r 0} {r 3} (({2,1} : Finset _).image r) by simpa using this
  by_cases a : D G r 3 2 ∨ H G r 2 3
  · apply separate hr {0,1} {3,2} {2,1} (by decide) (by decide) (by decide) (by decide)
    all_goals simp [side,allFour]; grind
  apply separate hr {0,1,2} {3} {2,1} (by decide) (by decide) (by decide) (by decide)
  all_goals simp [side,allFour]; grind

theorem adjust (e : D G r 0 1) (ta : ¬D G r 0 2) :
    r 0 ∉ ancestors G {r 2} ∧ DSep (under G {r 0}) {r 0} {r 1} {r 2} := by
  have tb := avoid_ty_tb hG hr hv e
  have bt := avoid_ty_bt hG hr hv e
  have htb := avoid_ty_TB hG hr hv e
  have by' := avoid_ty_by hG hr hv e
  have yt := avoid_yt hG hr hv
  have ty := avoid_TY hG hr hv
  have ya := avoid_ty_ya hG hr hv e
  have yba := avoid_ty_yb_ba hG hr hv e
  have tab := avoid_ty_TA_ba hG hr hv e
  have tay := avoid_TA_YA hG hr hv
  constructor
  · by_cases ba : D G r 3 2
    · apply nonanc hr {2,3} (by decide) (by decide)
      simp [allFour]; grind
    apply nonanc hr {2} (by decide) (by decide)
    simp [allFour]; grind
  suffices DSep (under G {r 0}) {r 0} {r 1} (({2} : Finset _).image r) by simpa using this
  by_cases ba : D G r 3 2
  · apply separateUnder hr {0} {1,2,3} {2} (by decide) (by decide) (by decide) (by decide)
    all_goals simp [side,allFour]
    all_goals grind
  by_cases a : H G r 1 2
  · apply separateUnder hr {0} {1,2} {2} (by decide) (by decide) (by decide) (by decide)
    all_goals simp [side,allFour]; grind
  apply separateUnder hr {0,2} {1} {2} (by decide) (by decide) (by decide) (by decide)
  all_goals simp [side,allFour]; grind [H.sym]

theorem ignoreA (e : D G r 0 1) (ta : D G r 0 2) :
    DSep (under G {r 0}) {r 0} {r 1} ∅ ∧ DSep G {r 1} {r 2} {r 0} := by
  have bt := avoid_ty_bt hG hr hv e
  have by' := avoid_ty_by hG hr hv e
  have yt := avoid_yt hG hr hv
  have ty := avoid_TY hG hr hv
  have ya := avoid_ty_ya hG hr hv e
  have ay := avoid_ta_ay hG hr hv ta
  have hya := avoid_ta_YA hG hr hv ta
  have ba := avoid_ty_ta_ba hG hr hv e ta
  constructor
  · suffices DSep (under G {r 0}) {r 0} {r 1} ((∅ : Finset _).image r) by simpa using this
    apply separateUnder hr {0,2} {1} ∅ (by decide) (by decide) (by decide) (by decide)
    all_goals simp [side,allFour]; grind [H.sym]
  suffices DSep G {r 1} {r 2} (({0} : Finset _).image r) by simpa using this
  apply separate hr {1} {0,2} {0} (by decide) (by decide) (by decide) (by decide)
  all_goals simp [side,allFour]; grind [H.sym]
end

theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  simp only [C,Crit.Holds,Mut.graph,roleSet_cons,roleSet_nil,bar_empty,under_empty,
    insert_empty_eq]
  by_cases e : D G r 0 1
  · right
    refine ⟨sepTB hG hr hv e, ?_⟩
    by_cases ta : D G r 0 2
    · exact .inr (ignoreA hG hr hv e ta)
    · exact .inl (adjust hG hr hv e ta)
  · exact .inl ⟨noPath hG hr hv e,sepTY hG hr hv e⟩


end IdTheory.Discovered.Shape60

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape60.F IdTheory.Discovered.Shape60.C :=
  IdTheory.Discovered.Shape60.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape60.F IdTheory.Discovered.Shape60.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape60.necessary

#print axioms IdTheory.Discovered.Shape60.necessary
