import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape18

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t | b) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 {3}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {B} in G) ∨ ({A} ⊥ {Y} | {B, T} in G))) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ({A} ⊥ {B} | {T} in G)) ∨ (¬(T ∈ An(Y) in G[under A]) ∧ ¬(T ∈ An(B) in G) ∧ ¬(A ∈ An(B) in G) ∧ ({T} ⊥ {A} | {B} in G[under T]) ∧ ({A} ⊥ {Y} | {T, B} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] [3]) (.dsep ⟨[], []⟩ [2] [1] [3, 0]))) (.or (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.dsep ⟨[], []⟩ [2] [3] [0])))) (.and (.not (.anc ⟨[], [2]⟩ 0 1)) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], [0]⟩ [0] [2] [3]) (.dsep ⟨[], [2]⟩ [2] [1] [0, 3])))))))

/- The argument uses two relations on the four roles. D p q is a directed
wire from p to q. B p q means that a hidden node has wires to both.
For separation we give a set K of roles covering the ancestors and
a side L for the corresponding nodes of the moral graph. The color of
a hidden ancestor is inherited from any role it leads to. The condition
on B makes this independent of the choice of role. -/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

noncomputable section
abbrev R := Fin 4
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def Hidden (r : R → Fin n) (i : Fin n) := ∀ p, r p ≠ i

/-- A nonempty directed path whose internal nodes are hidden. -/
inductive Wire (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) : Fin n → Prop
  | edge {j} : i ∈ G j → Wire G r i j
  | more {k j} : Wire G r i k → Hidden r k → k ∈ G j → Wire G r i j

theorem firstWire {i j k : Fin n} (h : i ∈ G j) (v : Hidden r j)
    (w : Wire G r j k) : Wire G r i k := by
  induction w with
  | edge e => exact .more (.edge h) v e
  | more _ a b ih => exact .more ih a b

def D (G : Graph (Fin n)) (r : R → Fin n) (p q : R) := Wire G r (r p) (r q)
def B (G : Graph (Fin n)) (r : R → Fin n) (p q : R) :=
  ∃ i, Hidden r i ∧ Wire G r i (r p) ∧ Wire G r i (r q)

theorem four {P : R → Prop} : (∀ p, P p) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h => ⟨h _, h _, h _, h _⟩, by
    rintro ⟨a,b,c,d⟩ p
    have h : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 := (by decide : ∀ p : R, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) p
    rcases h with rfl|rfl|rfl|rfl <;> assumption⟩

theorem ancInd {H : Graph (Fin n)} {S : Finset (Fin n)} {P : Fin n → Prop}
    (base : ∀ i ∈ S, P i) (step : ∀ i, P i → ∀ j ∈ H i, P j) :
    ∀ i ∈ ancestors H S, P i := by
  unfold ancestors
  generalize Fintype.card (Fin n) = m
  induction m with
  | zero => exact base
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    rcases mem_union.mp hi with h | h
    · exact ih i h
    simp only [mem_filter] at h
    obtain ⟨j,hj,h⟩ := h.2
    exact step j (ih j hj) i h

def Leads (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) (p : R) :=
  r p = i ∨ Hidden r i ∧ Wire G r i (r p)

theorem leads_role (hr : Function.Injective r) {p q} (h : Leads G r (r p) q) : q = p :=
  h.elim (fun e => hr e) fun h => (h.1 p rfl).elim

theorem liveAnc (G : Graph (Fin n)) (r : R → Fin n) (U S : Finset (Fin n)) (K : R → Prop)
    (base : ∀ i ∈ S, ∃ p, K p ∧ r p = i)
    (closed : ∀ p q, D G r p q → r p ∉ U → K q → K p) :
    ∀ i ∈ ancestors (under G U) S, ∃ p, K p ∧ Leads G r i p := by
  apply ancInd
  · intro i hi
    obtain ⟨p,hp,e⟩ := base i hi
    exact ⟨p,hp,.inl e⟩
  rintro i ⟨q,hq,w⟩ j hj
  obtain ⟨e,f⟩ := mem_sdiff.mp hj
  have l : Wire G r j (r q) := by
    rcases w with h | ⟨a,b⟩
    · rw [h]; exact .edge e
    · exact firstWire e a b
  by_cases h : Hidden r j
  · exact ⟨q,hq,.inr ⟨h,l⟩⟩
  unfold Hidden at h
  push Not at h
  obtain ⟨p,rfl⟩ := h
  exact ⟨p,closed p q l f hq,.inl rfl⟩

theorem noAnc (hr : Function.Injective r) (U : Finset (Fin n)) (x y : R)
    (K : R → Prop) (kx : ¬ K x) (ky : K y)
    (closed : ∀ p q, D G r p q → r p ∉ U → K q → K p) :
    r x ∉ ancestors (under G U) {r y} := by
  intro h
  obtain ⟨q,hq,l⟩ := liveAnc G r U {r y} K
    (fun i hi => ⟨y,ky,(mem_singleton.mp hi).symm⟩) closed _ h
  exact kx (leads_role hr l ▸ hq)

theorem colorSep {H : Graph (Fin n)} (x y : Fin n) (Z : Finset (Fin n))
    (P : Fin n → Prop) (hx : P x) (hy : ¬ P y)
    (edge : ∀ i ∈ ancestors H ({x} ∪ {y} ∪ Z), ∀ j ∈ H i, j ∉ Z → (P i ↔ P j)) :
    DSepDir H {x} {y} Z := by
  let A := ancestors H ({x} ∪ {y} ∪ Z)
  have inv (m : ℕ) : ∀ i ∈ (addNeighbours H A Z)^[m] ({x} \ Z), P i ∧ i ∉ Z := by
    induction m with
    | zero => simpa using fun (h : x ∉ Z) => And.intro hx h
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      rcases mem_union.mp hj with h | h
      · exact ih _ h
      simp only [mem_filter] at h
      obtain ⟨nz,i,hi,ia,ja,e⟩ := h.2
      obtain ⟨pi,ni⟩ := ih i hi
      refine ⟨?_,nz⟩
      rcases e with e|e|⟨c,ca,ic,jc⟩
      · exact (edge i ia j e nz).mp pi
      · exact (edge j ja i e ni).mpr pi
      · exact (edge c ca j jc nz).mp ((edge c ca i ic ni).mpr pi)
  apply disjoint_left.mpr
  intro i hi hi'
  have e := mem_singleton.mp (mem_sdiff.mp hi').1
  subst i
  exact hy (inv _ _ hi).1

theorem separated (hr : Function.Injective r) (U : Finset (Fin n)) (x y : R)
    (Z : Finset (Fin n)) (K L : R → Prop)
    (kx : K x) (ky : K y) (kz : ∀ i ∈ Z, ∃ p, K p ∧ r p = i)
    (lx : L x) (ly : ¬ L y)
    (closed : ∀ p q, D G r p q → r p ∉ U → K q → K p)
    (dir : ∀ p q, D G r p q → r p ∉ U → r p ∉ Z → K q → (L p ↔ L q))
    (bi : ∀ p q, B G r p q → K p → K q → (L p ↔ L q)) :
    DSep (under G U) {r x} {r y} Z := by
  let P := fun i => ∃ p, K p ∧ Leads G r i p ∧ L p
  have px : P (r x) := ⟨x,kx,.inl rfl,lx⟩
  have py : ¬ P (r y) := by
    rintro ⟨q,_,w,l⟩
    exact ly (leads_role hr w ▸ l)
  have eqv (i p) (hp : K p) (w : Leads G r i p) : P i ↔ L p := by
    refine ⟨?_,fun l => ⟨p,hp,w,l⟩⟩
    rintro ⟨q,hq,u,l⟩
    rcases w with e|⟨h,w⟩
    · subst i; exact leads_role hr u ▸ l
    rcases u with e|⟨_,u⟩
    · exact (h _ e).elim
    exact (bi q p ⟨i,h,u,w⟩ hq hp).mp l
  have edge : ∀ i ∈ ancestors (under G U) ({r x} ∪ {r y} ∪ Z),
      ∀ j ∈ under G U i, j ∉ Z → (P i ↔ P j) := by
    intro i hi j hj nz
    obtain ⟨q,hq,w⟩ := liveAnc G r U _ K (by
      intro t ht
      rcases mem_union.mp ht with h|h
      · rcases mem_union.mp h with h|h
        · exact ⟨x,kx,(mem_singleton.mp h).symm⟩
        · exact ⟨y,ky,(mem_singleton.mp h).symm⟩
      · exact kz t h) closed i hi
    rw [eqv i q hq w]
    obtain ⟨e,f⟩ := mem_sdiff.mp hj
    have l : Wire G r j (r q) := by
      rcases w with h | ⟨a,b⟩
      · rw [h]; exact .edge e
      · exact firstWire e a b
    by_cases h : Hidden r j
    · exact (eqv j q hq (.inr ⟨h,l⟩)).symm
    unfold Hidden at h
    push Not at h
    obtain ⟨p,rfl⟩ := h
    exact ((eqv _ p (closed p q l f hq) (.inl rfl)).trans (dir p q l f nz hq)).symm
  refine ⟨colorSep _ _ _ P px py edge, colorSep _ _ _ (fun j => ¬ P j) py (not_not.mpr px) ?_⟩
  rw [union_comm ({r y} : Finset (Fin n))]
  exact fun i hi j hj h => not_congr (edge i hi j hj h)

theorem bswap {p q} (h : B G r p q) : B G r q p := by
  obtain ⟨i,v,a,b⟩ := h
  exact ⟨i,v,b,a⟩

/- Reduction to the four-way table. In score, the marginal of (T,B)
is the product of the two factors P(B) and P(T|B). The truncated table
omits the treatment factor and is read only at T = true. -/

abbrev Zed := R → Bool
def quad (t y a b : Bool) : Zed := ![t,y,a,b]
theorem quad_eta (z : Zed) : quad (z 0) (z 1) (z 2) (z 3) = z := by
  apply funext; rw [four]; exact ⟨rfl,rfl,rfl,rfl⟩
abbrev Table := Bool → Bool → Bool → Bool → ℝ
def m3 (P : Table) (t a b : Bool) := ∑ y, P t y a b
def m2 (P : Table) (t b : Bool) := ∑ a, m3 P t a b
def score (P : Table) := ∑ b, ∑ a, m3 P true a b / m2 P true b *
    (∑ t, m2 P t b * (P t true a b / m3 P t a b))
def answer (Q : Table) := ∑ b, ∑ a, Q true true a b

section
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
abbrev Lab (r : R → Fin n) (V : Fin n → Type) := ∀ p, V (r p) ≃ Bool
abbrev State (V : Fin n → Type) := ∀ i, V i
abbrev CPT (V : Fin n → Type) := ∀ i, State V → V i → ℝ

def readV (e : Lab r V) (x : State V) : Zed := fun p => e p (x (r p))
def cube (e : Lab r V) (f : State V → ℝ) : Table :=
  fun t y a b => ∑ x ∈ univ.filter (fun x => readV e x = quad t y a b), f x
def mass (r : R → Fin n) (c : CPT V) (d : Bool) (x : State V) :=
  ∏ i ∈ (if d then univ.erase (r 0) else univ), c i x (x i)

theorem full (e : Lab r V) (f : State V → ℝ) (x : State V) :
    marg f {r 1,r 2,r 0,r 3} x =
      cube e f (readV e x 0) (readV e x 1) (readV e x 2) (readV e x 3) := by
  unfold marg cube
  rw [quad_eta]
  congr 1
  ext w
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, forall_eq_or_imp, funext_iff, four, readV,
    Equiv.apply_eq_iff_eq]
  grind

omit [∀ i, DecidableEq (V i)] in
theorem convSum (e : Lab r V) (p : R) (f : V (r p) → ℝ) :
    ∑ v, f v = ∑ b, f ((e p).symm b) := ((e p).symm.sum_comp f).symm

theorem threeMarg (hr : Function.Injective r) (e : Lab r V) (f : State V → ℝ) (x : State V) :
    marg f {r 2,r 0,r 3} x = m3 (cube e f) (readV e x 0) (readV e x 2) (readV e x 3) := by
  rw [← sum_marg_insert f (w := r 1) (by simp [hr.eq_iff]), convSum e 1]
  simp [m3, full e, readV, Function.update_of_ne, hr.eq_iff]

theorem twoMarg (hr : Function.Injective r) (e : Lab r V) (f : State V → ℝ) (x : State V) :
    marg f {r 0,r 3} x = m2 (cube e f) (readV e x 0) (readV e x 3) := by
  rw [← sum_marg_insert f (w := r 2) (by simp [hr.eq_iff]), convSum e 2]
  simp [m2, threeMarg hr e, readV, Function.update_of_ne, hr.eq_iff]

theorem resultMass (M : Model G V) (x : State V) :
    M.effect (r 0) (r 1) x = marg (mass r M.cpt true) {r 0,r 1} x := by
  simp only [Model.effect, marg, sum_filter, Model.doJoint, mem_insert, mem_singleton,
    forall_eq_or_imp, mass, ite_true]
  have he : (univ \ {r 0}) = univ.erase (r 0) := by ext; simp
  rw [he]
  apply sum_congr rfl
  intro w _
  split_ifs <;> simp_all

theorem resultEq (hr : Function.Injective r) (e : Lab r V) (M : Model G V) (x : State V)
    (ht : readV e x 0 = true) (hy : readV e x 1 = true) :
    M.effect (r 0) (r 1) x = answer (cube e (mass r M.cpt true)) := by
  have h (w : State V) : marg (mass r M.cpt true) {r 2,r 3,r 0,r 1} w =
      cube e (mass r M.cpt true) (readV e w 0) (readV e w 1) (readV e w 2) (readV e w 3) := by
    rw [← full, show ({r 2,r 3,r 0,r 1} : Finset _) = {r 1,r 2,r 0,r 3} by
      ext; simp; grind]
  rw [resultMass, ← sum_marg_insert _ (w := r 3) (by simp [hr.eq_iff]), convSum e 3]
  unfold answer
  apply sum_congr rfl
  intro b _
  rw [← sum_marg_insert _ (w := r 2) (by simp [hr.eq_iff]), convSum e 2]
  unfold readV at ht hy
  simp [h, readV, Function.update_of_ne, hr.eq_iff, ht, hy]

theorem evalEq (hg : Acyclic G) (hr : Function.Injective r) (e : Lab r V)
    (M : Model G V) (x : State V) (ht : readV e x 0 = true) (hy : readV e x 1 = true) :
    (F.map r).eval M.joint x = score (cube e M.joint) := by
  have h0 (w : State V) : marg M.joint ∅ w = 1 := by
    rw [marg_empty, ← M.doJoint_empty w, M.sum_doJoint hg]
  have h1 (w : State V) : marg M.joint {r 3} w ≠ 0 := by
    rw [← M.doJoint_empty w]
    exact (M.marg_doJoint_pos _ _ _).ne'
  have hset : ({r 0,r 2,r 3} : Finset _) = {r 2,r 0,r 3} := insert_comm _ _ _
  simp only [F, Formula.map, image_insert, image_singleton, image_empty, Formula.eval_sum,
    Formula.eval_mul, Formula.eval_prob, ← off.eq_def, cond, ← insert_eq, h0, div_one, hset]
  rw [sum_off_insert (by simp [hr.eq_iff]), show ({r 3} : Finset _) = insert (r 3) ∅ from rfl, sum_off_insert (S := ∅) (by simp), off_empty, sum_singleton,
    convSum e 3]
  unfold score
  apply sum_congr rfl
  intro b _
  rw [convSum e 2]
  apply sum_congr rfl
  intro a _
  rw [show ({r 0} : Finset _) = insert (r 0) ∅ from rfl, sum_off_insert (S := ∅) (by simp), off_empty,
    sum_singleton, convSum e 0, mul_sum]
  unfold readV at ht hy
  have hc (w : State V) (v : V (r 0)) : marg M.joint {r 3} (Function.update w (r 0) v) = marg M.joint {r 3} w :=
    marg_congr _ _ (by simp [hr.eq_iff])
  simp [full e, threeMarg hr e, twoMarg hr e, readV, Function.update_of_ne, hr.eq_iff, ht, hy,
    ← mul_assoc, hc, mul_div_cancel₀ _ (h1 _)]
end
/- One-sided limits for the positive perturbation of the tables. -/
def Lim (f : ℝ → ℝ) (a : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 < s → s < δ → |f s - a| < ε

namespace Lim
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const (a : ℝ) : Lim (fun _ => a) a := by
  intro ε h
  exact ⟨1,one_pos,fun _ _ _ => by simpa⟩

theorem add (hf : Lim f a) (hg : Lim g b) : Lim (fun s => f s + g s) (a + b) := by
  intro ε he
  obtain ⟨δ,hd,h⟩ := hf _ (half_pos he)
  obtain ⟨γ,hc,k⟩ := hg _ (half_pos he)
  refine ⟨min δ γ, lt_min hd hc, ?_⟩
  intro s hs hsg
  obtain ⟨u,v⟩ := lt_min_iff.mp hsg
  rw [show f s + g s - (a+b) = (f s-a)+(g s-b) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith [h s hs u, k s hs v])

theorem mul (hf : Lim f a) (hg : Lim g b) : Lim (fun s => f s * g s) (a * b) := by
  intro ε he
  have ha : 0 < |a| + 1 := by linarith [abs_nonneg a]
  have hb : 0 < |b| + 1 := by linarith [abs_nonneg b]
  obtain ⟨δ,hd,h⟩ := hf _ (div_pos (half_pos he) hb)
  obtain ⟨γ,hc,k⟩ := hg _ (lt_min one_pos (div_pos (half_pos he) ha))
  refine ⟨min δ γ, lt_min hd hc, ?_⟩
  intro s hs hsg
  obtain ⟨u,v⟩ := lt_min_iff.mp hsg
  obtain ⟨v₁,v₂⟩ := lt_min_iff.mp (k s hs v)
  have hgb : |g s| ≤ |b| + 1 := by linarith [abs_sub_abs_le_abs_sub (g s) b]
  have h₁ := (mul_le_mul_of_nonneg_left hgb (abs_nonneg (f s - a))).trans_lt
    ((lt_div_iff₀ hb).mp (h s hs u))
  have h₂ := (mul_le_mul_of_nonneg_left (show |a| ≤ |a| + 1 by linarith)
    (abs_nonneg (g s - b))).trans_lt ((lt_div_iff₀ ha).mp v₂)
  rw [show f s * g s - a*b = (f s-a)*g s + (g s-b)*a by ring]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul,abs_mul]
  linarith

theorem inv (hf : Lim f a) (ha : a ≠ 0) : Lim (fun s => (f s)⁻¹) a⁻¹ := by
  intro ε he
  have h0 := abs_pos.mpr ha
  have h1 := half_pos h0
  obtain ⟨δ,hd,h⟩ := hf _ (lt_min h1 (mul_pos he (mul_pos h1 h0)))
  refine ⟨δ,hd,?_⟩
  intro s hs hsd
  obtain ⟨u,v⟩ := lt_min_iff.mp (h s hs hsd)
  have hl : |a| / 2 < |f s| := by
    rw [abs_sub_comm] at u
    linarith [abs_sub_abs_le_abs_sub a (f s)]
  have hn := h1.trans hl
  rw [inv_sub_inv (abs_pos.mp hn) ha, abs_div, abs_mul, abs_sub_comm,
    div_lt_iff₀ (mul_pos hn h0)]
  exact v.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hl h0) he)

theorem div (hf : Lim f a) (hg : Lim g b) (hb : b ≠ 0) :
    Lim (fun s => f s / g s) (a / b) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv hb)

theorem unique (hf : Lim f a) (hg : Lim g b) (eq : ∀ s, s ∈ Set.Ioo (0:ℝ) 1 → f s = g s) :
    a = b := by
  by_contra ne
  have he := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨δ,hd,h⟩ := hf _ he
  obtain ⟨γ,hc,k⟩ := hg _ he
  let s := min 1 (min δ γ) / 2
  have hp := lt_min (show (0:ℝ) < 1 from one_pos) (lt_min hd hc)
  have hs : 0 < s := half_pos hp
  obtain ⟨v,hh⟩ := lt_min_iff.mp (show s < min 1 (min δ γ) by unfold s; linarith)
  obtain ⟨vd,vc⟩ := lt_min_iff.mp hh
  have h₁ := h s hs vd
  rw [eq s ⟨hs,v⟩,abs_sub_comm] at h₁
  linarith [k s hs vc, abs_sub_le a (g s) b]

variable {α : Type} {F : α → ℝ → ℝ} {A : α → ℝ}
theorem sum (S : Finset α) (h : ∀ i ∈ S, Lim (F i) (A i)) :
    Lim (fun s => ∑ i ∈ S, F i s) (∑ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem prod (S : Finset α) (h : ∀ i ∈ S, Lim (F i) (A i)) :
    Lim (fun s => ∏ i ∈ S, F i s) (∏ i ∈ S, A i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i S hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

end Lim

/- Perturb the kernels toward uniform tables. Validity extends to the
limiting model whenever its four-role marginal is strictly positive. -/

structure Good (G : Graph (Fin n)) {V : Fin n → Type} [∀ i, Fintype (V i)] (c : CPT V) : Prop where
  loc : ∀ i x x', (∀ j ∈ G i, x j = x' j) → c i x = c i x'
  nn : ∀ i x v, 0 ≤ c i x v
  norm : ∀ i x, ∑ v, c i x v = 1

section
variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
variable [∀ i, Nonempty (V i)]
def smooth (c : CPT V) (s : ℝ) : CPT V :=
  fun i x v => (1-s) * c i x v + s / (Fintype.card (V i) : ℝ)
def blend {c : CPT V} (hc : Good G c) {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) : Model G V where
  cpt := smooth c s
  local_ := by
    intro i x y h
    funext v
    simp [smooth,hc.loc i x y h]
  pos := by
    intro i x v
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2.le) (hc.nn i x v))
      (div_pos hs.1 (by exact_mod_cast Fintype.card_pos))
  norm := by
    intro i x
    have h : (Fintype.card (V i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [smooth, sum_add_distrib, ← mul_sum, hc.norm, mul_div_cancel₀ _ h]

def obs (e : Lab r V) (c : CPT V) (d : Bool) := cube e (mass r c d)

omit [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)] in
theorem obsLim (e : Lab r V) (c : CPT V) (d t y a b : Bool) :
    Lim (fun s => obs e (smooth c s) d t y a b) (obs e c d t y a b) := by
  apply Lim.sum
  intro w _
  apply Lim.prod
  intro i _
  have h : Lim (fun s => s) 0 := by
    intro ε he
    exact ⟨ε,he,fun s hs hs' => by simpa [abs_of_pos hs]⟩
  have h' : Lim (fun s => 1-s) 1 := by
    simpa [sub_eq_add_neg] using (Lim.const 1).add (h.mul (Lim.const (-1)))
  simpa [smooth,div_eq_mul_inv] using (h'.mul (Lim.const (c i w (w i)))).add
    (h.mul (Lim.const (Fintype.card (V i) : ℝ)⁻¹))

theorem extendValid (hg : Acyclic G) (hr : Function.Injective r) (e : Lab r V)
    {c : CPT V} (hc : Good G c) (hp : ∀ t y a b, 0 < obs e c false t y a b)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1))
    (x : State V) (ht : readV e x 0 = true) (hy : readV e x 1 = true) :
    score (obs e c false) = answer (obs e c true) := by
  have h3 t a b : 0 < m3 (obs e c false) t a b := sum_pos (fun y _ => hp _ y _ _) univ_nonempty
  have h2 t b : 0 < m2 (obs e c false) t b := sum_pos (fun a _ => h3 _ a _) univ_nonempty
  have l3 t a b : Lim (fun s => m3 (obs e (smooth c s) false) t a b) (m3 (obs e c false) t a b) := Lim.sum _ fun _ _ => obsLim _ _ _ _ _ _ _
  have l2 t b : Lim (fun s => m2 (obs e (smooth c s) false) t b) (m2 (obs e c false) t b) := Lim.sum _ fun _ _ => l3 _ _ _
  have ls : Lim (fun s => score (obs e (smooth c s) false)) (score (obs e c false)) := by
    apply Lim.sum
    intro b _
    apply Lim.sum
    intro a _
    apply Lim.mul ((l3 true a b).div (l2 true b) (h2 _ _).ne')
    apply Lim.sum
    intro t _
    exact (l2 t b).mul ((obsLim e c false t true a b).div (l3 t a b) (h3 _ _ _).ne')
  have la : Lim (fun s => answer (obs e (smooth c s) true)) (answer (obs e c true)) := by
    apply Lim.sum
    intro b _
    apply Lim.sum
    exact fun a _ => obsLim e c true true true a b
  apply ls.unique la
  intro s hs
  have h := hv (blend hc hs) x
  rw [evalEq hg hr e _ _ ht hy, resultEq hr e _ _ ht hy] at h
  exact h
end

/- A plan specifies directed inputs and up to three independent fair bits.
Each bit is sampled at one source node. prodMean allows several bits
to have the same source. -/

abbrev K3 := Fin 3
abbrev Noise := K3 → Bool
def tri (i j k : Bool) : Noise := ![i,j,k]

/-- Input lists for the four binary kernels. -/
structure Plan where
  dir : R → R → Bool
  lat : K3 → R → Bool

structure Fits (G : Graph (Fin n)) (r : R → Fin n) (P : Plan) (s : K3 → Fin n) : Prop where
  dir : ∀ p q, P.dir p q = true → D G r p q
  lat : ∀ k q, P.lat k q = true → Hidden r (s k) ∧ Wire G r (s k) (r q)

def bit (on x : Bool) : ℕ := if on && x then 1 else 0
def count (P : Plan) (p : R) (z : Zed) (u : Noise) : ℕ :=
  1 + bit (P.dir 0 p) (z 0) + bit (P.dir 1 p) (z 1) + bit (P.dir 2 p) (z 2) +
  bit (P.dir 3 p) (z 3) + bit (P.lat 0 p) (u 0) + bit (P.lat 1 p) (u 1) + bit (P.lat 2 p) (u 2)

def ticks (P : Plan) (p : R) (z : Zed) (u : Noise) (v : Bool) : ℕ :=
  if v then count P p z u else 9 - count P p z u
def kern (P : Plan) (p : R) (z : Zed) (u : Noise) (v : Bool) : ℝ :=
  (ticks P p z u v : ℝ) / 9

theorem bounds (P : Plan) (p : R) (z : Zed) (u : Noise) :
    0 < count P p z u ∧ count P p z u < 9 := by
  have hb (x y) : bit x y ≤ 1 := by unfold bit; split <;> decide
  have := hb (P.dir 0 p) (z 0)
  have := hb (P.dir 1 p) (z 1)
  have := hb (P.dir 2 p) (z 2)
  have := hb (P.dir 3 p) (z 3)
  have := hb (P.lat 0 p) (u 0)
  have := hb (P.lat 1 p) (u 1)
  have := hb (P.lat 2 p) (u 2)
  unfold count; omega
theorem kpos (P : Plan) (p : R) (z : Zed) (u : Noise) (v : Bool) : 0 < kern P p z u v := by
  have h := bounds P p z u
  apply div_pos _ (by norm_num)
  exact_mod_cast (show 0 < ticks P p z u v by unfold ticks; split <;> omega)
theorem knorm (P : Plan) (p : R) (z : Zed) (u : Noise) : ∑ v, kern P p z u v = 1 := by
  simp [kern,ticks, Nat.cast_sub (bounds P p z u).2.le]; ring

theorem kcongr {P : Plan} {p : R} {z z' : Zed} {u u' : Noise}
    (hd : ∀ q, P.dir q p = true → z q = z' q)
    (hl : ∀ k, P.lat k p = true → u k = u' k) :
    kern P p z u = kern P p z' u' := by
  have aux {x y b : Bool} (h : b = true → x = y) : bit b x = bit b y := by
    cases b <;> simp_all [bit]
  funext v
  simp only [kern,ticks,count, aux (hd 0), aux (hd 1), aux (hd 2), aux (hd 3),
    aux (hl 0), aux (hl 1), aux (hl 2)]

def avg (f : Noise → ℝ) :=
  ∑ a : Bool, (∑ b : Bool, (∑ c : Bool, f (tri a b c)) / 2) / 2
-- The outer factor is included separately.
def mean (f : Noise → ℝ) := avg f / 2

theorem prodHalf (S : Finset (Fin n)) (f : Fin n → Bool → ℝ) (k : Fin n)
    (h : ∀ i, i ≠ k → ∀ a b, f i a = f i b) :
    (∏ i ∈ S, (∑ a, f i a) / 2) = (∑ a, ∏ i ∈ S, f i a) / 2 := by
  have fix (T : Finset (Fin n)) (hk : k ∉ T) (b) :
      (∏ i ∈ T, (∑ a, f i a) / 2) = ∏ i ∈ T, f i b := by
    apply prod_congr rfl
    intro i hi
    have g := h i (by rintro rfl; contradiction)
    rw [Fintype.sum_bool, g true b, g false b]; ring
  by_cases hk : k ∈ S
  · rw [← insert_erase hk, prod_insert (notMem_erase _ _), sum_div, sum_mul]
    simp only [prod_insert (notMem_erase _ _), sum_div]
    apply sum_congr rfl
    intro a _
    rw [← fix _ (notMem_erase _ _) a]; simp only [sum_div]
    ring
  rw [Fintype.sum_bool, ← fix S hk true, ← fix S hk false]
  ring

theorem prodMean (S : Finset (Fin n)) (f : Fin n → Noise → ℝ) (s : K3 → Fin n)
    (h : ∀ i u v, (∀ k, s k = i → u k = v k) → f i u = f i v) :
    (∏ i ∈ S, mean (f i)) = mean (fun u => ∏ i ∈ S, f i u) := by
  unfold mean avg
  rw [prodHalf _ (fun i a => (∑ b : Bool, (∑ c : Bool, f i (tri a b c)) / 2) / 2) (s 0)]
  · congr 1; apply sum_congr rfl; intro a _
    rw [prodHalf _ (fun i b => (∑ c : Bool, f i (tri a b c)) / 2) (s 1)]
    · congr 1; apply sum_congr rfl; intro b _
      apply prodHalf _ _ (s 2)
      intro i hi c d
      apply h
      intro k hk
      have hh : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ k : K3, k = 0 ∨ k = 1 ∨ k = 2) k
      rcases hh with rfl|rfl|rfl <;> first | rfl | exact (hi hk.symm).elim
    intro i hi b d
    congr 1; apply sum_congr rfl; intro c _
    apply h
    intro k hk
    have hh : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ k : K3, k = 0 ∨ k = 1 ∨ k = 2) k
    rcases hh with rfl|rfl|rfl <;> first | rfl | exact (hi hk.symm).elim
  intro i hi a d
  congr 1; apply sum_congr rfl; intro b _
  congr 1; apply sum_congr rfl; intro c _
  apply h
  intro k hk
  have hh : k = 0 ∨ k = 1 ∨ k = 2 := (by decide : ∀ k : K3, k = 0 ∨ k = 1 ∨ k = 2) k
  rcases hh with rfl|rfl|rfl <;> first | rfl | exact (hi hk.symm).elim

theorem sumMean {α : Type} (S : Finset α) (f : α → Noise → ℝ) :
    (∑ x ∈ S, mean (f x)) = mean (fun u => ∑ x ∈ S, f x u) := by
  simp only [mean, avg, Fintype.sum_bool, sum_add_distrib, ← sum_div]

/- Lifting a plan. A hidden node can carry all the bits available to it
in one packet. On consistent parent packets, its output is prescribed
by ideal. On other inputs we choose an arbitrary compatible table or
a fixed fallback. onlyIdeal uses the topological rank to show that
only the prescribed packets contribute to each cell of the marginal. -/

section
open Classical
abbrev Packet := Zed × Noise
def size (r : R → Fin n) (i : Fin n) :=
  if Hidden r i then Fintype.card Packet else Fintype.card Bool
abbrev Val (r : R → Fin n) (i : Fin n) := Fin (size r i)
instance valNE (r : R → Fin n) (i : Fin n) : Nonempty (Val r i) := by
  have h : 0 < size r i := by unfold size; split <;> exact Fintype.card_pos
  exact ⟨⟨0,h⟩⟩

def hidE {i : Fin n} (h : Hidden r i) : Val r i ≃ Packet :=
  (finCongr (show size r i = Fintype.card Packet by simp [size,h])).trans (Fintype.equivFin _).symm
def visE {i : Fin n} (h : ¬Hidden r i) : Val r i ≃ Bool :=
  (finCongr (show size r i = Fintype.card Bool by simp [size,h])).trans (Fintype.equivFin _).symm
def labels (r : R → Fin n) : Lab r (Val r) :=
  fun p => visE (show ¬ Hidden r (r p) from fun h => h p rfl)
def tag (r : R → Fin n) (i : Fin n) :=
  if h : ∃ p, r p = i then h.choose else (0 : R)

theorem tag_eq (hr : Function.Injective r) (p : R) : tag r (r p) = p := by
  have h : ∃ q, r q = r p := ⟨p,rfl⟩
  rw [tag, dite_eq_left h]
  exact hr h.choose_spec

variable (G r) (s : K3 → Fin n) (P : Plan)

def dataAt (z : Zed) (u : Noise) (i : Fin n) : Packet :=
  (fun q => if Wire G r (r q) i then z q else false,
   fun k => if Hidden r (s k) ∧ (s k = i ∨ Wire G r (s k) i) then u k else false)

def ideal (z : Zed) (u : Noise) : State (Val r) := fun i =>
  if h : Hidden r i then (hidE h).symm (dataAt G r s z u i)
  else (visE h).symm (z (tag r i))

def specK (z : Zed) (u : Noise) (i : Fin n) (v : Val r i) : ℝ :=
  if h : Hidden r i then (if v = ideal G r s z u i then 1 else 0)
  else kern P (tag r i) z u (visE h v)

variable {G r s P}
theorem hide_data {i : Fin n} (h : Hidden r i) {z z' : Zed} {u u' : Noise}
    (e : ideal G r s z u i = ideal G r s z' u' i) :
    dataAt G r s z u i = dataAt G r s z' u' i := by
  simpa [ideal,h] using e

theorem readIdeal (hr : Function.Injective r) (G : Graph (Fin n)) (s : K3 → Fin n)
    (z : Zed) (u : Noise) : readV (labels r) (ideal G r s z u) = z := by
  funext p
  have nh : ¬ Hidden r (r p) := fun h => h p rfl
  simp [readV,labels,ideal,nh,tag_eq hr]

theorem spec_congr (hr : Function.Injective r) (fit : Fits G r P s)
    {i : Fin n} {z z' : Zed} {u u' : Noise}
    (par : ∀ j ∈ G i, ideal G r s z u j = ideal G r s z' u' j)
    (src : ∀ k, s k = i → u k = u' k) :
    specK G r s P z u i = specK G r s P z' u' i := by
  have hd (q) (w : Wire G r (r q) i) : z q = z' q := by
    cases w with
    | edge e =>
      rw [← readIdeal hr G s z u, ← readIdeal hr G s z' u']
      exact congrArg (labels r q) (par _ e)
    | more l h e =>
      have eq := congrFun (congrArg Prod.fst (hide_data h (par _ e))) q
      simpa [dataAt,l] using eq
  have hl (k) (hs : Hidden r (s k)) (w : Wire G r (s k) i) : u k = u' k := by
    cases w with
    | edge e =>
      have eq := congrFun (congrArg Prod.snd (hide_data hs (par _ e))) k
      simpa [dataAt,hs] using eq
    | more l h e =>
      have eq := congrFun (congrArg Prod.snd (hide_data h (par _ e))) k
      simpa [dataAt,l,hs] using eq
  by_cases h : Hidden r i
  · have same : dataAt G r s z u i = dataAt G r s z' u' i := by
      apply Prod.ext
      · funext q
        simp only [dataAt]
        split
        · exact hd q ‹_›
        · rfl
      · funext k
        simp only [dataAt]
        split
        · rename_i hk
          exact hk.2.elim (src k) (hl k hk.1)
        · rfl
    funext v
    simp [specK,h,ideal,same]
  unfold Hidden at h
  push Not at h
  obtain ⟨p,rfl⟩ := h
  have eq : kern P p z u = kern P p z' u' :=
    kcongr (fun q hq => hd q (fit.dir q p hq)) (fun k hk => hl k (fit.lat k p hk).1 (fit.lat k p hk).2)
  have nh : ¬ Hidden r (r p) := fun h => h p rfl
  funext v
  simp [specK,nh,tag_eq hr,eq]

def matchesAt (G : Graph (Fin n)) (r : R → Fin n) (s : K3 → Fin n)
    (i : Fin n) (x : State (Val r)) (u : Noise) (w : Zed × Noise) : Prop :=
  (∀ j ∈ G i, ideal G r s w.1 w.2 j = x j) ∧ (∀ k, s k = i → w.2 k = u k)

def witnessFor (f : Zed × Noise → Prop) :=
  if h : ∃ w, f w then h.choose else ((fun _ => false), (fun _ => false))

def relay (G : Graph (Fin n)) (r : R → Fin n) (s : K3 → Fin n) (P : Plan)
    (u : Noise) : CPT (Val r) := fun i x =>
  let w := witnessFor (matchesAt G r s i x u)
  specK G r s P w.1 w.2 i

theorem relay_agree (hr : Function.Injective r) (fit : Fits G r P s)
    (u : Noise) (i : Fin n) (x : State (Val r)) (z : Zed)
    (h : ∀ j ∈ G i, x j = ideal G r s z u j) :
    relay G r s P u i x = specK G r s P z u i := by
  have hw : ∃ w, matchesAt G r s i x u w :=
    ⟨(z,u),fun j hj => (h j hj).symm,fun _ _ => rfl⟩
  have he : matchesAt G r s i x u (witnessFor (matchesAt G r s i x u)) := by
    rw [witnessFor, dite_eq_left hw]; exact hw.choose_spec
  exact spec_congr hr fit (fun j hj => (he.1 j hj).trans (h j hj)) he.2

theorem relay_loc {i : Fin n} {x x' : State (Val r)} {u u' : Noise}
    (par : ∀ j ∈ G i, x j = x' j) (src : ∀ k, s k = i → u k = u' k) :
    relay G r s P u i x = relay G r s P u' i x' := by
  have he : matchesAt G r s i x u = matchesAt G r s i x' u' := by
    funext w
    apply propext
    unfold matchesAt
    exact and_congr (forall₂_congr fun j hj => by rw [par j hj])
      (forall₂_congr fun k hk => by rw [src k hk])
  simp only [relay,he]

theorem spec_good (G : Graph (Fin n)) (r : R → Fin n) (s : K3 → Fin n)
    (P : Plan) (z : Zed) (u : Noise) (i : Fin n) :
    (∀ v, 0 ≤ specK G r s P z u i v) ∧ ∑ v, specK G r s P z u i v = 1 := by
  by_cases h : Hidden r i
  · simp [specK,h]; intro v; split <;> norm_num
  simp only [specK,dite_eq_right h]
  exact ⟨fun v => (kpos ..).le, ((visE h).sum_comp _).trans (knorm ..)⟩

def network (G : Graph (Fin n)) (r : R → Fin n) (s : K3 → Fin n) (P : Plan) :
    CPT (Val r) := fun i x v => mean (fun u => relay G r s P u i x v)

theorem network_good (G : Graph (Fin n)) (r : R → Fin n) (s : K3 → Fin n)
    (P : Plan) : Good G (network G r s P) := by
  constructor
  · intro i x y h
    funext v
    exact congrArg mean (funext fun u => congrFun (relay_loc h (fun _ _ => rfl)) v)
  · intro i x v
    unfold network mean avg
    refine div_nonneg (sum_nonneg fun a _ => div_nonneg (sum_nonneg fun b _ =>
      div_nonneg (sum_nonneg fun c _ => ?_) (by norm_num)) (by norm_num)) (by norm_num)
    exact (spec_good ..).1 _
  · intro i x
    unfold network
    rw [sumMean _ (fun v u => relay G r s P u i x v)]
    have he (u) : ∑ v, relay G r s P u i x v = 1 := (spec_good ..).2
    norm_num [he,mean,avg]

def shapeLaw (P : Plan) (d : Bool) (z : Zed) (u : Noise) :=
  ∏ p ∈ (if d then univ.erase (0 : R) else univ), kern P p z u (z p)

theorem atIdeal (hr : Function.Injective r) (fit : Fits G r P s)
    (z : Zed) (u : Noise) (d : Bool) :
    mass r (relay G r s P u) d (ideal G r s z u) = shapeLaw P d z u := by
  let X := ideal G r s z u
  let S : Finset R := if d then univ.erase 0 else univ
  let T : Finset (Fin n) := if d then univ.erase (r 0) else univ
  have sub : S.image r ⊆ T := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    cases d <;> simp_all [S,T,hr.eq_iff]
  unfold mass
  rw [← prod_subset sub]
  · rw [prod_image hr.injOn]
    apply prod_congr rfl
    intro p _
    rw [relay_agree hr fit u _ _ z (fun _ _ => rfl)]
    have nh : ¬ Hidden r (r p) := fun h => h p rfl
    simp [specK,ideal,nh,tag_eq hr]
  intro i hi hi'
  have h : Hidden r i := by
    intro p hp
    subst i
    apply hi'
    apply mem_image_of_mem
    cases d <;> simp [S,T,hr.eq_iff] at hi ⊢; exact hi
  rw [relay_agree hr fit u _ _ z (fun _ _ => rfl)]
  simp [specK,h]

theorem onlyIdeal (hg : Acyclic G) (hr : Function.Injective r) (fit : Fits G r P s)
    (z : Zed) (u : Noise) (d : Bool) (x : State (Val r)) (hx : readV (labels r) x = z)
    (nz : mass r (relay G r s P u) d x ≠ 0) : x = ideal G r s z u := by
  obtain ⟨rank,hg⟩ := hg
  funext i
  induction i using (measure rank).wf.induction with
  | h i ih =>
    by_cases h : Hidden r i
    · have loc := relay_agree hr fit u i x z (fun j hj => ih j (hg i j hj))
      by_contra ne
      apply nz
      unfold mass
      apply prod_eq_zero (i := i)
      · cases d <;> simp [Ne.symm (h 0)]
      rw [loc]
      simp [specK,h,ne]
    unfold Hidden at h
    push Not at h
    obtain ⟨p,rfl⟩ := h
    apply (labels r p).injective
    exact congrFun (hx.trans (readIdeal hr G s z u).symm) p

def projected (P : Plan) (d : Bool) : Table :=
  fun t y a b => mean (shapeLaw P d (quad t y a b))

theorem obsNetwork (hg : Acyclic G) (hr : Function.Injective r) (fit : Fits G r P s)
    (d : Bool) : obs (labels r) (network G r s P) d = projected P d := by
  have hm (x : State (Val r)) : mass r (network G r s P) d x =
      mean (fun u => mass r (relay G r s P u) d x) := by
    apply prodMean _ (fun i u => relay G r s P u i x (x i)) s
    exact fun i u v h => congrFun (relay_loc (fun _ _ => rfl) h) _
  funext t y a b
  unfold obs cube projected
  simp only [hm]
  rw [sumMean _ (fun x u => mass r (relay G r s P u) d x)]
  apply congrArg mean
  funext u
  rw [sum_eq_single (ideal G r s (quad t y a b) u)]
  · exact atIdeal hr fit _ _ _
  · intro x hx ne
    by_contra hn
    exact ne (onlyIdeal hg hr fit _ u d x (mem_filter.mp hx).2 hn)
  · simp [readIdeal hr]

theorem projected_pos (P : Plan) (t y a b : Bool) : 0 < projected P false t y a b := by
  have h : (0:ℝ) < 2 := by norm_num
  exact div_pos (sum_pos (fun i _ => div_pos (sum_pos (fun j _ => div_pos
    (sum_pos (fun k _ => prod_pos (fun p _ => kpos ..)) univ_nonempty) h) univ_nonempty) h)
      univ_nonempty) h

theorem validPlan (hg : Acyclic G) (hr : Function.Injective r) (fit : Fits G r P s)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    score (projected P false) = answer (projected P true) := by
  rw [← obsNetwork hg hr fit, ← obsNetwork hg hr fit]
  let x := ideal G r s (fun _ => true) (fun _ => true)
  apply extendValid hg hr (labels r) (network_good ..) _ (hv (size r)) x
  · simp [x,readIdeal hr]
  · simp [x,readIdeal hr]
  rw [obsNetwork hg hr fit]
  exact projected_pos P
end

/- Exact arithmetic for the test at T = Y = true. The two sides are
scaled by the same factor. Value relates the integer calculations to
the real expressions, so only natural numbers need kernel reduction. -/

/-- Integer weights in common units of 1/(8*9^4). -/
def raw (P : Plan) (d : Bool) (z : Zed) (u : Noise) : ℕ :=
  (if d then 9 else ticks P 0 z u (z 0)) * ticks P 1 z u (z 1) *
    ticks P 2 z u (z 2) * ticks P 3 z u (z 3)
def both (f : Bool → ℕ) := f true + f false
def weight (P : Plan) (d t y a b : Bool) :=
  both fun i => both fun j => both fun k => raw P d (quad t y a b) (tri i j k)
def w3 (P : Plan) (t a b : Bool) := both fun y => weight P false t y a b
def w2 (P : Plan) (t b : Bool) := both fun a => w3 P t a b

theorem rawEq (P : Plan) (d : Bool) (z : Zed) (u : Noise) :
    (raw P d z u : ℝ) = 6561 * shapeLaw P d z u := by
  have h : univ.erase (0:R) = {1,2,3} := by decide
  cases d
  · simp [shapeLaw,Fin.prod_univ_four,raw,kern]; ring
  · simp [shapeLaw,h,raw,kern]; ring

theorem weightEq (P : Plan) (d t y a b : Bool) :
    (weight P d t y a b : ℝ) = 52488 * projected P d t y a b := by
  simp only [weight,both,Nat.cast_add,rawEq,projected,mean,avg,Fintype.sum_bool]
  ring

theorem w3Eq (P : Plan) (t a b : Bool) :
    (w3 P t a b : ℝ) = 52488 * m3 (projected P false) t a b := by
  simp [w3,both,weightEq,m3,mul_add]
theorem w2Eq (P : Plan) (t b : Bool) :
    (w2 P t b : ℝ) = 52488 * m2 (projected P false) t b := by
  simp [w2,both,w3Eq,m2,mul_add]

abbrev Fr := ℕ × ℕ
def addFr (f : Bool → Fr) : Fr :=
  let x := f true
  let y := f false
  (x.1 * y.2 + y.1 * x.2, x.2 * y.2)
def part (P : Plan) (b a t : Bool) : Fr :=
  (w3 P true a b * w2 P t b * weight P false t true a b,
   w2 P true b * w3 P t a b)
def total (P : Plan) := addFr fun b => addFr fun a => addFr (part P b a)
def rhs (P : Plan) := both fun b => both fun a => weight P true true true a b
def failTest (P : Plan) := (total P).1 ≠ rhs P * (total P).2
instance (P : Plan) : Decidable (failTest P) := by unfold failTest; infer_instance

def Value (q : Fr) (x : ℝ) := (q.1 : ℝ) = 52488 * x * (q.2 : ℝ)
theorem valueAdd {f : Bool → Fr} {g : Bool → ℝ} (h : ∀ t, Value (f t) (g t)) :
    Value (addFr f) (∑ t, g t) := by
  unfold Value at *
  simp only [addFr, Fintype.sum_bool, Nat.cast_mul, Nat.cast_add,h]
  ring

theorem valuePart (P : Plan) (b a t : Bool) :
    Value (part P b a t) (m3 (projected P false) true a b / m2 (projected P false) true b *
      (m2 (projected P false) t b * (projected P false t true a b / m3 (projected P false) t a b))) := by
  have h3 t a : 0 < m3 (projected P false) t a b :=
    sum_pos (fun _ _ => projected_pos ..) univ_nonempty
  have h2 : 0 < m2 (projected P false) true b := sum_pos (fun _ _ => h3 ..) univ_nonempty
  simp only [Value,part,Nat.cast_mul,w3Eq,w2Eq,weightEq]
  have alg (x y z v w : ℝ) (hy : y ≠ 0) (hw : w ≠ 0) :
      52488*x * (52488*z) * (52488*v) =
        52488 * (x / y * (z * (v / w))) * (52488*y * (52488*w)) := by
    calc
      _ = 52488^3 * (x / y * y) * z * (v / w * w) := by
        rw [div_mul_cancel₀ _ hy,div_mul_cancel₀ _ hw]; ring
      _ = _ := by ring
  exact alg _ _ _ _ _ h2.ne' (h3 t a).ne'

theorem valueTotal (P : Plan) : Value (total P) (score (projected P false)) := by
  apply valueAdd
  intro b
  apply valueAdd
  intro a
  rw [mul_sum]
  exact valueAdd (valuePart P b a)

theorem forbid (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (P : Plan) (s : K3 → Fin n) (fit : Fits G r P s) (bad : failTest P) : False := by
  have h := valueTotal P
  have hq : (rhs P : ℝ) = 52488 * answer (projected P true) := by
    simp [rhs,both,answer,weightEq,mul_add]
  unfold Value at h
  rw [validPlan hg hr fit hv, ← hq] at h
  exact bad (by exact_mod_cast h)

/- Local obstructions. Each block lemma excludes a conjunction of wire
and common-source facts in any DAG satisfying validity. In the labels
xy means a wire from x to y, and xyu means a common source for x and y.
Each plan uses only the indicated inputs, regardless of other paths. -/

theorem three {P : K3 → Prop} : (∀ p, P p) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h _, h _, h _⟩, by
    rintro ⟨a,b,c⟩ p
    have h : p = 0 ∨ p = 1 ∨ p = 2 := (by decide : ∀ p : K3, p = 0 ∨ p = 1 ∨ p = 2) p
    rcases h with rfl|rfl|rfl <;> assumption⟩

-- ty
def test0 : Plan :=
  ⟨![![false, true, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail0 : failTest test0 := by decide +kernel
theorem block0 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 0 1 → False := by
  intro hty
  apply forbid hg hr hv test0 ![r 0, r 0, r 0] _ fail0
  constructor <;> simp [test0,four,three]
  grind only

-- at ay
def test1 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![true, true, false, false], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail1 : failTest test1 := by decide +kernel
theorem block1 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 0 → D G r 2 1 → False := by
  intro hat hay
  apply forbid hg hr hv test1 ![r 0, r 0, r 0] _ fail1
  constructor <;> simp [test1,four,three]
  grind only

-- at tyu
def test2 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![true, false, false, false], ![false, false, false, false]],
   ![![true, true, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail2 : failTest test2 := by decide +kernel
theorem block2 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 0 → B G r 0 1 → False := by
  intro hat htyu
  obtain ⟨u0,v0,w0,z0⟩ := htyu
  apply forbid hg hr hv test2 ![u0, r 0, r 0] _ fail2
  constructor <;> simp [test2,four,three]
  all_goals grind only

-- at ya
def test3 : Plan :=
  ⟨![![false, false, false, false], ![false, false, true, false], ![true, false, false, false], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail3 : failTest test3 := by decide +kernel
theorem block3 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 0 → D G r 1 2 → False := by
  intro hat hya
  apply forbid hg hr hv test3 ![r 0, r 0, r 0] _ fail3
  constructor <;> simp [test3,four,three]
  grind only

-- at yau
def test4 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![true, false, false, false], ![false, false, false, false]],
   ![![false, true, true, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail4 : failTest test4 := by decide +kernel
theorem block4 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 0 → B G r 1 2 → False := by
  intro hat hyau
  obtain ⟨u0,v0,w0,z0⟩ := hyau
  apply forbid hg hr hv test4 ![u0, r 0, r 0] _ fail4
  constructor <;> simp [test4,four,three]
  all_goals grind only

-- at yt
def test5 : Plan :=
  ⟨![![false, false, false, false], ![true, false, false, false], ![true, false, false, false], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail5 : failTest test5 := by decide +kernel
theorem block5 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 0 → D G r 1 0 → False := by
  intro hat hyt
  apply forbid hg hr hv test5 ![r 0, r 0, r 0] _ fail5
  constructor <;> simp [test5,four,three]
  grind only

-- ay tau
def test6 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, true, false, false], ![false, false, false, false]],
   ![![true, false, true, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail6 : failTest test6 := by decide +kernel
theorem block6 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 1 → B G r 0 2 → False := by
  intro hay htau
  obtain ⟨u0,v0,w0,z0⟩ := htau
  apply forbid hg hr hv test6 ![u0, r 0, r 0] _ fail6
  constructor <;> simp [test6,four,three]
  all_goals grind only

-- ay yt
def test7 : Plan :=
  ⟨![![false, false, false, false], ![true, false, false, false], ![false, true, false, false], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail7 : failTest test7 := by decide +kernel
theorem block7 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 1 → D G r 1 0 → False := by
  intro hay hyt
  apply forbid hg hr hv test7 ![r 0, r 0, r 0] _ fail7
  constructor <;> simp [test7,four,three]
  grind only

-- by tb
def test8 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, false], ![false, false, false, false], ![false, true, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail8 : failTest test8 := by decide +kernel
theorem block8 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 3 1 → D G r 0 3 → False := by
  intro hby htb
  apply forbid hg hr hv test8 ![r 0, r 0, r 0] _ fail8
  constructor <;> simp [test8,four,three]
  grind only

-- ta ya
def test9 : Plan :=
  ⟨![![false, false, true, false], ![false, false, true, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail9 : failTest test9 := by decide +kernel
theorem block9 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 0 2 → D G r 1 2 → False := by
  intro hta hya
  apply forbid hg hr hv test9 ![r 0, r 0, r 0] _ fail9
  constructor <;> simp [test9,four,three]
  grind only

-- ta yau
def test10 : Plan :=
  ⟨![![false, false, true, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, true, true, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail10 : failTest test10 := by decide +kernel
theorem block10 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 0 2 → B G r 1 2 → False := by
  intro hta hyau
  obtain ⟨u0,v0,w0,z0⟩ := hyau
  apply forbid hg hr hv test10 ![u0, r 0, r 0] _ fail10
  constructor <;> simp [test10,four,three]
  all_goals grind only

-- tau tyu
def test11 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![true, false, true, false], ![true, true, false, false], ![false, false, false, false]]⟩
theorem fail11 : failTest test11 := by decide +kernel
theorem block11 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 0 2 → B G r 0 1 → False := by
  intro htau htyu
  obtain ⟨u0,v0,w0,z0⟩ := htau
  obtain ⟨u1,v1,w1,z1⟩ := htyu
  apply forbid hg hr hv test11 ![u0, u1, r 0] _ fail11
  constructor <;> simp [test11,four,three]
  grind only

-- tau ya
def test12 : Plan :=
  ⟨![![false, false, false, false], ![false, false, true, false], ![false, false, false, false], ![false, false, false, false]],
   ![![true, false, true, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail12 : failTest test12 := by decide +kernel
theorem block12 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 0 2 → D G r 1 2 → False := by
  intro htau hya
  obtain ⟨u0,v0,w0,z0⟩ := htau
  apply forbid hg hr hv test12 ![u0, r 0, r 0] _ fail12
  constructor <;> simp [test12,four,three]
  all_goals grind only

-- tau yau
def test13 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![true, false, true, false], ![false, true, true, false], ![false, false, false, false]]⟩
theorem fail13 : failTest test13 := by decide +kernel
theorem block13 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 0 2 → B G r 1 2 → False := by
  intro htau hyau
  obtain ⟨u0,v0,w0,z0⟩ := htau
  obtain ⟨u1,v1,w1,z1⟩ := hyau
  apply forbid hg hr hv test13 ![u0, u1, r 0] _ fail13
  constructor <;> simp [test13,four,three]
  grind only

-- tau yt
def test14 : Plan :=
  ⟨![![false, false, false, false], ![true, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![true, false, true, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail14 : failTest test14 := by decide +kernel
theorem block14 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 0 2 → D G r 1 0 → False := by
  intro htau hyt
  obtain ⟨u0,v0,w0,z0⟩ := htau
  apply forbid hg hr hv test14 ![u0, r 0, r 0] _ fail14
  constructor <;> simp [test14,four,three]
  all_goals grind only

-- tyu ya
def test15 : Plan :=
  ⟨![![false, false, false, false], ![false, false, true, false], ![false, false, false, false], ![false, false, false, false]],
   ![![true, true, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail15 : failTest test15 := by decide +kernel
theorem block15 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 0 1 → D G r 1 2 → False := by
  intro htyu hya
  obtain ⟨u0,v0,w0,z0⟩ := htyu
  apply forbid hg hr hv test15 ![u0, r 0, r 0] _ fail15
  constructor <;> simp [test15,four,three]
  all_goals grind only

-- ya yt
def test16 : Plan :=
  ⟨![![false, false, false, false], ![true, false, true, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail16 : failTest test16 := by decide +kernel
theorem block16 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 1 2 → D G r 1 0 → False := by
  intro hya hyt
  apply forbid hg hr hv test16 ![r 0, r 0, r 0] _ fail16
  constructor <;> simp [test16,four,three]
  grind only

-- yau yt
def test17 : Plan :=
  ⟨![![false, false, false, false], ![true, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, true, true, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail17 : failTest test17 := by decide +kernel
theorem block17 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 1 2 → D G r 1 0 → False := by
  intro hyau hyt
  obtain ⟨u0,v0,w0,z0⟩ := hyau
  apply forbid hg hr hv test17 ![u0, r 0, r 0] _ fail17
  constructor <;> simp [test17,four,three]
  all_goals grind only

-- ab at yb
def test18 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![true, false, false, true], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail18 : failTest test18 := by decide +kernel
theorem block18 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 2 0 → D G r 1 3 → False := by
  intro hab hat hyb
  apply forbid hg hr hv test18 ![r 0, r 0, r 0] _ fail18
  constructor <;> simp [test18,four,three]
  grind only

-- ab at ybu
def test19 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![true, false, false, true], ![false, false, false, false]],
   ![![false, true, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail19 : failTest test19 := by decide +kernel
theorem block19 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 2 0 → B G r 1 3 → False := by
  intro hab hat hybu
  obtain ⟨u0,v0,w0,z0⟩ := hybu
  apply forbid hg hr hv test19 ![u0, r 0, r 0] _ fail19
  constructor <;> simp [test19,four,three]
  all_goals grind only

-- ab ay ta
def test20 : Plan :=
  ⟨![![false, false, true, false], ![false, false, false, false], ![false, true, false, true], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail20 : failTest test20 := by decide +kernel
theorem block20 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 2 1 → D G r 0 2 → False := by
  intro hab hay hta
  apply forbid hg hr hv test20 ![r 0, r 0, r 0] _ fail20
  constructor <;> simp [test20,four,three]
  grind only

-- ab ay tb
def test21 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, false], ![false, true, false, true], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail21 : failTest test21 := by decide +kernel
theorem block21 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 2 1 → D G r 0 3 → False := by
  intro hab hay htb
  apply forbid hg hr hv test21 ![r 0, r 0, r 0] _ fail21
  constructor <;> simp [test21,four,three]
  grind only

-- ab ay tbu
def test22 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, true, false, true], ![false, false, false, false]],
   ![![true, false, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail22 : failTest test22 := by decide +kernel
theorem block22 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 2 1 → B G r 0 3 → False := by
  intro hab hay htbu
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  apply forbid hg hr hv test22 ![u0, r 0, r 0] _ fail22
  constructor <;> simp [test22,four,three]
  all_goals grind only

-- ab by ta
def test23 : Plan :=
  ⟨![![false, false, true, false], ![false, false, false, false], ![false, false, false, true], ![false, true, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail23 : failTest test23 := by decide +kernel
theorem block23 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 3 1 → D G r 0 2 → False := by
  intro hab hby hta
  apply forbid hg hr hv test23 ![r 0, r 0, r 0] _ fail23
  constructor <;> simp [test23,four,three]
  grind only

-- ab ta yb
def test24 : Plan :=
  ⟨![![false, false, true, false], ![false, false, false, true], ![false, false, false, true], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail24 : failTest test24 := by decide +kernel
theorem block24 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 0 2 → D G r 1 3 → False := by
  intro hab hta hyb
  apply forbid hg hr hv test24 ![r 0, r 0, r 0] _ fail24
  constructor <;> simp [test24,four,three]
  grind only

-- ab ta ybu
def test25 : Plan :=
  ⟨![![false, false, true, false], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]],
   ![![false, true, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail25 : failTest test25 := by decide +kernel
theorem block25 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 0 2 → B G r 1 3 → False := by
  intro hab hta hybu
  obtain ⟨u0,v0,w0,z0⟩ := hybu
  apply forbid hg hr hv test25 ![u0, r 0, r 0] _ fail25
  constructor <;> simp [test25,four,three]
  all_goals grind only

-- ab tau yb
def test26 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![false, false, false, true], ![false, false, false, false]],
   ![![true, false, true, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail26 : failTest test26 := by decide +kernel
theorem block26 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → B G r 0 2 → D G r 1 3 → False := by
  intro hab htau hyb
  obtain ⟨u0,v0,w0,z0⟩ := htau
  apply forbid hg hr hv test26 ![u0, r 0, r 0] _ fail26
  constructor <;> simp [test26,four,three]
  all_goals grind only

-- ab tau ybu
def test27 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]],
   ![![true, false, true, false], ![false, true, false, true], ![false, false, false, false]]⟩
theorem fail27 : failTest test27 := by decide +kernel
theorem block27 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → B G r 0 2 → B G r 1 3 → False := by
  intro hab htau hybu
  obtain ⟨u0,v0,w0,z0⟩ := htau
  obtain ⟨u1,v1,w1,z1⟩ := hybu
  apply forbid hg hr hv test27 ![u0, u1, r 0] _ fail27
  constructor <;> simp [test27,four,three]
  all_goals grind only

-- ab tb ya
def test28 : Plan :=
  ⟨![![false, false, false, true], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail28 : failTest test28 := by decide +kernel
theorem block28 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 0 3 → D G r 1 2 → False := by
  intro hab htb hya
  apply forbid hg hr hv test28 ![r 0, r 0, r 0] _ fail28
  constructor <;> simp [test28,four,three]
  grind only

-- ab tb yau
def test29 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]],
   ![![false, true, true, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail29 : failTest test29 := by decide +kernel
theorem block29 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 0 3 → B G r 1 2 → False := by
  intro hab htb hyau
  obtain ⟨u0,v0,w0,z0⟩ := hyau
  apply forbid hg hr hv test29 ![u0, r 0, r 0] _ fail29
  constructor <;> simp [test29,four,three]
  all_goals grind only

-- ab tb yb
def test30 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, true], ![false, false, false, true], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail30 : failTest test30 := by decide +kernel
theorem block30 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 0 3 → D G r 1 3 → False := by
  intro hab htb hyb
  apply forbid hg hr hv test30 ![r 0, r 0, r 0] _ fail30
  constructor <;> simp [test30,four,three]
  grind only

-- ab tb ybu
def test31 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]],
   ![![false, true, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail31 : failTest test31 := by decide +kernel
theorem block31 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 0 3 → B G r 1 3 → False := by
  intro hab htb hybu
  obtain ⟨u0,v0,w0,z0⟩ := hybu
  apply forbid hg hr hv test31 ![u0, r 0, r 0] _ fail31
  constructor <;> simp [test31,four,three]
  all_goals grind only

-- ab tbu tyu
def test32 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]],
   ![![true, false, false, true], ![true, true, false, false], ![false, false, false, false]]⟩
theorem fail32 : failTest test32 := by decide +kernel
theorem block32 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → B G r 0 3 → B G r 0 1 → False := by
  intro hab htbu htyu
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  obtain ⟨u1,v1,w1,z1⟩ := htyu
  apply forbid hg hr hv test32 ![u0, u1, r 0] _ fail32
  constructor <;> simp [test32,four,three]
  all_goals grind only

-- ab tbu ya
def test33 : Plan :=
  ⟨![![false, false, false, false], ![false, false, true, false], ![false, false, false, true], ![false, false, false, false]],
   ![![true, false, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail33 : failTest test33 := by decide +kernel
theorem block33 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → B G r 0 3 → D G r 1 2 → False := by
  intro hab htbu hya
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  apply forbid hg hr hv test33 ![u0, r 0, r 0] _ fail33
  constructor <;> simp [test33,four,three]
  all_goals grind only

-- ab tbu yau
def test34 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]],
   ![![true, false, false, true], ![false, true, true, false], ![false, false, false, false]]⟩
theorem fail34 : failTest test34 := by decide +kernel
theorem block34 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → B G r 0 3 → B G r 1 2 → False := by
  intro hab htbu hyau
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  obtain ⟨u1,v1,w1,z1⟩ := hyau
  apply forbid hg hr hv test34 ![u0, u1, r 0] _ fail34
  constructor <;> simp [test34,four,three]
  all_goals grind only

-- ab tbu yb
def test35 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![false, false, false, true], ![false, false, false, false]],
   ![![true, false, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail35 : failTest test35 := by decide +kernel
theorem block35 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → B G r 0 3 → D G r 1 3 → False := by
  intro hab htbu hyb
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  apply forbid hg hr hv test35 ![u0, r 0, r 0] _ fail35
  constructor <;> simp [test35,four,three]
  all_goals grind only

-- ab tbu ybu
def test36 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, false, false, true], ![false, false, false, false]],
   ![![true, false, false, true], ![false, true, false, true], ![false, false, false, false]]⟩
theorem fail36 : failTest test36 := by decide +kernel
theorem block36 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → B G r 0 3 → B G r 1 3 → False := by
  intro hab htbu hybu
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  obtain ⟨u1,v1,w1,z1⟩ := hybu
  apply forbid hg hr hv test36 ![u0, u1, r 0] _ fail36
  constructor <;> simp [test36,four,three]
  all_goals grind only

-- ab tbu yt
def test37 : Plan :=
  ⟨![![false, false, false, false], ![true, false, false, false], ![false, false, false, true], ![false, false, false, false]],
   ![![true, false, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail37 : failTest test37 := by decide +kernel
theorem block37 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → B G r 0 3 → D G r 1 0 → False := by
  intro hab htbu hyt
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  apply forbid hg hr hv test37 ![u0, r 0, r 0] _ fail37
  constructor <;> simp [test37,four,three]
  all_goals grind only

-- ab tyu yb
def test38 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![false, false, false, true], ![false, false, false, false]],
   ![![true, true, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail38 : failTest test38 := by decide +kernel
theorem block38 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → B G r 0 1 → D G r 1 3 → False := by
  intro hab htyu hyb
  obtain ⟨u0,v0,w0,z0⟩ := htyu
  apply forbid hg hr hv test38 ![u0, r 0, r 0] _ fail38
  constructor <;> simp [test38,four,three]
  all_goals grind only

-- ab yb yt
def test39 : Plan :=
  ⟨![![false, false, false, false], ![true, false, false, true], ![false, false, false, true], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail39 : failTest test39 := by decide +kernel
theorem block39 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → D G r 1 3 → D G r 1 0 → False := by
  intro hab hyb hyt
  apply forbid hg hr hv test39 ![r 0, r 0, r 0] _ fail39
  constructor <;> simp [test39,four,three]
  grind only

-- ab ybu yt
def test40 : Plan :=
  ⟨![![false, false, false, false], ![true, false, false, false], ![false, false, false, true], ![false, false, false, false]],
   ![![false, true, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail40 : failTest test40 := by decide +kernel
theorem block40 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 3 → B G r 1 3 → D G r 1 0 → False := by
  intro hab hybu hyt
  obtain ⟨u0,v0,w0,z0⟩ := hybu
  apply forbid hg hr hv test40 ![u0, r 0, r 0] _ fail40
  constructor <;> simp [test40,four,three]
  all_goals grind only

-- abu at yb
def test41 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![true, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail41 : failTest test41 := by decide +kernel
theorem block41 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → D G r 2 0 → D G r 1 3 → False := by
  intro habu hat hyb
  obtain ⟨u0,v0,w0,z0⟩ := habu
  apply forbid hg hr hv test41 ![u0, r 0, r 0] _ fail41
  constructor <;> simp [test41,four,three]
  all_goals grind only

-- abu at ybu
def test42 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![true, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![false, true, false, true], ![false, false, false, false]]⟩
theorem fail42 : failTest test42 := by decide +kernel
theorem block42 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → D G r 2 0 → B G r 1 3 → False := by
  intro habu hat hybu
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := hybu
  apply forbid hg hr hv test42 ![u0, u1, r 0] _ fail42
  constructor <;> simp [test42,four,three]
  all_goals grind only

-- abu ay tb
def test43 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, false], ![false, true, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail43 : failTest test43 := by decide +kernel
theorem block43 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → D G r 2 1 → D G r 0 3 → False := by
  intro habu hay htb
  obtain ⟨u0,v0,w0,z0⟩ := habu
  apply forbid hg hr hv test43 ![u0, r 0, r 0] _ fail43
  constructor <;> simp [test43,four,three]
  all_goals grind only

-- abu ay tbu
def test44 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, true, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![true, false, false, true], ![false, false, false, false]]⟩
theorem fail44 : failTest test44 := by decide +kernel
theorem block44 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → D G r 2 1 → B G r 0 3 → False := by
  intro habu hay htbu
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := htbu
  apply forbid hg hr hv test44 ![u0, u1, r 0] _ fail44
  constructor <;> simp [test44,four,three]
  all_goals grind only

-- abu ta yb
def test45 : Plan :=
  ⟨![![false, false, true, false], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail45 : failTest test45 := by decide +kernel
theorem block45 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → D G r 0 2 → D G r 1 3 → False := by
  intro habu hta hyb
  obtain ⟨u0,v0,w0,z0⟩ := habu
  apply forbid hg hr hv test45 ![u0, r 0, r 0] _ fail45
  constructor <;> simp [test45,four,three]
  all_goals grind only

-- abu ta ybu
def test46 : Plan :=
  ⟨![![false, false, true, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![false, true, false, true], ![false, false, false, false]]⟩
theorem fail46 : failTest test46 := by decide +kernel
theorem block46 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → D G r 0 2 → B G r 1 3 → False := by
  intro habu hta hybu
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := hybu
  apply forbid hg hr hv test46 ![u0, u1, r 0] _ fail46
  constructor <;> simp [test46,four,three]
  all_goals grind only

-- abu tau yb
def test47 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![true, false, true, false], ![false, false, false, false]]⟩
theorem fail47 : failTest test47 := by decide +kernel
theorem block47 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → B G r 0 2 → D G r 1 3 → False := by
  intro habu htau hyb
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := htau
  apply forbid hg hr hv test47 ![u0, u1, r 0] _ fail47
  constructor <;> simp [test47,four,three]
  all_goals grind only

-- abu tau ybu
def test48 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![true, false, true, false], ![false, true, false, true]]⟩
theorem fail48 : failTest test48 := by decide +kernel
theorem block48 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → B G r 0 2 → B G r 1 3 → False := by
  intro habu htau hybu
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := htau
  obtain ⟨u2,v2,w2,z2⟩ := hybu
  apply forbid hg hr hv test48 ![u0, u1, u2] _ fail48
  constructor <;> simp [test48,four,three]
  grind only

-- abu tb ya
def test49 : Plan :=
  ⟨![![false, false, false, true], ![false, false, true, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail49 : failTest test49 := by decide +kernel
theorem block49 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → D G r 0 3 → D G r 1 2 → False := by
  intro habu htb hya
  obtain ⟨u0,v0,w0,z0⟩ := habu
  apply forbid hg hr hv test49 ![u0, r 0, r 0] _ fail49
  constructor <;> simp [test49,four,three]
  all_goals grind only

-- abu tb yau
def test50 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![false, true, true, false], ![false, false, false, false]]⟩
theorem fail50 : failTest test50 := by decide +kernel
theorem block50 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → D G r 0 3 → B G r 1 2 → False := by
  intro habu htb hyau
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := hyau
  apply forbid hg hr hv test50 ![u0, u1, r 0] _ fail50
  constructor <;> simp [test50,four,three]
  all_goals grind only

-- abu tb yb
def test51 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail51 : failTest test51 := by decide +kernel
theorem block51 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → D G r 0 3 → D G r 1 3 → False := by
  intro habu htb hyb
  obtain ⟨u0,v0,w0,z0⟩ := habu
  apply forbid hg hr hv test51 ![u0, r 0, r 0] _ fail51
  constructor <;> simp [test51,four,three]
  all_goals grind only

-- abu tb ybu
def test52 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![false, true, false, true], ![false, false, false, false]]⟩
theorem fail52 : failTest test52 := by decide +kernel
theorem block52 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → D G r 0 3 → B G r 1 3 → False := by
  intro habu htb hybu
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := hybu
  apply forbid hg hr hv test52 ![u0, u1, r 0] _ fail52
  constructor <;> simp [test52,four,three]
  all_goals grind only

-- abu tbu tyu
def test53 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![true, false, false, true], ![true, true, false, false]]⟩
theorem fail53 : failTest test53 := by decide +kernel
theorem block53 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → B G r 0 3 → B G r 0 1 → False := by
  intro habu htbu htyu
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := htbu
  obtain ⟨u2,v2,w2,z2⟩ := htyu
  apply forbid hg hr hv test53 ![u0, u1, u2] _ fail53
  constructor <;> simp [test53,four,three]
  grind only

-- abu tbu ya
def test54 : Plan :=
  ⟨![![false, false, false, false], ![false, false, true, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![true, false, false, true], ![false, false, false, false]]⟩
theorem fail54 : failTest test54 := by decide +kernel
theorem block54 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → B G r 0 3 → D G r 1 2 → False := by
  intro habu htbu hya
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := htbu
  apply forbid hg hr hv test54 ![u0, u1, r 0] _ fail54
  constructor <;> simp [test54,four,three]
  all_goals grind only

-- abu tbu yau
def test55 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![true, false, false, true], ![false, true, true, false]]⟩
theorem fail55 : failTest test55 := by decide +kernel
theorem block55 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → B G r 0 3 → B G r 1 2 → False := by
  intro habu htbu hyau
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := htbu
  obtain ⟨u2,v2,w2,z2⟩ := hyau
  apply forbid hg hr hv test55 ![u0, u1, u2] _ fail55
  constructor <;> simp [test55,four,three]
  grind only

-- abu tbu yb
def test56 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![true, false, false, true], ![false, false, false, false]]⟩
theorem fail56 : failTest test56 := by decide +kernel
theorem block56 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → B G r 0 3 → D G r 1 3 → False := by
  intro habu htbu hyb
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := htbu
  apply forbid hg hr hv test56 ![u0, u1, r 0] _ fail56
  constructor <;> simp [test56,four,three]
  all_goals grind only

-- abu tbu ybu
def test57 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![true, false, false, true], ![false, true, false, true]]⟩
theorem fail57 : failTest test57 := by decide +kernel
theorem block57 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → B G r 0 3 → B G r 1 3 → False := by
  intro habu htbu hybu
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := htbu
  obtain ⟨u2,v2,w2,z2⟩ := hybu
  apply forbid hg hr hv test57 ![u0, u1, u2] _ fail57
  constructor <;> simp [test57,four,three]
  grind only

-- abu tbu yt
def test58 : Plan :=
  ⟨![![false, false, false, false], ![true, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![true, false, false, true], ![false, false, false, false]]⟩
theorem fail58 : failTest test58 := by decide +kernel
theorem block58 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → B G r 0 3 → D G r 1 0 → False := by
  intro habu htbu hyt
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := htbu
  apply forbid hg hr hv test58 ![u0, u1, r 0] _ fail58
  constructor <;> simp [test58,four,three]
  all_goals grind only

-- abu tyu yb
def test59 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![true, true, false, false], ![false, false, false, false]]⟩
theorem fail59 : failTest test59 := by decide +kernel
theorem block59 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → B G r 0 1 → D G r 1 3 → False := by
  intro habu htyu hyb
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := htyu
  apply forbid hg hr hv test59 ![u0, u1, r 0] _ fail59
  constructor <;> simp [test59,four,three]
  all_goals grind only

-- abu yb yt
def test60 : Plan :=
  ⟨![![false, false, false, false], ![true, false, false, true], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail60 : failTest test60 := by decide +kernel
theorem block60 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → D G r 1 3 → D G r 1 0 → False := by
  intro habu hyb hyt
  obtain ⟨u0,v0,w0,z0⟩ := habu
  apply forbid hg hr hv test60 ![u0, r 0, r 0] _ fail60
  constructor <;> simp [test60,four,three]
  all_goals grind only

-- abu ybu yt
def test61 : Plan :=
  ⟨![![false, false, false, false], ![true, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, true, true], ![false, true, false, true], ![false, false, false, false]]⟩
theorem fail61 : failTest test61 := by decide +kernel
theorem block61 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 2 3 → B G r 1 3 → D G r 1 0 → False := by
  intro habu hybu hyt
  obtain ⟨u0,v0,w0,z0⟩ := habu
  obtain ⟨u1,v1,w1,z1⟩ := hybu
  apply forbid hg hr hv test61 ![u0, u1, r 0] _ fail61
  constructor <;> simp [test61,four,three]
  all_goals grind only

-- at tbu yb
def test62 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![true, false, false, false], ![false, false, false, false]],
   ![![true, false, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail62 : failTest test62 := by decide +kernel
theorem block62 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 0 → B G r 0 3 → D G r 1 3 → False := by
  intro hat htbu hyb
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  apply forbid hg hr hv test62 ![u0, r 0, r 0] _ fail62
  constructor <;> simp [test62,four,three]
  all_goals grind only

-- at tbu ybu
def test63 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![true, false, false, false], ![false, false, false, false]],
   ![![true, false, false, true], ![false, true, false, true], ![false, false, false, false]]⟩
theorem fail63 : failTest test63 := by decide +kernel
theorem block63 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 0 → B G r 0 3 → B G r 1 3 → False := by
  intro hat htbu hybu
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  obtain ⟨u1,v1,w1,z1⟩ := hybu
  apply forbid hg hr hv test63 ![u0, u1, r 0] _ fail63
  constructor <;> simp [test63,four,three]
  all_goals grind only

-- ay ba tb
def test64 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, false], ![false, true, false, false], ![false, false, true, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail64 : failTest test64 := by decide +kernel
theorem block64 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 1 → D G r 3 2 → D G r 0 3 → False := by
  intro hay hba htb
  apply forbid hg hr hv test64 ![r 0, r 0, r 0] _ fail64
  constructor <;> simp [test64,four,three]
  grind only

-- ay ta yb
def test65 : Plan :=
  ⟨![![false, false, true, false], ![false, false, false, true], ![false, true, false, false], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail65 : failTest test65 := by decide +kernel
theorem block65 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 1 → D G r 0 2 → D G r 1 3 → False := by
  intro hay hta hyb
  apply forbid hg hr hv test65 ![r 0, r 0, r 0] _ fail65
  constructor <;> simp [test65,four,three]
  grind only

-- ay tb yb
def test66 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, true], ![false, true, false, false], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail66 : failTest test66 := by decide +kernel
theorem block66 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 1 → D G r 0 3 → D G r 1 3 → False := by
  intro hay htb hyb
  apply forbid hg hr hv test66 ![r 0, r 0, r 0] _ fail66
  constructor <;> simp [test66,four,three]
  grind only

-- ay tbu yb
def test67 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![false, true, false, false], ![false, false, false, false]],
   ![![true, false, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail67 : failTest test67 := by decide +kernel
theorem block67 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 1 → B G r 0 3 → D G r 1 3 → False := by
  intro hay htbu hyb
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  apply forbid hg hr hv test67 ![u0, r 0, r 0] _ fail67
  constructor <;> simp [test67,four,three]
  all_goals grind only

-- ay tyu yb
def test68 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![false, true, false, false], ![false, false, false, false]],
   ![![true, true, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail68 : failTest test68 := by decide +kernel
theorem block68 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 2 1 → B G r 0 1 → D G r 1 3 → False := by
  intro hay htyu hyb
  obtain ⟨u0,v0,w0,z0⟩ := htyu
  apply forbid hg hr hv test68 ![u0, r 0, r 0] _ fail68
  constructor <;> simp [test68,four,three]
  all_goals grind only

-- tau tbu yb
def test69 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]],
   ![![true, false, true, false], ![true, false, false, true], ![false, false, false, false]]⟩
theorem fail69 : failTest test69 := by decide +kernel
theorem block69 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 0 2 → B G r 0 3 → D G r 1 3 → False := by
  intro htau htbu hyb
  obtain ⟨u0,v0,w0,z0⟩ := htau
  obtain ⟨u1,v1,w1,z1⟩ := htbu
  apply forbid hg hr hv test69 ![u0, u1, r 0] _ fail69
  constructor <;> simp [test69,four,three]
  all_goals grind only

-- tau tbu ybu
def test70 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, false], ![false, false, false, false], ![false, false, false, false]],
   ![![true, false, true, false], ![true, false, false, true], ![false, true, false, true]]⟩
theorem fail70 : failTest test70 := by decide +kernel
theorem block70 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 0 2 → B G r 0 3 → B G r 1 3 → False := by
  intro htau htbu hybu
  obtain ⟨u0,v0,w0,z0⟩ := htau
  obtain ⟨u1,v1,w1,z1⟩ := htbu
  obtain ⟨u2,v2,w2,z2⟩ := hybu
  apply forbid hg hr hv test70 ![u0, u1, u2] _ fail70
  constructor <;> simp [test70,four,three]
  grind only

-- tb ya yb
def test71 : Plan :=
  ⟨![![false, false, false, true], ![false, false, true, true], ![false, false, false, false], ![false, false, false, false]],
   ![![false, false, false, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail71 : failTest test71 := by decide +kernel
theorem block71 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 0 3 → D G r 1 2 → D G r 1 3 → False := by
  intro htb hya hyb
  apply forbid hg hr hv test71 ![r 0, r 0, r 0] _ fail71
  constructor <;> simp [test71,four,three]
  grind only

-- tb ya ybu
def test72 : Plan :=
  ⟨![![false, false, false, true], ![false, false, true, false], ![false, false, false, false], ![false, false, false, false]],
   ![![false, true, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail72 : failTest test72 := by decide +kernel
theorem block72 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 0 3 → D G r 1 2 → B G r 1 3 → False := by
  intro htb hya hybu
  obtain ⟨u0,v0,w0,z0⟩ := hybu
  apply forbid hg hr hv test72 ![u0, r 0, r 0] _ fail72
  constructor <;> simp [test72,four,three]
  all_goals grind only

-- tb yau yb
def test73 : Plan :=
  ⟨![![false, false, false, true], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]],
   ![![false, true, true, false], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail73 : failTest test73 := by decide +kernel
theorem block73 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    D G r 0 3 → B G r 1 2 → D G r 1 3 → False := by
  intro htb hyau hyb
  obtain ⟨u0,v0,w0,z0⟩ := hyau
  apply forbid hg hr hv test73 ![u0, r 0, r 0] _ fail73
  constructor <;> simp [test73,four,three]
  all_goals grind only

-- tbu ya yb
def test74 : Plan :=
  ⟨![![false, false, false, false], ![false, false, true, true], ![false, false, false, false], ![false, false, false, false]],
   ![![true, false, false, true], ![false, false, false, false], ![false, false, false, false]]⟩
theorem fail74 : failTest test74 := by decide +kernel
theorem block74 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 0 3 → D G r 1 2 → D G r 1 3 → False := by
  intro htbu hya hyb
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  apply forbid hg hr hv test74 ![u0, r 0, r 0] _ fail74
  constructor <;> simp [test74,four,three]
  all_goals grind only

-- tbu ya ybu
def test75 : Plan :=
  ⟨![![false, false, false, false], ![false, false, true, false], ![false, false, false, false], ![false, false, false, false]],
   ![![true, false, false, true], ![false, true, false, true], ![false, false, false, false]]⟩
theorem fail75 : failTest test75 := by decide +kernel
theorem block75 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 0 3 → D G r 1 2 → B G r 1 3 → False := by
  intro htbu hya hybu
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  obtain ⟨u1,v1,w1,z1⟩ := hybu
  apply forbid hg hr hv test75 ![u0, u1, r 0] _ fail75
  constructor <;> simp [test75,four,three]
  all_goals grind only

-- tbu yau yb
def test76 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]],
   ![![true, false, false, true], ![false, true, true, false], ![false, false, false, false]]⟩
theorem fail76 : failTest test76 := by decide +kernel
theorem block76 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 0 3 → B G r 1 2 → D G r 1 3 → False := by
  intro htbu hyau hyb
  obtain ⟨u0,v0,w0,z0⟩ := htbu
  obtain ⟨u1,v1,w1,z1⟩ := hyau
  apply forbid hg hr hv test76 ![u0, u1, r 0] _ fail76
  constructor <;> simp [test76,four,three]
  all_goals grind only

-- tyu yau yb
def test77 : Plan :=
  ⟨![![false, false, false, false], ![false, false, false, true], ![false, false, false, false], ![false, false, false, false]],
   ![![true, true, false, false], ![false, true, true, false], ![false, false, false, false]]⟩
theorem fail77 : failTest test77 := by decide +kernel
theorem block77 (hg : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) :
    B G r 0 1 → B G r 1 2 → D G r 1 3 → False := by
  intro htyu hyau hyb
  obtain ⟨u0,v0,w0,z0⟩ := htyu
  obtain ⟨u1,v1,w1,z1⟩ := hyau
  apply forbid hg hr hv test77 ![u0, u1, r 0] _ fail77
  constructor <;> simp [test77,four,three]
  all_goals grind only

/- Cut certificates. If an atom fails there must be an input crossing
each proposed cut. The first subscript indexes the atom in combine,
and the second distinguishes choices of cut. -/

theorem cut0_0 (hr : Function.Injective r) (h : ¬ ((r 0) ∉ ancestors G {(r 1)})) :
    D G r 2 1 ∨ D G r 3 1 ∨ D G r 0 1 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine noAnc hr _ 0 1 (fun p => p = 1) ?_ ?_ ?_
  all_goals simp [four]
  grind only [bswap]
theorem cut0_1 (hr : Function.Injective r) (h : ¬ ((r 0) ∉ ancestors G {(r 1)})) :
    D G r 2 3 ∨ D G r 2 1 ∨ D G r 0 3 ∨ D G r 0 1 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine noAnc hr _ 0 1 (fun p => p = 1 ∨ p = 3) ?_ ?_ ?_
  all_goals simp [four]
  grind only [bswap]
theorem cut0_2 (hr : Function.Injective r) (h : ¬ ((r 0) ∉ ancestors G {(r 1)})) :
    D G r 3 2 ∨ D G r 3 1 ∨ D G r 0 2 ∨ D G r 0 1 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine noAnc hr _ 0 1 (fun p => p = 1 ∨ p = 2) ?_ ?_ ?_
  all_goals simp [four]
  grind only [bswap]
theorem cut0_3 (hr : Function.Injective r) (h : ¬ ((r 0) ∉ ancestors G {(r 1)})) :
    D G r 0 2 ∨ D G r 0 3 ∨ D G r 0 1 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine noAnc hr _ 0 1 (fun p => p = 1 ∨ p = 2 ∨ p = 3) ?_ ?_ ?_
  all_goals simp [four]
  grind only [bswap]
theorem cut1_0 (hr : Function.Injective r) (h : ¬ (DSep G {(r 2)} {(r 0)} {(r 3)})) :
    D G r 2 3 ∨ B G r 2 3 ∨ D G r 2 0 ∨ D G r 0 2 ∨ B G r 0 2 ∨ D G r 1 2 ∨ D G r 1 3 ∨ D G r 1 0 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine separated hr _ 2 0 _ (fun p => p = 0 ∨ p = 2 ∨ p = 3) (fun p => p = 2) ?_ ?_ (by simp only [mem_singleton]; rintro i rfl; exact ⟨3, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut1_1 (hr : Function.Injective r) (h : ¬ (DSep G {(r 2)} {(r 0)} {(r 3)})) :
    D G r 2 0 ∨ D G r 0 2 ∨ B G r 0 2 ∨ D G r 0 3 ∨ B G r 0 3 ∨ D G r 1 2 ∨ D G r 1 3 ∨ D G r 1 0 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine separated hr _ 2 0 _ (fun p => p = 0 ∨ p = 2 ∨ p = 3) (fun p => p = 2 ∨ p = 3) ?_ ?_ (by simp only [mem_singleton]; rintro i rfl; exact ⟨3, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut1_3 (hr : Function.Injective r) (h : ¬ (DSep G {(r 2)} {(r 0)} {(r 3)})) :
    D G r 2 0 ∨ D G r 2 1 ∨ D G r 0 2 ∨ B G r 0 2 ∨ D G r 0 3 ∨ B G r 0 3 ∨ D G r 1 2 ∨ B G r 1 2 ∨ D G r 1 3 ∨ B G r 1 3 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine separated hr _ 2 0 _ (fun p => p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) (fun p => p = 2 ∨ p = 3) ?_ ?_ (by simp only [mem_singleton]; rintro i rfl; exact ⟨3, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut1_4 (hr : Function.Injective r) (h : ¬ (DSep G {(r 2)} {(r 0)} {(r 3)})) :
    D G r 2 3 ∨ B G r 2 3 ∨ D G r 2 0 ∨ D G r 0 2 ∨ B G r 0 2 ∨ D G r 0 1 ∨ B G r 0 1 ∨ D G r 1 3 ∨ B G r 1 3 ∨ D G r 1 0 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine separated hr _ 2 0 _ (fun p => p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) (fun p => p = 1 ∨ p = 2) ?_ ?_ (by simp only [mem_singleton]; rintro i rfl; exact ⟨3, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut1_5 (hr : Function.Injective r) (h : ¬ (DSep G {(r 2)} {(r 0)} {(r 3)})) :
    D G r 2 0 ∨ D G r 0 2 ∨ B G r 0 2 ∨ D G r 0 3 ∨ B G r 0 3 ∨ D G r 0 1 ∨ B G r 0 1 ∨ D G r 1 0 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine separated hr _ 2 0 _ (fun p => p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) (fun p => p = 1 ∨ p = 2 ∨ p = 3) ?_ ?_ (by simp only [mem_singleton]; rintro i rfl; exact ⟨3, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut2_0 (hr : Function.Injective r) (h : ¬ (DSep G {(r 2)} {(r 1)} {(r 3), (r 0)})) :
    D G r 2 3 ∨ B G r 2 3 ∨ D G r 2 0 ∨ D G r 2 1 ∨ B G r 0 2 ∨ D G r 1 2 ∨ B G r 1 2 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine separated hr _ 2 1 _ (fun p => p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) (fun p => p = 2) ?_ ?_ (by simp only [mem_insert, mem_singleton]; rintro i (rfl|rfl); exact ⟨3, by decide, rfl⟩; exact ⟨0, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut2_1 (hr : Function.Injective r) (h : ¬ (DSep G {(r 2)} {(r 1)} {(r 3), (r 0)})) :
    D G r 2 0 ∨ D G r 2 1 ∨ B G r 0 2 ∨ B G r 0 3 ∨ D G r 1 2 ∨ B G r 1 2 ∨ D G r 1 3 ∨ B G r 1 3 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine separated hr _ 2 1 _ (fun p => p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) (fun p => p = 2 ∨ p = 3) ?_ ?_ (by simp only [mem_insert, mem_singleton]; rintro i (rfl|rfl); exact ⟨3, by decide, rfl⟩; exact ⟨0, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut2_2 (hr : Function.Injective r) (h : ¬ (DSep G {(r 2)} {(r 1)} {(r 3), (r 0)})) :
    D G r 2 3 ∨ B G r 2 3 ∨ D G r 2 1 ∨ B G r 0 3 ∨ B G r 0 1 ∨ D G r 1 2 ∨ B G r 1 2 ∨ D G r 1 0 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine separated hr _ 2 1 _ (fun p => p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) (fun p => p = 0 ∨ p = 2) ?_ ?_ (by simp only [mem_insert, mem_singleton]; rintro i (rfl|rfl); exact ⟨3, by decide, rfl⟩; exact ⟨0, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut2_3 (hr : Function.Injective r) (h : ¬ (DSep G {(r 2)} {(r 1)} {(r 3), (r 0)})) :
    D G r 2 1 ∨ B G r 0 1 ∨ D G r 1 2 ∨ B G r 1 2 ∨ D G r 1 3 ∨ B G r 1 3 ∨ D G r 1 0 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine separated hr _ 2 1 _ (fun p => p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) (fun p => p = 0 ∨ p = 2 ∨ p = 3) ?_ ?_ (by simp only [mem_insert, mem_singleton]; rintro i (rfl|rfl); exact ⟨3, by decide, rfl⟩; exact ⟨0, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut3_0 (hr : Function.Injective r) (h : ¬ ((r 0) ∉ ancestors (under G {(r 2)}) {(r 1)})) :
    D G r 3 1 ∨ D G r 0 1 := by
  by_contra! hh
  apply h
  refine noAnc hr _ 0 1 (fun p => p = 1) ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  grind only [bswap]
theorem cut3_1 (hr : Function.Injective r) (h : ¬ ((r 0) ∉ ancestors (under G {(r 2)}) {(r 1)})) :
    D G r 0 3 ∨ D G r 0 1 := by
  by_contra! hh
  apply h
  refine noAnc hr _ 0 1 (fun p => p = 1 ∨ p = 3) ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  grind only [bswap]
theorem cut4_2 (hr : Function.Injective r) (h : ¬ (DSep (under G {(r 0)}) {(r 0)} {(r 2)} ∅)) :
    D G r 2 3 ∨ B G r 2 3 ∨ D G r 2 0 ∨ D G r 3 2 ∨ B G r 0 2 ∨ D G r 1 2 ∨ D G r 1 3 ∨ D G r 1 0 := by
  by_contra! hh
  apply h
  refine separated hr _ 0 2 _ (fun p => p = 0 ∨ p = 2 ∨ p = 3) (fun p => p = 0 ∨ p = 3) ?_ ?_ (by simp) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut5_1 (hr : Function.Injective r) (h : ¬ (DSep (under G {(r 2)}) {(r 2)} {(r 1)} {(r 0)})) :
    B G r 2 3 ∨ D G r 3 2 ∨ B G r 0 2 ∨ D G r 1 2 ∨ B G r 1 2 := by
  by_contra! hh
  apply h
  refine separated hr _ 2 1 _ (fun p => p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) (fun p => p = 2) ?_ ?_ (by simp only [mem_singleton]; rintro i rfl; exact ⟨0, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut6_0 (hr : Function.Injective r) (h : ¬ (DSep G {(r 2)} {(r 3)} {(r 0)})) :
    D G r 2 3 ∨ B G r 2 3 ∨ D G r 2 0 ∨ D G r 3 2 ∨ B G r 0 2 ∨ D G r 1 2 ∨ D G r 1 3 ∨ D G r 1 0 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine separated hr _ 2 3 _ (fun p => p = 0 ∨ p = 2 ∨ p = 3) (fun p => p = 2) ?_ ?_ (by simp only [mem_singleton]; rintro i rfl; exact ⟨0, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut7_0 (hr : Function.Injective r) (h : ¬ ((r 0) ∉ ancestors G {(r 3)})) :
    D G r 2 3 ∨ D G r 0 3 ∨ D G r 1 3 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine noAnc hr _ 0 3 (fun p => p = 3) ?_ ?_ ?_
  all_goals simp [four]
  grind only [bswap]
theorem cut8_0 (hr : Function.Injective r) (h : ¬ ((r 2) ∉ ancestors G {(r 3)})) :
    D G r 2 3 ∨ D G r 0 3 ∨ D G r 1 3 := by
  by_contra! hh
  apply h
  rw [← under_empty G]
  refine noAnc hr _ 2 3 (fun p => p = 3) ?_ ?_ ?_
  all_goals simp [four]
  grind only [bswap]
theorem cut9_0 (hr : Function.Injective r) (h : ¬ (DSep (under G {(r 0)}) {(r 0)} {(r 2)} {(r 3)})) :
    D G r 2 0 ∨ B G r 0 2 ∨ B G r 0 3 ∨ D G r 1 2 ∨ D G r 1 3 ∨ D G r 1 0 := by
  by_contra! hh
  apply h
  refine separated hr _ 0 2 _ (fun p => p = 0 ∨ p = 2 ∨ p = 3) (fun p => p = 0) ?_ ?_ (by simp only [mem_singleton]; rintro i rfl; exact ⟨3, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut9_1 (hr : Function.Injective r) (h : ¬ (DSep (under G {(r 0)}) {(r 0)} {(r 2)} {(r 3)})) :
    D G r 2 3 ∨ B G r 2 3 ∨ D G r 2 0 ∨ B G r 0 2 ∨ D G r 1 2 ∨ D G r 1 3 ∨ D G r 1 0 := by
  by_contra! hh
  apply h
  refine separated hr _ 0 2 _ (fun p => p = 0 ∨ p = 2 ∨ p = 3) (fun p => p = 0 ∨ p = 3) ?_ ?_ (by simp only [mem_singleton]; rintro i rfl; exact ⟨3, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut10_0 (hr : Function.Injective r) (h : ¬ (DSep (under G {(r 2)}) {(r 2)} {(r 1)} {(r 0), (r 3)})) :
    B G r 2 3 ∨ B G r 0 2 ∨ D G r 1 2 ∨ B G r 1 2 := by
  by_contra! hh
  apply h
  refine separated hr _ 2 1 _ (fun p => p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) (fun p => p = 2) ?_ ?_ (by simp only [mem_insert, mem_singleton]; rintro i (rfl|rfl); exact ⟨0, by decide, rfl⟩; exact ⟨3, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]
theorem cut10_1 (hr : Function.Injective r) (h : ¬ (DSep (under G {(r 2)}) {(r 2)} {(r 1)} {(r 0), (r 3)})) :
    B G r 0 2 ∨ B G r 0 3 ∨ D G r 1 2 ∨ B G r 1 2 ∨ D G r 1 3 ∨ B G r 1 3 := by
  by_contra! hh
  apply h
  refine separated hr _ 2 1 _ (fun p => p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) (fun p => p = 2 ∨ p = 3) ?_ ?_ (by simp only [mem_insert, mem_singleton]; rintro i (rfl|rfl); exact ⟨0, by decide, rfl⟩; exact ⟨3, by decide, rfl⟩) ?_ ?_ ?_ ?_ ?_
  all_goals simp [four, hr.eq_iff]
  all_goals grind only [bswap]

/- Propositional combination of the cut certificates and obstructions.
The variables x0 through x10 are the graphical atoms (including
the negations on ancestry), in order of first occurrence in C.
Each branch either excludes an obstruction or establishes enough
atoms for one of the disjuncts. -/

theorem combine (ty ta tb yt ya yb atD ay ab _bt byD ba tyu tau tbu yau ybu abu : Prop)
    (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : Prop)
    (c0_0 : ¬ x0 → ay ∨ byD ∨ ty)
    (c0_1 : ¬ x0 → ab ∨ ay ∨ tb ∨ ty)
    (c0_2 : ¬ x0 → ba ∨ byD ∨ ta ∨ ty)
    (c0_3 : ¬ x0 → ta ∨ tb ∨ ty)
    (c1_0 : ¬ x1 → ab ∨ abu ∨ atD ∨ ta ∨ tau ∨ ya ∨ yb ∨ yt)
    (c1_1 : ¬ x1 → atD ∨ ta ∨ tau ∨ tb ∨ tbu ∨ ya ∨ yb ∨ yt)
    (c1_3 : ¬ x1 → atD ∨ ay ∨ ta ∨ tau ∨ tb ∨ tbu ∨ ya ∨ yau ∨ yb ∨ ybu)
    (c1_4 : ¬ x1 → ab ∨ abu ∨ atD ∨ ta ∨ tau ∨ ty ∨ tyu ∨ yb ∨ ybu ∨ yt)
    (c1_5 : ¬ x1 → atD ∨ ta ∨ tau ∨ tb ∨ tbu ∨ ty ∨ tyu ∨ yt)
    (c2_0 : ¬ x2 → ab ∨ abu ∨ atD ∨ ay ∨ tau ∨ ya ∨ yau)
    (c2_1 : ¬ x2 → atD ∨ ay ∨ tau ∨ tbu ∨ ya ∨ yau ∨ yb ∨ ybu)
    (c2_2 : ¬ x2 → ab ∨ abu ∨ ay ∨ tbu ∨ tyu ∨ ya ∨ yau ∨ yt)
    (c2_3 : ¬ x2 → ay ∨ tyu ∨ ya ∨ yau ∨ yb ∨ ybu ∨ yt)
    (c3_0 : ¬ x3 → byD ∨ ty)
    (c3_1 : ¬ x3 → tb ∨ ty)
    (c4_2 : ¬ x4 → ab ∨ abu ∨ atD ∨ ba ∨ tau ∨ ya ∨ yb ∨ yt)
    (c5_1 : ¬ x5 → abu ∨ ba ∨ tau ∨ ya ∨ yau)
    (c6_0 : ¬ x6 → ab ∨ abu ∨ atD ∨ ba ∨ tau ∨ ya ∨ yb ∨ yt)
    (c7_0 : ¬ x7 → ab ∨ tb ∨ yb)
    (c8_0 : ¬ x8 → ab ∨ tb ∨ yb)
    (c9_0 : ¬ x9 → atD ∨ tau ∨ tbu ∨ ya ∨ yb ∨ yt)
    (c9_1 : ¬ x9 → ab ∨ abu ∨ atD ∨ tau ∨ ya ∨ yb ∨ yt)
    (c10_0 : ¬ x10 → abu ∨ tau ∨ ya ∨ yau)
    (c10_1 : ¬ x10 → tau ∨ tbu ∨ ya ∨ yau ∨ yb ∨ ybu)
    (f0 : ty → False)
    (f1 : atD → ay → False)
    (f2 : atD → tyu → False)
    (f3 : atD → ya → False)
    (f4 : atD → yau → False)
    (f5 : atD → yt → False)
    (f6 : ay → tau → False)
    (f7 : ay → yt → False)
    (f8 : byD → tb → False)
    (f9 : ta → ya → False)
    (f10 : ta → yau → False)
    (f11 : tau → tyu → False)
    (f12 : tau → ya → False)
    (f13 : tau → yau → False)
    (f14 : tau → yt → False)
    (f15 : tyu → ya → False)
    (f16 : ya → yt → False)
    (f17 : yau → yt → False)
    (f18 : ab → atD → yb → False)
    (f19 : ab → atD → ybu → False)
    (f20 : ab → ay → ta → False)
    (f21 : ab → ay → tb → False)
    (f22 : ab → ay → tbu → False)
    (f23 : ab → byD → ta → False)
    (f24 : ab → ta → yb → False)
    (f25 : ab → ta → ybu → False)
    (f26 : ab → tau → yb → False)
    (f27 : ab → tau → ybu → False)
    (f28 : ab → tb → ya → False)
    (f29 : ab → tb → yau → False)
    (f30 : ab → tb → yb → False)
    (f31 : ab → tb → ybu → False)
    (f32 : ab → tbu → tyu → False)
    (f33 : ab → tbu → ya → False)
    (f34 : ab → tbu → yau → False)
    (f35 : ab → tbu → yb → False)
    (f36 : ab → tbu → ybu → False)
    (f37 : ab → tbu → yt → False)
    (f38 : ab → tyu → yb → False)
    (f39 : ab → yb → yt → False)
    (f40 : ab → ybu → yt → False)
    (f41 : abu → atD → yb → False)
    (f42 : abu → atD → ybu → False)
    (f43 : abu → ay → tb → False)
    (f44 : abu → ay → tbu → False)
    (f45 : abu → ta → yb → False)
    (f46 : abu → ta → ybu → False)
    (f47 : abu → tau → yb → False)
    (f48 : abu → tau → ybu → False)
    (f49 : abu → tb → ya → False)
    (f50 : abu → tb → yau → False)
    (f51 : abu → tb → yb → False)
    (f52 : abu → tb → ybu → False)
    (f53 : abu → tbu → tyu → False)
    (f54 : abu → tbu → ya → False)
    (f55 : abu → tbu → yau → False)
    (f56 : abu → tbu → yb → False)
    (f57 : abu → tbu → ybu → False)
    (f58 : abu → tbu → yt → False)
    (f59 : abu → tyu → yb → False)
    (f60 : abu → yb → yt → False)
    (f61 : abu → ybu → yt → False)
    (f62 : atD → tbu → yb → False)
    (f63 : atD → tbu → ybu → False)
    (f64 : ay → ba → tb → False)
    (f65 : ay → ta → yb → False)
    (f66 : ay → tb → yb → False)
    (f67 : ay → tbu → yb → False)
    (f68 : ay → tyu → yb → False)
    (f69 : tau → tbu → yb → False)
    (f70 : tau → tbu → ybu → False)
    (f71 : tb → ya → yb → False)
    (f72 : tb → ya → ybu → False)
    (f73 : tb → yau → yb → False)
    (f74 : tbu → ya → yb → False)
    (f75 : tbu → ya → ybu → False)
    (f76 : tbu → yau → yb → False)
    (f77 : tyu → yau → yb → False)
    : (x0 ∧ (x1 ∨ x2)) ∨ (x3 ∧ x4 ∧ x5 ∧ x6) ∨ (x3 ∧ x7 ∧ x8 ∧ x9 ∧ x10) := by
  by_contra h
  have f78 : x0 → x1 → False := fun a b => h (.inl ⟨a,.inl b⟩)
  have f79 : x0 → x2 → False := fun a b => h (.inl ⟨a,.inr b⟩)
  have f80 : x3 → x4 → x5 → x6 → False := fun a b c d => h (.inr (.inl ⟨a,b,c,d⟩))
  have f81 : x3 → x7 → x8 → x9 → x10 → False := fun a b c d e => h (.inr (.inr ⟨a,b,c,d,e⟩))
  exact
    let hty : ¬ ty := fun g => f0 g
    Classical.byCases (p := yb) (fun hyb =>
      Classical.byCases (p := ab) (fun hab =>
        let hat : ¬ atD := fun g => f18 hab g hyb
        let hta : ¬ ta := fun g => f24 hab g hyb
        let htau : ¬ tau := fun g => f26 hab g hyb
        let htb : ¬ tb := fun g => f30 hab g hyb
        let htbu : ¬ tbu := fun g => f35 hab g hyb
        let htyu : ¬ tyu := fun g => f38 hab g hyb
        let hyt : ¬ yt := fun g => f39 hab hyb g
        let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_3 g) (fun v => False.elim (hta v)) (fun l2 => Or.elim l2 (fun v => False.elim (htb v)) (fun l3 => False.elim (hty l3))))
        let hx1 : ¬ x1 := fun g => f78 hx0 g
        Or.elim (c1_5 hx1) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hta v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (htb v)) (fun l5 => Or.elim l5 (fun v => False.elim (htbu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hty v)) (fun l7 => Or.elim l7 (fun v => False.elim (htyu v)) (fun l8 => hyt l8)))))))) (fun hab =>
        Classical.byCases (p := abu) (fun habu =>
          let hat : ¬ atD := fun g => f41 habu g hyb
          let hta : ¬ ta := fun g => f45 habu g hyb
          let htau : ¬ tau := fun g => f47 habu g hyb
          let htb : ¬ tb := fun g => f51 habu g hyb
          let htbu : ¬ tbu := fun g => f56 habu g hyb
          let htyu : ¬ tyu := fun g => f59 habu g hyb
          let hyt : ¬ yt := fun g => f60 habu hyb g
          let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_3 g) (fun v => False.elim (hta v)) (fun l2 => Or.elim l2 (fun v => False.elim (htb v)) (fun l3 => False.elim (hty l3))))
          let hx1 : ¬ x1 := fun g => f78 hx0 g
          Or.elim (c1_5 hx1) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hta v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (htb v)) (fun l5 => Or.elim l5 (fun v => False.elim (htbu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hty v)) (fun l7 => Or.elim l7 (fun v => False.elim (htyu v)) (fun l8 => hyt l8)))))))) (fun habu =>
          Classical.byCases (p := ay) (fun hay =>
            let hat : ¬ atD := fun g => f1 g hay
            let htau : ¬ tau := fun g => f6 hay g
            let hyt : ¬ yt := fun g => f7 hay g
            let hta : ¬ ta := fun g => f65 hay g hyb
            let htb : ¬ tb := fun g => f66 hay g hyb
            let htbu : ¬ tbu := fun g => f67 hay g hyb
            let htyu : ¬ tyu := fun g => f68 hay g hyb
            let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_3 g) (fun v => False.elim (hta v)) (fun l2 => Or.elim l2 (fun v => False.elim (htb v)) (fun l3 => False.elim (hty l3))))
            let hx1 : ¬ x1 := fun g => f78 hx0 g
            Or.elim (c1_5 hx1) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hta v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (htb v)) (fun l5 => Or.elim l5 (fun v => False.elim (htbu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hty v)) (fun l7 => Or.elim l7 (fun v => False.elim (htyu v)) (fun l8 => hyt l8)))))))) (fun hay =>
            Classical.byCases (p := ya) (fun hya =>
              let hat : ¬ atD := fun g => f3 g hya
              let hta : ¬ ta := fun g => f9 g hya
              let htau : ¬ tau := fun g => f12 g hya
              let htyu : ¬ tyu := fun g => f15 g hya
              let hyt : ¬ yt := fun g => f16 hya g
              let htb : ¬ tb := fun g => f71 g hya hyb
              let htbu : ¬ tbu := fun g => f74 g hya hyb
              let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_1 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htb v)) (fun l4 => False.elim (hty l4)))))
              let hx1 : ¬ x1 := fun g => f78 hx0 g
              Or.elim (c1_5 hx1) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hta v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (htb v)) (fun l5 => Or.elim l5 (fun v => False.elim (htbu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hty v)) (fun l7 => Or.elim l7 (fun v => False.elim (htyu v)) (fun l8 => hyt l8)))))))) (fun hya =>
              Classical.byCases (p := yau) (fun hyau =>
                let hat : ¬ atD := fun g => f4 g hyau
                let hta : ¬ ta := fun g => f10 g hyau
                let htau : ¬ tau := fun g => f13 g hyau
                let hyt : ¬ yt := fun g => f17 hyau g
                let htb : ¬ tb := fun g => f73 g hyau hyb
                let htbu : ¬ tbu := fun g => f76 g hyau hyb
                let htyu : ¬ tyu := fun g => f77 g hyau hyb
                let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_1 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htb v)) (fun l4 => False.elim (hty l4)))))
                let hx1 : ¬ x1 := fun g => f78 hx0 g
                Or.elim (c1_5 hx1) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hta v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (htb v)) (fun l5 => Or.elim l5 (fun v => False.elim (htbu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hty v)) (fun l7 => Or.elim l7 (fun v => False.elim (htyu v)) (fun l8 => hyt l8)))))))) (fun hyau =>
                Classical.byCases (p := tau) (fun htau =>
                  let htyu : ¬ tyu := fun g => f11 htau g
                  let hyt : ¬ yt := fun g => f14 htau g
                  let htbu : ¬ tbu := fun g => f69 htau g hyb
                  let hx2 : x2 := Classical.byContradiction (fun g => Or.elim (c2_2 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hay v)) (fun l4 => Or.elim l4 (fun v => False.elim (htbu v)) (fun l5 => Or.elim l5 (fun v => False.elim (htyu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyau v)) (fun l8 => False.elim (hyt l8)))))))))
                  let hx0 : ¬ x0 := fun g => f79 g hx2
                  let hby : byD := Or.elim (c0_0 hx0) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 id (fun l3 => False.elim (hty l3)))
                  let htb : ¬ tb := fun g => f8 hby g
                  Or.elim (c0_1 hx0) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htb v)) (fun l4 => hty l4)))) (fun htau =>
                  Classical.byCases (p := atD) (fun hat =>
                    let htyu : ¬ tyu := fun g => f2 hat g
                    let hyt : ¬ yt := fun g => f5 hat g
                    let htbu : ¬ tbu := fun g => f62 hat g hyb
                    let hx2 : x2 := Classical.byContradiction (fun g => Or.elim (c2_2 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hay v)) (fun l4 => Or.elim l4 (fun v => False.elim (htbu v)) (fun l5 => Or.elim l5 (fun v => False.elim (htyu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyau v)) (fun l8 => False.elim (hyt l8)))))))))
                    let hx0 : ¬ x0 := fun g => f79 g hx2
                    let hby : byD := Or.elim (c0_0 hx0) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 id (fun l3 => False.elim (hty l3)))
                    let htb : ¬ tb := fun g => f8 hby g
                    Or.elim (c0_1 hx0) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htb v)) (fun l4 => hty l4)))) (fun hat =>
                    let hx2 : x2 := Classical.byContradiction (fun g => Or.elim (c2_0 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (hay v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => False.elim (hyau l7))))))))
                    let hx0 : ¬ x0 := fun g => f79 g hx2
                    let hby : byD := Or.elim (c0_0 hx0) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 id (fun l3 => False.elim (hty l3)))
                    let htb : ¬ tb := fun g => f8 hby g
                    Or.elim (c0_1 hx0) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htb v)) (fun l4 => hty l4))))))))))) (fun hyb =>
      Classical.byCases (p := tb) (fun htb =>
        let hby : ¬ byD := fun g => f8 g htb
        let hx3 : x3 := Classical.byContradiction (fun g => Or.elim (c3_0 g) (fun v => False.elim (hby v)) (fun l2 => False.elim (hty l2)))
        Classical.byCases (p := ya) (fun hya =>
          let hat : ¬ atD := fun g => f3 g hya
          let hta : ¬ ta := fun g => f9 g hya
          let htau : ¬ tau := fun g => f12 g hya
          let htyu : ¬ tyu := fun g => f15 g hya
          let hyt : ¬ yt := fun g => f16 hya g
          let hab : ¬ ab := fun g => f28 g htb hya
          let habu : ¬ abu := fun g => f49 g htb hya
          let hybu : ¬ ybu := fun g => f72 htb hya g
          let hx1 : x1 := Classical.byContradiction (fun g => Or.elim (c1_4 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (hta v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hty v)) (fun l7 => Or.elim l7 (fun v => False.elim (htyu v)) (fun l8 => Or.elim l8 (fun v => False.elim (hyb v)) (fun l9 => Or.elim l9 (fun v => False.elim (hybu v)) (fun l10 => False.elim (hyt l10)))))))))))
          let hx0 : ¬ x0 := fun g => f78 g hx1
          let hay : ay := Or.elim (c0_0 hx0) id (fun l2 => Or.elim l2 (fun v => False.elim (hby v)) (fun l3 => False.elim (hty l3)))
          let hba : ¬ ba := fun g => f64 hay g htb
          Or.elim (c0_2 hx0) (fun v => False.elim (hba v)) (fun l2 => Or.elim l2 (fun v => False.elim (hby v)) (fun l3 => Or.elim l3 (fun v => False.elim (hta v)) (fun l4 => hty l4)))) (fun hya =>
          Classical.byCases (p := ay) (fun hay =>
            let hat : ¬ atD := fun g => f1 g hay
            let htau : ¬ tau := fun g => f6 hay g
            let hyt : ¬ yt := fun g => f7 hay g
            let hab : ¬ ab := fun g => f21 g hay htb
            let habu : ¬ abu := fun g => f43 g hay htb
            let hba : ¬ ba := fun g => f64 hay g htb
            let hx4 : x4 := Classical.byContradiction (fun g => Or.elim (c4_2 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (hba v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyb v)) (fun l8 => False.elim (hyt l8)))))))))
            let hx6 : x6 := Classical.byContradiction (fun g => Or.elim (c6_0 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (hba v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyb v)) (fun l8 => False.elim (hyt l8)))))))))
            let hx5 : ¬ x5 := fun g => f80 hx3 hx4 g hx6
            let hyau : yau := Or.elim (c5_1 hx5) (fun v => False.elim (habu v)) (fun l2 => Or.elim l2 (fun v => False.elim (hba v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (hya v)) (fun l5 => l5))))
            let hta : ¬ ta := fun g => f10 g hyau
            let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_2 g) (fun v => False.elim (hba v)) (fun l2 => Or.elim l2 (fun v => False.elim (hby v)) (fun l3 => Or.elim l3 (fun v => False.elim (hta v)) (fun l4 => False.elim (hty l4)))))
            let hx1 : ¬ x1 := fun g => f78 hx0 g
            Or.elim (c1_0 hx1) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (hta v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyb v)) (fun l8 => hyt l8)))))))) (fun hay =>
            let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_0 g) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 (fun v => False.elim (hby v)) (fun l3 => False.elim (hty l3))))
            let hx1 : ¬ x1 := fun g => f78 hx0 g
            let hx2 : ¬ x2 := fun g => f79 hx0 g
            Classical.byCases (p := yau) (fun hyau =>
              let hat : ¬ atD := fun g => f4 g hyau
              let hta : ¬ ta := fun g => f10 g hyau
              let htau : ¬ tau := fun g => f13 g hyau
              let hyt : ¬ yt := fun g => f17 hyau g
              let hab : ¬ ab := fun g => f29 g htb hyau
              let habu : ¬ abu := fun g => f50 g htb hyau
              Or.elim (c1_0 hx1) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (hta v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyb v)) (fun l8 => hyt l8)))))))) (fun hyau =>
              Classical.byCases (p := ybu) (fun hybu =>
                let hab : ¬ ab := fun g => f31 g htb hybu
                let habu : ¬ abu := fun g => f52 g htb hybu
                Classical.byCases (p := tau) (fun htau =>
                  let htyu : ¬ tyu := fun g => f11 htau g
                  let hyt : ¬ yt := fun g => f14 htau g
                  let htbu : ¬ tbu := fun g => f70 htau g hybu
                  Or.elim (c2_2 hx2) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hay v)) (fun l4 => Or.elim l4 (fun v => False.elim (htbu v)) (fun l5 => Or.elim l5 (fun v => False.elim (htyu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyau v)) (fun l8 => hyt l8)))))))) (fun htau =>
                  let hat : atD := Or.elim (c2_0 hx2) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 id (fun l4 => Or.elim l4 (fun v => False.elim (hay v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => False.elim (hyau l7)))))))
                  let htyu : ¬ tyu := fun g => f2 hat g
                  let hyt : ¬ yt := fun g => f5 hat g
                  let htbu : ¬ tbu := fun g => f63 hat g hybu
                  Or.elim (c2_2 hx2) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hay v)) (fun l4 => Or.elim l4 (fun v => False.elim (htbu v)) (fun l5 => Or.elim l5 (fun v => False.elim (htyu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyau v)) (fun l8 => hyt l8))))))))) (fun hybu =>
                Classical.byCases (p := yt) (fun hyt =>
                  let hat : ¬ atD := fun g => f5 g hyt
                  let htau : ¬ tau := fun g => f14 g hyt
                  let htbu : tbu := Or.elim (c2_1 hx2) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 id (fun l5 => Or.elim l5 (fun v => False.elim (hya v)) (fun l6 => Or.elim l6 (fun v => False.elim (hyau v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyb v)) (fun l8 => False.elim (hybu l8))))))))
                  let hab : ¬ ab := fun g => f37 g htbu hyt
                  let habu : ¬ abu := fun g => f58 g htbu hyt
                  Or.elim (c2_0 hx2) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (hay v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => hyau l7))))))) (fun hyt =>
                  let htyu : tyu := Or.elim (c2_3 hx2) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 id (fun l3 => Or.elim l3 (fun v => False.elim (hya v)) (fun l4 => Or.elim l4 (fun v => False.elim (hyau v)) (fun l5 => Or.elim l5 (fun v => False.elim (hyb v)) (fun l6 => Or.elim l6 (fun v => False.elim (hybu v)) (fun l7 => False.elim (hyt l7)))))))
                  let hat : ¬ atD := fun g => f2 g htyu
                  let htau : ¬ tau := fun g => f11 g htyu
                  let htbu : tbu := Or.elim (c2_1 hx2) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 id (fun l5 => Or.elim l5 (fun v => False.elim (hya v)) (fun l6 => Or.elim l6 (fun v => False.elim (hyau v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyb v)) (fun l8 => False.elim (hybu l8))))))))
                  let hab : ¬ ab := fun g => f32 g htbu htyu
                  let habu : ¬ abu := fun g => f53 g htbu htyu
                  Or.elim (c2_0 hx2) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (hay v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => hyau l7)))))))))))) (fun htb =>
        let hx3 : x3 := Classical.byContradiction (fun g => Or.elim (c3_1 g) (fun v => False.elim (htb v)) (fun l2 => False.elim (hty l2)))
        Classical.byCases (p := ab) (fun hab =>
          Classical.byCases (p := tbu) (fun htbu =>
            let hay : ¬ ay := fun g => f22 hab g htbu
            let htyu : ¬ tyu := fun g => f32 hab htbu g
            let hya : ¬ ya := fun g => f33 hab htbu g
            let hyau : ¬ yau := fun g => f34 hab htbu g
            let hybu : ¬ ybu := fun g => f36 hab htbu g
            let hyt : ¬ yt := fun g => f37 hab htbu g
            let hx2 : x2 := Classical.byContradiction (fun g => Or.elim (c2_3 g) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 (fun v => False.elim (htyu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hya v)) (fun l4 => Or.elim l4 (fun v => False.elim (hyau v)) (fun l5 => Or.elim l5 (fun v => False.elim (hyb v)) (fun l6 => Or.elim l6 (fun v => False.elim (hybu v)) (fun l7 => False.elim (hyt l7))))))))
            let hx0 : ¬ x0 := fun g => f79 g hx2
            let hby : byD := Or.elim (c0_0 hx0) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 id (fun l3 => False.elim (hty l3)))
            let hta : ¬ ta := fun g => f23 hab hby g
            Or.elim (c0_3 hx0) (fun v => False.elim (hta v)) (fun l2 => Or.elim l2 (fun v => False.elim (htb v)) (fun l3 => hty l3))) (fun htbu =>
            Classical.byCases (p := ta) (fun hta =>
              let hya : ¬ ya := fun g => f9 hta g
              let hyau : ¬ yau := fun g => f10 hta g
              let hay : ¬ ay := fun g => f20 hab g hta
              let hby : ¬ byD := fun g => f23 hab g hta
              let hybu : ¬ ybu := fun g => f25 hab hta g
              let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_0 g) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 (fun v => False.elim (hby v)) (fun l3 => False.elim (hty l3))))
              let hx2 : ¬ x2 := fun g => f79 hx0 g
              Classical.byCases (p := tau) (fun htau =>
                let htyu : ¬ tyu := fun g => f11 htau g
                let hyt : ¬ yt := fun g => f14 htau g
                Or.elim (c2_3 hx2) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 (fun v => False.elim (htyu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hya v)) (fun l4 => Or.elim l4 (fun v => False.elim (hyau v)) (fun l5 => Or.elim l5 (fun v => False.elim (hyb v)) (fun l6 => Or.elim l6 (fun v => False.elim (hybu v)) (fun l7 => hyt l7))))))) (fun htau =>
                let hat : atD := Or.elim (c2_1 hx2) id (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (htbu v)) (fun l5 => Or.elim l5 (fun v => False.elim (hya v)) (fun l6 => Or.elim l6 (fun v => False.elim (hyau v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyb v)) (fun l8 => False.elim (hybu l8))))))))
                let htyu : ¬ tyu := fun g => f2 hat g
                let hyt : ¬ yt := fun g => f5 hat g
                Or.elim (c2_3 hx2) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 (fun v => False.elim (htyu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hya v)) (fun l4 => Or.elim l4 (fun v => False.elim (hyau v)) (fun l5 => Or.elim l5 (fun v => False.elim (hyb v)) (fun l6 => Or.elim l6 (fun v => False.elim (hybu v)) (fun l7 => hyt l7)))))))) (fun hta =>
              let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_3 g) (fun v => False.elim (hta v)) (fun l2 => Or.elim l2 (fun v => False.elim (htb v)) (fun l3 => False.elim (hty l3))))
              let hx1 : ¬ x1 := fun g => f78 hx0 g
              let hx2 : ¬ x2 := fun g => f79 hx0 g
              Classical.byCases (p := tau) (fun htau =>
                let hay : ¬ ay := fun g => f6 g htau
                let htyu : ¬ tyu := fun g => f11 htau g
                let hya : ¬ ya := fun g => f12 htau g
                let hyau : ¬ yau := fun g => f13 htau g
                let hyt : ¬ yt := fun g => f14 htau g
                let hybu : ¬ ybu := fun g => f27 hab htau g
                Or.elim (c2_3 hx2) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 (fun v => False.elim (htyu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hya v)) (fun l4 => Or.elim l4 (fun v => False.elim (hyau v)) (fun l5 => Or.elim l5 (fun v => False.elim (hyb v)) (fun l6 => Or.elim l6 (fun v => False.elim (hybu v)) (fun l7 => hyt l7))))))) (fun htau =>
                Classical.byCases (p := atD) (fun hat =>
                  let hay : ¬ ay := fun g => f1 hat g
                  let htyu : ¬ tyu := fun g => f2 hat g
                  let hya : ¬ ya := fun g => f3 hat g
                  let hyau : ¬ yau := fun g => f4 hat g
                  let hyt : ¬ yt := fun g => f5 hat g
                  let hybu : ¬ ybu := fun g => f19 hab hat g
                  Or.elim (c2_3 hx2) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 (fun v => False.elim (htyu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hya v)) (fun l4 => Or.elim l4 (fun v => False.elim (hyau v)) (fun l5 => Or.elim l5 (fun v => False.elim (hyb v)) (fun l6 => Or.elim l6 (fun v => False.elim (hybu v)) (fun l7 => hyt l7))))))) (fun hat =>
                  Classical.byCases (p := yt) (fun hyt =>
                    let hay : ¬ ay := fun g => f7 g hyt
                    let hya : ¬ ya := fun g => f16 g hyt
                    let hyau : ¬ yau := fun g => f17 g hyt
                    let hybu : ¬ ybu := fun g => f40 hab g hyt
                    Or.elim (c1_3 hx1) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (hta v)) (fun l4 => Or.elim l4 (fun v => False.elim (htau v)) (fun l5 => Or.elim l5 (fun v => False.elim (htb v)) (fun l6 => Or.elim l6 (fun v => False.elim (htbu v)) (fun l7 => Or.elim l7 (fun v => False.elim (hya v)) (fun l8 => Or.elim l8 (fun v => False.elim (hyau v)) (fun l9 => Or.elim l9 (fun v => False.elim (hyb v)) (fun l10 => hybu l10)))))))))) (fun hyt =>
                    let hya : ya := Or.elim (c1_1 hx1) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hta v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (htb v)) (fun l5 => Or.elim l5 (fun v => False.elim (htbu v)) (fun l6 => Or.elim l6 id (fun l7 => Or.elim l7 (fun v => False.elim (hyb v)) (fun l8 => False.elim (hyt l8))))))))
                    let htyu : ¬ tyu := fun g => f15 g hya
                    Or.elim (c1_5 hx1) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hta v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (htb v)) (fun l5 => Or.elim l5 (fun v => False.elim (htbu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hty v)) (fun l7 => Or.elim l7 (fun v => False.elim (htyu v)) (fun l8 => hyt l8))))))))))))) (fun hab =>
          let hx7 : x7 := Classical.byContradiction (fun g => Or.elim (c7_0 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (htb v)) (fun l3 => False.elim (hyb l3))))
          let hx8 : x8 := Classical.byContradiction (fun g => Or.elim (c8_0 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (htb v)) (fun l3 => False.elim (hyb l3))))
          Classical.byCases (p := ya) (fun hya =>
            let hat : ¬ atD := fun g => f3 g hya
            let hta : ¬ ta := fun g => f9 g hya
            let htau : ¬ tau := fun g => f12 g hya
            let htyu : ¬ tyu := fun g => f15 g hya
            let hyt : ¬ yt := fun g => f16 hya g
            let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_3 g) (fun v => False.elim (hta v)) (fun l2 => Or.elim l2 (fun v => False.elim (htb v)) (fun l3 => False.elim (hty l3))))
            let hx1 : ¬ x1 := fun g => f78 hx0 g
            let htbu : tbu := Or.elim (c1_5 hx1) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hta v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (htb v)) (fun l5 => Or.elim l5 id (fun l6 => Or.elim l6 (fun v => False.elim (hty v)) (fun l7 => Or.elim l7 (fun v => False.elim (htyu v)) (fun l8 => False.elim (hyt l8))))))))
            let habu : ¬ abu := fun g => f54 g htbu hya
            let hybu : ¬ ybu := fun g => f75 htbu hya g
            Or.elim (c1_4 hx1) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (hta v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hty v)) (fun l7 => Or.elim l7 (fun v => False.elim (htyu v)) (fun l8 => Or.elim l8 (fun v => False.elim (hyb v)) (fun l9 => Or.elim l9 (fun v => False.elim (hybu v)) (fun l10 => hyt l10)))))))))) (fun hya =>
            Classical.byCases (p := tau) (fun htau =>
              let hay : ¬ ay := fun g => f6 g htau
              let htyu : ¬ tyu := fun g => f11 htau g
              let hyau : ¬ yau := fun g => f13 htau g
              let hyt : ¬ yt := fun g => f14 htau g
              let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_1 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htb v)) (fun l4 => False.elim (hty l4)))))
              let hx2 : ¬ x2 := fun g => f79 hx0 g
              let hybu : ybu := Or.elim (c2_3 hx2) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 (fun v => False.elim (htyu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hya v)) (fun l4 => Or.elim l4 (fun v => False.elim (hyau v)) (fun l5 => Or.elim l5 (fun v => False.elim (hyb v)) (fun l6 => Or.elim l6 id (fun l7 => False.elim (hyt l7)))))))
              let habu : ¬ abu := fun g => f48 g htau hybu
              let htbu : ¬ tbu := fun g => f70 htau g hybu
              Or.elim (c2_2 hx2) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hay v)) (fun l4 => Or.elim l4 (fun v => False.elim (htbu v)) (fun l5 => Or.elim l5 (fun v => False.elim (htyu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyau v)) (fun l8 => hyt l8)))))))) (fun htau =>
              Classical.byCases (p := atD) (fun hat =>
                let hay : ¬ ay := fun g => f1 hat g
                let htyu : ¬ tyu := fun g => f2 hat g
                let hyau : ¬ yau := fun g => f4 hat g
                let hyt : ¬ yt := fun g => f5 hat g
                let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_1 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htb v)) (fun l4 => False.elim (hty l4)))))
                let hx2 : ¬ x2 := fun g => f79 hx0 g
                let hybu : ybu := Or.elim (c2_3 hx2) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 (fun v => False.elim (htyu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hya v)) (fun l4 => Or.elim l4 (fun v => False.elim (hyau v)) (fun l5 => Or.elim l5 (fun v => False.elim (hyb v)) (fun l6 => Or.elim l6 id (fun l7 => False.elim (hyt l7)))))))
                let habu : ¬ abu := fun g => f42 g hat hybu
                let htbu : ¬ tbu := fun g => f63 hat g hybu
                Or.elim (c2_2 hx2) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hay v)) (fun l4 => Or.elim l4 (fun v => False.elim (htbu v)) (fun l5 => Or.elim l5 (fun v => False.elim (htyu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyau v)) (fun l8 => hyt l8)))))))) (fun hat =>
                Classical.byCases (p := abu) (fun habu =>
                  Classical.byCases (p := tbu) (fun htbu =>
                    let hay : ¬ ay := fun g => f44 habu g htbu
                    let htyu : ¬ tyu := fun g => f53 habu htbu g
                    let hyau : ¬ yau := fun g => f55 habu htbu g
                    let hybu : ¬ ybu := fun g => f57 habu htbu g
                    let hyt : ¬ yt := fun g => f58 habu htbu g
                    let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_1 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htb v)) (fun l4 => False.elim (hty l4)))))
                    let hx2 : ¬ x2 := fun g => f79 hx0 g
                    Or.elim (c2_3 hx2) (fun v => False.elim (hay v)) (fun l2 => Or.elim l2 (fun v => False.elim (htyu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hya v)) (fun l4 => Or.elim l4 (fun v => False.elim (hyau v)) (fun l5 => Or.elim l5 (fun v => False.elim (hyb v)) (fun l6 => Or.elim l6 (fun v => False.elim (hybu v)) (fun l7 => hyt l7))))))) (fun htbu =>
                    Classical.byCases (p := yt) (fun hyt =>
                      let hay : ¬ ay := fun g => f7 g hyt
                      let hyau : ¬ yau := fun g => f17 g hyt
                      let hybu : ¬ ybu := fun g => f61 habu g hyt
                      let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_1 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htb v)) (fun l4 => False.elim (hty l4)))))
                      let hx2 : ¬ x2 := fun g => f79 hx0 g
                      Or.elim (c2_1 hx2) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (htbu v)) (fun l5 => Or.elim l5 (fun v => False.elim (hya v)) (fun l6 => Or.elim l6 (fun v => False.elim (hyau v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyb v)) (fun l8 => hybu l8)))))))) (fun hyt =>
                      let hx9 : x9 := Classical.byContradiction (fun g => Or.elim (c9_0 g) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (htau v)) (fun l3 => Or.elim l3 (fun v => False.elim (htbu v)) (fun l4 => Or.elim l4 (fun v => False.elim (hya v)) (fun l5 => Or.elim l5 (fun v => False.elim (hyb v)) (fun l6 => False.elim (hyt l6)))))))
                      let hx10 : ¬ x10 := fun g => f81 hx3 hx7 hx8 hx9 g
                      Classical.byCases (p := ta) (fun hta =>
                        let hyau : ¬ yau := fun g => f10 hta g
                        let hybu : ¬ ybu := fun g => f46 habu hta g
                        Or.elim (c10_1 hx10) (fun v => False.elim (htau v)) (fun l2 => Or.elim l2 (fun v => False.elim (htbu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hya v)) (fun l4 => Or.elim l4 (fun v => False.elim (hyau v)) (fun l5 => Or.elim l5 (fun v => False.elim (hyb v)) (fun l6 => hybu l6)))))) (fun hta =>
                        let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_3 g) (fun v => False.elim (hta v)) (fun l2 => Or.elim l2 (fun v => False.elim (htb v)) (fun l3 => False.elim (hty l3))))
                        let hx1 : ¬ x1 := fun g => f78 hx0 g
                        Or.elim (c1_1 hx1) (fun v => False.elim (hat v)) (fun l2 => Or.elim l2 (fun v => False.elim (hta v)) (fun l3 => Or.elim l3 (fun v => False.elim (htau v)) (fun l4 => Or.elim l4 (fun v => False.elim (htb v)) (fun l5 => Or.elim l5 (fun v => False.elim (htbu v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyb v)) (fun l8 => hyt l8))))))))))) (fun habu =>
                  Classical.byCases (p := yt) (fun hyt =>
                    let hay : ¬ ay := fun g => f7 g hyt
                    let hyau : ¬ yau := fun g => f17 g hyt
                    let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_1 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (hay v)) (fun l3 => Or.elim l3 (fun v => False.elim (htb v)) (fun l4 => False.elim (hty l4)))))
                    let hx2 : ¬ x2 := fun g => f79 hx0 g
                    Or.elim (c2_0 hx2) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (hay v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => hyau l7))))))) (fun hyt =>
                    let hx9 : x9 := Classical.byContradiction (fun g => Or.elim (c9_1 g) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (htau v)) (fun l5 => Or.elim l5 (fun v => False.elim (hya v)) (fun l6 => Or.elim l6 (fun v => False.elim (hyb v)) (fun l7 => False.elim (hyt l7))))))))
                    let hx10 : ¬ x10 := fun g => f81 hx3 hx7 hx8 hx9 g
                    let hyau : yau := Or.elim (c10_0 hx10) (fun v => False.elim (habu v)) (fun l2 => Or.elim l2 (fun v => False.elim (htau v)) (fun l3 => Or.elim l3 (fun v => False.elim (hya v)) (fun l4 => l4)))
                    let hta : ¬ ta := fun g => f10 g hyau
                    let hx0 : x0 := Classical.byContradiction (fun g => Or.elim (c0_3 g) (fun v => False.elim (hta v)) (fun l2 => Or.elim l2 (fun v => False.elim (htb v)) (fun l3 => False.elim (hty l3))))
                    let hx1 : ¬ x1 := fun g => f78 hx0 g
                    Or.elim (c1_0 hx1) (fun v => False.elim (hab v)) (fun l2 => Or.elim l2 (fun v => False.elim (habu v)) (fun l3 => Or.elim l3 (fun v => False.elim (hat v)) (fun l4 => Or.elim l4 (fun v => False.elim (hta v)) (fun l5 => Or.elim l5 (fun v => False.elim (htau v)) (fun l6 => Or.elim l6 (fun v => False.elim (hya v)) (fun l7 => Or.elim l7 (fun v => False.elim (hyb v)) (fun l8 => hyt l8)))))))))))))))
theorem necessary : Formula.Necessary F C := by
  intro n G hg r hr hv
  simp only [C, Crit.Holds, Mut.graph, roleSet_cons, roleSet_nil, bar_empty, under_empty,
    insert_empty_eq]
  exact combine
    (D G r 0 1)
    (D G r 0 2)
    (D G r 0 3)
    (D G r 1 0)
    (D G r 1 2)
    (D G r 1 3)
    (D G r 2 0)
    (D G r 2 1)
    (D G r 2 3)
    (D G r 3 0)
    (D G r 3 1)
    (D G r 3 2)
    (B G r 0 1)
    (B G r 0 2)
    (B G r 0 3)
    (B G r 1 2)
    (B G r 1 3)
    (B G r 2 3)
    ((r 0) ∉ ancestors G {(r 1)})
    (DSep G {(r 2)} {(r 0)} {(r 3)})
    (DSep G {(r 2)} {(r 1)} {(r 3), (r 0)})
    ((r 0) ∉ ancestors (under G {(r 2)}) {(r 1)})
    (DSep (under G {(r 0)}) {(r 0)} {(r 2)} ∅)
    (DSep (under G {(r 2)}) {(r 2)} {(r 1)} {(r 0)})
    (DSep G {(r 2)} {(r 3)} {(r 0)})
    ((r 0) ∉ ancestors G {(r 3)})
    ((r 2) ∉ ancestors G {(r 3)})
    (DSep (under G {(r 0)}) {(r 0)} {(r 2)} {(r 3)})
    (DSep (under G {(r 2)}) {(r 2)} {(r 1)} {(r 0), (r 3)})
    (cut0_0 hr)
    (cut0_1 hr)
    (cut0_2 hr)
    (cut0_3 hr)
    (cut1_0 hr)
    (cut1_1 hr)
    (cut1_3 hr)
    (cut1_4 hr)
    (cut1_5 hr)
    (cut2_0 hr)
    (cut2_1 hr)
    (cut2_2 hr)
    (cut2_3 hr)
    (cut3_0 hr)
    (cut3_1 hr)
    (cut4_2 hr)
    (cut5_1 hr)
    (cut6_0 hr)
    (cut7_0 hr)
    (cut8_0 hr)
    (cut9_0 hr)
    (cut9_1 hr)
    (cut10_0 hr)
    (cut10_1 hr)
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

end

end IdTheory.Discovered.Shape18

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape18.F IdTheory.Discovered.Shape18.C :=
  IdTheory.Discovered.Shape18.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape18.F IdTheory.Discovered.Shape18.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape18.necessary

#print axioms IdTheory.Discovered.Shape18.necessary
