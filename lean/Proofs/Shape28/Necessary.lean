import IdTheory
import IdTheory.Formula
import Mathlib.Topology.Instances.Real.Lemmas

namespace IdTheory.Discovered.Shape28

open IdTheory Finset

/-- The shape: (sum_{a} P(a | t) ((sum_{b} P(b) P(t | a, b) P(y | a, b, t))) / ((sum_{b, y} P(b) P(t | a, b) P(y | a, b, t)))). -/
def F : Formula (Fin 4) := (.sum {2} (.mul (.prob 2 {0}) (.div (.sum {3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))) (.sum {1, 3} (.mul (.prob 3 ∅) (.mul (.prob 0 {2, 3}) (.prob 1 {0, 2, 3})))))))

/-- The criterion: ((({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {B} | {} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({Y} ⊥ {B} | {A, T} in G)) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({A} ⊥ {T, Y} | {B} in G)) ∨ (({T} ⊥ {B} | {} in G[bar T]) ∧ ({T} ⊥ {Y} | {B} in G[under T]) ∧ ({T} ⊥ {B} | {A} in G) ∧ ({Y} ⊥ {A} | {B, T} in G)) ∨ (({A} ⊥ {B} | {} in G[bar A]) ∧ ({A} ⊥ {T, Y} | {B} in G[under A]) ∧ ({T} ⊥ {Y} | {A} in G[bar A; under T]) ∧ ({A} ⊥ {Y} | {T} in G[bar A,T]))). -/
def C : Crit 4 := (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [3] [])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [1] [3] [2, 0])) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.dsep ⟨[], []⟩ [2] [0, 1] [3])) (.or (.and (.dsep ⟨[0], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [0] [1] [3]) (.and (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])))) (.and (.dsep ⟨[2], []⟩ [2] [3] []) (.and (.dsep ⟨[], [2]⟩ [2] [0, 1] [3]) (.and (.dsep ⟨[2], [0]⟩ [0] [1] [2]) (.dsep ⟨[2, 0], []⟩ [2] [1] [0]))))))))
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

/- The graph argument only needs two relations on the bound roles.
A wire is a nonempty directed path with no roles in its interior.
D connects roles by a wire and B connects them by two wires from a
common hidden source. Here hidden means any node outside the binding.

To certify separation we label the ancestral graph with two colors.
A conditioned vertex has the color of its parents, but it puts no
constraint on its children. A moral edge between unconditioned
vertices preserves color. The role labels 1 and 2 extend along wires
to the required coloring whenever cutD and cutB are absent. Label 0
allows a role to be left out of the ancestral graph. -/

section
abbrev R := Fin 4
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {r : R → I}

def Hidden (r : R → I) (u : I) := ∀ i, u ≠ r i

inductive Wire (G : Graph I) (r : R → I) (u : I) : I → Prop where
  | one {v} : u ∈ G v → Wire G r u v
  | more {v w} : Wire G r u v → Hidden r v → v ∈ G w → Wire G r u w

def D (G : Graph I) (r : R → I) (i j : R) := Wire G r (r i) (r j)
def B (G : Graph I) (r : R → I) (i j : R) :=
  ∃ u, Hidden r u ∧ Wire G r u (r i) ∧ Wire G r u (r j)

omit [Fintype I] [DecidableEq I] in
theorem Wire.lt {a : I → ℕ} (ha : ∀ i, ∀ j ∈ G i, a j < a i) {u v : I}
    (p : Wire G r u v) : a u < a v := by
  induction p with
  | one h => exact ha _ _ h
  | more _ _ h ih => exact Nat.lt_trans ih (ha _ _ h)

omit [Fintype I] [DecidableEq I] in
theorem Wire.pre {u v w : I} (e : u ∈ G v) (hv : Hidden r v)
    (p : Wire G r v w) : Wire G r u w := by
  induction p with
  | one h => exact .more (.one e) hv h
  | more _ h k ih => exact .more ih h k

omit [Fintype I] [DecidableEq I] in
theorem stable {f : Finset I → Finset I} {P : I → Prop} {s : Finset I}
    (hs : ∀ i ∈ s, P i) (hf : ∀ t, (∀ i ∈ t, P i) → ∀ i ∈ f t, P i) (n : ℕ) :
    ∀ i ∈ f^[n] s, P i := by
  induction n with
  | zero => exact hs
  | succ n ih => rw [Function.iterate_succ_apply']; exact hf _ ih

theorem colorDir {X Y Z : Finset I} (p : I → Bool → Prop)
    (uniq : ∀ i c d, p i c → p i d → c = d)
    (up : ∀ i j c, j ∈ G i → p i c → j ∉ Z → p j c)
    (c : Bool) (hx : ∀ i ∈ X, p i c) (hy : ∀ i ∈ Y, p i (!c))
    (hz : ∀ i ∈ Z, ∃ d, p i d) : DSepDir G X Y Z := by
  let A := ancestors G (X ∪ Y ∪ Z)
  have anc : ∀ i ∈ A, ∃ d, p i d := by
    refine stable (f := addParents G) (s := X ∪ Y ∪ Z) (P := fun i => ∃ d, p i d) ?_ ?_ (Fintype.card I)
    · intro i hi
      rcases mem_union.mp hi with h|h
      · rcases mem_union.mp h with e|e
        · exact ⟨_, hx _ e⟩
        · exact ⟨_, hy _ e⟩
      exact hz i h
    · intro t ht i hi
      rcases mem_union.mp hi with h|h
      · exact ht _ h
      obtain ⟨j,hj,e⟩ := (mem_filter.mp h).2
      obtain ⟨d,hd⟩ := ht _ hj
      by_cases v : i ∈ Z
      · exact hz _ v
      exact ⟨_,up _ _ _ e hd v⟩
  have reach : ∀ i ∈ (addNeighbours G A Z)^[Fintype.card I] (X \ Z), i ∉ Z ∧ p i c := by
    refine stable (f := addNeighbours G A Z) (s := X \ Z) (P := fun i => i ∉ Z ∧ p i c) ?_ ?_ (Fintype.card I)
    · intro i hi
      exact ⟨(mem_sdiff.mp hi).2,hx i (mem_sdiff.mp hi).1⟩
    · intro t ht i hi
      rcases mem_union.mp hi with h|h
      · exact ht _ h
      obtain ⟨ni,j,hj,_,ai,e⟩ := (mem_filter.mp h).2
      obtain ⟨nj,pj⟩ := ht _ hj
      refine ⟨ni,?_⟩
      rcases e with e|e|⟨k,hk,jk,ik⟩
      · exact up _ _ _ e pj ni
      · obtain ⟨d,hd⟩ := anc _ ai
        rwa [uniq j c d pj (up _ _ _ e hd nj)]
      obtain ⟨d,hd⟩ := anc _ hk
      rw [uniq j c d pj (up _ _ _ jk hd nj)]
      exact up _ _ _ ik hd ni
  apply disjoint_left.mpr
  intro i hi hi'
  have := uniq i _ _ (reach i hi).2 (hy i (mem_sdiff.mp hi').1)
  cases c <;> contradiction

def Paint (G : Graph I) (r : R → I) (m : Mut 4) (f : R → ℕ) (v : I) (c : Bool) :=
  ∃ j, f j = (if c then 1 else 2) ∧ (v = r j ∨
    (Hidden r v ∧ Wire G r v (r j) ∧ j ∉ m.bar))

def cutD (m : Mut 4) (s : List R) (f : R → ℕ) (i j : R) :=
  i ∉ s ∧ i ∉ m.under ∧ j ∉ m.bar ∧ f j ≠ 0 ∧ f i ≠ f j
def cutB (m : Mut 4) (f : R → ℕ) (i j : R) :=
  i < j ∧ i ∉ m.bar ∧ j ∉ m.bar ∧ f i ≠ 0 ∧ f j ≠ 0 ∧ f i ≠ f j

theorem colorSep (hr : Function.Injective r)
    (m : Mut 4) (x y s : List R) (f : R → ℕ)
    (hx : ∀ i ∈ x, f i = 1) (hy : ∀ i ∈ y, f i = 2)
    (hz : ∀ i ∈ s, f i = 1 ∨ f i = 2)
    (hd : ∀ i j, cutD m s f i j → ¬ D G r i j)
    (hb : ∀ i j, cutB m f i j → ¬ B G r i j) :
    DSep (m.graph G r) (roleSet r x) (roleSet r y) (roleSet r s) := by
  have uq : ∀ i c d, Paint G r m f i c → Paint G r m f i d → c = d := by
    rintro i c d ⟨a,ha,h⟩ ⟨b,hb',k⟩
    suffices f a = f b by rw [ha,hb'] at this; cases c <;> cases d <;> first | rfl | contradiction
    rcases h with e|⟨u,w,v⟩ <;> rcases k with e'|⟨u',w',v'⟩
    · rw [hr (e.symm.trans e')]
    · exact (u' a e).elim
    · exact (u b e').elim
    have na : f a ≠ 0 := by rw [ha]; cases c <;> decide
    have nb : f b ≠ 0 := by rw [hb']; cases d <;> decide
    rcases lt_trichotomy a b with l|l|l
    · exact by_contra fun ne => hb a b ⟨l,v,v',na,nb,ne⟩ ⟨i,u,w,w'⟩
    · rw [l]
    · exact by_contra fun ne => hb b a ⟨l,v',v,nb,na,Ne.symm ne⟩ ⟨i,u,w',w⟩
  have up : ∀ i j c, j ∈ m.graph G r i → Paint G r m f i c →
      j ∉ roleSet r s → Paint G r m f j c := by
    rintro i j c e ⟨b,hb',p⟩ js
    obtain ⟨e,ju⟩ := mem_sdiff.mp e
    have ni : i ∉ roleSet r m.bar := by
      intro h; simp [bar,h] at e
    rw [bar, ite_eq_right ni] at e
    have mem : ∀ {l : List R} {k : R}, k ∈ l → r k ∈ roleSet r l :=
      fun h => List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,h,rfl⟩)
    have q : Wire G r j (r b) ∧ b ∉ m.bar := by
      rcases p with rfl|⟨hi,w,v⟩
      · exact ⟨.one e,fun h => ni (mem h)⟩
      exact ⟨w.pre e hi,v⟩
    by_cases h : Hidden r j
    · exact ⟨b,hb',.inr ⟨h,q⟩⟩
    unfold Hidden at h
    push Not at h
    obtain ⟨a,rfl⟩ := h
    have n : f b ≠ 0 := by rw [hb']; cases c <;> decide
    have u : f a = f b := by
      by_contra ne
      exact hd _ _ ⟨fun h => js (mem h),fun h => ju (mem h),q.2,n,ne⟩ q.1
    exact ⟨a,u.trans hb',.inl rfl⟩
  have side (l : List R) (c : Bool) (h : ∀ i ∈ l, f i = if c then 1 else 2) :
      ∀ i ∈ roleSet r l, Paint G r m f i c := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    exact ⟨j,h j hj,.inl rfl⟩
  have z : ∀ i ∈ roleSet r s, ∃ c, Paint G r m f i c := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    rcases hz j hj with h|h
    · exact ⟨true,j,h,.inl rfl⟩
    · exact ⟨false,j,h,.inl rfl⟩
  exact ⟨colorDir _ uq up true (side x true hx) (side y false hy) z,
    colorDir _ uq up false (side y false hy) (side x true hx) z⟩
end

/- Small rational tables. The treatment and outcome are both evaluated
at true. Each hidden source supplies a fair bit for each fork assigned
to it. The integer argument of coin counts the true inputs. Reducing
the square modulo 21 makes the bounds uniform for every input count. -/

section
abbrev Bits (m : ℕ) := Fin m → Bool
abbrev Wld (m : ℕ) := Bits 4 × Bits m
abbrev Table (m : ℕ) := R → Wld m → Bool → ℚ

def coin (k : ℕ) (v : Bool) : ℚ :=
  let n := k*k%21
  if v then ((n : ℚ) + 1)/23 else (22 - (n : ℚ))/23

def total : (m : ℕ) → (Bits m → ℚ) → ℚ
  | 0, g => g (fun _ => false)
  | n+1, g => total n (fun h => g (Fin.cons (α := fun _ => Bool) true h)) +
    total n (fun h => g (Fin.cons (α := fun _ => Bool) false h))

variable {m : ℕ}
def weight (p : Table m) (d : Bool) (z : Bits 4) (h : Bits m) : ℚ :=
  let w := (z,h)
  (if d then (if z 0 then 1 else 0) else p 0 w (z 0)) *
    (p 1 w (z 1) * (p 2 w (z 2) * p 3 w (z 3)))

def law (p : Table m) (d : Bool) (z : Bits 4) : ℚ :=
  total m (weight p d z) / (2^m)

def allYes : Bits 4 := fun _ => true

def disagrees (p : Table m) : Prop :=
  F.eval (law p false) allYes ≠ marg (law p true) {1} allYes

theorem total_eq (g : Bits m → ℚ) : total m g = ∑ h, g h := by
  induction m with
  | zero =>
    rw [total, Fintype.sum_unique]
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    rw [total, ih, ih, ← Equiv.sum_comp (Fin.consEquiv (n := n) (fun _ => Bool)) g,
      Fintype.sum_prod_type, Fintype.sum_bool]
    rfl

theorem coin_ok (k : ℕ) : (∀ b, 0 < coin k b) ∧ ∑ b, coin k b = 1 := by
  have h : ((k*k%21 : ℕ) : ℚ) < 21 := by exact_mod_cast Nat.mod_lt (k*k) (by decide : 0 < 21)
  have v : 0 ≤ ((k*k%21 : ℕ) : ℚ) := Nat.cast_nonneg _
  constructor
  · intro b
    cases b <;> norm_num [coin] <;> first | omega | linarith
  · rw [Fintype.sum_bool]; simp [coin]; ring

def Proper (p : Table m) : Prop :=
  ∀ i w, (∀ b, 0 < p i w b) ∧ ∑ b, p i w b = 1

theorem law_pos {p : Table m} (hp : Proper p) (z : Bits 4) :
    0 < law p false z := by
  rw [law, total_eq]
  refine div_pos (sum_pos (fun h _ => ?_) univ_nonempty) (pow_pos (by decide) _)
  exact mul_pos ((hp 0 _).1 _) (mul_pos ((hp 1 _).1 _) (mul_pos ((hp 2 _).1 _) ((hp 3 _).1 _)))
end

/- Realizing a table on the original DAG. A packet has one coordinate
per role and per fork. At a hidden node it records all signals that
can reach that node without traversing a role. This allows arbitrary
overlaps of wires. The finite seed space at each node supplies exactly
the bits originating there. The equivalence scatter redistributes
independent fair bits among these spaces.

The local table uses a world consistent with the parent values and
the local seed. If none exists, any world will do. The lemmas got and
relay establish that the signals used are independent of this choice
on every consistent input. -/

section
variable {I : Type} [DecidableEq I] {G : Graph I} {r : R → I} {m : ℕ}

structure Net (G : Graph I) (r : R → I) (m : ℕ) where
  inj : Function.Injective r
  src : Fin m → I
  hid : ∀ k, Hidden r (src k)

namespace Net
variable (N : Net G r m)
open Classical

def Fits (p : Table m) : Prop := ∀ i (w w' : Wld m),
  (∀ j, D G r j i → w.1 j = w'.1 j) →
  (∀ k, Wire G r (N.src k) (r i) → w.2 k = w'.2 k) → p i w = p i w'

abbrev Msg (m : ℕ) := (R ⊕ Fin m) → Bool

def orig : R ⊕ Fin m → I := Sum.elim r N.src
def bit (w : Wld m) : R ⊕ Fin m → Bool := Sum.elim w.1 w.2

def packet (u : I) (w : Wld m) : Msg m := fun l =>
  if N.orig l = u ∨ Wire G r (N.orig l) u then bit w l else false

def size (_N : Net G r m) (u : I) : ℕ :=
  if Hidden r u then Fintype.card (Msg m) else Fintype.card Bool

-- Include the network as an argument of the state spaces.
abbrev V (u : I) := Fin (N.size u)

abbrev State := ∀ u, N.V u

def vis (u : I) (h : ¬Hidden r u) : Bool ≃ N.V u :=
  Fintype.equivFinOfCardEq (by simp [size,h])

def enc (u : I) (h : Hidden r u) : Msg m ≃ N.V u :=
  Fintype.equivFinOfCardEq (by simp [size,h])

omit [DecidableEq I] in
theorem role (r : R → I) (i : R) : ¬Hidden r (r i) := fun h => h i rfl

def obs (i : R) := N.vis (r i) (role r i)

def read (x : N.State) : Bits 4 := fun i => (N.obs i).symm (x (r i))

def emit (w : Wld m) : N.State := fun u =>
  if h : Hidden r u then N.enc u h (N.packet u w)
  else N.vis u h (w.1 (Function.invFun r u))

theorem emit_r (w : Wld m) (i : R) : N.emit w (r i) = N.obs i (w.1 i) := by
  simp [emit, role r i, Function.leftInverse_invFun N.inj i, obs]

theorem read_emit (w : Wld m) : N.read (N.emit w) = w.1 := by
  funext i
  simp [read,emit_r]

theorem sent {w v : Wld m} {l : R ⊕ Fin m} {u : I}
    (e : N.emit w u = N.emit v u)
    (h : N.orig l = u ∨ (Hidden r u ∧ Wire G r (N.orig l) u)) : bit w l = bit v l := by
  by_cases b : Hidden r u
  · simp only [emit,dite_eq_left b] at e
    have he := congrFun ((N.enc u b).injective e) l
    have t : N.orig l = u ∨ Wire G r (N.orig l) u := h.imp_right And.right
    simpa only [packet, ite_eq_left t] using he
  have a := h.resolve_right (fun k => b k.1)
  subst u
  cases l with
  | inl i =>
    change N.emit w (r i) = N.emit v (r i) at e
    rw [emit_r,emit_r] at e
    exact (N.obs i).injective e
  | inr k => exact (b (N.hid k)).elim

theorem got {w v : Wld m} {l : R ⊕ Fin m} {u : I}
    (e : ∀ j ∈ G u, N.emit w j = N.emit v j)
    (h : Wire G r (N.orig l) u) : bit w l = bit v l := by
  cases h with
  | one a => exact N.sent (e _ a) (.inl rfl)
  | more p d a => exact N.sent (e _ a) (.inr ⟨d,p⟩)

abbrev Seed (u : I) := {k // N.src k = u} → Bool

def scatter : Bits m ≃ (∀ u, N.Seed u) where
  toFun h _ k := h k.val
  invFun a k := a (N.src k) ⟨k,rfl⟩
  left_inv h := rfl
  right_inv a := by
    funext u k
    rcases k with ⟨k,rfl⟩
    rfl

def matchesAt (u : I) (x : N.State) (a : N.Seed u) (v : Wld m) : Prop :=
  (∀ j ∈ G u, N.emit v j = x j) ∧ N.scatter v.2 u = a

def pick (u : I) (x : N.State) (a : N.Seed u) : Wld m :=
  Classical.epsilon (N.matchesAt u x a)

theorem pick_spec (u : I) {x : N.State} {w : Wld m}
    (e : ∀ j ∈ G u, x j = N.emit w j) :
    let v := N.pick u x (N.scatter w.2 u)
    (∀ j ∈ G u, N.emit v j = N.emit w j) ∧ N.scatter v.2 u = N.scatter w.2 u := by
  have t : N.matchesAt u x (N.scatter w.2 u) (N.pick u x (N.scatter w.2 u)) :=
    Classical.epsilon_spec (p := N.matchesAt u x (N.scatter w.2 u)) ⟨w,fun j hj => (e j hj).symm,rfl⟩
  exact ⟨fun j hj => (t.1 j hj).trans (e j hj),t.2⟩

theorem relay (u : I) (b : Hidden r u) {x : N.State} {w : Wld m}
    (e : ∀ j ∈ G u, x j = N.emit w j) :
    N.emit (N.pick u x (N.scatter w.2 u)) u = N.emit w u := by
  obtain ⟨g,s⟩ := N.pick_spec u e
  simp only [emit,dite_eq_left b]
  apply congrArg
  funext l
  unfold packet
  split
  · next h =>
      rcases h with h|h
      · cases l with
        | inl i => exact (b i h.symm).elim
        | inr k => exact congrFun s ⟨k,h⟩
      exact N.got g h
  rfl

def one (p : Table m) (u : I) (x : N.State) (v : N.V u) (a : N.Seed u) : ℝ :=
  if h : Hidden r u then
    if v = N.emit (N.pick u x a) u then 1 else 0
  else (p (Function.invFun r u) (N.pick u x a) ((N.vis u h).symm v) : ℝ)

theorem one_r (p : Table m) (i : R) (x : N.State) (v : N.V (r i)) (a : N.Seed (r i)) :
    N.one p (r i) x v a =
    (p i (N.pick (r i) x a) ((N.obs i).symm v) : ℝ) := by
  simp [one,role r i,Function.leftInverse_invFun N.inj i,obs]

def cpt (p : Table m) (u : I) (x : N.State) (v : N.V u) : ℝ :=
  (∑ a, N.one p u x v a) / Fintype.card (N.Seed u)

theorem seed_ne (u : I) : (Fintype.card (N.Seed u) : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

theorem loc (p : Table m) (u : I) (x y : N.State) (e : ∀ j ∈ G u, x j = y j) :
    N.cpt p u x = N.cpt p u y := by
  have t : ∀ a, N.pick u x a = N.pick u y a := by
    intro a
    unfold pick
    congr 1
    funext w
    unfold matchesAt
    apply propext
    exact and_congr_left' (forall₂_congr fun j hj => by rw [e j hj])
  funext v
  simp only [cpt, one, t]

theorem nn {p : Table m} (hp : Proper p) (u : I) (x : N.State) (v : N.V u) :
    0 ≤ N.cpt p u x v := by
  refine div_nonneg (sum_nonneg (fun a _ => ?_)) (Nat.cast_nonneg _)
  unfold one
  split
  · split <;> norm_num
  exact Rat.cast_nonneg.mpr ((hp _ _).1 _).le

theorem norm {p : Table m} (hp : Proper p) (u : I) (x : N.State) :
    ∑ v, N.cpt p u x v = 1 := by
  have hn (a : N.Seed u) : ∑ v, N.one p u x v a = 1 := by
    by_cases b : Hidden r u
    · simp [one,b]
    simp only [one,dite_eq_right b]
    rw [← Equiv.sum_comp (N.vis u b)]
    simp only [Equiv.symm_apply_apply, ← Rat.cast_sum, (hp _ _).2, Rat.cast_one]
  unfold cpt
  rw [← Finset.sum_div, sum_comm]
  simp [hn]
end Net
end

/- Expand the product of local averages into an average over all seeds.
For fixed seeds and fixed role values, induction over the DAG forces
the entire configuration on any nonzero summand. This works also when
the treatment table is replaced by a point mass. -/

section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {r : R → I} {m : ℕ}

namespace Net
variable (N : Net G r m)

def project (P : N.State → ℝ) (z : Bits 4) : ℝ :=
  ∑ x ∈ univ.filter (fun x => N.read x = z), P x

def raw (c : ∀ u, N.State → N.V u → ℝ) (d : Bool) (x : N.State) : ℝ :=
  ∏ u, if d = true ∧ u = r 0 then (if N.read x 0 then 1 else 0) else c u x (x u)

def piece (p : Table m) (d : Bool) (x : N.State) (u : I) (a : N.Seed u) : ℝ :=
  if d = true ∧ u = r 0 then (if N.read x 0 then 1 else 0) else N.one p u x (x u) a

theorem expand (p : Table m) (d : Bool) (x : N.State) :
    N.raw (N.cpt p) d x =
    (∑ h : Bits m, ∏ u, N.piece p d x u (N.scatter h u)) / 2^m := by
  have card : (∏ u, (Fintype.card (N.Seed u) : ℝ)) = 2^m := by
    rw [← Nat.cast_prod, ← Fintype.card_pi, ← Fintype.card_congr N.scatter]
    simp [Bits]
  rw [Equiv.sum_comp N.scatter (fun h => ∏ u, N.piece p d x u (h u)),
    ← Fintype.prod_sum (N.piece p d x), ← card, ← prod_div_distrib]
  apply prod_congr rfl
  intro u _
  by_cases e : d = true ∧ u = r 0
  · simp only [piece,ite_eq_left e,sum_const,card_univ,nsmul_eq_mul]
    exact (mul_div_cancel_left₀ _ (N.seed_ne u)).symm
  simp only [piece,ite_eq_right e,cpt]

theorem unique (acy : Acyclic G) (p : Table m) (d : Bool)
    (x : N.State) (z : Bits 4) (h : Bits m) (ex : N.read x = z)
    (ne : (∏ u, N.piece p d x u (N.scatter h u)) ≠ 0) :
    x = N.emit (z,h) := by
  obtain ⟨a,ha⟩ := acy
  funext i
  induction i using (measure a).wf.induction with
  | h i ih =>
    by_cases hi : Hidden r i
    · have e := N.relay i hi (w := (z,h)) (x := x) (fun j hj => ih j (ha _ _ hj))
      have k : N.piece p d x i (N.scatter h i) ≠ 0 :=
        fun t => ne (prod_eq_zero (mem_univ i) t)
      by_contra b
      apply k
      simp only [piece, hi 0, and_false, ↓reduceIte, one, dite_eq_left hi]
      exact ite_eq_right fun t => b (t.trans e)
    unfold Hidden at hi
    push Not at hi
    obtain ⟨j,rfl⟩ := hi
    rw [emit_r,← ex]
    exact ((N.obs j).apply_symm_apply _).symm

theorem at_emit {p : Table m} (fit : N.Fits p) (d : Bool) (z : Bits 4) (h : Bits m) :
    (∏ u, N.piece p d (N.emit (z,h)) u (N.scatter h u)) = (weight p d z h : ℝ) := by
  let w : Wld m := (z,h)
  let f := fun u => N.piece p d (N.emit w) u (N.scatter h u)
  have outside : ∀ u ∈ (univ : Finset I), u ∉ univ.image r → f u = 1 := by
    intro u _ hu
    have b : Hidden r u := fun i e => hu (mem_image.mpr ⟨i,mem_univ _,e.symm⟩)
    have eq := N.relay u b (x := N.emit w) (w := w) (fun _ _ => rfl)
    simp only [f,piece,b 0,and_false,↓reduceIte,one,dite_eq_left b]
    exact ite_eq_left eq.symm
  have inside (i : R) : f (r i) = (if d = true ∧ i = 0 then
      (if z 0 then (1 : ℝ) else 0) else (p i w (z i) : ℝ)) := by
    let v := N.pick (r i) (N.emit w) (N.scatter h (r i))
    have e : ∀ j ∈ G (r i), N.emit v j = N.emit w j :=
      (N.pick_spec (r i) (x := N.emit w) (w := w) (fun _ _ => rfl)).1
    have fp : p i v = p i w := fit i _ _
      (fun j t => N.got (l := .inl j) e t) (fun k t => N.got (l := .inr k) e t)
    simp only [f,piece,N.inj.eq_iff,read_emit,one_r]
    unfold v at fp
    rw [fp,emit_r,Equiv.symm_apply_apply]
  change (∏ u, f u) = _
  rw [← prod_subset (subset_univ (univ.image r)) outside,prod_image N.inj.injOn]
  simp only [inside]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  cases d <;> cases ez : z 0 <;> simp [weight,w,ez,Fin.succ]

theorem project_raw (acy : Acyclic G) {p : Table m} (fit : N.Fits p)
    (d : Bool) (z : Bits 4) :
    N.project (N.raw (N.cpt p) d) z = (law p d z : ℝ) := by
  simp only [project,expand,law,total_eq,Rat.cast_div,Rat.cast_sum,Rat.cast_pow,
    Rat.cast_ofNat]
  rw [← Finset.sum_div,sum_comm]
  congr 1
  apply sum_congr rfl
  intro h _
  rw [sum_eq_single (N.emit (z,h))]
  · exact N.at_emit fit d z h
  · intro x hx ne
    exact by_contra fun nz => ne (N.unique acy p d x z h (mem_filter.mp hx).2 nz)
  · simp [read_emit]
end Net
end

/- Projection commutes with formula evaluation. In a sum, read gives a
bijection of the two sets of rebindings because the roles are binary.
On a strictly positive role law all subformulas are positive and
evaluation preserves limits. -/

section
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {r : R → I} {m : ℕ}

namespace Net
variable (N : Net G r m)

theorem project_marg (P : N.State → ℝ) (S : Finset R) (x : N.State) :
    marg P (S.image r) x = marg (N.project P) S (N.read x) := by
  let (p : R → Prop) [DecidablePred p] : Decidable (∀ i, p i) := Fintype.decidableForallFintype
  let U := univ.filter (fun w : N.State => ∀ i ∈ S.image r, w i = x i)
  let Z := univ.filter (fun z : Bits 4 => ∀ i ∈ S, z i = N.read x i)
  have h (w : N.State) (hw : w ∈ U) : N.read w ∈ Z := by
    refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
    exact congrArg (N.obs i).symm ((mem_filter.mp hw).2 _ (mem_image_of_mem _ hi))
  change (∑ w ∈ U, P w) = ∑ z ∈ Z, N.project P z
  rw [← sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro z hz
  apply sum_congr _ (fun _ _ => rfl)
  ext w
  simp only [mem_filter,mem_univ,true_and]
  refine ⟨And.right,fun e => ⟨?_,e⟩⟩
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro u hu
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  exact (N.obs i).symm.injective ((congrFun e i).trans ((mem_filter.mp hz).2 i hi))

theorem project_eval (P : N.State → ℝ) (A : Formula R) (x : N.State) :
    (A.map r).eval P x = A.eval (N.project P) (N.read x) := by
  let (p : R → Prop) [DecidablePred p] : Decidable (∀ i, p i) := Fintype.decidableForallFintype
  induction A generalizing x with
  | prob v t =>
    simp only [Formula.map,Formula.eval_prob,cond,← project_marg,image_union,image_singleton]
  | mul a b ha hb => rw [Formula.map,Formula.eval_mul,Formula.eval_mul,ha,hb]
  | div a b ha hb => rw [Formula.map,Formula.eval_div,Formula.eval_div,ha,hb]
  | sum S a ha =>
    rw [Formula.map,Formula.eval_sum,Formula.eval_sum]
    refine sum_bij (fun y _ => N.read y) ?_ ?_ ?_ (fun y _ => ha y)
    · intro y hy
      refine mem_filter.mpr ⟨mem_univ _,fun i hi => ?_⟩
      exact congrArg (N.obs i).symm ((mem_filter.mp hy).2 _ (mt N.inj.mem_finset_image.mp hi))
    · intro u hu v hv e
      funext i
      by_cases j : i ∈ S.image r
      · obtain ⟨k,_,rfl⟩ := mem_image.mp j
        exact (N.obs k).symm.injective (congrFun e k)
      exact ((mem_filter.mp hu).2 i j).trans ((mem_filter.mp hv).2 i j).symm
    · intro z hz
      let w : Wld m := (z,fun _ => false)
      let y : N.State := fun u => if u ∈ S.image r then N.emit w u else x u
      refine ⟨y,mem_filter.mpr ⟨mem_univ _,fun u hu => ite_eq_right hu⟩,?_⟩
      funext i
      by_cases hi : i ∈ S
      · change (N.obs i).symm (y (r i)) = _
        simp only [y,N.inj.mem_finset_image,hi,↓reduceIte,emit_r,w,Equiv.symm_apply_apply]
      · rw [(mem_filter.mp hz).2 i hi]
        simp only [read,y,N.inj.mem_finset_image,hi,↓reduceIte]

theorem raw_obs (M : Model G N.V) : N.raw M.cpt false = M.joint := by
  funext x
  simp [raw,Model.joint]

theorem raw_do (M : Model G N.V) (w : N.State) (hw : N.read w = allYes) :
    N.raw M.cpt true = M.doJoint {r 0} w := by
  funext x
  have he : N.read x 0 = true ↔ x (r 0) = w (r 0) := by
    have eq : N.read w 0 = true := congrFun hw 0
    rw [← eq]
    exact (N.obs 0).symm.injective.eq_iff
  let f := fun u => if true = true ∧ u = r 0 then
    (if N.read x 0 then (1 : ℝ) else 0) else M.cpt u x (x u)
  have e : ∏ u ∈ univ.erase (r 0), f u = ∏ u ∈ univ.erase (r 0), M.cpt u x (x u) := by
    apply prod_congr rfl
    intro u hu
    exact ite_eq_right fun h => (mem_erase.mp hu).1 h.2
  change (∏ u, f u) = _
  rw [← prod_erase_mul _ _ (mem_univ (r 0)),e]
  simp [f,Model.doJoint,sdiff_singleton_eq_erase,he]

end Net

open Filter Topology

theorem limit_marg {P : ℝ → Bits 4 → ℝ} {Q : Bits 4 → ℝ}
    (t : ∀ x, Tendsto (fun u => P u x) (𝓝[>] 0) (𝓝 (Q x)))
    (s : Finset R) (z : Bits 4) :
    Tendsto (fun u => marg (P u) s z) (𝓝[>] 0) (𝓝 (marg Q s z)) :=
  tendsto_finsetSum _ (fun x _ => t x)

theorem limit_eval {P : ℝ → Bits 4 → ℝ} {Q : Bits 4 → ℝ}
    (pos : ∀ z, 0 < Q z)
    (t : ∀ x, Tendsto (fun u => P u x) (𝓝[>] 0) (𝓝 (Q x)))
    (A : Formula R) (z : Bits 4) :
    0 < A.eval Q z ∧ Tendsto (fun u => A.eval (P u) z) (𝓝[>] 0) (𝓝 (A.eval Q z)) := by
  induction A generalizing z with
  | prob v s =>
    have h (d : Finset R) : 0 < marg Q d z := marg_pos (fun x => (pos x).le) d (pos z)
    exact ⟨div_pos (h _) (h _), (limit_marg t _ z).div (limit_marg t s z) (h s).ne'⟩
  | mul a b ha hb => exact ⟨mul_pos (ha z).1 (hb z).1,(ha z).2.mul (hb z).2⟩
  | div a b ha hb => exact ⟨div_pos (ha z).1 (hb z).1,(ha z).2.div (hb z).2 (hb z).1.ne'⟩
  | sum s a ha =>
    exact ⟨sum_pos (fun x _ => (ha x).1) ⟨z,by simp⟩,tendsto_finsetSum _ (fun x _ => (ha x).2)⟩
end

/- Mix the tables with uniform noise of mass t. Validity for 0 < t < 1
forces equality at the limit by uniqueness. Only the projected law
needs to be positive in the limit. -/

section
open Filter Topology
namespace Net
variable {I : Type} [Fintype I] [DecidableEq I] {G : Graph I} {r : R → I} {m : ℕ}
variable (N : Net G r m)

def mix (p : Table m) (t : ℝ) (u : I) (x : N.State) (v : N.V u) : ℝ :=
  (1-t)*N.cpt p u x v + t / (Fintype.card (N.V u))

omit [Fintype I] in
theorem size_pos (u : I) : 0 < (Fintype.card (N.V u) : ℝ) := by
  have : Nonempty (N.V u) := ⟨N.emit (allYes,fun _ => false) u⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

def model {p : Table m} (hp : Proper p) (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    Model G N.V where
  cpt := N.mix p t
  local_ u x y e := by funext v; simp only [mix,N.loc p u x y e]
  pos u x v := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2.le)
    (N.nn hp u x v)) (div_pos ht.1 (N.size_pos u))
  norm u x := by
    unfold mix
    rw [sum_add_distrib,← mul_sum,N.norm hp,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_comm (Fintype.card (N.V u) : ℝ),div_mul_cancel₀ _ (N.size_pos u).ne',mul_one,sub_add_cancel]

theorem project_limit (acy : Acyclic G) {p : Table m} (fit : N.Fits p)
    (d : Bool) (z : Bits 4) :
    Tendsto (fun t => N.project (N.raw (N.mix p t) d) z)
      (𝓝[>] (0 : ℝ)) (𝓝 (law p d z : ℝ)) := by
  rw [← N.project_raw acy fit]
  unfold project
  apply tendsto_finsetSum
  intro x _
  unfold raw
  apply tendsto_finsetProd
  intro u _
  by_cases b : d = true ∧ u = r 0
  · simp only [ite_eq_left b]; exact tendsto_const_nhds
  simp only [ite_eq_right b,mix]
  have t : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have e := ((tendsto_const_nhds (x := (1:ℝ))).sub t).mul
    (tendsto_const_nhds (x := N.cpt p u x (x u)))
  simpa using e.add (t.div_const (Fintype.card (N.V u) : ℝ))

theorem passes (acy : Acyclic G) {p : Table m} (fit : N.Fits p) (hp : Proper p)
    (hv : Formula.Valid G N.V (F.map r) (r 0) (r 1)) : ¬disagrees p := by
  let P := fun t d => N.project (N.raw (N.mix p t) d)
  have lp : ∀ d z, Tendsto (fun t => P t d z) (𝓝[>] 0) (𝓝 (law p d z : ℝ)) :=
    N.project_limit acy fit
  have pos : ∀ z, 0 < (law p false z : ℝ) :=
    fun z => Rat.cast_pos.mpr (law_pos hp z)
  have l := (limit_eval (P := fun t => P t false) pos (lp false) F allYes).2
  have e := limit_marg (P := fun t => P t true) (lp true) {1} allYes
  have agree : (fun t => F.eval (P t false) allYes) =ᶠ[𝓝[>] 0]
      (fun t => marg (P t true) {1} allYes) := by
    apply (nhdsGT_basis (0 : ℝ)).eventually_iff.mpr
    refine ⟨1,zero_lt_one,?_⟩
    intro t ht
    let x : N.State := N.emit (allYes,fun _ => false)
    have ex : N.read x = allYes := N.read_emit _
    let M := N.model hp t ht
    have eq := hv M x
    rw [Model.effect,← N.raw_obs,← N.raw_do M x ex, N.project_eval,← image_singleton (f := r) (a := (1 : R)),
      N.project_marg,ex] at eq
    exact eq
  have q := tendsto_nhds_unique_of_eventuallyEq l e agree
  rw [Formula.eval_cast,marg_cast] at q
  exact fun h => h (Rat.cast_injective q)

end Net
end

/- A local input count depends only on bits received via the displayed
wires. The four counts determine the entire binary table. -/

section
theorem all4 {P : R → Prop} (t : P 0) (y : P 1) (a : P 2) (b : P 3) : ∀ i, P i := by
  intro i
  fin_cases i <;> assumption

def binary {m : ℕ} (t y a b : Wld m → ℕ) : Table m :=
  fun i w => coin (![t,y,a,b] i w)

namespace Net
variable {n m : ℕ} {G : Graph (Fin n)} {r : R → Fin n} (N : Net G r m)

def Uses (i : R) (f : Wld m → ℕ) : Prop := ∀ w v : Wld m,
  (∀ j, D G r j i → w.1 j = v.1 j) →
  (∀ k, Wire G r (N.src k) (r i) → w.2 k = v.2 k) → f w = f v

theorem none {i} : N.Uses i (fun _ => 0) := fun _ _ _ _ => rfl

theorem parent {i j} (h : D G r j i) :
    N.Uses i (fun w => (w.1 j).toNat) := fun _ _ a _ => congrArg _ (a j h)

theorem latent {i} (k : Fin m) (h : Wire G r (N.src k) (r i)) :
    N.Uses i (fun w => (w.2 k).toNat) := fun _ _ _ b => congrArg _ (b k h)

theorem plus {i f g} (a : N.Uses i f) (b : N.Uses i g) :
    N.Uses i (fun w => f w + g w) := fun w v c d => congrArg₂ _ (a w v c d) (b w v c d)

theorem reject (acy : Acyclic G) (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    {t y a b} (ut : N.Uses 0 t) (uy : N.Uses 1 y) (ua : N.Uses 2 a) (ub : N.Uses 3 b)
    (bad : disagrees (binary t y a b)) : False := by
  have each : ∀ i : R, N.Uses i (![t,y,a,b] i) := all4 ut uy ua ub
  have fit : N.Fits (binary t y a b) := fun i w v h l => congrArg coin (each i w v h l)
  exact N.passes acy fit (fun _ _ => coin_ok _) (hv N.size) bad
end Net
end

/- Path configurations excluded by validity. Each application of reject
checks a single rational inequality by kernel reduction. Extra paths
and edges are allowed throughout. -/

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

theorem forbid1 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ht_y : B G r 0 1) : False := by
  obtain ⟨u0,b0,e0t,e0y⟩ := ht_y
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) (N.latent 0 e0y) N.none N.none
    (by unfold disagrees; decide +kernel)

theorem forbid2 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hyt : D G r 1 0) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    (N.parent hyt) N.none N.none N.none
    (by unfold disagrees; decide +kernel)

theorem forbid3 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ha_b : B G r 2 3) (hy_a : B G r 1 2) : False := by
  obtain ⟨u0,b0,e0a,e0b⟩ := ha_b
  obtain ⟨u1,b1,e1y,e1a⟩ := hy_a
  let N : Net G r 2 := ⟨hr,![u0,u1],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    N.none (N.latent 1 e1y) (N.plus (N.latent 0 e0a) (N.latent 1 e1a)) (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid4 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ha_b : B G r 2 3) (hy_b : B G r 1 3) : False := by
  obtain ⟨u0,b0,e0a,e0b⟩ := ha_b
  obtain ⟨u1,b1,e1y,e1b⟩ := hy_b
  let N : Net G r 2 := ⟨hr,![u0,u1],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    N.none (N.latent 1 e1y) (N.latent 0 e0a) (N.plus (N.latent 0 e0b) (N.latent 1 e1b))
    (by unfold disagrees; decide +kernel)

theorem forbid5 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ha_b : B G r 2 3) (hya : D G r 1 2) : False := by
  obtain ⟨u0,b0,e0a,e0b⟩ := ha_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none N.none (N.plus (N.parent hya) (N.latent 0 e0a)) (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid6 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ha_b : B G r 2 3) (hyb : D G r 1 3) : False := by
  obtain ⟨u0,b0,e0a,e0b⟩ := ha_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none N.none (N.latent 0 e0a) (N.plus (N.parent hyb) (N.latent 0 e0b))
    (by unfold disagrees; decide +kernel)

theorem forbid7 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hy_b : B G r 1 3) : False := by
  obtain ⟨u0,b0,e0y,e0b⟩ := hy_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none (N.latent 0 e0y) N.none (N.plus (N.parent hab) (N.latent 0 e0b))
    (by unfold disagrees; decide +kernel)

theorem forbid8 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hyb : D G r 1 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none N.none N.none (N.plus (N.parent hab) (N.parent hyb))
    (by unfold disagrees; decide +kernel)

theorem forbid9 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hay : D G r 2 1) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    (N.parent hat) (N.parent hay) N.none N.none
    (by unfold disagrees; decide +kernel)

theorem forbid10 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hy_a : B G r 1 2) : False := by
  obtain ⟨u0,b0,e0y,e0a⟩ := hy_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.parent hat) (N.latent 0 e0y) (N.latent 0 e0a) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid11 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hya : D G r 1 2) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    (N.parent hat) N.none (N.parent hya) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid12 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (ht_a : B G r 0 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) (N.parent hay) (N.latent 0 e0a) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid13 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (hyb : D G r 1 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none (N.parent hay) N.none (N.parent hyb)
    (by unfold disagrees; decide +kernel)

theorem forbid14 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hy_a : B G r 1 2) : False := by
  obtain ⟨u0,b0,e0y,e0a⟩ := hy_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none (N.latent 0 e0y) (N.plus (N.parent hba) (N.latent 0 e0a)) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid15 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hya : D G r 1 2) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none N.none (N.plus (N.parent hba) (N.parent hya)) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid16 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (hby : D G r 3 1) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    (N.parent hbt) (N.parent hby) N.none N.none
    (by unfold disagrees; decide +kernel)

theorem forbid17 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (hy_b : B G r 1 3) : False := by
  obtain ⟨u0,b0,e0y,e0b⟩ := hy_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.parent hbt) (N.latent 0 e0y) N.none (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid18 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (hyb : D G r 1 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    (N.parent hbt) N.none N.none (N.parent hyb)
    (by unfold disagrees; decide +kernel)

theorem forbid19 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : D G r 3 1) (ht_b : B G r 0 3) : False := by
  obtain ⟨u0,b0,e0t,e0b⟩ := ht_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) (N.parent hby) N.none (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid20 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : D G r 3 1) (hya : D G r 1 2) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none (N.parent hby) (N.parent hya) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid21 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hy_a : B G r 1 2) (hyb : D G r 1 3) : False := by
  obtain ⟨u0,b0,e0y,e0a⟩ := hy_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none (N.latent 0 e0y) (N.latent 0 e0a) (N.parent hyb)
    (by unfold disagrees; decide +kernel)

theorem forbid22 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hy_b : B G r 1 3) (hya : D G r 1 2) : False := by
  obtain ⟨u0,b0,e0y,e0b⟩ := hy_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none (N.latent 0 e0y) (N.parent hya) (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid23 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hya : D G r 1 2) (hyb : D G r 1 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none N.none (N.parent hya) (N.parent hyb)
    (by unfold disagrees; decide +kernel)

theorem forbid24 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ha_b : B G r 2 3) (hay : D G r 2 1) (hbt : D G r 3 0) : False := by
  obtain ⟨u0,b0,e0a,e0b⟩ := ha_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.parent hbt) (N.parent hay) (N.latent 0 e0a) (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid25 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ha_b : B G r 2 3) (hay : D G r 2 1) (hby : D G r 3 1) : False := by
  obtain ⟨u0,b0,e0a,e0b⟩ := ha_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none (N.plus (N.parent hay) (N.parent hby)) (N.latent 0 e0a) (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid26 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ha_b : B G r 2 3) (hby : D G r 3 1) (ht_a : B G r 0 2) : False := by
  obtain ⟨u0,b0,e0a,e0b⟩ := ha_b
  obtain ⟨u1,b1,e1t,e1a⟩ := ht_a
  let N : Net G r 2 := ⟨hr,![u0,u1],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.latent 1 e1t) (N.parent hby) (N.plus (N.latent 0 e0a) (N.latent 1 e1a)) (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid27 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ha_b : B G r 2 3) (hby : D G r 3 1) (hta : D G r 0 2) : False := by
  obtain ⟨u0,b0,e0a,e0b⟩ := ha_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none (N.parent hby) (N.plus (N.parent hta) (N.latent 0 e0a)) (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid28 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ha_b : B G r 2 3) (hby : D G r 3 1) (htb : D G r 0 3) : False := by
  obtain ⟨u0,b0,e0a,e0b⟩ := ha_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none (N.parent hby) (N.latent 0 e0a) (N.plus (N.parent htb) (N.latent 0 e0b))
    (by unfold disagrees; decide +kernel)

theorem forbid29 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hay : D G r 2 1) (hbt : D G r 3 0) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    (N.parent hbt) (N.parent hay) N.none (N.parent hab)
    (by unfold disagrees; decide +kernel)

theorem forbid30 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hay : D G r 2 1) (hby : D G r 3 1) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none (N.plus (N.parent hay) (N.parent hby)) N.none (N.parent hab)
    (by unfold disagrees; decide +kernel)

theorem forbid31 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hbt : D G r 3 0) (hy_a : B G r 1 2) : False := by
  obtain ⟨u0,b0,e0y,e0a⟩ := hy_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.parent hbt) (N.latent 0 e0y) (N.latent 0 e0a) (N.parent hab)
    (by unfold disagrees; decide +kernel)

theorem forbid32 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hbt : D G r 3 0) (hya : D G r 1 2) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    (N.parent hbt) N.none (N.parent hya) (N.parent hab)
    (by unfold disagrees; decide +kernel)

theorem forbid33 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hby : D G r 3 1) (hta : D G r 0 2) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none (N.parent hby) (N.parent hta) (N.parent hab)
    (by unfold disagrees; decide +kernel)

theorem forbid34 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hby : D G r 3 1) (htb : D G r 0 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none (N.parent hby) N.none (N.plus (N.parent hab) (N.parent htb))
    (by unfold disagrees; decide +kernel)

theorem forbid35 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (hby : D G r 3 1) (hy_a : B G r 1 2) : False := by
  obtain ⟨u0,b0,e0y,e0a⟩ := hy_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none (N.plus (N.parent hby) (N.latent 0 e0y)) (N.latent 0 e0a) (N.parent hab)
    (by unfold disagrees; decide +kernel)

theorem forbid36 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hby : D G r 3 1) (htb : D G r 0 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    (N.parent hat) (N.parent hby) N.none (N.parent htb)
    (by unfold disagrees; decide +kernel)

theorem forbid37 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (htb : D G r 0 3) (hy_b : B G r 1 3) : False := by
  obtain ⟨u0,b0,e0y,e0b⟩ := hy_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.parent hat) (N.latent 0 e0y) N.none (N.plus (N.parent htb) (N.latent 0 e0b))
    (by unfold disagrees; decide +kernel)

theorem forbid38 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (htb : D G r 0 3) (hyb : D G r 1 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    (N.parent hat) N.none N.none (N.plus (N.parent htb) (N.parent hyb))
    (by unfold disagrees; decide +kernel)

theorem forbid39 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hat : D G r 2 0) (hty : D G r 0 1) (hyb : D G r 1 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    (N.parent hat) (N.parent hty) N.none (N.parent hyb)
    (by unfold disagrees; decide +kernel)

theorem forbid40 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (hba : D G r 3 2) (hbt : D G r 3 0) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    (N.parent hbt) (N.parent hay) (N.parent hba) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid41 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (hba : D G r 3 2) (hby : D G r 3 1) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none (N.plus (N.parent hay) (N.parent hby)) (N.parent hba) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid42 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (hba : D G r 3 2) (ht_b : B G r 0 3) : False := by
  obtain ⟨u0,b0,e0t,e0b⟩ := ht_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) (N.parent hay) (N.parent hba) (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid43 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hay : D G r 2 1) (hba : D G r 3 2) (hy_b : B G r 1 3) : False := by
  obtain ⟨u0,b0,e0y,e0b⟩ := hy_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none (N.plus (N.parent hay) (N.latent 0 e0y)) (N.parent hba) (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid44 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hby : D G r 3 1) (ht_a : B G r 0 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) (N.parent hby) (N.plus (N.parent hba) (N.latent 0 e0a)) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid45 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hby : D G r 3 1) (hta : D G r 0 2) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none (N.parent hby) (N.plus (N.parent hba) (N.parent hta)) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid46 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (ht_a : B G r 0 2) (hy_b : B G r 1 3) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  obtain ⟨u1,b1,e1y,e1b⟩ := hy_b
  let N : Net G r 2 := ⟨hr,![u0,u1],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) (N.latent 1 e1y) (N.plus (N.parent hba) (N.latent 0 e0a)) (N.latent 1 e1b)
    (by unfold disagrees; decide +kernel)

theorem forbid47 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (ht_a : B G r 0 2) (hyb : D G r 1 3) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) N.none (N.plus (N.parent hba) (N.latent 0 e0a)) (N.parent hyb)
    (by unfold disagrees; decide +kernel)

theorem forbid48 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hta : D G r 0 2) (hy_b : B G r 1 3) : False := by
  obtain ⟨u0,b0,e0y,e0b⟩ := hy_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none (N.latent 0 e0y) (N.plus (N.parent hba) (N.parent hta)) (N.latent 0 e0b)
    (by unfold disagrees; decide +kernel)

theorem forbid49 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hba : D G r 3 2) (hta : D G r 0 2) (hyb : D G r 1 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none N.none (N.plus (N.parent hba) (N.parent hta)) (N.parent hyb)
    (by unfold disagrees; decide +kernel)

theorem forbid50 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : D G r 3 1) (ht_a : B G r 0 2) (htb : D G r 0 3) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) (N.parent hby) (N.latent 0 e0a) (N.parent htb)
    (by unfold disagrees; decide +kernel)

theorem forbid51 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hby : D G r 3 1) (hta : D G r 0 2) (htb : D G r 0 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none (N.parent hby) (N.parent hta) (N.parent htb)
    (by unfold disagrees; decide +kernel)

theorem forbid52 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ht_a : B G r 0 2) (htb : D G r 0 3) (hy_b : B G r 1 3) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  obtain ⟨u1,b1,e1y,e1b⟩ := hy_b
  let N : Net G r 2 := ⟨hr,![u0,u1],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) (N.latent 1 e1y) (N.latent 0 e0a) (N.plus (N.parent htb) (N.latent 1 e1b))
    (by unfold disagrees; decide +kernel)

theorem forbid53 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ht_a : B G r 0 2) (htb : D G r 0 3) (hyb : D G r 1 3) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) N.none (N.latent 0 e0a) (N.plus (N.parent htb) (N.parent hyb))
    (by unfold disagrees; decide +kernel)

theorem forbid54 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ht_a : B G r 0 2) (hty : D G r 0 1) (hyb : D G r 1 3) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) (N.parent hty) (N.latent 0 e0a) (N.parent hyb)
    (by unfold disagrees; decide +kernel)

theorem forbid55 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ht_b : B G r 0 3) (hta : D G r 0 2) (hy_b : B G r 1 3) : False := by
  obtain ⟨u0,b0,e0t,e0b⟩ := ht_b
  obtain ⟨u1,b1,e1y,e1b⟩ := hy_b
  let N : Net G r 2 := ⟨hr,![u0,u1],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) (N.latent 1 e1y) (N.parent hta) (N.plus (N.latent 0 e0b) (N.latent 1 e1b))
    (by unfold disagrees; decide +kernel)

theorem forbid56 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ht_b : B G r 0 3) (hta : D G r 0 2) (hyb : D G r 1 3) : False := by
  obtain ⟨u0,b0,e0t,e0b⟩ := ht_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.latent 0 e0t) N.none (N.parent hta) (N.plus (N.parent hyb) (N.latent 0 e0b))
    (by unfold disagrees; decide +kernel)

theorem forbid57 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : D G r 0 2) (htb : D G r 0 3) (hy_b : B G r 1 3) : False := by
  obtain ⟨u0,b0,e0y,e0b⟩ := hy_b
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    N.none (N.latent 0 e0y) (N.parent hta) (N.plus (N.parent htb) (N.latent 0 e0b))
    (by unfold disagrees; decide +kernel)

theorem forbid58 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : D G r 0 2) (htb : D G r 0 3) (hyb : D G r 1 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none N.none (N.parent hta) (N.plus (N.parent htb) (N.parent hyb))
    (by unfold disagrees; decide +kernel)

theorem forbid59 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hta : D G r 0 2) (hty : D G r 0 1) (hyb : D G r 1 3) : False := by
  let N : Net G r 0 := ⟨hr,![],by intro k; fin_cases k⟩
  exact N.reject acy hv
    N.none (N.parent hty) (N.parent hta) (N.parent hyb)
    (by unfold disagrees; decide +kernel)

theorem forbid60 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (ht_a : B G r 0 2) (ht_b : B G r 0 3) (hy_a : B G r 1 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  obtain ⟨u1,b1,e1t,e1b⟩ := ht_b
  obtain ⟨u2,b2,e2y,e2a⟩ := hy_a
  let N : Net G r 3 := ⟨hr,![u0,u1,u2],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.plus (N.latent 0 e0t) (N.latent 1 e1t)) (N.latent 2 e2y) (N.plus (N.latent 0 e0a) (N.latent 2 e2a)) (N.plus (N.parent hab) (N.latent 1 e1b))
    (by unfold disagrees; decide +kernel)

theorem forbid61 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hab : D G r 2 3) (ht_a : B G r 0 2) (ht_b : B G r 0 3) (hya : D G r 1 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  obtain ⟨u1,b1,e1t,e1b⟩ := ht_b
  let N : Net G r 2 := ⟨hr,![u0,u1],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.plus (N.latent 0 e0t) (N.latent 1 e1t)) N.none (N.plus (N.parent hya) (N.latent 0 e0a)) (N.plus (N.parent hab) (N.latent 1 e1b))
    (by unfold disagrees; decide +kernel)

theorem forbid62 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (ht_a : B G r 0 2) (hta : D G r 0 2) (hy_a : B G r 1 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  obtain ⟨u1,b1,e1y,e1a⟩ := hy_a
  let N : Net G r 2 := ⟨hr,![u0,u1],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.plus (N.parent hbt) (N.latent 0 e0t)) (N.latent 1 e1y) (N.plus (N.plus (N.parent hta) (N.latent 0 e0a)) (N.latent 1 e1a)) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid63 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (ht_a : B G r 0 2) (hta : D G r 0 2) (hya : D G r 1 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.plus (N.parent hbt) (N.latent 0 e0t)) N.none (N.plus (N.plus (N.parent hta) (N.parent hya)) (N.latent 0 e0a)) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid64 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (hbt : D G r 3 0) (ht_a : B G r 0 2) (hty : D G r 0 1) (hya : D G r 1 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  let N : Net G r 1 := ⟨hr,![u0],by intro k; fin_cases k; assumption⟩
  exact N.reject acy hv
    (N.plus (N.parent hbt) (N.latent 0 e0t)) (N.parent hty) (N.plus (N.parent hya) (N.latent 0 e0a)) N.none
    (by unfold disagrees; decide +kernel)

theorem forbid65 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ht_a : B G r 0 2) (ht_b : B G r 0 3) (hta : D G r 0 2) (hy_a : B G r 1 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  obtain ⟨u1,b1,e1t,e1b⟩ := ht_b
  obtain ⟨u2,b2,e2y,e2a⟩ := hy_a
  let N : Net G r 3 := ⟨hr,![u0,u1,u2],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.plus (N.latent 0 e0t) (N.latent 1 e1t)) (N.latent 2 e2y) (N.plus (N.plus (N.parent hta) (N.latent 0 e0a)) (N.latent 2 e2a)) (N.latent 1 e1b)
    (by unfold disagrees; decide +kernel)

theorem forbid66 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ht_a : B G r 0 2) (ht_b : B G r 0 3) (hta : D G r 0 2) (hya : D G r 1 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  obtain ⟨u1,b1,e1t,e1b⟩ := ht_b
  let N : Net G r 2 := ⟨hr,![u0,u1],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.plus (N.latent 0 e0t) (N.latent 1 e1t)) N.none (N.plus (N.plus (N.parent hta) (N.parent hya)) (N.latent 0 e0a)) (N.latent 1 e1b)
    (by unfold disagrees; decide +kernel)

theorem forbid67 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ht_a : B G r 0 2) (ht_b : B G r 0 3) (htb : D G r 0 3) (hy_a : B G r 1 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  obtain ⟨u1,b1,e1t,e1b⟩ := ht_b
  obtain ⟨u2,b2,e2y,e2a⟩ := hy_a
  let N : Net G r 3 := ⟨hr,![u0,u1,u2],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.plus (N.latent 0 e0t) (N.latent 1 e1t)) (N.latent 2 e2y) (N.plus (N.latent 0 e0a) (N.latent 2 e2a)) (N.plus (N.parent htb) (N.latent 1 e1b))
    (by unfold disagrees; decide +kernel)

theorem forbid68 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ht_a : B G r 0 2) (ht_b : B G r 0 3) (htb : D G r 0 3) (hya : D G r 1 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  obtain ⟨u1,b1,e1t,e1b⟩ := ht_b
  let N : Net G r 2 := ⟨hr,![u0,u1],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.plus (N.latent 0 e0t) (N.latent 1 e1t)) N.none (N.plus (N.parent hya) (N.latent 0 e0a)) (N.plus (N.parent htb) (N.latent 1 e1b))
    (by unfold disagrees; decide +kernel)

theorem forbid69 (acy : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (ht_a : B G r 0 2) (ht_b : B G r 0 3) (hty : D G r 0 1) (hya : D G r 1 2) : False := by
  obtain ⟨u0,b0,e0t,e0a⟩ := ht_a
  obtain ⟨u1,b1,e1t,e1b⟩ := ht_b
  let N : Net G r 2 := ⟨hr,![u0,u1],by intro k; fin_cases k <;> assumption⟩
  exact N.reject acy hv
    (N.plus (N.latent 0 e0t) (N.latent 1 e1t)) (N.parent hty) (N.plus (N.parent hya) (N.latent 0 e0a)) (N.latent 1 e1b)
    (by unfold disagrees; decide +kernel)

end

/- Separation certificates. Each list records pairs on which D or B is
absent. The vectors give the role colors for the conjuncts of one
disjunct of C, in the order T, Y, A, B. -/

section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

abbrev Pairs := List (R × R)
def Absent (G : Graph (Fin n)) (r : R → Fin n) (d b : Pairs) :=
  (∀ e ∈ d, ¬ D G r e.1 e.2) ∧ (∀ e ∈ b, ¬ B G r e.1 e.2)

theorem paint (hr : Function.Injective r) {d b : Pairs} (h : Absent G r d b)
    (m : Mut 4) (x y s : List R) (f : R → ℕ)
    (ok : (∀ i ∈ x, f i = 1) ∧ (∀ i ∈ y, f i = 2) ∧
      (∀ i ∈ s, f i = 1 ∨ f i = 2) ∧
      (∀ i j, cutD m s f i j → (i,j) ∈ d) ∧
      (∀ i j, cutB m f i j → (i,j) ∈ b)) :
    (Crit.dsep m x y s).Holds G r :=
  colorSep hr m x y s f ok.1 ok.2.1 ok.2.2.1
    (fun i j e => h.1 _ (ok.2.2.2.1 i j e)) (fun i j e => h.2 _ (ok.2.2.2.2 i j e))

theorem close1 (hr : Function.Injective r)
    (h : Absent G r [(2,1),(3,1),(1,2),(1,3),(1,0)]
      [(0,1),(1,2),(1,3)]) : C.Holds G r := by
  unfold C
  right; left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,1,1]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [1] [3] [2,0] ![2,1,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close2 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,0),(3,2),(3,1),(1,3),(1,0)]
      [(2,3),(0,2),(0,1),(1,3)]) : C.Holds G r := by
  unfold C
  right; left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,2,1]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [1] [3] [2,0] ![2,1,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close3 (hr : Function.Injective r)
    (h : Absent G r [(2,0),(3,2),(3,0),(3,1),(1,3),(1,0)]
      [(2,3),(0,2),(0,1),(1,3)]) : C.Holds G r := by
  unfold C
  right; left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,2,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [1] [3] [2,0] ![2,1,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close4 (hr : Function.Injective r)
    (h : Absent G r [(2,0),(2,1),(3,2),(3,0),(3,1),(1,3),(1,0)]
      [(2,3),(0,3),(0,1),(1,3)]) : C.Holds G r := by
  unfold C
  right; left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,0,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [1] [3] [2,0] ![1,1,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close5 (hr : Function.Injective r)
    (h : Absent G r [(2,0),(3,2),(3,0),(3,1),(1,2),(1,3),(1,0)]
      [(0,2),(0,1),(1,2),(1,3)]) : C.Holds G r := by
  unfold C
  right; left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,2,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [1] [3] [2,0] ![2,1,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close6 (hr : Function.Injective r)
    (h : Absent G r [(2,0),(3,0),(3,1),(1,2),(1,3),(1,0)]
      [(0,2),(0,3),(0,1),(1,2),(1,3)]) : C.Holds G r := by
  unfold C
  right; left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [1] [3] [2,0] ![1,1,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close7 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,0),(2,1),(3,2),(3,0),(0,3),(1,2),(1,3),(1,0)]
      [(2,3),(0,3),(0,1)]) : C.Holds G r := by
  unfold C
  left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,0,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [3] [] ![1,0,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close8 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,0),(2,1),(3,0),(3,1),(0,2),(1,2),(1,0)]
      [(2,3),(0,2),(0,1),(1,2)]) : C.Holds G r := by
  unfold C
  right; right; left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,0,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [0,1] [3] ![2,2,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close9 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,0),(2,1),(3,0),(0,2),(1,2),(1,0)]
      [(2,3),(0,2),(0,3),(0,1),(1,2)]) : C.Holds G r := by
  unfold C
  right; right; left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,0,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [0,1] [3] ![2,2,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close10 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,0),(3,2),(3,0),(3,1),(0,2),(1,2),(1,3),(1,0)]
      [(2,3),(0,2),(0,1)]) : C.Holds G r := by
  unfold C
  left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,2,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [3] [] ![2,0,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close11 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,0),(3,2),(3,0),(0,2),(1,2),(1,3),(1,0)]
      [(2,3),(0,2),(0,3),(0,1)]) : C.Holds G r := by
  unfold C
  left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [3] [] ![2,0,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close12 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,0),(3,2),(3,0),(0,3),(1,2),(1,3),(1,0)]
      [(2,3),(0,2),(0,3),(0,1)]) : C.Holds G r := by
  unfold C
  left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [3] [] ![1,0,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close13 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,1),(3,2),(3,0),(0,3),(0,1),(1,2),(1,0)]
      [(2,3),(0,3),(0,1),(1,2)]) : C.Holds G r := by
  unfold C
  left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [3] [] ![1,2,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close14 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,1),(3,2),(3,0),(0,3),(1,2),(1,3),(1,0)]
      [(2,3),(0,3),(0,1),(1,2)]) : C.Holds G r := by
  unfold C
  left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [3] [] ![1,0,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close15 (hr : Function.Injective r)
    (h : Absent G r [(2,1),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)]
      [(0,2),(0,3),(0,1),(1,2),(1,3)]) : C.Holds G r := by
  unfold C
  right; right; right; left; refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · exact paint hr h ⟨[0],[]⟩ [0] [3] [] ![1,0,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [3] ![1,2,1,1]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [0] [3] [2] ![1,0,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [1] [2] [3,0] ![2,1,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close16 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,0),(2,1),(3,2),(3,0),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)]
      [(2,3),(0,1)]) : C.Holds G r := by
  unfold C
  left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,0,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [3] [] ![0,0,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close17 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,0),(2,1),(3,2),(3,1),(0,2),(0,3),(0,1),(1,3),(1,0)]
      [(2,3),(0,1),(1,3)]) : C.Holds G r := by
  unfold C
  left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,0,1]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [3] [] ![0,1,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close18 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,0),(2,1),(3,2),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)]
      [(2,3),(0,1),(1,3)]) : C.Holds G r := by
  unfold C
  left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,0,1]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [3] [] ![0,0,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close19 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,1),(3,2),(3,0),(3,1),(0,2),(0,3),(0,1),(1,2),(1,0)]
      [(2,3),(0,1),(1,2)]) : C.Holds G r := by
  unfold C
  left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,1,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [3] [] ![0,2,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close20 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,1),(3,2),(3,0),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)]
      [(2,3),(0,1),(1,2)]) : C.Holds G r := by
  unfold C
  left; refine ⟨?_ ,?_ ⟩
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [] ![1,2,1,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [2] [3] [] ![0,0,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close21 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,1),(3,0),(3,1),(0,2),(0,3),(0,1),(1,2),(1,0)]
      [(2,3),(0,2),(0,1),(1,2)]) : C.Holds G r := by
  unfold C
  right; right; right; right; refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · exact paint hr h ⟨[2],[]⟩ [2] [3] [] ![0,2,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[2]⟩ [2] [0,1] [3] ![2,2,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[2],[0]⟩ [0] [1] [2] ![1,2,1,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[2,0],[]⟩ [2] [1] [0] ![1,2,1,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close22 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,1),(3,0),(3,1),(0,2),(0,3),(1,2),(1,3),(1,0)]
      [(2,3),(0,2),(0,1),(1,2)]) : C.Holds G r := by
  unfold C
  right; right; right; right; refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · exact paint hr h ⟨[2],[]⟩ [2] [3] [] ![0,0,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[2]⟩ [2] [0,1] [3] ![2,2,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[2],[0]⟩ [0] [1] [2] ![1,2,1,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[2,0],[]⟩ [2] [1] [0] ![1,2,1,0]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close23 (hr : Function.Injective r)
    (h : Absent G r [(2,3),(2,1),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)]
      [(2,3),(0,2),(0,3),(0,1),(1,2)]) : C.Holds G r := by
  unfold C
  right; right; right; left; refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · exact paint hr h ⟨[0],[]⟩ [0] [3] [] ![1,0,0,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [3] ![1,2,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [0] [3] [2] ![1,0,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [1] [2] [3,0] ![2,1,2,1]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

theorem close24 (hr : Function.Injective r)
    (h : Absent G r [(2,1),(3,2),(3,0),(0,2),(0,3),(1,2),(1,3),(1,0)]
      [(2,3),(0,3),(0,1),(1,2),(1,3)]) : C.Holds G r := by
  unfold C
  right; right; right; left; refine ⟨?_ ,?_ ,?_ ,?_ ⟩
  · exact paint hr h ⟨[0],[]⟩ [0] [3] [] ![1,0,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[0]⟩ [0] [1] [3] ![1,2,1,1]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [0] [3] [2] ![1,0,1,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)
  · exact paint hr h ⟨[],[]⟩ [1] [2] [3,0] ![2,1,2,2]
      (by unfold cutD cutB; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel)

end

/- Propositional combination of the path implications. For example,
eta stands for a wire from T to A, and et_a stands for a common source
of wires to T and A. The f hypotheses are the counterexamples, the v
hypotheses exclude opposite wires, and the c hypotheses use the
separation certificates. -/

theorem cover (P ety eta etb eyt eya eyb eat eay eab ebt eby eba et_y et_a et_b ey_a ey_b ea_b : Prop)
    (f1 : et_y → False)
    (f2 : eyt → False)
    (f3 : ea_b → ey_a → False)
    (f4 : ea_b → ey_b → False)
    (f5 : ea_b → eya → False)
    (f6 : ea_b → eyb → False)
    (f7 : eab → ey_b → False)
    (f8 : eab → eyb → False)
    (f9 : eat → eay → False)
    (f10 : eat → ey_a → False)
    (f11 : eat → eya → False)
    (f12 : eay → et_a → False)
    (f13 : eay → eyb → False)
    (f14 : eba → ey_a → False)
    (f15 : eba → eya → False)
    (f16 : ebt → eby → False)
    (f17 : ebt → ey_b → False)
    (f18 : ebt → eyb → False)
    (f19 : eby → et_b → False)
    (f20 : eby → eya → False)
    (f21 : ey_a → eyb → False)
    (f22 : ey_b → eya → False)
    (f23 : eya → eyb → False)
    (f24 : ea_b → eay → ebt → False)
    (f25 : ea_b → eay → eby → False)
    (f26 : ea_b → eby → et_a → False)
    (f27 : ea_b → eby → eta → False)
    (f28 : ea_b → eby → etb → False)
    (f29 : eab → eay → ebt → False)
    (f30 : eab → eay → eby → False)
    (f31 : eab → ebt → ey_a → False)
    (f32 : eab → ebt → eya → False)
    (f33 : eab → eby → eta → False)
    (f34 : eab → eby → etb → False)
    (f35 : eab → eby → ey_a → False)
    (f36 : eat → eby → etb → False)
    (f37 : eat → etb → ey_b → False)
    (f38 : eat → etb → eyb → False)
    (f39 : eat → ety → eyb → False)
    (f40 : eay → eba → ebt → False)
    (f41 : eay → eba → eby → False)
    (f42 : eay → eba → et_b → False)
    (f43 : eay → eba → ey_b → False)
    (f44 : eba → eby → et_a → False)
    (f45 : eba → eby → eta → False)
    (f46 : eba → et_a → ey_b → False)
    (f47 : eba → et_a → eyb → False)
    (f48 : eba → eta → ey_b → False)
    (f49 : eba → eta → eyb → False)
    (f50 : eby → et_a → etb → False)
    (f51 : eby → eta → etb → False)
    (f52 : et_a → etb → ey_b → False)
    (f53 : et_a → etb → eyb → False)
    (f54 : et_a → ety → eyb → False)
    (f55 : et_b → eta → ey_b → False)
    (f56 : et_b → eta → eyb → False)
    (f57 : eta → etb → ey_b → False)
    (f58 : eta → etb → eyb → False)
    (f59 : eta → ety → eyb → False)
    (f60 : eab → et_a → et_b → ey_a → False)
    (f61 : eab → et_a → et_b → eya → False)
    (f62 : ebt → et_a → eta → ey_a → False)
    (f63 : ebt → et_a → eta → eya → False)
    (f64 : ebt → et_a → ety → eya → False)
    (f65 : et_a → et_b → eta → ey_a → False)
    (f66 : et_a → et_b → eta → eya → False)
    (f67 : et_a → et_b → etb → ey_a → False)
    (f68 : et_a → et_b → etb → eya → False)
    (f69 : et_a → et_b → ety → eya → False)
    (v1 : eab → eba → False)
    (v2 : eat → eta → False)
    (v3 : eay → eya → False)
    (v4 : ebt → etb → False)
    (v5 : eby → eyb → False)
    (c1 : ¬eay → ¬eby → ¬et_y → ¬ey_a → ¬ey_b → ¬eya → ¬eyb → ¬eyt → P)
    (c2 : ¬ea_b → ¬eab → ¬eat → ¬eba → ¬eby → ¬et_a → ¬et_y → ¬ey_b → ¬eyb → ¬eyt → P)
    (c3 : ¬ea_b → ¬eat → ¬eba → ¬ebt → ¬eby → ¬et_a → ¬et_y → ¬ey_b → ¬eyb → ¬eyt → P)
    (c4 : ¬ea_b → ¬eat → ¬eay → ¬eba → ¬ebt → ¬eby → ¬et_b → ¬et_y → ¬ey_b → ¬eyb → ¬eyt → P)
    (c5 : ¬eat → ¬eba → ¬ebt → ¬eby → ¬et_a → ¬et_y → ¬ey_a → ¬ey_b → ¬eya → ¬eyb → ¬eyt → P)
    (c6 : ¬eat → ¬ebt → ¬eby → ¬et_a → ¬et_b → ¬et_y → ¬ey_a → ¬ey_b → ¬eya → ¬eyb → ¬eyt → P)
    (c7 : ¬ea_b → ¬eab → ¬eat → ¬eay → ¬eba → ¬ebt → ¬et_b → ¬et_y → ¬etb → ¬eya → ¬eyb → ¬eyt → P)
    (c8 : ¬ea_b → ¬eab → ¬eat → ¬eay → ¬ebt → ¬eby → ¬et_a → ¬et_y → ¬eta → ¬ey_a → ¬eya → ¬eyt → P)
    (c9 : ¬ea_b → ¬eab → ¬eat → ¬eay → ¬ebt → ¬et_a → ¬et_b → ¬et_y → ¬eta → ¬ey_a → ¬eya → ¬eyt → P)
    (c10 : ¬ea_b → ¬eab → ¬eat → ¬eba → ¬ebt → ¬eby → ¬et_a → ¬et_y → ¬eta → ¬eya → ¬eyb → ¬eyt → P)
    (c11 : ¬ea_b → ¬eab → ¬eat → ¬eba → ¬ebt → ¬et_a → ¬et_b → ¬et_y → ¬eta → ¬eya → ¬eyb → ¬eyt → P)
    (c12 : ¬ea_b → ¬eab → ¬eat → ¬eba → ¬ebt → ¬et_a → ¬et_b → ¬et_y → ¬etb → ¬eya → ¬eyb → ¬eyt → P)
    (c13 : ¬ea_b → ¬eab → ¬eay → ¬eba → ¬ebt → ¬et_b → ¬et_y → ¬etb → ¬ety → ¬ey_a → ¬eya → ¬eyt → P)
    (c14 : ¬ea_b → ¬eab → ¬eay → ¬eba → ¬ebt → ¬et_b → ¬et_y → ¬etb → ¬ey_a → ¬eya → ¬eyb → ¬eyt → P)
    (c15 : ¬eay → ¬ebt → ¬et_a → ¬et_b → ¬et_y → ¬eta → ¬etb → ¬ey_a → ¬ey_b → ¬eya → ¬eyb → ¬eyt → P)
    (c16 : ¬ea_b → ¬eab → ¬eat → ¬eay → ¬eba → ¬ebt → ¬eby → ¬et_y → ¬eta → ¬etb → ¬eya → ¬eyb → ¬eyt → P)
    (c17 : ¬ea_b → ¬eab → ¬eat → ¬eay → ¬eba → ¬eby → ¬et_y → ¬eta → ¬etb → ¬ety → ¬ey_b → ¬eyb → ¬eyt → P)
    (c18 : ¬ea_b → ¬eab → ¬eat → ¬eay → ¬eba → ¬eby → ¬et_y → ¬eta → ¬etb → ¬ey_b → ¬eya → ¬eyb → ¬eyt → P)
    (c19 : ¬ea_b → ¬eab → ¬eay → ¬eba → ¬ebt → ¬eby → ¬et_y → ¬eta → ¬etb → ¬ety → ¬ey_a → ¬eya → ¬eyt → P)
    (c20 : ¬ea_b → ¬eab → ¬eay → ¬eba → ¬ebt → ¬eby → ¬et_y → ¬eta → ¬etb → ¬ey_a → ¬eya → ¬eyb → ¬eyt → P)
    (c21 : ¬ea_b → ¬eab → ¬eay → ¬ebt → ¬eby → ¬et_a → ¬et_y → ¬eta → ¬etb → ¬ety → ¬ey_a → ¬eya → ¬eyt → P)
    (c22 : ¬ea_b → ¬eab → ¬eay → ¬ebt → ¬eby → ¬et_a → ¬et_y → ¬eta → ¬etb → ¬ey_a → ¬eya → ¬eyb → ¬eyt → P)
    (c23 : ¬ea_b → ¬eab → ¬eay → ¬ebt → ¬et_a → ¬et_b → ¬et_y → ¬eta → ¬etb → ¬ey_a → ¬eya → ¬eyb → ¬eyt → P)
    (c24 : ¬ea_b → ¬eay → ¬eba → ¬ebt → ¬et_b → ¬et_y → ¬eta → ¬etb → ¬ey_a → ¬ey_b → ¬eya → ¬eyb → ¬eyt → P)
    : P := by
  have nt_y : ¬et_y := (fun pt_y => f1 pt_y)
  have nyt : ¬eyt := (fun pyt => f2 pyt)
  rcases Classical.em eyb with pyb|nyb
  · have na_b : ¬ea_b := (fun pa_b => f6 pa_b pyb)
    have nab : ¬eab := (fun pab => f8 pab pyb)
    have nay : ¬eay := (fun pay => f13 pay pyb)
    have nbt : ¬ebt := (fun pbt => f18 pbt pyb)
    have ny_a : ¬ey_a := (fun py_a => f21 py_a pyb)
    have nya : ¬eya := (fun pya => f23 pya pyb)
    have nby : ¬eby := (fun pby => v5 pby pyb)
    rcases Classical.em eta with pta|nta
    · have nba : ¬eba := (fun pba => f49 pba pta pyb)
      have nt_b : ¬et_b := (fun pt_b => f56 pt_b pta pyb)
      have ntb : ¬etb := (fun ptb => f58 pta ptb pyb)
      have nty : ¬ety := (fun pty => f59 pta pty pyb)
      exact c13 na_b nab nay nba nbt nt_b nt_y ntb nty ny_a nya nyt
    · rcases Classical.em et_a with pt_a|nt_a
      · have nba : ¬eba := (fun pba => f47 pba pt_a pyb)
        have ntb : ¬etb := (fun ptb => f53 pt_a ptb pyb)
        have nty : ¬ety := (fun pty => f54 pt_a pty pyb)
        exact c19 na_b nab nay nba nbt nby nt_y nta ntb nty ny_a nya nyt
      · rcases Classical.em eat with pat|nat
        · have ntb : ¬etb := (fun ptb => f38 pat ptb pyb)
          have nty : ¬ety := (fun pty => f39 pat pty pyb)
          exact c21 na_b nab nay nbt nby nt_a nt_y nta ntb nty ny_a nya nyt
        · exact c8 na_b nab nat nay nbt nby nt_a nt_y nta ny_a nya nyt
  · rcases Classical.em eby with pby|nby
    · have nbt : ¬ebt := (fun pbt => f16 pbt pby)
      have nt_b : ¬et_b := (fun pt_b => f19 pby pt_b)
      have nya : ¬eya := (fun pya => f20 pby pya)
      rcases Classical.em etb with ptb|ntb
      · have na_b : ¬ea_b := (fun pa_b => f28 pa_b pby ptb)
        have nab : ¬eab := (fun pab => f34 pab pby ptb)
        have nat : ¬eat := (fun pat => f36 pat pby ptb)
        have nt_a : ¬et_a := (fun pt_a => f50 pby pt_a ptb)
        have nta : ¬eta := (fun pta => f51 pby pta ptb)
        rcases Classical.em eba with pba|nba
        · have ny_a : ¬ey_a := (fun py_a => f14 pba py_a)
          have nay : ¬eay := (fun pay => f41 pay pba pby)
          exact c9 na_b nab nat nay nbt nt_a nt_b nt_y nta ny_a nya nyt
        · exact c11 na_b nab nat nba nbt nt_a nt_b nt_y nta nya nyb nyt
      · rcases Classical.em eba with pba|nba
        · have ny_a : ¬ey_a := (fun py_a => f14 pba py_a)
          have nay : ¬eay := (fun pay => f41 pay pba pby)
          have nt_a : ¬et_a := (fun pt_a => f44 pba pby pt_a)
          have nta : ¬eta := (fun pta => f45 pba pby pta)
          have nab : ¬eab := (fun pab => v1 pab pba)
          rcases Classical.em ea_b with pa_b|na_b
          · have ny_b : ¬ey_b := (fun py_b => f4 pa_b py_b)
            exact c15 nay nbt nt_a nt_b nt_y nta ntb ny_a ny_b nya nyb nyt
          · exact c23 na_b nab nay nbt nt_a nt_b nt_y nta ntb ny_a nya nyb nyt
        · rcases Classical.em ea_b with pa_b|na_b
          · have ny_a : ¬ey_a := (fun py_a => f3 pa_b py_a)
            have ny_b : ¬ey_b := (fun py_b => f4 pa_b py_b)
            have nay : ¬eay := (fun pay => f25 pa_b pay pby)
            have nt_a : ¬et_a := (fun pt_a => f26 pa_b pby pt_a)
            have nta : ¬eta := (fun pta => f27 pa_b pby pta)
            exact c15 nay nbt nt_a nt_b nt_y nta ntb ny_a ny_b nya nyb nyt
          · rcases Classical.em eab with pab|nab
            · have ny_b : ¬ey_b := (fun py_b => f7 pab py_b)
              have nay : ¬eay := (fun pay => f30 pab pay pby)
              have nta : ¬eta := (fun pta => f33 pab pby pta)
              have ny_a : ¬ey_a := (fun py_a => f35 pab pby py_a)
              exact c24 na_b nay nba nbt nt_b nt_y nta ntb ny_a ny_b nya nyb nyt
            · rcases Classical.em eat with pat|nat
              · have nay : ¬eay := (fun pay => f9 pat pay)
                have ny_a : ¬ey_a := (fun py_a => f10 pat py_a)
                exact c14 na_b nab nay nba nbt nt_b nt_y ntb ny_a nya nyb nyt
              · rcases Classical.em eay with pay|nay
                · have nt_a : ¬et_a := (fun pt_a => f12 pay pt_a)
                  exact c12 na_b nab nat nba nbt nt_a nt_b nt_y ntb nya nyb nyt
                · exact c7 na_b nab nat nay nba nbt nt_b nt_y ntb nya nyb nyt
    · rcases Classical.em ey_b with py_b|ny_b
      · have na_b : ¬ea_b := (fun pa_b => f4 pa_b py_b)
        have nab : ¬eab := (fun pab => f7 pab py_b)
        have nbt : ¬ebt := (fun pbt => f17 pbt py_b)
        have nya : ¬eya := (fun pya => f22 py_b pya)
        rcases Classical.em eba with pba|nba
        · have ny_a : ¬ey_a := (fun py_a => f14 pba py_a)
          have nay : ¬eay := (fun pay => f43 pay pba py_b)
          have nt_a : ¬et_a := (fun pt_a => f46 pba pt_a py_b)
          have nta : ¬eta := (fun pta => f48 pba pta py_b)
          rcases Classical.em etb with ptb|ntb
          · have nat : ¬eat := (fun pat => f37 pat ptb py_b)
            exact c8 na_b nab nat nay nbt nby nt_a nt_y nta ny_a nya nyt
          · exact c22 na_b nab nay nbt nby nt_a nt_y nta ntb ny_a nya nyb nyt
        · rcases Classical.em eat with pat|nat
          · have nay : ¬eay := (fun pay => f9 pat pay)
            have ny_a : ¬ey_a := (fun py_a => f10 pat py_a)
            have ntb : ¬etb := (fun ptb => f37 pat ptb py_b)
            have nta : ¬eta := (fun pta => v2 pat pta)
            exact c20 na_b nab nay nba nbt nby nt_y nta ntb ny_a nya nyb nyt
          · rcases Classical.em eta with pta|nta
            · have nt_b : ¬et_b := (fun pt_b => f55 pt_b pta py_b)
              have ntb : ¬etb := (fun ptb => f57 pta ptb py_b)
              rcases Classical.em eay with pay|nay
              · have nt_a : ¬et_a := (fun pt_a => f12 pay pt_a)
                exact c12 na_b nab nat nba nbt nt_a nt_b nt_y ntb nya nyb nyt
              · exact c7 na_b nab nat nay nba nbt nt_b nt_y ntb nya nyb nyt
            · rcases Classical.em et_a with pt_a|nt_a
              · have nay : ¬eay := (fun pay => f12 pay pt_a)
                have ntb : ¬etb := (fun ptb => f52 pt_a ptb py_b)
                exact c16 na_b nab nat nay nba nbt nby nt_y nta ntb nya nyb nyt
              · exact c10 na_b nab nat nba nbt nby nt_a nt_y nta nya nyb nyt
      · rcases Classical.em eya with pya|nya
        · have na_b : ¬ea_b := (fun pa_b => f5 pa_b pya)
          have nat : ¬eat := (fun pat => f11 pat pya)
          have nba : ¬eba := (fun pba => f15 pba pya)
          have nay : ¬eay := (fun pay => v3 pay pya)
          rcases Classical.em ebt with pbt|nbt
          · have nab : ¬eab := (fun pab => f32 pab pbt pya)
            have ntb : ¬etb := (fun ptb => v4 pbt ptb)
            rcases Classical.em et_a with pt_a|nt_a
            · have nta : ¬eta := (fun pta => f63 pbt pt_a pta pya)
              have nty : ¬ety := (fun pty => f64 pbt pt_a pty pya)
              exact c17 na_b nab nat nay nba nby nt_y nta ntb nty ny_b nyb nyt
            · exact c2 na_b nab nat nba nby nt_a nt_y ny_b nyb nyt
          · rcases Classical.em et_a with pt_a|nt_a
            · rcases Classical.em et_b with pt_b|nt_b
              · have nab : ¬eab := (fun pab => f61 pab pt_a pt_b pya)
                have nta : ¬eta := (fun pta => f66 pt_a pt_b pta pya)
                have ntb : ¬etb := (fun ptb => f68 pt_a pt_b ptb pya)
                have nty : ¬ety := (fun pty => f69 pt_a pt_b pty pya)
                exact c17 na_b nab nat nay nba nby nt_y nta ntb nty ny_b nyb nyt
              · exact c4 na_b nat nay nba nbt nby nt_b nt_y ny_b nyb nyt
            · exact c3 na_b nat nba nbt nby nt_a nt_y ny_b nyb nyt
        · rcases Classical.em ey_a with py_a|ny_a
          · have na_b : ¬ea_b := (fun pa_b => f3 pa_b py_a)
            have nat : ¬eat := (fun pat => f10 pat py_a)
            have nba : ¬eba := (fun pba => f14 pba py_a)
            rcases Classical.em ebt with pbt|nbt
            · have nab : ¬eab := (fun pab => f31 pab pbt py_a)
              have ntb : ¬etb := (fun ptb => v4 pbt ptb)
              rcases Classical.em et_a with pt_a|nt_a
              · have nay : ¬eay := (fun pay => f12 pay pt_a)
                have nta : ¬eta := (fun pta => f62 pbt pt_a pta py_a)
                exact c18 na_b nab nat nay nba nby nt_y nta ntb ny_b nya nyb nyt
              · exact c2 na_b nab nat nba nby nt_a nt_y ny_b nyb nyt
            · rcases Classical.em et_a with pt_a|nt_a
              · have nay : ¬eay := (fun pay => f12 pay pt_a)
                rcases Classical.em et_b with pt_b|nt_b
                · have nab : ¬eab := (fun pab => f60 pab pt_a pt_b py_a)
                  have nta : ¬eta := (fun pta => f65 pt_a pt_b pta py_a)
                  have ntb : ¬etb := (fun ptb => f67 pt_a pt_b ptb py_a)
                  exact c16 na_b nab nat nay nba nbt nby nt_y nta ntb nya nyb nyt
                · exact c4 na_b nat nay nba nbt nby nt_b nt_y ny_b nyb nyt
              · exact c3 na_b nat nba nbt nby nt_a nt_y ny_b nyb nyt
          · rcases Classical.em eay with pay|nay
            · have nat : ¬eat := (fun pat => f9 pat pay)
              have nt_a : ¬et_a := (fun pt_a => f12 pay pt_a)
              rcases Classical.em ebt with pbt|nbt
              · have na_b : ¬ea_b := (fun pa_b => f24 pa_b pay pbt)
                have nab : ¬eab := (fun pab => f29 pab pay pbt)
                have nba : ¬eba := (fun pba => f40 pay pba pbt)
                exact c2 na_b nab nat nba nby nt_a nt_y ny_b nyb nyt
              · rcases Classical.em eba with pba|nba
                · have nt_b : ¬et_b := (fun pt_b => f42 pay pba pt_b)
                  exact c6 nat nbt nby nt_a nt_b nt_y ny_a ny_b nya nyb nyt
                · exact c5 nat nba nbt nby nt_a nt_y ny_a ny_b nya nyb nyt
            · exact c1 nay nby nt_y ny_a ny_b nya nyb nyt

/- Instantiate the path implications in an arbitrary acyclic graph. -/

theorem noReturn {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} (acy : Acyclic G)
    {i j : R} (h : D G r i j) (k : D G r j i) : False := by
  obtain ⟨a,ha⟩ := acy
  exact Nat.lt_asymm (Wire.lt ha h) (Wire.lt ha k)

theorem necessary : Formula.Necessary F C := by
  intro n G acy r hr hv
  refine cover (C.Holds G r)
    (D G r 0 1) (D G r 0 2) (D G r 0 3) (D G r 1 0)
    (D G r 1 2) (D G r 1 3) (D G r 2 0) (D G r 2 1)
    (D G r 2 3) (D G r 3 0) (D G r 3 1) (D G r 3 2)
    (B G r 0 1) (B G r 0 2) (B G r 0 3) (B G r 1 2)
    (B G r 1 3) (B G r 2 3)
    (forbid1 acy hr hv) (forbid2 acy hr hv) (forbid3 acy hr hv)
    (forbid4 acy hr hv) (forbid5 acy hr hv) (forbid6 acy hr hv)
    (forbid7 acy hr hv) (forbid8 acy hr hv) (forbid9 acy hr hv)
    (forbid10 acy hr hv) (forbid11 acy hr hv) (forbid12 acy hr hv)
    (forbid13 acy hr hv) (forbid14 acy hr hv) (forbid15 acy hr hv)
    (forbid16 acy hr hv) (forbid17 acy hr hv) (forbid18 acy hr hv)
    (forbid19 acy hr hv) (forbid20 acy hr hv) (forbid21 acy hr hv)
    (forbid22 acy hr hv) (forbid23 acy hr hv) (forbid24 acy hr hv)
    (forbid25 acy hr hv) (forbid26 acy hr hv) (forbid27 acy hr hv)
    (forbid28 acy hr hv) (forbid29 acy hr hv) (forbid30 acy hr hv)
    (forbid31 acy hr hv) (forbid32 acy hr hv) (forbid33 acy hr hv)
    (forbid34 acy hr hv) (forbid35 acy hr hv) (forbid36 acy hr hv)
    (forbid37 acy hr hv) (forbid38 acy hr hv) (forbid39 acy hr hv)
    (forbid40 acy hr hv) (forbid41 acy hr hv) (forbid42 acy hr hv)
    (forbid43 acy hr hv) (forbid44 acy hr hv) (forbid45 acy hr hv)
    (forbid46 acy hr hv) (forbid47 acy hr hv) (forbid48 acy hr hv)
    (forbid49 acy hr hv) (forbid50 acy hr hv) (forbid51 acy hr hv)
    (forbid52 acy hr hv) (forbid53 acy hr hv) (forbid54 acy hr hv)
    (forbid55 acy hr hv) (forbid56 acy hr hv) (forbid57 acy hr hv)
    (forbid58 acy hr hv) (forbid59 acy hr hv) (forbid60 acy hr hv)
    (forbid61 acy hr hv) (forbid62 acy hr hv) (forbid63 acy hr hv)
    (forbid64 acy hr hv) (forbid65 acy hr hv) (forbid66 acy hr hv)
    (forbid67 acy hr hv) (forbid68 acy hr hv) (forbid69 acy hr hv)
    (noReturn acy) (noReturn acy) (noReturn acy) (noReturn acy) (noReturn acy)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro nay nby nt_y ny_a ny_b nya nyb nyt
    apply close1 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nay, nby, nya, nyb, nyt⟩, ⟨nt_y, ny_a, ny_b⟩⟩
  · intro na_b nab nat nba nby nt_a nt_y ny_b nyb nyt
    apply close2 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nat, nba, nby, nyb, nyt⟩, ⟨na_b, nt_a, nt_y, ny_b⟩⟩
  · intro na_b nat nba nbt nby nt_a nt_y ny_b nyb nyt
    apply close3 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nat, nba, nbt, nby, nyb, nyt⟩, ⟨na_b, nt_a, nt_y, ny_b⟩⟩
  · intro na_b nat nay nba nbt nby nt_b nt_y ny_b nyb nyt
    apply close4 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nat, nay, nba, nbt, nby, nyb, nyt⟩, ⟨na_b, nt_b, nt_y, ny_b⟩⟩
  · intro nat nba nbt nby nt_a nt_y ny_a ny_b nya nyb nyt
    apply close5 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nat, nba, nbt, nby, nya, nyb, nyt⟩, ⟨nt_a, nt_y, ny_a, ny_b⟩⟩
  · intro nat nbt nby nt_a nt_b nt_y ny_a ny_b nya nyb nyt
    apply close6 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nat, nbt, nby, nya, nyb, nyt⟩, ⟨nt_a, nt_b, nt_y, ny_a, ny_b⟩⟩
  · intro na_b nab nat nay nba nbt nt_b nt_y ntb nya nyb nyt
    apply close7 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nat, nay, nba, nbt, ntb, nya, nyb, nyt⟩, ⟨na_b, nt_b, nt_y⟩⟩
  · intro na_b nab nat nay nbt nby nt_a nt_y nta ny_a nya nyt
    apply close8 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nat, nay, nbt, nby, nta, nya, nyt⟩, ⟨na_b, nt_a, nt_y, ny_a⟩⟩
  · intro na_b nab nat nay nbt nt_a nt_b nt_y nta ny_a nya nyt
    apply close9 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nat, nay, nbt, nta, nya, nyt⟩, ⟨na_b, nt_a, nt_b, nt_y, ny_a⟩⟩
  · intro na_b nab nat nba nbt nby nt_a nt_y nta nya nyb nyt
    apply close10 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nat, nba, nbt, nby, nta, nya, nyb, nyt⟩, ⟨na_b, nt_a, nt_y⟩⟩
  · intro na_b nab nat nba nbt nt_a nt_b nt_y nta nya nyb nyt
    apply close11 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nat, nba, nbt, nta, nya, nyb, nyt⟩, ⟨na_b, nt_a, nt_b, nt_y⟩⟩
  · intro na_b nab nat nba nbt nt_a nt_b nt_y ntb nya nyb nyt
    apply close12 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nat, nba, nbt, ntb, nya, nyb, nyt⟩, ⟨na_b, nt_a, nt_b, nt_y⟩⟩
  · intro na_b nab nay nba nbt nt_b nt_y ntb nty ny_a nya nyt
    apply close13 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nay, nba, nbt, ntb, nty, nya, nyt⟩, ⟨na_b, nt_b, nt_y, ny_a⟩⟩
  · intro na_b nab nay nba nbt nt_b nt_y ntb ny_a nya nyb nyt
    apply close14 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nay, nba, nbt, ntb, nya, nyb, nyt⟩, ⟨na_b, nt_b, nt_y, ny_a⟩⟩
  · intro nay nbt nt_a nt_b nt_y nta ntb ny_a ny_b nya nyb nyt
    apply close15 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nay, nbt, nta, ntb, nya, nyb, nyt⟩, ⟨nt_a, nt_b, nt_y, ny_a, ny_b⟩⟩
  · intro na_b nab nat nay nba nbt nby nt_y nta ntb nya nyb nyt
    apply close16 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nat, nay, nba, nbt, nby, nta, ntb, nya, nyb, nyt⟩, ⟨na_b, nt_y⟩⟩
  · intro na_b nab nat nay nba nby nt_y nta ntb nty ny_b nyb nyt
    apply close17 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nat, nay, nba, nby, nta, ntb, nty, nyb, nyt⟩, ⟨na_b, nt_y, ny_b⟩⟩
  · intro na_b nab nat nay nba nby nt_y nta ntb ny_b nya nyb nyt
    apply close18 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nat, nay, nba, nby, nta, ntb, nya, nyb, nyt⟩, ⟨na_b, nt_y, ny_b⟩⟩
  · intro na_b nab nay nba nbt nby nt_y nta ntb nty ny_a nya nyt
    apply close19 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nay, nba, nbt, nby, nta, ntb, nty, nya, nyt⟩, ⟨na_b, nt_y, ny_a⟩⟩
  · intro na_b nab nay nba nbt nby nt_y nta ntb ny_a nya nyb nyt
    apply close20 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nay, nba, nbt, nby, nta, ntb, nya, nyb, nyt⟩, ⟨na_b, nt_y, ny_a⟩⟩
  · intro na_b nab nay nbt nby nt_a nt_y nta ntb nty ny_a nya nyt
    apply close21 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nay, nbt, nby, nta, ntb, nty, nya, nyt⟩, ⟨na_b, nt_a, nt_y, ny_a⟩⟩
  · intro na_b nab nay nbt nby nt_a nt_y nta ntb ny_a nya nyb nyt
    apply close22 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nay, nbt, nby, nta, ntb, nya, nyb, nyt⟩, ⟨na_b, nt_a, nt_y, ny_a⟩⟩
  · intro na_b nab nay nbt nt_a nt_b nt_y nta ntb ny_a nya nyb nyt
    apply close23 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nab, nay, nbt, nta, ntb, nya, nyb, nyt⟩, ⟨na_b, nt_a, nt_b, nt_y, ny_a⟩⟩
  · intro na_b nay nba nbt nt_b nt_y nta ntb ny_a ny_b nya nyb nyt
    apply close24 hr
    simp only [Absent, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨nay, nba, nbt, nta, ntb, nya, nyb, nyt⟩, ⟨na_b, nt_b, nt_y, ny_a, ny_b⟩⟩

end

end IdTheory.Discovered.Shape28

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape28.F IdTheory.Discovered.Shape28.C :=
  IdTheory.Discovered.Shape28.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape28.F IdTheory.Discovered.Shape28.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape28.necessary

#print axioms IdTheory.Discovered.Shape28.necessary
