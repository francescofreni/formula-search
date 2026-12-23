import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape48

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | t) P(y | a, b) (sum_{t} P(b | a, t) P(t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0}) (.mul (.prob 1 {2, 3}) (.sum {0} (.mul (.prob 3 {0, 2}) (.prob 0 ∅))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({A} ⊥ {T} | {} in G) ∨ (({A} ⊥ {Y} | {} in G) ∧ (({T} ⊥ {B} | {A} in G) ∨ ({B} ⊥ {Y} | {A} in G))))) ∨ (({T} ⊥ {Y} | {A, B} in G) ∧ ({T} ⊥ {A} | {} in G[under T]) ∧ ({A} ⊥ {Y} | {T} in G[under A]) ∧ ¬(T ∈ An(Y) in G[bar A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.dsep ⟨[], []⟩ [2] [0] []) (.and (.dsep ⟨[], []⟩ [2] [1] []) (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [3] [1] [2]))))) (.and (.dsep ⟨[], []⟩ [0] [1] [2, 3]) (.and (.dsep ⟨[], [0]⟩ [0] [2] []) (.and (.dsep ⟨[], [2]⟩ [2] [1] [0]) (.not (.anc ⟨[2], []⟩ 0 1))))))

/- The proof uses only path facts about the four distinguished nodes.
D a b means that a signal can travel from a to b without passing through
another role. H a b means that both can receive a signal from one hidden
source. Each path can have arbitrary length.

For a separation certificate, L and M are disjoint sets of roles that
cover the two endpoints and the conditioning roles. Extend each set to
the hidden nodes with paths into it. Closure under parents away from the
cuts puts every relevant ancestor on some side. Apart ensures the sides
stay disjoint, and a moral step avoiding the conditioning set preserves
the side. This works directly with the finite iterations in DSepDir. -/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

abbrev R := Fin 4
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def Hidden (r : R → Fin n) (i : Fin n) := ∀ a, i ≠ r a

/-- Nonempty directed path with all interior nodes hidden. -/
inductive Wire (G : Graph (Fin n)) (r : R → Fin n) (i : Fin n) : Fin n → Prop
  | edge {j} : i ∈ G j → Wire G r i j
  | step {j k} : Hidden r j → Wire G r i j → j ∈ G k → Wire G r i k

def D (G : Graph (Fin n)) (r : R → Fin n) (a b : R) := Wire G r (r a) (r b)
def H (G : Graph (Fin n)) (r : R → Fin n) (a b : R) :=
  ∃ i, Hidden r i ∧ Wire G r i (r a) ∧ Wire G r i (r b)

theorem flipH {a b} : H G r a b → H G r b a :=
  fun ⟨i,h,e,f⟩ => ⟨i,h,f,e⟩

theorem Wire.lt {i j : Fin n} (w : Wire G r i j) {f : Fin n → ℕ}
    (hf : ∀ a, ∀ b ∈ G a, f b < f a) : f i < f j := by
  induction w with
  | edge e => exact hf _ _ e
  | step _ _ e ih => exact lt_trans ih (hf _ _ e)

theorem Wire.pre {i j k : Fin n} (w : Wire G r j k) (h : Hidden r j)
    (e : i ∈ G j) : Wire G r i k := by
  induction w with
  | edge f => exact .step h (.edge e) f
  | step g _ f ih => exact .step g ih f

def Lit (G : Graph (Fin n)) (r : R → Fin n) (L : Finset R) (i : Fin n) :=
  (∃ a ∈ L, i = r a) ∨ (Hidden r i ∧ ∃ b ∈ L, Wire G r i (r b))

def ClosedOn (G : Graph (Fin n)) (r : R → Fin n) (U B L : Finset R) :=
  ∀ a b : R, a ∉ U → b ∉ B → b ∈ L → a ∉ L → ¬ D G r a b

def Apart (G : Graph (Fin n)) (r : R → Fin n) (L M : Finset R) :=
  ∀ a b : R, a ∈ L → b ∈ M → ¬ H G r a b

lemma dark {L M : Finset R} (hr : Function.Injective r)
    (dj : Disjoint L M) (ap : Apart G r L M) {i}
    (l : Lit G r L i) (m : Lit G r M i) : False := by
  rcases l with ⟨a,ha,rfl⟩ | ⟨hi,a,ha,ea⟩
  · rcases m with ⟨b,hb,eq⟩ | ⟨hi,_⟩
    · exact disjoint_left.mp dj ha ((hr eq).symm ▸ hb)
    · exact hi a rfl
  · rcases m with ⟨b,hb,eq⟩ | ⟨_,b,hb,eb⟩
    · exact hi b eq
    · exact ap a b ha hb ⟨i,hi,ea,eb⟩

lemma Wire.unbar {B : Finset R} {i j} (w : Wire (bar G (B.image r)) r i j) :
    Wire G r i j ∧ j ∉ B.image r := by
  have un {a b} (e : a ∈ bar G (B.image r) b) : a ∈ G b ∧ b ∉ B.image r := by
    by_cases he : b ∈ B.image r <;> simp [bar, he] at *
    exact e
  induction w with
  | edge e => exact ⟨.edge (un e).1, (un e).2⟩
  | step h _ e ih => exact ⟨.step h ih.1 (un e).1, (un e).2⟩

lemma lit_pull {L U : Finset R} (cl : ClosedOn G r U ∅ L)
    {i j} (e : i ∈ G j) (u : i ∉ U.image r)
    (l : Lit G r L j) : Lit G r L i := by
  obtain ⟨b,hb,w⟩ : ∃ b ∈ L, Wire G r i (r b) := by
    rcases l with ⟨a,ha,rfl⟩ | ⟨hj,b,hb,wb⟩
    · exact ⟨a,ha,.edge e⟩
    · exact ⟨b,hb,wb.pre hj e⟩
  by_cases hi : Hidden r i
  · exact .inr ⟨hi,b,hb,w⟩
  unfold Hidden at hi
  push Not at hi
  obtain ⟨a,rfl⟩ := hi
  exact .inl ⟨a,by
    by_contra h
    exact cl a b (fun ha => u (mem_image_of_mem _ ha)) (notMem_empty _) hb h w,rfl⟩

lemma inherited {S : Finset (Fin n)} {P : Fin n → Prop}
    (init : ∀ i ∈ S, P i) (step : ∀ i j, i ∈ G j → P j → P i) :
    ∀ i ∈ ancestors G S, P i := by
  unfold ancestors
  generalize Fintype.card (Fin n) = k
  induction k with
  | zero => exact init
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    simp only [addParents, mem_union, mem_filter, mem_univ, true_and] at hi
    rcases hi with h | ⟨j,h,e⟩
    · exact ih _ h
    · exact step _ _ e (ih j h)

lemma cutAnc (hr : Function.Injective r) (B L : Finset R)
    (a : (1 : R) ∈ L) (b : (0 : R) ∉ L) (c : ClosedOn G r ∅ B L) :
    r 0 ∉ ancestors (bar G (B.image r)) {r 1} := by
  have cl : ClosedOn (bar G (B.image r)) r ∅ ∅ L := by
    intro i j hi _ hj h w
    have e := Wire.unbar w
    exact c i j hi (fun k => e.2 (mem_image_of_mem _ k)) hj h e.1
  intro h
  have ll : Lit (bar G (B.image r)) r L (r 0) :=
    inherited (P := Lit (bar G (B.image r)) r L)
      (by simp only [mem_singleton]; rintro i rfl; exact .inl ⟨1,a,rfl⟩)
      (fun _ _ e p => lit_pull cl e (by simp) p) _ h
  rcases ll with ⟨j,hj,eq⟩ | ⟨f,_⟩
  · exact b ((hr eq).symm ▸ hj)
  · exact f 0 rfl

lemma sep_dir {L M U Z : Finset R} {x y : R} (hr : Function.Injective r)
    (hx : x ∈ L) (hy : y ∈ M) (hz : Z ⊆ L ∪ M) (dj : Disjoint L M)
    (cl : ClosedOn G r (U ∪ Z) ∅ L) (cm : ClosedOn G r (U ∪ Z) ∅ M)
    (ap : Apart G r L M) :
    DSepDir (under G (U.image r)) {r x} {r y} (Z.image r) := by
  let g := under G (U.image r)
  let z := Z.image r
  let A := ancestors g ({r x} ∪ {r y} ∪ z)
  have pull {S} (c : ClosedOn G r (U ∪ Z) ∅ S) {i j}
      (e : i ∈ g j) (nz : i ∉ z) (l : Lit G r S j) : Lit G r S i :=
    lit_pull c (mem_sdiff.mp e).1 (by rw [image_union]; exact notMem_union.mpr ⟨(mem_sdiff.mp e).2,nz⟩) l
  have lx : Lit G r L (r x) := .inl ⟨x,hx,rfl⟩
  have my : Lit G r M (r y) := .inl ⟨y,hy,rfl⟩
  have init : ∀ i ∈ z, Lit G r L i ∨ Lit G r M i := by
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    rcases mem_union.mp (hz ha) with e|e
    · exact .inl (.inl ⟨a,e,rfl⟩)
    · exact .inr (.inl ⟨a,e,rfl⟩)
  have allA : ∀ i ∈ A, Lit G r L i ∨ Lit G r M i := by
    apply inherited
    · intro i h
      simp only [mem_union, mem_singleton] at h
      rcases h with (rfl|rfl)|h
      · exact .inl lx
      · exact .inr my
      · exact init i h
    · intro i j e p
      by_cases iz : i ∈ z
      · exact init i iz
      exact p.imp (pull cl e iz) (pull cm e iz)
  have up {i j} (l : Lit G r L i) (ni : i ∉ z) (aj : j ∈ A) (e : i ∈ g j) :
      Lit G r L j :=
    (allA _ aj).resolve_right fun m => dark hr dj ap l (pull cm e ni m)
  have walk (k : ℕ) : ∀ i ∈ (addNeighbours g A z)^[k] ({r x} \ z), Lit G r L i ∧ i ∉ z := by
    induction k with
    | zero =>
      intro i hi
      obtain ⟨h,e⟩ := mem_sdiff.mp hi
      rw [mem_singleton.mp h] at *
      exact ⟨lx,e⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro j hj
      simp only [addNeighbours, mem_union, mem_filter, mem_univ, true_and] at hj
      rcases hj with hh | ⟨nz,i,hi,_,aj,adj⟩
      · exact ih _ hh
      obtain ⟨l,ni⟩ := ih _ hi
      refine ⟨?_,nz⟩
      rcases adj with e|e|⟨k,hk,ik,jk⟩
      · exact pull cl e nz l
      · exact up l ni aj e
      · exact pull cl jk nz (up l ni hk ik)
  apply disjoint_left.mpr
  intro i hi hy'
  have e := (walk _ i hi).1
  rw [mem_singleton.mp (mem_sdiff.mp hy').1] at e
  exact dark hr dj ap e my

lemma cutSep (hr : Function.Injective r) (x y : R) (U Z L M : Finset R)
    (hx : x ∈ L) (hy : y ∈ M) (hz : Z ⊆ L ∪ M) (dj : Disjoint L M)
    (cl : ClosedOn G r (U ∪ Z) ∅ L) (cm : ClosedOn G r (U ∪ Z) ∅ M)
    (ap : Apart G r L M) :
    DSep (under G (U.image r)) {r x} {r y} (Z.image r) :=
  ⟨sep_dir hr hx hy hz dj cl cm ap,
   sep_dir hr hy hx (by rw [union_comm]; exact hz) dj.symm cm cl
     (fun i j hi hj h => ap j i hj hi (flipH h))⟩

end

/- To realize a witness, use seven random bits. Four are observed and
three are fair latent bits. A latent bit may be unused, in which case
its source can be arbitrary. Each node samples the block of bits sourced
there. A hidden node also copies all signals available along paths with
hidden interiors. This allows overlapping paths and repeated sources.
A role has just two values.

An encoding is the complete assignment obtained from a fixed bit vector.
The local decoder chooses any bit vector consistent with the parents.
All such choices agree on every signal the node needs. -/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
abbrev K := R ⊕ Fin 3
abbrev Bits := K → Bool
abbrev obs (a : R) : K := Sum.inl a
abbrev lat (a : Fin 3) : K := Sum.inr a
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

structure Frame (G : Graph (Fin n)) (r : R → Fin n) where
  h : Fin 3 → Fin n
  inj : Function.Injective r
  dag : Acyclic G

namespace Frame
variable (f : Frame G r)

def src : K → Fin n := Sum.elim r f.h
def carries (i : Fin n) (k : K) := f.src k = i ∨ (Sum.elim (fun _ => True) (fun b => Hidden r (f.h b)) k ∧ Wire G r (f.src k) i)
def live : K → Prop := Sum.elim (fun _ => True) (fun b => Hidden r (f.h b))

structure Code where
  card : Fin n → ℕ
  enc : ∀ i : Fin n, Bits → Fin (card i)
  bit : ∀ a : R, Bool ≃ Fin (card (r a))
  role : ∀ a z, enc (r a) z = bit a (z (obs a))
  hid : ∀ i, Hidden r i → ∀ z w, enc i z = enc i w ↔ ∀ k, f.carries i k → z k = w k

lemma hasCode : Nonempty f.Code := by
  classical
  have each (i : Fin n) :
      ∃ (m : ℕ) (e : Bits → Fin m),
        (∀ a, i = r a → ∃ b : Bool ≃ Fin m, ∀ z, e z = b (z (obs a))) ∧
        (Hidden r i → ∀ z w, e z = e w ↔ ∀ k, f.carries i k → z k = w k) := by
    by_cases hi : Hidden r i
    · let drop := fun (z : Bits) (k : K) => if f.carries i k then z k else false
      refine ⟨_, fun z => Fintype.equivFin Bits (drop z), fun a e => (hi a e).elim, ?_⟩
      intro _ z w
      rw [Equiv.apply_eq_iff_eq]
      constructor
      · intro e k h
        simpa [drop,h] using congrFun e k
      · intro h
        funext k
        by_cases c : f.carries i k <;> simp [drop, c, h k]
    · unfold Hidden at hi
      push Not at hi
      obtain ⟨a,rfl⟩ := hi
      refine ⟨_,fun z => Fintype.equivFin Bool (z (obs a)),?_,fun e => (e a rfl).elim⟩
      intro b e
      obtain rfl := f.inj e
      exact ⟨_,fun _ => rfl⟩
  choose m e h using each
  have bit (a : R) := (h (r a)).1 a rfl
  choose b hb using bit
  exact ⟨m,e,b,hb,fun i => (h i).2⟩

namespace Code
variable {f : Frame G r} (c : f.Code)

abbrev X := ∀ i, Fin (c.card i)
def encode (z : Bits) : c.X := fun i => c.enc i z
def agrees (i : Fin n) (x : c.X) (z : Bits) := ∀ j ∈ G i, x j = c.enc j z
def read (i : Fin n) (x : c.X) : Bits := by
  classical
  exact if h : ∃ z, c.agrees i x z then h.choose else fun _ => false

lemma read_local {i} {x y : c.X} (eq : ∀ j ∈ G i, x j = y j) :
    c.read i x = c.read i y := by
  have e : c.agrees i x = c.agrees i y := by
    funext z
    apply propext
    exact forall₂_congr fun j hj => by rw [eq j hj]
  unfold read
  rw [e]

lemma read_enc (i) (z : Bits) (k) (l : f.live k) (e : Wire G r (f.src k) i) :
    c.read i (c.encode z) k = z k := by
  have a : ∃ w, c.agrees i (c.encode z) w := ⟨z,fun _ _ => rfl⟩
  have hh : c.agrees i (c.encode z) (c.read i (c.encode z)) := by
    rw [read,dite_eq_left a]
    exact a.choose_spec
  cases e with
  | step hj w g => exact (c.hid _ hj _ _ |>.mp (hh _ g).symm) k (.inr ⟨l,w⟩)
  | edge g =>
    have h := hh _ g
    unfold encode at h
    cases k with
    | inl a =>
      change c.enc (r a) z = c.enc (r a) _ at h
      rw [c.role,c.role] at h
      exact (c.bit a).injective h.symm
    | inr b => exact (c.hid _ l _ _ |>.mp h.symm) _ (.inl rfl)

abbrev Block (f : Frame G r) (i : Fin n) := {k // f.src k = i} → Bool

def out (i : Fin n) (x : c.X) (u : Block f i) : Fin (c.card i) :=
  c.enc i (fun k => if h : f.src k = i then u ⟨k,h⟩ else c.read i x k)

def splitBits (f : Frame G r) : Bits ≃ (∀ i, Block f i) :=
  ((Equiv.sigmaFiberEquiv f.src).symm.arrowCongr (Equiv.refl Bool)).trans
    (Equiv.piCurry (fun (i : Fin n) (_ : {k // f.src k = i}) => Bool))

lemma out_enc (z : Bits) (i : Fin n) : c.out i (c.encode z) (splitBits f z i) = c.enc i z := by
  unfold out
  by_cases hi : Hidden r i
  · apply (c.hid _ hi _ _).mpr
    intro k h
    split
    · rfl
    · rcases h with he|⟨l,w⟩
      · contradiction
      · exact read_enc c _ _ k l w
  · unfold Hidden at hi
    push Not at hi
    obtain ⟨a,rfl⟩ := hi
    rw [c.role,c.role,dite_eq_left (show f.src (obs a) = r a from rfl)]
    rfl

end Code
end Frame
end

/- Expand each local table as a sum over its block of bits. The product
of these sums is a single sum over the seven bits. For a fixed bit vector
the deterministic equations have exactly one solution by acyclicity.
The same computation with the treatment bit pinned gives the intervention. -/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
abbrev CPT (m : Fin n → ℕ) :=
  ∀ i, (∀ j, Fin (m j)) → Fin (m i) → ℝ
def law {m : Fin n → ℕ} (p : CPT m) (x : ∀ i, Fin (m i)) : ℝ :=
  ∏ i, p i x (x i)
def trunc {m : Fin n → ℕ} (p : CPT m) (t : Fin n) (x₀ x : ∀ i, Fin (m i)) : ℝ :=
  if x t = x₀ t then ∏ i ∈ univ \ {t}, p i x (x i) else 0

abbrev Rule := R → Bits → Bool → ℝ
def weight (p : Rule) : K → Bits → Bool → ℝ := Sum.elim p (fun _ _ _ => 1/2)
def pin (p : Rule) : Rule :=
  fun a z v => if a = 0 then (if v = false then 1 else 0) else p a z v
def mass (p : Rule) (z : Bits) := ∏ k, weight p k z (z k)

def Normal (p : Rule) := ∀ a z, ∑ b, p a z b = 1
def Fits (f : Frame G r) (p : Rule) :=
  ∀ a z w, (∀ k, f.live k → Wire G r (f.src k) (r a) → z k = w k) → p a z = p a w

namespace Frame.Code
variable {f : Frame G r} (c : f.Code)
def w (p : Rule) (i : Fin n) (x : c.X) (u : Block f i) :=
  ∏ k : {k // f.src k = i}, weight p k.val (c.read i x) (u k)
def tab (p : Rule) : CPT c.card := fun i x v =>
  ∑ u : Block f i, if v = c.out i x u then c.w p i x u else 0

lemma tab_local (p : Rule) (i) (x y : c.X) (e : ∀ j ∈ G i, x j = y j) :
    c.tab p i x = c.tab p i y := by
  funext v
  unfold tab w out
  rw [c.read_local e]

lemma tab_nonneg {p : Rule} (h : ∀ a z b, 0 < p a z b) (i) (x : c.X) (v) :
    0 ≤ c.tab p i x v := by
  apply sum_nonneg
  intro u _
  split
  · apply prod_nonneg
    rintro ⟨a|a,_⟩ _
    · exact (h _ _ _).le
    · change (0:ℝ) ≤ 1/2
      norm_num
  · exact le_rfl

lemma w_norm {p : Rule} (h : Normal p) (i) (x : c.X) :
    ∑ u, c.w p i x u = 1 := by
  unfold w
  rw [← Fintype.prod_sum (fun (k : {k // f.src k = i}) (b : Bool) =>
    weight p k.val (c.read i x) b)]
  apply prod_eq_one
  rintro ⟨a|a,_⟩ _
  · exact h _ _
  · rw [Fintype.sum_bool]
    change (1:ℝ)/2+1/2 = 1
    norm_num

lemma tab_norm {p : Rule} (h : Normal p) (i) (x : c.X) :
    ∑ v, c.tab p i x v = 1 := by
  unfold tab
  rw [sum_comm]
  simpa using (show (∑ u, ∑ v, if v = c.out i x u then c.w p i x u else 0) = 1 by
    simp [c.w_norm h])

lemma tab_pin {p : Rule} (h : Normal p) (x : c.X) :
    law (c.tab (pin p)) x = trunc (c.tab p) (r 0) (c.encode (fun _ => false)) x := by
  let t := r 0
  have rest {i} (hi : i ≠ r 0) : c.tab (pin p) i x = c.tab p i x := by
    funext v
    apply sum_congr rfl
    intro u _
    congr 1
    apply prod_congr rfl
    rintro ⟨a|a,e⟩ _
    · have ha : a ≠ 0 := fun he => hi (e.symm.trans (congrArg r he))
      change pin p a _ _ = p a _ _
      simp [pin,ha]
    · rfl
  have hn : Normal (pin p) := by
    intro a z
    by_cases e : a = 0
    · simp [pin,e]
    · simpa only [pin,e,ite_false] using h a z
  have special : c.tab (pin p) t x (x t) =
      if x t = c.encode (fun _ => false) t then 1 else 0 := by
    have eq : ∑ u : Block f t, (if x t = c.out t x u then c.w (pin p) t x u else 0) =
        ∑ u : Block f t, (if x t = c.encode (fun _ => false) t then c.w (pin p) t x u else 0) := by
      apply sum_congr rfl
      intro u _
      let a : {k // f.src k = t} := ⟨obs 0,rfl⟩
      by_cases e : u a = false
      · have he : c.out t x u = c.encode (fun _ => false) t := by
          unfold out encode t
          rw [c.role,c.role,dite_eq_left (show f.src (obs 0) = r 0 from rfl)]
          exact congrArg (c.bit 0) e
        rw [he]
      · have he : c.w (pin p) t x u = 0 := by
          apply prod_eq_zero (mem_univ a)
          change pin p 0 (c.read t x) (u a) = 0
          simp [pin,e]
        simp [he]
    rw [tab,eq]
    split <;> simp [*,c.w_norm hn]
  unfold law trunc
  rw [← mul_prod_erase _ _ (mem_univ t),special]
  have he : (∏ i ∈ univ.erase t, c.tab (pin p) i x (x i)) =
      ∏ i ∈ univ \ {r 0}, c.tab p i x (x i) := by
    rw [sdiff_singleton_eq_erase]
    apply prod_congr rfl
    intro i hi
    rw [rest (mem_erase.mp hi).1]
  rw [he]
  unfold t
  split <;> simp_all

lemma forced (z : Bits) (x : c.X) :
    (∀ i, x i = c.out i x (splitBits f z i)) ↔ x = c.encode z := by
  constructor
  · intro h
    obtain ⟨rank,hr⟩ := f.dag
    funext i
    suffices hh : ∀ d, ∀ j, rank j < d → x j = c.encode z j from hh _ i (Nat.lt_succ_self _)
    intro d
    induction d with
    | zero => exact fun _ e => False.elim (Nat.not_lt_zero _ e)
    | succ d ih =>
      intro j hj
      have eq := c.read_local (i := j) (x := x) (y := c.encode z)
        (fun k hk => ih k (lt_of_lt_of_le (hr _ _ hk) (Nat.le_of_lt_succ hj)))
      rw [h j]
      unfold out
      rw [eq]
      exact c.out_enc z j
  · rintro rfl i
    exact (c.out_enc z i).symm

lemma w_enc {p : Rule} (hp : Fits f p) (z : Bits) :
    (∏ i, c.w p i (c.encode z) (splitBits f z i)) = mass p z := by
  unfold mass
  rw [← Fintype.prod_fiberwise f.src (fun k => weight p k z (z k))]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  rintro ⟨a|a,e⟩ _
  · subst i
    exact congrFun (hp a _ _ (c.read_enc (r a) z)) _
  · rfl

lemma push {p : Rule} (hp : Fits f p) (g : c.X → ℝ) :
    ∑ x, law (c.tab p) x * g x = ∑ z, mass p z * g (c.encode z) := by
  let dist (x : c.X) (i : Fin n) (u : Block f i) :=
    if x i = c.out i x u then c.w p i x u else 0
  have expand (x : c.X) : law (c.tab p) x =
      ∑ z, ∏ i, dist x i (splitBits f z i) := by
    change (∏ i, ∑ u, dist x i u) = _
    rw [Fintype.prod_sum]
    exact (Equiv.sum_comp (splitBits f) (fun u => ∏ i, dist x i (u i))).symm
  simp only [expand, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [dist,Fintype.prod_ite_zero,c.forced,ite_mul,zero_mul]
  rw [Fintype.sum_ite_eq',c.w_enc hp]

lemma marg_law {p : Rule} (hp : Fits f p) (s : Finset (Fin n)) (x : c.X) :
    marg (law (c.tab p)) s x =
      ∑ z, if ∀ i ∈ s, c.encode z i = x i then mass p z else 0 := by
  simpa [marg, sum_filter] using c.push hp (fun u => if ∀ i ∈ s, u i = x i then 1 else 0)

end Frame.Code
end

/- The relay tables can have zeros. Mix in uniform noise at each node
and use continuity at zero. Only the margins on the roles need to be
positive at the limit, since every denominator is one of those margins. -/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

-- Right continuity at zero, used only for finite arithmetic on the tables.
def RC (f : ℝ → ℝ) := ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
    ∀ x, 0 < x → x < d → |f x - f 0| < ε

namespace RC
variable {f g : ℝ → ℝ}

lemma const (a : ℝ) : RC (fun _ => a) :=
  fun _ e => ⟨1, one_pos, fun _ _ _ => by simpa using e⟩
lemma ident : RC (fun x => x) :=
  fun ε e => ⟨ε,e, fun x h k => by simpa [abs_of_pos h] using k⟩

lemma plus (a : RC f) (b : RC g) : RC (fun x => f x + g x) := by
  intro ε he
  obtain ⟨d,hd,h⟩ := a _ (half_pos he)
  obtain ⟨s,hs,k⟩ := b _ (half_pos he)
  refine ⟨min d s, lt_min hd hs, fun x hx e => ?_⟩
  rw [add_sub_add_comm]
  exact lt_of_le_of_lt (abs_add_le _ _) (by
    linarith [h x hx (lt_min_iff.mp e).1,k x hx (lt_min_iff.mp e).2])

lemma times (a : RC f) (b : RC g) : RC (fun x => f x * g x) := by
  intro ε he
  have p := add_pos_of_nonneg_of_pos (abs_nonneg (f 0)) (show (0:ℝ)<1 from one_pos)
  have q := add_pos_of_nonneg_of_pos (abs_nonneg (g 0)) (show (0:ℝ)<1 from one_pos)
  obtain ⟨d,hd,h⟩ := a _ (lt_min one_pos (div_pos (half_pos he) q))
  obtain ⟨s,hs,k⟩ := b _ (div_pos (half_pos he) p)
  refine ⟨min d s, lt_min hd hs, fun x hx e => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (h x hx (lt_min_iff.mp e).1)
  have h3 := (lt_div_iff₀ p).mp (k x hx (lt_min_iff.mp e).2)
  have h4 := (lt_div_iff₀ q).mp h2
  have h5 : |f x| ≤ |f 0| + 1 := by
    linarith [abs_sub_abs_le_abs_sub (f x) (f 0)]
  rw [show f x * g x - f 0 * g 0 = (f x-f 0)*g 0 + (g x-g 0)*f x by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul_of_nonneg_left h5 (abs_nonneg (g x-g 0)),abs_nonneg (f x-f 0)]

lemma inv (a : RC f) (p : 0 < f 0) : RC (fun x => (f x)⁻¹) := by
  intro ε he
  obtain ⟨d,hd,h⟩ := a _ (lt_min (half_pos p) (mul_pos he (mul_pos p (half_pos p))))
  refine ⟨d,hd,fun x hx e => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (h x hx e)
  have h3 : f 0 / 2 < f x := by linarith [(abs_lt.mp h1).1]
  have h4 := lt_trans (half_pos p) h3
  rw [inv_sub_inv h4.ne' p.ne',abs_div,abs_sub_comm,abs_of_pos (mul_pos h4 p),
    div_lt_iff₀ (mul_pos h4 p),mul_comm (f x)]
  exact lt_trans h2 (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h3 p) he)

lemma sum {α : Type} (s : Finset α) {u : ℝ → α → ℝ}
    (h : ∀ i, RC (fun t => u t i)) : RC (fun t => ∑ i ∈ s, u t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | insert i s hi ih => simp only [sum_insert hi]; exact (h i).plus ih

lemma prod {α : Type} (s : Finset α) {u : ℝ → α → ℝ}
    (h : ∀ i, RC (fun t => u t i)) : RC (fun t => ∏ i ∈ s, u t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | insert i s hi ih => simp only [prod_insert hi]; exact (h i).times ih

lemma agree (a : RC f) (b : RC g) (eq : ∀ t, 0 < t → t < 1 → f t = g t) :
    f 0 = g 0 := by
  by_contra ne
  have e := abs_pos.mpr (sub_ne_zero.mpr ne)
  obtain ⟨d,hd,h⟩ := a _ (half_pos e)
  obtain ⟨s,hs,k⟩ := b _ (half_pos e)
  have p := lt_min one_pos (lt_min hd hs)
  let t := min 1 (min d s) / 2
  have ht : 0 < t := half_pos p
  obtain ⟨u,v⟩ := lt_min_iff.mp (half_lt_self p)
  have h1 := h t ht (lt_min_iff.mp v).1
  have h2 := k t ht (lt_min_iff.mp v).2
  rw [← eq t ht u] at h2
  rw [abs_sub_comm] at h1
  linarith [abs_sub_le (f 0) (f t) (g 0)]

end RC

variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
  {m : Fin n → ℕ}

def blend (q : CPT m) (t : ℝ) : CPT m :=
  fun i x v => (1 + t * (-1)) * q i x v + t * (m i : ℝ)⁻¹

lemma blend_zero (q : CPT m) : blend q 0 = q := by
  funext i x v
  simp [blend]

lemma rc_marg (g : ℝ → (∀ i, Fin (m i)) → ℝ) (h : ∀ x, RC (fun t => g t x))
    (s : Finset (Fin n)) (x) : RC (fun t => marg (g t) s x) :=
  RC.sum (u := g) _ h

lemma rc_blend (q : CPT m) (i) (x) (v) : RC (fun t => blend q t i x v) :=
  (((RC.const _).plus (RC.ident.times (RC.const _))).times (RC.const _)).plus
    (RC.ident.times (RC.const _))

def Simple : Formula R → Prop
  | .prob _ _ => True
  | .mul a b => Simple a ∧ Simple b
  | .sum _ a => Simple a
  | .div _ _ => False

lemma rc_eval (q : CPT m) (a : Formula R) (ha : Simple a)
    (pos : ∀ s : Finset R, ∀ x, 0 < marg (law q) (s.image r) x)
    (x) : RC (fun t => (a.map r).eval (law (blend q t)) x) := by
  induction a generalizing x with
  | prob i s =>
    have h (S) := rc_marg (fun t => law (blend q t))
      (fun z => RC.prod (u := fun t j => blend q t j z (z j)) _ (fun j => rc_blend _ _ _ _)) S x
    simp only [Formula.map,Formula.eval_prob,cond,div_eq_mul_inv]
    exact (h _).times ((h _).inv (by rw [blend_zero]; exact pos _ _))
  | mul _ _ ih jh => exact (ih ha.1 x).times (jh ha.2 x)
  | sum s a ih =>
    simp only [Formula.map,Formula.eval_sum]
    exact RC.sum (u := fun t z => (a.map r).eval (law (blend q t)) z) _ (ih ha)
  | div a b ih jh =>
    -- Only division-free formulas are needed.
    exact False.elim ha

lemma extend_valid (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (q : CPT m) (loc : ∀ i x y, (∀ j ∈ G i, x j = y j) → q i x = q i y)
    (nn : ∀ i x v, 0 ≤ q i x v) (nm : ∀ i x, ∑ v, q i x v = 1)
    (pos : ∀ s : Finset R, ∀ x, 0 < marg (law q) (s.image r) x)
    (x₀ : ∀ i, Fin (m i)) :
    (F.map r).eval (law q) x₀ = marg (trunc q (r 0) x₀) {r 1} x₀ := by
  have l := rc_eval q F (by simp [F,Simple]) pos x₀
  have s := rc_marg (fun t => trunc (blend q t) (r 0) x₀)
    (by
      intro x
      unfold trunc
      split
      · exact RC.prod (u := fun t i => blend q t i x (x i)) _ (fun _ => rc_blend _ _ _ _)
      · exact RC.const _) {r 1} x₀
  suffices h : (F.map r).eval (law (blend q 0)) x₀ =
      marg (trunc (blend q 0) (r 0) x₀) {r 1} x₀ by rwa [blend_zero] at h
  apply RC.agree l s
  intro t ht he
  have pm (i) : (0:ℝ) < (m i : ℝ) := by
    exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le _) (x₀ i).isLt
  let M : Model G (fun i => Fin (m i)) :=
    { cpt := blend q t
      local_ := by
        intro i x y e
        funext v
        simp [blend,loc i x y e]
      pos := by
        intro i x v
        exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (nn _ _ _))
          (mul_pos ht (inv_pos.mpr (pm _)))
      norm := by
        intro i x
        unfold blend
        rw [sum_add_distrib,← mul_sum,nm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        rw [mul_left_comm (m i : ℝ),mul_inv_cancel₀ (pm i).ne']
        ring }
  have eq : M.doJoint {r 0} x₀ = trunc (blend q t) (r 0) x₀ := by
    funext x
    simp [Model.doJoint,trunc,M]
  have hh := hv m M x₀
  rw [Model.effect,eq] at hh
  exact hh

end

/- Exact arithmetic for the small witnesses. Each of the four binary
tables has denominator 8 and each latent bit has denominator 2. Thus a
joint mass has denominator 32768, including when the first bit is pinned.
A mask specifies which observed bits are fixed in a margin. The finite
sums here range over bit values only. -/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section

abbrev Draft := R → Bits → ℕ
def num (p : Draft) (a : R) (z : Bits) (v : Bool) :=
  if v then 7 - p a z % 7 else 1 + p a z % 7
def rule (p : Draft) : Rule := fun a z v => (num p a z v : ℝ) / 8

lemma rule_pos (p : Draft) (a z b) : 0 < rule p a z b := by
  apply div_pos _ (by norm_num)
  rw [Nat.cast_pos]
  unfold num
  split <;> omega

lemma rule_norm (p : Draft) : Normal (rule p) := by
  intro a z
  rw [Fintype.sum_bool,rule,rule,← add_div,← Nat.cast_add]
  have e : num p a z true + num p a z false = 8 := by
    simp [num]
    omega
  rw [e]
  norm_num

def four {α : Type} (a b c d : α) (i : R) : α :=
  if i.val == 0 then a else if i.val == 1 then b else if i.val == 2 then c else d
def three {α : Type} (a b c : α) (i : Fin 3) : α :=
  if i.val == 0 then a else if i.val == 1 then b else c

theorem all4 {P : R → Prop} :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · exact fun h => ⟨h _,h _,h _,h _⟩
  · rintro ⟨h0,h1,h2,h3⟩ i
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by unfold R at *; omega
    rcases this with rfl|rfl|rfl|rfl <;> assumption

def pack (t y a b l m n : Bool) : Bits := Sum.elim (four t y a b) (three l m n)
abbrev Seven := Bool × Bool × Bool × Bool × Bool × Bool × Bool
def packEq : Seven ≃ Bits where
  toFun x := pack x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2
  invFun z := (z (obs 0),z (obs 1),z (obs 2),z (obs 3),z (lat 0),z (lat 1),z (lat 2))
  left_inv _ := rfl
  right_inv z := by
    funext k
    cases k with
    | inl a =>
      have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by unfold R at *; omega
      rcases this with rfl|rfl|rfl|rfl <;> rfl
    | inr b =>
      have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
      rcases this with rfl|rfl|rfl <;> rfl

def two (f : Bool → ℕ) := f true + f false
def total (f : Bits → ℕ) :=
  two fun t => two fun y => two fun a => two fun b =>
  two fun l => two fun m => two fun n => f (pack t y a b l m n)

lemma total_spec (f : Bits → ℕ) : total f = ∑ z, f z := by
  rw [← Equiv.sum_comp packEq f]
  have e (g : Bool → ℕ) : two g = ∑ b, g b := (Fintype.sum_bool g).symm
  simp only [total,e,Fintype.sum_prod_type]
  rfl

abbrev Mask := R → Bool
def checkBits (s v : Mask) (z : Bits) : Bool :=
  let f := fun i => !(s i) || (z (obs i) == v i)
  f 0 && f 1 && f 2 && f 3

lemma check_spec (s v : Mask) (z : Bits) :
    checkBits s v z = true ↔ ∀ i, s i = true → z (obs i) = v i := by
  rw [all4]
  simp [checkBits,and_assoc] 
  grind

def count (p : Draft) (d : Bool) (z : Bits) :=
  let w := fun i => num p i z (z (obs i))
  (if d then (if z (obs 0) then 0 else 8) else w 0) * w 1 * w 2 * w 3
def tally (p : Draft) (d : Bool) (s v : Mask) : ℕ :=
  total fun z => if checkBits s v z then count p d z else 0
def runRule (p : Draft) (d : Bool) := if d then pin (rule p) else rule p

lemma mass_count (p : Draft) (d : Bool) (z : Bits) :
    mass (runRule p d) z = (count p d z : ℝ) / 32768 := by
  unfold mass
  rw [Fintype.prod_sum_type, Fin.prod_univ_four, Fin.prod_univ_three]
  change runRule p d 0 (z) (z (obs 0)) * runRule p d 1 z (z (obs 1)) *
    runRule p d 2 z (z (obs 2)) * runRule p d 3 z (z (obs 3)) *
    (1/2 * (1/2) * (1/2)) = _
  cases d <;> simp [count,runRule,pin,rule]
  · ring
  · cases z (obs 0) <;> simp
    ring

abbrev Fr := ℕ × ℕ
def timesF (x y : Fr) : Fr := (x.1*y.1,x.2*y.2)
def sumF (f : Bool → Fr) : Fr :=
  let x := f true
  let y := f false
  (x.1*y.2 + x.2*y.1,x.2*y.2)
def frac (p : Draft) (s u v : Mask) : Fr :=
  (tally p false s v,tally p false u v)

def mz : Mask := four false false false false
def mt : Mask := four true false false false
def my : Mask := four false true false false
def mta : Mask := four true false true false
def mab : Mask := four false false true true
def myab : Mask := four false true true true
def mtab : Mask := four true false true true
def ans (p : Draft) : Fr :=
  sumF fun b => sumF fun a =>
    let v := four false false a b
    timesF (frac p mta mt v) (timesF (frac p myab mab v)
      (sumF fun t =>
        let w := four t false a b
        timesF (frac p mtab mta w) (frac p mt mz w)))

def mismatch (p : Draft) : Prop :=
  (ans p).1 * 32768 ≠ tally p true my mz * (ans p).2
instance (p : Draft) : Decidable (mismatch p) := by unfold mismatch; infer_instance
def addBit (b : Bool) : ℕ := if b then 0 else 2
end

/- Rep relates a numerator and a positive denominator to their real value.
The next lemmas show that ans computes exactly the mapped formula at the
all-false assignment. In particular the treatment value changes only in
the two factors inside the innermost sum. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
  {f : Frame G r} {p : Draft}

def Rep (x : Fr) (y : ℝ) := 0 < (x.2 : ℝ) ∧ y = (x.1 : ℝ) / x.2
lemma Rep.times {x y : Fr} {a b : ℝ} (h : Rep x a) (k : Rep y b) :
    Rep (timesF x y) (a*b) := by
  simp only [Rep,timesF,Nat.cast_mul,h.2,k.2,div_mul_div_comm]
  exact ⟨mul_pos h.1 k.1,trivial⟩
lemma Rep.sum {x : Bool → Fr} {α : Type} [Fintype α] {y : α → ℝ}
    (e : Bool ≃ α) (h : ∀ b, Rep (x b) (y (e b))) :
    Rep (sumF x) (∑ i, y i) := by
  rw [← Equiv.sum_comp e y,Fintype.sum_bool,(h true).2,(h false).2,
    div_add_div _ _ (h true).1.ne' (h false).1.ne']
  simp only [Rep,sumF,Nat.cast_add,Nat.cast_mul]
  exact ⟨mul_pos (h true).1 (h false).1,trivial⟩

namespace Frame.Code
variable (c : f.Code)

def vals (x : c.X) (v : Mask) := ∀ i, x (r i) = c.bit i (v i)
def zeroX := c.encode (fun _ => false)
lemma vals_zero : c.vals c.zeroX mz := by
  rw [vals,all4]
  exact ⟨c.role _ _,c.role _ _,c.role _ _,c.role _ _⟩

lemma margin {p : Rule} (hp : Fits f p) (h : ∀ a z b, 0 < p a z b)
    (s : Finset R) (x : c.X) : 0 < marg (law (c.tab p)) (s.image r) x := by
  have hm (z : Bits) : 0 < mass p z := by
    apply prod_pos
    rintro (a|a) _
    · exact h _ _ _
    · change (0:ℝ) < 1/2
      norm_num
  rw [c.marg_law hp]
  refine sum_pos' (fun z _ => ?_) ?_
  · split
    · exact (hm z).le
    · exact le_rfl
  · let z : Bits := Sum.elim (fun i => (c.bit i).symm (x (r i))) (fun _ => false)
    refine ⟨z,mem_univ _,?_⟩
    rw [ite_eq_left]
    · exact hm z
    · intro j hj
      obtain ⟨a,_,rfl⟩ := mem_image.mp hj
      rw [encode,c.role]
      exact (c.bit a).apply_symm_apply _

lemma tally_spec (hp : Fits f (rule p)) (d : Bool) (s : Finset R) (u : Mask)
    (hs : ∀ i, u i = true ↔ i ∈ s) {x : c.X} {v} (hx : c.vals x v) :
    marg (law (c.tab (runRule p d))) (s.image r) x = (tally p d u v : ℝ) / 32768 := by
  have h : Fits f (runRule p d) := by
    intro a z w e
    funext b
    simp only [runRule]
    split <;> simp [pin,hp a z w e]
  rw [c.marg_law h,tally,total_spec,Nat.cast_sum,sum_div]
  apply sum_congr rfl
  intro z _
  have eq : (∀ i ∈ s.image r, c.encode z i = x i) ↔ checkBits u v z = true := by
    rw [check_spec]
    simp only [hs,forall_mem_image,encode,c.role,hx _,Equiv.apply_eq_iff_eq]
  rw [if_congr eq rfl rfl,mass_count]
  split <;> simp

lemma ratio (hp : Fits f (rule p)) {x : c.X} {v} (hx : c.vals x v)
    (a : R) (S : Finset R) (u w : Mask)
    (hu : ∀ i, u i = true ↔ i ∈ insert a S) (hw : ∀ i, w i = true ↔ i ∈ S) :
    Rep (frac p u w v) (cond (law (c.tab (rule p))) {r a} (S.image r) x) := by
  have h := c.tally_spec hp false _ u hu hx
  have k := c.tally_spec hp false _ w hw hx
  change marg (law (c.tab (rule p))) _ _ = _ at h k
  have m := c.margin hp (rule_pos p) S x
  rw [k] at m
  rw [image_insert] at h
  simp only [Rep,frac,cond,singleton_union,h,k,div_div_div_cancel_right₀ (show (32768:ℝ) ≠ 0 by norm_num)]
  rw [lt_div_iff₀ (by norm_num : (0:ℝ)<32768),zero_mul] at m
  exact ⟨m,trivial⟩

lemma off1 (a : R) (x : c.X) (g : c.X → ℝ) :
    ∑ u ∈ off {r a} x, g u = ∑ b, g (Function.update x (r a) b) := by
  rw [← insert_empty_eq, sum_off_insert (notMem_empty _),off_empty,sum_singleton]

lemma off2 (x : c.X) (g : c.X → ℝ) :
    ∑ u ∈ off {r 2,r 3} x, g u =
      ∑ b, ∑ a, g (Function.update (Function.update x (r 3) b) (r 2) a) := by
  rw [sum_off_insert (by simp [f.inj.ne (show (2:R) ≠ 3 by decide)] : r 2 ∉ ({r 3} : Finset _)),c.off1]

lemma vals_outer (a b : Bool) :
    c.vals (Function.update (Function.update c.zeroX (r 3) (c.bit 3 b)) (r 2) (c.bit 2 a))
      (four false false a b) := by
  rw [vals,all4]
  simp only [Function.update_self,Function.update_of_ne (f.inj.ne (show (0:R) ≠ 2 by decide)),
    Function.update_of_ne (f.inj.ne (show (0:R) ≠ 3 by decide)),
    Function.update_of_ne (f.inj.ne (show (1:R) ≠ 2 by decide)),
    Function.update_of_ne (f.inj.ne (show (1:R) ≠ 3 by decide)),
    Function.update_of_ne (f.inj.ne (show (3:R) ≠ 2 by decide)),zeroX,encode,c.role]
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma vals_inner {a b : Bool} {x} (hx : c.vals x (four false false a b)) (t : Bool) :
    c.vals (Function.update x (r 0) (c.bit 0 t)) (four t false a b) := by
  rw [vals,all4]
  simp only [Function.update_self,Function.update_of_ne (f.inj.ne (show (1:R) ≠ 0 by decide)),
    Function.update_of_ne (f.inj.ne (show (2:R) ≠ 0 by decide)),
    Function.update_of_ne (f.inj.ne (show (3:R) ≠ 0 by decide)),hx _]
  exact ⟨rfl,rfl,rfl,rfl⟩

lemma formula_rep (hp : Fits f (rule p)) :
    Rep (ans p) ((F.map r).eval (law (c.tab (rule p))) c.zeroX) := by
  simp only [F,Formula.map,image_insert,image_singleton,image_empty,Formula.eval_mul,
    Formula.eval_sum,Formula.eval_prob,← off.eq_1,c.off2,c.off1]
  unfold ans
  apply Rep.sum (c.bit 3)
  intro b
  apply Rep.sum (c.bit 2)
  intro a
  have hx := c.vals_outer a b
  apply Rep.times
  · simpa only [image_singleton] using c.ratio hp hx 2 {0} mta mt (by decide) (by decide)
  apply Rep.times
  · simpa only [image_insert,image_singleton] using c.ratio hp hx 1 {2,3} myab mab (by decide) (by decide)
  apply Rep.sum (c.bit 0)
  intro t
  have ht := c.vals_inner hx t
  apply Rep.times
  · simpa only [image_insert,image_singleton] using c.ratio hp ht 3 {0,2} mtab mta (by decide) (by decide)
  · simpa only [image_empty] using c.ratio hp ht 0 ∅ mt mz (by decide) (by decide)

end Frame.Code

lemma refute (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (f : Frame G r) (p : Draft) (hp : Fits f (rule p)) (hm : mismatch p) : False := by
  obtain ⟨c⟩ := f.hasCode
  have eq := extend_valid hv _ (c.tab_local (rule p)) (c.tab_nonneg (rule_pos p))
    (c.tab_norm (rule_norm p)) (c.margin hp (rule_pos p)) c.zeroX
  have pinEq : law (c.tab (runRule p true)) = trunc (c.tab (rule p)) (r 0) c.zeroX :=
    funext (c.tab_pin (rule_norm p))
  have out := c.tally_spec hp true {1} my (by decide) c.vals_zero
  rw [image_singleton,pinEq] at out
  obtain ⟨hpos,hans⟩ := c.formula_rep hp
  rw [hans,out] at eq
  have e := (div_eq_div_iff hpos.ne' (by norm_num : (32768:ℝ) ≠ 0)).mp eq
  apply hm
  exact_mod_cast e
end

/- Local rules for the witnesses. The Reads proofs ensure that the
only signals used by a rule are delivered along available paths. -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
noncomputable section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} {f : Frame G r}

-- A role chooses a fair bit with the remaining probability, or copies
-- each of its listed inputs with probability 1/4.
abbrev Row := Bits → ℕ
def row0 : Row := fun _ => 3
def row1 (i : K) : Row := fun z => 2 + addBit (z i)
def row2 (i j : K) : Row := fun z => 1 + addBit (z i) + addBit (z j)
def row3 (i j k : K) : Row := fun z => addBit (z i) + addBit (z j) + addBit (z k)

def Input (f : Frame G r) (a : R) (k : K) := f.live k ∧ Wire G r (f.src k) (r a)
def Reads (f : Frame G r) (a : R) (p : Row) :=
  ∀ z w, (∀ k, Input f a k → z k = w k) → p z = p w

variable {a : R} {i j k : K}
lemma read0 : Reads f a row0 := fun _ _ _ => rfl
lemma read1 (hi : Input f a i) : Reads f a (row1 i) := by
  intro z w e
  rw [row1,row1,e _ hi]
lemma read2 (hi : Input f a i) (hj : Input f a j) : Reads f a (row2 i j) := by
  intro z w e
  rw [row2,row2,e _ hi,e _ hj]
lemma read3 (hi : Input f a i) (hj : Input f a j) (hk : Input f a k) :
    Reads f a (row3 i j k) := by
  intro z w e
  rw [row3,row3,e _ hi,e _ hj,e _ hk]

lemma badRows (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
    (f : Frame G r) (t y a b : Row)
    (ht : Reads f 0 t) (hy : Reads f 1 y) (ha : Reads f 2 a) (hb : Reads f 3 b)
    (hm : mismatch (four t y a b)) : False := by
  apply refute hv f _ _ hm
  have e : ∀ i, Reads f i (four t y a b i) := all4.mpr ⟨ht,hy,ha,hb⟩
  intro i z w eq
  funext v
  unfold rule num
  rw [e i _ _ (fun k hk => eq k hk.1 hk.2)]
end

/- Obstructions. Each lemma uses at most three directed paths or pairs
of paths from a common source. All other inputs are ignored. The final
argument of badRows is the kernel check of the integer inequality. -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096
section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}
    (hG : Acyclic G) (hr : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1))
include hG hr hv

lemma no_AB_AT_BY (pAB : H G r 2 3) (pAT : H G r 2 0) (pBY : H G r 3 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  obtain ⟨u1,h1,s1,t1⟩ := pAT
  obtain ⟨u2,h2,s2,t2⟩ := pBY
  exact badRows hv ⟨three u0 u1 u2,hr,hG⟩
    (row1 (lat 1)) (row1 (lat 2)) (row2 (lat 0) (lat 1)) (row2 (lat 0) (lat 2))
    (read1 ⟨h1,t1⟩) (read1 ⟨h2,t2⟩) (read2 ⟨h0,s0⟩ ⟨h1,s1⟩) (read2 ⟨h0,t0⟩ ⟨h2,s2⟩) (by decide +kernel)

lemma no_AB_AT_by (pAB : H G r 2 3) (pAT : H G r 2 0) (pby : D G r 3 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  obtain ⟨u1,h1,s1,t1⟩ := pAT
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row1 (lat 1)) (row1 (obs 3)) (row2 (lat 0) (lat 1)) (row1 (lat 0))
    (read1 ⟨h1,t1⟩) (read1 ⟨trivial,pby⟩) (read2 ⟨h0,s0⟩ ⟨h1,s1⟩) (read1 ⟨h0,t0⟩) (by decide +kernel)

lemma no_AB_AT_yb (pAB : H G r 2 3) (pAT : H G r 2 0) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  obtain ⟨u1,h1,s1,t1⟩ := pAT
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row1 (lat 1)) row0 (row2 (lat 0) (lat 1)) (row2 (lat 0) (obs 1))
    (read1 ⟨h1,t1⟩) read0 (read2 ⟨h0,s0⟩ ⟨h1,s1⟩) (read2 ⟨h0,t0⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_AB_AY_bt (pAB : H G r 2 3) (pAY : H G r 2 1) (pbt : D G r 3 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  obtain ⟨u1,h1,s1,t1⟩ := pAY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (lat 1)) (row2 (lat 0) (lat 1)) (row1 (lat 0))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨h1,t1⟩) (read2 ⟨h0,s0⟩ ⟨h1,s1⟩) (read1 ⟨h0,t0⟩) (by decide +kernel)

lemma no_AB_BY_bt (pAB : H G r 2 3) (pBY : H G r 3 1) (pbt : D G r 3 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  obtain ⟨u1,h1,s1,t1⟩ := pBY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (lat 1)) (row1 (lat 0)) (row2 (lat 0) (lat 1))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨h1,t1⟩) (read1 ⟨h0,s0⟩) (read2 ⟨h0,t0⟩ ⟨h1,s1⟩) (by decide +kernel)

lemma no_AB_BY_ta (pAB : H G r 2 3) (pBY : H G r 3 1) (pta : D G r 0 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  obtain ⟨u1,h1,s1,t1⟩ := pBY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    row0 (row1 (lat 1)) (row2 (lat 0) (obs 0)) (row2 (lat 0) (lat 1))
    read0 (read1 ⟨h1,t1⟩) (read2 ⟨h0,s0⟩ ⟨trivial,pta⟩) (read2 ⟨h0,t0⟩ ⟨h1,s1⟩) (by decide +kernel)

lemma no_AB_at_by (pAB : H G r 2 3) (pat : D G r 2 0) (pby : D G r 3 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 2)) (row1 (obs 3)) (row1 (lat 0)) (row1 (lat 0))
    (read1 ⟨trivial,pat⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨h0,s0⟩) (read1 ⟨h0,t0⟩) (by decide +kernel)

lemma no_AB_ay_bt (pAB : H G r 2 3) (pay : D G r 2 1) (pbt : D G r 3 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (obs 2)) (row1 (lat 0)) (row1 (lat 0))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨trivial,pay⟩) (read1 ⟨h0,s0⟩) (read1 ⟨h0,t0⟩) (by decide +kernel)

lemma no_AB_bt_by (pAB : H G r 2 3) (pbt : D G r 3 0) (pby : D G r 3 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (obs 3)) (row1 (lat 0)) (row1 (lat 0))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨h0,s0⟩) (read1 ⟨h0,t0⟩) (by decide +kernel)

lemma no_AB_bt_ya (pAB : H G r 2 3) (pbt : D G r 3 0) (pya : D G r 1 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) row0 (row2 (lat 0) (obs 1)) (row1 (lat 0))
    (read1 ⟨trivial,pbt⟩) read0 (read2 ⟨h0,s0⟩ ⟨trivial,pya⟩) (read1 ⟨h0,t0⟩) (by decide +kernel)

lemma no_AB_bt_yb (pAB : H G r 2 3) (pbt : D G r 3 0) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) row0 (row1 (lat 0)) (row2 (lat 0) (obs 1))
    (read1 ⟨trivial,pbt⟩) read0 (read1 ⟨h0,s0⟩) (read2 ⟨h0,t0⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_AB_by_ta (pAB : H G r 2 3) (pby : D G r 3 1) (pta : D G r 0 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    row0 (row1 (obs 3)) (row2 (lat 0) (obs 0)) (row1 (lat 0))
    read0 (read1 ⟨trivial,pby⟩) (read2 ⟨h0,s0⟩ ⟨trivial,pta⟩) (read1 ⟨h0,t0⟩) (by decide +kernel)

lemma no_AB_by_yt (pAB : H G r 2 3) (pby : D G r 3 1) (pyt : D G r 1 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 1)) (row1 (obs 3)) (row1 (lat 0)) (row1 (lat 0))
    (read1 ⟨trivial,pyt⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨h0,s0⟩) (read1 ⟨h0,t0⟩) (by decide +kernel)

lemma no_AB_ta_yb (pAB : H G r 2 3) (pta : D G r 0 2) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAB
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    row0 row0 (row2 (lat 0) (obs 0)) (row2 (lat 0) (obs 1))
    read0 read0 (read2 ⟨h0,s0⟩ ⟨trivial,pta⟩) (read2 ⟨h0,t0⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_AT_AY (pAT : H G r 2 0) (pAY : H G r 2 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  obtain ⟨u1,h1,s1,t1⟩ := pAY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (lat 1)) (row2 (lat 0) (lat 1)) row0
    (read1 ⟨h0,t0⟩) (read1 ⟨h1,t1⟩) (read2 ⟨h0,s0⟩ ⟨h1,s1⟩) read0 (by decide +kernel)

lemma no_AT_BT_BY (pAT : H G r 2 0) (pBT : H G r 3 0) (pBY : H G r 3 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  obtain ⟨u1,h1,s1,t1⟩ := pBT
  obtain ⟨u2,h2,s2,t2⟩ := pBY
  exact badRows hv ⟨three u0 u1 u2,hr,hG⟩
    (row2 (lat 0) (lat 1)) (row1 (lat 2)) (row1 (lat 0)) (row2 (lat 1) (lat 2))
    (read2 ⟨h0,t0⟩ ⟨h1,t1⟩) (read1 ⟨h2,t2⟩) (read1 ⟨h0,s0⟩) (read2 ⟨h1,s1⟩ ⟨h2,s2⟩) (by decide +kernel)

lemma no_AT_BT_by (pAT : H G r 2 0) (pBT : H G r 3 0) (pby : D G r 3 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  obtain ⟨u1,h1,s1,t1⟩ := pBT
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row2 (lat 0) (lat 1)) (row1 (obs 3)) (row1 (lat 0)) (row1 (lat 1))
    (read2 ⟨h0,t0⟩ ⟨h1,t1⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨h0,s0⟩) (read1 ⟨h1,s1⟩) (by decide +kernel)

lemma no_AT_BT_yb (pAT : H G r 2 0) (pBT : H G r 3 0) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  obtain ⟨u1,h1,s1,t1⟩ := pBT
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row2 (lat 0) (lat 1)) row0 (row1 (lat 0)) (row2 (lat 1) (obs 1))
    (read2 ⟨h0,t0⟩ ⟨h1,t1⟩) read0 (read1 ⟨h0,s0⟩) (read2 ⟨h1,s1⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_AT_BY_ba (pAT : H G r 2 0) (pBY : H G r 3 1) (pba : D G r 3 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  obtain ⟨u1,h1,s1,t1⟩ := pBY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (lat 1)) (row2 (lat 0) (obs 3)) (row1 (lat 1))
    (read1 ⟨h0,t0⟩) (read1 ⟨h1,t1⟩) (read2 ⟨h0,s0⟩ ⟨trivial,pba⟩) (read1 ⟨h1,s1⟩) (by decide +kernel)

lemma no_AT_BY_bt (pAT : H G r 2 0) (pBY : H G r 3 1) (pbt : D G r 3 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  obtain ⟨u1,h1,s1,t1⟩ := pBY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row2 (lat 0) (obs 3)) (row1 (lat 1)) (row1 (lat 0)) (row1 (lat 1))
    (read2 ⟨h0,t0⟩ ⟨trivial,pbt⟩) (read1 ⟨h1,t1⟩) (read1 ⟨h0,s0⟩) (read1 ⟨h1,s1⟩) (by decide +kernel)

lemma no_AT_BY_tb (pAT : H G r 2 0) (pBY : H G r 3 1) (ptb : D G r 0 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  obtain ⟨u1,h1,s1,t1⟩ := pBY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (lat 1)) (row1 (lat 0)) (row2 (lat 1) (obs 0))
    (read1 ⟨h0,t0⟩) (read1 ⟨h1,t1⟩) (read1 ⟨h0,s0⟩) (read2 ⟨h1,s1⟩ ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_AT_BY_yt (pAT : H G r 2 0) (pBY : H G r 3 1) (pyt : D G r 1 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  obtain ⟨u1,h1,s1,t1⟩ := pBY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row2 (lat 0) (obs 1)) (row1 (lat 1)) (row1 (lat 0)) (row1 (lat 1))
    (read2 ⟨h0,t0⟩ ⟨trivial,pyt⟩) (read1 ⟨h1,t1⟩) (read1 ⟨h0,s0⟩) (read1 ⟨h1,s1⟩) (by decide +kernel)

lemma no_AT_TY_tb (pAT : H G r 2 0) (pTY : H G r 0 1) (ptb : D G r 0 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  obtain ⟨u1,h1,s1,t1⟩ := pTY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row2 (lat 0) (lat 1)) (row1 (lat 1)) (row1 (lat 0)) (row1 (obs 0))
    (read2 ⟨h0,t0⟩ ⟨h1,s1⟩) (read1 ⟨h1,t1⟩) (read1 ⟨h0,s0⟩) (read1 ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_AT_TY_yb (pAT : H G r 2 0) (pTY : H G r 0 1) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  obtain ⟨u1,h1,s1,t1⟩ := pTY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row2 (lat 0) (lat 1)) (row1 (lat 1)) (row1 (lat 0)) (row1 (obs 1))
    (read2 ⟨h0,t0⟩ ⟨h1,s1⟩) (read1 ⟨h1,t1⟩) (read1 ⟨h0,s0⟩) (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_AT_ab_by (pAT : H G r 2 0) (pab : D G r 2 3) (pby : D G r 3 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (obs 3)) (row1 (lat 0)) (row1 (obs 2))
    (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨h0,s0⟩) (read1 ⟨trivial,pab⟩) (by decide +kernel)

lemma no_AT_ay (pAT : H G r 2 0) (pay : D G r 2 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (obs 2)) (row1 (lat 0)) row0
    (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pay⟩) (read1 ⟨h0,s0⟩) read0 (by decide +kernel)

lemma no_AT_ba_by (pAT : H G r 2 0) (pba : D G r 3 2) (pby : D G r 3 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (obs 3)) (row2 (lat 0) (obs 3)) row0
    (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pby⟩) (read2 ⟨h0,s0⟩ ⟨trivial,pba⟩) read0 (by decide +kernel)

lemma no_AT_ba_yb (pAT : H G r 2 0) (pba : D G r 3 2) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) row0 (row2 (lat 0) (obs 3)) (row1 (obs 1))
    (read1 ⟨h0,t0⟩) read0 (read2 ⟨h0,s0⟩ ⟨trivial,pba⟩) (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_AT_bt_by (pAT : H G r 2 0) (pbt : D G r 3 0) (pby : D G r 3 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row2 (lat 0) (obs 3)) (row1 (obs 3)) (row1 (lat 0)) row0
    (read2 ⟨h0,t0⟩ ⟨trivial,pbt⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨h0,s0⟩) read0 (by decide +kernel)

lemma no_AT_bt_yb (pAT : H G r 2 0) (pbt : D G r 3 0) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row2 (lat 0) (obs 3)) row0 (row1 (lat 0)) (row1 (obs 1))
    (read2 ⟨h0,t0⟩ ⟨trivial,pbt⟩) read0 (read1 ⟨h0,s0⟩) (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_AT_by_yt (pAT : H G r 2 0) (pby : D G r 3 1) (pyt : D G r 1 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row2 (lat 0) (obs 1)) (row1 (obs 3)) (row1 (lat 0)) row0
    (read2 ⟨h0,t0⟩ ⟨trivial,pyt⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨h0,s0⟩) read0 (by decide +kernel)

lemma no_AT_tb_yb (pAT : H G r 2 0) (ptb : D G r 0 3) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) row0 (row1 (lat 0)) (row2 (obs 0) (obs 1))
    (read1 ⟨h0,t0⟩) read0 (read1 ⟨h0,s0⟩) (read2 ⟨trivial,ptb⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_AT_tb_yt (pAT : H G r 2 0) (ptb : D G r 0 3) (pyt : D G r 1 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row2 (lat 0) (obs 1)) row0 (row1 (lat 0)) (row1 (obs 0))
    (read2 ⟨h0,t0⟩ ⟨trivial,pyt⟩) read0 (read1 ⟨h0,s0⟩) (read1 ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_AT_ya (pAT : H G r 2 0) (pya : D G r 1 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) row0 (row2 (lat 0) (obs 1)) row0
    (read1 ⟨h0,t0⟩) read0 (read2 ⟨h0,s0⟩ ⟨trivial,pya⟩) read0 (by decide +kernel)

lemma no_AT_yb_yt (pAT : H G r 2 0) (pyb : D G r 1 3) (pyt : D G r 1 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row2 (lat 0) (obs 1)) row0 (row1 (lat 0)) (row1 (obs 1))
    (read2 ⟨h0,t0⟩ ⟨trivial,pyt⟩) read0 (read1 ⟨h0,s0⟩) (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_AY_BT_ba (pAY : H G r 2 1) (pBT : H G r 3 0) (pba : D G r 3 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAY
  obtain ⟨u1,h1,s1,t1⟩ := pBT
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row1 (lat 1)) (row1 (lat 0)) (row2 (lat 0) (obs 3)) (row1 (lat 1))
    (read1 ⟨h1,t1⟩) (read1 ⟨h0,t0⟩) (read2 ⟨h0,s0⟩ ⟨trivial,pba⟩) (read1 ⟨h1,s1⟩) (by decide +kernel)

lemma no_AY_ab_bt (pAY : H G r 2 1) (pab : D G r 2 3) (pbt : D G r 3 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (lat 0)) (row1 (lat 0)) (row1 (obs 2))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨h0,t0⟩) (read1 ⟨h0,s0⟩) (read1 ⟨trivial,pab⟩) (by decide +kernel)

lemma no_AY_at (pAY : H G r 2 1) (pat : D G r 2 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 2)) (row1 (lat 0)) (row1 (lat 0)) row0
    (read1 ⟨trivial,pat⟩) (read1 ⟨h0,t0⟩) (read1 ⟨h0,s0⟩) read0 (by decide +kernel)

lemma no_AY_ba_bt (pAY : H G r 2 1) (pba : D G r 3 2) (pbt : D G r 3 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (lat 0)) (row2 (lat 0) (obs 3)) row0
    (read1 ⟨trivial,pbt⟩) (read1 ⟨h0,t0⟩) (read2 ⟨h0,s0⟩ ⟨trivial,pba⟩) read0 (by decide +kernel)

lemma no_AY_ba_tb (pAY : H G r 2 1) (pba : D G r 3 2) (ptb : D G r 0 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    row0 (row1 (lat 0)) (row2 (lat 0) (obs 3)) (row1 (obs 0))
    read0 (read1 ⟨h0,t0⟩) (read2 ⟨h0,s0⟩ ⟨trivial,pba⟩) (read1 ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_AY_bt_yb (pAY : H G r 2 1) (pbt : D G r 3 0) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (lat 0)) (row1 (lat 0)) (row1 (obs 1))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨h0,t0⟩) (read1 ⟨h0,s0⟩) (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_AY_ta (pAY : H G r 2 1) (pta : D G r 0 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    row0 (row1 (lat 0)) (row2 (lat 0) (obs 0)) row0
    read0 (read1 ⟨h0,t0⟩) (read2 ⟨h0,s0⟩ ⟨trivial,pta⟩) read0 (by decide +kernel)

lemma no_AY_yt (pAY : H G r 2 1) (pyt : D G r 1 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pAY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 1)) (row1 (lat 0)) (row1 (lat 0)) row0
    (read1 ⟨trivial,pyt⟩) (read1 ⟨h0,t0⟩) (read1 ⟨h0,s0⟩) read0 (by decide +kernel)

lemma no_BT_BY_at (pBT : H G r 3 0) (pBY : H G r 3 1) (pat : D G r 2 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBT
  obtain ⟨u1,h1,s1,t1⟩ := pBY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row2 (lat 0) (obs 2)) (row1 (lat 1)) row0 (row2 (lat 0) (lat 1))
    (read2 ⟨h0,t0⟩ ⟨trivial,pat⟩) (read1 ⟨h1,t1⟩) read0 (read2 ⟨h0,s0⟩ ⟨h1,s1⟩) (by decide +kernel)

lemma no_BT_BY_ba (pBT : H G r 3 0) (pBY : H G r 3 1) (pba : D G r 3 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBT
  obtain ⟨u1,h1,s1,t1⟩ := pBY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (lat 1)) (row1 (obs 3)) (row2 (lat 0) (lat 1))
    (read1 ⟨h0,t0⟩) (read1 ⟨h1,t1⟩) (read1 ⟨trivial,pba⟩) (read2 ⟨h0,s0⟩ ⟨h1,s1⟩) (by decide +kernel)

lemma no_BT_BY_ta (pBT : H G r 3 0) (pBY : H G r 3 1) (pta : D G r 0 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBT
  obtain ⟨u1,h1,s1,t1⟩ := pBY
  exact badRows hv ⟨three u0 u1 (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (lat 1)) (row1 (obs 0)) (row2 (lat 0) (lat 1))
    (read1 ⟨h0,t0⟩) (read1 ⟨h1,t1⟩) (read1 ⟨trivial,pta⟩) (read2 ⟨h0,s0⟩ ⟨h1,s1⟩) (by decide +kernel)

lemma no_BT_at_by (pBT : H G r 3 0) (pat : D G r 2 0) (pby : D G r 3 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row2 (lat 0) (obs 2)) (row1 (obs 3)) row0 (row1 (lat 0))
    (read2 ⟨h0,t0⟩ ⟨trivial,pat⟩) (read1 ⟨trivial,pby⟩) read0 (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BT_at_yb (pBT : H G r 3 0) (pat : D G r 2 0) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row2 (lat 0) (obs 2)) row0 row0 (row2 (lat 0) (obs 1))
    (read2 ⟨h0,t0⟩ ⟨trivial,pat⟩) read0 read0 (read2 ⟨h0,s0⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_BT_ay_ba (pBT : H G r 3 0) (pay : D G r 2 1) (pba : D G r 3 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (obs 2)) (row1 (obs 3)) (row1 (lat 0))
    (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pay⟩) (read1 ⟨trivial,pba⟩) (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BT_ba_by (pBT : H G r 3 0) (pba : D G r 3 2) (pby : D G r 3 1) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (obs 3)) (row1 (obs 3)) (row1 (lat 0))
    (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨trivial,pba⟩) (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BT_ba_ya (pBT : H G r 3 0) (pba : D G r 3 2) (pya : D G r 1 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) row0 (row2 (obs 3) (obs 1)) (row1 (lat 0))
    (read1 ⟨h0,t0⟩) read0 (read2 ⟨trivial,pba⟩ ⟨trivial,pya⟩) (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BT_ba_yb (pBT : H G r 3 0) (pba : D G r 3 2) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) row0 (row1 (obs 3)) (row2 (lat 0) (obs 1))
    (read1 ⟨h0,t0⟩) read0 (read1 ⟨trivial,pba⟩) (read2 ⟨h0,s0⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_BT_by_ya (pBT : H G r 3 0) (pby : D G r 3 1) (pya : D G r 1 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (obs 3)) (row1 (obs 1)) (row1 (lat 0))
    (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨trivial,pya⟩) (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BT_ta_yb (pBT : H G r 3 0) (pta : D G r 0 2) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBT
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) row0 (row1 (obs 0)) (row2 (lat 0) (obs 1))
    (read1 ⟨h0,t0⟩) read0 (read1 ⟨trivial,pta⟩) (read2 ⟨h0,s0⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_BY_ab_bt (pBY : H G r 3 1) (pab : D G r 2 3) (pbt : D G r 3 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (lat 0)) row0 (row2 (lat 0) (obs 2))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨h0,t0⟩) read0 (read2 ⟨h0,s0⟩ ⟨trivial,pab⟩) (by decide +kernel)

lemma no_BY_at_ba (pBY : H G r 3 1) (pat : D G r 2 0) (pba : D G r 3 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 2)) (row1 (lat 0)) (row1 (obs 3)) (row1 (lat 0))
    (read1 ⟨trivial,pat⟩) (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pba⟩) (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BY_at_bt (pBY : H G r 3 1) (pat : D G r 2 0) (pbt : D G r 3 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row2 (obs 2) (obs 3)) (row1 (lat 0)) row0 (row1 (lat 0))
    (read2 ⟨trivial,pat⟩ ⟨trivial,pbt⟩) (read1 ⟨h0,t0⟩) read0 (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BY_at_tb (pBY : H G r 3 1) (pat : D G r 2 0) (ptb : D G r 0 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 2)) (row1 (lat 0)) row0 (row2 (lat 0) (obs 0))
    (read1 ⟨trivial,pat⟩) (read1 ⟨h0,t0⟩) read0 (read2 ⟨h0,s0⟩ ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_BY_at_yt (pBY : H G r 3 1) (pat : D G r 2 0) (pyt : D G r 1 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row2 (obs 2) (obs 1)) (row1 (lat 0)) row0 (row1 (lat 0))
    (read2 ⟨trivial,pat⟩ ⟨trivial,pyt⟩) (read1 ⟨h0,t0⟩) read0 (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BY_ba_bt (pBY : H G r 3 1) (pba : D G r 3 2) (pbt : D G r 3 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (lat 0)) (row1 (obs 3)) (row1 (lat 0))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pba⟩) (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BY_ba_ta (pBY : H G r 3 1) (pba : D G r 3 2) (pta : D G r 0 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    row0 (row1 (lat 0)) (row2 (obs 3) (obs 0)) (row1 (lat 0))
    read0 (read1 ⟨h0,t0⟩) (read2 ⟨trivial,pba⟩ ⟨trivial,pta⟩) (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BY_ba_tb (pBY : H G r 3 1) (pba : D G r 3 2) (ptb : D G r 0 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    row0 (row1 (lat 0)) (row1 (obs 3)) (row2 (lat 0) (obs 0))
    read0 (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pba⟩) (read2 ⟨h0,s0⟩ ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_BY_ba_yt (pBY : H G r 3 1) (pba : D G r 3 2) (pyt : D G r 1 0) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 1)) (row1 (lat 0)) (row1 (obs 3)) (row1 (lat 0))
    (read1 ⟨trivial,pyt⟩) (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pba⟩) (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BY_bt_ya (pBY : H G r 3 1) (pbt : D G r 3 0) (pya : D G r 1 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (lat 0)) (row1 (obs 1)) (row1 (lat 0))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pya⟩) (read1 ⟨h0,s0⟩) (by decide +kernel)

lemma no_BY_ta_tb (pBY : H G r 3 1) (pta : D G r 0 2) (ptb : D G r 0 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pBY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    row0 (row1 (lat 0)) (row1 (obs 0)) (row2 (lat 0) (obs 0))
    read0 (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pta⟩) (read2 ⟨h0,s0⟩ ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_TY_at_tb (pTY : H G r 0 1) (pat : D G r 2 0) (ptb : D G r 0 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pTY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row2 (lat 0) (obs 2)) (row1 (lat 0)) row0 (row1 (obs 0))
    (read2 ⟨h0,s0⟩ ⟨trivial,pat⟩) (read1 ⟨h0,t0⟩) read0 (read1 ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_TY_at_yb (pTY : H G r 0 1) (pat : D G r 2 0) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pTY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row2 (lat 0) (obs 2)) (row1 (lat 0)) row0 (row1 (obs 1))
    (read2 ⟨h0,s0⟩ ⟨trivial,pat⟩) (read1 ⟨h0,t0⟩) read0 (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_TY_ba_tb (pTY : H G r 0 1) (pba : D G r 3 2) (ptb : D G r 0 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pTY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (lat 0)) (row1 (obs 3)) (row1 (obs 0))
    (read1 ⟨h0,s0⟩) (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pba⟩) (read1 ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_TY_ba_yb (pTY : H G r 0 1) (pba : D G r 3 2) (pyb : D G r 1 3) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pTY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (lat 0)) (row1 (obs 3)) (row1 (obs 1))
    (read1 ⟨h0,s0⟩) (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pba⟩) (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_TY_ta (pTY : H G r 0 1) (pta : D G r 0 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pTY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (lat 0)) (row1 (obs 0)) row0
    (read1 ⟨h0,s0⟩) (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pta⟩) read0 (by decide +kernel)

lemma no_TY_ya (pTY : H G r 0 1) (pya : D G r 1 2) : False := by
  obtain ⟨u0,h0,s0,t0⟩ := pTY
  exact badRows hv ⟨three u0 (r 0) (r 0),hr,hG⟩
    (row1 (lat 0)) (row1 (lat 0)) (row1 (obs 1)) row0
    (read1 ⟨h0,s0⟩) (read1 ⟨h0,t0⟩) (read1 ⟨trivial,pya⟩) read0 (by decide +kernel)

lemma no_ab_at_by (pab : D G r 2 3) (pat : D G r 2 0) (pby : D G r 3 1) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 2)) (row1 (obs 3)) row0 (row1 (obs 2))
    (read1 ⟨trivial,pat⟩) (read1 ⟨trivial,pby⟩) read0 (read1 ⟨trivial,pab⟩) (by decide +kernel)

lemma no_ab_ay_bt (pab : D G r 2 3) (pay : D G r 2 1) (pbt : D G r 3 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (obs 2)) row0 (row1 (obs 2))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨trivial,pay⟩) read0 (read1 ⟨trivial,pab⟩) (by decide +kernel)

lemma no_ab_bt_by (pab : D G r 2 3) (pbt : D G r 3 0) (pby : D G r 3 1) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (obs 3)) row0 (row1 (obs 2))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨trivial,pby⟩) read0 (read1 ⟨trivial,pab⟩) (by decide +kernel)

lemma no_ab_bt_ya (pab : D G r 2 3) (pbt : D G r 3 0) (pya : D G r 1 2) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) row0 (row1 (obs 1)) (row1 (obs 2))
    (read1 ⟨trivial,pbt⟩) read0 (read1 ⟨trivial,pya⟩) (read1 ⟨trivial,pab⟩) (by decide +kernel)

lemma no_ab_bt_yb (pab : D G r 2 3) (pbt : D G r 3 0) (pyb : D G r 1 3) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) row0 row0 (row2 (obs 2) (obs 1))
    (read1 ⟨trivial,pbt⟩) read0 read0 (read2 ⟨trivial,pab⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_ab_by_yt (pab : D G r 2 3) (pby : D G r 3 1) (pyt : D G r 1 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 1)) (row1 (obs 3)) row0 (row1 (obs 2))
    (read1 ⟨trivial,pyt⟩) (read1 ⟨trivial,pby⟩) read0 (read1 ⟨trivial,pab⟩) (by decide +kernel)

lemma no_at_ay (pat : D G r 2 0) (pay : D G r 2 1) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 2)) (row1 (obs 2)) row0 row0
    (read1 ⟨trivial,pat⟩) (read1 ⟨trivial,pay⟩) read0 read0 (by decide +kernel)

lemma no_at_ba_by (pat : D G r 2 0) (pba : D G r 3 2) (pby : D G r 3 1) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 2)) (row1 (obs 3)) (row1 (obs 3)) row0
    (read1 ⟨trivial,pat⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨trivial,pba⟩) read0 (by decide +kernel)

lemma no_at_ba_yb (pat : D G r 2 0) (pba : D G r 3 2) (pyb : D G r 1 3) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 2)) row0 (row1 (obs 3)) (row1 (obs 1))
    (read1 ⟨trivial,pat⟩) read0 (read1 ⟨trivial,pba⟩) (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_at_bt_by (pat : D G r 2 0) (pbt : D G r 3 0) (pby : D G r 3 1) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row2 (obs 2) (obs 3)) (row1 (obs 3)) row0 row0
    (read2 ⟨trivial,pat⟩ ⟨trivial,pbt⟩) (read1 ⟨trivial,pby⟩) read0 read0 (by decide +kernel)

lemma no_at_bt_yb (pat : D G r 2 0) (pbt : D G r 3 0) (pyb : D G r 1 3) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row2 (obs 2) (obs 3)) row0 row0 (row1 (obs 1))
    (read2 ⟨trivial,pat⟩ ⟨trivial,pbt⟩) read0 read0 (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_at_by_yt (pat : D G r 2 0) (pby : D G r 3 1) (pyt : D G r 1 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row2 (obs 2) (obs 1)) (row1 (obs 3)) row0 row0
    (read2 ⟨trivial,pat⟩ ⟨trivial,pyt⟩) (read1 ⟨trivial,pby⟩) read0 read0 (by decide +kernel)

lemma no_at_tb_yb (pat : D G r 2 0) (ptb : D G r 0 3) (pyb : D G r 1 3) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 2)) row0 row0 (row2 (obs 0) (obs 1))
    (read1 ⟨trivial,pat⟩) read0 read0 (read2 ⟨trivial,ptb⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_at_tb_yt (pat : D G r 2 0) (ptb : D G r 0 3) (pyt : D G r 1 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row2 (obs 2) (obs 1)) row0 row0 (row1 (obs 0))
    (read2 ⟨trivial,pat⟩ ⟨trivial,pyt⟩) read0 read0 (read1 ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_at_ya (pat : D G r 2 0) (pya : D G r 1 2) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 2)) row0 (row1 (obs 1)) row0
    (read1 ⟨trivial,pat⟩) read0 (read1 ⟨trivial,pya⟩) read0 (by decide +kernel)

lemma no_at_yb_yt (pat : D G r 2 0) (pyb : D G r 1 3) (pyt : D G r 1 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row2 (obs 2) (obs 1)) row0 row0 (row1 (obs 1))
    (read2 ⟨trivial,pat⟩ ⟨trivial,pyt⟩) read0 read0 (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_ay_ba_bt (pay : D G r 2 1) (pba : D G r 3 2) (pbt : D G r 3 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (obs 2)) (row1 (obs 3)) row0
    (read1 ⟨trivial,pbt⟩) (read1 ⟨trivial,pay⟩) (read1 ⟨trivial,pba⟩) read0 (by decide +kernel)

lemma no_ay_bt_yb (pay : D G r 2 1) (pbt : D G r 3 0) (pyb : D G r 1 3) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (obs 2)) row0 (row1 (obs 1))
    (read1 ⟨trivial,pbt⟩) (read1 ⟨trivial,pay⟩) read0 (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_ay_yt (pay : D G r 2 1) (pyt : D G r 1 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 1)) (row1 (obs 2)) row0 row0
    (read1 ⟨trivial,pyt⟩) (read1 ⟨trivial,pay⟩) read0 read0 (by decide +kernel)

lemma no_ba_bt_by (pba : D G r 3 2) (pbt : D G r 3 0) (pby : D G r 3 1) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (obs 3)) (row1 (obs 3)) row0
    (read1 ⟨trivial,pbt⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨trivial,pba⟩) read0 (by decide +kernel)

lemma no_ba_bt_ya (pba : D G r 3 2) (pbt : D G r 3 0) (pya : D G r 1 2) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) row0 (row2 (obs 3) (obs 1)) row0
    (read1 ⟨trivial,pbt⟩) read0 (read2 ⟨trivial,pba⟩ ⟨trivial,pya⟩) read0 (by decide +kernel)

lemma no_ba_bt_yb (pba : D G r 3 2) (pbt : D G r 3 0) (pyb : D G r 1 3) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) row0 (row1 (obs 3)) (row1 (obs 1))
    (read1 ⟨trivial,pbt⟩) read0 (read1 ⟨trivial,pba⟩) (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_ba_by_ta (pba : D G r 3 2) (pby : D G r 3 1) (pta : D G r 0 2) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    row0 (row1 (obs 3)) (row2 (obs 3) (obs 0)) row0
    read0 (read1 ⟨trivial,pby⟩) (read2 ⟨trivial,pba⟩ ⟨trivial,pta⟩) read0 (by decide +kernel)

lemma no_ba_by_yt (pba : D G r 3 2) (pby : D G r 3 1) (pyt : D G r 1 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 1)) (row1 (obs 3)) (row1 (obs 3)) row0
    (read1 ⟨trivial,pyt⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨trivial,pba⟩) read0 (by decide +kernel)

lemma no_ba_ta_yb (pba : D G r 3 2) (pta : D G r 0 2) (pyb : D G r 1 3) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    row0 row0 (row2 (obs 3) (obs 0)) (row1 (obs 1))
    read0 read0 (read2 ⟨trivial,pba⟩ ⟨trivial,pta⟩) (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_ba_tb_ya (pba : D G r 3 2) (ptb : D G r 0 3) (pya : D G r 1 2) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    row0 row0 (row2 (obs 3) (obs 1)) (row1 (obs 0))
    read0 read0 (read2 ⟨trivial,pba⟩ ⟨trivial,pya⟩) (read1 ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_ba_tb_yb (pba : D G r 3 2) (ptb : D G r 0 3) (pyb : D G r 1 3) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    row0 row0 (row1 (obs 3)) (row2 (obs 0) (obs 1))
    read0 read0 (read1 ⟨trivial,pba⟩) (read2 ⟨trivial,ptb⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_ba_tb_yt (pba : D G r 3 2) (ptb : D G r 0 3) (pyt : D G r 1 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 1)) row0 (row1 (obs 3)) (row1 (obs 0))
    (read1 ⟨trivial,pyt⟩) read0 (read1 ⟨trivial,pba⟩) (read1 ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_ba_yb_yt (pba : D G r 3 2) (pyb : D G r 1 3) (pyt : D G r 1 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 1)) row0 (row1 (obs 3)) (row1 (obs 1))
    (read1 ⟨trivial,pyt⟩) read0 (read1 ⟨trivial,pba⟩) (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_bt_by_ya (pbt : D G r 3 0) (pby : D G r 3 1) (pya : D G r 1 2) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) (row1 (obs 3)) (row1 (obs 1)) row0
    (read1 ⟨trivial,pbt⟩) (read1 ⟨trivial,pby⟩) (read1 ⟨trivial,pya⟩) read0 (by decide +kernel)

lemma no_bt_ya_yb (pbt : D G r 3 0) (pya : D G r 1 2) (pyb : D G r 1 3) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 3)) row0 (row1 (obs 1)) (row1 (obs 1))
    (read1 ⟨trivial,pbt⟩) read0 (read1 ⟨trivial,pya⟩) (read1 ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_by_tb (pby : D G r 3 1) (ptb : D G r 0 3) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    row0 (row1 (obs 3)) row0 (row1 (obs 0))
    read0 (read1 ⟨trivial,pby⟩) read0 (read1 ⟨trivial,ptb⟩) (by decide +kernel)

lemma no_ta_tb_yb (pta : D G r 0 2) (ptb : D G r 0 3) (pyb : D G r 1 3) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    row0 row0 (row1 (obs 0)) (row2 (obs 0) (obs 1))
    read0 read0 (read1 ⟨trivial,pta⟩) (read2 ⟨trivial,ptb⟩ ⟨trivial,pyb⟩) (by decide +kernel)

lemma no_ta_ya (pta : D G r 0 2) (pya : D G r 1 2) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    row0 row0 (row2 (obs 0) (obs 1)) row0
    read0 read0 (read2 ⟨trivial,pta⟩ ⟨trivial,pya⟩) read0 (by decide +kernel)

lemma no_ta_yt (pta : D G r 0 2) (pyt : D G r 1 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 1)) row0 (row1 (obs 0)) row0
    (read1 ⟨trivial,pyt⟩) read0 (read1 ⟨trivial,pta⟩) read0 (by decide +kernel)

lemma no_ty (pty : D G r 0 1) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    row0 (row1 (obs 0)) row0 row0
    read0 (read1 ⟨trivial,pty⟩) read0 read0 (by decide +kernel)

lemma no_ya_yt (pya : D G r 1 2) (pyt : D G r 1 0) : False := by
  exact badRows hv ⟨three (r 0) (r 0) (r 0),hr,hG⟩
    (row1 (obs 1)) row0 (row1 (obs 1)) row0
    (read1 ⟨trivial,pyt⟩) read0 (read1 ⟨trivial,pya⟩) read0 (by decide +kernel)

end

/- Separation certificates. Each lemma assumes only the absence of
the particular paths needed to justify its cuts. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
section
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n} (hr : Function.Injective r)
include hr

lemma good0
    (hAB : ¬ H G r 2 3) (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1)
    (hBT : ¬ H G r 3 0) (hTY : ¬ H G r 0 1) (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2)
    (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2)
    (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inr ⟨?_,?_,?_,?_⟩
  · simpa using cutSep (G := G) hr 0 1 ∅ {2,3} {0,2} {1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hya⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,htb⟩)
      (by simp only [Apart,all4]; simp; exact ⟨⟨hTY,(fun h => hBT (flipH h))⟩,⟨hAY,hAB⟩⟩)
  · simpa using cutSep (G := G) hr 0 2 {0} ∅ {0,1,3} {2} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hat,hay,hab⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [Apart,all4]; simp; exact ⟨(fun h => hAT (flipH h)),(fun h => hAY (flipH h)),(fun h => hAB (flipH h))⟩)
  · simpa using cutSep (G := G) hr 2 1 {2} {0} {2} {0,1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAY,hAB⟩)
  · simpa using cutAnc (G := G) hr {2} {1,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,htb⟩,⟨hay,hab⟩⟩)

lemma good1
    (hAB : ¬ H G r 2 3) (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1)
    (hBT : ¬ H G r 3 0) (hTY : ¬ H G r 0 1) (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inr ⟨?_,?_,?_,?_⟩
  · simpa using cutSep (G := G) hr 0 1 ∅ {2,3} {0,2} {1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hya⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,htb⟩)
      (by simp only [Apart,all4]; simp; exact ⟨⟨hTY,(fun h => hBT (flipH h))⟩,⟨hAY,hAB⟩⟩)
  · simpa using cutSep (G := G) hr 0 2 {0} ∅ {0,3} {2} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hyb⟩,⟨hat,hab⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [Apart,all4]; simp; exact ⟨(fun h => hAT (flipH h)),(fun h => hAB (flipH h))⟩)
  · simpa using cutSep (G := G) hr 2 1 {2} {0} {2} {0,1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAY,hAB⟩)
  · simpa using cutAnc (G := G) hr {2} {1,2,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,htb⟩)

lemma good2
    (hAB : ¬ H G r 2 3) (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1)
    (hBT : ¬ H G r 3 0) (hTY : ¬ H G r 0 1) (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inr ⟨?_,?_,?_,?_⟩
  · simpa using cutSep (G := G) hr 0 1 ∅ {2,3} {0,2} {1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hya⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,htb⟩)
      (by simp only [Apart,all4]; simp; exact ⟨⟨hTY,(fun h => hBT (flipH h))⟩,⟨hAY,hAB⟩⟩)
  · simpa using cutSep (G := G) hr 0 2 {0} ∅ {0} {2} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hat,hbt⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [Apart,all4]; simp; exact (fun h => hAT (flipH h)))
  · simpa using cutSep (G := G) hr 2 1 {2} {0} {2} {0,1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAY,hAB⟩)
  · simpa using cutAnc (G := G) hr {2} {1,2,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,htb⟩)

lemma good3
    (hAB : ¬ H G r 2 3) (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1)
    (hBY : ¬ H G r 3 1) (hTY : ¬ H G r 0 1) (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inr ⟨?_,?_,?_,?_⟩
  · simpa using cutSep (G := G) hr 0 1 ∅ {2,3} {0,2,3} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hya,hyb⟩)
      (by simp only [ClosedOn,all4]; simp; exact hty)
      (by simp only [Apart,all4]; simp; exact ⟨hTY,hAY,hBY⟩)
  · simpa using cutSep (G := G) hr 0 2 {0} ∅ {0,3} {2} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hyb⟩,⟨hat,hab⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [Apart,all4]; simp; exact ⟨(fun h => hAT (flipH h)),(fun h => hAB (flipH h))⟩)
  · simpa using cutSep (G := G) hr 2 1 {2} {0} {2} {0,1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAY,hAB⟩)
  · simpa using cutAnc (G := G) hr {2} {1,2} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hby⟩)

lemma good4
    (hAB : ¬ H G r 2 3) (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1)
    (hBY : ¬ H G r 3 1) (hTY : ¬ H G r 0 1) (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inr ⟨?_,?_,?_,?_⟩
  · simpa using cutSep (G := G) hr 0 1 ∅ {2,3} {0,2,3} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hya,hyb⟩)
      (by simp only [ClosedOn,all4]; simp; exact hty)
      (by simp only [Apart,all4]; simp; exact ⟨hTY,hAY,hBY⟩)
  · simpa using cutSep (G := G) hr 0 2 {0} ∅ {0,3} {2} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hyb⟩,⟨hat,hab⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [Apart,all4]; simp; exact ⟨(fun h => hAT (flipH h)),(fun h => hAB (flipH h))⟩)
  · simpa using cutSep (G := G) hr 2 1 {2} {0} {2} {0,1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAY,hAB⟩)
  · simpa using cutAnc (G := G) hr {2} {1,2,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,htb⟩)

lemma good5
    (hAB : ¬ H G r 2 3) (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1)
    (hBY : ¬ H G r 3 1) (hTY : ¬ H G r 0 1) (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inr ⟨?_,?_,?_,?_⟩
  · simpa using cutSep (G := G) hr 0 1 ∅ {2,3} {0,2,3} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hya,hyb⟩)
      (by simp only [ClosedOn,all4]; simp; exact hty)
      (by simp only [Apart,all4]; simp; exact ⟨hTY,hAY,hBY⟩)
  · simpa using cutSep (G := G) hr 0 2 {0} ∅ {0} {2} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hat,hbt⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [Apart,all4]; simp; exact (fun h => hAT (flipH h)))
  · simpa using cutSep (G := G) hr 2 1 {2} {0} {2} {0,1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAY,hAB⟩)
  · simpa using cutAnc (G := G) hr {2} {1,2,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,htb⟩)

lemma good6
    (hAB : ¬ H G r 2 3) (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1)
    (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inl ?_⟩
  · simpa using cutAnc (G := G) hr ∅ {1} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
  · simpa using cutSep (G := G) hr 2 0 ∅ ∅ {2} {0,1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hta,hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hat,hay,hab⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAY,hAB⟩)

lemma good7
    (hAB : ¬ H G r 2 3) (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1)
    (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0) (hay : ¬ D G r 2 1)
    (hba : ¬ D G r 3 2) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inl ?_⟩
  · simpa using cutAnc (G := G) hr ∅ {1,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,htb⟩,⟨hay,hab⟩⟩)
  · simpa using cutSep (G := G) hr 2 0 ∅ ∅ {2} {0,1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hta,hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hat,hay,hab⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAY,hAB⟩)

lemma good8
    (hAB : ¬ H G r 2 3) (hAT : ¬ H G r 2 0) (hBY : ¬ H G r 3 1)
    (hTY : ¬ H G r 0 1) (hab : ¬ D G r 2 3) (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2)
    (hty : ¬ D G r 0 1) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inl ?_⟩
  · simpa using cutAnc (G := G) hr ∅ {1,2} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,hta⟩,⟨hby,hba⟩⟩)
  · simpa using cutSep (G := G) hr 2 0 ∅ ∅ {1,2} {0,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,hta⟩,⟨hby,hba⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hyb⟩,⟨hat,hab⟩⟩)
      (by simp only [Apart,all4]; simp; exact ⟨⟨(fun h => hTY (flipH h)),(fun h => hBY (flipH h))⟩,⟨hAT,hAB⟩⟩)

lemma good9
    (hAB : ¬ H G r 2 3) (hAT : ¬ H G r 2 0) (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hby : ¬ D G r 3 1)
    (hta : ¬ D G r 0 2) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inl ?_⟩
  · simpa using cutAnc (G := G) hr ∅ {1,2} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,hta⟩,⟨hby,hba⟩⟩)
  · simpa using cutSep (G := G) hr 2 0 ∅ ∅ {2} {0,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hta,hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hyb⟩,⟨hat,hab⟩⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAB⟩)

lemma good10
    (hAB : ¬ H G r 2 3) (hAT : ¬ H G r 2 0) (hab : ¬ D G r 2 3)
    (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2) (hta : ¬ D G r 0 2)
    (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2)
    (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inl ?_⟩
  · simpa using cutAnc (G := G) hr ∅ {1,2,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hta,htb⟩)
  · simpa using cutSep (G := G) hr 2 0 ∅ ∅ {2} {0,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hta,hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hyb⟩,⟨hat,hab⟩⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAB⟩)

lemma good11
    (hAB : ¬ H G r 2 3) (hAY : ¬ H G r 2 1) (hBT : ¬ H G r 3 0)
    (hTY : ¬ H G r 0 1) (hab : ¬ D G r 2 3) (hay : ¬ D G r 2 1)
    (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inr ⟨?_,Or.inl ?_⟩⟩
  · simpa using cutAnc (G := G) hr ∅ {1,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,htb⟩,⟨hay,hab⟩⟩)
  · simpa using cutSep (G := G) hr 2 1 ∅ ∅ {0,2} {1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hya⟩,⟨hbt,hba⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,htb⟩,⟨hay,hab⟩⟩)
      (by simp only [Apart,all4]; simp; exact ⟨⟨hTY,(fun h => hBT (flipH h))⟩,⟨hAY,hAB⟩⟩)
  · simpa using cutSep (G := G) hr 0 3 ∅ {2} {0,2} {1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hya⟩,⟨hbt,hba⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,htb⟩)
      (by simp only [Apart,all4]; simp; exact ⟨⟨hTY,(fun h => hBT (flipH h))⟩,⟨hAY,hAB⟩⟩)

lemma good12
    (hAB : ¬ H G r 2 3) (hAY : ¬ H G r 2 1) (hBT : ¬ H G r 3 0)
    (hTY : ¬ H G r 0 1) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inr ⟨?_,Or.inl ?_⟩⟩
  · simpa using cutAnc (G := G) hr ∅ {1} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
  · simpa using cutSep (G := G) hr 2 1 ∅ ∅ {0,2} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hya⟩,⟨hbt,hba⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hTY,hAY⟩)
  · simpa using cutSep (G := G) hr 0 3 ∅ {2} {0,2} {1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hya⟩,⟨hbt,hba⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,htb⟩)
      (by simp only [Apart,all4]; simp; exact ⟨⟨hTY,(fun h => hBT (flipH h))⟩,⟨hAY,hAB⟩⟩)

lemma good13
    (hAB : ¬ H G r 2 3) (hAY : ¬ H G r 2 1) (hBT : ¬ H G r 3 0)
    (hab : ¬ D G r 2 3) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inr ⟨?_,Or.inl ?_⟩⟩
  · simpa using cutAnc (G := G) hr ∅ {1,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,htb⟩,⟨hay,hab⟩⟩)
  · simpa using cutSep (G := G) hr 2 1 ∅ ∅ {2} {1,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hta,hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,htb⟩,⟨hay,hab⟩⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hAY,hAB⟩)
  · simpa using cutSep (G := G) hr 0 3 ∅ {2} {0,2} {3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hya⟩,⟨hbt,hba⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨htb,hyb⟩)
      (by simp only [Apart,all4]; simp; exact ⟨(fun h => hBT (flipH h)),hAB⟩)

lemma good14
    (hAB : ¬ H G r 2 3) (hAY : ¬ H G r 2 1) (hBT : ¬ H G r 3 0)
    (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0)
    (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inr ⟨?_,Or.inl ?_⟩⟩
  · simpa using cutAnc (G := G) hr ∅ {1} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
  · simpa using cutSep (G := G) hr 2 1 ∅ ∅ {2} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hta,hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
      (by simp only [Apart,all4]; simp; exact hAY)
  · simpa using cutSep (G := G) hr 0 3 ∅ {2} {0,2} {3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hyt,hya⟩,⟨hbt,hba⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨htb,hyb⟩)
      (by simp only [Apart,all4]; simp; exact ⟨(fun h => hBT (flipH h)),hAB⟩)

lemma good15
    (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1) (hBT : ¬ H G r 3 0)
    (hBY : ¬ H G r 3 1) (hTY : ¬ H G r 0 1) (hat : ¬ D G r 2 0)
    (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inr ⟨?_,?_,?_,?_⟩
  · simpa using cutSep (G := G) hr 0 1 ∅ {2,3} {0,2,3} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hya,hyb⟩)
      (by simp only [ClosedOn,all4]; simp; exact hty)
      (by simp only [Apart,all4]; simp; exact ⟨hTY,hAY,hBY⟩)
  · simpa using cutSep (G := G) hr 0 2 {0} ∅ {0} {2,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hat,hbt⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hyb⟩)
      (by simp only [Apart,all4]; simp; exact ⟨(fun h => hAT (flipH h)),(fun h => hBT (flipH h))⟩)
  · simpa using cutSep (G := G) hr 2 1 {2} {0} {2,3} {0,1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hyb⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hbt,hby⟩)
      (by simp only [Apart,all4]; simp; exact ⟨⟨hAT,hAY⟩,⟨hBT,hBY⟩⟩)
  · simpa using cutAnc (G := G) hr {2} {1,2} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hby⟩)

lemma good17
    (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1) (hBT : ¬ H G r 3 0)
    (hTY : ¬ H G r 0 1) (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2)
    (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2)
    (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inr ⟨?_,Or.inl ?_⟩⟩
  · simpa using cutAnc (G := G) hr ∅ {1} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
  · simpa using cutSep (G := G) hr 2 1 ∅ ∅ {2} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hta,hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
      (by simp only [Apart,all4]; simp; exact hAY)
  · simpa using cutSep (G := G) hr 0 3 ∅ {2} {0} {1,2,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hbt⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hta,htb⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hTY,(fun h => hAT (flipH h)),(fun h => hBT (flipH h))⟩)

lemma good18
    (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1) (hBT : ¬ H G r 3 0)
    (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0)
    (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inr ⟨?_,Or.inl ?_⟩⟩
  · simpa using cutAnc (G := G) hr ∅ {1} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
  · simpa using cutSep (G := G) hr 2 1 ∅ ∅ {2} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hta,hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
      (by simp only [Apart,all4]; simp; exact hAY)
  · simpa using cutSep (G := G) hr 0 3 ∅ {2} {0} {2,3} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hbt⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hta,htb⟩,⟨hya,hyb⟩⟩)
      (by simp only [Apart,all4]; simp; exact ⟨(fun h => hAT (flipH h)),(fun h => hBT (flipH h))⟩)

lemma good19
    (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1) (hBY : ¬ H G r 3 1)
    (hTY : ¬ H G r 0 1) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inr ⟨?_,?_,?_,?_⟩
  · simpa using cutSep (G := G) hr 0 1 ∅ {2,3} {0,2,3} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hya,hyb⟩)
      (by simp only [ClosedOn,all4]; simp; exact hty)
      (by simp only [Apart,all4]; simp; exact ⟨hTY,hAY,hBY⟩)
  · simpa using cutSep (G := G) hr 0 2 {0} ∅ {0} {2} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hat,hbt⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [Apart,all4]; simp; exact (fun h => hAT (flipH h)))
  · simpa using cutSep (G := G) hr 2 1 {2} {0} {2} {0,1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hbt,hby⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAY⟩)
  · simpa using cutAnc (G := G) hr {2} {1,2} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hby⟩)

lemma good20
    (hAT : ¬ H G r 2 0) (hAY : ¬ H G r 2 1) (hat : ¬ D G r 2 0)
    (hay : ¬ D G r 2 1) (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0)
    (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inl ?_⟩
  · simpa using cutAnc (G := G) hr ∅ {1} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
  · simpa using cutSep (G := G) hr 2 0 ∅ ∅ {2} {0,1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hta,hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hat,hay⟩,⟨hbt,hby⟩⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hAY⟩)

lemma good21
    (hAT : ¬ H G r 2 0) (hBT : ¬ H G r 3 0) (hTY : ¬ H G r 0 1)
    (hat : ¬ D G r 2 0) (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2)
    (htb : ¬ D G r 0 3) (hty : ¬ D G r 0 1) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inl ?_⟩
  · simpa using cutAnc (G := G) hr ∅ {1,2,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hta,htb⟩)
  · simpa using cutSep (G := G) hr 2 0 ∅ ∅ {1,2,3} {0} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hta,htb⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hat,hbt⟩)
      (by simp only [Apart,all4]; simp; exact ⟨(fun h => hTY (flipH h)),hAT,hBT⟩)

lemma good22
    (hAT : ¬ H G r 2 0) (hBT : ¬ H G r 3 0) (hat : ¬ D G r 2 0)
    (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3)
    (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inl ?_⟩
  · simpa using cutAnc (G := G) hr ∅ {1,2,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hta,htb⟩)
  · simpa using cutSep (G := G) hr 2 0 ∅ ∅ {2,3} {0} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hta,htb⟩,⟨hya,hyb⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hat,hbt⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hAT,hBT⟩)

lemma good23
    (hAT : ¬ H G r 2 0) (hTY : ¬ H G r 0 1) (hat : ¬ D G r 2 0)
    (hba : ¬ D G r 3 2) (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1)
    (hta : ¬ D G r 0 2) (hty : ¬ D G r 0 1) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inl ?_⟩
  · simpa using cutAnc (G := G) hr ∅ {1,2} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,hta⟩,⟨hby,hba⟩⟩)
  · simpa using cutSep (G := G) hr 2 0 ∅ ∅ {1,2} {0} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,hta⟩,⟨hby,hba⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hat,hbt⟩)
      (by simp only [Apart,all4]; simp; exact ⟨(fun h => hTY (flipH h)),hAT⟩)

lemma good24
    (hAT : ¬ H G r 2 0) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inl ?_⟩
  · simpa using cutAnc (G := G) hr ∅ {1,2} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hty,hta⟩,⟨hby,hba⟩⟩)
  · simpa using cutSep (G := G) hr 2 0 ∅ ∅ {2} {0} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hta,hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hat,hbt⟩)
      (by simp only [Apart,all4]; simp; exact hAT)

lemma good25
    (hAT : ¬ H G r 2 0) (hat : ¬ D G r 2 0) (hba : ¬ D G r 3 2)
    (hbt : ¬ D G r 3 0) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inl ?_⟩
  · simpa using cutAnc (G := G) hr ∅ {1,2,3} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hta,htb⟩)
  · simpa using cutSep (G := G) hr 2 0 ∅ ∅ {2} {0} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hta,hya,hba⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hat,hbt⟩)
      (by simp only [Apart,all4]; simp; exact hAT)

lemma good26
    (hAY : ¬ H G r 2 1) (hBY : ¬ H G r 3 1) (hTY : ¬ H G r 0 1)
    (hay : ¬ D G r 2 1) (hby : ¬ D G r 3 1) (hty : ¬ D G r 0 1)
    (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) (hyt : ¬ D G r 1 0) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inr ⟨?_,Or.inr ?_⟩⟩
  · simpa using cutAnc (G := G) hr ∅ {1} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
  · simpa using cutSep (G := G) hr 2 1 ∅ ∅ {0,2,3} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hya,hyb⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hTY,hAY,hBY⟩)
  · simpa using cutSep (G := G) hr 3 1 ∅ {2} {0,2,3} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hyt,hya,hyb⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hby⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hTY,hAY,hBY⟩)

lemma good27
    (hAY : ¬ H G r 2 1) (hBY : ¬ H G r 3 1) (hay : ¬ D G r 2 1)
    (hby : ¬ D G r 3 1) (hta : ¬ D G r 0 2) (htb : ¬ D G r 0 3)
    (hty : ¬ D G r 0 1) (hya : ¬ D G r 1 2) (hyb : ¬ D G r 1 3) :
    C.Holds G r := by
  simp [C,Crit.Holds,Mut.graph]
  refine Or.inl ⟨?_,Or.inr ⟨?_,Or.inr ?_⟩⟩
  · simpa using cutAnc (G := G) hr ∅ {1} (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
  · simpa using cutSep (G := G) hr 2 1 ∅ ∅ {2,3} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hta,htb⟩,⟨hya,hyb⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hay,hby⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hAY,hBY⟩)
  · simpa using cutSep (G := G) hr 3 1 ∅ {2} {2,3} {1} (by decide) (by decide) (by decide) (by decide)
      (by simp only [ClosedOn,all4]; simp; exact ⟨⟨hta,htb⟩,⟨hya,hyb⟩⟩)
      (by simp only [ClosedOn,all4]; simp; exact ⟨hty,hby⟩)
      (by simp only [Apart,all4]; simp; exact ⟨hAY,hBY⟩)

end

/- Split on individual path facts until either an obstruction or a
separation certificate applies. A pair of opposite directed paths is
also excluded by the ranking of the DAG. -/

set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem necessary : Formula.Necessary F C := by
  intro n G hG r hr hv
  have cycle (pbt : D G r 3 0) (ptb : D G r 0 3) : False := by
    obtain ⟨rank,he⟩ := hG
    exact (Wire.lt pbt he).asymm (Wire.lt ptb he)
  classical
  exact dite (D G r 3 0)
    (fun pbt => dite (D G r 1 3)
      (fun pyb => dite (D G r 3 2)
        (fun pba => False.elim (no_ba_bt_yb hG hr hv pba pbt pyb))
        (fun hba => dite (H G r 2 0)
          (fun pAT => False.elim (no_AT_bt_yb hG hr hv pAT pbt pyb))
          (fun hAT => dite (D G r 2 0)
            (fun pat => False.elim (no_at_bt_yb hG hr hv pat pbt pyb))
            (fun hat => dite (D G r 1 2)
              (fun pya => False.elim (no_bt_ya_yb hG hr hv pbt pya pyb))
              (fun hya => dite (H G r 2 3)
                (fun pAB => False.elim (no_AB_bt_yb hG hr hv pAB pbt pyb))
                (fun hAB => dite (D G r 2 3)
                  (fun pab => False.elim (no_ab_bt_yb hG hr hv pab pbt pyb))
                  (fun hab => dite (D G r 0 2)
                    (fun pta => dite (D G r 0 3)
                      (fun ptb => False.elim (cycle pbt ptb))
                      (fun htb => dite (H G r 2 1)
                        (fun pAY => False.elim (no_AY_ta hG hr hv pAY pta))
                        (fun hAY => dite (H G r 3 0)
                          (fun pBT => False.elim (no_BT_ta_yb hG hr hv pBT pta pyb))
                          (fun hBT => dite (D G r 2 1)
                            (fun pay => False.elim (no_ay_bt_yb hG hr hv pay pbt pyb))
                            (fun hay => dite (H G r 0 1)
                              (fun pTY => False.elim (no_TY_ta hG hr hv pTY pta))
                              (fun hTY => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => dite (D G r 1 0)
                                  (fun pyt => False.elim (no_ta_yt hG hr hv pta pyt))
                                  (fun hyt => good0 hr hAB hAT hAY hBT hTY hab hat hay hba htb hty hya hyt))))))))
                    (fun hta => dite (H G r 2 1)
                      (fun pAY => False.elim (no_AY_bt_yb hG hr hv pAY pbt pyb))
                      (fun hAY => dite (D G r 2 1)
                        (fun pay => False.elim (no_ay_bt_yb hG hr hv pay pbt pyb))
                        (fun hay => dite (D G r 0 3)
                          (fun ptb => False.elim (cycle pbt ptb))
                          (fun htb => dite (D G r 0 1)
                            (fun pty => False.elim (no_ty hG hr hv pty))
                            (fun hty => good7 hr hAB hAT hAY hab hat hay hba hta htb hty hya))))))))))))
      (fun hyb => dite (D G r 3 1)
        (fun pby => dite (D G r 3 2)
          (fun pba => False.elim (no_ba_bt_by hG hr hv pba pbt pby))
          (fun hba => dite (H G r 2 0)
            (fun pAT => False.elim (no_AT_bt_by hG hr hv pAT pbt pby))
            (fun hAT => dite (D G r 2 0)
              (fun pat => False.elim (no_at_bt_by hG hr hv pat pbt pby))
              (fun hat => dite (D G r 1 2)
                (fun pya => False.elim (no_bt_by_ya hG hr hv pbt pby pya))
                (fun hya => dite (H G r 2 3)
                  (fun pAB => False.elim (no_AB_bt_by hG hr hv pAB pbt pby))
                  (fun hAB => dite (D G r 2 3)
                    (fun pab => False.elim (no_ab_bt_by hG hr hv pab pbt pby))
                    (fun hab => dite (D G r 0 3)
                      (fun ptb => False.elim (cycle pbt ptb))
                      (fun htb => dite (D G r 0 2)
                        (fun pta => dite (D G r 1 0)
                          (fun pyt => False.elim (no_ta_yt hG hr hv pta pyt))
                          (fun hyt => dite (H G r 2 1)
                            (fun pAY => False.elim (no_AY_ta hG hr hv pAY pta))
                            (fun hAY => dite (H G r 0 1)
                              (fun pTY => False.elim (no_TY_ta hG hr hv pTY pta))
                              (fun hTY => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => dite (H G r 3 0)
                                  (fun pBT => dite (H G r 3 1)
                                    (fun pBY => False.elim (no_BT_BY_ta hG hr hv pBT pBY pta))
                                    (fun hBY => good4 hr hAB hAT hAY hBY hTY hab hat hba htb hty hya hyb hyt))
                                  (fun hBT => good1 hr hAB hAT hAY hBT hTY hab hat hba htb hty hya hyb hyt))))))
                        (fun hta => dite (D G r 0 1)
                          (fun pty => False.elim (no_ty hG hr hv pty))
                          (fun hty => dite (D G r 1 0)
                            (fun pyt => dite (H G r 2 1)
                              (fun pAY => False.elim (no_AY_yt hG hr hv pAY pyt))
                              (fun hAY => dite (D G r 2 1)
                                (fun pay => False.elim (no_ay_yt hG hr hv pay pyt))
                                (fun hay => good7 hr hAB hAT hAY hab hat hay hba hta htb hty hya)))
                            (fun hyt => good10 hr hAB hAT hab hat hba hta htb hty hya hyb hyt)))))))))))
        (fun hby => dite (H G r 3 1)
          (fun pBY => dite (D G r 3 2)
            (fun pba => False.elim (no_BY_ba_bt hG hr hv pBY pba pbt))
            (fun hba => dite (H G r 2 0)
              (fun pAT => False.elim (no_AT_BY_bt hG hr hv pAT pBY pbt))
              (fun hAT => dite (D G r 2 0)
                (fun pat => False.elim (no_BY_at_bt hG hr hv pBY pat pbt))
                (fun hat => dite (D G r 1 2)
                  (fun pya => False.elim (no_BY_bt_ya hG hr hv pBY pbt pya))
                  (fun hya => dite (H G r 2 3)
                    (fun pAB => False.elim (no_AB_BY_bt hG hr hv pAB pBY pbt))
                    (fun hAB => dite (D G r 2 3)
                      (fun pab => False.elim (no_BY_ab_bt hG hr hv pBY pab pbt))
                      (fun hab => dite (D G r 0 2)
                        (fun pta => dite (D G r 0 3)
                          (fun ptb => False.elim (cycle pbt ptb))
                          (fun htb => dite (D G r 1 0)
                            (fun pyt => False.elim (no_ta_yt hG hr hv pta pyt))
                            (fun hyt => dite (H G r 2 1)
                              (fun pAY => False.elim (no_AY_ta hG hr hv pAY pta))
                              (fun hAY => dite (H G r 3 0)
                                (fun pBT => False.elim (no_BT_BY_ta hG hr hv pBT pBY pta))
                                (fun hBT => dite (H G r 0 1)
                                  (fun pTY => False.elim (no_TY_ta hG hr hv pTY pta))
                                  (fun hTY => dite (D G r 0 1)
                                    (fun pty => False.elim (no_ty hG hr hv pty))
                                    (fun hty => good1 hr hAB hAT hAY hBT hTY hab hat hba htb hty hya hyb hyt)))))))
                        (fun hta => dite (D G r 0 3)
                          (fun ptb => False.elim (cycle pbt ptb))
                          (fun htb => dite (D G r 0 1)
                            (fun pty => False.elim (no_ty hG hr hv pty))
                            (fun hty => dite (D G r 1 0)
                              (fun pyt => dite (H G r 2 1)
                                (fun pAY => False.elim (no_AY_yt hG hr hv pAY pyt))
                                (fun hAY => dite (D G r 2 1)
                                  (fun pay => False.elim (no_ay_yt hG hr hv pay pyt))
                                  (fun hay => good6 hr hAB hAT hAY hab hat hay hba hby hta hty hya)))
                              (fun hyt => good9 hr hAB hAT hab hat hba hby hta hty hya hyb hyt)))))))))))
          (fun hBY => dite (D G r 1 2)
            (fun pya => dite (D G r 3 2)
              (fun pba => False.elim (no_ba_bt_ya hG hr hv pba pbt pya))
              (fun hba => dite (D G r 1 0)
                (fun pyt => False.elim (no_ya_yt hG hr hv pya pyt))
                (fun hyt => dite (H G r 2 0)
                  (fun pAT => False.elim (no_AT_ya hG hr hv pAT pya))
                  (fun hAT => dite (D G r 2 0)
                    (fun pat => False.elim (no_at_ya hG hr hv pat pya))
                    (fun hat => dite (H G r 2 3)
                      (fun pAB => False.elim (no_AB_bt_ya hG hr hv pAB pbt pya))
                      (fun hAB => dite (D G r 2 3)
                        (fun pab => False.elim (no_ab_bt_ya hG hr hv pab pbt pya))
                        (fun hab => dite (D G r 0 2)
                          (fun pta => False.elim (no_ta_ya hG hr hv pta pya))
                          (fun hta => dite (H G r 0 1)
                            (fun pTY => False.elim (no_TY_ya hG hr hv pTY pya))
                            (fun hTY => dite (D G r 0 3)
                              (fun ptb => False.elim (cycle pbt ptb))
                              (fun htb => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => good8 hr hAB hAT hBY hTY hab hat hba hby hta hty hyb hyt)))))))))))
            (fun hya => dite (H G r 2 1)
              (fun pAY => dite (D G r 3 2)
                (fun pba => False.elim (no_AY_ba_bt hG hr hv pAY pba pbt))
                (fun hba => dite (D G r 1 0)
                  (fun pyt => False.elim (no_AY_yt hG hr hv pAY pyt))
                  (fun hyt => dite (H G r 2 0)
                    (fun pAT => False.elim (no_AT_AY hG hr hv pAT pAY))
                    (fun hAT => dite (D G r 2 0)
                      (fun pat => False.elim (no_AY_at hG hr hv pAY pat))
                      (fun hat => dite (H G r 2 3)
                        (fun pAB => False.elim (no_AB_AY_bt hG hr hv pAB pAY pbt))
                        (fun hAB => dite (D G r 2 3)
                          (fun pab => False.elim (no_AY_ab_bt hG hr hv pAY pab pbt))
                          (fun hab => dite (D G r 0 2)
                            (fun pta => False.elim (no_AY_ta hG hr hv pAY pta))
                            (fun hta => dite (D G r 0 3)
                              (fun ptb => False.elim (cycle pbt ptb))
                              (fun htb => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => good9 hr hAB hAT hab hat hba hby hta hty hya hyb hyt))))))))))
              (fun hAY => dite (D G r 2 1)
                (fun pay => dite (D G r 0 3)
                  (fun ptb => False.elim (cycle pbt ptb))
                  (fun htb => dite (D G r 3 2)
                    (fun pba => False.elim (no_ay_ba_bt hG hr hv pay pba pbt))
                    (fun hba => dite (D G r 1 0)
                      (fun pyt => False.elim (no_ay_yt hG hr hv pay pyt))
                      (fun hyt => dite (H G r 2 3)
                        (fun pAB => False.elim (no_AB_ay_bt hG hr hv pAB pay pbt))
                        (fun hAB => dite (H G r 2 0)
                          (fun pAT => False.elim (no_AT_ay hG hr hv pAT pay))
                          (fun hAT => dite (D G r 2 3)
                            (fun pab => False.elim (no_ab_ay_bt hG hr hv pab pay pbt))
                            (fun hab => dite (D G r 2 0)
                              (fun pat => False.elim (no_at_ay hG hr hv pat pay))
                              (fun hat => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => dite (H G r 0 1)
                                  (fun pTY => dite (D G r 0 2)
                                    (fun pta => False.elim (no_TY_ta hG hr hv pTY pta))
                                    (fun hta => good9 hr hAB hAT hab hat hba hby hta hty hya hyb hyt))
                                  (fun hTY => good3 hr hAB hAT hAY hBY hTY hab hat hba hby hty hya hyb hyt))))))))))
                (fun hay => dite (D G r 0 3)
                  (fun ptb => False.elim (cycle pbt ptb))
                  (fun htb => dite (D G r 0 1)
                    (fun pty => False.elim (no_ty hG hr hv pty))
                    (fun hty => dite (D G r 0 2)
                      (fun pta => dite (H G r 0 1)
                        (fun pTY => False.elim (no_TY_ta hG hr hv pTY pta))
                        (fun hTY => dite (D G r 1 0)
                          (fun pyt => False.elim (no_ta_yt hG hr hv pta pyt))
                          (fun hyt => good26 hr hAY hBY hTY hay hby hty hya hyb hyt)))
                      (fun hta => good27 hr hAY hBY hay hby hta htb hty hya hyb))))))))))
    (fun hbt => dite (H G r 2 0)
      (fun pAT => dite (D G r 1 0)
        (fun pyt => dite (D G r 3 1)
          (fun pby => False.elim (no_AT_by_yt hG hr hv pAT pby pyt))
          (fun hby => dite (D G r 1 3)
            (fun pyb => False.elim (no_AT_yb_yt hG hr hv pAT pyb pyt))
            (fun hyb => dite (H G r 3 1)
              (fun pBY => False.elim (no_AT_BY_yt hG hr hv pAT pBY pyt))
              (fun hBY => dite (D G r 1 2)
                (fun pya => False.elim (no_AT_ya hG hr hv pAT pya))
                (fun hya => dite (H G r 2 1)
                  (fun pAY => False.elim (no_AT_AY hG hr hv pAT pAY))
                  (fun hAY => dite (D G r 2 1)
                    (fun pay => False.elim (no_AT_ay hG hr hv pAT pay))
                    (fun hay => dite (D G r 0 3)
                      (fun ptb => False.elim (no_AT_tb_yt hG hr hv pAT ptb pyt))
                      (fun htb => dite (D G r 0 2)
                        (fun pta => False.elim (no_ta_yt hG hr hv pta pyt))
                        (fun hta => dite (D G r 0 1)
                          (fun pty => False.elim (no_ty hG hr hv pty))
                          (fun hty => good27 hr hAY hBY hay hby hta htb hty hya hyb))))))))))
        (fun hyt => dite (D G r 3 2)
          (fun pba => dite (D G r 1 3)
            (fun pyb => False.elim (no_AT_ba_yb hG hr hv pAT pba pyb))
            (fun hyb => dite (H G r 3 1)
              (fun pBY => False.elim (no_AT_BY_ba hG hr hv pAT pBY pba))
              (fun hBY => dite (D G r 3 1)
                (fun pby => False.elim (no_AT_ba_by hG hr hv pAT pba pby))
                (fun hby => dite (D G r 1 2)
                  (fun pya => False.elim (no_AT_ya hG hr hv pAT pya))
                  (fun hya => dite (H G r 2 1)
                    (fun pAY => False.elim (no_AT_AY hG hr hv pAT pAY))
                    (fun hAY => dite (D G r 2 1)
                      (fun pay => False.elim (no_AT_ay hG hr hv pAT pay))
                      (fun hay => dite (H G r 0 1)
                        (fun pTY => dite (D G r 0 3)
                          (fun ptb => False.elim (no_AT_TY_tb hG hr hv pAT pTY ptb))
                          (fun htb => dite (D G r 0 2)
                            (fun pta => False.elim (no_TY_ta hG hr hv pTY pta))
                            (fun hta => dite (D G r 0 1)
                              (fun pty => False.elim (no_ty hG hr hv pty))
                              (fun hty => good27 hr hAY hBY hay hby hta htb hty hya hyb))))
                        (fun hTY => dite (D G r 0 1)
                          (fun pty => False.elim (no_ty hG hr hv pty))
                          (fun hty => good26 hr hAY hBY hTY hay hby hty hya hyb hyt)))))))))
          (fun hba => dite (D G r 1 2)
            (fun pya => False.elim (no_AT_ya hG hr hv pAT pya))
            (fun hya => dite (D G r 1 3)
              (fun pyb => dite (D G r 0 3)
                (fun ptb => False.elim (no_AT_tb_yb hG hr hv pAT ptb pyb))
                (fun htb => dite (H G r 3 0)
                  (fun pBT => False.elim (no_AT_BT_yb hG hr hv pAT pBT pyb))
                  (fun hBT => dite (H G r 2 3)
                    (fun pAB => False.elim (no_AB_AT_yb hG hr hv pAB pAT pyb))
                    (fun hAB => dite (H G r 2 1)
                      (fun pAY => False.elim (no_AT_AY hG hr hv pAT pAY))
                      (fun hAY => dite (H G r 0 1)
                        (fun pTY => False.elim (no_AT_TY_yb hG hr hv pAT pTY pyb))
                        (fun hTY => dite (D G r 2 1)
                          (fun pay => False.elim (no_AT_ay hG hr hv pAT pay))
                          (fun hay => dite (D G r 0 1)
                            (fun pty => False.elim (no_ty hG hr hv pty))
                            (fun hty => dite (D G r 2 3)
                              (fun pab => dite (D G r 3 1)
                                (fun pby => False.elim (no_AT_ab_by hG hr hv pAT pab pby))
                                (fun hby => good12 hr hAB hAY hBT hTY hay hba hbt hby htb hty hya hyt))
                              (fun hab => good11 hr hAB hAY hBT hTY hab hay hba hbt htb hty hya hyt)))))))))
              (fun hyb => dite (D G r 3 1)
                (fun pby => dite (H G r 2 3)
                  (fun pAB => False.elim (no_AB_AT_by hG hr hv pAB pAT pby))
                  (fun hAB => dite (D G r 0 3)
                    (fun ptb => False.elim (no_by_tb hG hr hv pby ptb))
                    (fun htb => dite (H G r 3 0)
                      (fun pBT => False.elim (no_AT_BT_by hG hr hv pAT pBT pby))
                      (fun hBT => dite (H G r 2 1)
                        (fun pAY => False.elim (no_AT_AY hG hr hv pAT pAY))
                        (fun hAY => dite (D G r 2 3)
                          (fun pab => False.elim (no_AT_ab_by hG hr hv pAT pab pby))
                          (fun hab => dite (D G r 2 1)
                            (fun pay => False.elim (no_AT_ay hG hr hv pAT pay))
                            (fun hay => dite (D G r 0 1)
                              (fun pty => False.elim (no_ty hG hr hv pty))
                              (fun hty => dite (H G r 0 1)
                                (fun pTY => dite (D G r 0 2)
                                  (fun pta => False.elim (no_TY_ta hG hr hv pTY pta))
                                  (fun hta => good13 hr hAB hAY hBT hab hay hba hbt hta htb hty hya hyb hyt))
                                (fun hTY => good11 hr hAB hAY hBT hTY hab hay hba hbt htb hty hya hyt)))))))))
                (fun hby => dite (H G r 2 1)
                  (fun pAY => False.elim (no_AT_AY hG hr hv pAT pAY))
                  (fun hAY => dite (H G r 3 1)
                    (fun pBY => dite (D G r 0 3)
                      (fun ptb => False.elim (no_AT_BY_tb hG hr hv pAT pBY ptb))
                      (fun htb => dite (H G r 3 0)
                        (fun pBT => False.elim (no_AT_BT_BY hG hr hv pAT pBT pBY))
                        (fun hBT => dite (H G r 2 3)
                          (fun pAB => False.elim (no_AB_AT_BY hG hr hv pAB pAT pBY))
                          (fun hAB => dite (D G r 2 1)
                            (fun pay => False.elim (no_AT_ay hG hr hv pAT pay))
                            (fun hay => dite (D G r 0 1)
                              (fun pty => False.elim (no_ty hG hr hv pty))
                              (fun hty => dite (H G r 0 1)
                                (fun pTY => dite (D G r 0 2)
                                  (fun pta => False.elim (no_TY_ta hG hr hv pTY pta))
                                  (fun hta => good14 hr hAB hAY hBT hay hba hbt hby hta htb hty hya hyb hyt))
                                (fun hTY => good12 hr hAB hAY hBT hTY hay hba hbt hby htb hty hya hyt)))))))
                    (fun hBY => dite (D G r 2 1)
                      (fun pay => False.elim (no_AT_ay hG hr hv pAT pay))
                      (fun hay => dite (D G r 0 1)
                        (fun pty => False.elim (no_ty hG hr hv pty))
                        (fun hty => dite (H G r 0 1)
                          (fun pTY => dite (D G r 0 3)
                            (fun ptb => False.elim (no_AT_TY_tb hG hr hv pAT pTY ptb))
                            (fun htb => dite (D G r 0 2)
                              (fun pta => False.elim (no_TY_ta hG hr hv pTY pta))
                              (fun hta => good27 hr hAY hBY hay hby hta htb hty hya hyb)))
                          (fun hTY => good26 hr hAY hBY hTY hay hby hty hya hyb hyt)))))))))))
      (fun hAT => dite (D G r 2 0)
        (fun pat => dite (D G r 1 0)
          (fun pyt => dite (D G r 3 1)
            (fun pby => False.elim (no_at_by_yt hG hr hv pat pby pyt))
            (fun hby => dite (D G r 1 3)
              (fun pyb => False.elim (no_at_yb_yt hG hr hv pat pyb pyt))
              (fun hyb => dite (H G r 3 1)
                (fun pBY => False.elim (no_BY_at_yt hG hr hv pBY pat pyt))
                (fun hBY => dite (D G r 1 2)
                  (fun pya => False.elim (no_at_ya hG hr hv pat pya))
                  (fun hya => dite (H G r 2 1)
                    (fun pAY => False.elim (no_AY_at hG hr hv pAY pat))
                    (fun hAY => dite (D G r 2 1)
                      (fun pay => False.elim (no_at_ay hG hr hv pat pay))
                      (fun hay => dite (D G r 0 3)
                        (fun ptb => False.elim (no_at_tb_yt hG hr hv pat ptb pyt))
                        (fun htb => dite (D G r 0 2)
                          (fun pta => False.elim (no_ta_yt hG hr hv pta pyt))
                          (fun hta => dite (D G r 0 1)
                            (fun pty => False.elim (no_ty hG hr hv pty))
                            (fun hty => good27 hr hAY hBY hay hby hta htb hty hya hyb))))))))))
          (fun hyt => dite (D G r 3 2)
            (fun pba => dite (D G r 1 3)
              (fun pyb => False.elim (no_at_ba_yb hG hr hv pat pba pyb))
              (fun hyb => dite (D G r 3 1)
                (fun pby => False.elim (no_at_ba_by hG hr hv pat pba pby))
                (fun hby => dite (H G r 3 1)
                  (fun pBY => False.elim (no_BY_at_ba hG hr hv pBY pat pba))
                  (fun hBY => dite (D G r 1 2)
                    (fun pya => False.elim (no_at_ya hG hr hv pat pya))
                    (fun hya => dite (H G r 2 1)
                      (fun pAY => False.elim (no_AY_at hG hr hv pAY pat))
                      (fun hAY => dite (D G r 2 1)
                        (fun pay => False.elim (no_at_ay hG hr hv pat pay))
                        (fun hay => dite (H G r 0 1)
                          (fun pTY => dite (D G r 0 3)
                            (fun ptb => False.elim (no_TY_at_tb hG hr hv pTY pat ptb))
                            (fun htb => dite (D G r 0 2)
                              (fun pta => False.elim (no_TY_ta hG hr hv pTY pta))
                              (fun hta => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => good27 hr hAY hBY hay hby hta htb hty hya hyb))))
                          (fun hTY => dite (D G r 0 1)
                            (fun pty => False.elim (no_ty hG hr hv pty))
                            (fun hty => good26 hr hAY hBY hTY hay hby hty hya hyb hyt)))))))))
            (fun hba => dite (D G r 0 2)
              (fun pta => dite (D G r 1 2)
                (fun pya => False.elim (no_at_ya hG hr hv pat pya))
                (fun hya => dite (D G r 0 3)
                  (fun ptb => dite (D G r 1 3)
                    (fun pyb => False.elim (no_at_tb_yb hG hr hv pat ptb pyb))
                    (fun hyb => dite (H G r 3 1)
                      (fun pBY => False.elim (no_BY_at_tb hG hr hv pBY pat ptb))
                      (fun hBY => dite (D G r 3 1)
                        (fun pby => False.elim (no_by_tb hG hr hv pby ptb))
                        (fun hby => dite (H G r 2 1)
                          (fun pAY => False.elim (no_AY_at hG hr hv pAY pat))
                          (fun hAY => dite (H G r 0 1)
                            (fun pTY => False.elim (no_TY_ta hG hr hv pTY pta))
                            (fun hTY => dite (D G r 2 1)
                              (fun pay => False.elim (no_at_ay hG hr hv pat pay))
                              (fun hay => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => good26 hr hAY hBY hTY hay hby hty hya hyb hyt))))))))
                  (fun htb => dite (H G r 2 1)
                    (fun pAY => False.elim (no_AY_at hG hr hv pAY pat))
                    (fun hAY => dite (H G r 3 0)
                      (fun pBT => dite (D G r 1 3)
                        (fun pyb => False.elim (no_BT_at_yb hG hr hv pBT pat pyb))
                        (fun hyb => dite (H G r 3 1)
                          (fun pBY => False.elim (no_BT_BY_at hG hr hv pBT pBY pat))
                          (fun hBY => dite (D G r 3 1)
                            (fun pby => False.elim (no_BT_at_by hG hr hv pBT pat pby))
                            (fun hby => dite (H G r 0 1)
                              (fun pTY => False.elim (no_TY_ta hG hr hv pTY pta))
                              (fun hTY => dite (D G r 2 1)
                                (fun pay => False.elim (no_at_ay hG hr hv pat pay))
                                (fun hay => dite (D G r 0 1)
                                  (fun pty => False.elim (no_ty hG hr hv pty))
                                  (fun hty => good26 hr hAY hBY hTY hay hby hty hya hyb hyt)))))))
                      (fun hBT => dite (H G r 2 3)
                        (fun pAB => dite (D G r 3 1)
                          (fun pby => False.elim (no_AB_at_by hG hr hv pAB pat pby))
                          (fun hby => dite (H G r 0 1)
                            (fun pTY => False.elim (no_TY_ta hG hr hv pTY pta))
                            (fun hTY => dite (H G r 3 1)
                              (fun pBY => False.elim (no_AB_BY_ta hG hr hv pAB pBY pta))
                              (fun hBY => dite (D G r 2 1)
                                (fun pay => False.elim (no_at_ay hG hr hv pat pay))
                                (fun hay => dite (D G r 0 1)
                                  (fun pty => False.elim (no_ty hG hr hv pty))
                                  (fun hty => dite (D G r 1 3)
                                    (fun pyb => False.elim (no_AB_ta_yb hG hr hv pAB pta pyb))
                                    (fun hyb => good26 hr hAY hBY hTY hay hby hty hya hyb hyt)))))))
                        (fun hAB => dite (H G r 0 1)
                          (fun pTY => False.elim (no_TY_ta hG hr hv pTY pta))
                          (fun hTY => dite (D G r 2 1)
                            (fun pay => False.elim (no_at_ay hG hr hv pat pay))
                            (fun hay => dite (D G r 0 1)
                              (fun pty => False.elim (no_ty hG hr hv pty))
                              (fun hty => dite (D G r 2 3)
                                (fun pab => dite (D G r 3 1)
                                  (fun pby => False.elim (no_ab_at_by hG hr hv pab pat pby))
                                  (fun hby => good12 hr hAB hAY hBT hTY hay hba hbt hby htb hty hya hyt))
                                (fun hab => good11 hr hAB hAY hBT hTY hab hay hba hbt htb hty hya hyt))))))))))
              (fun hta => dite (D G r 3 1)
                (fun pby => dite (H G r 3 0)
                  (fun pBT => False.elim (no_BT_at_by hG hr hv pBT pat pby))
                  (fun hBT => dite (D G r 0 3)
                    (fun ptb => False.elim (no_by_tb hG hr hv pby ptb))
                    (fun htb => dite (D G r 1 2)
                      (fun pya => False.elim (no_at_ya hG hr hv pat pya))
                      (fun hya => dite (H G r 2 3)
                        (fun pAB => False.elim (no_AB_at_by hG hr hv pAB pat pby))
                        (fun hAB => dite (H G r 2 1)
                          (fun pAY => False.elim (no_AY_at hG hr hv pAY pat))
                          (fun hAY => dite (D G r 2 3)
                            (fun pab => False.elim (no_ab_at_by hG hr hv pab pat pby))
                            (fun hab => dite (D G r 2 1)
                              (fun pay => False.elim (no_at_ay hG hr hv pat pay))
                              (fun hay => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => dite (H G r 0 1)
                                  (fun pTY => dite (D G r 1 3)
                                    (fun pyb => False.elim (no_TY_at_yb hG hr hv pTY pat pyb))
                                    (fun hyb => good13 hr hAB hAY hBT hab hay hba hbt hta htb hty hya hyb hyt))
                                  (fun hTY => good11 hr hAB hAY hBT hTY hab hay hba hbt htb hty hya hyt))))))))))
                (fun hby => dite (D G r 1 2)
                  (fun pya => False.elim (no_at_ya hG hr hv pat pya))
                  (fun hya => dite (H G r 2 1)
                    (fun pAY => False.elim (no_AY_at hG hr hv pAY pat))
                    (fun hAY => dite (D G r 2 1)
                      (fun pay => False.elim (no_at_ay hG hr hv pat pay))
                      (fun hay => dite (D G r 0 3)
                        (fun ptb => dite (D G r 1 3)
                          (fun pyb => False.elim (no_at_tb_yb hG hr hv pat ptb pyb))
                          (fun hyb => dite (H G r 3 1)
                            (fun pBY => False.elim (no_BY_at_tb hG hr hv pBY pat ptb))
                            (fun hBY => dite (H G r 0 1)
                              (fun pTY => False.elim (no_TY_at_tb hG hr hv pTY pat ptb))
                              (fun hTY => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => good26 hr hAY hBY hTY hay hby hty hya hyb hyt)))))
                        (fun htb => dite (D G r 0 1)
                          (fun pty => False.elim (no_ty hG hr hv pty))
                          (fun hty => dite (H G r 3 0)
                            (fun pBT => dite (D G r 1 3)
                              (fun pyb => False.elim (no_BT_at_yb hG hr hv pBT pat pyb))
                              (fun hyb => dite (H G r 3 1)
                                (fun pBY => False.elim (no_BT_BY_at hG hr hv pBT pBY pat))
                                (fun hBY => good27 hr hAY hBY hay hby hta htb hty hya hyb)))
                            (fun hBT => dite (H G r 0 1)
                              (fun pTY => dite (D G r 1 3)
                                (fun pyb => False.elim (no_TY_at_yb hG hr hv pTY pat pyb))
                                (fun hyb => good18 hr hAT hAY hBT hay hba hbt hby hta htb hty hya hyb hyt))
                              (fun hTY => good17 hr hAT hAY hBT hTY hay hba hbt hby hta htb hty hya hyt))))))))))))
        (fun hat => dite (D G r 0 2)
          (fun pta => dite (D G r 3 2)
            (fun pba => dite (D G r 1 0)
              (fun pyt => False.elim (no_ta_yt hG hr hv pta pyt))
              (fun hyt => dite (D G r 1 3)
                (fun pyb => False.elim (no_ba_ta_yb hG hr hv pba pta pyb))
                (fun hyb => dite (H G r 3 1)
                  (fun pBY => False.elim (no_BY_ba_ta hG hr hv pBY pba pta))
                  (fun hBY => dite (D G r 3 1)
                    (fun pby => False.elim (no_ba_by_ta hG hr hv pba pby pta))
                    (fun hby => dite (D G r 1 2)
                      (fun pya => False.elim (no_ta_ya hG hr hv pta pya))
                      (fun hya => dite (H G r 2 1)
                        (fun pAY => False.elim (no_AY_ta hG hr hv pAY pta))
                        (fun hAY => dite (H G r 0 1)
                          (fun pTY => False.elim (no_TY_ta hG hr hv pTY pta))
                          (fun hTY => dite (D G r 0 1)
                            (fun pty => False.elim (no_ty hG hr hv pty))
                            (fun hty => dite (H G r 3 0)
                              (fun pBT => dite (D G r 2 1)
                                (fun pay => False.elim (no_BT_ay_ba hG hr hv pBT pay pba))
                                (fun hay => good26 hr hAY hBY hTY hay hby hty hya hyb hyt))
                              (fun hBT => good15 hr hAT hAY hBT hBY hTY hat hbt hby hty hya hyb hyt))))))))))
            (fun hba => dite (D G r 1 0)
              (fun pyt => False.elim (no_ta_yt hG hr hv pta pyt))
              (fun hyt => dite (D G r 1 2)
                (fun pya => False.elim (no_ta_ya hG hr hv pta pya))
                (fun hya => dite (H G r 2 3)
                  (fun pAB => dite (H G r 3 1)
                    (fun pBY => False.elim (no_AB_BY_ta hG hr hv pAB pBY pta))
                    (fun hBY => dite (D G r 1 3)
                      (fun pyb => False.elim (no_AB_ta_yb hG hr hv pAB pta pyb))
                      (fun hyb => dite (D G r 3 1)
                        (fun pby => False.elim (no_AB_by_ta hG hr hv pAB pby pta))
                        (fun hby => dite (H G r 2 1)
                          (fun pAY => False.elim (no_AY_ta hG hr hv pAY pta))
                          (fun hAY => dite (H G r 0 1)
                            (fun pTY => False.elim (no_TY_ta hG hr hv pTY pta))
                            (fun hTY => dite (D G r 0 1)
                              (fun pty => False.elim (no_ty hG hr hv pty))
                              (fun hty => good19 hr hAT hAY hBY hTY hat hba hbt hby hty hya hyb hyt)))))))
                  (fun hAB => dite (H G r 2 1)
                    (fun pAY => False.elim (no_AY_ta hG hr hv pAY pta))
                    (fun hAY => dite (H G r 0 1)
                      (fun pTY => False.elim (no_TY_ta hG hr hv pTY pta))
                      (fun hTY => dite (D G r 0 3)
                        (fun ptb => dite (H G r 3 1)
                          (fun pBY => False.elim (no_BY_ta_tb hG hr hv pBY pta ptb))
                          (fun hBY => dite (D G r 1 3)
                            (fun pyb => False.elim (no_ta_tb_yb hG hr hv pta ptb pyb))
                            (fun hyb => dite (D G r 3 1)
                              (fun pby => False.elim (no_by_tb hG hr hv pby ptb))
                              (fun hby => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => good19 hr hAT hAY hBY hTY hat hba hbt hby hty hya hyb hyt)))))
                        (fun htb => dite (D G r 0 1)
                          (fun pty => False.elim (no_ty hG hr hv pty))
                          (fun hty => dite (H G r 3 0)
                            (fun pBT => dite (H G r 3 1)
                              (fun pBY => False.elim (no_BT_BY_ta hG hr hv pBT pBY pta))
                              (fun hBY => dite (D G r 1 3)
                                (fun pyb => False.elim (no_BT_ta_yb hG hr hv pBT pta pyb))
                                (fun hyb => good5 hr hAB hAT hAY hBY hTY hat hba hbt htb hty hya hyb hyt)))
                            (fun hBT => good2 hr hAB hAT hAY hBT hTY hat hba hbt htb hty hya hyt))))))))))
          (fun hta => dite (D G r 3 2)
            (fun pba => dite (D G r 1 0)
              (fun pyt => dite (D G r 0 3)
                (fun ptb => False.elim (no_ba_tb_yt hG hr hv pba ptb pyt))
                (fun htb => dite (H G r 3 0)
                  (fun pBT => dite (D G r 3 1)
                    (fun pby => False.elim (no_BT_ba_by hG hr hv pBT pba pby))
                    (fun hby => dite (D G r 1 2)
                      (fun pya => False.elim (no_ya_yt hG hr hv pya pyt))
                      (fun hya => dite (D G r 1 3)
                        (fun pyb => False.elim (no_BT_ba_yb hG hr hv pBT pba pyb))
                        (fun hyb => dite (H G r 2 1)
                          (fun pAY => False.elim (no_AY_yt hG hr hv pAY pyt))
                          (fun hAY => dite (H G r 3 1)
                            (fun pBY => False.elim (no_BT_BY_ba hG hr hv pBT pBY pba))
                            (fun hBY => dite (D G r 2 1)
                              (fun pay => False.elim (no_ay_yt hG hr hv pay pyt))
                              (fun hay => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => good27 hr hAY hBY hay hby hta htb hty hya hyb))))))))
                  (fun hBT => dite (D G r 3 1)
                    (fun pby => False.elim (no_ba_by_yt hG hr hv pba pby pyt))
                    (fun hby => dite (D G r 1 2)
                      (fun pya => False.elim (no_ya_yt hG hr hv pya pyt))
                      (fun hya => dite (D G r 1 3)
                        (fun pyb => False.elim (no_ba_yb_yt hG hr hv pba pyb pyt))
                        (fun hyb => dite (H G r 2 1)
                          (fun pAY => False.elim (no_AY_yt hG hr hv pAY pyt))
                          (fun hAY => dite (H G r 3 1)
                            (fun pBY => False.elim (no_BY_ba_yt hG hr hv pBY pba pyt))
                            (fun hBY => dite (D G r 2 1)
                              (fun pay => False.elim (no_ay_yt hG hr hv pay pyt))
                              (fun hay => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => good27 hr hAY hBY hay hby hta htb hty hya hyb))))))))))
              (fun hyt => dite (H G r 3 0)
                (fun pBT => dite (D G r 0 3)
                  (fun ptb => dite (D G r 1 2)
                    (fun pya => False.elim (no_BT_ba_ya hG hr hv pBT pba pya))
                    (fun hya => dite (D G r 1 3)
                      (fun pyb => False.elim (no_BT_ba_yb hG hr hv pBT pba pyb))
                      (fun hyb => dite (H G r 2 1)
                        (fun pAY => False.elim (no_AY_BT_ba hG hr hv pAY pBT pba))
                        (fun hAY => dite (H G r 3 1)
                          (fun pBY => False.elim (no_BT_BY_ba hG hr hv pBT pBY pba))
                          (fun hBY => dite (D G r 3 1)
                            (fun pby => False.elim (no_by_tb hG hr hv pby ptb))
                            (fun hby => dite (H G r 0 1)
                              (fun pTY => False.elim (no_TY_ba_tb hG hr hv pTY pba ptb))
                              (fun hTY => dite (D G r 2 1)
                                (fun pay => False.elim (no_BT_ay_ba hG hr hv pBT pay pba))
                                (fun hay => dite (D G r 0 1)
                                  (fun pty => False.elim (no_ty hG hr hv pty))
                                  (fun hty => good26 hr hAY hBY hTY hay hby hty hya hyb hyt)))))))))
                  (fun htb => dite (D G r 1 2)
                    (fun pya => False.elim (no_BT_ba_ya hG hr hv pBT pba pya))
                    (fun hya => dite (D G r 1 3)
                      (fun pyb => False.elim (no_BT_ba_yb hG hr hv pBT pba pyb))
                      (fun hyb => dite (H G r 2 1)
                        (fun pAY => False.elim (no_AY_BT_ba hG hr hv pAY pBT pba))
                        (fun hAY => dite (H G r 3 1)
                          (fun pBY => False.elim (no_BT_BY_ba hG hr hv pBT pBY pba))
                          (fun hBY => dite (D G r 2 1)
                            (fun pay => False.elim (no_BT_ay_ba hG hr hv pBT pay pba))
                            (fun hay => dite (D G r 3 1)
                              (fun pby => False.elim (no_BT_ba_by hG hr hv pBT pba pby))
                              (fun hby => dite (D G r 0 1)
                                (fun pty => False.elim (no_ty hG hr hv pty))
                                (fun hty => good27 hr hAY hBY hay hby hta htb hty hya hyb)))))))))
                (fun hBT => dite (D G r 0 3)
                  (fun ptb => dite (H G r 0 1)
                    (fun pTY => False.elim (no_TY_ba_tb hG hr hv pTY pba ptb))
                    (fun hTY => dite (H G r 2 1)
                      (fun pAY => False.elim (no_AY_ba_tb hG hr hv pAY pba ptb))
                      (fun hAY => dite (H G r 3 1)
                        (fun pBY => False.elim (no_BY_ba_tb hG hr hv pBY pba ptb))
                        (fun hBY => dite (D G r 3 1)
                          (fun pby => False.elim (no_by_tb hG hr hv pby ptb))
                          (fun hby => dite (D G r 0 1)
                            (fun pty => False.elim (no_ty hG hr hv pty))
                            (fun hty => dite (D G r 1 2)
                              (fun pya => False.elim (no_ba_tb_ya hG hr hv pba ptb pya))
                              (fun hya => dite (D G r 1 3)
                                (fun pyb => False.elim (no_ba_tb_yb hG hr hv pba ptb pyb))
                                (fun hyb => good15 hr hAT hAY hBT hBY hTY hat hbt hby hty hya hyb hyt))))))))
                  (fun htb => dite (D G r 0 1)
                    (fun pty => False.elim (no_ty hG hr hv pty))
                    (fun hty => dite (H G r 0 1)
                      (fun pTY => dite (D G r 1 2)
                        (fun pya => False.elim (no_TY_ya hG hr hv pTY pya))
                        (fun hya => dite (D G r 1 3)
                          (fun pyb => False.elim (no_TY_ba_yb hG hr hv pTY pba pyb))
                          (fun hyb => good22 hr hAT hBT hat hbt hta htb hty hya hyb hyt)))
                      (fun hTY => good21 hr hAT hBT hTY hat hbt hta htb hty hyt))))))
            (fun hba => dite (D G r 1 0)
              (fun pyt => dite (D G r 1 2)
                (fun pya => False.elim (no_ya_yt hG hr hv pya pyt))
                (fun hya => dite (H G r 2 1)
                  (fun pAY => False.elim (no_AY_yt hG hr hv pAY pyt))
                  (fun hAY => dite (D G r 2 1)
                    (fun pay => False.elim (no_ay_yt hG hr hv pay pyt))
                    (fun hay => dite (D G r 3 1)
                      (fun pby => dite (H G r 2 3)
                        (fun pAB => False.elim (no_AB_by_yt hG hr hv pAB pby pyt))
                        (fun hAB => dite (D G r 2 3)
                          (fun pab => False.elim (no_ab_by_yt hG hr hv pab pby pyt))
                          (fun hab => dite (D G r 0 3)
                            (fun ptb => False.elim (no_by_tb hG hr hv pby ptb))
                            (fun htb => dite (D G r 0 1)
                              (fun pty => False.elim (no_ty hG hr hv pty))
                              (fun hty => good7 hr hAB hAT hAY hab hat hay hba hta htb hty hya)))))
                      (fun hby => dite (D G r 0 1)
                        (fun pty => False.elim (no_ty hG hr hv pty))
                        (fun hty => good20 hr hAT hAY hat hay hba hbt hby hta hty hya))))))
              (fun hyt => dite (D G r 0 1)
                (fun pty => False.elim (no_ty hG hr hv pty))
                (fun hty => dite (D G r 3 1)
                  (fun pby => dite (D G r 0 3)
                    (fun ptb => False.elim (no_by_tb hG hr hv pby ptb))
                    (fun htb => dite (D G r 1 2)
                      (fun pya => dite (H G r 3 0)
                        (fun pBT => False.elim (no_BT_by_ya hG hr hv pBT pby pya))
                        (fun hBT => dite (H G r 0 1)
                          (fun pTY => False.elim (no_TY_ya hG hr hv pTY pya))
                          (fun hTY => good21 hr hAT hBT hTY hat hbt hta htb hty hyt)))
                      (fun hya => good25 hr hAT hat hba hbt hta htb hty hya hyt)))
                  (fun hby => dite (H G r 0 1)
                    (fun pTY => dite (D G r 1 2)
                      (fun pya => False.elim (no_TY_ya hG hr hv pTY pya))
                      (fun hya => good24 hr hAT hat hba hbt hby hta hty hya hyt))
                    (fun hTY => good23 hr hAT hTY hat hba hbt hby hta hty hyt)))))))))

end IdTheory.Discovered.Shape48

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape48.F IdTheory.Discovered.Shape48.C :=
  IdTheory.Discovered.Shape48.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape48.F IdTheory.Discovered.Shape48.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape48.necessary

#print axioms IdTheory.Discovered.Shape48.necessary
