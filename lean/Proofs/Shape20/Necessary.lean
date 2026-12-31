import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape20

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b, t) P(b) (sum_{t} P(t) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {0, 3}) (.mul (.prob 3 ∅) (.sum {0} (.mul (.prob 0 ∅) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (({T} ⊥ {A} | {B} in G) ∨ ({Y} ⊥ {A} | {B, T} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {T} | {B} in G) ∨ ({Y} ⊥ {B} | {T} in G))) ∨ (({Y} ⊥ {T} | {A, B} in G) ∧ ¬(T ∈ An(B) in G) ∧ ({T} ⊥ {Y} | {B} in G[under T])) ∨ (¬(A ∈ An(B) in G) ∧ ({T} ⊥ {B} | {} in G) ∧ ({A} ⊥ {T} | {B} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {B, T} in G[under A])) ∨ (({B} ⊥ {A, Y} | {T} in G) ∧ ({A} ⊥ {T} | {} in G[under T]) ∧ ¬(T ∈ An(Y) in G[bar A]) ∧ ({A} ⊥ {Y} | {T} in G[under A]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.and (.or (.dsep ⟨[], []⟩ [0] [2] [3]) (.dsep ⟨[], []⟩ [1] [2] [3, 0])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.or (.dsep ⟨[], []⟩ [1] [0] [3]) (.dsep ⟨[], []⟩ [1] [3] [0]))))) (.or (.and (.dsep ⟨[], []⟩ [1] [0] [2, 3]) (.and (.not (.anc ⟨[], []⟩ 0 3)) (.dsep ⟨[], [0]⟩ [0] [1] [3]))) (.or (.and (.not (.anc ⟨[], []⟩ 2 3)) (.and (.dsep ⟨[], []⟩ [0] [3] []) (.and (.dsep ⟨[], [0]⟩ [2] [0] [3]) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [3, 0]))))) (.and (.dsep ⟨[], []⟩ [3] [2, 1] [0]) (.and (.dsep ⟨[], [0]⟩ [2] [0] []) (.and (.not (.anc ⟨[2], []⟩ 0 1)) (.dsep ⟨[], [2]⟩ [2] [1] [0])))))))

/- The four binary variables have indices T = 0, Y = 1, A = 2, B = 3.
Each of the three slots supplies one directed input, one common
random bit to two roles, or no input. Every table has denominator five.
The flag d replaces the treatment table by the point mass at one. -/
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
abbrev R := Fin 4
abbrev Bit := Fin 2
abbrev Obs := R → Bit
abbrev H := Fin 3 → Bit
inductive Wire where
 | dir (a b : R)
 | fork (a b : R)
 | skip
 deriving DecidableEq
open Wire
abbrev Plan := Fin 3 → Wire

def Wire.input (x : Obs) (v : Bit) (i : R) : Wire → ℕ
 | dir a b => if b = i then (x a).val else 0
 | fork a b => if a = i ∨ b = i then v.val else 0
 | skip => 0

def table (p : Plan) (x : Obs) (z : H) (i : R) (v : Bit) : ℚ :=
 let n := 1 + (p 0).input x (z 0) i + (p 1).input x (z 1) i + (p 2).input x (z 2) i
 (if v = 1 then (n : ℚ) else ((5 - n : ℕ) : ℚ)) / 5

def trip (a b c : Bit) : H := fun i => if i = 0 then a else if i = 1 then b else c
def avg (f : Bit → ℚ) := (f 0 + f 1) / 2
def law (p : Plan) (d : Bool) (x : Obs) : ℚ :=
 avg fun a => avg fun b => avg fun c =>
 let k := fun i => table p x (trip a b c) i (x i)
 (if d then (if x 0 = 1 then 1 else 0) else k 0) * k 1 * k 2 * k 3

/- A Feed is a nonempty directed path with no internal role.
The negative facts in Lacks will be obtained by refuting validity on
small collections of such paths. -/
variable {n : ℕ} {G : Graph (Fin n)} {r : R → Fin n}

def Hidden (r : R → Fin n) (i : Fin n) : Prop := i ∉ Set.range r

inductive Feed (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) : Fin n → Prop
 | edge {i} : s ∈ G i → Feed G r s i
 | step {i j} : Feed G r s j → Hidden r j → j ∈ G i → Feed G r s i

def Has (G : Graph (Fin n)) (r : R → Fin n) : Wire → Prop
 | dir a b => Feed G r (r a) (r b)
 | fork a b => ∃ s, Hidden r s ∧ Feed G r s (r a) ∧ Feed G r s (r b)
 | skip => True

def Lacks (G : Graph (Fin n)) (r : R → Fin n) (es : List Wire) : Prop :=
  ∀ e ∈ es, ¬Has G r e

theorem Feed.pre {i j s : Fin n} (h : Feed G r j i) (e : s ∈ G j) (hj : Hidden r j) :
    Feed G r s i := by
  induction h with
  | edge hj' => exact .step (.edge e) hj hj'
  | step _ hk he ih => exact .step ih hk he

theorem hidden_ne {i : Fin n} (hi : Hidden r i) (a : R) : i ≠ r a :=
 fun h => hi ⟨a,h.symm⟩

theorem hidden_out {i : Fin n} (hi : Hidden r i) (l : List R) : i ∉ roleSet r l := by
  simp [roleSet]
  exact fun a _ => (hidden_ne hi a).symm

theorem role_mem (inj : Function.Injective r) (a : R) (l : List R) :
    r a ∈ roleSet r l ↔ a ∈ l := by simp [roleSet,inj.eq_iff]

def cut (G : Graph (Fin n)) (r : R → Fin n) (b u : List R) :=
  under (bar G (roleSet r b)) (roleSet r u)

theorem bar_mem {i j : Fin n} {B : Finset (Fin n)} : j ∈ bar G B i ↔ i ∉ B ∧ j ∈ G i := by
  by_cases h : i ∈ B <;> simp [bar,h]

theorem Feed.cutinfo {i j : Fin n} {b u : List R} (h : Feed (cut G r b u) r i j) :
    Feed G r i j ∧ j ∉ roleSet r b ∧ i ∉ roleSet r u := by
  induction h with
  | edge he =>
    simp [cut,under,bar_mem] at he
    exact ⟨.edge he.1.2,he.1.1,he.2⟩
  | step _ hk he ih =>
    simp [cut,under,bar_mem] at he
    exact ⟨.step ih.1 hk he.1.2,he.1.1,ih.2.2⟩

-- An unmarked role has label 0. The two separated sides have labels 1 and 2.
abbrev Paint := R → ℕ

def legal (es : List Wire) (c : Paint) (b u z : List R) : Prop :=
  ∀ a d : R,
    (d ∉ b → a ∉ u → c d ≠ 0 → dir a d ∉ es →
        c a ≠ 0 ∧ (a ∉ z → c a = c d)) ∧
    (a ∉ b → d ∉ b → c a ≠ 0 → c d ≠ 0 → fork a d ∉ es → fork d a ∉ es → c a = c d)

instance (es : List Wire) (c : Paint) (b u z : List R) : Decidable (legal es c b u z) := by
  unfold legal
  refine @Nat.decidableForallFin 4 _ (fun a => ?_)
  refine @Nat.decidableForallFin 4 _ (fun d => ?_)
  apply instDecidableAnd

def Mark (D : Graph (Fin n)) (r : R → Fin n) (c : Paint) (i : Fin n) (k : ℕ) : Prop :=
  ∃ a, c a ≠ 0 ∧ c a = k ∧ (i = r a ∨ Hidden r i ∧ Feed D r i (r a))

theorem mark_role {D : Graph (Fin n)} {c : Paint} {a : R} {k : ℕ}
    (inj : Function.Injective r) (h : Mark D r c (r a) k) : c a = k := by
  obtain ⟨d,_,e,h|h⟩ := h
  · rw [inj h,e]
  · exact (h.1 ⟨a,rfl⟩).elim

structure Marks (D : Graph (Fin n)) (r : R → Fin n) (c : Paint) (Z : Finset (Fin n)) : Prop where
  unique : ∀ {i k l}, Mark D r c i k → Mark D r c i l → k = l
  up : ∀ {i j k}, Mark D r c i k → j ∈ D i →
    ∃ l, Mark D r c j l ∧ (j ∉ Z → l = k)

theorem legal_marks {es : List Wire} {c : Paint} {b u z : List R}
    (inj : Function.Injective r) (no : Lacks G r es) (ok : legal es c b u z) :
    Marks (cut G r b u) r c (roleSet r z) := by
  constructor
  · intro i k l h h'
    by_cases hi : i ∈ Set.range r
    · obtain ⟨a,rfl⟩ := hi
      exact (mark_role inj h).symm.trans (mark_role inj h')
    obtain ⟨a,ha,rfl,pa⟩ := h
    obtain ⟨d,hd,rfl,pd⟩ := h'
    have fa := (pa.resolve_left (hidden_ne hi a)).2.cutinfo
    have fd := (pd.resolve_left (hidden_ne hi d)).2.cutinfo
    apply (ok a d).2 (fun m => fa.2.1 ((role_mem inj a b).mpr m))
      (fun m => fd.2.1 ((role_mem inj d b).mpr m)) ha hd
    · exact fun m => no _ m ⟨i,hi,fa.1,fd.1⟩
    · exact fun m => no _ m ⟨i,hi,fd.1,fa.1⟩
  · rintro i j k ⟨d,hd,rfl,h⟩ e
    have f : Feed (cut G r b u) r j (r d) := by
      rcases h with rfl|⟨hi,p⟩
      · exact .edge e
      · exact p.pre e hi
    by_cases hj : j ∈ Set.range r
    · obtain ⟨a,rfl⟩ := hj
      have q := f.cutinfo
      have t := (ok a d).1 (fun m => q.2.1 ((role_mem inj d b).mpr m))
        (fun m => q.2.2 ((role_mem inj a u).mpr m)) hd (fun m => no _ m q.1)
      exact ⟨_,⟨a,t.1,rfl,.inl rfl⟩,fun m => t.2 (fun w => m ((role_mem inj a z).mpr w))⟩
    · exact ⟨_,⟨d,hd,rfl,.inr ⟨hj,f⟩⟩,fun _ => rfl⟩

theorem markedAnc {D : Graph (Fin n)} {c : Paint} {Z S : Finset (Fin n)}
    (m : Marks D r c Z) (init : ∀ i ∈ S, ∃ l, Mark D r c i l) :
    ∀ i ∈ ancestors D S, ∃ l, Mark D r c i l := by
  unfold ancestors
  generalize Fintype.card (Fin n) = k
  induction k with
  | zero => exact init
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro i hi
    simp only [addParents,mem_union,mem_filter,mem_univ,true_and] at hi
    rcases hi with h|⟨j,hj,he⟩
    · exact ih _ h
    obtain ⟨_,hj'⟩ := ih _ hj
    obtain ⟨l,hl,_⟩ := m.up hj' he
    exact ⟨l,hl⟩

theorem markList {D : Graph (Fin n)} {c : Paint} {x : List R} {i : Fin n} {k : ℕ}
    (hx : ∀ a ∈ x, c a = k) (hk : k ≠ 0) (h : i ∈ roleSet r x) : Mark D r c i k := by
  simp [roleSet] at h
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a,(hx a ha).symm ▸ hk,hx a ha,.inl rfl⟩

theorem byColor {D : Graph (Fin n)} {c : Paint} {x y z : List R} {k l : ℕ}
    (m : Marks D r c (roleSet r z)) (hk : k ≠ 0) (hl : l ≠ 0) (ne : k ≠ l)
    (hx : ∀ a ∈ x, c a = k) (hy : ∀ a ∈ y, c a = l) (hz : ∀ a ∈ z, c a ≠ 0) :
    DSepDir D (roleSet r x) (roleSet r y) (roleSet r z) := by
  let A := ancestors D (roleSet r x ∪ roleSet r y ∪ roleSet r z)
  have ma : ∀ i ∈ A, ∃ t, Mark D r c i t := by
    apply markedAnc m
    intro i hi
    simp only [mem_union] at hi
    rcases hi with (h|h)|h
    · exact ⟨_,markList hx hk h⟩
    · exact ⟨_,markList hy hl h⟩
    · simp [roleSet] at h
      obtain ⟨a,ha,rfl⟩ := h
      exact ⟨_,a,hz a ha,rfl,.inl rfl⟩
  have step : ∀ i j, Mark D r c i k → i ∉ roleSet r z → j ∉ roleSet r z →
      moralAdj D A i j → Mark D r c j k := by
    rintro i j hi iz jz ⟨_,hj,e|e|⟨a,ha,ei,ej⟩⟩
    · obtain ⟨t,ht,h⟩ := m.up hi e
      exact h jz ▸ ht
    · obtain ⟨t,ht⟩ := ma j hj
      obtain ⟨s,hs,h⟩ := m.up ht e
      exact (h iz).symm.trans (m.unique hs hi) ▸ ht
    · obtain ⟨t,ht⟩ := ma a ha
      obtain ⟨s,hs,h⟩ := m.up ht ei
      obtain ⟨w,hw,g⟩ := m.up ht ej
      exact ((g jz).trans ((h iz).symm.trans (m.unique hs hi))) ▸ hw
  have reach (q : ℕ) : ∀ i ∈ (addNeighbours D A (roleSet r z))^[q]
      (roleSet r x \ roleSet r z), Mark D r c i k ∧ i ∉ roleSet r z := by
    induction q with
    | zero =>
      intro i hi
      exact ⟨markList hx hk (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
    | succ q ih =>
      rw [Function.iterate_succ_apply']
      intro i hi
      simp only [addNeighbours,mem_union,mem_filter,mem_univ,true_and] at hi
      rcases hi with h|⟨iz,j,hj,e⟩
      · exact ih i h
      exact ⟨step j i (ih j hj).1 (ih j hj).2 iz e,iz⟩
  exact disjoint_left.mpr fun {i} hi hj =>
    ne (m.unique (reach _ i hi).1 (markList hy hl (mem_sdiff.mp hj).1))

theorem sepCert {es : List Wire} {x y z b u : List R} (c : Paint)
    (inj : Function.Injective r) (no : Lacks G r es)
    (ok : legal es c b u z ∧ (∀ a ∈ x, c a = 1) ∧ (∀ a ∈ y, c a = 2) ∧ (∀ a ∈ z, c a ≠ 0)) :
    DSep (cut G r b u) (roleSet r x) (roleSet r y) (roleSet r z) :=
  let m := legal_marks inj no ok.1
  ⟨byColor m (by decide : (1:ℕ) ≠ 0) (by decide : (2:ℕ) ≠ 0) (by decide)
    ok.2.1 ok.2.2.1 ok.2.2.2,
   byColor m (by decide : (2:ℕ) ≠ 0) (by decide : (1:ℕ) ≠ 0) (by decide)
    ok.2.2.1 ok.2.1 ok.2.2.2⟩

theorem ancCert {es : List Wire} {s t : R} {b u : List R} (c : Paint)
    (inj : Function.Injective r) (no : Lacks G r es)
    (ok : legal es c b u [] ∧ c s = 0 ∧ c t ≠ 0) :
    r s ∉ ancestors (cut G r b u) {r t} := by
  intro h
  obtain ⟨_,hm⟩ := markedAnc (legal_marks inj no ok.1)
    (S := {r t}) (by
      intro i hi
      rw [mem_singleton] at hi
      exact ⟨_,t,ok.2.2,rfl,.inl hi⟩) _ h
  obtain ⟨a,ha,_,e|e⟩ := hm
  · exact ha ((congrArg c (inj e)).symm.trans ok.2.1)
  · exact e.1 ⟨s,rfl⟩

/- Separation certificates. Each list gives sufficient path exclusions
for a particular proof of C. The labels use the order T, Y, A, B.
The checks only concern the constraints on labels from the four roles.
The proofs above propagate the constraints over a DAG of arbitrary size. -/
def colors (t y a b : ℕ) : Paint :=
  fun i => if i = 0 then t else if i = 1 then y else if i = 2 then a else b

theorem cover0 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 2, dir 0 3, dir 1 0, dir 1 2, dir 1 3, dir 2 0, dir 3 0, fork 0 2, fork 0 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 1 1) inj no (by decide +kernel)),
    Or.inl (sepCert (x := [0]) (y := [2]) (z := [3]) (b := []) (u := []) (colors 1 0 2 2) inj no (by decide +kernel)),
    Or.inl (sepCert (x := [0]) (y := [3]) (z := []) (b := []) (u := []) (colors 1 0 2 2) inj no (by decide +kernel))⟩

theorem cover1 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 2, dir 0 3, dir 1 0, dir 1 3, dir 2 0, dir 2 3, fork 0 1, fork 0 2, fork 1 3, fork 2 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 1 1) inj no (by decide +kernel)),
    Or.inl (sepCert (x := [0]) (y := [2]) (z := [3]) (b := []) (u := []) (colors 1 2 2 1) inj no (by decide +kernel)),
    Or.inr <| Or.inl (sepCert (x := [1]) (y := [0]) (z := [3]) (b := []) (u := []) (colors 2 1 1 2) inj no (by decide +kernel))⟩

theorem cover2 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 2, dir 0 3, dir 1 0, dir 2 0, fork 0 1, fork 0 2, fork 0 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 1 1) inj no (by decide +kernel)),
    Or.inl (sepCert (x := [0]) (y := [2]) (z := [3]) (b := []) (u := []) (colors 1 2 2 2) inj no (by decide +kernel)),
    Or.inr <| Or.inl (sepCert (x := [1]) (y := [0]) (z := [3]) (b := []) (u := []) (colors 2 1 1 1) inj no (by decide +kernel))⟩

theorem cover3 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 2, dir 1 0, dir 1 3, dir 2 0, dir 2 3, dir 3 1, dir 3 2, fork 0 1, fork 0 2, fork 1 3, fork 2 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 1 0) inj no (by decide +kernel)),
    Or.inl (sepCert (x := [0]) (y := [2]) (z := [3]) (b := []) (u := []) (colors 1 2 2 1) inj no (by decide +kernel)),
    Or.inr <| Or.inl (sepCert (x := [1]) (y := [0]) (z := [3]) (b := []) (u := []) (colors 2 1 1 2) inj no (by decide +kernel))⟩

theorem cover4 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 2, dir 1 0, dir 1 3, dir 2 0, dir 2 1, dir 2 3, dir 3 1, fork 0 1, fork 0 2, fork 1 3, fork 2 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 0 0) inj no (by decide +kernel)),
    Or.inl (sepCert (x := [0]) (y := [2]) (z := [3]) (b := []) (u := []) (colors 1 2 2 1) inj no (by decide +kernel)),
    Or.inr <| Or.inl (sepCert (x := [1]) (y := [0]) (z := [3]) (b := []) (u := []) (colors 2 1 1 2) inj no (by decide +kernel))⟩

theorem cover5 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 2, dir 1 0, dir 1 2, dir 1 3, dir 2 0, dir 2 3, dir 3 0, dir 3 1, dir 3 2, fork 0 2, fork 0 3, fork 1 3, fork 2 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 1 0) inj no (by decide +kernel)),
    Or.inl (sepCert (x := [0]) (y := [2]) (z := [3]) (b := []) (u := []) (colors 1 0 2 1) inj no (by decide +kernel)),
    Or.inr <| Or.inr (sepCert (x := [1]) (y := [3]) (z := [0]) (b := []) (u := []) (colors 1 1 1 2) inj no (by decide +kernel))⟩

theorem cover6 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 2, dir 1 0, dir 1 2, dir 1 3, dir 2 0, dir 2 1, dir 2 3, dir 3 0, dir 3 1, fork 0 2, fork 0 3, fork 1 3, fork 2 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 0 0) inj no (by decide +kernel)),
    Or.inl (sepCert (x := [0]) (y := [2]) (z := [3]) (b := []) (u := []) (colors 1 0 2 1) inj no (by decide +kernel)),
    Or.inr <| Or.inr (sepCert (x := [1]) (y := [3]) (z := [0]) (b := []) (u := []) (colors 1 1 0 2) inj no (by decide +kernel))⟩

theorem cover7 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 2, dir 0 3, dir 1 0, dir 1 2, dir 1 3, dir 2 1, fork 0 1, fork 1 2, fork 1 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 1 1) inj no (by decide +kernel)),
    Or.inr (sepCert (x := [1]) (y := [2]) (z := [3,0]) (b := []) (u := []) (colors 2 1 2 2) inj no (by decide +kernel)),
    Or.inr <| Or.inl (sepCert (x := [1]) (y := [0]) (z := [3]) (b := []) (u := []) (colors 2 1 2 2) inj no (by decide +kernel))⟩

theorem cover8 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 3, dir 1 0, dir 1 2, dir 2 1, dir 2 3, fork 0 1, fork 0 3, fork 1 2, fork 2 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 0 1) inj no (by decide +kernel)),
    Or.inr (sepCert (x := [1]) (y := [2]) (z := [3,0]) (b := []) (u := []) (colors 2 1 2 1) inj no (by decide +kernel)),
    Or.inr <| Or.inl (sepCert (x := [1]) (y := [0]) (z := [3]) (b := []) (u := []) (colors 2 1 2 1) inj no (by decide +kernel))⟩

theorem cover9 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 3, dir 1 0, dir 1 2, dir 1 3, dir 2 1, dir 2 3, fork 0 1, fork 1 2, fork 1 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 0 1) inj no (by decide +kernel)),
    Or.inr (sepCert (x := [1]) (y := [2]) (z := [3,0]) (b := []) (u := []) (colors 2 1 2 2) inj no (by decide +kernel)),
    Or.inr <| Or.inl (sepCert (x := [1]) (y := [0]) (z := [3]) (b := []) (u := []) (colors 2 1 2 2) inj no (by decide +kernel))⟩

theorem cover10 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 1 0, dir 1 2, dir 1 3, dir 2 1, dir 3 1, fork 0 1, fork 1 2, fork 1 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 0 0) inj no (by decide +kernel)),
    Or.inr (sepCert (x := [1]) (y := [2]) (z := [3,0]) (b := []) (u := []) (colors 2 1 2 2) inj no (by decide +kernel)),
    Or.inr <| Or.inl (sepCert (x := [1]) (y := [0]) (z := [3]) (b := []) (u := []) (colors 2 1 2 2) inj no (by decide +kernel))⟩

theorem cover11 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 1 2, dir 1 3, dir 2 0, dir 2 1, dir 3 0, dir 3 1, fork 0 2, fork 0 3, fork 1 2, fork 1 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inl ⟨
    (ancCert (s := 0) (t := 1) (b := []) (u := []) (colors 0 1 0 0) inj no (by decide +kernel)),
    Or.inr (sepCert (x := [1]) (y := [2]) (z := [3,0]) (b := []) (u := []) (colors 1 1 2 2) inj no (by decide +kernel)),
    Or.inr <| Or.inr (sepCert (x := [1]) (y := [3]) (z := [0]) (b := []) (u := []) (colors 1 1 2 2) inj no (by decide +kernel))⟩

theorem cover12 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 3, dir 1 0, dir 1 2, dir 1 3, dir 2 0, dir 2 3, fork 0 1, fork 0 2, fork 0 3, fork 1 2, fork 2 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr <| Or.inl ⟨
    (sepCert (x := [1]) (y := [0]) (z := [2,3]) (b := []) (u := []) (colors 2 1 2 1) inj no (by decide +kernel)),
    (ancCert (s := 0) (t := 3) (b := []) (u := []) (colors 0 0 0 1) inj no (by decide +kernel)),
    (sepCert (x := [0]) (y := [1]) (z := [3]) (b := []) (u := [0]) (colors 1 2 2 2) inj no (by decide +kernel))⟩

theorem cover13 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 3, dir 1 0, dir 1 2, dir 1 3, dir 2 0, dir 2 3, fork 0 1, fork 0 2, fork 1 2, fork 1 3, fork 2 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr <| Or.inl ⟨
    (sepCert (x := [1]) (y := [0]) (z := [2,3]) (b := []) (u := []) (colors 2 1 2 2) inj no (by decide +kernel)),
    (ancCert (s := 0) (t := 3) (b := []) (u := []) (colors 0 0 0 1) inj no (by decide +kernel)),
    (sepCert (x := [0]) (y := [1]) (z := [3]) (b := []) (u := [0]) (colors 1 2 2 1) inj no (by decide +kernel))⟩

theorem cover14 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 3, dir 1 0, dir 1 2, dir 1 3, dir 2 0, dir 2 3, fork 0 1, fork 0 2, fork 0 3, fork 1 2, fork 1 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr <| Or.inl ⟨
    (sepCert (x := [1]) (y := [0]) (z := [2,3]) (b := []) (u := []) (colors 2 1 2 2) inj no (by decide +kernel)),
    (ancCert (s := 0) (t := 3) (b := []) (u := []) (colors 0 0 0 1) inj no (by decide +kernel)),
    (sepCert (x := [0]) (y := [1]) (z := [3]) (b := []) (u := [0]) (colors 1 2 2 2) inj no (by decide +kernel))⟩

theorem cover15 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 3, dir 1 0, dir 1 2, dir 1 3, dir 2 0, dir 2 3, dir 3 0, fork 0 2, fork 0 3, fork 1 2, fork 1 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr <| Or.inr <| Or.inl ⟨
    (ancCert (s := 2) (t := 3) (b := []) (u := []) (colors 1 0 0 1) inj no (by decide +kernel)),
    (sepCert (x := [0]) (y := [3]) (z := []) (b := []) (u := []) (colors 1 0 0 2) inj no (by decide +kernel)),
    (sepCert (x := [2]) (y := [0]) (z := [3]) (b := []) (u := [0]) (colors 2 0 1 1) inj no (by decide +kernel)),
    (ancCert (s := 0) (t := 1) (b := [2]) (u := []) (colors 0 1 1 1) inj no (by decide +kernel)),
    (sepCert (x := [2]) (y := [1]) (z := [3,0]) (b := []) (u := [2]) (colors 2 2 1 1) inj no (by decide +kernel))⟩

theorem cover16 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 0 3, dir 1 0, dir 1 2, dir 1 3, dir 2 0, dir 2 3, dir 3 0, fork 0 2, fork 0 3, fork 1 2, fork 2 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr <| Or.inr <| Or.inl ⟨
    (ancCert (s := 2) (t := 3) (b := []) (u := []) (colors 1 0 0 1) inj no (by decide +kernel)),
    (sepCert (x := [0]) (y := [3]) (z := []) (b := []) (u := []) (colors 1 0 0 2) inj no (by decide +kernel)),
    (sepCert (x := [2]) (y := [0]) (z := [3]) (b := []) (u := [0]) (colors 2 0 1 1) inj no (by decide +kernel)),
    (ancCert (s := 0) (t := 1) (b := [2]) (u := []) (colors 0 1 1 1) inj no (by decide +kernel)),
    (sepCert (x := [2]) (y := [1]) (z := [3,0]) (b := []) (u := [2]) (colors 2 2 1 2) inj no (by decide +kernel))⟩

theorem cover17 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 1 0, dir 1 2, dir 1 3, dir 2 0, dir 2 3, dir 3 1, dir 3 2, fork 0 1, fork 0 2, fork 1 2, fork 1 3, fork 2 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr <| Or.inr <| Or.inr ⟨
    (sepCert (x := [3]) (y := [2,1]) (z := [0]) (b := []) (u := []) (colors 1 2 2 1) inj no (by decide +kernel)),
    (sepCert (x := [2]) (y := [0]) (z := []) (b := []) (u := [0]) (colors 2 1 1 2) inj no (by decide +kernel)),
    (ancCert (s := 0) (t := 1) (b := [2]) (u := []) (colors 0 1 1 0) inj no (by decide +kernel)),
    (sepCert (x := [2]) (y := [1]) (z := [0]) (b := []) (u := [2]) (colors 1 2 1 1) inj no (by decide +kernel))⟩

theorem cover18 (inj : Function.Injective r) (no : Lacks G r [dir 0 1, dir 1 0, dir 1 2, dir 1 3, dir 2 0, dir 2 3, dir 3 0, dir 3 1, dir 3 2, fork 0 2, fork 0 3, fork 1 2, fork 1 3, fork 2 3]) : C.Holds G r := by
  simp only [C,Crit.Holds]
  exact Or.inr <| Or.inr <| Or.inr ⟨
    (sepCert (x := [3]) (y := [2,1]) (z := [0]) (b := []) (u := []) (colors 2 2 2 1) inj no (by decide +kernel)),
    (sepCert (x := [2]) (y := [0]) (z := []) (b := []) (u := [0]) (colors 2 0 1 1) inj no (by decide +kernel)),
    (ancCert (s := 0) (t := 1) (b := [2]) (u := []) (colors 0 1 1 0) inj no (by decide +kernel)),
    (sepCert (x := [2]) (y := [1]) (z := [0]) (b := []) (u := [2]) (colors 2 2 1 1) inj no (by decide +kernel))⟩

/- Extension to kernels with zero entries. Mix with the uniform law
at each vertex and let the mixing weight tend to zero. Only the
conditioning events of the role distribution need positive mass. -/
-- A first-order bound at zero suffices for the perturbation argument.
def Near (f : ℝ → ℝ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ ∃ d : ℝ, 0 < d ∧
    ∀ t : ℝ, 0 < t → t < d → |f t - f 0| ≤ t * M

namespace Near
variable {f g : ℝ → ℝ}

theorem const (x : ℝ) : Near (fun _ => x) :=
  ⟨1,one_pos,1,one_pos,fun t ht _ => by simpa using ht.le⟩

theorem add (hf : Near f) (hg : Near g) : Near (fun t => f t + g t) := by
  obtain ⟨m,hm,d,hd,h⟩ := hf
  obtain ⟨p,hp,e,he,j⟩ := hg
  refine ⟨m+p,add_pos hm hp,min d e,lt_min hd he,fun t ht ht' => ?_⟩
  rw [show f t + g t - (f 0 + g 0) = f t - f 0 + (g t - g 0) by ring,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (h t ht (lt_min_iff.mp ht').1)
    (j t ht (lt_min_iff.mp ht').2))

theorem mul (hf : Near f) (hg : Near g) : Near (fun t => f t * g t) := by
  obtain ⟨m,hm,d,hd,h⟩ := hf
  obtain ⟨p,hp,e,he,j⟩ := hg
  refine ⟨m*(|g 0|+p)+|f 0| * p,add_pos_of_pos_of_nonneg
    (mul_pos hm (add_pos_of_nonneg_of_pos (abs_nonneg _) hp))
    (mul_nonneg (abs_nonneg _) hp.le),min (min d e) 1,lt_min (lt_min hd he) one_pos,
    fun t ht ht' => ?_⟩
  obtain ⟨de,h1⟩ := lt_min_iff.mp ht'
  have u := h t ht (lt_min_iff.mp de).1
  have v := j t ht (lt_min_iff.mp de).2
  have bd : |g t| ≤ |g 0| + p := by
    have htp := mul_le_mul_of_nonneg_right h1.le hp.le
    linarith [abs_sub_abs_le_abs_sub (g t) (g 0)]
  rw [show f t * g t - f 0 * g 0 = (f t - f 0) * g t + f 0 * (g t - g 0) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul u bd (abs_nonneg _) (mul_pos ht hm).le)
    (mul_le_mul_of_nonneg_left v (abs_nonneg _))).trans (by ring_nf; exact le_rfl)

theorem inv (hf : Near f) (h0 : f 0 ≠ 0) : Near (fun t => (f t)⁻¹) := by
  obtain ⟨m,hm,d,hd,h⟩ := hf
  have p := abs_pos.mpr h0
  have p' := half_pos p
  refine ⟨m / (|f 0| / 2 * |f 0|),div_pos hm (mul_pos p' p),
    min d (|f 0| / 2 / m),lt_min hd (div_pos p' hm),fun t ht ht' => ?_⟩
  obtain ⟨td,tm⟩ := lt_min_iff.mp ht'
  have u := h t ht td
  have bd : |f 0| / 2 ≤ |f t| := by
    have q := abs_sub_abs_le_abs_sub (f 0) (f t)
    rw [abs_sub_comm] at q
    linarith [(lt_div_iff₀ hm).mp tm]
  rw [inv_sub_inv (abs_pos.mp (p'.trans_le bd)) h0,abs_div,abs_mul,abs_sub_comm,
      ← mul_div_assoc]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos p' p)
    (mul_le_mul_of_nonneg_right bd p.le)).trans
    (div_le_div_of_nonneg_right u (mul_pos p' p).le)

theorem div (hf : Near f) (hg : Near g) (h : g 0 ≠ 0) :
    Near (fun t => f t / g t) := by
  simp only [div_eq_mul_inv]
  exact hf.mul (hg.inv h)

theorem sum {ι : Type} (s : Finset ι) {w : ℝ → ι → ℝ} (h : ∀ i, Near (fun t => w t i)) :
    Near (fun t => ∑ i ∈ s, w t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem prod {ι : Type} (s : Finset ι) {w : ℝ → ι → ℝ} (h : ∀ i, Near (fun t => w t i)) :
    Near (fun t => ∏ i ∈ s, w t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact const _
  | @insert i s hi ih => simp only [prod_insert hi]; exact (h i).mul ih

theorem eq (hf : Near f) (hg : Near g)
    (he : ∀ t, 0 < t → t < 1 → f t = g t) : f 0 = g 0 := by
  by_contra hn
  obtain ⟨m,hm,d,hd,h⟩ := hf
  obtain ⟨p,hp,e,he',j⟩ := hg
  let a := min (min d e) (min 1 (|f 0 - g 0| / (m+p)))
  have ha : 0 < a := lt_min (lt_min hd he')
    (lt_min one_pos (div_pos (abs_pos.mpr (sub_ne_zero.mpr hn)) (add_pos hm hp)))
  have ht := half_pos ha
  obtain ⟨de,b⟩ := lt_min_iff.mp (show a/2 < min (min d e) (min 1 (|f 0 - g 0| / (m+p))) from
    half_lt_self ha)
  obtain ⟨h1,h2⟩ := lt_min_iff.mp b
  have u := h _ ht (lt_min_iff.mp de).1
  have v := j _ ht (lt_min_iff.mp de).2
  rw [abs_sub_comm,he _ ht h1] at u
  linarith [abs_sub_le (f 0) (g (a/2)) (g 0),(lt_div_iff₀ (add_pos hm hp)).mp h2]

end Near

noncomputable section

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

abbrev State (V : Fin n → Type) := ∀ i, V i
abbrev Kernel (V : Fin n → Type) := ∀ i, State V → V i → ℝ

structure Good (G : Graph (Fin n)) (K : Kernel V) : Prop where
  loc : ∀ i x y, (∀ j ∈ G i, x j = y j) → K i x = K i y
  nn : ∀ i x v, 0 ≤ K i x v
  norm : ∀ i x, ∑ v, K i x v = 1

def mass (K : Kernel V) (T : Fin n) (x : State V) (d : Bool) (w : State V) :=
  ∏ i, if d = true ∧ i = T then (if w i = x i then (1:ℝ) else 0) else K i w (w i)

theorem mass_do (M : Model G V) (T : Fin n) (x : State V) :
    mass M.cpt T x true = M.doJoint {T} x := by
  funext w
  simp only [mass, true_and,Model.doJoint,mem_singleton,forall_eq]
  rw [← prod_erase_mul _ _ (mem_univ T),ite_eq_left rfl,sdiff_singleton_eq_erase]
  have h : (∏ i ∈ univ.erase T, if i = T then (if w i = x i then (1:ℝ) else 0)
      else M.cpt i w (w i)) = ∏ i ∈ univ.erase T, M.cpt i w (w i) :=
    prod_congr rfl fun i hi => ite_eq_right (mem_erase.mp hi).1
  rw [h]
  split <;> simp_all

def perturb (K : Kernel V) (t : ℝ) : Kernel V :=
 fun i w v => (1-t) * K i w v + t * (Fintype.card (V i) : ℝ)⁻¹

def modelOf {K : Kernel V} (h : Good G K) (x : State V) (t : ℝ) (ht : 0 < t) (ht' : t < 1) :
    Model G V where
  cpt := perturb K t
  local_ i a b he := by funext v; simp [perturb,h.loc i a b he]
  pos i w v := by
    have hp : 0 < (Fintype.card (V i) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (V i) from ⟨v⟩)
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr ht'.le) (h.nn i w v)) (mul_pos ht (inv_pos.mpr hp))
  norm i w := by
    have hp : 0 < (Fintype.card (V i) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr (show Nonempty (V i) from ⟨x i⟩)
    simp only [perturb,sum_add_distrib,← mul_sum,h.norm,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_inv_cancel₀ hp.ne']
    ring

theorem nearMass (K : Kernel V) (T : Fin n) (x : State V) (d : Bool) (w : State V) :
    Near (fun t => mass (perturb K t) T x d w) := by
  unfold mass
  apply Near.prod
  intro i
  by_cases h : d = true ∧ i = T
  · simp only [ite_eq_left h]; exact Near.const _
  simp only [ite_eq_right h,perturb]
  have h1 : Near (fun t => 1 - t) :=
    ⟨1,one_pos,1,one_pos,fun t ht _ => by simp [abs_of_pos ht]⟩
  have h2 : Near (fun t => t) :=
    ⟨1,one_pos,1,one_pos,fun t ht _ => by simp [abs_of_pos ht]⟩
  exact (h1.mul (Near.const _)).add (h2.mul (Near.const _))

theorem nearMarg {P : ℝ → State V → ℝ} (hp : ∀ w, Near (fun t => P t w))
    (s : Finset (Fin n)) (w : State V) : Near (fun t => marg (P t) s w) :=
  Near.sum _ hp

theorem nearFormula {P : ℝ → State V → ℝ} (hp : ∀ w, Near (fun t => P t w))
    (pos : ∀ s : Finset R, ∀ w, marg (P 0) (s.image r) w ≠ 0) (x : State V) :
    Near (fun t => (F.map r).eval (P t) x) := by
  have hc (i : R) (s : Finset R) (w : State V) :
      Near (fun t => cond (P t) {r i} (s.image r) w) :=
    (nearMarg hp _ _).div (nearMarg hp _ _) (pos s w)
  simp only [F, Formula.map, Formula.eval_sum,Formula.eval_mul,Formula.eval_prob]
  apply Near.sum
  intro w
  apply Near.mul (hc _ _ _)
  apply Near.mul (hc _ _ _)
  apply Near.sum
  intro z
  exact (hc _ _ _).mul (hc _ _ _)

theorem validLimit {K : Kernel V} (h : Good G K) (x : State V)
    (pos : ∀ s : Finset R, ∀ w, marg (mass K (r 0) x false) (s.image r) w ≠ 0)
    (hv : Formula.Valid G V (F.map r) (r 0) (r 1)) :
    (F.map r).eval (mass K (r 0) x false) x = marg (mass K (r 0) x true) {r 1} x := by
  have h0 : perturb K 0 = K := by funext i w v; simp [perturb]
  have e := Near.eq (nearFormula (P := fun t => mass (perturb K t) (r 0) x false)
      (nearMass K _ _ _) (r := r) (by rw [h0]; exact pos) x)
      (nearMarg (P := fun t => mass (perturb K t) (r 0) x true) (nearMass K _ _ _) {r 1} x)
  rw [h0] at e
  apply e
  intro t ht ht'
  let M := modelOf h x t ht ht'
  change (F.map r).eval (mass M.cpt (r 0) x false) x = marg (mass M.cpt (r 0) x true) _ _
  rw [mass_do]
  have hm : mass M.cpt (r 0) x false = M.joint := by funext w; simp [mass,Model.joint]
  rw [hm]
  exact hv M x

end

/- Realization of the binary laws. Hidden vertices carry a tuple of
signals, with separate coordinates for each role and each random bit.
A canonical state fill records exactly those signals that can arrive
without passing through a role. The row_agree lemma proves that each
row can be recovered from the parents and the fresh bits at its node. -/
theorem input_lt (e : Wire) (x : Obs) (v : Bit) (i : R) : e.input x v i ≤ 1 := by
  cases e with
  | dir a b => simp only [Wire.input]; split <;> omega
  | fork a b => simp only [Wire.input]; split <;> omega
  | skip => exact Nat.zero_le _

theorem tabBounds (p : Plan) (x : Obs) (z : H) (i : R) :
    (∀ v, 0 < table p x z i v) ∧ ∑ v, table p x z i v = 1 := by
  have a := input_lt (p 0) x (z 0) i
  have b := input_lt (p 1) x (z 1) i
  have c := input_lt (p 2) x (z 2) i
  unfold table
  generalize hn : 1 + _ + _ + _ = m
  have hi : 0 < m := by omega
  have hj : 0 < 5 - m := by omega
  constructor
  · intro v
    apply div_pos _ (by norm_num)
    split
    · exact_mod_cast hi
    · exact_mod_cast hj
  · rw [Fin.sum_univ_two]
    norm_num
    rw [Nat.cast_sub (by omega : m ≤ 5)]
    norm_num
    ring

theorem lawPos (p : Plan) (x : Obs) : 0 < law p false x := by
  have av (f : Bit → ℚ) (h : ∀ i, 0 < f i) : 0 < avg f :=
    div_pos (add_pos (h 0) (h 1)) (by norm_num)
  apply av
  intro a
  apply av
  intro b
  apply av
  intro c
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact mul_pos (mul_pos (mul_pos ((tabBounds _ _ _ _).1 _) ((tabBounds _ _ _ _).1 _))
    ((tabBounds _ _ _ _).1 _)) ((tabBounds _ _ _ _).1 _)

noncomputable section
open Classical

def buildState {β : Fin n → Type} (r : R → Fin n)
    (onR : ∀ a, β (r a)) (hid : ∀ i, Hidden r i → β i) (i : Fin n) : β i :=
  if h : i ∈ Set.range r then h.choose_spec ▸ onR h.choose else hid i h

theorem build_role {β : Fin n → Type} (inj : Function.Injective r)
    (onR : ∀ a, β (r a)) (hid : ∀ i, Hidden r i → β i) (a : R) :
    buildState r onR hid (r a) = onR a := by
  have h : r a ∈ Set.range r := ⟨a,rfl⟩
  unfold buildState
  rw [dite_eq_left h]
  have q (d : R) (e : r d = r a) : (e ▸ onR d : β (r a)) = onR a := by
    have := inj e
    subst d
    rfl
  exact q h.choose h.choose_spec

theorem build_hidden {β : Fin n → Type}
    (onR : ∀ a, β (r a)) (hid : ∀ i, Hidden r i → β i) {i : Fin n} (hi : Hidden r i) :
    buildState r onR hid i = hid i hi := dite_eq_right hi

abbrev Memory := Obs × H

def Supplies (G : Graph (Fin n)) (r : R → Fin n) (s : Fin n) : Wire → Prop
 | .dir a b => Feed G r (r a) (r b)
 | .fork a b => Hidden r s ∧ Feed G r s (r a) ∧ Feed G r s (r b)
 | .skip => True

structure Net (G : Graph (Fin n)) (r : R → Fin n) (p : Plan) (V : Fin n → Type) where
  inj : Function.Injective r
  enc : ∀ a, Bit ≃ V (r a)
  store : ∀ i, Hidden r i → Memory ≃ V i
  src : Fin 3 → Fin n
  ok : ∀ k, Supplies G r (src k) (p k)

variable {V : Fin n → Type} {p : Plan}

def view (r : R → Fin n) (e : ∀ a, Bit ≃ V (r a)) (w : State V) : Obs :=
  fun a => (e a).symm (w (r a))

namespace Net
variable (N : Net G r p V)

def memVal (x : Obs) (z : H) (i : Fin n) : Memory :=
  (fun a => if Feed G r (r a) i then x a else 0,
   fun k => if Hidden r (N.src k) ∧ (N.src k = i ∨ Feed G r (N.src k) i) then z k else 0)

def fill (x : Obs) (z : H) : State V :=
  buildState (β := V) r (fun a => N.enc a (x a)) (fun i hi => N.store i hi (N.memVal x z i))

theorem fill_role (x : Obs) (z : H) (a : R) : N.fill x z (r a) = N.enc a (x a) :=
  build_role N.inj _ _ _

theorem fill_hidden (x : Obs) (z : H) {i : Fin n} (h : Hidden r i) :
    N.fill x z i = N.store i h (N.memVal x z i) :=
  build_hidden _ _ h

theorem view_fill (x : Obs) (z : H) : view r N.enc (N.fill x z) = x := by
  funext a
  simp [view,fill_role]

def row (x : Obs) (z : H) : ∀ i, V i → ℝ :=
  buildState (β := fun i => V i → ℝ) r
    (fun a v => (table p x z a ((N.enc a).symm v) : ℝ))
    (fun i _ v => if v = N.fill x z i then 1 else 0)

theorem row_role (x : Obs) (z : H) (a : R) :
    N.row x z (r a) = fun v => (table p x z a ((N.enc a).symm v) : ℝ) :=
  build_role N.inj _ _ _

theorem row_hidden (x : Obs) (z : H) {i : Fin n} (h : Hidden r i) :
    N.row x z i = fun v => if v = N.fill x z i then 1 else 0 :=
  build_hidden _ _ h

theorem row_nn (x : Obs) (z : H) (i : Fin n) (v : V i) :
    0 ≤ N.row x z i v := by
  by_cases h : i ∈ Set.range r
  · obtain ⟨a,rfl⟩ := h
    rw [row_role]
    exact (Rat.cast_pos.mpr ((tabBounds _ _ _ _).1 _)).le
  rw [N.row_hidden x z h]
  dsimp only
  split <;> norm_num

theorem row_norm [∀ i, Fintype (V i)] (x : Obs) (z : H) (i : Fin n) :
    ∑ v, N.row x z i v = 1 := by
  by_cases h : i ∈ Set.range r
  · obtain ⟨a,rfl⟩ := h
    rw [row_role, ← Equiv.sum_comp (N.enc a)]
    simp only [Equiv.symm_apply_apply, ← Rat.cast_sum, (tabBounds p x z a).2,Rat.cast_one]
  rw [N.row_hidden x z h]
  simp

theorem row_agree {i : Fin n} {x y : Obs} {z w : H}
    (pa : ∀ j ∈ G i, N.fill x z j = N.fill y w j)
    (fr : ∀ k, N.src k = i → z k = w k) :
    N.row x z i = N.row y w i := by
  have same {j} (hj : Hidden r j) (he : j ∈ G i) : N.memVal x z j = N.memVal y w j := by
    have q := pa j he
    rw [N.fill_hidden x z hj,N.fill_hidden y w hj] at q
    exact (N.store j hj).injective q
  have ob (a : R) (f : Feed G r (r a) i) : x a = y a := by
    cases f with
    | edge e =>
      have q := pa _ e
      rw [fill_role,fill_role] at q
      exact (N.enc a).injective q
    | step prev h e =>
      have q := congrFun (congrArg Prod.fst (same h e)) a
      simpa [memVal,prev] using q
  have lat (k : Fin 3) (hs : Hidden r (N.src k)) (f : Feed G r (N.src k) i) :
      z k = w k := by
    cases f with
    | edge e =>
      have q := congrFun (congrArg Prod.snd (same hs e)) k
      simpa [memVal,hs] using q
    | step prev h e =>
      have q := congrFun (congrArg Prod.snd (same h e)) k
      simpa [memVal,hs,prev] using q
  by_cases h : i ∈ Set.range r
  · obtain ⟨a,rfl⟩ := h
    have eq (k : Fin 3) : (p k).input x (z k) a = (p k).input y (w k) a := by
      have s := N.ok k
      cases he : p k with
      | skip => rfl
      | dir d b =>
        rw [he] at s
        by_cases m : b = a
        · subst b; simp [Wire.input,ob d s]
        · simp [Wire.input,m]
      | fork d b =>
        rw [he] at s
        change Hidden r _ ∧ _ ∧ _ at s
        simp only [Wire.input]
        split
        · next m =>
            rw [lat k s.1 (by rcases m with rfl|rfl; exact s.2.1; exact s.2.2)]
        · rfl
    rw [row_role,row_role]
    simp only [table,eq]
  have q : N.memVal x z i = N.memVal y w i := by
    apply Prod.ext
    · funext a
      simp only [memVal]
      split
      · next he => exact ob a he
      · rfl
    · funext k
      simp only [memVal]
      split
      · next he => exact he.2.elim (fr k) (lat k he.1)
      · rfl
  rw [N.row_hidden x z h,N.row_hidden y w h,N.fill_hidden x z h,N.fill_hidden y w h,q]

-- Each vertex consults the parent values and the bits generated there.
-- For parent configurations outside the deterministic support, any normalized row works.
def matchesAt (i : Fin n) (v : State V) (z : H) (q : Obs × H) : Prop :=
  (∀ j ∈ G i, N.fill q.1 q.2 j = v j) ∧ (∀ k, N.src k = i → q.2 k = z k)

def pickRow (i : Fin n) (s : Obs × H → Prop) : V i → ℝ :=
  if h : ∃ q, s q then N.row h.choose.1 h.choose.2 i else N.row (fun _ => 0) (fun _ => 0) i

def localRow (i : Fin n) (v : State V) (z : H) :=
  N.pickRow i (N.matchesAt i v z)

theorem local_congr {i : Fin n} {v v' : State V} {z z' : H}
    (pa : ∀ j ∈ G i, v j = v' j) (fr : ∀ k, N.src k = i → z k = z' k) :
    N.localRow i v z = N.localRow i v' z' := by
  unfold localRow
  apply congrArg (N.pickRow i)
  funext q
  apply propext
  constructor
  · exact fun h => ⟨fun j e => (h.1 j e).trans (pa j e),fun k e => (h.2 k e).trans (fr k e)⟩
  · exact fun h => ⟨fun j e => (h.1 j e).trans (pa j e).symm,
      fun k e => (h.2 k e).trans (fr k e).symm⟩

theorem local_fill (i : Fin n) (x : Obs) (z : H) :
    N.localRow i (N.fill x z) z = N.row x z i := by
  have h : ∃ q, N.matchesAt i (N.fill x z) z q :=
    ⟨(x,z),fun _ _ => rfl,fun _ _ => rfl⟩
  unfold localRow pickRow
  rw [dite_eq_left h]
  exact N.row_agree h.choose_spec.1 h.choose_spec.2

end Net

def pairMean (f : Bit → ℝ) := (f 0 + f 1) / 2
def cube (f : H → ℝ) :=
  pairMean fun a => pairMean fun b => pairMean fun c => f (trip a b c)

theorem cube_const (x : ℝ) : cube (fun _ => x) = x := by unfold cube pairMean; ring

theorem cube_sum {ι : Type} (s : Finset ι) (f : ι → H → ℝ) :
    ∑ i ∈ s, cube (f i) = cube (fun z => ∑ i ∈ s, f i z) := by
  simp only [cube,pairMean,← sum_div,sum_add_distrib]

theorem cube_prod_one (s : Fin n) (f : Fin n → Bit → ℝ) (h : ∀ i, i ≠ s → f i 0 = f i 1) :
    ∏ i, pairMean (f i) = pairMean (fun a => ∏ i, f i a) := by
  let g := fun i => f i 1
  have e : ∏ i ∈ univ.erase s, f i 0 = ∏ i ∈ univ.erase s, g i :=
    prod_congr rfl fun i hi => h i (mem_erase.mp hi).1
  have e' : ∏ i ∈ univ.erase s, pairMean (f i) = ∏ i ∈ univ.erase s, g i := by
    refine prod_congr rfl fun i hi => ?_
    unfold pairMean g
    rw [h i (mem_erase.mp hi).1]
    ring
  rw [← prod_erase_mul _ _ (mem_univ s),e']
  unfold pairMean
  dsimp only
  rw [← prod_erase_mul _ (fun i => f i 0) (mem_univ s),
    ← prod_erase_mul _ (fun i => f i 1) (mem_univ s),e]
  unfold g
  ring

theorem cube_prod (src : Fin 3 → Fin n) (f : Fin n → H → ℝ)
    (h : ∀ i z w, (∀ k, src k = i → z k = w k) → f i z = f i w) :
    ∏ i, cube (f i) = cube (fun z => ∏ i, f i z) := by
  unfold cube
  rw [cube_prod_one (src 0)]
  · apply congrArg pairMean
    funext a
    rw [cube_prod_one (src 1)]
    · apply congrArg pairMean
      funext b
      rw [cube_prod_one (src 2)]
      intro i hi
      apply h
      intro k hk
      have e : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases e with rfl|rfl|rfl
      · rfl
      · rfl
      · exact (hi hk.symm).elim
    · intro i hi
      apply congrArg pairMean
      funext c
      apply h
      intro k hk
      have e : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases e with rfl|rfl|rfl
      · rfl
      · exact (hi hk.symm).elim
      · rfl
  · intro i hi
    apply congrArg pairMean
    funext b
    apply congrArg pairMean
    funext c
    apply h
    intro k hk
    have e : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases e with rfl|rfl|rfl
    · exact (hi hk.symm).elim
    · rfl
    · rfl

namespace Net
variable (N : Net G r p V)

def kernel : Kernel V := fun i v a => cube (fun z => N.localRow i v z a)

theorem good [∀ i, Fintype (V i)] : Good G N.kernel := by
  constructor
  · intro i x y h
    funext a
    apply congrArg cube
    funext z
    rw [N.local_congr h (fun _ _ => rfl)]
  · intro i w v
    have nn (f : Bit → ℝ) (h : ∀ a, 0 ≤ f a) : 0 ≤ pairMean f :=
      div_nonneg (add_nonneg (h 0) (h 1)) (by norm_num)
    unfold kernel cube
    apply nn
    intro a
    apply nn
    intro b
    apply nn
    intro c
    unfold localRow pickRow
    dsimp only
    split <;> exact N.row_nn _ _ _ _
  · intro i w
    unfold kernel
    rw [cube_sum,← cube_const 1]
    apply congrArg cube
    funext z
    unfold localRow pickRow
    split <;> exact N.row_norm _ _ _

end Net
end

/- Sum over the three random bits and project to the four roles.
For fixed bits the first disagreement with the canonical state has
zero weight, by acyclicity. At the canonical state the product reduces
to the four binary factors, including under intervention. -/
noncomputable section

variable {V : Fin n → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {p : Plan}

def projected (r : R → Fin n) (e : ∀ a, Bit ≃ V (r a)) (P : State V → ℝ) (x : Obs) :=
  ∑ v ∈ univ.filter (fun v => view r e v = x), P v

namespace Net

variable (N : Net G r p V)

def basePoint : State V := N.fill (fun _ => 1) (fun _ => 0)

def factor (d : Bool) (v : State V) (z : H) (i : Fin n) : ℝ :=
  if d = true ∧ i = r 0 then (if v i = N.basePoint i then 1 else 0)
  else N.localRow i v z (v i)

omit [∀ i, Fintype (V i)] in
theorem expand_mass (d : Bool) (v : State V) :
    mass N.kernel (r 0) N.basePoint d v = cube (fun z => ∏ i, N.factor d v z i) := by
  rw [← cube_prod N.src (fun i z => N.factor d v z i)]
  · refine prod_congr rfl fun i _ => ?_
    unfold factor
    by_cases h : d = true ∧ i = r 0
    · simp only [ite_eq_left h,cube_const]
    simp only [ite_eq_right h]
    rfl
  · intro i z w h
    unfold factor
    rw [N.local_congr (v := v) (v' := v) (fun _ _ => rfl) h]

omit [∀ i, Fintype (V i)] in
theorem off_zero (acy : Acyclic G) (d : Bool) (x : Obs) (z : H) (v : State V)
    (hv : view r N.enc v = x) (hne : v ≠ N.fill x z) :
    ∏ i, N.factor d v z i = 0 := by
  obtain ⟨rank,hr⟩ := acy
  let s := univ.filter fun i => v i ≠ N.fill x z i
  have hs : s.Nonempty := by
    by_contra h
    apply hne
    funext i
    by_contra ne
    exact h ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  obtain ⟨i,hi,hm⟩ := exists_min_image s rank hs
  have ne := (mem_filter.mp hi).2
  have pa : ∀ j ∈ G i, v j = N.fill x z j := by
    intro j e
    by_contra h
    exact (hr i j e).not_ge (hm j (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hid : Hidden r i := by
    rintro ⟨a,rfl⟩
    apply ne
    rw [fill_role]
    exact (N.enc a).symm_apply_eq.mp (congrFun hv a)
  apply prod_eq_zero (mem_univ i)
  unfold factor
  rw [ite_eq_right (fun q => hidden_ne hid 0 q.2),
      N.local_congr (z := z) (z' := z) pa (fun _ _ => rfl),N.local_fill,N.row_hidden x z hid]
  exact ite_eq_right ne

def roleWeight (p : Plan) (d : Bool) (x : Obs) (z : H) (a : R) : ℚ :=
  if d = true ∧ a = 0 then (if x a = 1 then 1 else 0) else table p x z a (x a)

omit [∀ i, Fintype (V i)] in
theorem on_weight (d : Bool) (x : Obs) (z : H) :
    ∏ i, N.factor d (N.fill x z) z i = ∏ a, (roleWeight p d x z a : ℝ) := by
  symm
  refine Fintype.prod_of_injective r N.inj _ _ ?_ ?_
  · intro i hi
    unfold factor
    rw [ite_eq_right (fun q => hidden_ne hi 0 q.2),local_fill,N.row_hidden x z hi]
    simp
  · intro a
    simp [factor,basePoint,roleWeight,N.inj.eq_iff,local_fill,row_role,fill_role]
    split_ifs <;> simp_all

theorem projected_eq (acy : Acyclic G) (d : Bool) :
    projected r N.enc (mass N.kernel (r 0) N.basePoint d) =
      fun x => (law p d x : ℝ) := by
  funext x
  simp only [projected,expand_mass]
  rw [cube_sum]
  have eq : (law p d x : ℝ) = cube (fun z => ∏ a, (roleWeight p d x z a : ℝ)) := by
    have h (a b c : Bit) :
        (∏ i, (roleWeight p d x (trip a b c) i : ℝ)) =
        ((if d then (if x 0 = 1 then (1:ℚ) else 0) else table p x (trip a b c) 0 (x 0)) *
          table p x (trip a b c) 1 (x 1) * table p x (trip a b c) 2 (x 2) *
          table p x (trip a b c) 3 (x 3) : ℚ) := by
      rw [← Rat.cast_prod, Fin.prod_univ_four]
      simp [roleWeight,show (1:R) ≠ 0 by decide,show (2:R) ≠ 0 by decide,show (3:R) ≠ 0 by decide]
    simp only [cube,pairMean,h,law,avg,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat]
  rw [eq]
  apply congrArg cube
  funext z
  rw [sum_eq_single_of_mem (N.fill x z) (mem_filter.mpr ⟨mem_univ _,N.view_fill _ _⟩)]
  · exact N.on_weight _ _ _
  · exact fun b hb hne => N.off_zero acy d x z b (mem_filter.mp hb).2 hne
end Net

attribute [local instance 2000] Fintype.decidableForallFintype

theorem marg_project (e : ∀ a, Bit ≃ V (r a)) (P : State V → ℝ) (s : Finset R) (v : State V) :
    marg P (s.image r) v =
      marg (V := fun _ => Bit) (projected r e P) s (view r e v) := by
  unfold marg
  rw [← sum_fiberwise _ (view r e) P]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  have eq (w : State V) (he : view r e w = x) :
      (∀ i ∈ s.image r, w i = v i) ↔ ∀ a ∈ s, x a = view r e v a := by
    subst x
    simp [view]
  split
  · next h =>
      unfold projected
      apply sum_congr _ (fun _ _ => rfl)
      ext w
      simp only [mem_filter,mem_univ,true_and]
      exact ⟨fun hw => hw.2,fun hw => ⟨(eq _ hw).mpr h,hw⟩⟩
  · next h =>
      exact sum_eq_zero fun w hw =>
        (h ((eq _ (mem_filter.mp hw).2).mp (mem_filter.mp (mem_filter.mp hw).1).2)).elim

theorem eval_project (inj : Function.Injective r) (e : ∀ a, Bit ≃ V (r a))
    (P : State V → ℝ) (f : Formula R) (v : State V) :
    (f.map r).eval P v =
      f.eval (V := fun _ => Bit) (projected r e P) (view r e v) := by
  induction f generalizing v with
  | prob a s =>
    simp only [Formula.map,Formula.eval_prob,cond,← marg_project e P,image_union,image_singleton]
  | mul _ _ h k => simp only [Formula.map, Formula.eval_mul,h,k]
  | div _ _ h k => simp only [Formula.map, Formula.eval_div,h,k]
  | sum s f ih =>
    simp only [Formula.map, Formula.eval_sum]
    refine sum_bij (fun w _ => view r e w) ?_ ?_ ?_ (fun w _ => ih w)
    · intro w hw
      refine mem_filter.mpr ⟨mem_univ _,fun a ha => ?_⟩
      unfold view
      rw [(mem_filter.mp hw).2 (r a) (by simp [inj.eq_iff,ha])]
    · intro w hw u hu he
      funext i
      by_cases h : i ∈ s.image r
      · obtain ⟨a,_,rfl⟩ := mem_image.mp h
        exact (e a).symm.injective (congrFun he a)
      exact ((mem_filter.mp hw).2 i h).trans ((mem_filter.mp hu).2 i h).symm
    · intro x hx
      let w := buildState (β := V) r (fun a => e a (x a)) (fun i _ => v i)
      have role (a) : w (r a) = e a (x a) := build_role inj _ _ _
      refine ⟨w,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · intro i hi
        by_cases h : i ∈ Set.range r
        · obtain ⟨a,rfl⟩ := h
          rw [role,(mem_filter.mp hx).2 a (fun ha => hi (mem_image_of_mem r ha))]
          simp [view]
        exact build_hidden (β := V) (r := r) (fun a => e a (x a)) (fun i _ => v i) h
      · funext a
        simp [view,role]

theorem net_invalid (N : Net G r p V) (acy : Acyclic G)
    (ne : F.eval (V := fun _ => Bit) (law p false) (fun _ => 1) ≠
      marg (V := fun _ => Bit) (law p true) {1} (fun _ => 1)) :
    ¬ Formula.Valid G V (F.map r) (r 0) (r 1) := by
  intro hv
  have pos : ∀ s : Finset R, ∀ w,
      marg (mass N.kernel (r 0) N.basePoint false) (s.image r) w ≠ 0 := by
    intro s w
    rw [marg_project N.enc,N.projected_eq acy]
    exact (marg_pos (V := fun _ => Bit) (fun z => (Rat.cast_pos.mpr (lawPos p z)).le)
      _ (Rat.cast_pos.mpr (lawPos p _))).ne'
  have q := validLimit N.good N.basePoint pos hv
  have im : ({1} : Finset R).image r = {r 1} := image_singleton _ _
  have vb : view r N.enc N.basePoint = fun _ => 1 := N.view_fill _ _
  rw [eval_project N.inj N.enc,← im,marg_project N.enc,N.projected_eq acy,
    N.projected_eq acy,vb,Formula.eval_cast,marg_cast] at q
  exact ne (Rat.cast_injective q)

theorem no_plan (acy : Acyclic G) (inj : Function.Injective r)
    (hv : Formula.ValidAll G (F.map r) (r 0) (r 1)) (edges : ∀ k, Has G r (p k))
    (ne : F.eval (V := fun _ => Bit) (law p false) (fun _ => 1) ≠
      marg (V := fun _ => Bit) (law p true) {1} (fun _ => 1)) : False := by
  classical
  have ex (k : Fin 3) : ∃ s, Supplies G r s (p k) := by
    have h := edges k
    cases he : p k with
    | skip => exact ⟨r 0,True.intro⟩
    | dir a b => rw [he] at h; exact ⟨r 0,h⟩
    | fork a b => rw [he] at h; exact h
  let card (i : Fin n) := if i ∈ Set.range r then Fintype.card Bit else Fintype.card Memory
  let N : Net G r p (fun i => Fin (card i)) :=
    { inj := inj
      enc := fun a => Fintype.equivFinOfCardEq (by
        exact (ite_eq_left (show r a ∈ Set.range r from ⟨a,rfl⟩)).symm)
      store := fun i hi => Fintype.equivFinOfCardEq (by exact (ite_eq_right hi).symm)
      src := fun k => (ex k).choose
      ok := fun k => (ex k).choose_spec }
  exact net_invalid N acy ne (hv card)

end

/- Exact rational discrepancies, checked in the kernel. The witnesses
use one, two or three inputs and the same binary table construction. -/
def choices (a b c : Wire) : Plan :=
  fun i => if i = 0 then a else if i = 1 then b else c

def Discrepancy (p : Plan) : Prop :=
  F.eval (V := fun _ => Bit) (law p false) (fun _ => 1) ≠
    marg (V := fun _ => Bit) (law p true) {1} (fun _ => 1)

instance (p : Plan) : Decidable (Discrepancy p) := by unfold Discrepancy; infer_instance

theorem test0 : Discrepancy (choices (dir 0 1) (skip) (skip)) := by decide +kernel
theorem test1 : Discrepancy (choices (dir 2 0) (dir 2 1) (skip)) := by decide +kernel
theorem test2 : Discrepancy (choices (dir 2 0) (dir 1 2) (skip)) := by decide +kernel
theorem test3 : Discrepancy (choices (dir 2 0) (fork 1 2) (skip)) := by decide +kernel
theorem test4 : Discrepancy (choices (fork 0 2) (dir 2 1) (skip)) := by decide +kernel
theorem test5 : Discrepancy (choices (fork 0 2) (dir 1 2) (skip)) := by decide +kernel
theorem test6 : Discrepancy (choices (fork 0 2) (fork 1 2) (skip)) := by decide +kernel
theorem test7 : Discrepancy (choices (dir 0 2) (dir 1 2) (skip)) := by decide +kernel
theorem test8 : Discrepancy (choices (dir 0 2) (fork 1 2) (skip)) := by decide +kernel
theorem test9 : Discrepancy (choices (dir 0 3) (dir 3 1) (skip)) := by decide +kernel
theorem test10 : Discrepancy (choices (dir 0 3) (dir 1 3) (skip)) := by decide +kernel
theorem test11 : Discrepancy (choices (dir 0 3) (fork 1 3) (skip)) := by decide +kernel
theorem test12 : Discrepancy (choices (fork 0 3) (dir 1 3) (skip)) := by decide +kernel
theorem test13 : Discrepancy (choices (fork 0 3) (fork 1 3) (skip)) := by decide +kernel
theorem test14 : Discrepancy (choices (dir 1 0) (dir 2 0) (skip)) := by decide +kernel
theorem test15 : Discrepancy (choices (dir 1 0) (fork 0 2) (skip)) := by decide +kernel
theorem test16 : Discrepancy (choices (dir 1 0) (dir 3 0) (skip)) := by decide +kernel
theorem test17 : Discrepancy (choices (dir 1 0) (fork 0 3) (skip)) := by decide +kernel
theorem test18 : Discrepancy (choices (dir 1 0) (dir 2 1) (skip)) := by decide +kernel
theorem test19 : Discrepancy (choices (dir 1 0) (dir 1 2) (skip)) := by decide +kernel
theorem test20 : Discrepancy (choices (dir 1 0) (fork 1 2) (skip)) := by decide +kernel
theorem test21 : Discrepancy (choices (dir 1 0) (dir 3 1) (skip)) := by decide +kernel
theorem test22 : Discrepancy (choices (dir 1 0) (dir 1 3) (skip)) := by decide +kernel
theorem test23 : Discrepancy (choices (dir 1 0) (fork 1 3) (skip)) := by decide +kernel
theorem test24 : Discrepancy (choices (fork 0 1) (dir 2 0) (skip)) := by decide +kernel
theorem test25 : Discrepancy (choices (fork 0 1) (dir 3 0) (skip)) := by decide +kernel
theorem test26 : Discrepancy (choices (fork 0 1) (fork 0 2) (skip)) := by decide +kernel
theorem test27 : Discrepancy (choices (fork 0 1) (fork 0 3) (skip)) := by decide +kernel
theorem test28 : Discrepancy (choices (fork 0 1) (dir 1 2) (skip)) := by decide +kernel
theorem test29 : Discrepancy (choices (fork 0 1) (dir 1 3) (skip)) := by decide +kernel
theorem test30 : Discrepancy (choices (dir 0 3) (dir 2 3) (dir 2 1)) := by decide +kernel
theorem test31 : Discrepancy (choices (dir 0 3) (dir 2 3) (dir 1 2)) := by decide +kernel
theorem test32 : Discrepancy (choices (dir 0 3) (dir 2 3) (fork 1 2)) := by decide +kernel
theorem test33 : Discrepancy (choices (dir 0 3) (fork 2 3) (dir 2 1)) := by decide +kernel
theorem test34 : Discrepancy (choices (dir 0 3) (fork 2 3) (dir 1 2)) := by decide +kernel
theorem test35 : Discrepancy (choices (dir 0 3) (fork 2 3) (fork 1 2)) := by decide +kernel
theorem test36 : Discrepancy (choices (fork 0 3) (dir 2 3) (dir 2 1)) := by decide +kernel
theorem test37 : Discrepancy (choices (fork 0 3) (dir 2 3) (dir 1 2)) := by decide +kernel
theorem test38 : Discrepancy (choices (fork 0 3) (dir 2 3) (fork 1 2)) := by decide +kernel
theorem test39 : Discrepancy (choices (fork 0 3) (fork 2 3) (dir 2 1)) := by decide +kernel
theorem test40 : Discrepancy (choices (fork 0 3) (fork 2 3) (dir 1 2)) := by decide +kernel
theorem test41 : Discrepancy (choices (fork 0 3) (fork 2 3) (fork 1 2)) := by decide +kernel
theorem test42 : Discrepancy (choices (dir 0 2) (dir 2 3) (dir 1 3)) := by decide +kernel
theorem test43 : Discrepancy (choices (dir 0 2) (dir 2 3) (fork 1 3)) := by decide +kernel
theorem test44 : Discrepancy (choices (dir 0 2) (fork 2 3) (dir 1 3)) := by decide +kernel
theorem test45 : Discrepancy (choices (dir 0 2) (fork 2 3) (fork 1 3)) := by decide +kernel
theorem test46 : Discrepancy (choices (dir 2 0) (dir 2 3) (dir 1 3)) := by decide +kernel
theorem test47 : Discrepancy (choices (dir 2 0) (dir 2 3) (fork 1 3)) := by decide +kernel
theorem test48 : Discrepancy (choices (dir 2 0) (fork 2 3) (dir 1 3)) := by decide +kernel
theorem test49 : Discrepancy (choices (dir 2 0) (fork 2 3) (fork 1 3)) := by decide +kernel
theorem test50 : Discrepancy (choices (fork 0 2) (dir 2 3) (dir 1 3)) := by decide +kernel
theorem test51 : Discrepancy (choices (fork 0 2) (dir 2 3) (fork 1 3)) := by decide +kernel
theorem test52 : Discrepancy (choices (fork 0 2) (fork 2 3) (dir 1 3)) := by decide +kernel
theorem test53 : Discrepancy (choices (fork 0 2) (fork 2 3) (fork 1 3)) := by decide +kernel
theorem test54 : Discrepancy (choices (dir 0 2) (dir 2 3) (dir 2 1)) := by decide +kernel
theorem test55 : Discrepancy (choices (dir 0 2) (dir 2 3) (dir 3 1)) := by decide +kernel
theorem test56 : Discrepancy (choices (dir 0 2) (dir 2 1) (dir 1 3)) := by decide +kernel
theorem test57 : Discrepancy (choices (dir 0 3) (dir 2 1) (dir 3 2)) := by decide +kernel

/- Combine the path exclusions. In hypothesis names, uppercase pairs
denote directed paths and lowercase pairs denote common sources. -/
theorem nilL : Lacks G r [] := by simp [Lacks]

theorem consL {e : Wire} {es : List Wire} (h : ¬ Has G r e) (t : Lacks G r es) :
    Lacks G r (e :: es) := by
  intro w m
  rcases List.mem_cons.mp m with rfl|m
  · exact h
  · exact t w m

-- Branch on path facts only. A discrepancy rules out the last missing
-- member of its pattern, and each branch closes by a separation certificate.
theorem necessary : Formula.Necessary F C := by
  intro n G acy r inj hv
  have reject {a b c : Wire} (test : Discrepancy (choices a b c))
      (ha : Has G r a) (hb : Has G r b) (hc : Has G r c) : False := by
    refine no_plan (p := choices a b c) acy inj hv ?_ test
    intro k
    have casesK : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases casesK with rfl|rfl|rfl
    · exact ha
    · exact hb
    · exact hc
  have hTY : ¬ Has G r (dir 0 1) := fun hTY => reject test0 hTY trivial trivial
  by_cases hYT : Has G r (dir 1 0)
  · have hYA : ¬ Has G r (dir 1 2) := fun hYA => reject test19 hYT hYA trivial
    have hYB : ¬ Has G r (dir 1 3) := fun hYB => reject test22 hYT hYB trivial
    have hAT : ¬ Has G r (dir 2 0) := fun hAT => reject test14 hYT hAT trivial
    have hAY : ¬ Has G r (dir 2 1) := fun hAY => reject test18 hYT hAY trivial
    have hBT : ¬ Has G r (dir 3 0) := fun hBT => reject test16 hYT hBT trivial
    have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test21 hYT hBY trivial
    have hta : ¬ Has G r (fork 0 2) := fun hta => reject test15 hYT hta trivial
    have htb : ¬ Has G r (fork 0 3) := fun htb => reject test17 hYT htb trivial
    have hya : ¬ Has G r (fork 1 2) := fun hya => reject test20 hYT hya trivial
    have hyb : ¬ Has G r (fork 1 3) := fun hyb => reject test23 hYT hyb trivial
    exact cover11 inj <| consL hTY <| consL hYA <| consL hYB <| consL hAT <| consL hAY <| consL hBT <| consL hBY <| consL hta <| consL htb <| consL hya <| consL hyb <| nilL
  by_cases hYB : Has G r (dir 1 3)
  · have hTB : ¬ Has G r (dir 0 3) := fun hTB => reject test10 hTB hYB trivial
    have hty : ¬ Has G r (fork 0 1) := fun hty => reject test29 hty hYB trivial
    have htb : ¬ Has G r (fork 0 3) := fun htb => reject test12 htb hYB trivial
    by_cases hTA : Has G r (dir 0 2)
    · have hYA : ¬ Has G r (dir 1 2) := fun hYA => reject test7 hTA hYA trivial
      have hAY : ¬ Has G r (dir 2 1) := fun hAY => reject test56 hTA hAY hYB
      have hAB : ¬ Has G r (dir 2 3) := fun hAB => reject test42 hTA hAB hYB
      have hya : ¬ Has G r (fork 1 2) := fun hya => reject test8 hTA hya trivial
      have hab : ¬ Has G r (fork 2 3) := fun hab => reject test44 hTA hab hYB
      exact cover8 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hAY <| consL hAB <| consL hty <| consL htb <| consL hya <| consL hab <| nilL
    by_cases hAT : Has G r (dir 2 0)
    · have hYA : ¬ Has G r (dir 1 2) := fun hYA => reject test2 hAT hYA trivial
      have hAY : ¬ Has G r (dir 2 1) := fun hAY => reject test1 hAT hAY trivial
      have hAB : ¬ Has G r (dir 2 3) := fun hAB => reject test46 hAT hAB hYB
      have hya : ¬ Has G r (fork 1 2) := fun hya => reject test3 hAT hya trivial
      have hab : ¬ Has G r (fork 2 3) := fun hab => reject test48 hAT hab hYB
      exact cover8 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hAY <| consL hAB <| consL hty <| consL htb <| consL hya <| consL hab <| nilL
    by_cases hta : Has G r (fork 0 2)
    · have hYA : ¬ Has G r (dir 1 2) := fun hYA => reject test5 hta hYA trivial
      have hAY : ¬ Has G r (dir 2 1) := fun hAY => reject test4 hta hAY trivial
      have hAB : ¬ Has G r (dir 2 3) := fun hAB => reject test50 hta hAB hYB
      have hya : ¬ Has G r (fork 1 2) := fun hya => reject test6 hta hya trivial
      have hab : ¬ Has G r (fork 2 3) := fun hab => reject test52 hta hab hYB
      exact cover8 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hAY <| consL hAB <| consL hty <| consL htb <| consL hya <| consL hab <| nilL
    exact cover2 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hAT <| consL hty <| consL hta <| consL htb <| nilL
  by_cases hYA : Has G r (dir 1 2)
  · have hTA : ¬ Has G r (dir 0 2) := fun hTA => reject test7 hTA hYA trivial
    have hAT : ¬ Has G r (dir 2 0) := fun hAT => reject test2 hAT hYA trivial
    have hty : ¬ Has G r (fork 0 1) := fun hty => reject test28 hty hYA trivial
    have hta : ¬ Has G r (fork 0 2) := fun hta => reject test5 hta hYA trivial
    by_cases hTB : Has G r (dir 0 3)
    · have hAB : ¬ Has G r (dir 2 3) := fun hAB => reject test31 hTB hAB hYA
      have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test9 hTB hBY trivial
      have hyb : ¬ Has G r (fork 1 3) := fun hyb => reject test11 hTB hyb trivial
      have hab : ¬ Has G r (fork 2 3) := fun hab => reject test34 hTB hab hYA
      by_cases hAY : Has G r (dir 2 1)
      · have hBA : ¬ Has G r (dir 3 2) := fun hBA => reject test57 hTB hAY hBA
        exact cover3 inj <| consL hTY <| consL hTA <| consL hYT <| consL hYB <| consL hAT <| consL hAB <| consL hBY <| consL hBA <| consL hty <| consL hta <| consL hyb <| consL hab <| nilL
      exact cover4 inj <| consL hTY <| consL hTA <| consL hYT <| consL hYB <| consL hAT <| consL hAY <| consL hAB <| consL hBY <| consL hty <| consL hta <| consL hyb <| consL hab <| nilL
    by_cases htb : Has G r (fork 0 3)
    · have hAB : ¬ Has G r (dir 2 3) := fun hAB => reject test37 htb hAB hYA
      have hyb : ¬ Has G r (fork 1 3) := fun hyb => reject test13 htb hyb trivial
      have hab : ¬ Has G r (fork 2 3) := fun hab => reject test40 htb hab hYA
      exact cover1 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hYB <| consL hAT <| consL hAB <| consL hty <| consL hta <| consL hyb <| consL hab <| nilL
    exact cover2 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hAT <| consL hty <| consL hta <| consL htb <| nilL
  by_cases hAT : Has G r (dir 2 0)
  · have hAY : ¬ Has G r (dir 2 1) := fun hAY => reject test1 hAT hAY trivial
    have hty : ¬ Has G r (fork 0 1) := fun hty => reject test24 hty hAT trivial
    have hya : ¬ Has G r (fork 1 2) := fun hya => reject test3 hAT hya trivial
    by_cases hyb : Has G r (fork 1 3)
    · have hTB : ¬ Has G r (dir 0 3) := fun hTB => reject test11 hTB hyb trivial
      have hAB : ¬ Has G r (dir 2 3) := fun hAB => reject test47 hAT hAB hyb
      have htb : ¬ Has G r (fork 0 3) := fun htb => reject test13 htb hyb trivial
      have hab : ¬ Has G r (fork 2 3) := fun hab => reject test49 hAT hab hyb
      exact cover8 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hAY <| consL hAB <| consL hty <| consL htb <| consL hya <| consL hab <| nilL
    by_cases hTB : Has G r (dir 0 3)
    · have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test9 hTB hBY trivial
      exact cover10 inj <| consL hTY <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hBY <| consL hty <| consL hya <| consL hyb <| nilL
    by_cases hAB : Has G r (dir 2 3)
    · by_cases hTA : Has G r (dir 0 2)
      · have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test55 hTA hAB hBY
        exact cover10 inj <| consL hTY <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hBY <| consL hty <| consL hya <| consL hyb <| nilL
      exact cover7 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hty <| consL hya <| consL hyb <| nilL
    exact cover9 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hAB <| consL hty <| consL hya <| consL hyb <| nilL
  by_cases hta : Has G r (fork 0 2)
  · have hAY : ¬ Has G r (dir 2 1) := fun hAY => reject test4 hta hAY trivial
    have hty : ¬ Has G r (fork 0 1) := fun hty => reject test26 hty hta trivial
    have hya : ¬ Has G r (fork 1 2) := fun hya => reject test6 hta hya trivial
    by_cases hyb : Has G r (fork 1 3)
    · have hTB : ¬ Has G r (dir 0 3) := fun hTB => reject test11 hTB hyb trivial
      have hAB : ¬ Has G r (dir 2 3) := fun hAB => reject test51 hta hAB hyb
      have htb : ¬ Has G r (fork 0 3) := fun htb => reject test13 htb hyb trivial
      have hab : ¬ Has G r (fork 2 3) := fun hab => reject test53 hta hab hyb
      exact cover8 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hAY <| consL hAB <| consL hty <| consL htb <| consL hya <| consL hab <| nilL
    by_cases hTB : Has G r (dir 0 3)
    · have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test9 hTB hBY trivial
      exact cover10 inj <| consL hTY <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hBY <| consL hty <| consL hya <| consL hyb <| nilL
    by_cases hAB : Has G r (dir 2 3)
    · by_cases hTA : Has G r (dir 0 2)
      · have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test55 hTA hAB hBY
        exact cover10 inj <| consL hTY <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hBY <| consL hty <| consL hya <| consL hyb <| nilL
      exact cover7 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hty <| consL hya <| consL hyb <| nilL
    exact cover9 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hAB <| consL hty <| consL hya <| consL hyb <| nilL
  by_cases hyb : Has G r (fork 1 3)
  · have hTB : ¬ Has G r (dir 0 3) := fun hTB => reject test11 hTB hyb trivial
    have htb : ¬ Has G r (fork 0 3) := fun htb => reject test13 htb hyb trivial
    by_cases hTA : Has G r (dir 0 2)
    · have hAB : ¬ Has G r (dir 2 3) := fun hAB => reject test43 hTA hAB hyb
      have hya : ¬ Has G r (fork 1 2) := fun hya => reject test8 hTA hya trivial
      have hab : ¬ Has G r (fork 2 3) := fun hab => reject test45 hTA hab hyb
      by_cases hty : Has G r (fork 0 1)
      · have hBT : ¬ Has G r (dir 3 0) := fun hBT => reject test25 hty hBT trivial
        exact cover16 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hAB <| consL hBT <| consL hta <| consL htb <| consL hya <| consL hab <| nilL
      exact cover12 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hAB <| consL hty <| consL hta <| consL htb <| consL hya <| consL hab <| nilL
    by_cases hty : Has G r (fork 0 1)
    · have hBT : ¬ Has G r (dir 3 0) := fun hBT => reject test25 hty hBT trivial
      exact cover0 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hBT <| consL hta <| consL htb <| nilL
    exact cover2 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hAT <| consL hty <| consL hta <| consL htb <| nilL
  by_cases hAB : Has G r (dir 2 3)
  · by_cases hTA : Has G r (dir 0 2)
    · have hAY : ¬ Has G r (dir 2 1) := fun hAY => reject test54 hTA hAB hAY
      have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test55 hTA hAB hBY
      have hya : ¬ Has G r (fork 1 2) := fun hya => reject test8 hTA hya trivial
      by_cases hty : Has G r (fork 0 1)
      · have hBT : ¬ Has G r (dir 3 0) := fun hBT => reject test25 hty hBT trivial
        have htb : ¬ Has G r (fork 0 3) := fun htb => reject test27 hty htb trivial
        exact cover11 inj <| consL hTY <| consL hYA <| consL hYB <| consL hAT <| consL hAY <| consL hBT <| consL hBY <| consL hta <| consL htb <| consL hya <| consL hyb <| nilL
      exact cover10 inj <| consL hTY <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hBY <| consL hty <| consL hya <| consL hyb <| nilL
    by_cases hTB : Has G r (dir 0 3)
    · have hAY : ¬ Has G r (dir 2 1) := fun hAY => reject test30 hTB hAB hAY
      have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test9 hTB hBY trivial
      have hya : ¬ Has G r (fork 1 2) := fun hya => reject test32 hTB hAB hya
      by_cases hty : Has G r (fork 0 1)
      · have hBT : ¬ Has G r (dir 3 0) := fun hBT => reject test25 hty hBT trivial
        have htb : ¬ Has G r (fork 0 3) := fun htb => reject test27 hty htb trivial
        exact cover11 inj <| consL hTY <| consL hYA <| consL hYB <| consL hAT <| consL hAY <| consL hBT <| consL hBY <| consL hta <| consL htb <| consL hya <| consL hyb <| nilL
      exact cover10 inj <| consL hTY <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hBY <| consL hty <| consL hya <| consL hyb <| nilL
    by_cases htb : Has G r (fork 0 3)
    · have hAY : ¬ Has G r (dir 2 1) := fun hAY => reject test36 htb hAB hAY
      have hty : ¬ Has G r (fork 0 1) := fun hty => reject test27 hty htb trivial
      have hya : ¬ Has G r (fork 1 2) := fun hya => reject test38 htb hAB hya
      exact cover7 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hty <| consL hya <| consL hyb <| nilL
    by_cases hty : Has G r (fork 0 1)
    · have hBT : ¬ Has G r (dir 3 0) := fun hBT => reject test25 hty hBT trivial
      exact cover0 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hBT <| consL hta <| consL htb <| nilL
    exact cover2 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hAT <| consL hty <| consL hta <| consL htb <| nilL
  by_cases hty : Has G r (fork 0 1)
  · have hBT : ¬ Has G r (dir 3 0) := fun hBT => reject test25 hty hBT trivial
    have htb : ¬ Has G r (fork 0 3) := fun htb => reject test27 hty htb trivial
    by_cases hya : Has G r (fork 1 2)
    · have hTA : ¬ Has G r (dir 0 2) := fun hTA => reject test8 hTA hya trivial
      by_cases hTB : Has G r (dir 0 3)
      · have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test9 hTB hBY trivial
        have hab : ¬ Has G r (fork 2 3) := fun hab => reject test35 hTB hab hya
        by_cases hAY : Has G r (dir 2 1)
        · have hBA : ¬ Has G r (dir 3 2) := fun hBA => reject test57 hTB hAY hBA
          exact cover5 inj <| consL hTY <| consL hTA <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hAB <| consL hBT <| consL hBY <| consL hBA <| consL hta <| consL htb <| consL hyb <| consL hab <| nilL
        exact cover6 inj <| consL hTY <| consL hTA <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hAY <| consL hAB <| consL hBT <| consL hBY <| consL hta <| consL htb <| consL hyb <| consL hab <| nilL
      exact cover0 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hBT <| consL hta <| consL htb <| nilL
    by_cases hTB : Has G r (dir 0 3)
    · have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test9 hTB hBY trivial
      by_cases hAY : Has G r (dir 2 1)
      · have hBA : ¬ Has G r (dir 3 2) := fun hBA => reject test57 hTB hAY hBA
        have hab : ¬ Has G r (fork 2 3) := fun hab => reject test33 hTB hab hAY
        exact cover18 inj <| consL hTY <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hAB <| consL hBT <| consL hBY <| consL hBA <| consL hta <| consL htb <| consL hya <| consL hyb <| consL hab <| nilL
      exact cover11 inj <| consL hTY <| consL hYA <| consL hYB <| consL hAT <| consL hAY <| consL hBT <| consL hBY <| consL hta <| consL htb <| consL hya <| consL hyb <| nilL
    exact cover15 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hAB <| consL hBT <| consL hta <| consL htb <| consL hya <| consL hyb <| nilL
  by_cases hya : Has G r (fork 1 2)
  · have hTA : ¬ Has G r (dir 0 2) := fun hTA => reject test8 hTA hya trivial
    by_cases hab : Has G r (fork 2 3)
    · have hTB : ¬ Has G r (dir 0 3) := fun hTB => reject test35 hTB hab hya
      have htb : ¬ Has G r (fork 0 3) := fun htb => reject test41 htb hab hya
      exact cover2 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hAT <| consL hty <| consL hta <| consL htb <| nilL
    by_cases hTB : Has G r (dir 0 3)
    · have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test9 hTB hBY trivial
      by_cases hAY : Has G r (dir 2 1)
      · have hBA : ¬ Has G r (dir 3 2) := fun hBA => reject test57 hTB hAY hBA
        exact cover3 inj <| consL hTY <| consL hTA <| consL hYT <| consL hYB <| consL hAT <| consL hAB <| consL hBY <| consL hBA <| consL hty <| consL hta <| consL hyb <| consL hab <| nilL
      exact cover4 inj <| consL hTY <| consL hTA <| consL hYT <| consL hYB <| consL hAT <| consL hAY <| consL hAB <| consL hBY <| consL hty <| consL hta <| consL hyb <| consL hab <| nilL
    exact cover1 inj <| consL hTY <| consL hTA <| consL hTB <| consL hYT <| consL hYB <| consL hAT <| consL hAB <| consL hty <| consL hta <| consL hyb <| consL hab <| nilL
  by_cases hTB : Has G r (dir 0 3)
  · have hBY : ¬ Has G r (dir 3 1) := fun hBY => reject test9 hTB hBY trivial
    by_cases hAY : Has G r (dir 2 1)
    · have hBA : ¬ Has G r (dir 3 2) := fun hBA => reject test57 hTB hAY hBA
      have hab : ¬ Has G r (fork 2 3) := fun hab => reject test33 hTB hab hAY
      exact cover17 inj <| consL hTY <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hAB <| consL hBY <| consL hBA <| consL hty <| consL hta <| consL hya <| consL hyb <| consL hab <| nilL
    exact cover10 inj <| consL hTY <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hBY <| consL hty <| consL hya <| consL hyb <| nilL
  by_cases htb : Has G r (fork 0 3)
  · by_cases hab : Has G r (fork 2 3)
    · have hAY : ¬ Has G r (dir 2 1) := fun hAY => reject test39 htb hab hAY
      exact cover9 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAY <| consL hAB <| consL hty <| consL hya <| consL hyb <| nilL
    exact cover13 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hAB <| consL hty <| consL hta <| consL hya <| consL hyb <| consL hab <| nilL
  exact cover14 inj <| consL hTY <| consL hTB <| consL hYT <| consL hYA <| consL hYB <| consL hAT <| consL hAB <| consL hty <| consL hta <| consL htb <| consL hya <| consL hyb <| nilL

end IdTheory.Discovered.Shape20

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape20.F IdTheory.Discovered.Shape20.C :=
  IdTheory.Discovered.Shape20.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape20.F IdTheory.Discovered.Shape20.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape20.necessary

#print axioms IdTheory.Discovered.Shape20.necessary
