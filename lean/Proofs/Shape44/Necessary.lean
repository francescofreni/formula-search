import IdTheory
import IdTheory.Formula

namespace IdTheory.Discovered.Shape44

open IdTheory Finset

/-- The shape: (sum_{a, b} P(a | b) P(b | t) (sum_{t} P(t | a) P(y | a, b, t))). -/
def F : Formula (Fin 4) := (.sum {2, 3} (.mul (.prob 2 {3}) (.mul (.prob 3 {0}) (.sum {0} (.mul (.prob 0 {2}) (.prob 1 {0, 2, 3}))))))

/-- The criterion: ((¬(T ∈ An(Y) in G) ∧ (((({T} ⊥ {B} | {A} in G) ∨ ({T} ⊥ {Y} | {A, B} in G)) ∧ (({T} ⊥ {B} | {} in G) ∨ ({Y} ⊥ {B} | {} in G))) ∨ (({Y} ⊥ {B} | {T, A} in G) ∧ (({Y} ⊥ {A} | {} in G) ∨ ({A} ⊥ {B} | {} in G) ∨ ({T} ⊥ {B} | {} in G))))) ∨ (({T} ⊥ {Y} | {} in G[under T]) ∧ ({T} ⊥ {Y} | {B} in G) ∧ ({T} ⊥ {Y} | {A, B} in G)) ∨ (({T} ⊥ {B} | {} in G[under T]) ∧ ({B} ⊥ {Y} | {T} in G[bar T; under B]) ∧ ({T} ⊥ {Y} | {B} in G[bar T,B]) ∧ (({A} ⊥ {B} | {} in G) ∨ ({A} ⊥ {Y} | {B} in G[bar B])) ∧ ({B} ⊥ {T, A} | {} in G[bar B]) ∧ ({B} ⊥ {Y} | {T, A} in G[under B]))). -/
def C : Crit 4 := (.or (.and (.not (.anc ⟨[], []⟩ 0 1)) (.or (.and (.or (.dsep ⟨[], []⟩ [0] [3] [2]) (.dsep ⟨[], []⟩ [0] [1] [2, 3])) (.or (.dsep ⟨[], []⟩ [0] [3] []) (.dsep ⟨[], []⟩ [1] [3] []))) (.and (.dsep ⟨[], []⟩ [1] [3] [0, 2]) (.or (.dsep ⟨[], []⟩ [1] [2] []) (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[], []⟩ [0] [3] [])))))) (.or (.and (.dsep ⟨[], [0]⟩ [0] [1] []) (.and (.dsep ⟨[], []⟩ [0] [1] [3]) (.dsep ⟨[], []⟩ [0] [1] [2, 3]))) (.and (.dsep ⟨[], [0]⟩ [0] [3] []) (.and (.dsep ⟨[0], [3]⟩ [3] [1] [0]) (.and (.dsep ⟨[0, 3], []⟩ [0] [1] [3]) (.and (.or (.dsep ⟨[], []⟩ [2] [3] []) (.dsep ⟨[3], []⟩ [2] [1] [3])) (.and (.dsep ⟨[3], []⟩ [3] [0, 2] []) (.dsep ⟨[], [3]⟩ [3] [1] [0, 2]))))))))
/-
All path predicates below concern the given DAG. D records a directed path
whose interior avoids the four roles. H records two such paths starting
at the same extra node. Extra nodes may be observed or latent.

There are two directions to the argument. Upper bounds on D and H let us
prove individual separations by coloring the ancestral moral graph.
Lower bounds on D and H let us transmit binary signals and violate the
proposed equality. The last step combines these implications in
propositional logic, using the ranking to exclude a directed cycle.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
noncomputable section
abbrev R := Fin 4
structure Net (n : ℕ) where
  G : Graph (Fin n)
  r : R → Fin n
  inj : Function.Injective r
  rank : Fin n → ℕ
  lt : ∀ i, ∀ j ∈ G i, rank j < rank i

namespace Net
variable {n : ℕ} (N : Net n)

def Hidden (v : Fin n) := ∀ a, v ≠ N.r a

inductive Link : Fin n → Fin n → Prop
  | edge {i j} : i ∈ N.G j → Link i j
  | more {i j k} : Link i j → N.Hidden j → j ∈ N.G k → Link i k

theorem prepend {i j k} (e : i ∈ N.G j) (h : N.Hidden j) (w : N.Link j k) :
    N.Link i k := by
  induction w with
  | edge g => exact .more (.edge e) h g
  | more _ hh g ih => exact .more ih hh g

theorem earlier {i j} (w : N.Link i j) : N.rank i < N.rank j := by
  induction w with
  | edge e => exact N.lt _ _ e
  | more _ _ g ih => exact lt_trans ih (N.lt _ _ g)

def D (i j : R) := N.Link (N.r i) (N.r j)
def H (i j : R) := ∃ v, N.Hidden v ∧ N.Link v (N.r i) ∧ N.Link v (N.r j)

theorem atRole (a : R) (l : List R) : N.r a ∈ roleSet N.r l ↔ a ∈ l := by
  simp [roleSet, N.inj.eq_iff]

theorem inRoles {v : Fin n} {l : List R} (h : v ∈ roleSet N.r l) :
    ∃ a ∈ l, N.r a = v := by simpa [roleSet] using h

-- A colored family represents a node and its unconditioned parents.
structure Bounds (d h : R → R → Bool) : Prop where
  dir : ∀ i j, N.D i j → d i j = true
  hid : ∀ i j, N.H i j → h i j = true

def Both (d h : R → R → Bool) (m : Mut 4) (s : List R) (c : R → ℕ) (i j : R) :=
    (d i j = true → i ∉ m.under → c i ≠ 0 ∧ (i ∉ s → c i = c j)) ∧
    (h i j = true → i ∉ m.bar → c i ≠ 0 → c i = c j)
instance (d h : R → R → Bool) (m : Mut 4) (s : List R) (c : R → ℕ) (i j : R) :
    Decidable (Both d h m s c i j) := by
  unfold Both
  exact @instDecidableAnd _ _ (by infer_instance) (by infer_instance)

def CheckCol (d h : R → R → Bool) (m : Mut 4) (s : List R) (c : R → ℕ) :=
  ∀ i j : R, c j ≠ 0 → j ∉ m.bar → Both d h m s c i j

instance (d h : R → R → Bool) (m : Mut 4) (s : List R) (c : R → ℕ) :
    Decidable (CheckCol d h m s c) := by
  unfold CheckCol
  exact @Nat.decidableForallFin _ _ fun i =>
    @Nat.decidableForallFin _ _ fun j => by infer_instance

-- Zero marks roles outside the chosen ancestral superset. A nonzero
-- role tags itself and all extra nodes that can feed it. The checks
-- ensure that every tag of a given extra node has the same color.
def Tag (m : Mut 4) (c : R → ℕ) (v : Fin n) (i : R) :=
  c i ≠ 0 ∧ (v = N.r i ∨ (N.Hidden v ∧ i ∉ m.bar ∧ N.Link v (N.r i)))

variable {d h : R → R → Bool} {m : Mut 4} {s : List R} {c : R → ℕ}

theorem tag_role {i a : R} (t : N.Tag m c (N.r a) i) : a = i :=
  t.2.elim (fun e => N.inj e) (fun e => False.elim (e.1 a rfl))

theorem tag_unique (b : N.Bounds d h) (ck : CheckCol d h m s c)
    {v i j} (ti : N.Tag m c v i) (tj : N.Tag m c v j) : c i = c j := by
  rcases ti with ⟨ci, rfl | ⟨hi, mi, wi⟩⟩
  · rw [N.tag_role tj]
  rcases tj with ⟨cj, e | ⟨_, mj, wj⟩⟩
  · exact (hi _ e).elim
  exact (ck i j cj mj).2 (b.hid i j ⟨v,hi,wi,wj⟩) mi ci

theorem parent_tag (b : N.Bounds d h) (ck : CheckCol d h m s c)
    {v u j} (t : N.Tag m c v j) (e : u ∈ m.graph N.G N.r v) :
    ∃ i, N.Tag m c u i ∧ (u ∉ roleSet N.r s → c i = c j) := by
  obtain ⟨e, hu⟩ := mem_sdiff.mp e
  change u ∈ (if v ∈ roleSet N.r m.bar then ∅ else N.G v) at e
  split at e
  · simp at e
  rename_i hv
  have w : j ∉ m.bar ∧ N.Link u (N.r j) := by
    rcases t.2 with eq | ⟨hh,hj,ww⟩
    · subst v
      exact ⟨fun hj => hv ((N.atRole j _).mpr hj), .edge e⟩
    · exact ⟨hj,N.prepend e hh ww⟩
  by_cases h0 : N.Hidden u
  · exact ⟨j,⟨t.1,.inr ⟨h0,w⟩⟩,fun _ => rfl⟩
  unfold Hidden at h0
  push Not at h0
  obtain ⟨i,rfl⟩ := h0
  have cc := (ck i j t.1 w.1).1 (b.dir i j w.2)
    (fun hi => hu ((N.atRole i _).mpr hi))
  exact ⟨i,⟨cc.1,.inl rfl⟩,fun hi => cc.2 (fun he => hi ((N.atRole i _).mpr he))⟩

theorem tags (b : N.Bounds d h) (ck : CheckCol d h m s c)
    (U : Finset (Fin n)) (start : ∀ v ∈ U, ∃ i, N.Tag m c v i) :
    ∀ v ∈ ancestors (m.graph N.G N.r) U, ∃ i, N.Tag m c v i := by
  unfold ancestors
  generalize Fintype.card (Fin n) = k
  induction k with
  | zero => exact start
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro v hv
    unfold addParents at hv
    simp only [mem_union,mem_filter] at hv
    rcases hv with ht | ht
    · exact ih _ ht
    obtain ⟨u,hu,e⟩ := ht.2
    obtain ⟨j,t⟩ := ih u hu
    obtain ⟨i,tt,_⟩ := N.parent_tag b ck t e
    exact ⟨i,tt⟩

-- Induct first over closure under parents, then over moral reachability.
-- Two unconditioned parents have the same color via their common child,
-- even if that child is conditioned on.
theorem cutDir (b : N.Bounds d h) (ck : CheckCol d h m s c)
    {x y : List R} {l r : ℕ} (hl : l ≠ 0) (hr : r ≠ 0) (hne : l ≠ r)
    (hx : ∀ i ∈ x, c i = l) (hy : ∀ i ∈ y, c i = r) (hs : ∀ i ∈ s, c i ≠ 0) :
    DSepDir (m.graph N.G N.r) (roleSet N.r x) (roleSet N.r y) (roleSet N.r s) := by
  let X := roleSet N.r x
  let Y := roleSet N.r y
  let Z := roleSet N.r s
  let G := m.graph N.G N.r
  let A := ancestors G (X ∪ Y ∪ Z)
  have ta : ∀ v ∈ A, ∃ i, N.Tag m c v i := by
    apply N.tags b ck
    intro v hv
    rcases mem_union.mp hv with hu | hu
    · rcases mem_union.mp hu with hh | hh
      · obtain ⟨i,hi,rfl⟩ := N.inRoles hh
        exact ⟨i, (hx _ hi).symm ▸ hl, Or.inl rfl⟩
      · obtain ⟨i,hi,rfl⟩ := N.inRoles hh
        exact ⟨i, (hy _ hi).symm ▸ hr, Or.inl rfl⟩
    · obtain ⟨i,hi,rfl⟩ := N.inRoles hu
      exact ⟨i, hs _ hi, Or.inl rfl⟩
  have eq : ∀ {v u i j}, N.Tag m c v i → N.Tag m c u j → u ∈ G v → u ∉ Z → c j = c i := by
    intro v u i j ti tj e hz
    obtain ⟨k,tk,f⟩ := N.parent_tag b ck ti e
    exact (N.tag_unique b ck tj tk).trans (f hz)
  have loop : ∀ k : ℕ, ∀ v ∈ (addNeighbours G A Z)^[k] (X \ Z),
      v ∉ Z ∧ ∃ i, N.Tag m c v i ∧ c i = l := by
    intro k
    induction k with
    | zero =>
      intro v hv
      obtain ⟨ha,hz⟩ := mem_sdiff.mp hv
      obtain ⟨i,hi,rfl⟩ := N.inRoles ha
      exact ⟨hz,i,⟨(hx _ hi).symm ▸ hl,.inl rfl⟩,hx _ hi⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      intro v hv
      unfold addNeighbours at hv
      simp only [mem_union,mem_filter] at hv
      rcases hv with hh | hh
      · exact ih v hh
      obtain ⟨hz,u,hu,_,ha,adj⟩ := hh.2
      obtain ⟨hzu,j,tj,f⟩ := ih u hu
      obtain ⟨i,ti⟩ := ta v ha
      refine ⟨hz,i,ti,Eq.trans ?_ f⟩
      rcases adj with e | e | ⟨w,hw,ew,ev⟩
      · exact eq tj ti e hz
      · exact (eq ti tj e hzu).symm
      · obtain ⟨k,tk⟩ := ta w hw
        exact (eq tk ti ev hz).trans (eq tk tj ew hzu).symm
  apply disjoint_left.mpr
  intro v hv hyz
  obtain ⟨_,i,t,ci⟩ := loop _ v hv
  obtain ⟨j,hj,rfl⟩ := N.inRoles (mem_sdiff.mp hyz).1
  exact hne (ci.symm.trans ((congrArg c (N.tag_role t).symm).trans (hy j hj)))

theorem cut (b : N.Bounds d h) (m : Mut 4) (x y s : List R) (c : R → ℕ)
    (ck : CheckCol d h m s c)
    (hx : ∀ i ∈ x, c i = 1) (hy : ∀ i ∈ y, c i = 2) (hs : ∀ i ∈ s, c i ≠ 0) :
    Crit.Holds N.G N.r (.dsep m x y s) :=
  ⟨N.cutDir b ck (by decide : 1 ≠ 0) (by decide : 2 ≠ 0) (by decide) hx hy hs,
   N.cutDir b ck (by decide : 2 ≠ 0) (by decide : 1 ≠ 0) (by decide) hy hx hs⟩

theorem noAnc (b : N.Bounds d h) (c : R → ℕ)
    (ck : CheckCol d h ⟨[],[]⟩ [] c) (hx : c 0 = 0) (hy : c 1 ≠ 0) :
    Crit.Holds N.G N.r (.not (.anc ⟨[],[]⟩ 0 1)) := by
  intro ha
  obtain ⟨i,t⟩ := N.tags b ck {N.r 1} (by
    intro v hv
    exact ⟨1,hy,.inl (mem_singleton.mp hv)⟩) _ ha
  exact t.1 ((congrArg c (N.tag_role t)).symm.trans hx)

section

abbrev W := R → Bool
abbrev U (k : ℕ) := Fin k → Bool
variable {k : ℕ}

-- At each role a positive binary table has denominator 32. The k bits
-- in U are independent and fair. Uses assigns each bit a source in the
-- original DAG and restricts each table to signals that can reach it.
structure Table (k : ℕ) where
  p : R → W → U k → Bool → ℕ
  pos : ∀ a w u v, 0 < p a w u v
  norm : ∀ a w u, p a w u true + p a w u false = 32

structure Uses (P : Table k) where
  src : Fin k → Fin n
  hid : ∀ j, N.Hidden (src j)
  loc : ∀ a w l w' l', (∀ i, N.D i a → w i = w' i) →
    (∀ j, N.Link (src j) (N.r a) → l j = l' j) → P.p a w l = P.p a w' l'

-- Extra nodes store precisely the information that can reach them.
def card (k : ℕ) (i : Fin n) : ℕ := by
  classical
  exact if N.Hidden i then Fintype.card (W × U k) else Fintype.card Bool

abbrev V (k : ℕ) (i : Fin n) := Fin (N.card k i)
abbrev X (k : ℕ) := ∀ i, N.V k i

def small (k : ℕ) (i) (hi : ¬ N.Hidden i) : N.V k i ≃ Bool :=
  (Fin.castOrderIso (by simp [card,hi] : N.card k i = Fintype.card Bool)).toEquiv.trans
    (Fintype.equivFin Bool).symm
def large (k : ℕ) (i) (hi : N.Hidden i) : N.V k i ≃ W × U k :=
  (Fin.castOrderIso (by simp [card,hi] : N.card k i = Fintype.card (W × U k))).toEquiv.trans
    (Fintype.equivFin _).symm

theorem visible (a) : ¬ N.Hidden (N.r a) := fun h => h a rfl

def bit (k : ℕ) (a : R) := N.small k (N.r a) (N.visible a)

def obs (x : N.X k) : W := fun i => N.bit k i (x (N.r i))

variable {P : Table k} (L : N.Uses P)
def world (w : W) (u : U k) : N.X k := by
  classical
  exact fun i =>
    if hi : N.Hidden i then
      (N.large k i hi).symm
        (fun a => if N.Link (N.r a) i then w a else false,
         fun j => if L.src j = i ∨ N.Link (L.src j) i then u j else false)
    else (N.small k i hi).symm (w (Classical.choose (not_forall_not.mp hi)))

theorem wr (w : W) (l : U k) (a : R) :
    N.world L w l (N.r a) = (N.bit k a).symm (w a) := by
  unfold world
  rw [dite_eq_right (N.visible a)]
  congr 1
  exact congrArg w (N.inj (Classical.choose_spec (not_forall_not.mp (N.visible a))).symm)

@[simp] theorem ow (w : W) (l : U k) : N.obs (N.world L w l) = w := by
  funext i
  simp [obs,N.wr]

-- The source itself must also transmit its fresh bit.

abbrev Seed (i : Fin n) := {j // L.src j = i} → Bool

def splitU : U k ≃ (∀ i, N.Seed L i) where
  toFun u _ j := u j.val
  invFun f j := f (L.src j) ⟨j,rfl⟩
  left_inv _ := rfl
  right_inv f := by
    funext i j
    rcases j with ⟨j,rfl⟩
    rfl

def row (i : Fin n) (w : W) (l : U k) (v : N.V k i) : ℝ := by
  classical
  exact if hi : N.Hidden i then (if v = N.world L w l i then 1 else 0)
    else (P.p (Classical.choose (not_forall_not.mp hi)) w l (N.small k i hi v) : ℝ) / 32

theorem rr (a : R) (w : W) (l : U k) (v : N.V k (N.r a)) :
    N.row L (N.r a) w l v = (P.p a w l (N.bit k a v) : ℝ) / 32 := by
  unfold row
  rw [dite_eq_right (N.visible a)]
  have ee := N.inj (Classical.choose_spec (not_forall_not.mp (N.visible a))).symm
  rw [ee]
  rfl

theorem rn (i : Fin n) (w : W) (l : U k) :
    (∀ v, 0 ≤ N.row L i w l v) ∧ (∑ v, N.row L i w l v) = 1 := by
  by_cases hi : N.Hidden i
  · simp [row,hi]
    intro v
    split <;> norm_num
  obtain ⟨a,rfl⟩ := not_forall_not.mp hi
  simp only [rr]
  refine ⟨fun v => div_nonneg (Nat.cast_nonneg _) (by norm_num),?_⟩
  rw [← sum_div, Equiv.sum_comp (N.bit k a) (fun b => (P.p a w l b : ℝ)), Fintype.sum_bool]
  rw [← Nat.cast_add,P.norm]
  norm_num

-- A row computed in a global assignment depends only on the parents
-- and the fresh bits at this node. For unreachable parent configurations
-- we can pick any row, since every row is normalized.
theorem compatible {i : Fin n} {w w' : W} {l l' : U k}
    (e : ∀ j ∈ N.G i, N.world L w l j = N.world L w' l' j)
    (s : N.splitU L l i = N.splitU L l' i) :
    N.row L i w l = N.row L i w' l' := by
  classical
  have aux : ∀ j, N.Hidden j → j ∈ N.G i →
      (∀ a, N.Link (N.r a) j → w a = w' a) ∧
      (∀ a, L.src a = j ∨ N.Link (L.src a) j → l a = l' a) := by
    intro j hj g
    have eq := e j g
    simp only [world,dite_eq_left hj] at eq
    have pair := (N.large k j hj).symm.injective eq
    exact ⟨fun a ha => by simpa [ha] using congrFun (congrArg Prod.fst pair) a,
      fun a ha => by simpa [ha] using congrFun (congrArg Prod.snd pair) a⟩
  have hw : ∀ a, N.Link (N.r a) i → w a = w' a := by
    intro a ha
    cases ha with
    | edge g => exact (N.bit k a).symm.injective (by simpa only [wr] using e _ g)
    | more h hj g => exact (aux _ hj g).1 a h
  have hl : ∀ a, N.Link (L.src a) i → l a = l' a := by
    intro a ha
    cases ha with
    | edge g => exact (aux _ (L.hid a) g).2 a (.inl rfl)
    | more h hj g => exact (aux _ hj g).2 a (.inr h)
  funext v
  by_cases hi : N.Hidden i
  · have eq : N.world L w l i = N.world L w' l' i := by
      simp only [world,dite_eq_left hi]
      apply congrArg (N.large k i hi).symm
      refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
      · dsimp
        split
        next h => exact hw _ h
        rfl
      · dsimp
        split
        next h => exact h.elim (fun hs => congrFun s ⟨a,hs⟩) (hl a)
        rfl
    simp only [row,dite_eq_left hi,eq]
  obtain ⟨a,rfl⟩ := not_forall_not.mp hi
  rw [N.rr,N.rr,L.loc a w l w' l' hw hl]

def Fits (i : Fin n) (x : N.X k) (s : N.Seed L i) (z : W × U k) :=
  (∀ j ∈ N.G i, x j = N.world L z.1 z.2 j) ∧ N.splitU L z.2 i = s

def pick (i : Fin n) (x : N.X k) (s : N.Seed L i) : W × U k :=
  Classical.epsilon (N.Fits L i x s)

def ker (i : Fin n) (x : N.X k) (s : N.Seed L i) :=
  N.row L i (N.pick L i x s).1 (N.pick L i x s).2

theorem ker_ok (i : Fin n) (x : N.X k) (w : W) (l : U k)
    (e : ∀ j ∈ N.G i, x j = N.world L w l j) :
    N.ker L i x (N.splitU L l i) = N.row L i w l := by
  have hp : N.Fits L i x (N.splitU L l i) (N.pick L i x (N.splitU L l i)) :=
    Classical.epsilon_spec (show ∃ z, N.Fits L i x (N.splitU L l i) z from ⟨(w,l),e,rfl⟩)
  exact N.compatible L (fun j hj => (hp.1 j hj).symm.trans (e j hj)) hp.2

def tab (i : Fin n) (x : N.X k) (v : N.V k i) : ℝ :=
  (∑ s, N.ker L i x s v) / Fintype.card (N.Seed L i)

theorem tab_loc (i : Fin n) (x y : N.X k) (hxy : ∀ j ∈ N.G i, x j = y j) :
    N.tab L i x = N.tab L i y := by
  have eq : N.Fits L i x = N.Fits L i y := by
    funext s z
    unfold Fits
    exact propext (and_congr_left' (forall₂_congr fun j hj => by rw [hxy j hj]))
  funext v
  simp only [tab,ker,pick,eq]

theorem tab_nn (i : Fin n) (x : N.X k) (v : N.V k i) : 0 ≤ N.tab L i x v :=
  div_nonneg (sum_nonneg (fun _ _ => (N.rn L i _ _).1 v)) (Nat.cast_nonneg _)

theorem tab_one (i : Fin n) (x : N.X k) : ∑ v, N.tab L i x v = 1 := by
  simp only [tab,← sum_div]
  rw [sum_comm]
  have eq (s : N.Seed L i) : (∑ v, N.ker L i x s v) = 1 := (N.rn L i _ _).2
  simp only [eq,sum_const,card_univ,nsmul_eq_mul,mul_one]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

def mass (S : Finset R) (x : N.X k) :=
  ∏ i ∈ univ \ S.image N.r, N.tab L i x (x i)

def factor (S : Finset R) (x : N.X k) (i : Fin n) (s : N.Seed L i) : ℝ :=
  if i ∈ S.image N.r then 1 else N.ker L i x s (x i)

theorem expand_mass (S : Finset R) (x : N.X k) :
    N.mass L S x =
    (∑ l : U k, ∏ i, N.factor L S x i (N.splitU L l i)) / Fintype.card (U k) := by
  have eq (i : Fin n) : (if i ∉ S.image N.r then N.tab L i x (x i) else 1) =
      (∑ s, N.factor L S x i s) / Fintype.card (N.Seed L i) := by
    by_cases hi : i ∈ S.image N.r
    · simp only [factor,hi,ite_true,not_true_eq_false,ite_false,sum_const,card_univ,
        nsmul_eq_mul,mul_one]
      exact (div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)).symm
    · simp [hi,factor,tab]
  unfold mass
  rw [show (univ : Finset (Fin n)) \ S.image N.r = univ.filter (· ∉ S.image N.r) by ext; simp,
    prod_filter]
  simp only [eq, prod_div_distrib]
  rw [Fintype.prod_sum, Fintype.card_congr (N.splitU L), Fintype.card_pi, Nat.cast_prod]
  rw [Equiv.sum_comp (N.splitU L) (fun y => ∏ i, N.factor L S x i (y i))]

-- Once the source bits and role values are fixed, the ranking forces
-- every extra node with nonzero joint mass to hold its prescribed values.
theorem forced (S : Finset R) (x : N.X k) (l : U k)
    (ne : (∏ i, N.factor L S x i (N.splitU L l i)) ≠ 0) :
    x = N.world L (N.obs x) l := by
  classical
  funext i
  induction i using (measure N.rank).wf.induction with
  | h i ih =>
    by_cases hi : N.Hidden i
    · have out : i ∉ S.image N.r := by
        intro hm
        obtain ⟨a,_,rfl⟩ := mem_image.mp hm
        exact hi _ rfl
      have e := prod_ne_zero_iff.mp ne i (mem_univ i)
      have ok := N.ker_ok L i x (N.obs x) l (fun j hj => ih j (N.lt _ _ hj))
      simp only [factor, ite_eq_right out,ok,row,dite_eq_left hi] at e
      by_contra h
      exact e (ite_eq_right h)
    obtain ⟨a,rfl⟩ := not_forall_not.mp hi
    simp [wr,obs]

def wt (P : Table k) (S : Finset R) (w : W) (l : U k) :=
  ∏ i ∈ univ \ S, P.p i w l (w i)

theorem world_prod (S : Finset R) (w : W) (l : U k) :
    (∏ i, N.factor L S (N.world L w l) i (N.splitU L l i)) =
      (wt P S w l : ℝ) / 32 ^ (univ \ S).card := by
  classical
  let f := fun i => N.factor L S (N.world L w l) i (N.splitU L l i)
  have eq (i : R) (hi : i ∈ univ \ S) :
      f (N.r i) = (P.p i w l (w i) : ℝ) / 32 := by
    have hn : N.r i ∉ S.image N.r := by simpa [N.inj.eq_iff] using (mem_sdiff.mp hi).2
    have ok := N.ker_ok L (N.r i) (N.world L w l) w l (fun _ _ => rfl)
    unfold f factor
    rw [ite_eq_right hn,ok,rr,wr,Equiv.apply_symm_apply]
  have out : ∀ i ∈ univ, i ∉ (univ \ S).image N.r → f i = 1 := by
    intro i _ hi
    by_cases hh : N.Hidden i
    · have ok := N.ker_ok L i (N.world L w l) w l (fun _ _ => rfl)
      simp [f,factor,ok,row,hh]
    obtain ⟨a,rfl⟩ := not_forall_not.mp hh
    have ha : a ∈ S := by simpa [N.inj.eq_iff] using hi
    simp only [f,factor,mem_image_of_mem N.r ha,ite_true]
  rw [← prod_subset (subset_univ _) out,prod_image N.inj.injOn,prod_congr rfl eq]
  simp [prod_div_distrib,wt]

def weight (P : Table k) (S : Finset R) (w : W) := ∑ l, wt P S w l
def scale (k : ℕ) (S : Finset R) : ℕ := 32 ^ (univ \ S).card * Fintype.card (U k)

-- Sum out all extra nodes, both for observational weights and for
-- products with the factors at S removed. The predicate q can impose
-- the values of intervened roles as well as the outcome.
theorem transport (S : Finset R) (q : W → Prop) [DecidablePred q] :
    (∑ x : N.X k with q (N.obs x), N.mass L S x) =
    (↑(∑ w : W with q w, weight P S w) : ℝ) / scale k S := by
  have step (l : U k) :
      (∑ x : N.X k with q (N.obs x), ∏ i, N.factor L S x i (N.splitU L l i)) =
      ∑ w : W with q w, (wt P S w l : ℝ) / 32 ^ (univ \ S).card := by
    let f := fun w => N.world L w l
    have inj : Function.Injective f := Function.LeftInverse.injective (g := N.obs) (fun w => N.ow L w l)
    have sub : (univ.filter q).image f ⊆ univ.filter (fun x => q (N.obs x)) := by
      intro x hx
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
      simpa [f] using hw
    rw [← sum_subset sub (by
      intro x hx hn
      by_contra ne
      exact hn (mem_image.mpr ⟨N.obs x,by simpa using hx,(N.forced L S x l ne).symm⟩)),
      sum_image inj.injOn]
    exact sum_congr rfl fun w _ => N.world_prod L S w l
  simp only [expand_mass,← sum_div]
  rw [sum_comm]
  simp only [← sum_div] at step
  simp only [step,← sum_div,weight,Nat.cast_sum,scale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [sum_comm,div_div]
end

section

-- Right limits at zero, with the estimates needed for finite probability tables.
def Lim (f : ℝ → ℝ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → |f t - a| < ε

namespace Lim
variable {f g : ℝ → ℝ} {a b : ℝ}

theorem const (a : ℝ) : Lim (fun _ => a) a :=
  fun _ h => ⟨1,one_pos,fun _ _ _ => by simpa⟩

theorem add (hf : Lim f a) (hg : Lim g b) : Lim (fun t => f t + g t) (a + b) := by
  intro ε hε
  obtain ⟨δ,hδ,u⟩ := hf _ (half_pos hε)
  obtain ⟨η,hη,v⟩ := hg _ (half_pos hε)
  refine ⟨min δ η,lt_min hδ hη,fun t ht hw => ?_⟩
  rw [show f t + g t - (a + b) = (f t - a) + (g t - b) by ring]
  refine lt_of_le_of_lt (abs_add_le _ _) ?_
  exact (add_lt_add (u t ht (lt_min_iff.mp hw).1) (v t ht (lt_min_iff.mp hw).2)).trans_eq
    (add_halves ε)

theorem mul (hf : Lim f a) (hg : Lim g b) : Lim (fun t => f t * g t) (a * b) := by
  intro ε hε
  have ha : 0 < |a| + 1 := by linarith [abs_nonneg a]
  have hb : 0 < |b| + 1 := by linarith [abs_nonneg b]
  obtain ⟨δ,hδ,u⟩ := hf _ (lt_min one_pos (div_pos (half_pos hε) hb))
  obtain ⟨η,hη,v⟩ := hg _ (div_pos (half_pos hε) ha)
  refine ⟨min δ η,lt_min hδ hη,fun t ht hw => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (u t ht (lt_min_iff.mp hw).1)
  have h3 := v t ht (lt_min_iff.mp hw).2
  have h4 : |f t| ≤ |a| + 1 := by linarith [abs_sub_abs_le_abs_sub (f t) a]
  rw [show f t * g t - a * b = (f t - a) * b + (g t - b) * f t by ring]
  apply lt_of_le_of_lt (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  refine (add_lt_add ?_ ?_).trans_eq (add_halves ε)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : |b| ≤ |b|+1)
      (abs_nonneg _)) ((lt_div_iff₀ hb).mp h2)
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h4 (abs_nonneg _))
      ((lt_div_iff₀ ha).mp h3)

theorem inv (hf : Lim f a) (ha : 0 < a) : Lim (fun t => (f t)⁻¹) a⁻¹ := by
  intro ε hε
  have hh := half_pos ha
  obtain ⟨δ,hδ,u⟩ := hf _ (lt_min hh (mul_pos hε (mul_pos hh ha)))
  refine ⟨δ,hδ,fun t ht hw => ?_⟩
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (u t ht hw)
  have lo : a / 2 < f t := by linarith [(abs_lt.mp h1).1]
  have hp := hh.trans lo
  rw [inv_sub_inv hp.ne' ha.ne', abs_div, abs_of_pos (mul_pos hp ha),abs_sub_comm]
  exact (div_lt_iff₀ (mul_pos hp ha)).mpr
    (h2.trans (mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right lo ha) hε))

theorem div (hf : Lim f a) (hg : Lim g b) (hb : 0 < b) :
    Lim (fun t => f t / g t) (a / b) := by
  simpa only [div_eq_mul_inv] using hf.mul (hg.inv hb)

theorem equal (hf : Lim f a) (hg : Lim g b)
    (same : ∀ t, 0 < t → t < 1 → f t = g t) : a = b := by
  by_contra ne
  have hp := half_pos (abs_pos.mpr (sub_ne_zero.mpr ne))
  obtain ⟨δ,hδ,u⟩ := hf _ hp
  obtain ⟨η,hη,v⟩ := hg _ hp
  have h := lt_min one_pos (lt_min hδ hη)
  let t := min 1 (min δ η) / 2
  have ht : 0 < t := half_pos h
  obtain ⟨h1,h2⟩ := lt_min_iff.mp (half_lt_self h)
  have hu := u t ht (lt_min_iff.mp h2).1
  have hv := v t ht (lt_min_iff.mp h2).2
  rw [same t ht h1, abs_sub_comm] at hu
  have h3 := abs_add_le (a - g t) (g t - b)
  rw [sub_add_sub_cancel] at h3
  linarith

variable {ι : Type} {F' : ι → ℝ → ℝ} {A : ι → ℝ}

theorem sum (s : Finset ι) (h : ∀ i ∈ s, Lim (F' i) (A i)) :
    Lim (fun t => ∑ i ∈ s, F' i t) (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem prod (s : Finset ι) (h : ∀ i ∈ s, Lim (F' i) (A i)) :
    Lim (fun t => ∏ i ∈ s, F' i t) (∏ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
end Lim

variable {k : ℕ} {P : Table k} (L : N.Uses P)
def fmargin (P : Table k) (s : Finset R) (w : W) : ℕ :=
  ∑ z : W with ∀ i ∈ s, z i = w i, weight P ∅ z

theorem marg_eq (s : Finset R) (x : N.X k) :
    marg (N.mass L ∅) (s.image N.r) x = (fmargin P s (N.obs x) : ℝ) / scale k ∅ := by
  unfold marg fmargin
  rw [← N.transport L ∅ (fun z => ∀ i ∈ s, z i = N.obs x i)]
  congr 1
  ext z
  simp [obs]

theorem scpos (k : ℕ) (s : Finset R) : 0 < (scale k s : ℝ) := by
  rw [Nat.cast_pos]
  exact Nat.mul_pos (pow_pos (by decide) _) Fintype.card_pos

theorem mpos (P : Table k) (s : Finset R) (w : W) : 0 < (fmargin P s w : ℝ) := by
  rw [Nat.cast_pos]
  exact sum_pos (fun z _ => sum_pos (fun u _ => prod_pos (fun i _ => P.pos i z u (z i)))
    univ_nonempty) ⟨w,by simp⟩

theorem tvpos (s : Finset R) (x : N.X k) :
    0 < marg (N.mass L ∅) (s.image N.r) x := by
  rw [N.marg_eq]
  exact div_pos (mpos _ _ _) (scpos _ _)

def mix (e : ℝ) (i : Fin n) (x : N.X k) (v : N.V k i) :=
  (1 - e) * N.tab L i x v + e / (Fintype.card (N.V k i) : ℝ)

include L in
theorem cpos (i : Fin n) : 0 < (Fintype.card (N.V k i) : ℝ) := by
  let inst : Nonempty (N.V k i) := ⟨N.world L (fun _ => true) (fun _ => true) i⟩
  exact Nat.cast_pos.mpr Fintype.card_pos

def smoothed (e : ℝ) (he : 0 < e ∧ e < 1) : Model N.G (N.V k) where
  cpt := N.mix L e
  local_ i x y hxy := by funext v; simp only [mix,N.tab_loc L i x y hxy]
  pos i x v := add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr he.2.le) (N.tab_nn L i x v))
    (div_pos he.1 (N.cpos L i))
  norm i x := by
    simp only [mix, sum_add_distrib, ← mul_sum, tab_one,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_div_cancel₀ _ (N.cpos L i).ne']
    ring

def smass (S : Finset R) (e : ℝ) (x : N.X k) :=
  ∏ i ∈ univ \ S.image N.r, N.mix L e i x (x i)

theorem sm_lim (S : Finset R) (x : N.X k) :
    Lim (fun e => N.smass L S e x) (N.mass L S x) := by
  unfold smass mass
  apply Lim.prod
  intro i _
  have ht : Lim (fun e => e) 0 :=
    fun ε h => ⟨ε,h,fun t hp he => by simpa only [sub_zero,abs_of_pos hp]⟩
  have h1 : Lim (fun e => 1 - e) 1 :=
    fun ε h => ⟨ε,h,fun t hp he => by simpa [abs_of_pos hp]⟩
  have hh := (h1.mul (Lim.const (N.tab L i x (x i)))).add
    (ht.div (Lim.const _) (N.cpos L i))
  simpa only [mix,one_mul,zero_div,add_zero] using hh

theorem cond_lim (i : R) (s : Finset R) (x : N.X k) :
    Lim (fun e => cond (N.smass L ∅ e) {N.r i} (s.image N.r) x)
      (cond (N.mass L ∅) {N.r i} (s.image N.r) x) := by
  have lm (U' : Finset (Fin n)) : Lim (fun e => marg (N.smass L ∅ e) U' x)
       (marg (N.mass L ∅) U' x) :=
    Lim.sum _ (fun z _ => N.sm_lim L ∅ z)
  exact (lm _).div (lm _) (N.tvpos L s x)

theorem formula_lim (x : N.X k) :
    Lim (fun e => (F.map N.r).eval (N.smass L ∅ e) x)
      ((F.map N.r).eval (N.mass L ∅) x) := by
  simp only [F,Formula.map,Formula.eval_sum,Formula.eval_mul,Formula.eval_prob]
  apply Lim.sum
  intro z _
  apply (N.cond_lim L _ _ z).mul
  apply (N.cond_lim L _ _ z).mul
  apply Lim.sum
  intro v _
  exact (N.cond_lim L _ _ v).mul (N.cond_lim L _ _ v)

def goalN (P : Table k) := ∑ w : W with w 0 = true ∧ w 1 = true, weight P {0} w

-- Mix each row with a uniform row, invoke validity for positive mixing
-- parameters, then take the right limit. Every denominator needed by F
-- has a positive limit because the binary role tables are positive.
theorem extend (hv : Formula.ValidAll N.G (F.map N.r) (N.r 0) (N.r 1))
    (x : N.X k) (ht : N.obs x 0 = true) (hy : N.obs x 1 = true) :
    (F.map N.r).eval (N.mass L ∅) x = (goalN P : ℝ) / scale k {0} := by
  let q := fun w : W => w 0 = true ∧ w 1 = true
  unfold goalN
  rw [← N.transport L {0} q]
  have a := N.formula_lim L x
  have b : Lim (fun e => ∑ z : N.X k with q (N.obs z), N.smass L {0} e z)
      (∑ z : N.X k with q (N.obs z), N.mass L {0} z) :=
    Lim.sum _ fun z _ => N.sm_lim L {0} z
  refine a.equal b ?_
  intro e h0e h1e
  have he := And.intro h0e h1e
  have j : N.smass L ∅ e = (N.smoothed L e he).joint := by
    funext z
    simp [smass,Model.joint,smoothed]
  rw [j,hv (N.card k) (N.smoothed L e he) x]
  simp only [Model.effect,marg,Model.doJoint,smoothed,smass,image_singleton]
  simp only [mem_singleton,forall_eq]
  rw [← sum_filter,filter_filter]
  congr 1
  apply filter_congr
  intro z _
  have h0 : z (N.r 0) = x (N.r 0) ↔ N.obs z 0 = true := by
    rw [← ht]
    simp [obs]
  have h1 : z (N.r 1) = x (N.r 1) ↔ N.obs z 1 = true := by
    rw [← hy]
    simp [obs]
  exact (and_congr h1 h0).trans and_comm
end

section

variable {k : ℕ} {P : Table k} (L : N.Uses P)

-- Integer evaluation of the two sides.
def bitsum : (k : ℕ) → (U k → ℕ) → ℕ
  | 0, f => f (fun _ => false)
  | k+1, f => bitsum k (fun l => f (Fin.cons true l)) +
      bitsum k (fun l => f (Fin.cons false l))

theorem bitsum_spec (f : U k → ℕ) : bitsum k f = ∑ z, f z := by
  induction k with
  | zero =>
    rw [bitsum, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ k ih =>
    rw [bitsum, ih, ih, ← Equiv.sum_comp (Fin.consEquiv (n := k) (fun _ => Bool)) f,
      Fintype.sum_prod_type, Fintype.sum_bool]
    rfl

def pw (P : Table k) (doT : Bool) (w : W) (l : U k) :=
  let f := fun i => P.p i w l (w i)
  (if doT then 1 else f 0) * f 1 * f 2 * f 3

theorem pw_spec (P : Table k) (d : Bool) (w : W) (l : U k) :
    pw P d w l = wt P (if d then {0} else ∅) w l := by
  unfold pw wt
  rw [show (univ : Finset R) \ (if d then {0} else ∅) =
        univ.filter (fun i => i ∉ (if d then ({0} : Finset R) else ∅)) by ext; simp,
      prod_filter,Fin.prod_univ_four]
  cases d <;> simp

def mnum (P : Table k) (s : List R) (w : W) :=
  bitsum 4 fun z => if s.all (fun i => z i == w i) then
    bitsum k (pw P false z) else 0

theorem mnum_spec (P : Table k) (s : List R) (w : W) :
    mnum P s w = fmargin P s.toFinset w := by
  simp only [mnum,bitsum_spec,pw_spec,Bool.false_eq_true,ite_false,fmargin,weight,sum_filter]
  apply sum_congr rfl
  intro z _
  simp [List.all_eq_true]

def target (P : Table k) :=
  bitsum 4 fun w => if w 0 && w 1 then bitsum k (pw P true w) else 0

theorem target_eq (P : Table k) : target P = goalN P := by
  simp [target,bitsum_spec,pw_spec,goalN,weight,sum_filter]

theorem scale_eq (k : ℕ) : scale k {0} = 32768 * 2 ^ k := by
  have hh : ((univ : Finset R) \ {0}).card = 3 := by decide
  simp [scale,hh,U]

abbrev Q := ℕ × ℕ
def Rep (x : ℝ) (p : Q) := (0:ℝ) < p.2 ∧ x = (p.1 : ℝ) / p.2
def times (p q : Q) : Q := (p.1 * q.1,p.2 * q.2)
def plus (p q : Q) : Q := (p.1 * q.2 + p.2 * q.1,p.2 * q.2)
def both (f : Bool → Q) := plus (f true) (f false)

theorem Rep.mul {x y : ℝ} {p q : Q} (a : Rep x p) (b : Rep y q) :
    Rep (x*y) (times p q) := by
  simp only [Rep,times,Nat.cast_mul,a.2,b.2,div_mul_div_comm]
  exact ⟨mul_pos a.1 b.1,trivial⟩

theorem repSum {A : Type} [Fintype A] (e : A ≃ Bool) {f : A → ℝ} {g : Bool → Q}
    (ht : ∀ i, Rep (f i) (g (e i))) : Rep (∑ i, f i) (both g) := by
  rw [← e.symm.sum_comp f,Fintype.sum_bool]
  have a := ht (e.symm true)
  have b := ht (e.symm false)
  rw [Equiv.apply_symm_apply] at a b
  unfold Rep both plus
  simp only [Nat.cast_mul,Nat.cast_add,a.2,b.2,div_add_div _ _ a.1.ne' b.1.ne']
  exact ⟨mul_pos a.1 b.1,trivial⟩

def cq (P : Table k) (i : R) (s : List R) (w : W) : Q :=
  (mnum P (i::s) w,mnum P s w)

theorem repC (i : R) (s : List R) (x : N.X k) :
    Rep (cond (N.mass L ∅) {N.r i} (s.toFinset.image N.r) x)
      (cq P i s (N.obs x)) := by
  simp only [Rep,cq,mnum_spec,cond, List.toFinset_cons]
  refine ⟨mpos P _ _,?_⟩
  rw [← insert_eq, ← image_insert,N.marg_eq,N.marg_eq,div_div_div_cancel_right₀ (scpos _ _).ne']

def rhsQ (P : Table k) :=
  both fun b =>
    both fun a =>
      let w := Function.update (Function.update (fun _ : R => true) 3 b) 2 a
      times (cq P 2 [3] w) (times (cq P 3 [0] w)
        (both fun t =>
          let z := Function.update w 0 t
          times (cq P 0 [2] z) (cq P 1 [0,2,3] z)))

theorem obs_up (i : R) (x : N.X k) (v : N.V k (N.r i)) :
    N.obs (Function.update x (N.r i) v) = Function.update (N.obs x) i (N.bit k i v) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [obs]
  · simp [obs,hj, N.inj.ne hj]

theorem repF (x : N.X k) (hx : N.obs x = fun _ => true) :
    Rep ((F.map N.r).eval (N.mass L ∅) x) (rhsQ P) := by
  have h23 : N.r 2 ∉ ({N.r 3} : Finset (Fin n)) := by simp [N.inj.eq_iff]
  simp only [F,Formula.map,Formula.eval_sum, Formula.eval_mul,Formula.eval_prob,
    image_insert,image_singleton,← off.eq_1]
  rw [sum_off_insert h23]
  have single {i} (y : N.X k) (f : N.X k → ℝ) :
      ∑ z ∈ off {i} y, f z = ∑ v, f (Function.update y i v) := by
    simpa only [off_empty,sum_singleton,insert_empty_eq] using
      (sum_off_insert (V := N.V k) (notMem_empty i) y f)
  simp only [single]
  unfold rhsQ
  refine repSum (N.bit k 3) (fun b => repSum (N.bit k 2) (fun a => ?_))
  let y := Function.update (Function.update x (N.r 3) b) (N.r 2) a
  have hy : N.obs y = Function.update (Function.update (fun _ : R => true) 3
      (N.bit k 3 b)) 2 (N.bit k 2 a) := by simp only [y,obs_up,hx]
  dsimp only
  rw [← hy]
  have hc := N.repC L 2 [3] y
  have hd := N.repC L 3 [0] y
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,image_singleton] at hc hd
  refine hc.mul (hd.mul (repSum (N.bit k 0) (fun t => ?_)))
  rw [← N.obs_up]
  have hf := N.repC L 0 [2] (Function.update y (N.r 0) t)
  have hg := N.repC L 1 [0,2,3] (Function.update y (N.r 0) t)
  simp only [List.toFinset_cons,List.toFinset_nil,insert_empty_eq,image_singleton,image_insert] at hf hg
  exact hf.mul hg

def mismatch (P : Table k) : Bool :=
  (rhsQ P).1 * (32768 * 2 ^ k) != target P * (rhsQ P).2

include L in
theorem refute (hv : Formula.ValidAll N.G (F.map N.r) (N.r 0) (N.r 1))
    (ne : mismatch P = true) : False := by
  let x := N.world L (fun _ => true) (fun _ => true)
  have hx : N.obs x = fun _ => true := N.ow L _ _
  have eq := N.extend L hv x (by rw [hx]) (by rw [hx])
  obtain ⟨pos,h⟩ := N.repF L x hx
  rw [h] at eq
  have he := (div_eq_div_iff pos.ne' (scpos k {0}).ne').mp eq
  rw [← Nat.cast_mul,← Nat.cast_mul, Nat.cast_inj, scale_eq,← target_eq] at he
  simp [mismatch,he] at ne
end

section
variable {k : ℕ}
abbrev Inputs (k : ℕ) := R → List (R ⊕ Fin k)
def quad {α : Type} (t y a b : α) (i : R) := if i = 0 then t else if i = 1 then y else if i = 2 then a else b
def count (w : W) (l : U k) : List (R ⊕ Fin k) → ℕ
  | [] => 0
  | (.inl i)::xs => (w i).toNat + count w l xs
  | (.inr i)::xs => (l i).toNat + count w l xs

-- If c inputs are true, give true the weight 1 + min (c²) 30.
-- The cap ensures strict positivity for both values for any input list.
def prob (c : ℕ) := min (c*c) 30 + 1
def sample (d : Inputs k) : Table k where
  p i w l v := if v then prob (count w l (d i)) else 32 - prob (count w l (d i))
  pos i w l v := by cases v <;> simp only [Bool.false_eq_true,ite_true,ite_false,prob] <;> omega
  norm i w l := by simp only [Bool.false_eq_true,ite_true,ite_false,prob]; omega

def Feeds (i : R) (src : Fin k → Fin n) : List (R ⊕ Fin k) → Prop
  | [] => True
  | (.inl j)::xs => N.D j i ∧ Feeds i src xs
  | (.inr j)::xs => N.Link (src j) (N.r i) ∧ Feeds i src xs

theorem count_agree (i : R) (src : Fin k → Fin n) (w w' : W) (l l' : U k)
    (h : ∀ j, N.D j i → w j = w' j) (e : ∀ j, N.Link (src j) (N.r i) → l j = l' j)
    (xs : List (R ⊕ Fin k)) (ok : N.Feeds i src xs) : count w l xs = count w' l' xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | inl j => rw [count,count,h j ok.1,ih ok.2]
    | inr j => rw [count,count,e j ok.1,ih ok.2]

theorem all4 {p : R → Prop} (a : p 0) (b : p 1) (c : p 2) (d : p 3) : ∀ i, p i := by
  intro i
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide
  rcases this with rfl|rfl|rfl|rfl <;> assumption

theorem contra (hv : Formula.ValidAll N.G (F.map N.r) (N.r 0) (N.r 1))
    (d : Inputs k) (ne : mismatch (sample d) = true) (src : Fin k → Fin n)
    (hid : ∀ j, N.Hidden (src j)) (ok : ∀ i, N.Feeds i src (d i)) : False := by
  let loc : N.Uses (sample d) := {
    src := src
    hid := hid
    loc := by
      intro i w l w' l' h e
      funext v
      simp only [sample,N.count_agree i src w w' l l' h e (d i) (ok i)]
  }
  exact N.refute loc hv ne
end

section
variable (hv : Formula.ValidAll N.G (F.map N.r) (N.r 0) (N.r 1))
include hv

-- Each lemma excludes a conjunction of path facts. Here > denotes D
-- and <> denotes H. Each shared source contributes a separate bit,
-- even if two witnesses happen to be the same node. Arithmetic is
-- checked by kernel reduction after clearing positive denominators.
-- T>Y
theorem ban1 (e0 : N.D 0 1) : False := by
  refine N.contra (k := 0) hv (quad [] [.inl 0] [] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact trivial
    · exact ⟨e0,trivial⟩
    · exact trivial
    · exact trivial

-- T>B Y>B
theorem ban36 (e2 : N.D 0 3) (e5 : N.D 1 3) : False := by
  refine N.contra (k := 0) hv (quad [] [] [] [.inl 0,.inl 1]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact trivial
    · exact trivial
    · exact trivial
    · exact ⟨e2,e5,trivial⟩

-- Y>T Y>B
theorem ban40 (e3 : N.D 1 0) (e5 : N.D 1 3) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1] [] [] [.inl 1]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact trivial
    · exact trivial
    · exact ⟨e5,trivial⟩

-- T>A A>Y
theorem ban130 (e1 : N.D 0 2) (e7 : N.D 2 1) : False := by
  refine N.contra (k := 0) hv (quad [] [.inl 2] [.inl 0] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact trivial
    · exact ⟨e7,trivial⟩
    · exact ⟨e1,trivial⟩
    · exact trivial

-- Y>T B>T
theorem ban520 (e3 : N.D 1 0) (e9 : N.D 3 0) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1,.inl 3] [] [] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,e9,trivial⟩
    · exact trivial
    · exact trivial
    · exact trivial

-- Y>B B>T
theorem ban544 (e5 : N.D 1 3) (e9 : N.D 3 0) : False := by
  refine N.contra (k := 0) hv (quad [.inl 3] [] [] [.inl 1]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e9,trivial⟩
    · exact trivial
    · exact trivial
    · exact ⟨e5,trivial⟩

-- Y>T B>Y
theorem ban1032 (e3 : N.D 1 0) (e10 : N.D 3 1) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1] [.inl 3] [] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact ⟨e10,trivial⟩
    · exact trivial
    · exact trivial

-- B>T B>Y
theorem ban1536 (e9 : N.D 3 0) (e10 : N.D 3 1) : False := by
  refine N.contra (k := 0) hv (quad [.inl 3] [.inl 3] [] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e9,trivial⟩
    · exact ⟨e10,trivial⟩
    · exact trivial
    · exact trivial

-- Y>B T<>Y
theorem ban4128 (e5 : N.D 1 3) (e12 : N.H 0 1) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  refine N.contra (k := 1) hv (quad [.inr 0] [.inr 0] [] [.inl 1]) (by decide +kernel) (fun _ => v12) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact trivial
    · exact ⟨e5,trivial⟩

-- B>T T<>Y
theorem ban4608 (e9 : N.D 3 0) (e12 : N.H 0 1) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  refine N.contra (k := 1) hv (quad [.inl 3,.inr 0] [.inr 0] [] []) (by decide +kernel) (fun _ => v12) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,trivial⟩
  · apply all4
    · exact ⟨e9,g120,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact trivial
    · exact trivial

-- Y>T T<>B
theorem ban16392 (e3 : N.D 1 0) (e14 : N.H 0 3) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  refine N.contra (k := 1) hv (quad [.inl 1,.inr 0] [] [] [.inr 0]) (by decide +kernel) (fun _ => v14) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,trivial⟩
  · apply all4
    · exact ⟨e3,g140,trivial⟩
    · exact trivial
    · exact trivial
    · exact ⟨g141,trivial⟩

-- Y>B T<>B
theorem ban16416 (e5 : N.D 1 3) (e14 : N.H 0 3) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  refine N.contra (k := 1) hv (quad [.inr 0] [] [] [.inl 1,.inr 0]) (by decide +kernel) (fun _ => v14) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact trivial
    · exact trivial
    · exact ⟨e5,g141,trivial⟩

-- B>Y T<>B
theorem ban17408 (e10 : N.D 3 1) (e14 : N.H 0 3) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  refine N.contra (k := 1) hv (quad [.inr 0] [.inl 3] [] [.inr 0]) (by decide +kernel) (fun _ => v14) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact ⟨e10,trivial⟩
    · exact trivial
    · exact ⟨g141,trivial⟩

-- T<>Y T<>B
theorem ban20480 (e12 : N.H 0 1) (e14 : N.H 0 3) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  obtain ⟨v14,h14,g140,g141⟩ := e14
  refine N.contra (k := 2) hv (quad [.inr 0,.inr 1] [.inr 0] [] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v12 else v14) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,h14,trivial⟩
  · apply all4
    · exact ⟨g120,g140,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact trivial
    · exact ⟨g141,trivial⟩

-- T>B Y<>B
theorem ban65540 (e2 : N.D 0 3) (e16 : N.H 1 3) : False := by
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 1) hv (quad [] [.inr 0] [] [.inl 0,.inr 0]) (by decide +kernel) (fun _ => v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h16,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨g160,trivial⟩
    · exact trivial
    · exact ⟨e2,g161,trivial⟩

-- Y>T Y<>B
theorem ban65544 (e3 : N.D 1 0) (e16 : N.H 1 3) : False := by
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 1) hv (quad [.inl 1] [.inr 0] [] [.inr 0]) (by decide +kernel) (fun _ => v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h16,trivial⟩
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact ⟨g160,trivial⟩
    · exact trivial
    · exact ⟨g161,trivial⟩

-- B>T Y<>B
theorem ban66048 (e9 : N.D 3 0) (e16 : N.H 1 3) : False := by
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 1) hv (quad [.inl 3] [.inr 0] [] [.inr 0]) (by decide +kernel) (fun _ => v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h16,trivial⟩
  · apply all4
    · exact ⟨e9,trivial⟩
    · exact ⟨g160,trivial⟩
    · exact trivial
    · exact ⟨g161,trivial⟩

-- T<>B Y<>B
theorem ban81920 (e14 : N.H 0 3) (e16 : N.H 1 3) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 1] [] [.inr 0,.inr 1]) (by decide +kernel) (fun j => if j = 0 then v14 else v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,h16,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact ⟨g160,trivial⟩
    · exact trivial
    · exact ⟨g141,g161,trivial⟩

-- T>A T>B Y>T
theorem ban14 (e1 : N.D 0 2) (e2 : N.D 0 3) (e3 : N.D 1 0) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1] [] [.inl 0] [.inl 0]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact trivial
    · exact ⟨e1,trivial⟩
    · exact ⟨e2,trivial⟩

-- T>A T>B Y>A
theorem ban22 (e1 : N.D 0 2) (e2 : N.D 0 3) (e4 : N.D 1 2) : False := by
  refine N.contra (k := 0) hv (quad [] [] [.inl 0,.inl 1] [.inl 0]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact trivial
    · exact trivial
    · exact ⟨e1,e4,trivial⟩
    · exact ⟨e2,trivial⟩

-- T>B Y>T Y>A
theorem ban28 (e2 : N.D 0 3) (e3 : N.D 1 0) (e4 : N.D 1 2) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1] [] [.inl 1] [.inl 0]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact trivial
    · exact ⟨e4,trivial⟩
    · exact ⟨e2,trivial⟩

-- T>A Y>A Y>B
theorem ban50 (e1 : N.D 0 2) (e4 : N.D 1 2) (e5 : N.D 1 3) : False := by
  refine N.contra (k := 0) hv (quad [] [] [.inl 0,.inl 1] [.inl 1]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact trivial
    · exact trivial
    · exact ⟨e1,e4,trivial⟩
    · exact ⟨e5,trivial⟩

-- T>B Y>A A>T
theorem ban84 (e2 : N.D 0 3) (e4 : N.D 1 2) (e6 : N.D 2 0) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [] [.inl 1] [.inl 0]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact trivial
    · exact ⟨e4,trivial⟩
    · exact ⟨e2,trivial⟩

-- Y>A Y>B A>T
theorem ban112 (e4 : N.D 1 2) (e5 : N.D 1 3) (e6 : N.D 2 0) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [] [.inl 1] [.inl 1]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact trivial
    · exact ⟨e4,trivial⟩
    · exact ⟨e5,trivial⟩

-- T>B Y>T A>Y
theorem ban140 (e2 : N.D 0 3) (e3 : N.D 1 0) (e7 : N.D 2 1) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1] [.inl 2] [] [.inl 0]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact trivial
    · exact ⟨e2,trivial⟩

-- T>B A>T A>Y
theorem ban196 (e2 : N.D 0 3) (e6 : N.D 2 0) (e7 : N.D 2 1) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [.inl 2] [] [.inl 0]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact trivial
    · exact ⟨e2,trivial⟩

-- Y>B A>T A>Y
theorem ban224 (e5 : N.D 1 3) (e6 : N.D 2 0) (e7 : N.D 2 1) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [.inl 2] [] [.inl 1]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact trivial
    · exact ⟨e5,trivial⟩

-- T>A Y>T A>B
theorem ban266 (e1 : N.D 0 2) (e3 : N.D 1 0) (e8 : N.D 2 3) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1] [] [.inl 0] [.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact trivial
    · exact ⟨e1,trivial⟩
    · exact ⟨e8,trivial⟩

-- T>A Y>A A>B
theorem ban274 (e1 : N.D 0 2) (e4 : N.D 1 2) (e8 : N.D 2 3) : False := by
  refine N.contra (k := 0) hv (quad [] [] [.inl 0,.inl 1] [.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact trivial
    · exact trivial
    · exact ⟨e1,e4,trivial⟩
    · exact ⟨e8,trivial⟩

-- T>B Y>A A>B
theorem ban276 (e2 : N.D 0 3) (e4 : N.D 1 2) (e8 : N.D 2 3) : False := by
  refine N.contra (k := 0) hv (quad [] [] [.inl 1] [.inl 0,.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact trivial
    · exact trivial
    · exact ⟨e4,trivial⟩
    · exact ⟨e2,e8,trivial⟩

-- Y>T Y>A A>B
theorem ban280 (e3 : N.D 1 0) (e4 : N.D 1 2) (e8 : N.D 2 3) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1] [] [.inl 1] [.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact trivial
    · exact ⟨e4,trivial⟩
    · exact ⟨e8,trivial⟩

-- T>A Y>B A>B
theorem ban290 (e1 : N.D 0 2) (e5 : N.D 1 3) (e8 : N.D 2 3) : False := by
  refine N.contra (k := 0) hv (quad [] [] [.inl 0] [.inl 1,.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact trivial
    · exact trivial
    · exact ⟨e1,trivial⟩
    · exact ⟨e5,e8,trivial⟩

-- Y>A A>T A>B
theorem ban336 (e4 : N.D 1 2) (e6 : N.D 2 0) (e8 : N.D 2 3) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [] [.inl 1] [.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact trivial
    · exact ⟨e4,trivial⟩
    · exact ⟨e8,trivial⟩

-- Y>B A>T A>B
theorem ban352 (e5 : N.D 1 3) (e6 : N.D 2 0) (e8 : N.D 2 3) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [] [] [.inl 1,.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact trivial
    · exact trivial
    · exact ⟨e5,e8,trivial⟩

-- T>B A>Y A>B
theorem ban388 (e2 : N.D 0 3) (e7 : N.D 2 1) (e8 : N.D 2 3) : False := by
  refine N.contra (k := 0) hv (quad [] [.inl 2] [] [.inl 0,.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact trivial
    · exact ⟨e7,trivial⟩
    · exact trivial
    · exact ⟨e2,e8,trivial⟩

-- Y>T A>Y A>B
theorem ban392 (e3 : N.D 1 0) (e7 : N.D 2 1) (e8 : N.D 2 3) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1] [.inl 2] [] [.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact trivial
    · exact ⟨e8,trivial⟩

-- A>T A>Y A>B
theorem ban448 (e6 : N.D 2 0) (e7 : N.D 2 1) (e8 : N.D 2 3) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [.inl 2] [] [.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact trivial
    · exact ⟨e8,trivial⟩

-- T>A Y>A B>T
theorem ban530 (e1 : N.D 0 2) (e4 : N.D 1 2) (e9 : N.D 3 0) : False := by
  refine N.contra (k := 0) hv (quad [.inl 3] [] [.inl 0,.inl 1] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e9,trivial⟩
    · exact trivial
    · exact ⟨e1,e4,trivial⟩
    · exact trivial

-- Y>A A>B B>T
theorem ban784 (e4 : N.D 1 2) (e8 : N.D 2 3) (e9 : N.D 3 0) : False := by
  refine N.contra (k := 0) hv (quad [.inl 3] [] [.inl 1] [.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e9,trivial⟩
    · exact trivial
    · exact ⟨e4,trivial⟩
    · exact ⟨e8,trivial⟩

-- A>Y A>B B>T
theorem ban896 (e7 : N.D 2 1) (e8 : N.D 2 3) (e9 : N.D 3 0) : False := by
  refine N.contra (k := 0) hv (quad [.inl 3] [.inl 2] [] [.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e9,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact trivial
    · exact ⟨e8,trivial⟩

-- T>A Y>A B>Y
theorem ban1042 (e1 : N.D 0 2) (e4 : N.D 1 2) (e10 : N.D 3 1) : False := by
  refine N.contra (k := 0) hv (quad [] [.inl 3] [.inl 0,.inl 1] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact trivial
    · exact ⟨e10,trivial⟩
    · exact ⟨e1,e4,trivial⟩
    · exact trivial

-- Y>A A>T B>Y
theorem ban1104 (e4 : N.D 1 2) (e6 : N.D 2 0) (e10 : N.D 3 1) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [.inl 3] [.inl 1] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨e10,trivial⟩
    · exact ⟨e4,trivial⟩
    · exact trivial

-- A>T A>B B>Y
theorem ban1344 (e6 : N.D 2 0) (e8 : N.D 2 3) (e10 : N.D 3 1) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [.inl 3] [] [.inl 2]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨e10,trivial⟩
    · exact trivial
    · exact ⟨e8,trivial⟩

-- T>B Y>T B>A
theorem ban2060 (e2 : N.D 0 3) (e3 : N.D 1 0) (e11 : N.D 3 2) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1] [] [.inl 3] [.inl 0]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact trivial
    · exact ⟨e11,trivial⟩
    · exact ⟨e2,trivial⟩

-- T>A Y>A B>A
theorem ban2066 (e1 : N.D 0 2) (e4 : N.D 1 2) (e11 : N.D 3 2) : False := by
  refine N.contra (k := 0) hv (quad [] [] [.inl 0,.inl 1,.inl 3] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact trivial
    · exact trivial
    · exact ⟨e1,e4,e11,trivial⟩
    · exact trivial

-- Y>T Y>A B>A
theorem ban2072 (e3 : N.D 1 0) (e4 : N.D 1 2) (e11 : N.D 3 2) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1] [] [.inl 1,.inl 3] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact trivial
    · exact ⟨e4,e11,trivial⟩
    · exact trivial

-- Y>B A>T B>A
theorem ban2144 (e5 : N.D 1 3) (e6 : N.D 2 0) (e11 : N.D 3 2) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [] [.inl 3] [.inl 1]) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact trivial
    · exact ⟨e11,trivial⟩
    · exact ⟨e5,trivial⟩

-- Y>T A>Y B>A
theorem ban2184 (e3 : N.D 1 0) (e7 : N.D 2 1) (e11 : N.D 3 2) : False := by
  refine N.contra (k := 0) hv (quad [.inl 1] [.inl 2] [.inl 3] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact ⟨e11,trivial⟩
    · exact trivial

-- A>T A>Y B>A
theorem ban2240 (e6 : N.D 2 0) (e7 : N.D 2 1) (e11 : N.D 3 2) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [.inl 2] [.inl 3] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact ⟨e11,trivial⟩
    · exact trivial

-- A>Y B>T B>A
theorem ban2688 (e7 : N.D 2 1) (e9 : N.D 3 0) (e11 : N.D 3 2) : False := by
  refine N.contra (k := 0) hv (quad [.inl 3] [.inl 2] [.inl 3] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e9,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact ⟨e11,trivial⟩
    · exact trivial

-- A>T B>Y B>A
theorem ban3136 (e6 : N.D 2 0) (e10 : N.D 3 1) (e11 : N.D 3 2) : False := by
  refine N.contra (k := 0) hv (quad [.inl 2] [.inl 3] [.inl 3] []) (by decide +kernel) Fin.elim0 ?_ ?_
  · exact fun j => Fin.elim0 j
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨e10,trivial⟩
    · exact ⟨e11,trivial⟩
    · exact trivial

-- T>A T>B T<>Y
theorem ban4102 (e1 : N.D 0 2) (e2 : N.D 0 3) (e12 : N.H 0 1) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  refine N.contra (k := 1) hv (quad [.inr 0] [.inr 0] [.inl 0] [.inl 0]) (by decide +kernel) (fun _ => v12) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact ⟨e1,trivial⟩
    · exact ⟨e2,trivial⟩

-- T>B Y>A T<>Y
theorem ban4116 (e2 : N.D 0 3) (e4 : N.D 1 2) (e12 : N.H 0 1) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  refine N.contra (k := 1) hv (quad [.inr 0] [.inr 0] [.inl 1] [.inl 0]) (by decide +kernel) (fun _ => v12) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact ⟨e4,trivial⟩
    · exact ⟨e2,trivial⟩

-- T>A A>B T<>Y
theorem ban4354 (e1 : N.D 0 2) (e8 : N.D 2 3) (e12 : N.H 0 1) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  refine N.contra (k := 1) hv (quad [.inr 0] [.inr 0] [.inl 0] [.inl 2]) (by decide +kernel) (fun _ => v12) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact ⟨e1,trivial⟩
    · exact ⟨e8,trivial⟩

-- Y>A A>B T<>Y
theorem ban4368 (e4 : N.D 1 2) (e8 : N.D 2 3) (e12 : N.H 0 1) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  refine N.contra (k := 1) hv (quad [.inr 0] [.inr 0] [.inl 1] [.inl 2]) (by decide +kernel) (fun _ => v12) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact ⟨e4,trivial⟩
    · exact ⟨e8,trivial⟩

-- Y>A B>Y T<>Y
theorem ban5136 (e4 : N.D 1 2) (e10 : N.D 3 1) (e12 : N.H 0 1) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  refine N.contra (k := 1) hv (quad [.inr 0] [.inl 3,.inr 0] [.inl 1] []) (by decide +kernel) (fun _ => v12) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨e10,g121,trivial⟩
    · exact ⟨e4,trivial⟩
    · exact trivial

-- T>B B>A T<>Y
theorem ban6148 (e2 : N.D 0 3) (e11 : N.D 3 2) (e12 : N.H 0 1) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  refine N.contra (k := 1) hv (quad [.inr 0] [.inr 0] [.inl 3] [.inl 0]) (by decide +kernel) (fun _ => v12) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact ⟨e11,trivial⟩
    · exact ⟨e2,trivial⟩

-- Y>A B>A T<>Y
theorem ban6160 (e4 : N.D 1 2) (e11 : N.D 3 2) (e12 : N.H 0 1) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  refine N.contra (k := 1) hv (quad [.inr 0] [.inr 0] [.inl 1,.inl 3] []) (by decide +kernel) (fun _ => v12) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact ⟨e4,e11,trivial⟩
    · exact trivial

-- T>B Y>A T<>A
theorem ban8212 (e2 : N.D 0 3) (e4 : N.D 1 2) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inr 0] [] [.inl 1,.inr 0] [.inl 0]) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact trivial
    · exact ⟨e4,g131,trivial⟩
    · exact ⟨e2,trivial⟩

-- Y>A Y>B T<>A
theorem ban8240 (e4 : N.D 1 2) (e5 : N.D 1 3) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inr 0] [] [.inl 1,.inr 0] [.inl 1]) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact trivial
    · exact ⟨e4,g131,trivial⟩
    · exact ⟨e5,trivial⟩

-- T>B A>Y T<>A
theorem ban8324 (e2 : N.D 0 3) (e7 : N.D 2 1) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inr 0] [.inl 2] [.inr 0] [.inl 0]) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact ⟨g131,trivial⟩
    · exact ⟨e2,trivial⟩

-- Y>B A>Y T<>A
theorem ban8352 (e5 : N.D 1 3) (e7 : N.D 2 1) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inr 0] [.inl 2] [.inr 0] [.inl 1]) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact ⟨g131,trivial⟩
    · exact ⟨e5,trivial⟩

-- Y>A A>B T<>A
theorem ban8464 (e4 : N.D 1 2) (e8 : N.D 2 3) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inr 0] [] [.inl 1,.inr 0] [.inl 2]) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact trivial
    · exact ⟨e4,g131,trivial⟩
    · exact ⟨e8,trivial⟩

-- Y>B A>B T<>A
theorem ban8480 (e5 : N.D 1 3) (e8 : N.D 2 3) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inr 0] [] [.inr 0] [.inl 1,.inl 2]) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact trivial
    · exact ⟨g131,trivial⟩
    · exact ⟨e5,e8,trivial⟩

-- A>Y A>B T<>A
theorem ban8576 (e7 : N.D 2 1) (e8 : N.D 2 3) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inr 0] [.inl 2] [.inr 0] [.inl 2]) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact ⟨g131,trivial⟩
    · exact ⟨e8,trivial⟩

-- Y>A B>T T<>A
theorem ban8720 (e4 : N.D 1 2) (e9 : N.D 3 0) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inl 3,.inr 0] [] [.inl 1,.inr 0] []) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨e9,g130,trivial⟩
    · exact trivial
    · exact ⟨e4,g131,trivial⟩
    · exact trivial

-- Y>A B>Y T<>A
theorem ban9232 (e4 : N.D 1 2) (e10 : N.D 3 1) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inr 0] [.inl 3] [.inl 1,.inr 0] []) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨e10,trivial⟩
    · exact ⟨e4,g131,trivial⟩
    · exact trivial

-- A>B B>Y T<>A
theorem ban9472 (e8 : N.D 2 3) (e10 : N.D 3 1) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inr 0] [.inl 3] [.inr 0] [.inl 2]) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨e10,trivial⟩
    · exact ⟨g131,trivial⟩
    · exact ⟨e8,trivial⟩

-- Y>T B>A T<>A
theorem ban10248 (e3 : N.D 1 0) (e11 : N.D 3 2) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inl 1,.inr 0] [] [.inl 3,.inr 0] []) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨e3,g130,trivial⟩
    · exact trivial
    · exact ⟨e11,g131,trivial⟩
    · exact trivial

-- Y>A B>A T<>A
theorem ban10256 (e4 : N.D 1 2) (e11 : N.D 3 2) (e13 : N.H 0 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 1) hv (quad [.inr 0] [] [.inl 1,.inl 3,.inr 0] []) (by decide +kernel) (fun _ => v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact trivial
    · exact ⟨e4,e11,g131,trivial⟩
    · exact trivial

-- B>A T<>Y T<>A
theorem ban14336 (e11 : N.D 3 2) (e12 : N.H 0 1) (e13 : N.H 0 2) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  obtain ⟨v13,h13,g130,g131⟩ := e13
  refine N.contra (k := 2) hv (quad [.inr 0,.inr 1] [.inr 0] [.inl 3,.inr 1] []) (by decide +kernel) (fun j => if j = 0 then v12 else v13) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,h13,trivial⟩
  · apply all4
    · exact ⟨g120,g130,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact ⟨e11,g131,trivial⟩
    · exact trivial

-- T>A Y>A T<>B
theorem ban16402 (e1 : N.D 0 2) (e4 : N.D 1 2) (e14 : N.H 0 3) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  refine N.contra (k := 1) hv (quad [.inr 0] [] [.inl 0,.inl 1] [.inr 0]) (by decide +kernel) (fun _ => v14) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact trivial
    · exact ⟨e1,e4,trivial⟩
    · exact ⟨g141,trivial⟩

-- Y>A A>B T<>B
theorem ban16656 (e4 : N.D 1 2) (e8 : N.D 2 3) (e14 : N.H 0 3) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  refine N.contra (k := 1) hv (quad [.inr 0] [] [.inl 1] [.inl 2,.inr 0]) (by decide +kernel) (fun _ => v14) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact trivial
    · exact ⟨e4,trivial⟩
    · exact ⟨e8,g141,trivial⟩

-- A>Y A>B T<>B
theorem ban16768 (e7 : N.D 2 1) (e8 : N.D 2 3) (e14 : N.H 0 3) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  refine N.contra (k := 1) hv (quad [.inr 0] [.inl 2] [] [.inl 2,.inr 0]) (by decide +kernel) (fun _ => v14) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact trivial
    · exact ⟨e8,g141,trivial⟩

-- A>Y B>A T<>B
theorem ban18560 (e7 : N.D 2 1) (e11 : N.D 3 2) (e14 : N.H 0 3) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  refine N.contra (k := 1) hv (quad [.inr 0] [.inl 2] [.inl 3] [.inr 0]) (by decide +kernel) (fun _ => v14) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact ⟨e11,trivial⟩
    · exact ⟨g141,trivial⟩

-- Y>A T<>A T<>B
theorem ban24592 (e4 : N.D 1 2) (e13 : N.H 0 2) (e14 : N.H 0 3) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v14,h14,g140,g141⟩ := e14
  refine N.contra (k := 2) hv (quad [.inr 0,.inr 1] [] [.inl 1,.inr 0] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v13 else v14) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h14,trivial⟩
  · apply all4
    · exact ⟨g130,g140,trivial⟩
    · exact trivial
    · exact ⟨e4,g131,trivial⟩
    · exact ⟨g141,trivial⟩

-- T>A T>B Y<>A
theorem ban32774 (e1 : N.D 0 2) (e2 : N.D 0 3) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [] [.inr 0] [.inl 0,.inr 0] [.inl 0]) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨g150,trivial⟩
    · exact ⟨e1,g151,trivial⟩
    · exact ⟨e2,trivial⟩

-- T>B Y>T Y<>A
theorem ban32780 (e2 : N.D 0 3) (e3 : N.D 1 0) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [.inl 1] [.inr 0] [.inr 0] [.inl 0]) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g151,trivial⟩
    · exact ⟨e2,trivial⟩

-- T>A Y>B Y<>A
theorem ban32802 (e1 : N.D 0 2) (e5 : N.D 1 3) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [] [.inr 0] [.inl 0,.inr 0] [.inl 1]) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨g150,trivial⟩
    · exact ⟨e1,g151,trivial⟩
    · exact ⟨e5,trivial⟩

-- T>B A>T Y<>A
theorem ban32836 (e2 : N.D 0 3) (e6 : N.D 2 0) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [.inl 2] [.inr 0] [.inr 0] [.inl 0]) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g151,trivial⟩
    · exact ⟨e2,trivial⟩

-- Y>B A>T Y<>A
theorem ban32864 (e5 : N.D 1 3) (e6 : N.D 2 0) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [.inl 2] [.inr 0] [.inr 0] [.inl 1]) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g151,trivial⟩
    · exact ⟨e5,trivial⟩

-- T>A A>B Y<>A
theorem ban33026 (e1 : N.D 0 2) (e8 : N.D 2 3) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [] [.inr 0] [.inl 0,.inr 0] [.inl 2]) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨g150,trivial⟩
    · exact ⟨e1,g151,trivial⟩
    · exact ⟨e8,trivial⟩

-- T>B A>B Y<>A
theorem ban33028 (e2 : N.D 0 3) (e8 : N.D 2 3) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [] [.inr 0] [.inr 0] [.inl 0,.inl 2]) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨g150,trivial⟩
    · exact ⟨g151,trivial⟩
    · exact ⟨e2,e8,trivial⟩

-- Y>T A>B Y<>A
theorem ban33032 (e3 : N.D 1 0) (e8 : N.D 2 3) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [.inl 1] [.inr 0] [.inr 0] [.inl 2]) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g151,trivial⟩
    · exact ⟨e8,trivial⟩

-- A>T A>B Y<>A
theorem ban33088 (e6 : N.D 2 0) (e8 : N.D 2 3) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [.inl 2] [.inr 0] [.inr 0] [.inl 2]) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g151,trivial⟩
    · exact ⟨e8,trivial⟩

-- T>A B>T Y<>A
theorem ban33282 (e1 : N.D 0 2) (e9 : N.D 3 0) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [.inl 3] [.inr 0] [.inl 0,.inr 0] []) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact ⟨e9,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨e1,g151,trivial⟩
    · exact trivial

-- A>B B>T Y<>A
theorem ban33536 (e8 : N.D 2 3) (e9 : N.D 3 0) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [.inl 3] [.inr 0] [.inr 0] [.inl 2]) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact ⟨e9,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g151,trivial⟩
    · exact ⟨e8,trivial⟩

-- T>A B>A Y<>A
theorem ban34818 (e1 : N.D 0 2) (e11 : N.D 3 2) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [] [.inr 0] [.inl 0,.inl 3,.inr 0] []) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨g150,trivial⟩
    · exact ⟨e1,e11,g151,trivial⟩
    · exact trivial

-- Y>T B>A Y<>A
theorem ban34824 (e3 : N.D 1 0) (e11 : N.D 3 2) (e15 : N.H 1 2) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 1) hv (quad [.inl 1] [.inr 0] [.inl 3,.inr 0] []) (by decide +kernel) (fun _ => v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,trivial⟩
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨e11,g151,trivial⟩
    · exact trivial

-- T>B T<>A Y<>A
theorem ban40964 (e2 : N.D 0 3) (e13 : N.H 0 2) (e15 : N.H 1 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 1] [.inr 0,.inr 1] [.inl 0]) (by decide +kernel) (fun j => if j = 0 then v13 else v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h15,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g131,g151,trivial⟩
    · exact ⟨e2,trivial⟩

-- Y>B T<>A Y<>A
theorem ban40992 (e5 : N.D 1 3) (e13 : N.H 0 2) (e15 : N.H 1 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 1] [.inr 0,.inr 1] [.inl 1]) (by decide +kernel) (fun j => if j = 0 then v13 else v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h15,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g131,g151,trivial⟩
    · exact ⟨e5,trivial⟩

-- A>B T<>A Y<>A
theorem ban41216 (e8 : N.D 2 3) (e13 : N.H 0 2) (e15 : N.H 1 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 1] [.inr 0,.inr 1] [.inl 2]) (by decide +kernel) (fun j => if j = 0 then v13 else v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h15,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g131,g151,trivial⟩
    · exact ⟨e8,trivial⟩

-- B>T T<>A Y<>A
theorem ban41472 (e9 : N.D 3 0) (e13 : N.H 0 2) (e15 : N.H 1 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 2) hv (quad [.inl 3,.inr 0] [.inr 1] [.inr 0,.inr 1] []) (by decide +kernel) (fun j => if j = 0 then v13 else v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h15,trivial⟩
  · apply all4
    · exact ⟨e9,g130,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g131,g151,trivial⟩
    · exact trivial

-- B>A T<>A Y<>A
theorem ban43008 (e11 : N.D 3 2) (e13 : N.H 0 2) (e15 : N.H 1 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 1] [.inl 3,.inr 0,.inr 1] []) (by decide +kernel) (fun j => if j = 0 then v13 else v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h15,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨e11,g131,g151,trivial⟩
    · exact trivial

-- T>A T<>B Y<>A
theorem ban49154 (e1 : N.D 0 2) (e14 : N.H 0 3) (e15 : N.H 1 2) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 1] [.inl 0,.inr 1] [.inr 0]) (by decide +kernel) (fun j => if j = 0 then v14 else v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,h15,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨e1,g151,trivial⟩
    · exact ⟨g141,trivial⟩

-- A>B T<>B Y<>A
theorem ban49408 (e8 : N.D 2 3) (e14 : N.H 0 3) (e15 : N.H 1 2) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 1] [.inr 1] [.inl 2,.inr 0]) (by decide +kernel) (fun j => if j = 0 then v14 else v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,h15,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g151,trivial⟩
    · exact ⟨e8,g141,trivial⟩

-- T<>A T<>B Y<>A
theorem ban57344 (e13 : N.H 0 2) (e14 : N.H 0 3) (e15 : N.H 1 2) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v14,h14,g140,g141⟩ := e14
  obtain ⟨v15,h15,g150,g151⟩ := e15
  refine N.contra (k := 3) hv (quad [.inr 0,.inr 1] [.inr 2] [.inr 0,.inr 2] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v13 else if j = 1 then v14 else v15) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h14,h15,trivial⟩
  · apply all4
    · exact ⟨g130,g140,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g131,g151,trivial⟩
    · exact ⟨g141,trivial⟩

-- T>A Y>A Y<>B
theorem ban65554 (e1 : N.D 0 2) (e4 : N.D 1 2) (e16 : N.H 1 3) : False := by
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 1) hv (quad [] [.inr 0] [.inl 0,.inl 1] [.inr 0]) (by decide +kernel) (fun _ => v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h16,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨g160,trivial⟩
    · exact ⟨e1,e4,trivial⟩
    · exact ⟨g161,trivial⟩

-- Y>A A>T Y<>B
theorem ban65616 (e4 : N.D 1 2) (e6 : N.D 2 0) (e16 : N.H 1 3) : False := by
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 1) hv (quad [.inl 2] [.inr 0] [.inl 1] [.inr 0]) (by decide +kernel) (fun _ => v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h16,trivial⟩
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨g160,trivial⟩
    · exact ⟨e4,trivial⟩
    · exact ⟨g161,trivial⟩

-- T>A A>B Y<>B
theorem ban65794 (e1 : N.D 0 2) (e8 : N.D 2 3) (e16 : N.H 1 3) : False := by
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 1) hv (quad [] [.inr 0] [.inl 0] [.inl 2,.inr 0]) (by decide +kernel) (fun _ => v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h16,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨g160,trivial⟩
    · exact ⟨e1,trivial⟩
    · exact ⟨e8,g161,trivial⟩

-- A>T A>B Y<>B
theorem ban65856 (e6 : N.D 2 0) (e8 : N.D 2 3) (e16 : N.H 1 3) : False := by
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 1) hv (quad [.inl 2] [.inr 0] [] [.inl 2,.inr 0]) (by decide +kernel) (fun _ => v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h16,trivial⟩
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨g160,trivial⟩
    · exact trivial
    · exact ⟨e8,g161,trivial⟩

-- A>T B>A Y<>B
theorem ban67648 (e6 : N.D 2 0) (e11 : N.D 3 2) (e16 : N.H 1 3) : False := by
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 1) hv (quad [.inl 2] [.inr 0] [.inl 3] [.inr 0]) (by decide +kernel) (fun _ => v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h16,trivial⟩
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨g160,trivial⟩
    · exact ⟨e11,trivial⟩
    · exact ⟨g161,trivial⟩

-- Y>A T<>Y Y<>B
theorem ban69648 (e4 : N.D 1 2) (e12 : N.H 0 1) (e16 : N.H 1 3) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 0,.inr 1] [.inl 1] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v12 else v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,h16,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨g121,g160,trivial⟩
    · exact ⟨e4,trivial⟩
    · exact ⟨g161,trivial⟩

-- Y>A T<>A Y<>B
theorem ban73744 (e4 : N.D 1 2) (e13 : N.H 0 2) (e16 : N.H 1 3) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 1] [.inl 1,.inr 0] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v13 else v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h16,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨g160,trivial⟩
    · exact ⟨e4,g131,trivial⟩
    · exact ⟨g161,trivial⟩

-- A>B T<>A Y<>B
theorem ban73984 (e8 : N.D 2 3) (e13 : N.H 0 2) (e16 : N.H 1 3) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 1] [.inr 0] [.inl 2,.inr 1]) (by decide +kernel) (fun j => if j = 0 then v13 else v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h16,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨g160,trivial⟩
    · exact ⟨g131,trivial⟩
    · exact ⟨e8,g161,trivial⟩

-- T>A Y>A A<>B
theorem ban131090 (e1 : N.D 0 2) (e4 : N.D 1 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 1) hv (quad [] [] [.inl 0,.inl 1,.inr 0] [.inr 0]) (by decide +kernel) (fun _ => v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h17,trivial⟩
  · apply all4
    · exact trivial
    · exact trivial
    · exact ⟨e1,e4,g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- T>B Y>A A<>B
theorem ban131092 (e2 : N.D 0 3) (e4 : N.D 1 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 1) hv (quad [] [] [.inl 1,.inr 0] [.inl 0,.inr 0]) (by decide +kernel) (fun _ => v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h17,trivial⟩
  · apply all4
    · exact trivial
    · exact trivial
    · exact ⟨e4,g170,trivial⟩
    · exact ⟨e2,g171,trivial⟩

-- Y>T Y>A A<>B
theorem ban131096 (e3 : N.D 1 0) (e4 : N.D 1 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 1) hv (quad [.inl 1] [] [.inl 1,.inr 0] [.inr 0]) (by decide +kernel) (fun _ => v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h17,trivial⟩
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact trivial
    · exact ⟨e4,g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- T>A Y>B A<>B
theorem ban131106 (e1 : N.D 0 2) (e5 : N.D 1 3) (e17 : N.H 2 3) : False := by
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 1) hv (quad [] [] [.inl 0,.inr 0] [.inl 1,.inr 0]) (by decide +kernel) (fun _ => v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h17,trivial⟩
  · apply all4
    · exact trivial
    · exact trivial
    · exact ⟨e1,g170,trivial⟩
    · exact ⟨e5,g171,trivial⟩

-- Y>B A>T A<>B
theorem ban131168 (e5 : N.D 1 3) (e6 : N.D 2 0) (e17 : N.H 2 3) : False := by
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 1) hv (quad [.inl 2] [] [.inr 0] [.inl 1,.inr 0]) (by decide +kernel) (fun _ => v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h17,trivial⟩
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact trivial
    · exact ⟨g170,trivial⟩
    · exact ⟨e5,g171,trivial⟩

-- T>B A>Y A<>B
theorem ban131204 (e2 : N.D 0 3) (e7 : N.D 2 1) (e17 : N.H 2 3) : False := by
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 1) hv (quad [] [.inl 2] [.inr 0] [.inl 0,.inr 0]) (by decide +kernel) (fun _ => v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h17,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨e7,trivial⟩
    · exact ⟨g170,trivial⟩
    · exact ⟨e2,g171,trivial⟩

-- Y>T A>Y A<>B
theorem ban131208 (e3 : N.D 1 0) (e7 : N.D 2 1) (e17 : N.H 2 3) : False := by
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 1) hv (quad [.inl 1] [.inl 2] [.inr 0] [.inr 0]) (by decide +kernel) (fun _ => v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h17,trivial⟩
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact ⟨g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- A>T A>Y A<>B
theorem ban131264 (e6 : N.D 2 0) (e7 : N.D 2 1) (e17 : N.H 2 3) : False := by
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 1) hv (quad [.inl 2] [.inl 2] [.inr 0] [.inr 0]) (by decide +kernel) (fun _ => v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h17,trivial⟩
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact ⟨g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- A>Y B>T A<>B
theorem ban131712 (e7 : N.D 2 1) (e9 : N.D 3 0) (e17 : N.H 2 3) : False := by
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 1) hv (quad [.inl 3] [.inl 2] [.inr 0] [.inr 0]) (by decide +kernel) (fun _ => v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h17,trivial⟩
  · apply all4
    · exact ⟨e9,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact ⟨g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- A>T B>Y A<>B
theorem ban132160 (e6 : N.D 2 0) (e10 : N.D 3 1) (e17 : N.H 2 3) : False := by
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 1) hv (quad [.inl 2] [.inl 3] [.inr 0] [.inr 0]) (by decide +kernel) (fun _ => v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h17,trivial⟩
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨e10,trivial⟩
    · exact ⟨g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- Y>A T<>Y A<>B
theorem ban135184 (e4 : N.D 1 2) (e12 : N.H 0 1) (e17 : N.H 2 3) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 0] [.inl 1,.inr 1] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v12 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,h17,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact ⟨e4,g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- Y>T T<>A A<>B
theorem ban139272 (e3 : N.D 1 0) (e13 : N.H 0 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [.inl 1,.inr 0] [] [.inr 0,.inr 1] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v13 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h17,trivial⟩
  · apply all4
    · exact ⟨e3,g130,trivial⟩
    · exact trivial
    · exact ⟨g131,g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- Y>A T<>A A<>B
theorem ban139280 (e4 : N.D 1 2) (e13 : N.H 0 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [.inr 0] [] [.inl 1,.inr 0,.inr 1] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v13 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h17,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact trivial
    · exact ⟨e4,g131,g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- Y>B T<>A A<>B
theorem ban139296 (e5 : N.D 1 3) (e13 : N.H 0 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [.inr 0] [] [.inr 0,.inr 1] [.inl 1,.inr 1]) (by decide +kernel) (fun j => if j = 0 then v13 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h17,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact trivial
    · exact ⟨g131,g170,trivial⟩
    · exact ⟨e5,g171,trivial⟩

-- T<>Y T<>A A<>B
theorem ban143360 (e12 : N.H 0 1) (e13 : N.H 0 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 3) hv (quad [.inr 0,.inr 1] [.inr 0] [.inr 1,.inr 2] [.inr 2]) (by decide +kernel) (fun j => if j = 0 then v12 else if j = 1 then v13 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,h13,h17,trivial⟩
  · apply all4
    · exact ⟨g120,g130,trivial⟩
    · exact ⟨g121,trivial⟩
    · exact ⟨g131,g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- Y>A T<>B A<>B
theorem ban147472 (e4 : N.D 1 2) (e14 : N.H 0 3) (e17 : N.H 2 3) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [.inr 0] [] [.inl 1,.inr 1] [.inr 0,.inr 1]) (by decide +kernel) (fun j => if j = 0 then v14 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,h17,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact trivial
    · exact ⟨e4,g170,trivial⟩
    · exact ⟨g141,g171,trivial⟩

-- A>Y T<>B A<>B
theorem ban147584 (e7 : N.D 2 1) (e14 : N.H 0 3) (e17 : N.H 2 3) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [.inr 0] [.inl 2] [.inr 1] [.inr 0,.inr 1]) (by decide +kernel) (fun j => if j = 0 then v14 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,h17,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact ⟨e7,trivial⟩
    · exact ⟨g170,trivial⟩
    · exact ⟨g141,g171,trivial⟩

-- T>A Y<>A A<>B
theorem ban163842 (e1 : N.D 0 2) (e15 : N.H 1 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [] [.inr 0] [.inl 0,.inr 0,.inr 1] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v15 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,h17,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨g150,trivial⟩
    · exact ⟨e1,g151,g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- T>B Y<>A A<>B
theorem ban163844 (e2 : N.D 0 3) (e15 : N.H 1 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [] [.inr 0] [.inr 0,.inr 1] [.inl 0,.inr 1]) (by decide +kernel) (fun j => if j = 0 then v15 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,h17,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨g150,trivial⟩
    · exact ⟨g151,g170,trivial⟩
    · exact ⟨e2,g171,trivial⟩

-- Y>T Y<>A A<>B
theorem ban163848 (e3 : N.D 1 0) (e15 : N.H 1 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v15,h15,g150,g151⟩ := e15
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [.inl 1] [.inr 0] [.inr 0,.inr 1] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v15 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h15,h17,trivial⟩
  · apply all4
    · exact ⟨e3,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g151,g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- T<>A Y<>A A<>B
theorem ban172032 (e13 : N.H 0 2) (e15 : N.H 1 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v15,h15,g150,g151⟩ := e15
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 3) hv (quad [.inr 0] [.inr 1] [.inr 0,.inr 1,.inr 2] [.inr 2]) (by decide +kernel) (fun j => if j = 0 then v13 else if j = 1 then v15 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h15,h17,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g131,g151,g170,trivial⟩
    · exact ⟨g171,trivial⟩

-- T<>B Y<>A A<>B
theorem ban180224 (e14 : N.H 0 3) (e15 : N.H 1 2) (e17 : N.H 2 3) : False := by
  obtain ⟨v14,h14,g140,g141⟩ := e14
  obtain ⟨v15,h15,g150,g151⟩ := e15
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 3) hv (quad [.inr 0] [.inr 1] [.inr 1,.inr 2] [.inr 0,.inr 2]) (by decide +kernel) (fun j => if j = 0 then v14 else if j = 1 then v15 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h14,h15,h17,trivial⟩
  · apply all4
    · exact ⟨g140,trivial⟩
    · exact ⟨g150,trivial⟩
    · exact ⟨g151,g170,trivial⟩
    · exact ⟨g141,g171,trivial⟩

-- T>A Y<>B A<>B
theorem ban196610 (e1 : N.D 0 2) (e16 : N.H 1 3) (e17 : N.H 2 3) : False := by
  obtain ⟨v16,h16,g160,g161⟩ := e16
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [] [.inr 0] [.inl 0,.inr 1] [.inr 0,.inr 1]) (by decide +kernel) (fun j => if j = 0 then v16 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h16,h17,trivial⟩
  · apply all4
    · exact trivial
    · exact ⟨g160,trivial⟩
    · exact ⟨e1,g170,trivial⟩
    · exact ⟨g161,g171,trivial⟩

-- A>T Y<>B A<>B
theorem ban196672 (e6 : N.D 2 0) (e16 : N.H 1 3) (e17 : N.H 2 3) : False := by
  obtain ⟨v16,h16,g160,g161⟩ := e16
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [.inl 2] [.inr 0] [.inr 1] [.inr 0,.inr 1]) (by decide +kernel) (fun j => if j = 0 then v16 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h16,h17,trivial⟩
  · apply all4
    · exact ⟨e6,trivial⟩
    · exact ⟨g160,trivial⟩
    · exact ⟨g170,trivial⟩
    · exact ⟨g161,g171,trivial⟩

-- T<>A Y<>B A<>B
theorem ban204800 (e13 : N.H 0 2) (e16 : N.H 1 3) (e17 : N.H 2 3) : False := by
  obtain ⟨v13,h13,g130,g131⟩ := e13
  obtain ⟨v16,h16,g160,g161⟩ := e16
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 3) hv (quad [.inr 0] [.inr 1] [.inr 0,.inr 2] [.inr 1,.inr 2]) (by decide +kernel) (fun j => if j = 0 then v13 else if j = 1 then v16 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h13,h16,h17,trivial⟩
  · apply all4
    · exact ⟨g130,trivial⟩
    · exact ⟨g160,trivial⟩
    · exact ⟨g131,g170,trivial⟩
    · exact ⟨g161,g171,trivial⟩

-- T>A B>Y B>A T<>Y
theorem ban7170 (e1 : N.D 0 2) (e10 : N.D 3 1) (e11 : N.D 3 2) (e12 : N.H 0 1) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  refine N.contra (k := 1) hv (quad [.inr 0] [.inl 3,.inr 0] [.inl 0,.inl 3] []) (by decide +kernel) (fun _ => v12) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨e10,g121,trivial⟩
    · exact ⟨e1,e11,trivial⟩
    · exact trivial

-- T>A B>A T<>Y Y<>B
theorem ban71682 (e1 : N.D 0 2) (e11 : N.D 3 2) (e12 : N.H 0 1) (e16 : N.H 1 3) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  obtain ⟨v16,h16,g160,g161⟩ := e16
  refine N.contra (k := 2) hv (quad [.inr 0] [.inr 0,.inr 1] [.inl 0,.inl 3] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v12 else v16) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,h16,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨g121,g160,trivial⟩
    · exact ⟨e1,e11,trivial⟩
    · exact ⟨g161,trivial⟩

-- T>A B>Y T<>Y A<>B
theorem ban136194 (e1 : N.D 0 2) (e10 : N.D 3 1) (e12 : N.H 0 1) (e17 : N.H 2 3) : False := by
  obtain ⟨v12,h12,g120,g121⟩ := e12
  obtain ⟨v17,h17,g170,g171⟩ := e17
  refine N.contra (k := 2) hv (quad [.inr 0] [.inl 3,.inr 0] [.inl 0,.inr 1] [.inr 1]) (by decide +kernel) (fun j => if j = 0 then v12 else v17) ?_ ?_
  · simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
    exact ⟨h12,h17,trivial⟩
  · apply all4
    · exact ⟨g120,trivial⟩
    · exact ⟨e10,g121,trivial⟩
    · exact ⟨e1,g170,trivial⟩
    · exact ⟨g171,trivial⟩

omit hv
end

section
-- For each set of absent paths, the Boolean matrices are upper bounds
-- on D and H. Each application of cut supplies a four-role coloring
-- checked against these bounds. The conclusions concern the full DAG.
theorem hswap {i j : R} (h : N.H i j) : N.H j i := by
  obtain ⟨v,hv,a,b⟩ := h
  exact ⟨v,hv,b,a⟩

-- Paths excluded here are T>Y T>A T>B Y>T Y>A Y>B A>T B>T T<>A T<>B
theorem good25215 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h6 : ¬ N.D 2 0) (h9 : ¬ N.D 3 0) (h13 : ¬ N.H 0 2) (h14 : ¬ N.H 0 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad false true false false) (quad false true true true) (quad false true true true)) i)
      (fun i => (quad (quad true true false false) (quad true true true true) (quad false true true true) (quad false true true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h13 g).elim
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inl (N.cut bb _ _ _ _ (quad 1 0 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inl (N.cut bb _ _ _ _ (quad 1 0 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>A T>B Y>T A>T B>T T<>Y T<>A T<>B
theorem good29263 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h6 : ¬ N.D 2 0) (h9 : ¬ N.D 3 0) (h12 : ¬ N.H 0 1) (h13 : ¬ N.H 0 2) (h14 : ¬ N.H 0 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad false true true true) (quad false true true true) (quad false true true true)) i)
      (fun i => (quad (quad true false false false) (quad false true true true) (quad false true true true) (quad false true true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun g => (h13 g).elim
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inr (N.cut bb _ _ _ _ (quad 1 2 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inl (N.cut bb _ _ _ _ (quad 1 2 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>A T>B Y>T Y>A Y>B A>Y A>B B>T B>Y T<>A T<>B Y<>B
theorem good92095 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h10 : ¬ N.D 3 1) (h13 : ¬ N.H 0 2) (h14 : ¬ N.H 0 3) (h16 : ¬ N.H 1 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad false true false false) (quad true false true false) (quad false false true true)) i)
      (fun i => (quad (quad true true false false) (quad true true true false) (quad false true true true) (quad false false true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun g => (h10 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h13 g).elim
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inl (N.cut bb _ _ _ _ (quad 1 0 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inr (N.cut bb _ _ _ _ (quad 0 1 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>A T>B Y>T Y>B A>Y A>B B>Y T<>Y T<>A T<>B Y<>B
theorem good95663 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h5 : ¬ N.D 1 3) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h10 : ¬ N.D 3 1) (h12 : ¬ N.H 0 1) (h13 : ¬ N.H 0 2) (h14 : ¬ N.H 0 3) (h16 : ¬ N.H 1 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad false true true false) (quad true false true false) (quad true false true true)) i)
      (fun i => (quad (quad true false false false) (quad false true true false) (quad false true true true) (quad false false true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h10 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun g => (h13 g).elim
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inr (N.cut bb _ _ _ _ (quad 1 2 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inr (N.cut bb _ _ _ _ (quad 0 1 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y Y>T Y>A Y>B A>Y B>Y T<>Y Y<>A Y<>B
theorem good103609 (h0 : ¬ N.D 0 1) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h7 : ¬ N.D 2 1) (h10 : ¬ N.D 3 1) (h12 : ¬ N.H 0 1) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false true true) (quad false true false false) (quad true false true true) (quad true false true true)) i)
      (fun i => (quad (quad true false true true) (quad false true false false) (quad true false true true) (quad true false true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h10 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inr ⟨(N.cut bb _ _ _ _ (quad 2 1 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl (N.cut bb _ _ _ _ (quad 2 1 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>A T>B Y>T Y>A Y>B A>T A>B B>T T<>Y T<>B Y<>A Y<>B
theorem good119679 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h6 : ¬ N.D 2 0) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h12 : ¬ N.H 0 1) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad false true false false) (quad false true true false) (quad false true true true)) i)
      (fun i => (quad (quad true false true false) (quad false true false false) (quad true false true true) (quad false false true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inr (N.cut bb _ _ _ _ (quad 1 2 1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inl (N.cut bb _ _ _ _ (quad 1 0 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y Y>T Y>A Y>B A>T A>Y A>B B>T T<>Y T<>B Y<>A Y<>B
theorem good119801 (h0 : ¬ N.D 0 1) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h6 : ¬ N.D 2 0) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h12 : ¬ N.H 0 1) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false true true) (quad false true false false) (quad false false true false) (quad false true true true)) i)
      (fun i => (quad (quad true false true false) (quad false true false false) (quad true false true true) (quad false false true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inr (Or.inl ⟨(N.cut bb _ _ _ _ (quad 1 2 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(N.cut bb _ _ _ _ (quad 1 2 1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(N.cut bb _ _ _ _ (quad 1 2 1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩))

-- Paths excluded here are T>Y T>A T>B Y>A Y>B A>Y B>T B>Y T<>A T<>B Y<>A Y<>B
theorem good124599 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h7 : ¬ N.D 2 1) (h9 : ¬ N.D 3 0) (h10 : ¬ N.D 3 1) (h13 : ¬ N.H 0 2) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad true true false false) (quad true false true true) (quad false false true true)) i)
      (fun i => (quad (quad true true false false) (quad true true false false) (quad false false true true) (quad false false true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun g => (h10 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h13 g).elim
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inr ⟨(N.cut bb _ _ _ _ (quad 1 1 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl (N.cut bb _ _ _ _ (quad 0 1 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>B Y>A Y>B A>T A>Y A>B B>T B>Y T<>A T<>B Y<>A Y<>B
theorem good124917 (h0 : ¬ N.D 0 1) (h2 : ¬ N.D 0 3) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h6 : ¬ N.D 2 0) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h10 : ¬ N.D 3 1) (h13 : ¬ N.H 0 2) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false true false) (quad true true false false) (quad false false true false) (quad false false true true)) i)
      (fun i => (quad (quad true true false false) (quad true true false false) (quad false false true true) (quad false false true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun _ => rfl
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun g => (h10 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h13 g).elim
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inr ⟨(N.cut bb _ _ _ _ (quad 1 1 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inr (Or.inr (N.cut bb _ _ _ _ (quad 1 1 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))))⟩)⟩)

-- Paths excluded here are T>Y T>A Y>T Y>A Y>B A>T A>Y B>T B>A T<>A T<>B Y<>A Y<>B
theorem good125691 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h6 : ¬ N.D 2 0) (h7 : ¬ N.D 2 1) (h9 : ¬ N.D 3 0) (h11 : ¬ N.D 3 2) (h13 : ¬ N.H 0 2) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false true) (quad false true false false) (quad false false true true) (quad false true false true)) i)
      (fun i => (quad (quad true true false false) (quad true true false false) (quad false false true true) (quad false false true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h13 g).elim
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inr (Or.inr ⟨(N.cut bb _ _ _ _ (quad 1 0 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(N.cut bb _ _ _ _ (quad 2 2 1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(N.cut bb _ _ _ _ (quad 1 2 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(Or.inr (N.cut bb _ _ _ _ (quad 0 2 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),⟨(N.cut bb _ _ _ _ (quad 2 0 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(N.cut bb _ _ _ _ (quad 2 2 1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩⟩⟩⟩))

-- Paths excluded here are T>Y T>A Y>A Y>B A>Y B>T B>Y B>A T<>A T<>B Y<>A Y<>B
theorem good126643 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h7 : ¬ N.D 2 1) (h9 : ¬ N.D 3 0) (h10 : ¬ N.D 3 1) (h11 : ¬ N.D 3 2) (h13 : ¬ N.H 0 2) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false true) (quad true true false false) (quad true false true true) (quad false false false true)) i)
      (fun i => (quad (quad true true false false) (quad true true false false) (quad false false true true) (quad false false true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun g => (h10 g).elim
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h13 g).elim
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inr ⟨(N.cut bb _ _ _ _ (quad 1 1 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl (N.cut bb _ _ _ _ (quad 0 1 2 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y Y>T Y>A Y>B A>T A>Y B>T T<>Y T<>A T<>B Y<>A Y<>B
theorem good127737 (h0 : ¬ N.D 0 1) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h6 : ¬ N.D 2 0) (h7 : ¬ N.D 2 1) (h9 : ¬ N.D 3 0) (h12 : ¬ N.H 0 1) (h13 : ¬ N.H 0 2) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false true true) (quad false true false false) (quad false false true true) (quad false true true true)) i)
      (fun i => (quad (quad true false false false) (quad false true false false) (quad false false true true) (quad false false true true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun g => (h13 g).elim
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
  unfold C
  exact (Or.inr (Or.inl ⟨(N.cut bb _ _ _ _ (quad 1 2 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(N.cut bb _ _ _ _ (quad 1 2 1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(N.cut bb _ _ _ _ (quad 1 2 1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩))

-- Paths excluded here are T>Y T>A T>B Y>T Y>A Y>B A>B B>T B>A T<>B A<>B
theorem good150335 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h11 : ¬ N.D 3 2) (h14 : ¬ N.H 0 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad false true false false) (quad true true true false) (quad false true false true)) i)
      (fun i => (quad (quad true true true false) (quad true true true true) (quad true true true false) (quad false true false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inl (N.cut bb _ _ _ _ (quad 1 0 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inl (N.cut bb _ _ _ _ (quad 1 0 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>B Y>T Y>A Y>B A>Y A>B B>T B>A T<>B A<>B
theorem good150461 (h0 : ¬ N.D 0 1) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h11 : ¬ N.D 3 2) (h14 : ¬ N.H 0 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false true false) (quad false true false false) (quad true false true false) (quad false true false true)) i)
      (fun i => (quad (quad true true true false) (quad true true true true) (quad true true true false) (quad false true false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun _ => rfl
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inl (N.cut bb _ _ _ _ (quad 1 0 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inl (N.cut bb _ _ _ _ (quad 1 0 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>A T>B Y>T Y>A Y>B A>T A>B B>T T<>Y T<>B Y<>A A<>B
theorem good185215 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h6 : ¬ N.D 2 0) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h12 : ¬ N.H 0 1) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad false true false false) (quad false true true false) (quad false true true true)) i)
      (fun i => (quad (quad true false true false) (quad false true false true) (quad true false true false) (quad false true false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inr (N.cut bb _ _ _ _ (quad 1 2 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inl (N.cut bb _ _ _ _ (quad 1 0 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>B Y>T Y>A A>T A>Y A>B B>T T<>Y T<>B Y<>A A<>B
theorem good185309 (h0 : ¬ N.D 0 1) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h6 : ¬ N.D 2 0) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h12 : ¬ N.H 0 1) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false true false) (quad false true false true) (quad false false true false) (quad false true true true)) i)
      (fun i => (quad (quad true false true false) (quad false true false true) (quad true false true false) (quad false true false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun _ => rfl
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inr (N.cut bb _ _ _ _ (quad 1 2 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inl (N.cut bb _ _ _ _ (quad 1 2 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>B Y>T Y>A A>Y A>B B>T B>A T<>Y T<>B Y<>A A<>B
theorem good187293 (h0 : ¬ N.D 0 1) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h11 : ¬ N.D 3 2) (h12 : ¬ N.H 0 1) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false true false) (quad false true false true) (quad true false true false) (quad false true false true)) i)
      (fun i => (quad (quad true false true false) (quad false true false true) (quad true false true false) (quad false true false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun _ => rfl
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inr (N.cut bb _ _ _ _ (quad 1 2 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inl (N.cut bb _ _ _ _ (quad 1 2 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>A T>B Y>T Y>B A>Y A>B B>Y T<>Y T<>A Y<>B A<>B
theorem good210351 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h5 : ¬ N.D 1 3) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h10 : ¬ N.D 3 1) (h12 : ¬ N.H 0 1) (h13 : ¬ N.H 0 2) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad false true true false) (quad true false true false) (quad true false true true)) i)
      (fun i => (quad (quad true false false true) (quad false true true false) (quad false true true false) (quad true false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h10 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun g => (h13 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inr (N.cut bb _ _ _ _ (quad 1 2 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inr (N.cut bb _ _ _ _ (quad 0 1 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>A Y>T Y>B A>T A>Y A>B B>Y T<>Y T<>A Y<>B A<>B
theorem good210411 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h3 : ¬ N.D 1 0) (h5 : ¬ N.D 1 3) (h6 : ¬ N.D 2 0) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h10 : ¬ N.D 3 1) (h12 : ¬ N.H 0 1) (h13 : ¬ N.H 0 2) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false true) (quad false true true false) (quad false false true false) (quad true false true true)) i)
      (fun i => (quad (quad true false false true) (quad false true true false) (quad false true true false) (quad true false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h10 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun g => (h13 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inr (N.cut bb _ _ _ _ (quad 1 2 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inr (N.cut bb _ _ _ _ (quad 2 1 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>A T>B Y>T Y>B A>B B>Y B>A T<>Y T<>A Y<>B A<>B
theorem good212271 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h5 : ¬ N.D 1 3) (h8 : ¬ N.D 2 3) (h10 : ¬ N.D 3 1) (h11 : ¬ N.D 3 2) (h12 : ¬ N.H 0 1) (h13 : ¬ N.H 0 2) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad false true true false) (quad true true true false) (quad true false false true)) i)
      (fun i => (quad (quad true false false true) (quad false true true false) (quad false true true false) (quad true false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h10 g).elim
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun g => (h13 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 2 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inr (N.cut bb _ _ _ _ (quad 1 2 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inr (N.cut bb _ _ _ _ (quad 0 1 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>A Y>T Y>B A>T A>B B>Y B>A T<>Y T<>A Y<>B A<>B
theorem good212331 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h3 : ¬ N.D 1 0) (h5 : ¬ N.D 1 3) (h6 : ¬ N.D 2 0) (h8 : ¬ N.D 2 3) (h10 : ¬ N.D 3 1) (h11 : ¬ N.D 3 2) (h12 : ¬ N.H 0 1) (h13 : ¬ N.H 0 2) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false true) (quad false true true false) (quad false true true false) (quad true false false true)) i)
      (fun i => (quad (quad true false false true) (quad false true true false) (quad false true true false) (quad true false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h10 g).elim
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun g => (h13 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 2 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inr (N.cut bb _ _ _ _ (quad 1 2 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inr (N.cut bb _ _ _ _ (quad 2 1 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>A T>B Y>B A>B B>T B>Y B>A T<>B Y<>B A<>B
theorem good216871 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h5 : ¬ N.D 1 3) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h10 : ¬ N.D 3 1) (h11 : ¬ N.D 3 2) (h14 : ¬ N.H 0 3) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad true true true false) (quad true true true false) (quad false false false true)) i)
      (fun i => (quad (quad true true true false) (quad true true true false) (quad true true true false) (quad false false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun g => (h10 g).elim
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 2 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inl (N.cut bb _ _ _ _ (quad 1 1 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inl (N.cut bb _ _ _ _ (quad 1 1 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>B Y>B A>Y A>B B>T B>Y B>A T<>B Y<>B A<>B
theorem good216997 (h0 : ¬ N.D 0 1) (h2 : ¬ N.D 0 3) (h5 : ¬ N.D 1 3) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h10 : ¬ N.D 3 1) (h11 : ¬ N.D 3 2) (h14 : ¬ N.H 0 3) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false true false) (quad true true true false) (quad true false true false) (quad false false false true)) i)
      (fun i => (quad (quad true true true false) (quad true true true false) (quad true true true false) (quad false false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun _ => rfl
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun g => (h10 g).elim
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl ⟨(Or.inl (N.cut bb _ _ _ _ (quad 1 1 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),(Or.inl (N.cut bb _ _ _ _ (quad 1 1 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y T>A Y>T Y>A Y>B A>T A>B B>T B>A T<>A T<>B Y<>B A<>B
theorem good224123 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h6 : ¬ N.D 2 0) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h11 : ¬ N.D 3 2) (h13 : ¬ N.H 0 2) (h14 : ¬ N.H 0 3) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false true) (quad false true false false) (quad false true true false) (quad false true false true)) i)
      (fun i => (quad (quad true true false false) (quad true true true false) (quad false true true false) (quad false false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h13 g).elim
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inr (Or.inr ⟨(N.cut bb _ _ _ _ (quad 1 0 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(N.cut bb _ _ _ _ (quad 2 2 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(N.cut bb _ _ _ _ (quad 1 2 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(Or.inl (N.cut bb _ _ _ _ (quad 2 0 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),⟨(N.cut bb _ _ _ _ (quad 2 0 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(N.cut bb _ _ _ _ (quad 2 2 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩⟩⟩⟩))

-- Paths excluded here are T>Y T>A Y>T Y>B A>T A>B B>T T<>Y T<>A T<>B Y<>B A<>B
theorem good226155 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h3 : ¬ N.D 1 0) (h5 : ¬ N.D 1 3) (h6 : ¬ N.D 2 0) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h12 : ¬ N.H 0 1) (h13 : ¬ N.H 0 2) (h14 : ¬ N.H 0 3) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false true) (quad false true true false) (quad false true true false) (quad false true true true)) i)
      (fun i => (quad (quad true false false false) (quad false true true false) (quad false true true false) (quad false false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun g => (h6 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun g => (h13 g).elim
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun g => (h13 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inr (Or.inl ⟨(N.cut bb _ _ _ _ (quad 1 2 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(N.cut bb _ _ _ _ (quad 1 2 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(N.cut bb _ _ _ _ (quad 1 2 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩))

-- Paths excluded here are T>Y T>A T>B Y>T Y>A Y>B A>B B>Y B>A T<>Y Y<>A Y<>B A<>B
theorem good236863 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h2 : ¬ N.D 0 3) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h8 : ¬ N.D 2 3) (h10 : ¬ N.D 3 1) (h11 : ¬ N.D 3 2) (h12 : ¬ N.H 0 1) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false false) (quad false true false false) (quad true true true false) (quad true false false true)) i)
      (fun i => (quad (quad true false true true) (quad false true false false) (quad true false true false) (quad true false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun g => (h2 g).elim
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h10 g).elim
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 2 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inr ⟨(N.cut bb _ _ _ _ (quad 2 1 2 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inr (Or.inl (N.cut bb _ _ _ _ (quad 0 0 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))))⟩)⟩)

-- Paths excluded here are T>Y T>A Y>T Y>A Y>B A>Y A>B B>T B>A T<>B Y<>A Y<>B A<>B
theorem good248763 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h11 : ¬ N.D 3 2) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false true) (quad false true false false) (quad true false true false) (quad false true false true)) i)
      (fun i => (quad (quad true true true false) (quad true true false false) (quad true false true false) (quad false false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inr (Or.inr ⟨(N.cut bb _ _ _ _ (quad 1 0 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(N.cut bb _ _ _ _ (quad 2 2 1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(N.cut bb _ _ _ _ (quad 1 2 0 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(Or.inr (N.cut bb _ _ _ _ (quad 0 2 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))),⟨(N.cut bb _ _ _ _ (quad 2 0 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(N.cut bb _ _ _ _ (quad 2 2 2 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩⟩⟩⟩))

-- Paths excluded here are T>Y T>A Y>A Y>B A>Y B>T B>Y B>A T<>B Y<>A Y<>B A<>B
theorem good249523 (h0 : ¬ N.D 0 1) (h1 : ¬ N.D 0 2) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h7 : ¬ N.D 2 1) (h9 : ¬ N.D 3 0) (h10 : ¬ N.D 3 1) (h11 : ¬ N.D 3 2) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false false true) (quad true true false false) (quad true false true true) (quad false false false true)) i)
      (fun i => (quad (quad true true true false) (quad true true false false) (quad true false true false) (quad false false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun g => (h1 g).elim
        · exact fun _ => rfl
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun g => (h10 g).elim
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inl ⟨(N.noAnc bb (quad 0 2 0 0) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inr ⟨(N.cut bb _ _ _ _ (quad 1 1 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(Or.inl (N.cut bb _ _ _ _ (quad 0 1 2 0) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)))⟩)⟩)

-- Paths excluded here are T>Y Y>T Y>A Y>B A>Y A>B B>T B>A T<>Y T<>B Y<>A Y<>B A<>B
theorem good252857 (h0 : ¬ N.D 0 1) (h3 : ¬ N.D 1 0) (h4 : ¬ N.D 1 2) (h5 : ¬ N.D 1 3) (h7 : ¬ N.D 2 1) (h8 : ¬ N.D 2 3) (h9 : ¬ N.D 3 0) (h11 : ¬ N.D 3 2) (h12 : ¬ N.H 0 1) (h14 : ¬ N.H 0 3) (h15 : ¬ N.H 1 2) (h16 : ¬ N.H 1 3) (h17 : ¬ N.H 2 3) : C.Holds N.G N.r := by
  have bb : N.Bounds
      (fun i => (quad (quad true false true true) (quad false true false false) (quad true false true false) (quad false true false true)) i)
      (fun i => (quad (quad true false true false) (quad false true false false) (quad true false true false) (quad false false false true)) i) := by
    constructor
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h0 g).elim
        · exact fun _ => rfl
        · exact fun _ => rfl
      · apply all4
        · exact fun g => (h3 g).elim
        · exact fun _ => rfl
        · exact fun g => (h4 g).elim
        · exact fun g => (h5 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h7 g).elim
        · exact fun _ => rfl
        · exact fun g => (h8 g).elim
      · apply all4
        · exact fun g => (h9 g).elim
        · exact fun _ => rfl
        · exact fun g => (h11 g).elim
        · exact fun _ => rfl
    · apply all4
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h12 g).elim
        · exact fun _ => rfl
        · exact fun g => (h14 g).elim
      · apply all4
        · exact fun g => (h12 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h15 g).elim
        · exact fun g => (h16 g).elim
      · apply all4
        · exact fun _ => rfl
        · exact fun g => (h15 (hswap N g)).elim
        · exact fun _ => rfl
        · exact fun g => (h17 g).elim
      · apply all4
        · exact fun g => (h14 (hswap N g)).elim
        · exact fun g => (h16 (hswap N g)).elim
        · exact fun g => (h17 (hswap N g)).elim
        · exact fun _ => rfl
  unfold C
  exact (Or.inr (Or.inl ⟨(N.cut bb _ _ _ _ (quad 1 2 1 2) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),⟨(N.cut bb _ _ _ _ (quad 1 2 1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),(N.cut bb _ _ _ _ (quad 1 2 1 1) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩))
end

theorem ac02 (h : N.D 0 2) (g : N.D 2 0) : False :=
  (N.earlier h).asymm (N.earlier g)

-- The exclusions and colorings cover all possibilities for D and H
-- compatible with ac02. No bound on n is used.
theorem finish (valid : Formula.ValidAll N.G (F.map N.r) (N.r 0) (N.r 1)) :
    C.Holds N.G N.r := by
  have ac := N.ac02
  have b1 := N.ban1 valid
  have b36 := N.ban36 valid
  have b40 := N.ban40 valid
  have b130 := N.ban130 valid
  have b520 := N.ban520 valid
  have b544 := N.ban544 valid
  have b1032 := N.ban1032 valid
  have b1536 := N.ban1536 valid
  have b4128 := N.ban4128 valid
  have b4608 := N.ban4608 valid
  have b16392 := N.ban16392 valid
  have b16416 := N.ban16416 valid
  have b17408 := N.ban17408 valid
  have b20480 := N.ban20480 valid
  have b65540 := N.ban65540 valid
  have b65544 := N.ban65544 valid
  have b66048 := N.ban66048 valid
  have b81920 := N.ban81920 valid
  have b14 := N.ban14 valid
  have b22 := N.ban22 valid
  have b28 := N.ban28 valid
  have b50 := N.ban50 valid
  have b84 := N.ban84 valid
  have b112 := N.ban112 valid
  have b140 := N.ban140 valid
  have b196 := N.ban196 valid
  have b224 := N.ban224 valid
  have b266 := N.ban266 valid
  have b274 := N.ban274 valid
  have b276 := N.ban276 valid
  have b280 := N.ban280 valid
  have b290 := N.ban290 valid
  have b336 := N.ban336 valid
  have b352 := N.ban352 valid
  have b388 := N.ban388 valid
  have b392 := N.ban392 valid
  have b448 := N.ban448 valid
  have b530 := N.ban530 valid
  have b784 := N.ban784 valid
  have b896 := N.ban896 valid
  have b1042 := N.ban1042 valid
  have b1104 := N.ban1104 valid
  have b1344 := N.ban1344 valid
  have b2060 := N.ban2060 valid
  have b2066 := N.ban2066 valid
  have b2072 := N.ban2072 valid
  have b2144 := N.ban2144 valid
  have b2184 := N.ban2184 valid
  have b2240 := N.ban2240 valid
  have b2688 := N.ban2688 valid
  have b3136 := N.ban3136 valid
  have b4102 := N.ban4102 valid
  have b4116 := N.ban4116 valid
  have b4354 := N.ban4354 valid
  have b4368 := N.ban4368 valid
  have b5136 := N.ban5136 valid
  have b6148 := N.ban6148 valid
  have b6160 := N.ban6160 valid
  have b8212 := N.ban8212 valid
  have b8240 := N.ban8240 valid
  have b8324 := N.ban8324 valid
  have b8352 := N.ban8352 valid
  have b8464 := N.ban8464 valid
  have b8480 := N.ban8480 valid
  have b8576 := N.ban8576 valid
  have b8720 := N.ban8720 valid
  have b9232 := N.ban9232 valid
  have b9472 := N.ban9472 valid
  have b10248 := N.ban10248 valid
  have b10256 := N.ban10256 valid
  have b14336 := N.ban14336 valid
  have b16402 := N.ban16402 valid
  have b16656 := N.ban16656 valid
  have b16768 := N.ban16768 valid
  have b18560 := N.ban18560 valid
  have b24592 := N.ban24592 valid
  have b32774 := N.ban32774 valid
  have b32780 := N.ban32780 valid
  have b32802 := N.ban32802 valid
  have b32836 := N.ban32836 valid
  have b32864 := N.ban32864 valid
  have b33026 := N.ban33026 valid
  have b33028 := N.ban33028 valid
  have b33032 := N.ban33032 valid
  have b33088 := N.ban33088 valid
  have b33282 := N.ban33282 valid
  have b33536 := N.ban33536 valid
  have b34818 := N.ban34818 valid
  have b34824 := N.ban34824 valid
  have b40964 := N.ban40964 valid
  have b40992 := N.ban40992 valid
  have b41216 := N.ban41216 valid
  have b41472 := N.ban41472 valid
  have b43008 := N.ban43008 valid
  have b49154 := N.ban49154 valid
  have b49408 := N.ban49408 valid
  have b57344 := N.ban57344 valid
  have b65554 := N.ban65554 valid
  have b65616 := N.ban65616 valid
  have b65794 := N.ban65794 valid
  have b65856 := N.ban65856 valid
  have b67648 := N.ban67648 valid
  have b69648 := N.ban69648 valid
  have b73744 := N.ban73744 valid
  have b73984 := N.ban73984 valid
  have b131090 := N.ban131090 valid
  have b131092 := N.ban131092 valid
  have b131096 := N.ban131096 valid
  have b131106 := N.ban131106 valid
  have b131168 := N.ban131168 valid
  have b131204 := N.ban131204 valid
  have b131208 := N.ban131208 valid
  have b131264 := N.ban131264 valid
  have b131712 := N.ban131712 valid
  have b132160 := N.ban132160 valid
  have b135184 := N.ban135184 valid
  have b139272 := N.ban139272 valid
  have b139280 := N.ban139280 valid
  have b139296 := N.ban139296 valid
  have b143360 := N.ban143360 valid
  have b147472 := N.ban147472 valid
  have b147584 := N.ban147584 valid
  have b163842 := N.ban163842 valid
  have b163844 := N.ban163844 valid
  have b163848 := N.ban163848 valid
  have b172032 := N.ban172032 valid
  have b180224 := N.ban180224 valid
  have b196610 := N.ban196610 valid
  have b196672 := N.ban196672 valid
  have b204800 := N.ban204800 valid
  have b7170 := N.ban7170 valid
  have b71682 := N.ban71682 valid
  have b136194 := N.ban136194 valid
  have c25215 := N.good25215
  have c29263 := N.good29263
  have c92095 := N.good92095
  have c95663 := N.good95663
  have c103609 := N.good103609
  have c119679 := N.good119679
  have c119801 := N.good119801
  have c124599 := N.good124599
  have c124917 := N.good124917
  have c125691 := N.good125691
  have c126643 := N.good126643
  have c127737 := N.good127737
  have c150335 := N.good150335
  have c150461 := N.good150461
  have c185215 := N.good185215
  have c185309 := N.good185309
  have c187293 := N.good187293
  have c210351 := N.good210351
  have c210411 := N.good210411
  have c212271 := N.good212271
  have c212331 := N.good212331
  have c216871 := N.good216871
  have c216997 := N.good216997
  have c224123 := N.good224123
  have c226155 := N.good226155
  have c236863 := N.good236863
  have c248763 := N.good248763
  have c249523 := N.good249523
  have c252857 := N.good252857
  grind +splitImp (branches := 2000) only

end Net
end

theorem necessary : Formula.Necessary F C := by
  intro n G ha r hr hv
  obtain ⟨rank,lt⟩ := ha
  exact Net.finish ⟨G,r,hr,rank,lt⟩ hv


end IdTheory.Discovered.Shape44

example : IdTheory.Formula.Necessary IdTheory.Discovered.Shape44.F IdTheory.Discovered.Shape44.C :=
  IdTheory.Discovered.Shape44.necessary

example : IdTheory.Formula.NecessaryMixed IdTheory.Discovered.Shape44.F IdTheory.Discovered.Shape44.C :=
  IdTheory.Formula.Necessary.mixed IdTheory.Discovered.Shape44.necessary

#print axioms IdTheory.Discovered.Shape44.necessary
